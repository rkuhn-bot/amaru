// Copyright 2026 PRAGMA
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Admission for blocking host lookups.
//!
//! `getaddrinfo` cannot be cancelled. A caller that is still waiting when its
//! deadline passes receives an error, and the lookup thread keeps its slot
//! until the call finishes. That result is cached. Another caller for the same
//! name shares the lookup already in flight.

use std::{
    collections::BTreeMap,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};

use amaru_ouroboros::ResolverAdmit;
use tokio::sync::{Notify, OwnedSemaphorePermit, Semaphore, watch};

use super::HostLookup;

pub(super) const GENERAL_SLOTS: usize = 8;
pub(super) const RESERVED_SLOTS: usize = 2;
pub(super) const LOOKUP_DEADLINE: Duration = Duration::from_secs(3);

pub(super) const TIMEOUT_REASON: &str = "resolver timeout";

pub(super) trait MonoClock: Send + Sync + 'static {
    fn now(&self) -> Instant;
}

pub(super) struct StdClock;

impl MonoClock for StdClock {
    fn now(&self) -> Instant {
        Instant::now()
    }
}

#[derive(Clone)]
enum Note {
    Pending,
    Ready(HostLookup),
    GaveUp,
}

struct Cached {
    lookup: HostLookup,
    until: Instant,
}

struct Flight {
    tx: watch::Sender<Note>,
    rx: watch::Receiver<Note>,
    wants_reserved: Arc<AtomicBool>,
    upgrade: Arc<Notify>,
}

struct GateInner<C> {
    general: Arc<Semaphore>,
    reserved: Arc<Semaphore>,
    released: Arc<Notify>,
    clock: C,
    deadline: Duration,
    ttl: Duration,
    lookup: Arc<dyn Fn(&str, u16) -> HostLookup + Send + Sync>,
    state: std::sync::Mutex<State>,
}

struct State {
    inflight: BTreeMap<String, Flight>,
    cache: BTreeMap<String, Cached>,
}

pub(super) struct HostGate<C> {
    inner: Arc<GateInner<C>>,
}

impl<C> Clone for HostGate<C> {
    fn clone(&self) -> Self {
        Self { inner: Arc::clone(&self.inner) }
    }
}

struct Held {
    /// Dropped before waiters are woken, so a waiter observes the free slot.
    permit: Option<OwnedSemaphorePermit>,
    released: Arc<Notify>,
}

impl Drop for Held {
    fn drop(&mut self) {
        drop(self.permit.take());
        self.released.notify_waiters();
    }
}

enum Began {
    Hit(HostLookup),
    Lead(Flight),
    Join(Flight),
}

impl<C: MonoClock> HostGate<C> {
    pub(super) fn new(
        clock: C,
        deadline: Duration,
        ttl: Duration,
        general_slots: usize,
        reserved_slots: usize,
        lookup: Arc<dyn Fn(&str, u16) -> HostLookup + Send + Sync>,
    ) -> Self {
        Self {
            inner: Arc::new(GateInner {
                general: Arc::new(Semaphore::new(general_slots)),
                reserved: Arc::new(Semaphore::new(reserved_slots)),
                released: Arc::new(Notify::new()),
                clock,
                deadline,
                ttl,
                lookup,
                state: std::sync::Mutex::new(State { inflight: BTreeMap::new(), cache: BTreeMap::new() }),
            }),
        }
    }

    #[cfg(test)]
    pub(super) async fn resolve(&self, host: &str, port: u16, admit: ResolverAdmit) -> HostLookup {
        self.resolve_within(host, port, admit, self.inner.deadline).await
    }

    pub(super) fn budget(&self) -> Duration {
        self.inner.deadline
    }

    /// Like [`Self::resolve`], with this call's own time budget.
    pub(super) async fn resolve_within(
        &self,
        host: &str,
        port: u16,
        admit: ResolverAdmit,
        budget: Duration,
    ) -> HostLookup {
        let key = format!("{host}:{port}");
        let deadline = self.inner.clock.now() + budget;
        match self.begin(&key) {
            Began::Hit(lookup) => lookup,
            Began::Lead(flight) => self.lead(key, host, port, admit, flight, deadline).await,
            Began::Join(flight) => self.join(admit, flight, &key, deadline).await,
        }
    }

    fn begin(&self, key: &str) -> Began {
        let mut state = self.lock();
        if let Some(cached) = state.cache.get(key)
            && self.inner.clock.now() < cached.until
        {
            return Began::Hit(cached.lookup.clone());
        }
        if let Some(flight) = state.inflight.get(key) {
            return Began::Join(clone_flight(flight));
        }
        let (tx, rx) = watch::channel(Note::Pending);
        let flight =
            Flight { tx, rx, wants_reserved: Arc::new(AtomicBool::new(false)), upgrade: Arc::new(Notify::new()) };
        let lead = clone_flight(&flight);
        state.inflight.insert(key.to_string(), flight);
        Began::Lead(lead)
    }

    async fn lead(
        &self,
        key: String,
        host: &str,
        port: u16,
        admit: ResolverAdmit,
        flight: Flight,
        deadline: Instant,
    ) -> HostLookup {
        if admit == ResolverAdmit::Reserved {
            flight.wants_reserved.store(true, Ordering::SeqCst);
        }
        let Some(permit) = self.acquire(&flight, deadline).await else {
            self.give_up(&key, &flight.tx);
            return timed_out(&key);
        };
        let gate = self.clone();
        let key_for_task = key.clone();
        let host = host.to_string();
        let lookup = Arc::clone(&self.inner.lookup);
        let tx = flight.tx.clone();
        let mut handle = tokio::task::spawn_blocking(move || {
            // The deadline can win the select and drop this task's handle. A panic then
            // has to release the name itself; nobody is left to observe the join error.
            let found = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| lookup(&host, port)));
            let found = match found {
                Ok(found) => {
                    gate.finish(&key_for_task, found.clone());
                    found
                }
                Err(_) => {
                    gate.give_up(&key_for_task, &tx);
                    timed_out(&key_for_task)
                }
            };
            drop(permit);
            found
        });
        let remaining = deadline.saturating_duration_since(self.inner.clock.now());
        tokio::select! {
            joined = &mut handle => match joined {
                Ok(lookup) => lookup,
                Err(_) => {
                    self.give_up(&key, &flight.tx);
                    timed_out(&key)
                }
            },
            _ = tokio::time::sleep(remaining) => timed_out(&key),
        }
    }

    async fn join(&self, admit: ResolverAdmit, flight: Flight, key: &str, deadline: Instant) -> HostLookup {
        if admit == ResolverAdmit::Reserved {
            flight.wants_reserved.store(true, Ordering::SeqCst);
            flight.upgrade.notify_waiters();
        }
        let remaining = deadline.saturating_duration_since(self.inner.clock.now());
        if remaining.is_zero() {
            return timed_out(key);
        }
        let mut rx = flight.rx.clone();
        match tokio::time::timeout(remaining, rx.wait_for(|note| !matches!(note, Note::Pending))).await {
            Ok(Ok(note)) => match note.clone() {
                Note::Ready(lookup) => lookup,
                Note::GaveUp | Note::Pending => timed_out(key),
            },
            _ => timed_out(key),
        }
    }

    async fn acquire(&self, flight: &Flight, deadline: Instant) -> Option<Held> {
        loop {
            let upgrade = flight.upgrade.notified();
            let released = self.inner.released.notified();
            tokio::pin!(upgrade);
            tokio::pin!(released);
            if let Some(permit) = self.try_permit(flight.wants_reserved.load(Ordering::SeqCst)) {
                return Some(permit);
            }
            let remaining = deadline.saturating_duration_since(self.inner.clock.now());
            if remaining.is_zero() {
                return None;
            }
            tokio::select! {
                _ = &mut upgrade => {}
                _ = &mut released => {}
                _ = tokio::time::sleep(remaining) => return self.try_permit(flight.wants_reserved.load(Ordering::SeqCst)),
            }
        }
    }

    fn try_permit(&self, reserved: bool) -> Option<Held> {
        let permit = self
            .inner
            .general
            .clone()
            .try_acquire_owned()
            .ok()
            .or_else(|| reserved.then(|| self.inner.reserved.clone().try_acquire_owned().ok()).flatten());
        permit.map(|permit| Held { permit: Some(permit), released: Arc::clone(&self.inner.released) })
    }

    fn give_up(&self, key: &str, tx: &watch::Sender<Note>) {
        let mut state = self.lock();
        state.inflight.remove(key);
        let _ = tx.send(Note::GaveUp);
    }

    fn finish(&self, key: &str, lookup: HostLookup) {
        let until = self.inner.clock.now() + self.inner.ttl;
        let mut state = self.lock();
        state.cache.insert(key.to_string(), Cached { lookup: lookup.clone(), until });
        if let Some(flight) = state.inflight.remove(key) {
            let _ = flight.tx.send(Note::Ready(lookup));
        }
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, State> {
        self.inner.state.lock().unwrap_or_else(|err| err.into_inner())
    }
}

fn clone_flight(flight: &Flight) -> Flight {
    Flight {
        tx: flight.tx.clone(),
        rx: flight.rx.clone(),
        wants_reserved: Arc::clone(&flight.wants_reserved),
        upgrade: Arc::clone(&flight.upgrade),
    }
}

fn timed_out(key: &str) -> HostLookup {
    HostLookup::Failed { candidate: key.to_string(), reason: TIMEOUT_REASON.to_string() }
}

#[cfg(test)]
mod tests {
    use std::{
        str::FromStr,
        sync::{
            Arc,
            atomic::{AtomicUsize, Ordering},
            mpsc,
        },
    };

    use amaru_kernel::Peer;
    use amaru_ouroboros::ResolverAdmit;

    use super::{GENERAL_SLOTS, HostGate, HostLookup, LOOKUP_DEADLINE, MonoClock, RESERVED_SLOTS, TIMEOUT_REASON};

    struct ManualClock {
        origin: std::time::Instant,
        millis: std::sync::atomic::AtomicU64,
    }

    impl ManualClock {
        fn new() -> Self {
            Self { origin: std::time::Instant::now(), millis: std::sync::atomic::AtomicU64::new(0) }
        }

        fn advance(&self, by: std::time::Duration) {
            self.millis.fetch_add(by.as_millis() as u64, Ordering::SeqCst);
        }
    }

    impl MonoClock for ManualClock {
        fn now(&self) -> std::time::Instant {
            self.origin + std::time::Duration::from_millis(self.millis.load(Ordering::SeqCst))
        }
    }

    fn found() -> HostLookup {
        HostLookup::Found(vec![Peer::from_str("203.0.113.5:3001").unwrap()])
    }

    fn gate(
        clock: ManualClock,
        deadline: std::time::Duration,
        ttl: std::time::Duration,
        general: usize,
        reserved: usize,
        lookup: impl Fn(&str, u16) -> HostLookup + Send + Sync + 'static,
    ) -> HostGate<ManualClock> {
        HostGate::new(clock, deadline, ttl, general, reserved, Arc::new(lookup))
    }

    #[tokio::test]
    async fn a_cached_host_is_not_looked_up_again_until_its_ttl() {
        let calls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&calls);
        let clock = ManualClock::new();
        let ttl = std::time::Duration::from_secs(60);
        let hosts = gate(clock, LOOKUP_DEADLINE, ttl, GENERAL_SLOTS, RESERVED_SLOTS, move |_, _| {
            seen.fetch_add(1, Ordering::SeqCst);
            found()
        });
        let clock = &hosts.inner.clock;

        let first = hosts.resolve("relay.example", 3001, ResolverAdmit::General).await;
        let second = hosts.resolve("relay.example", 3001, ResolverAdmit::General).await;
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        assert!(matches!(first, HostLookup::Found(_)));
        assert!(matches!(second, HostLookup::Found(_)));

        clock.advance(ttl);
        let third = hosts.resolve("relay.example", 3001, ResolverAdmit::General).await;
        assert_eq!(calls.load(Ordering::SeqCst), 2);
        assert!(matches!(third, HostLookup::Found(_)));
    }

    #[tokio::test]
    async fn a_failed_host_is_not_looked_up_again_until_its_ttl() {
        let calls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&calls);
        let ttl = std::time::Duration::from_secs(60);
        let hosts = gate(ManualClock::new(), LOOKUP_DEADLINE, ttl, GENERAL_SLOTS, RESERVED_SLOTS, move |_, _| {
            seen.fetch_add(1, Ordering::SeqCst);
            HostLookup::Failed { candidate: "relay.example:3001".to_string(), reason: "name not found".to_string() }
        });
        let first = hosts.resolve("relay.example", 3001, ResolverAdmit::General).await;
        let second = hosts.resolve("relay.example", 3001, ResolverAdmit::General).await;
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        assert!(matches!(first, HostLookup::Failed { reason, .. } if reason == "name not found"));
        assert!(matches!(second, HostLookup::Failed { reason, .. } if reason == "name not found"));
        hosts.inner.clock.advance(ttl);
        let _ = hosts.resolve("relay.example", 3001, ResolverAdmit::General).await;
        assert_eq!(calls.load(Ordering::SeqCst), 2);
    }

    #[tokio::test]
    async fn two_callers_of_one_name_share_one_lookup() {
        let calls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&calls);
        let (release_tx, release_rx) = mpsc::channel::<()>();
        let release_rx = Arc::new(std::sync::Mutex::new(release_rx));
        let hosts = gate(
            ManualClock::new(),
            LOOKUP_DEADLINE,
            std::time::Duration::from_secs(60),
            GENERAL_SLOTS,
            RESERVED_SLOTS,
            move |_, _| {
                seen.fetch_add(1, Ordering::SeqCst);
                let _ = release_rx.lock().unwrap_or_else(|err| err.into_inner()).recv();
                found()
            },
        );
        let one = hosts.clone();
        let two = hosts.clone();
        let first = tokio::spawn(async move { one.resolve("relay.example", 3001, ResolverAdmit::General).await });
        let second = tokio::spawn(async move { two.resolve("relay.example", 3001, ResolverAdmit::General).await });
        wait_until(&calls, 1).await;
        tokio::time::sleep(std::time::Duration::from_millis(30)).await;
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        release_tx.send(()).unwrap();
        assert!(matches!(first.await.unwrap(), HostLookup::Found(_)));
        assert!(matches!(second.await.unwrap(), HostLookup::Found(_)));
        assert_eq!(calls.load(Ordering::SeqCst), 1);
    }

    /// The caller's deadline can win while the lookup is still running. A panic after that
    /// still has to drop the in-flight entry, or the next caller waits on it forever.
    #[tokio::test]
    async fn a_panicked_lookup_frees_the_name_after_its_deadline() {
        let calls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&calls);
        let started = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let started_flag = Arc::clone(&started);
        let (release_tx, release_rx) = mpsc::channel::<()>();
        let release_rx = Arc::new(std::sync::Mutex::new(release_rx));
        let hosts = gate(
            ManualClock::new(),
            std::time::Duration::from_millis(40),
            std::time::Duration::from_secs(60),
            GENERAL_SLOTS,
            RESERVED_SLOTS,
            move |_, _| {
                let n = seen.fetch_add(1, Ordering::SeqCst);
                if n == 0 {
                    started_flag.store(true, Ordering::SeqCst);
                    let _ = release_rx.lock().unwrap_or_else(|err| err.into_inner()).recv();
                    panic!("lookup failed");
                }
                found()
            },
        );
        let one = hosts.clone();
        let first = tokio::spawn(async move { one.resolve("relay.example", 3001, ResolverAdmit::General).await });
        while !started.load(Ordering::SeqCst) {
            tokio::time::sleep(std::time::Duration::from_millis(5)).await;
        }
        let timed = tokio::time::timeout(std::time::Duration::from_secs(1), first)
            .await
            .expect("the deadline returns")
            .expect("the lookup task finishes");
        assert!(matches!(timed, HostLookup::Failed { reason, .. } if reason == TIMEOUT_REASON));
        release_tx.send(()).expect("release the panicked lookup");
        tokio::time::sleep(std::time::Duration::from_millis(50)).await;
        let second = hosts.resolve("relay.example", 3001, ResolverAdmit::General).await;
        assert!(matches!(second, HostLookup::Found(_)));
        assert_eq!(calls.load(Ordering::SeqCst), 2);
    }

    #[tokio::test]
    async fn a_full_general_pool_still_admits_a_reserved_name() {
        let calls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&calls);
        let hold = Arc::new((std::sync::Mutex::new(true), std::sync::Condvar::new()));
        let waiting_on = Arc::clone(&hold);
        let hosts = gate(
            ManualClock::new(),
            std::time::Duration::from_secs(2),
            std::time::Duration::from_secs(60),
            GENERAL_SLOTS,
            RESERVED_SLOTS,
            move |_, _| {
                let n = seen.fetch_add(1, Ordering::SeqCst);
                if n < GENERAL_SLOTS {
                    let (lock, cv) = &*waiting_on;
                    let mut guard = lock.lock().unwrap_or_else(|err| err.into_inner());
                    while *guard {
                        guard = cv.wait(guard).unwrap_or_else(|err| err.into_inner());
                    }
                }
                found()
            },
        );
        let mut holding = Vec::new();
        for n in 0..GENERAL_SLOTS {
            let held = hosts.clone();
            holding.push(tokio::spawn(async move {
                held.resolve(&format!("held-{n}.example"), 3001, ResolverAdmit::General).await
            }));
        }
        wait_until(&calls, GENERAL_SLOTS).await;

        let blocked = hosts.clone();
        let waiting = tokio::spawn(async move { blocked.resolve("other.example", 3001, ResolverAdmit::General).await });
        let reserved = hosts.clone();
        let admitted =
            tokio::spawn(async move { reserved.resolve("root.example", 3001, ResolverAdmit::Reserved).await });

        let admitted = admitted.await.unwrap();
        assert!(matches!(admitted, HostLookup::Found(_)));
        let waiting = waiting.await.unwrap();
        assert!(matches!(waiting, HostLookup::Failed { reason, .. } if reason == TIMEOUT_REASON));
        assert_eq!(calls.load(Ordering::SeqCst), GENERAL_SLOTS + 1);

        {
            let (lock, cv) = &*hold;
            *lock.lock().unwrap_or_else(|err| err.into_inner()) = false;
            cv.notify_all();
        }
        for task in holding {
            let _ = task.await.unwrap();
        }
    }

    #[tokio::test]
    async fn a_reserved_caller_unblocks_a_shared_lookup_on_the_reserved_pool() {
        let calls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&calls);
        let (release_tx, release_rx) = mpsc::channel::<()>();
        let release_rx = Arc::new(std::sync::Mutex::new(release_rx));
        let hosts = gate(
            ManualClock::new(),
            std::time::Duration::from_secs(2),
            std::time::Duration::from_secs(60),
            1,
            1,
            move |host, _| {
                seen.fetch_add(1, Ordering::SeqCst);
                if host == "held.example" {
                    let _ = release_rx.lock().unwrap_or_else(|err| err.into_inner()).recv();
                }
                found()
            },
        );
        let held = hosts.clone();
        let holding = tokio::spawn(async move { held.resolve("held.example", 3001, ResolverAdmit::General).await });
        wait_until(&calls, 1).await;

        let general = hosts.clone();
        let waiting =
            tokio::spawn(async move { general.resolve("shared.example", 3001, ResolverAdmit::General).await });
        tokio::time::sleep(std::time::Duration::from_millis(30)).await;
        let reserved = hosts.clone();
        let admitted =
            tokio::spawn(async move { reserved.resolve("shared.example", 3001, ResolverAdmit::Reserved).await });

        assert!(matches!(admitted.await.unwrap(), HostLookup::Found(_)));
        assert!(matches!(waiting.await.unwrap(), HostLookup::Found(_)));
        assert_eq!(calls.load(Ordering::SeqCst), 2);

        release_tx.send(()).unwrap();
        let _ = holding.await.unwrap();
    }

    #[tokio::test]
    async fn a_caller_past_its_deadline_returns_before_the_lookup_finishes() {
        let calls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&calls);
        let (release_tx, release_rx) = mpsc::channel::<()>();
        let release_rx = Arc::new(std::sync::Mutex::new(release_rx));
        let hosts = gate(
            ManualClock::new(),
            std::time::Duration::from_millis(400),
            std::time::Duration::from_secs(60),
            GENERAL_SLOTS,
            RESERVED_SLOTS,
            move |_, _| {
                seen.fetch_add(1, Ordering::SeqCst);
                let _ = release_rx.lock().unwrap_or_else(|err| err.into_inner()).recv();
                found()
            },
        );
        let caller = hosts.clone();
        let early = tokio::spawn(async move { caller.resolve("slow.example", 3001, ResolverAdmit::General).await });
        wait_until(&calls, 1).await;
        let early = tokio::time::timeout(std::time::Duration::from_secs(2), early)
            .await
            .expect("a caller returns when its deadline passes")
            .unwrap();
        assert!(matches!(early, HostLookup::Failed { reason, .. } if reason == TIMEOUT_REASON));
        release_tx.send(()).unwrap();
        let later = tokio::time::timeout(std::time::Duration::from_secs(2), async {
            loop {
                let result = hosts.resolve("slow.example", 3001, ResolverAdmit::General).await;
                if matches!(result, HostLookup::Found(_)) && calls.load(Ordering::SeqCst) == 1 {
                    return result;
                }
                if calls.load(Ordering::SeqCst) > 1 {
                    return result;
                }
                tokio::time::sleep(std::time::Duration::from_millis(10)).await;
            }
        })
        .await
        .unwrap();
        assert!(matches!(later, HostLookup::Found(_)));
        assert_eq!(calls.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn production_limits_are_eight_general_two_reserved_three_seconds_and_sixty() {
        assert_eq!(GENERAL_SLOTS, 8);
        assert_eq!(RESERVED_SLOTS, 2);
        assert_eq!(LOOKUP_DEADLINE, std::time::Duration::from_secs(3));
        assert_eq!(amaru_ouroboros::HOST_LOOKUP_TTL, std::time::Duration::from_secs(60));
    }

    async fn wait_until(calls: &AtomicUsize, n: usize) {
        tokio::time::timeout(std::time::Duration::from_secs(2), async {
            while calls.load(Ordering::SeqCst) < n {
                tokio::time::sleep(std::time::Duration::from_millis(5)).await;
            }
        })
        .await
        .expect("lookup started");
    }
}
