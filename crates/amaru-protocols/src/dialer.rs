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

//! Outbound dials for peer selection.
//!
//! [`DialerMsg::Dial`] starts at most one dial per peer. The addresses of that dial are
//! tried in order. The next address starts when the current one fails, and also while it
//! is still open, 250ms after the attempt began. The first success is handed to the
//! manager. A later success of the same dial closes its socket. [`DialerMsg::Cancel`]
//! drops a queued dial, or marks a running connect cancelled.
//!
//! At most [`DEFAULT_PARALLEL_CONNECTION`] attempts run at once, across every dial. A
//! connect that runs longer than [`DEFAULT_CONNECTION_TIMEOUT`] fails.

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    time::Duration,
};

use amaru_kernel::{Peer, PeerCandidate};
use amaru_observability::{debug, info};
use amaru_ouroboros::ConnectionId;
use amaru_pure_stage::{Effects, Instant, ScheduleId, StageRef};

use crate::{
    manager::ManagerMessage,
    network_effects::{ConnectError, Network, NetworkOps},
    peer_tracking_effects::PeerTrack,
};

/// Maximum number of concurrent outbound connection attempts.
pub const DEFAULT_PARALLEL_CONNECTION: usize = 10;

/// How long an attempt may run before the next address is started beside it.
const HAPPY_EYEBALLS: Duration = Duration::from_millis(250);

/// How long one outbound TCP connect may run before it fails.
pub const DEFAULT_CONNECTION_TIMEOUT: Duration = Duration::from_secs(2);

/// One outbound attempt. Minted by peer selection and echoed on the outcome.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize)]
pub struct DialId(u64);

impl DialId {
    pub const fn new(raw: u64) -> Self {
        Self(raw)
    }

    pub const fn raw(self) -> u64 {
        self.0
    }
}

/// What peer selection hears when a dial it started has finished.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum DialReport {
    Established {
        id: DialId,
        /// The address that connected. Later alternatives are not this peer.
        peer: Peer,
        conn_id: ConnectionId,
    },
    Failed {
        id: DialId,
    },
    /// The attempt was cancelled before it was handed to the manager.
    Dropped {
        id: DialId,
    },
}

/// Messages handled by the dialer stage.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum DialerMsg {
    /// Start a dial. `peer` is tried first, then `alternatives` in order.
    /// A peer that is already dialing is dropped. A peer whose cancelled
    /// connect is still running is taken over by that connect.
    Dial { id: DialId, peer: Peer, alternatives: Vec<Peer> },
    /// Drop a queued dial, or mark a running connect cancelled.
    Cancel(Peer),
    /// A worker finished a connection attempt and is idle again.
    WorkerDone { head: Peer, peer: Peer, result: Result<ConnectionId, ConnectError>, worker: StageRef<DialJob> },
    /// The stagger timer fired. `generation` is the attempt that armed it.
    Next { head: Peer, generation: u64 },
}

/// One outbound connect. `head` is the peer selection dialled. `peer` is the address
/// this attempt opens.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DialJob {
    head: Peer,
    peer: Peer,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct PeerDial {
    wanted: bool,
    id: DialId,
    /// Addresses not started yet, in the order they should be tried.
    rest: VecDeque<Peer>,
    /// Connects that have started and have not finished.
    open: BTreeSet<Peer>,
    /// The timer that starts the next address while an earlier one is still open.
    stagger: Option<ScheduleId>,
    /// The attempt that armed `stagger`. A timer already queued for an older attempt
    /// carries the previous value and must not start another address.
    stagger_gen: u64,
    /// An outcome was already reported for this dial.
    settled: bool,
    /// Connects left open by a dial this one replaced. Their result is not this dial's.
    superseded: BTreeSet<Peer>,
}

/// Worker pool, connect timeout, and one dial per peer.
#[derive(Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Dialer {
    manager: StageRef<ManagerMessage>,
    reports: StageRef<DialReport>,
    connection_timeout: Duration,
    /// How long an open attempt runs before the next address starts beside it.
    stagger_after: Duration,
    idle: Vec<StageRef<DialJob>>,
    deferred: VecDeque<DialJob>,
    workers_created: usize,
    /// One dial per peer.
    dials: BTreeMap<Peer, PeerDial>,
}

impl Dialer {
    pub fn new(connection_timeout: Duration, manager: StageRef<ManagerMessage>, reports: StageRef<DialReport>) -> Self {
        Self::with_stagger(connection_timeout, manager, reports, HAPPY_EYEBALLS)
    }

    fn with_stagger(
        connection_timeout: Duration,
        manager: StageRef<ManagerMessage>,
        reports: StageRef<DialReport>,
        stagger_after: Duration,
    ) -> Self {
        Self {
            manager,
            reports,
            connection_timeout,
            stagger_after,
            idle: Vec::new(),
            deferred: VecDeque::new(),
            workers_created: 0,
            dials: BTreeMap::new(),
        }
    }

    fn in_flight(&self) -> usize {
        self.workers_created - self.idle.len()
    }

    fn on_dial(&mut self, id: DialId, peer: Peer, alternatives: Vec<Peer>) -> Option<DialReport> {
        if let Some(dial) = self.dials.get(&peer)
            && dial.wanted
        {
            info!(protocols::manager::peer::CONNECT_DISCARDED, peer, reason = "already_connected_or_scheduled");
            return None;
        }
        // An address another dial already has is skipped. This head being that other
        // dial is the whole dial: selection is told, instead of waiting out the
        // lost-dial timer. A cancelled connect of this same head is taken over below.
        if self.dial_head(&peer).is_some_and(|head| head != peer) {
            info!(protocols::manager::peer::CONNECT_DISCARDED, peer, reason = "already_connected_or_scheduled");
            return Some(DialReport::Dropped { id });
        }
        let wanted_alts: BTreeSet<Peer> = alternatives.iter().copied().filter(|alt| *alt != peer).collect();
        let own = self.dials.get(&peer);
        let own_open = own.map(|dial| dial.open.clone()).unwrap_or_default();
        let own_superseded = own.map(|dial| dial.superseded.clone()).unwrap_or_default();
        let mut rest = VecDeque::new();
        for alt in alternatives {
            if alt == peer || rest.contains(&alt) || own_open.contains(&alt) || own_superseded.contains(&alt) {
                continue;
            }
            // An address this dial already has queued is still part of the new attempt.
            // An address another dial owns is left alone.
            if self.dial_head(&alt).is_some_and(|head| head != peer) {
                continue;
            }
            rest.push_back(alt);
        }
        // A connect this attempt no longer lists must not start from the previous queue.
        self.deferred.retain(|job| job.head != peer || job.peer == peer || wanted_alts.contains(&job.peer));
        // A cancelled connect that is still open is taken over. An address this dial
        // does not want is closed when it finishes, and the head is queued when it is
        // not already connecting. An address the new attempt lists stays open, including
        // one an earlier attempt had already given up.
        let start_head = if let Some(dial) = self.dials.get_mut(&peer) {
            dial.wanted = true;
            dial.id = id;
            dial.settled = false;
            let reclaim: Vec<Peer> =
                dial.superseded.iter().copied().filter(|addr| wanted_alts.contains(addr)).collect();
            for addr in reclaim {
                dial.superseded.remove(&addr);
                dial.open.insert(addr);
            }
            let abandoned: Vec<Peer> =
                dial.open.iter().copied().filter(|addr| *addr != peer && !wanted_alts.contains(addr)).collect();
            for addr in abandoned {
                dial.open.remove(&addr);
                dial.superseded.insert(addr);
            }
            dial.rest = std::mem::take(&mut rest);
            Some(!dial.open.contains(&peer))
        } else {
            None
        };
        if let Some(start_head) = start_head {
            if start_head && !self.deferred.iter().any(|job| job.head == peer && job.peer == peer) {
                self.deferred.push_back(DialJob { head: peer, peer });
            }
            return None;
        }
        info!(protocols::manager::peer::CONNECT, peer);
        self.dials.insert(
            peer,
            PeerDial {
                wanted: true,
                id,
                rest,
                open: BTreeSet::new(),
                stagger: None,
                stagger_gen: 0,
                settled: false,
                superseded: BTreeSet::new(),
            },
        );
        self.deferred.push_back(DialJob { head: peer, peer });
        None
    }

    /// `peer` is the head of a dial, an address it has open, or one it still has to try.
    fn dial_head(&self, peer: &Peer) -> Option<Peer> {
        if self.dials.contains_key(peer) {
            return Some(*peer);
        }
        if let Some(job) = self.deferred.iter().find(|job| job.peer == *peer) {
            return Some(job.head);
        }
        self.dials.iter().find_map(|(head, dial)| {
            (dial.open.contains(peer) || dial.rest.iter().any(|alt| alt == peer) || dial.superseded.contains(peer))
                .then_some(*head)
        })
    }

    async fn on_cancel(&mut self, peer: Peer, eff: &Effects<DialerMsg>) {
        let Some(head) = self.dial_head(&peer) else { return };
        let Some((idle, id)) =
            self.dials.get(&head).map(|dial| (dial.open.is_empty() && dial.superseded.is_empty(), dial.id))
        else {
            return;
        };
        self.clear_stagger(head, eff).await;
        // A queued next address is part of this dial. Drop it whether or not a connect is open.
        self.deferred.retain(|job| job.head != head);
        if idle {
            self.dials.remove(&head);
            self.report(DialReport::Dropped { id }, eff).await;
            return;
        }
        if let Some(dial) = self.dials.get_mut(&head) {
            dial.wanted = false;
            dial.rest.clear();
        }
    }

    async fn on_worker_done(
        &mut self,
        head: Peer,
        peer: Peer,
        result: Result<ConnectionId, ConnectError>,
        worker: StageRef<DialJob>,
        eff: &Effects<DialerMsg>,
    ) {
        self.idle.push(worker);
        self.finish_selection(head, peer, result, eff).await;
    }

    async fn finish_selection(
        &mut self,
        head: Peer,
        peer: Peer,
        result: Result<ConnectionId, ConnectError>,
        eff: &Effects<DialerMsg>,
    ) {
        let Some(dial) = self.dials.get_mut(&head) else {
            if let Ok(conn_id) = result {
                reset_socket(eff, peer, conn_id).await;
            }
            return;
        };
        dial.open.remove(&peer);
        if dial.superseded.remove(&peer) {
            if let Ok(conn_id) = result {
                close_socket(eff, peer, conn_id).await;
            }
            return;
        }
        let wanted = dial.wanted;
        let settled = dial.settled;
        let id = dial.id;
        match result {
            Ok(conn_id) if wanted && !settled => {
                dial.settled = true;
                dial.rest.clear();
                self.clear_stagger(head, eff).await;
                eff.send(&self.manager, ManagerMessage::Dialed(peer, conn_id)).await;
                self.report(DialReport::Established { id, peer, conn_id }, eff).await;
            }
            Ok(conn_id) => {
                // A success we are not handing over is a loser, or a dial that was cancelled.
                // Reset drops it without a graceful close. It is not a connect failure.
                reset_socket(eff, peer, conn_id).await;
            }
            Err(err) if wanted && !settled => {
                info!(protocols::manager::peer::CONNECT_FAILED, peer, error = err.to_string());
                record_connect_failed(eff, peer).await;
                // A failure starts the next address at once, including "no route to host"
                // and "network unreachable". The 250ms timer covers an attempt that is
                // still open.
                self.clear_stagger(head, eff).await;
                self.queue_next(head);
            }
            Err(_) => {}
        }
    }

    /// The timer fired. Start the next address if this dial is still trying.
    ///
    /// A failure can leave the previous timer already queued. That delivery belongs to
    /// the attempt that failed. Clearing the timer armed for the attempt just started
    /// would drop its 250ms gap and start the address after it immediately.
    fn on_next(&mut self, head: Peer, generation: u64) {
        let current =
            self.dials.get(&head).is_some_and(|dial| dial.stagger.is_some() && dial.stagger_gen == generation);
        if !current {
            return;
        }
        if let Some(dial) = self.dials.get_mut(&head) {
            dial.stagger = None;
        }
        // The timer belongs to an attempt that is already open. A head still waiting
        // for a connection slot has not started, so its next address waits with it.
        let proceed = self
            .dials
            .get(&head)
            .is_some_and(|dial| dial.wanted && !dial.settled && !dial.rest.is_empty() && !dial.open.is_empty());
        if proceed {
            self.queue_next(head);
        }
    }

    fn queue_next(&mut self, head: Peer) {
        // An earlier address for this dial is queued and has not started. Leave the
        // following address where it is until that attempt is open.
        if self.waiting_to_start(head) {
            return;
        }
        loop {
            let Some(next) = self.dials.get_mut(&head).and_then(|dial| dial.rest.pop_front()) else { return };
            let already = self.deferred.iter().any(|job| job.head == head && job.peer == next)
                || self.dials.get(&head).is_some_and(|dial| dial.open.contains(&next));
            if !already {
                self.deferred.push_back(DialJob { head, peer: next });
                return;
            }
        }
    }

    async fn clear_stagger(&mut self, head: Peer, eff: &Effects<DialerMsg>) {
        let pending = self.dials.get_mut(&head).and_then(|dial| dial.stagger.take());
        if let Some(id) = pending {
            eff.cancel_schedule(id).await;
        }
    }

    /// An address of `head` is queued and has not been given a connection slot.
    fn waiting_to_start(&self, head: Peer) -> bool {
        self.deferred.iter().any(|job| job.head == head)
    }

    async fn arm_stagger(&mut self, head: Peer, eff: &Effects<DialerMsg>) {
        let arm = self.dials.get(&head).is_some_and(|dial| {
            dial.wanted && !dial.settled && !dial.rest.is_empty() && dial.stagger.is_none() && !dial.open.is_empty()
        }) && !self.waiting_to_start(head);
        if !arm {
            return;
        }
        let Some(generation) = self.dials.get_mut(&head).map(|dial| {
            dial.stagger_gen = dial.stagger_gen.wrapping_add(1);
            dial.stagger_gen
        }) else {
            return;
        };
        let delay = self.stagger_after;
        let id = eff.schedule_after(DialerMsg::Next { head, generation }, delay).await;
        if let Some(dial) = self.dials.get_mut(&head) {
            dial.stagger = Some(id);
        }
    }

    /// Report once when every address has finished and none is waiting to start.
    async fn finish_if_idle(&mut self, head: Peer, eff: &Effects<DialerMsg>) {
        let Some(dial) = self.dials.get(&head) else { return };
        if !dial.open.is_empty()
            || !dial.rest.is_empty()
            || !dial.superseded.is_empty()
            || self.deferred.iter().any(|job| job.head == head)
        {
            return;
        }
        let id = dial.id;
        let wanted = dial.wanted;
        let settled = dial.settled;
        self.clear_stagger(head, eff).await;
        self.dials.remove(&head);
        if settled {
            return;
        }
        let report = if wanted { DialReport::Failed { id } } else { DialReport::Dropped { id } };
        self.report(report, eff).await;
    }

    async fn report(&self, report: DialReport, eff: &Effects<DialerMsg>) {
        if self.reports.is_blackhole() {
            return;
        }
        eff.send(&self.reports, report).await;
    }

    /// Returns whether a connect was started. A job for a dial that has already settled
    /// or been cancelled is discarded so the caller can finish that dial.
    async fn start(&mut self, job: DialJob, eff: &Effects<DialerMsg>) -> bool {
        if !self.dials.get(&job.head).is_some_and(|dial| dial.wanted && !dial.settled) {
            return false;
        }
        let head = job.head;
        if let Some(dial) = self.dials.get_mut(&head) {
            dial.open.insert(job.peer);
        }
        // The next address is timed from this attempt's start, before the worker runs.
        self.arm_stagger(head, eff).await;
        if let Some(worker) = self.idle.pop() {
            eff.send(&worker, job).await;
        } else {
            let name = format!("connect-worker-{}", self.workers_created);
            let build = eff.stage(name, worker_stage).await;
            let worker = eff.wire_up(build, Worker::new(eff.me(), self.connection_timeout)).await;
            self.workers_created += 1;
            eff.send(&worker, job).await;
        }
        true
    }

    /// Start queued peers while a connection slot is free.
    async fn pump(&mut self, eff: &Effects<DialerMsg>) {
        let mut skipped = Vec::new();
        while self.in_flight() < DEFAULT_PARALLEL_CONNECTION
            && let Some(job) = self.deferred.pop_front()
        {
            let head = job.head;
            if !self.start(job, eff).await {
                skipped.push(head);
            }
        }
        for head in skipped {
            self.finish_if_idle(head, eff).await;
        }
    }
}

/// Dialer stage: one dial per peer, a bounded worker pool, and handover to the manager.
pub async fn stage(mut state: Dialer, msg: DialerMsg, eff: Effects<DialerMsg>) -> Dialer {
    let head = match msg {
        DialerMsg::Dial { id, peer, alternatives } => {
            if let Some(report) = state.on_dial(id, peer, alternatives) {
                state.report(report, &eff).await;
            }
            // A takeover that kept the head's connect still has to time the next address.
            state.arm_stagger(peer, &eff).await;
            Some(peer)
        }
        DialerMsg::Cancel(peer) => {
            state.on_cancel(peer, &eff).await;
            None
        }
        DialerMsg::WorkerDone { head, peer, result, worker } => {
            state.on_worker_done(head, peer, result, worker, &eff).await;
            Some(head)
        }
        DialerMsg::Next { head, generation } => {
            state.on_next(head, generation);
            Some(head)
        }
    };
    state.pump(&eff).await;
    if let Some(head) = head {
        state.finish_if_idle(head, &eff).await;
    }
    state
}

async fn reset_socket(eff: &Effects<DialerMsg>, peer: Peer, conn_id: ConnectionId) {
    if let Err(err) = Network::new(eff).reset(conn_id).await {
        debug!(protocols::manager::peer::CLOSE_FAILED, peer, error = err.to_string());
    }
}

async fn record_connect_failed(eff: &Effects<DialerMsg>, peer: Peer) {
    let at: Instant = eff.clock().await;
    PeerTrack::new(eff).record_connect_failed(PeerCandidate::from(peer), at).await;
}

#[derive(Debug, PartialEq, serde::Serialize, serde::Deserialize)]
struct Worker {
    connector: StageRef<DialerMsg>,
    connection_timeout: Duration,
}

impl Worker {
    fn new(connector: StageRef<DialerMsg>, connection_timeout: Duration) -> Self {
        Self { connector, connection_timeout }
    }
}

async fn worker_stage(state: Worker, job: DialJob, eff: Effects<DialJob>) -> Worker {
    let DialJob { head, peer } = job;
    let result = Network::new(&eff).connect(peer, state.connection_timeout).await;
    eff.send(&state.connector, DialerMsg::WorkerDone { head, peer, result, worker: eff.me() }).await;
    state
}

pub fn register_deserializers() -> amaru_pure_stage::DeserializerGuards {
    use amaru_pure_stage::register_data_deserializer;
    vec![
        register_data_deserializer::<Dialer>().boxed(),
        register_data_deserializer::<DialerMsg>().boxed(),
        register_data_deserializer::<DialJob>().boxed(),
        register_data_deserializer::<Worker>().boxed(),
    ]
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, Mutex};

    use amaru_ouroboros::PeerTrackingResource;
    use amaru_pure_stage::{
        Effect, StageGraph,
        simulation::{Run, SimulationBuilder, running::OverrideResult},
        stage_ref::StageStateRef,
    };

    use super::*;
    use crate::{
        network_effects::{ConnectEffect, ConnectError, ResetEffect},
        peer_tracking::InMemoryPeerTracking,
        peer_tracking_effects::RecordConnectFailedEffect,
    };

    fn setup_connector(
        timeout: Duration,
    ) -> (SimulationBuilder, StageStateRef<DialerMsg, Dialer>, amaru_pure_stage::Receiver<ManagerMessage>) {
        let mut network = SimulationBuilder::default().with_mailbox_size(64);
        let (manager_out, rx) = network.output::<ManagerMessage>("manager", 64);
        let connector = network.stage("connector", stage);
        let connector =
            network.wire_up(connector, Dialer::new(timeout, manager_out, amaru_pure_stage::StageRef::blackhole()));
        (network, connector, rx)
    }

    fn install_tracking(network: &mut SimulationBuilder) -> Arc<InMemoryPeerTracking> {
        let recorder = Arc::new(InMemoryPeerTracking::new());
        network.resources().put::<PeerTrackingResource>(recorder.clone());
        recorder
    }

    #[test]
    fn runs_connects_in_parallel_up_to_pool_limit() {
        let timeout = Duration::from_secs(10);
        let (network, connector, _rx) = setup_connector(timeout);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());

        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );

        let peers: Vec<_> = (0..DEFAULT_PARALLEL_CONNECTION + 1).map(|i| Peer::for_test(3000 + i as u16)).collect();

        for &peer in &peers {
            running.enqueue_msg(&connector, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        }

        let mut workers = Vec::new();
        for _ in 0..DEFAULT_PARALLEL_CONNECTION {
            running.run(Run::skip_wakeups()).assert_breakpoint("connect");
            {
                let hit = running.breakpoint_effect();
                let Effect::External { at_stage, effect } = hit.effect() else {
                    panic!("expected ConnectEffect, got {:?}", hit.effect());
                };
                assert!(effect.is::<ConnectEffect>(), "expected ConnectEffect, got {effect:?}");
                workers.push(at_stage.clone());
            }
        }

        // Pool is full: the dialer queued the 11th peer; 10 workers are mid-connect.
        running
            .run(Run::skip_wakeups())
            .assert_busy((0..DEFAULT_PARALLEL_CONNECTION).map(|i| format!("connect-worker-{i}")));

        let state = running.get_state(&connector).expect("dialer idle after dispatching");
        assert_eq!(state.deferred.len(), 1);
        assert_eq!(state.deferred.front().map(|job| job.peer), Some(peers[DEFAULT_PARALLEL_CONNECTION]));
        assert_eq!(state.workers_created, DEFAULT_PARALLEL_CONNECTION);
        assert!(state.idle.is_empty());
        assert_eq!(workers.len(), DEFAULT_PARALLEL_CONNECTION);

        // Complete one worker: the pending peer should get a worker and hit connect.
        let worker_name = workers.remove(0);
        running.complete_external(&worker_name, Ok::<ConnectionId, ConnectError>(ConnectionId::initial()));

        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, effect } = hit.effect() else {
                panic!("expected ConnectEffect, got {:?}", hit.effect());
            };
            let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
            assert_eq!(got, &ConnectEffect { peer: peers[DEFAULT_PARALLEL_CONNECTION], timeout });
            assert!(at_stage.as_str().starts_with("connect-worker-"));
        }
    }

    #[test]
    fn a_successful_connect_is_handed_over() {
        let timeout = Duration::from_secs(10);
        let (mut network, dialer, mut rx) = setup_connector(timeout);
        let recorder = install_tracking(&mut network);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        let conn_id = ConnectionId::initial();
        running.override_external_effect::<ConnectEffect>(usize::MAX, move |_| OverrideResult::handled(Ok(conn_id)));

        let peer = Peer::for_test(4100);
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        running.run(Run::skip_and_resolve()).assert_idle();

        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(peer, conn_id)]);
        assert!(recorder.connect_failures().is_empty());
        let state = running.get_state(&dialer).expect("dialer idle");
        assert!(state.dials.is_empty());
        assert_eq!(state.idle.len(), 1);
        assert!(state.deferred.is_empty());
    }

    #[test]
    fn a_failed_connect_is_recorded_once_and_sends_nothing() {
        let timeout = Duration::from_secs(10);
        let (mut network, dialer, mut rx) = setup_connector(timeout);
        let recorder = install_tracking(&mut network);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.override_external_effect::<ConnectEffect>(usize::MAX, |effect| {
            OverrideResult::handled(Err(ConnectError::new(effect.peer, "refused")))
        });

        let peer = Peer::for_test(4101);
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        running.run(Run::skip_and_resolve()).assert_idle();

        assert!(rx.drain().next().is_none());
        assert_eq!(recorder.connect_failures().len(), 1);
        assert_eq!(recorder.connect_failures()[0].0, PeerCandidate::from(peer));
        let state = running.get_state(&dialer).expect("dialer idle");
        assert!(state.dials.is_empty());
    }

    #[test]
    fn a_cancelled_queued_dial_never_connects() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, _rx) = setup_connector(timeout);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );

        let peers: Vec<_> = (0..DEFAULT_PARALLEL_CONNECTION + 1).map(|i| Peer::for_test(4200 + i as u16)).collect();
        let queued = peers[DEFAULT_PARALLEL_CONNECTION];
        for &peer in &peers {
            running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        }
        for _ in 0..DEFAULT_PARALLEL_CONNECTION {
            running.run(Run::skip_wakeups()).assert_breakpoint("connect");
            drop(running.breakpoint_effect());
        }
        running
            .run(Run::skip_wakeups())
            .assert_busy((0..DEFAULT_PARALLEL_CONNECTION).map(|i| format!("connect-worker-{i}")));

        let state = running.get_state(&dialer).expect("dialer idle after dispatching");
        assert_eq!(state.deferred.front().map(|job| job.peer), Some(queued));

        running.enqueue_msg(&dialer, [DialerMsg::Cancel(queued)]);
        running.run(Run::skip_wakeups());
        let state = running.get_state(&dialer).expect("dialer idle after cancel");
        assert!(state.deferred.iter().all(|job| job.peer != queued));
        assert!(!state.dials.contains_key(&queued));
    }

    #[test]
    fn a_cancelled_connect_resets_the_socket_and_records_nothing() {
        let timeout = Duration::from_secs(10);
        let (mut network, dialer, mut rx) = setup_connector(timeout);
        let recorder = install_tracking(&mut network);
        let closed: Arc<Mutex<Vec<ConnectionId>>> = Arc::default();
        let seen = closed.clone();
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );
        running.override_external_effect::<ResetEffect>(usize::MAX, move |effect| {
            seen.lock().expect("reset sockets").push(effect.conn);
            OverrideResult::handled(Ok(()))
        });

        let peer = Peer::for_test(4300);
        let conn_id = ConnectionId::initial();
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.run(Run::skip_wakeups());
        running.enqueue_msg(&dialer, [DialerMsg::Cancel(peer)]);
        running.run(Run::skip_wakeups());
        let state = running.get_state(&dialer).expect("dialer idle while the socket is open");
        assert!(state.dials.get(&peer).is_some_and(|dial| !dial.wanted));
        running.complete_external(&worker, Ok::<ConnectionId, ConnectError>(conn_id));
        running.run(Run::skip_and_resolve()).assert_idle();

        assert!(rx.drain().next().is_none());
        assert!(recorder.connect_failures().is_empty());
        assert_eq!(*closed.lock().expect("reset sockets"), vec![conn_id]);
    }

    #[test]
    fn a_later_success_is_reset() {
        let timeout = Duration::from_secs(10);
        let mut network = SimulationBuilder::default().with_mailbox_size(64);
        let (manager_out, mut rx) = network.output::<ManagerMessage>("manager", 64);
        let connector = network.stage("connector", stage);
        let dialer = network.wire_up(
            connector,
            Dialer::with_stagger(timeout, manager_out, amaru_pure_stage::StageRef::blackhole(), Duration::ZERO),
        );
        let reset: Arc<Mutex<Vec<ConnectionId>>> = Arc::default();
        let seen = reset.clone();
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.override_external_effect::<ResetEffect>(usize::MAX, move |effect| {
            seen.lock().expect("reset sockets").push(effect.conn);
            OverrideResult::handled(Ok(()))
        });

        let first = Peer::for_test(4600);
        let second = Peer::for_test(4601);
        let mut ids = ConnectionId::initial();
        let winner = ids.get_and_increment();
        let loser = ids.get_and_increment();
        running.override_external_effect::<ConnectEffect>(usize::MAX, move |effect| {
            let conn_id = if effect.peer == first { winner } else { loser };
            OverrideResult::handled(Ok(conn_id))
        });
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: vec![second] }]);
        running.run(Run::skip_and_resolve()).assert_idle();

        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(first, winner)]);
        assert_eq!(*reset.lock().expect("reset sockets"), vec![loser]);
        assert!(running.get_state(&dialer).expect("dialer idle").dials.is_empty());
    }

    #[test]
    fn a_dial_takes_over_a_cancelled_connect() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, mut rx) = setup_connector(timeout);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );

        let peer = Peer::for_test(4301);
        let conn_id = ConnectionId::initial();
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.run(Run::skip_wakeups());
        running.enqueue_msg(
            &dialer,
            [DialerMsg::Cancel(peer), DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }],
        );
        running.run(Run::skip_wakeups());
        let state = running.get_state(&dialer).expect("dialer idle while the socket is open");
        assert!(state.dials.get(&peer).is_some_and(|dial| dial.wanted && dial.open.contains(&peer)));
        running.complete_external(&worker, Ok::<ConnectionId, ConnectError>(conn_id));
        running.run(Run::skip_and_resolve()).assert_idle();

        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(peer, conn_id)]);
    }

    #[test]
    fn a_duplicate_dial_is_dropped() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, mut rx) = setup_connector(timeout);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );

        let peer = Peer::for_test(4302);
        let conn_id = ConnectionId::initial();
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.run(Run::skip_wakeups());
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        running.run(Run::skip_wakeups());
        let state = running.get_state(&dialer).expect("dialer idle while the socket is open");
        assert_eq!(state.dials.len(), 1);
        assert!(state.deferred.is_empty());
        running.complete_external(&worker, Ok::<ConnectionId, ConnectError>(conn_id));
        running.run(Run::skip_and_resolve()).assert_idle();

        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(peer, conn_id)]);
    }

    #[test]
    fn an_unreachable_address_is_skipped_for_the_next_one() {
        let timeout = Duration::from_secs(10);
        let (mut network, dialer, mut rx) = setup_connector(timeout);
        let recorder = install_tracking(&mut network);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        let first = Peer::for_test(4400);
        let second = Peer::for_test(4401);
        let conn_id = ConnectionId::initial();
        running.override_external_effect::<ConnectEffect>(usize::MAX, move |effect| {
            if effect.peer == first {
                OverrideResult::handled(Err(ConnectError::new(effect.peer, "network unreachable")))
            } else {
                OverrideResult::handled(Ok(conn_id))
            }
        });

        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: vec![second] }]);
        running.run(Run::skip_and_resolve()).assert_idle();

        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(second, conn_id)]);
        assert_eq!(recorder.connect_failures().len(), 1);
        assert_eq!(recorder.connect_failures()[0].0, PeerCandidate::from(first));
        let state = running.get_state(&dialer).expect("dialer idle");
        assert!(state.dials.is_empty());
    }

    #[test]
    fn every_address_is_recorded_when_none_connect() {
        let timeout = Duration::from_secs(10);
        let (mut network, dialer, mut rx) = setup_connector(timeout);
        let recorder = install_tracking(&mut network);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.override_external_effect::<ConnectEffect>(usize::MAX, |effect| {
            let reason = if effect.peer == Peer::for_test(4402) { "no route to host" } else { "refused" };
            OverrideResult::handled(Err(ConnectError::new(effect.peer, reason)))
        });

        let first = Peer::for_test(4402);
        let second = Peer::for_test(4403);
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: vec![second] }]);
        running.run(Run::skip_and_resolve()).assert_idle();

        assert!(rx.drain().next().is_none());
        let failed: Vec<_> = recorder.connect_failures().into_iter().map(|(peer, _)| peer).collect();
        assert_eq!(failed, vec![PeerCandidate::from(first), PeerCandidate::from(second)]);
        let state = running.get_state(&dialer).expect("dialer idle");
        assert!(state.dials.is_empty());
    }

    #[test]
    fn the_next_address_starts_while_the_first_is_still_connecting() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, _rx) = setup_connector(timeout);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );
        let first = Peer::for_test(4500);
        let second = Peer::for_test(4501);
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: vec![second] }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let started = running.now();
        assert_eq!(running.next_wakeup(), Some(started + HAPPY_EYEBALLS));
        // The worker is waiting on the first connect. Firing the stagger starts the next one.
        running.interpret_breakpoint();
        assert!(running.skip_to_next_wakeup(Some(started + HAPPY_EYEBALLS)));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        {
            let hit = running.breakpoint_effect();
            let Effect::External { effect, .. } = hit.effect() else { panic!("expected connect effect") };
            let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
            assert_eq!(got.peer, second);
        }
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());
        let state = running.get_state(&dialer).expect("dialer");
        let dial = state.dials.get(&first).expect("dial kept");
        assert!(dial.open.contains(&first));
        assert!(dial.open.contains(&second));
        assert!(!dial.rest.contains(&second));
    }

    /// The failure and the 250ms timer meet inside one turn. The failure starts the next
    /// address. The timer that was already queued for the failed attempt must not start
    /// the one after it, and must not drop the gap armed for the address just started.
    #[test]
    fn a_queued_timer_from_the_failed_attempt_does_not_skip_the_gap() {
        let timeout = Duration::from_secs(10);
        let (mut network, dialer, _rx) = setup_connector(timeout);
        let recorder = install_tracking(&mut network);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );
        let first = Peer::for_test(4510);
        let second = Peer::for_test(4511);
        let third = Peer::for_test(4512);
        running.enqueue_msg(
            &dialer,
            [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: vec![second, third] }],
        );
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());
        let failed_generation =
            running.get_state(&dialer).expect("dialer").dials.get(&first).expect("dial").stagger_gen;
        running.complete_external(
            &worker,
            Err::<ConnectionId, ConnectError>(ConnectError::new(first, "connection refused")),
        );
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        {
            let hit = running.breakpoint_effect();
            let Effect::External { effect, .. } = hit.effect() else { panic!("expected connect effect") };
            let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
            assert_eq!(got.peer, second);
        }
        let started = running.now();
        assert_eq!(running.next_wakeup(), Some(started + HAPPY_EYEBALLS));
        running.interpret_breakpoint();
        running.enqueue_msg(&dialer, [DialerMsg::Next { head: first, generation: failed_generation }]);
        running.run(Run::skip_wakeups());

        let state = running.get_state(&dialer).expect("dialer");
        let dial = state.dials.get(&first).expect("dial kept");
        assert!(dial.open.contains(&second));
        assert!(!dial.open.contains(&third), "the failed attempt's timer started the address after the failure");
        assert!(dial.rest.contains(&third));
        assert!(dial.stagger.is_some(), "the gap for the address just started was dropped");
        assert_ne!(dial.stagger_gen, failed_generation);
        assert_eq!(running.next_wakeup(), Some(started + HAPPY_EYEBALLS));

        assert!(running.skip_to_next_wakeup(Some(started + HAPPY_EYEBALLS)));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let hit = running.breakpoint_effect();
        let Effect::External { effect, .. } = hit.effect() else { panic!("expected connect effect") };
        let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
        assert_eq!(got.peer, third);
        assert_eq!(recorder.connect_failures().len(), 1);
    }

    #[test]
    fn a_taken_over_dial_closes_an_address_it_no_longer_wants() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, mut rx) = setup_connector(timeout);
        let closed: Arc<Mutex<Vec<ConnectionId>>> = Arc::default();
        let seen = closed.clone();
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );
        running.override_external_effect::<CloseEffect>(usize::MAX, move |effect| {
            seen.lock().expect("closed sockets").push(effect.conn);
            OverrideResult::handled(Ok(()))
        });

        let first = Peer::for_test(4600);
        let second = Peer::for_test(4601);
        let mut ids = ConnectionId::initial();
        let first_conn = ids.get_and_increment();
        let second_conn = ids.get_and_increment();
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: vec![second] }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let first_worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        let started = running.now();
        running.interpret_breakpoint();
        assert!(running.skip_to_next_wakeup(Some(started + HAPPY_EYEBALLS)));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let second_worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, effect } = hit.effect() else { panic!("expected connect effect") };
            let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
            assert_eq!(got.peer, second);
            at_stage.clone()
        };
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());
        running.enqueue_msg(
            &dialer,
            [DialerMsg::Cancel(first), DialerMsg::Dial { id: DialId::new(2), peer: first, alternatives: Vec::new() }],
        );
        running.run(Run::skip_wakeups());

        running.complete_external(&second_worker, Ok::<ConnectionId, ConnectError>(second_conn));
        running.run(Run::skip_wakeups());
        assert!(rx.drain().next().is_none(), "the replaced address is not handed over");
        assert_eq!(*closed.lock().expect("closed sockets"), vec![second_conn]);

        running.complete_external(&first_worker, Ok::<ConnectionId, ConnectError>(first_conn));
        running.run(Run::skip_and_resolve()).assert_idle();
        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(first, first_conn)]);
    }

    #[test]
    fn a_redial_keeps_an_address_it_still_wants() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, mut rx) = setup_connector(timeout);
        let closed: Arc<Mutex<Vec<ConnectionId>>> = Arc::default();
        let seen = closed.clone();
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );
        running.override_external_effect::<CloseEffect>(usize::MAX, move |effect| {
            seen.lock().expect("closed sockets").push(effect.conn);
            OverrideResult::handled(Ok(()))
        });

        let first = Peer::for_test(4620);
        let second = Peer::for_test(4621);
        let mut ids = ConnectionId::initial();
        let second_conn = ids.get_and_increment();
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: vec![second] }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let started = running.now();
        running.interpret_breakpoint();
        assert!(running.skip_to_next_wakeup(Some(started + HAPPY_EYEBALLS)));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let second_worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());

        running.enqueue_msg(
            &dialer,
            [DialerMsg::Cancel(first), DialerMsg::Dial { id: DialId::new(2), peer: first, alternatives: vec![second] }],
        );
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&first).expect("taken over");
            assert!(dial.open.contains(&second), "the address this attempt still lists stays open");
            assert!(!dial.superseded.contains(&second));
        }

        running.complete_external(&second_worker, Ok::<ConnectionId, ConnectError>(second_conn));
        running.run(Run::skip_wakeups());
        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(second, second_conn)]);
        assert!(closed.lock().expect("closed sockets").is_empty());
    }

    #[test]
    fn a_redial_tries_a_new_address_while_the_head_is_open() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, _rx) = setup_connector(timeout);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );

        let first = Peer::for_test(4630);
        let third = Peer::for_test(4631);
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: Vec::new() }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());

        running.enqueue_msg(
            &dialer,
            [DialerMsg::Cancel(first), DialerMsg::Dial { id: DialId::new(2), peer: first, alternatives: vec![third] }],
        );
        running.run(Run::skip_wakeups());
        let started = running.now();
        assert!(running.skip_to_next_wakeup(Some(started + HAPPY_EYEBALLS)));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let hit = running.breakpoint_effect();
        let Effect::External { effect, .. } = hit.effect() else { panic!("expected connect effect") };
        let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
        assert_eq!(got.peer, third);
    }

    #[test]
    fn a_superseded_connect_is_not_handed_to_the_next_dial() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, mut rx) = setup_connector(timeout);
        let closed: Arc<Mutex<Vec<ConnectionId>>> = Arc::default();
        let seen = closed.clone();
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );
        running.override_external_effect::<CloseEffect>(usize::MAX, move |effect| {
            seen.lock().expect("closed sockets").push(effect.conn);
            OverrideResult::handled(Ok(()))
        });

        let first = Peer::for_test(4610);
        let second = Peer::for_test(4611);
        let mut ids = ConnectionId::initial();
        let first_conn = ids.get_and_increment();
        let second_conn = ids.get_and_increment();
        let third_conn = ids.get_and_increment();
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: vec![second] }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let first_worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        let started = running.now();
        running.interpret_breakpoint();
        assert!(running.skip_to_next_wakeup(Some(started + HAPPY_EYEBALLS)));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let second_worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());

        // Take over before either finishes. The address this attempt does not want
        // leaves `open` for `superseded` while the head is still connecting.
        running.enqueue_msg(
            &dialer,
            [DialerMsg::Cancel(first), DialerMsg::Dial { id: DialId::new(2), peer: first, alternatives: Vec::new() }],
        );
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&first).expect("taken over");
            assert!(dial.open.contains(&first));
            assert!(dial.superseded.contains(&second));
        }

        // The head wins while that address is still in flight. Dropping the dial here
        // would let the leftover success become the next attempt's winner.
        running.complete_external(&first_worker, Ok::<ConnectionId, ConnectError>(first_conn));
        running.run(Run::skip_wakeups());
        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(first, first_conn)]);
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&first).expect("dial kept while the old address is in flight");
            assert!(dial.settled);
            assert!(dial.superseded.contains(&second));
        }

        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(3), peer: first, alternatives: Vec::new() }]);
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&first).expect("the winning dial still owns the name");
            assert_eq!(dial.id, DialId::new(2));
        }

        running.complete_external(&second_worker, Ok::<ConnectionId, ConnectError>(second_conn));
        running.run(Run::skip_wakeups());
        assert!(rx.drain().next().is_none(), "the replaced address is not the new dial");
        assert_eq!(*closed.lock().expect("closed sockets"), vec![second_conn]);

        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(4), peer: first, alternatives: Vec::new() }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let third_worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.interpret_breakpoint();
        running.complete_external(&third_worker, Ok::<ConnectionId, ConnectError>(third_conn));
        running.run(Run::skip_and_resolve()).assert_idle();
        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(first, third_conn)]);
    }

    #[test]
    fn a_redial_reclaims_an_address_it_had_given_up() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, mut rx) = setup_connector(timeout);
        let closed: Arc<Mutex<Vec<ConnectionId>>> = Arc::default();
        let seen = closed.clone();
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );
        running.override_external_effect::<CloseEffect>(usize::MAX, move |effect| {
            seen.lock().expect("closed sockets").push(effect.conn);
            OverrideResult::handled(Ok(()))
        });

        let first = Peer::for_test(4640);
        let second = Peer::for_test(4641);
        let second_conn = ConnectionId::initial();
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: vec![second] }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let started = running.now();
        running.interpret_breakpoint();
        assert!(running.skip_to_next_wakeup(Some(started + HAPPY_EYEBALLS)));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let second_worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());

        running.enqueue_msg(
            &dialer,
            [DialerMsg::Cancel(first), DialerMsg::Dial { id: DialId::new(2), peer: first, alternatives: Vec::new() }],
        );
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&first).expect("given up");
            assert!(dial.superseded.contains(&second));
        }

        running.enqueue_msg(
            &dialer,
            [DialerMsg::Cancel(first), DialerMsg::Dial { id: DialId::new(3), peer: first, alternatives: vec![second] }],
        );
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&first).expect("reclaimed");
            assert!(dial.open.contains(&second), "the address this attempt lists is open again");
            assert!(!dial.superseded.contains(&second));
        }

        running.complete_external(&second_worker, Ok::<ConnectionId, ConnectError>(second_conn));
        running.run(Run::skip_wakeups());
        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(second, second_conn)]);
        assert!(closed.lock().expect("closed sockets").is_empty());
    }

    #[test]
    fn a_redial_keeps_an_address_still_waiting() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, _rx) = setup_connector(timeout);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );

        let first = Peer::for_test(4650);
        let second = Peer::for_test(4651);
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: vec![second] }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());

        running.enqueue_msg(
            &dialer,
            [DialerMsg::Cancel(first), DialerMsg::Dial { id: DialId::new(2), peer: first, alternatives: vec![second] }],
        );
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&first).expect("still waiting");
            assert!(dial.open.contains(&first));
            assert!(dial.rest.contains(&second));
            assert!(dial.stagger.is_some());
        }
    }

    #[test]
    fn a_deferred_head_does_not_start_its_next_address() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, _rx) = setup_connector(timeout);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );

        let fillers: Vec<_> = (0..DEFAULT_PARALLEL_CONNECTION).map(|i| Peer::for_test(4900 + i as u16)).collect();
        let head = Peer::for_test(4950);
        let alt = Peer::for_test(4951);
        for &peer in &fillers {
            running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        }
        let mut workers = Vec::new();
        for _ in 0..DEFAULT_PARALLEL_CONNECTION {
            running.run(Run::skip_wakeups()).assert_breakpoint("connect");
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            workers.push(at_stage.clone());
            running.interpret_breakpoint();
        }
        running.run(Run::skip_wakeups());

        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(2), peer: head, alternatives: vec![alt] }]);
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&head).expect("queued behind a full pool");
            assert!(dial.open.is_empty());
            assert!(dial.stagger.is_none(), "the next address waits until the head is connecting");
            assert!(state.deferred.iter().any(|job| job.peer == head));
            assert!(!state.deferred.iter().any(|job| job.peer == alt));
        }
        assert_eq!(running.next_wakeup(), None);

        let filler = workers.pop().expect("filler");
        running.complete_external(&filler, Ok::<ConnectionId, ConnectError>(ConnectionId::initial()));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let hit = running.breakpoint_effect();
        let Effect::External { effect, .. } = hit.effect() else { panic!("expected connect effect") };
        let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
        assert_eq!(got.peer, head);
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&head).expect("head started");
            assert!(dial.open.contains(&head));
            assert!(dial.stagger.is_some());
            assert!(!state.deferred.iter().any(|job| job.peer == alt));
        }
    }

    #[test]
    fn a_failed_attempt_leaves_the_address_after_a_queued_one() {
        let timeout = Duration::from_secs(10);
        let (mut network, dialer, _rx) = setup_connector(timeout);
        install_tracking(&mut network);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );
        running.override_external_effect::<RecordConnectFailedEffect>(usize::MAX, |_| OverrideResult::handled(()));

        let fillers: Vec<_> = (0..DEFAULT_PARALLEL_CONNECTION - 1).map(|i| Peer::for_test(5100 + i as u16)).collect();
        let head = Peer::for_test(5150);
        let queued = Peer::for_test(5151);
        let later = Peer::for_test(5152);
        for &peer in &fillers {
            running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        }
        for _ in 0..DEFAULT_PARALLEL_CONNECTION - 1 {
            running.run(Run::skip_wakeups()).assert_breakpoint("connect");
            running.interpret_breakpoint();
        }
        running.enqueue_msg(
            &dialer,
            [DialerMsg::Dial { id: DialId::new(2), peer: head, alternatives: vec![queued, later] }],
        );
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let started = running.now();
        let head_worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.interpret_breakpoint();
        assert!(running.skip_to_next_wakeup(Some(started + HAPPY_EYEBALLS)));
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&head).expect("head still open");
            assert!(dial.open.contains(&head));
            assert!(state.deferred.iter().any(|job| job.peer == queued));
            assert!(dial.rest.contains(&later));
            assert!(!state.deferred.iter().any(|job| job.peer == later));
        }

        running.complete_external(&head_worker, Err::<ConnectionId, ConnectError>(ConnectError::new(head, "refused")));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        {
            let hit = running.breakpoint_effect();
            let Effect::External { effect, .. } = hit.effect() else { panic!("expected connect effect") };
            let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
            assert_eq!(got.peer, queued);
        }
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&head).expect("queued address is open");
            assert!(dial.open.contains(&queued));
            assert!(dial.rest.contains(&later));
            assert!(dial.stagger.is_some(), "the following address waits out the gap");
            assert!(!state.deferred.iter().any(|job| job.peer == later));
        }
        let gap = running.now();
        assert_eq!(running.next_wakeup(), Some(gap + HAPPY_EYEBALLS));
    }

    #[test]
    fn a_redial_does_not_queue_past_a_head_still_waiting() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, _rx) = setup_connector(timeout);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );

        let fillers: Vec<_> = (0..DEFAULT_PARALLEL_CONNECTION - 2).map(|i| Peer::for_test(5200 + i as u16)).collect();
        let head = Peer::for_test(5250);
        let kept = Peer::for_test(5251);
        let later = Peer::for_test(5252);
        let extra = Peer::for_test(5253);
        for &peer in &fillers {
            running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        }
        let mut filler = None;
        for _ in 0..DEFAULT_PARALLEL_CONNECTION - 2 {
            running.run(Run::skip_wakeups()).assert_breakpoint("connect");
            if filler.is_none() {
                let hit = running.breakpoint_effect();
                let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
                filler = Some(at_stage.clone());
            }
            running.interpret_breakpoint();
        }
        let filler = filler.expect("filler");
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(2), peer: head, alternatives: vec![kept] }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let started = running.now();
        let head_worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.interpret_breakpoint();
        assert!(running.skip_to_next_wakeup(Some(started + HAPPY_EYEBALLS)));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        {
            let hit = running.breakpoint_effect();
            let Effect::External { effect, .. } = hit.effect() else { panic!("expected connect effect") };
            let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
            assert_eq!(got.peer, kept);
        }
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: extra, alternatives: Vec::new() }]);
        running.run(Run::skip_wakeups());
        running.override_external_effect::<RecordConnectFailedEffect>(usize::MAX, |_| OverrideResult::handled(()));
        running.complete_external(&head_worker, Err::<ConnectionId, ConnectError>(ConnectError::new(head, "refused")));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        {
            let hit = running.breakpoint_effect();
            let Effect::External { effect, .. } = hit.effect() else { panic!("expected connect effect") };
            let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
            assert_eq!(got.peer, extra, "the freed slot is taken before the redial");
        }
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());

        running.enqueue_msg(
            &dialer,
            [
                DialerMsg::Cancel(head),
                DialerMsg::Dial { id: DialId::new(3), peer: head, alternatives: vec![kept, later] },
            ],
        );
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&head).expect("taken over");
            assert!(dial.open.contains(&kept));
            assert!(state.deferred.iter().any(|job| job.peer == head));
            assert!(dial.rest.contains(&later));
            assert!(dial.stagger.is_none(), "the next address waits until the new head is connecting");
            assert!(!state.deferred.iter().any(|job| job.peer == later));
        }
        assert_eq!(running.next_wakeup(), None);

        running.complete_external(&filler, Ok::<ConnectionId, ConnectError>(ConnectionId::initial()));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        {
            let hit = running.breakpoint_effect();
            let Effect::External { effect, .. } = hit.effect() else { panic!("expected connect effect") };
            let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
            assert_eq!(got.peer, head);
        }
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer");
            let dial = state.dials.get(&head).expect("head started");
            assert!(dial.open.contains(&head));
            assert!(dial.rest.contains(&later));
            assert!(dial.stagger.is_some());
            assert!(!state.deferred.iter().any(|job| job.peer == later));
        }
    }

    #[test]
    fn a_settled_dial_releases_its_name() {
        let timeout = Duration::from_secs(10);
        let (network, dialer, mut rx) = setup_connector(timeout);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());
        running.breakpoint(
            "connect",
            |eff| matches!(eff, Effect::External { effect, .. } if effect.is::<ConnectEffect>()),
        );

        let fillers: Vec<_> = (0..DEFAULT_PARALLEL_CONNECTION - 1).map(|i| Peer::for_test(4700 + i as u16)).collect();
        let first = Peer::for_test(4800);
        let second = Peer::for_test(4801);
        let extra = Peer::for_test(4802);
        for &peer in &fillers {
            running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer, alternatives: Vec::new() }]);
        }
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: first, alternatives: vec![second] }]);
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(1), peer: extra, alternatives: Vec::new() }]);

        let mut workers = Vec::new();
        for _ in 0..DEFAULT_PARALLEL_CONNECTION {
            running.run(Run::skip_wakeups()).assert_breakpoint("connect");
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            workers.push(at_stage.clone());
        }
        running
            .run(Run::skip_wakeups())
            .assert_busy((0..DEFAULT_PARALLEL_CONNECTION).map(|i| format!("connect-worker-{i}")));

        let started = running.now();
        assert!(running.skip_to_next_wakeup(Some(started + HAPPY_EYEBALLS)));
        running
            .run(Run::skip_wakeups())
            .assert_busy((0..DEFAULT_PARALLEL_CONNECTION).map(|i| format!("connect-worker-{i}")));
        {
            let state = running.get_state(&dialer).expect("dialer idle");
            let dial = state.dials.get(&first).expect("happy dial");
            assert!(dial.open.contains(&first));
            assert!(!dial.open.contains(&second));
            assert!(state.deferred.iter().any(|job| job.peer == second));
        }
        // The address is only queued, not open. A new dial of it must not start a second connect.
        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(3), peer: second, alternatives: Vec::new() }]);
        running
            .run(Run::skip_wakeups())
            .assert_busy((0..DEFAULT_PARALLEL_CONNECTION).map(|i| format!("connect-worker-{i}")));
        assert!(!running.get_state(&dialer).expect("dialer idle").dials.contains_key(&second));

        let winner = workers.pop().expect("happy dial worker");
        running.complete_external(&winner, Ok::<ConnectionId, ConnectError>(ConnectionId::initial()));
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        running.interpret_breakpoint();
        running.run(Run::skip_wakeups());
        {
            let state = running.get_state(&dialer).expect("dialer idle");
            assert!(state.dials.get(&first).is_some_and(|dial| dial.settled));
            assert!(state.deferred.iter().any(|job| job.peer == second));
        }

        let filler = workers.pop().expect("filler worker");
        running.complete_external(&filler, Ok::<ConnectionId, ConnectError>(ConnectionId::initial()));
        running.run(Run::skip_wakeups());
        assert!(!running.get_state(&dialer).expect("dialer idle").dials.contains_key(&first));

        running.enqueue_msg(&dialer, [DialerMsg::Dial { id: DialId::new(2), peer: first, alternatives: Vec::new() }]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let hit = running.breakpoint_effect();
        let Effect::External { effect, .. } = hit.effect() else { panic!("expected connect effect") };
        let got = effect.cast_ref::<ConnectEffect>().expect("ConnectEffect");
        assert_eq!(got.peer, first);
        assert!(rx.drain().any(|msg| matches!(msg, ManagerMessage::Dialed(peer, _) if peer == first)));
    }
}
