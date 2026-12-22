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
//! [`DialerMsg::Dial`] starts at most one connect per peer. [`DialerMsg::Cancel`] drops a
//! queued dial, or marks a running connect cancelled. A wanted success is handed to the
//! manager as [`ManagerMessage::Dialed`]. A wanted failure is written once. A cancelled
//! success closes the socket and writes nothing.
//!
//! At most [`DEFAULT_PARALLEL_CONNECTION`] attempts run at once. A connect that runs longer
//! than [`DEFAULT_CONNECTION_TIMEOUT`] fails.

use std::{
    collections::{BTreeMap, VecDeque},
    time::Duration,
};

use amaru_kernel::{Peer, PeerCandidate};
use amaru_observability::{debug, info};
use amaru_ouroboros::ConnectionId;
use amaru_pure_stage::{Effects, Instant, StageRef};

use crate::{
    manager::ManagerMessage,
    network_effects::{ConnectError, Network, NetworkOps},
    peer_tracking_effects::PeerTrack,
};

/// Maximum number of concurrent outbound connection attempts.
pub const DEFAULT_PARALLEL_CONNECTION: usize = 10;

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
}

/// One outbound connect. `head` is the peer selection dialled. `peer` is the address
/// this attempt opens.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DialJob {
    head: Peer,
    peer: Peer,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
enum DialPhase {
    Queued,
    Connecting,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct PeerDial {
    phase: DialPhase,
    wanted: bool,
    id: DialId,
    current: Peer,
    rest: VecDeque<Peer>,
}

/// Worker pool, connect timeout, and one dial per peer.
#[derive(Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Dialer {
    manager: StageRef<ManagerMessage>,
    reports: StageRef<DialReport>,
    connection_timeout: Duration,
    idle: Vec<StageRef<DialJob>>,
    deferred: VecDeque<DialJob>,
    workers_created: usize,
    /// One dial per peer.
    dials: BTreeMap<Peer, PeerDial>,
}

impl Dialer {
    pub fn new(connection_timeout: Duration, manager: StageRef<ManagerMessage>, reports: StageRef<DialReport>) -> Self {
        Self {
            manager,
            reports,
            connection_timeout,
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
        let mut rest = VecDeque::new();
        for alt in alternatives {
            if alt != peer && !rest.contains(&alt) && !self.address_busy(&alt) {
                rest.push_back(alt);
            }
        }
        if let Some(dial) = self.dials.get_mut(&peer) {
            dial.wanted = true;
            dial.id = id;
            if dial.phase == DialPhase::Queued {
                dial.current = peer;
                dial.rest = rest;
            }
            return None;
        }
        info!(protocols::manager::peer::CONNECT, peer);
        self.dials.insert(peer, PeerDial { phase: DialPhase::Queued, wanted: true, id, current: peer, rest });
        self.deferred.push_back(DialJob { head: peer, peer });
        None
    }

    /// `peer` is the head of a dial, or any address that dial still has to try.
    fn dial_head(&self, peer: &Peer) -> Option<Peer> {
        if self.dials.contains_key(peer) {
            return Some(*peer);
        }
        if let Some(job) = self.deferred.iter().find(|job| job.peer == *peer) {
            return Some(job.head);
        }
        self.dials.iter().find_map(|(head, dial)| {
            (dial.current == *peer || dial.rest.iter().any(|alt| alt == peer)).then_some(*head)
        })
    }

    fn address_busy(&self, peer: &Peer) -> bool {
        self.dial_head(peer).is_some()
    }

    async fn on_cancel(&mut self, peer: Peer, eff: &Effects<DialerMsg>) {
        let Some(head) = self.dial_head(&peer) else { return };
        let Some((phase, id)) = self.dials.get(&head).map(|dial| (dial.phase, dial.id)) else { return };
        if phase == DialPhase::Queued {
            self.deferred.retain(|job| job.head != head);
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
        let Some((wanted, id, has_next)) =
            self.dials.get(&head).map(|dial| (dial.wanted, dial.id, !dial.rest.is_empty()))
        else {
            if let Ok(conn_id) = result {
                close_socket(eff, peer, conn_id).await;
            }
            return;
        };
        match (&result, wanted, has_next) {
            (Ok(conn_id), true, _) => {
                let conn_id = *conn_id;
                self.dials.remove(&head);
                eff.send(&self.manager, ManagerMessage::Dialed(peer, conn_id)).await;
                self.report(DialReport::Established { id, peer, conn_id }, eff).await;
            }
            (Ok(conn_id), false, _) => {
                let conn_id = *conn_id;
                self.dials.remove(&head);
                close_socket(eff, peer, conn_id).await;
                self.report(DialReport::Dropped { id }, eff).await;
            }
            (Err(err), true, true) => {
                info!(protocols::manager::peer::CONNECT_FAILED, peer, error = err.to_string());
                let next = self.dials.get_mut(&head).and_then(|dial| {
                    let next = dial.rest.pop_front()?;
                    dial.current = next;
                    dial.phase = DialPhase::Queued;
                    Some(next)
                });
                if let Some(next) = next {
                    record_connect_failed(eff, peer).await;
                    self.deferred.push_back(DialJob { head, peer: next });
                }
            }
            (Err(err), true, false) => {
                info!(protocols::manager::peer::CONNECT_FAILED, peer, error = err.to_string());
                self.dials.remove(&head);
                record_connect_failed(eff, peer).await;
                self.report(DialReport::Failed { id }, eff).await;
            }
            (Err(_), false, _) => {
                self.dials.remove(&head);
                self.report(DialReport::Dropped { id }, eff).await;
            }
        }
    }

    async fn report(&self, report: DialReport, eff: &Effects<DialerMsg>) {
        if self.reports.is_blackhole() {
            return;
        }
        eff.send(&self.reports, report).await;
    }

    async fn start(&mut self, job: DialJob, eff: &Effects<DialerMsg>) {
        if !self.dials.get(&job.head).is_some_and(|dial| dial.wanted) {
            return;
        }
        if let Some(dial) = self.dials.get_mut(&job.head) {
            dial.phase = DialPhase::Connecting;
            dial.current = job.peer;
        }
        if let Some(worker) = self.idle.pop() {
            eff.send(&worker, job).await;
            return;
        }
        let name = format!("connect-worker-{}", self.workers_created);
        let build = eff.stage(name, worker_stage).await;
        let worker = eff.wire_up(build, Worker::new(eff.me(), self.connection_timeout)).await;
        self.workers_created += 1;
        eff.send(&worker, job).await;
    }

    /// Start queued peers while a connection slot is free.
    async fn pump(&mut self, eff: &Effects<DialerMsg>) {
        while self.in_flight() < DEFAULT_PARALLEL_CONNECTION
            && let Some(job) = self.deferred.pop_front()
        {
            self.start(job, eff).await;
        }
    }
}

/// Dialer stage: one connect per peer, a bounded worker pool, and handover to the manager.
pub async fn stage(mut state: Dialer, msg: DialerMsg, eff: Effects<DialerMsg>) -> Dialer {
    match msg {
        DialerMsg::Dial { id, peer, alternatives } => {
            if let Some(report) = state.on_dial(id, peer, alternatives) {
                state.report(report, &eff).await;
            }
        }
        DialerMsg::Cancel(peer) => state.on_cancel(peer, &eff).await,
        DialerMsg::WorkerDone { head, peer, result, worker } => {
            state.on_worker_done(head, peer, result, worker, &eff).await;
        }
    }
    state.pump(&eff).await;
    state
}

async fn close_socket(eff: &Effects<DialerMsg>, peer: Peer, conn_id: ConnectionId) {
    if let Err(err) = Network::new(eff).close(conn_id).await {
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
        network_effects::{CloseEffect, ConnectEffect, ConnectError},
        peer_tracking::InMemoryPeerTracking,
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
    fn a_cancelled_connect_closes_the_socket_and_records_nothing() {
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
        running.override_external_effect::<CloseEffect>(usize::MAX, move |effect| {
            seen.lock().expect("closed sockets").push(effect.conn);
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
        assert_eq!(*closed.lock().expect("closed sockets"), vec![conn_id]);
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
        assert!(state.dials.get(&peer).is_some_and(|dial| dial.wanted && dial.phase == DialPhase::Connecting));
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
}
