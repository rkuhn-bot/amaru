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
//! At most [`DEFAULT_PARALLEL_CONNECTION`] attempts run at once. The manager's `AddPeer`
//! path still sends [`DialerMsg::Connect`] and receives [`ManagerMessage::ConnectionResult`].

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

/// Messages handled by the dialer stage.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum DialerMsg {
    /// Start a dial. A peer that is already dialing is dropped. A peer whose cancelled
    /// connect is still running is taken over by that connect.
    Dial(Peer),
    /// Drop a queued dial, or mark a running connect cancelled.
    Cancel(Peer),
    /// Manager `AddPeer` path. `attempt` is that dial's id.
    ///
    /// The connect error has no [`ConnectionId`], and two attempts to the same peer can
    /// finish out of order. The result is [`ManagerMessage::ConnectionResult`].
    Connect { peer: Peer, attempt: u64 },
    /// A worker finished a connection attempt and is idle again.
    ///
    /// `attempt` is `Some` for [`Self::Connect`] and `None` for [`Self::Dial`].
    WorkerDone {
        peer: Peer,
        attempt: Option<u64>,
        result: Result<ConnectionId, ConnectError>,
        worker: StageRef<DialJob>,
    },
}

/// One outbound connect, either a selection dial or a manager attempt.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DialJob {
    peer: Peer,
    /// `Some` reports [`ManagerMessage::ConnectionResult`]. `None` is a selection dial.
    attempt: Option<u64>,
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
}

/// Worker pool, connect timeout, and one dial per peer.
#[derive(Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Dialer {
    manager: StageRef<ManagerMessage>,
    connection_timeout: Duration,
    idle: Vec<StageRef<DialJob>>,
    deferred: VecDeque<DialJob>,
    workers_created: usize,
    /// Selection dials. A manager [`DialerMsg::Connect`] does not enter this map.
    dials: BTreeMap<Peer, PeerDial>,
}

impl Dialer {
    pub fn new(connection_timeout: Duration, manager: StageRef<ManagerMessage>) -> Self {
        Self {
            manager,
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

    fn on_dial(&mut self, peer: Peer) {
        match self.dials.get_mut(&peer) {
            Some(dial) if dial.wanted => {
                info!(protocols::manager::peer::CONNECT_DISCARDED, peer, reason = "already_connected_or_scheduled");
            }
            Some(dial) => {
                dial.wanted = true;
            }
            None => {
                info!(protocols::manager::peer::CONNECT, peer);
                self.dials.insert(peer, PeerDial { phase: DialPhase::Queued, wanted: true });
                self.deferred.push_back(DialJob { peer, attempt: None });
            }
        }
    }

    fn on_cancel(&mut self, peer: Peer) {
        let Some(phase) = self.dials.get(&peer).map(|dial| dial.phase) else { return };
        if phase == DialPhase::Queued {
            self.deferred.retain(|job| !(job.peer == peer && job.attempt.is_none()));
            self.dials.remove(&peer);
            return;
        }
        if let Some(dial) = self.dials.get_mut(&peer) {
            dial.wanted = false;
        }
    }

    async fn on_worker_done(
        &mut self,
        peer: Peer,
        attempt: Option<u64>,
        result: Result<ConnectionId, ConnectError>,
        worker: StageRef<DialJob>,
        eff: &Effects<DialerMsg>,
    ) {
        self.idle.push(worker);
        let Some(attempt) = attempt else {
            self.finish_selection(peer, result, eff).await;
            return;
        };
        eff.send(&self.manager, ManagerMessage::ConnectionResult { peer, attempt, result }).await;
    }

    async fn finish_selection(
        &mut self,
        peer: Peer,
        result: Result<ConnectionId, ConnectError>,
        eff: &Effects<DialerMsg>,
    ) {
        let Some(dial) = self.dials.remove(&peer) else {
            if let Ok(conn_id) = result {
                close_socket(eff, peer, conn_id).await;
            }
            return;
        };
        match result {
            Ok(conn_id) if dial.wanted => {
                eff.send(&self.manager, ManagerMessage::Dialed(peer, conn_id)).await;
            }
            Ok(conn_id) => close_socket(eff, peer, conn_id).await,
            Err(err) if dial.wanted => {
                info!(protocols::manager::peer::CONNECT_FAILED, peer, error = err.to_string());
                record_connect_failed(eff, peer).await;
            }
            Err(_) => {}
        }
    }

    async fn start(&mut self, job: DialJob, eff: &Effects<DialerMsg>) {
        if job.attempt.is_none() && !self.dials.get(&job.peer).is_some_and(|dial| dial.wanted) {
            return;
        }
        if job.attempt.is_none()
            && let Some(dial) = self.dials.get_mut(&job.peer)
        {
            dial.phase = DialPhase::Connecting;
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
        DialerMsg::Dial(peer) => state.on_dial(peer),
        DialerMsg::Cancel(peer) => state.on_cancel(peer),
        DialerMsg::Connect { peer, attempt } => {
            state.deferred.push_back(DialJob { peer, attempt: Some(attempt) });
        }
        DialerMsg::WorkerDone { peer, attempt, result, worker } => {
            state.on_worker_done(peer, attempt, result, worker, &eff).await;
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
    let DialJob { peer, attempt } = job;
    let result = Network::new(&eff).connect(peer, state.connection_timeout).await;
    eff.send(&state.connector, DialerMsg::WorkerDone { peer, attempt, result, worker: eff.me() }).await;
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
        let connector = network.wire_up(connector, Dialer::new(timeout, manager_out));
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

        for (i, &peer) in peers.iter().enumerate() {
            running.enqueue_msg(&connector, [DialerMsg::Connect { peer, attempt: i as u64 }]);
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
    fn forwards_connection_result_to_manager() {
        let timeout = Duration::from_secs(10);
        let (network, connector, mut rx) = setup_connector(timeout);
        let rt = tokio::runtime::Runtime::new().unwrap();
        let mut running = network.run(rt.handle());

        let conn_id = ConnectionId::initial();
        running.override_external_effect::<ConnectEffect>(usize::MAX, move |_| OverrideResult::handled(Ok(conn_id)));

        let peer = Peer::for_test(4000);
        running.enqueue_msg(&connector, [DialerMsg::Connect { peer, attempt: 4 }]);
        running.run(Run::skip_and_resolve()).assert_idle();

        let msgs: Vec<_> = rx.drain().collect();
        assert_eq!(msgs, vec![ManagerMessage::ConnectionResult { peer, attempt: 4, result: Ok(conn_id) }]);

        let state = running.get_state(&connector).unwrap();
        assert_eq!(state.idle.len(), 1);
        assert!(state.deferred.is_empty());
        assert_eq!(state.workers_created, 1);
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
        running.enqueue_msg(&dialer, [DialerMsg::Dial(peer)]);
        running.run(Run::skip_and_resolve()).assert_idle();

        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(peer, conn_id)]);
        assert!(recorder.connect_failures().is_empty());
        let state = running.get_state(&dialer).expect("dialer idle");
        assert!(state.dials.is_empty());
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
        running.enqueue_msg(&dialer, [DialerMsg::Dial(peer)]);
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
            running.enqueue_msg(&dialer, [DialerMsg::Dial(peer)]);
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
        running.enqueue_msg(&dialer, [DialerMsg::Dial(peer)]);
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
        running.enqueue_msg(&dialer, [DialerMsg::Dial(peer)]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.run(Run::skip_wakeups());
        running.enqueue_msg(&dialer, [DialerMsg::Cancel(peer), DialerMsg::Dial(peer)]);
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
        running.enqueue_msg(&dialer, [DialerMsg::Dial(peer)]);
        running.run(Run::skip_wakeups()).assert_breakpoint("connect");
        let worker = {
            let hit = running.breakpoint_effect();
            let Effect::External { at_stage, .. } = hit.effect() else { panic!("expected connect effect") };
            at_stage.clone()
        };
        running.run(Run::skip_wakeups());
        running.enqueue_msg(&dialer, [DialerMsg::Dial(peer)]);
        running.run(Run::skip_wakeups());
        let state = running.get_state(&dialer).expect("dialer idle while the socket is open");
        assert_eq!(state.dials.len(), 1);
        assert!(state.deferred.is_empty());
        running.complete_external(&worker, Ok::<ConnectionId, ConnectError>(conn_id));
        running.run(Run::skip_and_resolve()).assert_idle();

        assert_eq!(rx.drain().collect::<Vec<_>>(), vec![ManagerMessage::Dialed(peer, conn_id)]);
    }
}
