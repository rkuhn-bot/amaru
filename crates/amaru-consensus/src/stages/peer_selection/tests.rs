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

use std::{
    collections::{BTreeMap, BTreeSet},
    time::Duration,
};

use amaru_kernel::PeerCandidate;
use amaru_observability::tracing::Level;
use amaru_ouroboros::{
    CloseReason, ConnectionDirection, ConnectionId, ConnectionRecord, NON_SRV_PRIORITY, ObservedAt, PeerTracking,
    RemoteInitiators, RemoteProtocol,
};
use amaru_protocols::{connection::MiniProtocolUse, dialer::DialerMsg, manager::ManagerMessage};
use amaru_pure_stage::{Effect, simulation::SimulationRunning, trace_buffer::TraceEntry};

use super::*;
use crate::{
    performance::{DialOutcome, PeerPerformance, PeerView, ResourcePerformance, ViewConnection, literal_socket},
    stages::{
        peer_selection::test_setup::{SIM_INITIAL_CLOCK_SECS, TestPrep, setup, sim_t0, test_prep},
        test_utils::start_in_era,
    },
};

fn peer_view(
    generation: u64,
    connections: Vec<ViewConnection>,
    connect_failures: BTreeMap<Peer, ObservedAt>,
) -> PeerView {
    PeerView {
        generation,
        connections,
        connect_failures: connect_failures.into_iter().map(|(peer, at)| (PeerCandidate::from(peer), at)).collect(),
        closes: BTreeMap::new(),
        uninteresting: Vec::new(),
        idle_closes: Vec::new(),
    }
}

struct ViewConn(ViewConnection);

impl ViewConn {
    fn new(peer: Peer, conn_id: ConnectionId, direction: ConnectionDirection, local_use: MiniProtocolUse) -> Self {
        Self(ViewConnection {
            peer: PeerCandidate::from(peer),
            conn_id,
            direction,
            full_duplex: direction == ConnectionDirection::Inbound,
            advertisable: false,
            local_use,
            remote_initiators: RemoteInitiators::default(),
            remote_use: MiniProtocolUse::None,
        })
    }

    fn full_duplex(mut self, full_duplex: bool) -> Self {
        self.0.full_duplex = full_duplex;
        self
    }

    fn remote_use(mut self, remote_use: MiniProtocolUse) -> Self {
        self.0.remote_use = remote_use;
        self
    }

    fn build(self) -> ViewConnection {
        self.0
    }
}

fn view_conn(
    peer: Peer,
    conn_id: ConnectionId,
    direction: ConnectionDirection,
    local_use: MiniProtocolUse,
) -> ViewConnection {
    ViewConn::new(peer, conn_id, direction, local_use).build()
}

fn adopt(conn: &ViewConnection, wanted: MiniProtocolUse) -> DesiredBearer {
    let candidate = conn.peer.clone();
    DesiredBearer::adopt(conn, wanted, candidate)
}

fn socket_dial(peer: Peer) -> DialerMsg {
    DialerMsg::Dial { id: amaru_protocols::dialer::DialId::new(1), peer, alternatives: Vec::new() }
}

fn connected(peer: Peer, conn_id: ConnectionId, wanted: MiniProtocolUse, applied: MiniProtocolUse) -> OutboundIntent {
    let mut bearer = adopt(&view_conn(peer, conn_id, ConnectionDirection::Outbound, applied), wanted);
    bearer.local_use_sent_at = Some(sim_t0());
    OutboundIntent::Connected(bearer)
}

fn far_deadlines(state: &mut PeerSelection) {
    state.next_churn_at = Some(sim_t0() + Duration::from_secs(3600));
    state.next_sweep_at = Some(sim_t0() + Duration::from_secs(30));
}

fn suspends(running: &SimulationRunning) -> Vec<Effect> {
    running
        .trace_buffer()
        .lock()
        .iter_entries()
        .filter_map(|(_, entry)| if let TraceEntry::Suspend(effect) = entry { Some(effect) } else { None })
        .collect()
}

fn manager_sends(running: &SimulationRunning) -> Vec<ManagerMessage> {
    suspends(running)
        .into_iter()
        .filter_map(|effect| {
            if let Effect::Send { msg, .. } = effect { msg.cast::<ManagerMessage>().ok().map(|msg| *msg) } else { None }
        })
        .collect()
}

fn dialer_sends(running: &SimulationRunning) -> Vec<DialerMsg> {
    suspends(running)
        .into_iter()
        .filter_map(|effect| {
            if let Effect::Send { msg, .. } = effect { msg.cast::<DialerMsg>().ok().map(|msg| *msg) } else { None }
        })
        .collect()
}

fn timeout_delays(running: &SimulationRunning) -> Vec<Duration> {
    suspends(running)
        .into_iter()
        .filter_map(|effect| if let Effect::SetTimeout { delay, .. } = effect { Some(delay) } else { None })
        .collect()
}

fn ps_state(running: &SimulationRunning) -> PeerSelection {
    let mut found = None;
    for (_, entry) in running.trace_buffer().lock().iter_entries() {
        if let TraceEntry::State { stage, state } = entry
            && stage.as_str() == "ps-1"
            && let Ok(state) = state.cast::<PeerSelection>()
        {
            found = Some(*state);
        }
    }
    found.expect("peer selection state")
}

fn counted_external<T: amaru_pure_stage::ExternalEffect>(running: &SimulationRunning) -> usize {
    suspends(running)
        .into_iter()
        .filter(|effect| matches!(effect, Effect::External { effect, .. } if effect.is::<T>()))
        .count()
}

fn counted_detached<T: amaru_pure_stage::ExternalEffect>(running: &SimulationRunning) -> usize {
    suspends(running)
        .into_iter()
        .filter(|effect| matches!(effect, Effect::Detach { effect, .. } if effect.is::<T>()))
        .count()
}

#[test]
fn a_zero_upstream_target_still_dials_static_peers() {
    let mut prep = test_prep(&["10.0.0.1:1", "10.0.0.2:2"]);
    prep.state.target_upstream_peers = 0;
    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Initialize);
    let dials: Vec<_> = dialer_sends(&running)
        .into_iter()
        .filter_map(|msg| if let DialerMsg::Dial { peer, .. } = msg { Some(peer) } else { None })
        .collect();
    assert_eq!(dials, vec![TestPrep::peer("10.0.0.1:1"), TestPrep::peer("10.0.0.2:2")]);
}

#[test]
fn a_full_dynamic_set_still_dials_a_static_peer() {
    let dynamic = TestPrep::peer("9.9.9.9:9");
    let static_peer = TestPrep::peer("10.0.0.1:1");
    let mut prep = test_prep(&["10.0.0.1:1"]);
    prep.state.target_upstream_peers = 1;
    let conn_id = ConnectionId::initial();
    prep.state
        .outbound_peers
        .insert(dynamic, connected(dynamic, conn_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(dynamic, conn_id, ConnectionDirection::Outbound, MiniProtocolUse::Diffusion)],
        BTreeMap::new(),
    ));
    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(
        dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { peer, .. } if *peer == static_peer))
    );
}

#[test]
fn a_static_duplex_inbound_is_promoted_without_a_second_dial() {
    let peer = TestPrep::peer("10.0.0.1:1");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&["10.0.0.1:1"]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(
        1,
        vec![
            ViewConn::new(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None).full_duplex(true).build(),
        ],
        BTreeMap::new(),
    ));
    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
    assert_eq!(set_local_uses(&running), vec![(peer, MiniProtocolUse::Diffusion)]);
    assert_eq!(wanted_any(&ps_state(&running), peer), MiniProtocolUse::Diffusion);
}

#[test]
fn a_static_duplex_inbound_is_promoted_while_the_outbound_is_diffusion() {
    let peer = TestPrep::peer("10.0.0.1:1");
    let mut ids = ConnectionId::initial();
    let outbound_id = ids.get_and_increment();
    let inbound_id = ids.get_and_increment();
    let mut prep = test_prep(&["10.0.0.1:1"]);
    prep.state.target_upstream_peers = 0;
    prep.state
        .outbound_peers
        .insert(peer, connected(peer, outbound_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(
        1,
        vec![
            view_conn(peer, outbound_id, ConnectionDirection::Outbound, MiniProtocolUse::Diffusion),
            ViewConn::new(peer, inbound_id, ConnectionDirection::Inbound, MiniProtocolUse::None)
                .full_duplex(true)
                .build(),
        ],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
    assert_eq!(set_local_uses(&running), vec![(peer, MiniProtocolUse::Diffusion)]);
    assert_eq!(wanted_any(&state, peer), MiniProtocolUse::Diffusion);
    assert_eq!(wanted(&state, peer), MiniProtocolUse::Diffusion);
}

#[test]
fn a_static_one_way_inbound_keeps_the_outbound_dial() {
    let peer = TestPrep::peer("10.0.0.1:1");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&["10.0.0.1:1"]);
    prep.state.target_upstream_peers = 0;
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: PeerCandidate::from(peer),
        },
    );
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(
        1,
        vec![
            ViewConn::new(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None)
                .full_duplex(false)
                .build(),
        ],
        BTreeMap::new(),
    ));
    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(matches!(ps_state(&running).outbound_peers.get(&peer), Some(OutboundIntent::Dialing { .. })));
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
}

#[test]
fn a_one_way_inbound_leaves_the_outbound_dial() {
    let peer = TestPrep::peer("10.0.0.1:1");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: PeerCandidate::from(peer),
        },
    );
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(
        1,
        vec![
            ViewConn::new(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None)
                .full_duplex(false)
                .build(),
        ],
        BTreeMap::new(),
    ));
    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(matches!(ps_state(&running).outbound_peers.get(&peer), Some(OutboundIntent::Dialing { .. })));
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Cancel(_))));
}

#[test]
fn a_banned_static_hostname_is_not_resolved_again() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    prep.state.cooldowns.cooldown_until.insert(peer, sim_t0() + Duration::from_secs(60));
    far_deadlines(&mut prep.state);

    let (running, _guards, _logs) = setup(
        &prep,
        PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
            candidate: name.clone(),
            origin: crate::performance::PeerSource::Static,
            peer: Some(peer),
            failure: None,
            recheck_after: None,
        }),
    );
    let state = ps_state(&running);
    assert!(!state.static_candidates.contains(&PeerCandidate::from(peer)));
    assert_eq!(state.dial_holdoff.get(&name).copied(), Some(sim_t0() + Duration::from_secs(60)));
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
    assert_eq!(counted_detached::<crate::effects::ResolvePeerCandidate>(&running), 0);
}

#[test]
fn an_idle_close_of_a_resolved_static_socket_is_two_seconds() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.resolutions.insert(name, vec![(NON_SRV_PRIORITY, peer)]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    let mut view = peer_view(1, Vec::new(), BTreeMap::new());
    view.idle_closes = vec![PeerCandidate::from(peer)];
    prep.scripted_view = Some(view);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(peer)).copied(), Some(sim_t0() + DIAL_HOLDOFF));
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
}

#[test]
fn a_recorded_static_name_dials_its_head_without_resolving() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, peer)]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(
        dialer_sends(&running)
            .iter()
            .any(|msg| matches!(msg, DialerMsg::Dial { peer: dialled, .. } if *dialled == peer))
    );
    assert_eq!(state.bound.get(&name).copied(), Some(peer));
    assert_eq!(counted_detached::<crate::effects::ResolvePeerCandidate>(&running), 0);
}

#[test]
fn a_later_address_of_a_static_name_still_fills_an_upstream_slot() {
    let head = TestPrep::peer("9.9.9.9:9");
    let other = TestPrep::peer("8.8.8.8:8");
    let dynamic = TestPrep::peer("7.7.7.7:7");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.resolutions.insert(name, vec![(NON_SRV_PRIORITY, head), (10, other)]);
    prep.state.target_upstream_peers = 1;
    prep.peer_mix = "ledger~1".parse().expect("ledger-only mix");
    prep.ledger_write = Some(BTreeSet::from([PeerCandidate::from(dynamic)]));
    prep.state.outbound_peers.insert(
        other,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: PeerCandidate::from(other),
        },
    );
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let sends = dialer_sends(&running);
    assert!(sends.iter().any(|msg| matches!(msg, DialerMsg::Dial { peer, .. } if *peer == head)));
    assert!(!sends.iter().any(|msg| matches!(msg, DialerMsg::Dial { peer, .. } if *peer == dynamic)));
    assert!(ps_state(&running).outbound_peers.contains_key(&other));
}

#[test]
fn an_expired_static_resolve_backoff_retries_on_that_round() {
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    prep.failures.insert(name, sim_t0());
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(counted_detached::<crate::effects::ResolvePeerCandidate>(&running), 1);
}

#[test]
fn a_future_static_resolve_backoff_waits() {
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    prep.failures.insert(name, sim_t0() + Duration::from_secs(30));
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(counted_detached::<crate::effects::ResolvePeerCandidate>(&running), 0);
}

#[test]
fn an_expired_static_dial_holdoff_resolves_on_that_round() {
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    prep.state.dial_holdoff.insert(name, sim_t0());
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(counted_detached::<crate::effects::ResolvePeerCandidate>(&running), 1);
}

#[test]
fn a_static_hostname_drops_the_previous_socket_when_dns_changes() {
    let name = relay();
    let first = TestPrep::peer("9.9.9.9:9");
    let second = TestPrep::peer("8.8.8.8:8");
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [
            PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
                candidate: name.clone(),
                origin: crate::performance::PeerSource::Static,
                peer: Some(first),
                failure: None,
                recheck_after: None,
            }),
            PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
                candidate: name.clone(),
                origin: crate::performance::PeerSource::Static,
                peer: Some(second),
                failure: None,
                recheck_after: None,
            }),
        ],
    );
    let state = ps_state(&running);
    assert_eq!(state.bound.get(&name).copied(), Some(second));
    assert!(!state.static_candidates.contains(&PeerCandidate::from(first)));
    assert!(!state.outbound_peers.contains_key(&first));
    assert!(matches!(
        state.outbound_peers.get(&second),
        Some(OutboundIntent::Dialing { candidate, .. }) if candidate == &name
    ));
    let sends = manager_sends(&running);
    assert!(sends.iter().any(|msg| matches!(msg, ManagerMessage::ForgetStatic(peer) if *peer == first)));
    assert!(!sends.iter().any(|msg| matches!(msg, ManagerMessage::Disconnect(peer, _) if *peer == first)));
    assert!(sends.iter().any(|msg| matches!(msg, ManagerMessage::RememberStatic(peer) if *peer == second)));
    let dials = dialer_sends(&running);
    assert!(dials.iter().any(|msg| matches!(msg, DialerMsg::Cancel(peer) if *peer == first)));
    assert!(dials.iter().any(|msg| matches!(
        msg,
        DialerMsg::Dial { peer, .. } if *peer == second
    )));
}

#[test]
fn a_configured_socket_stays_when_a_hostname_moves_off_it() {
    let name = relay();
    let listed = TestPrep::peer("9.9.9.9:9");
    let moved = TestPrep::peer("8.8.8.8:8");
    let mut prep = test_prep(&["9.9.9.9:9"]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [
            PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
                candidate: name.clone(),
                origin: crate::performance::PeerSource::Static,
                peer: Some(listed),
                failure: None,
                recheck_after: None,
            }),
            PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
                candidate: name.clone(),
                origin: crate::performance::PeerSource::Static,
                peer: Some(moved),
                failure: None,
                recheck_after: None,
            }),
        ],
    );
    let state = ps_state(&running);
    assert!(state.static_candidates.contains(&PeerCandidate::from(listed)));
    assert_eq!(state.bound.get(&name).copied(), Some(moved));
    assert!(matches!(state.outbound_peers.get(&listed), Some(OutboundIntent::Dialing { .. })));
    assert!(matches!(state.outbound_peers.get(&moved), Some(OutboundIntent::Dialing { .. })));
    let sends = manager_sends(&running);
    assert!(!sends.iter().any(|msg| matches!(msg, ManagerMessage::ForgetStatic(peer) if *peer == listed)));
    assert!(!sends.iter().any(|msg| matches!(msg, ManagerMessage::Disconnect(peer, _) if *peer == listed)));
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Cancel(peer) if *peer == listed)));
}

#[test]
fn a_shared_socket_stays_when_one_static_name_moves() {
    let host_a = PeerCandidate::host("host-a.example".parse().unwrap(), 3001);
    let host_b = PeerCandidate::host("host-b.example".parse().unwrap(), 3001);
    let kept = TestPrep::peer("9.9.9.9:9");
    let moved = TestPrep::peer("8.8.8.8:8");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(host_a.clone());
    prep.extra_static.insert(host_b.clone());
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(host_a.clone(), kept);
    prep.state.bound.insert(host_b.clone(), kept);
    prep.state
        .outbound_peers
        .insert(kept, connected(kept, conn_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
    prep.resolutions.insert(host_a.clone(), vec![(NON_SRV_PRIORITY, moved)]);
    prep.resolutions.insert(host_b.clone(), vec![(NON_SRV_PRIORITY, kept)]);

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
            candidate: host_a.clone(),
            origin: crate::performance::PeerSource::Static,
            peer: Some(moved),
            failure: None,
            recheck_after: None,
        })],
    );

    let state = ps_state(&running);
    assert_eq!(state.bound.get(&host_b).copied(), Some(kept));
    assert_eq!(state.bound.get(&host_a).copied(), Some(moved));
    assert!(matches!(state.outbound_peers.get(&kept), Some(OutboundIntent::Connected(_))));
    assert!(matches!(state.outbound_peers.get(&moved), Some(OutboundIntent::Dialing { .. })));
    let sends = manager_sends(&running);
    assert!(!sends.iter().any(|msg| matches!(msg, ManagerMessage::ForgetStatic(peer) if *peer == kept)));
    assert!(!sends.iter().any(|msg| matches!(msg, ManagerMessage::Disconnect(peer, _) if *peer == kept)));
    assert!(sends.iter().any(|msg| matches!(msg, ManagerMessage::RememberStatic(peer) if *peer == moved)));
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Cancel(peer) if *peer == kept)));
}

#[test]
fn a_moved_static_name_lowers_the_old_socket_before_disconnect() {
    let name = relay();
    let old = TestPrep::peer("9.9.9.9:9");
    let moved = TestPrep::peer("8.8.8.8:8");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), old);
    let mut bearer = adopt(
        &view_conn(old, conn_id, ConnectionDirection::Outbound, MiniProtocolUse::Diffusion),
        MiniProtocolUse::Diffusion,
    );
    bearer.remote_was_hot = true;
    bearer.local_use_sent_at = Some(sim_t0());
    prep.state.outbound_peers.insert(old, OutboundIntent::Connected(bearer));
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, moved)]);
    let mut record = cold_inbound(old, conn_id, false);
    record.direction = ConnectionDirection::Outbound;
    record.local_use = MiniProtocolUse::Diffusion;
    prep.established_connections.push(record);

    let (mut running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
            candidate: name.clone(),
            origin: crate::performance::PeerSource::Static,
            peer: Some(moved),
            failure: None,
            recheck_after: None,
        })],
    );

    let sends = manager_sends(&running);
    assert!(sends.iter().any(|msg| matches!(msg, ManagerMessage::ForgetStatic(peer) if *peer == old)));
    assert!(sends.iter().any(|msg| matches!(
        msg,
        ManagerMessage::SetLocalUse { peer, local_use, .. }
            if *peer == old && *local_use == MiniProtocolUse::None
    )));
    assert!(disconnects(&running).is_empty());
    match ps_state(&running).outbound_peers.get(&old) {
        Some(OutboundIntent::Connected(bearer)) => {
            assert_eq!(bearer.wanted, MiniProtocolUse::None);
            assert_eq!(bearer.applied, MiniProtocolUse::Diffusion);
        }
        other => panic!("old socket kept while diffusion is still applied, got {other:?}"),
    }

    let past = sim_t0() + REMOTE_COLD_DWELL + Duration::from_secs(5);
    drive_until(&mut running, past);
    assert!(disconnects(&running).is_empty(), "the stop has not reported None");

    let performance = running.resources().get::<ResourcePerformance>().expect("performance").clone();
    performance.record_local_use_applied(PeerCandidate::from(old), conn_id, MiniProtocolUse::None, observed_now());
    prep.rt.block_on(performance.remote_use(conn_id));
    drive_until(&mut running, past + Duration::from_secs(1));
    assert_eq!(disconnects(&running), vec![(old, conn_id)]);
}

#[test]
fn a_retired_duplex_inbound_is_not_promoted_again() {
    let name = relay();
    let old = TestPrep::peer("9.9.9.9:9");
    let moved = TestPrep::peer("8.8.8.8:8");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), old);
    let mut bearer = adopt(
        &view_conn(old, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::Diffusion),
        MiniProtocolUse::Diffusion,
    );
    bearer.local_use_sent_at = Some(sim_t0());
    prep.state.inbound_peers.insert(old, bearer);
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, moved)]);

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
            candidate: name.clone(),
            origin: crate::performance::PeerSource::Static,
            peer: Some(moved),
            failure: None,
            recheck_after: None,
        })],
    );

    let sends = manager_sends(&running);
    assert!(sends.iter().any(|msg| matches!(
        msg,
        ManagerMessage::SetLocalUse { peer, local_use, .. }
            if *peer == old && *local_use == MiniProtocolUse::None
    )));
    assert!(!sends.iter().any(|msg| matches!(
        msg,
        ManagerMessage::SetLocalUse { peer, local_use, .. }
            if *peer == old && *local_use == MiniProtocolUse::Diffusion
    )));
    let state = ps_state(&running);
    let bearer = state.inbound_peers.get(&old).expect("inbound kept");
    assert_eq!(bearer.wanted, MiniProtocolUse::None);
    assert!(state.demoted_until.contains_key(&old));
}

#[test]
fn a_retired_inbound_stays_lowered_when_the_outbound_leaves() {
    let name = relay();
    let old = TestPrep::peer("9.9.9.9:9");
    let moved = TestPrep::peer("8.8.8.8:8");
    let mut ids = ConnectionId::initial();
    let inbound_id = ids.get_and_increment();
    let outbound_id = ids.get_and_increment();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), old);
    let mut inbound = adopt(
        &view_conn(old, inbound_id, ConnectionDirection::Inbound, MiniProtocolUse::Diffusion),
        MiniProtocolUse::Diffusion,
    );
    inbound.local_use_sent_at = Some(sim_t0());
    prep.state.inbound_peers.insert(old, inbound);
    prep.state
        .outbound_peers
        .insert(old, connected(old, outbound_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, moved)]);
    let mut record = cold_inbound(old, inbound_id, true);
    record.local_use = MiniProtocolUse::Diffusion;
    prep.established_connections.push(record);

    let (mut running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
            candidate: name.clone(),
            origin: crate::performance::PeerSource::Static,
            peer: Some(moved),
            failure: None,
            recheck_after: None,
        })],
    );
    // The outbound is not in the view, so the next round drops it. The inbound is still stopping.
    drive_until(&mut running, sim_t0() + super::TICK_INTERVAL + Duration::from_millis(1));

    assert!(!manager_sends(&running).iter().any(|msg| matches!(
        msg,
        ManagerMessage::SetLocalUse { peer, local_use, .. }
            if *peer == old && *local_use == MiniProtocolUse::Diffusion
    )));
    let state = ps_state(&running);
    assert_eq!(state.inbound_peers.get(&old).expect("inbound kept").wanted, MiniProtocolUse::None);
    assert!(state.demoted_until.contains_key(&old));
    assert!(!state.outbound_peers.contains_key(&old));
}

#[test]
fn a_moved_static_name_lowers_a_socket_the_dialer_already_opened() {
    let name = relay();
    let old = TestPrep::peer("9.9.9.9:9");
    let moved = TestPrep::peer("8.8.8.8:8");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), old);
    prep.state.outbound_peers.insert(
        old,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(3),
            conn: Some(conn_id),
            since: sim_t0(),
            candidate: name.clone(),
        },
    );
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, moved)]);
    let mut record = cold_inbound(old, conn_id, false);
    record.direction = ConnectionDirection::Outbound;
    record.local_use = MiniProtocolUse::Diffusion;
    prep.established_connections.push(record);

    let (mut running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
            candidate: name.clone(),
            origin: crate::performance::PeerSource::Static,
            peer: Some(moved),
            failure: None,
            recheck_after: None,
        })],
    );

    let sends = manager_sends(&running);
    assert!(sends.iter().any(|msg| matches!(msg, ManagerMessage::ForgetStatic(peer) if *peer == old)));
    assert!(sends.iter().any(|msg| matches!(
        msg,
        ManagerMessage::SetLocalUse { peer, conn_id: id, local_use }
            if *peer == old && *id == conn_id && *local_use == MiniProtocolUse::None
    )));
    assert!(disconnects(&running).is_empty());
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Cancel(peer) if *peer == old)));
    assert!(
        matches!(ps_state(&running).outbound_peers.get(&old), Some(OutboundIntent::Dialing { conn: Some(id), .. }) if *id == conn_id)
    );
    assert!(ps_state(&running).demoted_until.contains_key(&old));

    // The handshake is already in the view. The next tick installs the cooled bearer.
    drive_until(&mut running, sim_t0() + super::TICK_INTERVAL + Duration::from_millis(1));
    match ps_state(&running).outbound_peers.get(&old) {
        Some(OutboundIntent::Connected(bearer)) => {
            assert_eq!(bearer.wanted, MiniProtocolUse::None);
            assert_eq!(bearer.id, conn_id);
        }
        other => panic!("opened socket kept, got {other:?}"),
    }

    let past = sim_t0() + REMOTE_COLD_DWELL + Duration::from_secs(5);
    drive_until(&mut running, past);
    assert!(disconnects(&running).is_empty(), "the stop has not reported None");

    let performance = running.resources().get::<ResourcePerformance>().expect("performance").clone();
    performance.record_local_use_applied(PeerCandidate::from(old), conn_id, MiniProtocolUse::None, observed_now());
    prep.rt.block_on(performance.remote_use(conn_id));
    // The socket was never hot, so the cold path waits out the dwell after the report.
    let armed = past + Duration::from_secs(1);
    drive_until(&mut running, armed);
    assert!(disconnects(&running).is_empty(), "the dwell starts when local use is reported None");
    drive_until(&mut running, armed + REMOTE_COLD_DWELL + Duration::from_millis(50));
    assert_eq!(disconnects(&running), vec![(old, conn_id)]);
}

#[test]
fn a_retired_handshake_stays_cool_when_it_appears() {
    let name = relay();
    let old = TestPrep::peer("9.9.9.9:9");
    let moved = TestPrep::peer("8.8.8.8:8");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), old);
    prep.state.outbound_peers.insert(
        old,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(3),
            conn: Some(conn_id),
            since: sim_t0(),
            candidate: name.clone(),
        },
    );
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, moved)]);

    let (mut running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
            candidate: name.clone(),
            origin: crate::performance::PeerSource::Static,
            peer: Some(moved),
            failure: None,
            recheck_after: None,
        })],
    );

    assert!(disconnects(&running).is_empty());
    assert!(ps_state(&running).demoted_until.contains_key(&old));
    assert!(
        matches!(ps_state(&running).outbound_peers.get(&old), Some(OutboundIntent::Dialing { conn: Some(id), .. }) if *id == conn_id)
    );

    let performance = running.resources().get::<ResourcePerformance>().expect("performance").clone();
    let mut record = cold_inbound(old, conn_id, true);
    record.direction = ConnectionDirection::Outbound;
    record.local_use = MiniProtocolUse::Diffusion;
    prep.rt.block_on(performance.record_connection_established(record, observed_now()));
    drive_until(&mut running, sim_t0() + super::TICK_INTERVAL + Duration::from_millis(1));

    match ps_state(&running).outbound_peers.get(&old) {
        Some(OutboundIntent::Connected(bearer)) => assert_eq!(bearer.wanted, MiniProtocolUse::None),
        other => panic!("handshake stayed cool, got {other:?}"),
    }
    assert!(!manager_sends(&running).iter().any(|msg| matches!(
        msg,
        ManagerMessage::SetLocalUse { peer, local_use, .. }
            if *peer == old && *local_use == MiniProtocolUse::Diffusion
    )));
    assert!(disconnects(&running).is_empty());
}

#[test]
fn a_retired_handshake_stays_cool_when_its_inbound_leaves() {
    let name = relay();
    let old = TestPrep::peer("9.9.9.9:9");
    let mut ids = ConnectionId::initial();
    let inbound_id = ids.get_and_increment();
    let outbound_id = ids.get_and_increment();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), old);
    let mut inbound = adopt(
        &view_conn(old, inbound_id, ConnectionDirection::Inbound, MiniProtocolUse::Diffusion),
        MiniProtocolUse::None,
    );
    inbound.local_use_sent_at = Some(sim_t0());
    prep.state.inbound_peers.insert(old, inbound);
    prep.state.outbound_peers.insert(
        old,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(3),
            conn: Some(outbound_id),
            since: sim_t0(),
            candidate: name.clone(),
        },
    );
    prep.state.demoted_until.insert(old, sim_t0() + Duration::from_secs(24 * 60 * 60));
    let mut record = cold_inbound(old, outbound_id, true);
    record.direction = ConnectionDirection::Outbound;
    record.local_use = MiniProtocolUse::Diffusion;
    prep.established_connections.push(record);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);

    match ps_state(&running).outbound_peers.get(&old) {
        Some(OutboundIntent::Connected(bearer)) => {
            assert_eq!(bearer.wanted, MiniProtocolUse::None);
            assert_eq!(bearer.id, outbound_id);
        }
        other => panic!("handshake stayed cool, got {other:?}"),
    }
    assert!(ps_state(&running).demoted_until.contains_key(&old));
    assert!(!ps_state(&running).inbound_peers.contains_key(&old));
    assert!(!manager_sends(&running).iter().any(|msg| matches!(
        msg,
        ManagerMessage::SetLocalUse { peer, local_use, .. }
            if *peer == old && *local_use == MiniProtocolUse::Diffusion
    )));
}

#[test]
fn a_failed_handshake_ends_the_opened_dial() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(1),
            conn: Some(conn_id),
            since: sim_t0(),
            candidate: PeerCandidate::from(peer),
        },
    );
    let mut failures = BTreeMap::new();
    failures.insert(peer, observed_now());
    prep.scripted_view = Some(peer_view(1, Vec::new(), failures));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(!ps_state(&running).outbound_peers.contains_key(&peer));
    assert!(ps_state(&running).dial_holdoff.contains_key(&PeerCandidate::from(peer)));
    assert!(disconnects(&running).is_empty());
}

#[test]
fn a_failed_handshake_leaves_a_lowered_inbound_down() {
    let name = relay();
    let old = TestPrep::peer("9.9.9.9:9");
    let moved = TestPrep::peer("8.8.8.8:8");
    let mut ids = ConnectionId::initial();
    let inbound_id = ids.get_and_increment();
    let outbound_id = ids.get_and_increment();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), moved);
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, moved)]);
    let mut inbound = adopt(
        &view_conn(old, inbound_id, ConnectionDirection::Inbound, MiniProtocolUse::Diffusion),
        MiniProtocolUse::None,
    );
    inbound.local_use_sent_at = Some(sim_t0());
    prep.state.inbound_peers.insert(old, inbound);
    prep.state.outbound_peers.insert(
        old,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(3),
            conn: Some(outbound_id),
            since: sim_t0(),
            candidate: name.clone(),
        },
    );
    prep.state.demoted_until.insert(old, sim_t0() + Duration::from_secs(24 * 60 * 60));
    let mut failures = BTreeMap::new();
    failures.insert(old, observed_now());
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(old, inbound_id, ConnectionDirection::Inbound, MiniProtocolUse::Diffusion)],
        failures,
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);

    let state = ps_state(&running);
    assert_eq!(state.inbound_peers.get(&old).expect("inbound kept").wanted, MiniProtocolUse::None);
    assert!(state.demoted_until.contains_key(&old));
    assert!(!state.outbound_peers.contains_key(&old));
    assert!(!manager_sends(&running).iter().any(|msg| matches!(
        msg,
        ManagerMessage::SetLocalUse { peer, local_use, .. }
            if *peer == old && *local_use == MiniProtocolUse::Diffusion
    )));
}

#[test]
fn an_outbound_close_keeps_a_lowered_inbound_down() {
    let name = relay();
    let old = TestPrep::peer("9.9.9.9:9");
    let moved = TestPrep::peer("8.8.8.8:8");
    let mut ids = ConnectionId::initial();
    let inbound_id = ids.get_and_increment();
    let outbound_id = ids.get_and_increment();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), moved);
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, moved)]);
    let mut inbound = adopt(
        &view_conn(old, inbound_id, ConnectionDirection::Inbound, MiniProtocolUse::Diffusion),
        MiniProtocolUse::None,
    );
    inbound.local_use_sent_at = Some(sim_t0());
    prep.state.inbound_peers.insert(old, inbound);
    prep.state.outbound_peers.insert(
        old,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(3),
            conn: Some(outbound_id),
            since: sim_t0(),
            candidate: name,
        },
    );
    prep.state.demoted_until.insert(old, sim_t0() + Duration::from_secs(24 * 60 * 60));
    let mut view = close_at_start(old, outbound_id);
    view.connections = vec![view_conn(old, inbound_id, ConnectionDirection::Inbound, MiniProtocolUse::Diffusion)];
    prep.scripted_view = Some(view);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);

    let state = ps_state(&running);
    assert_eq!(state.inbound_peers.get(&old).expect("inbound kept").wanted, MiniProtocolUse::None);
    assert!(state.demoted_until.contains_key(&old));
    assert!(!state.outbound_peers.contains_key(&old));
    assert!(!manager_sends(&running).iter().any(|msg| matches!(
        msg,
        ManagerMessage::SetLocalUse { peer, local_use, .. }
            if *peer == old && *local_use == MiniProtocolUse::Diffusion
    )));
}

#[test]
fn an_older_connect_failure_leaves_the_opened_dial() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(1),
            conn: Some(conn_id),
            since: sim_t0() + Duration::from_secs(30),
            candidate: PeerCandidate::from(peer),
        },
    );
    let mut failures = BTreeMap::new();
    failures.insert(peer, observed_now());
    prep.scripted_view = Some(peer_view(1, Vec::new(), failures));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(
        matches!(ps_state(&running).outbound_peers.get(&peer), Some(OutboundIntent::Dialing { conn: Some(id), .. }) if *id == conn_id)
    );
}

#[test]
fn an_empty_static_answer_drops_the_socket() {
    let name = PeerCandidate::host("host-a.example".parse().unwrap(), 3001);
    let peer = TestPrep::peer("9.9.9.9:9");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), peer);
    prep.state
        .outbound_peers
        .insert(peer, connected(peer, conn_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
            candidate: name.clone(),
            origin: crate::performance::PeerSource::Static,
            peer: None,
            failure: Some(amaru_ouroboros::LookupClass::NoData),
            recheck_after: Some(Duration::from_secs(60)),
        })],
    );

    let state = ps_state(&running);
    assert!(!state.bound.contains_key(&name));
    assert!(state.static_monitored.contains(&name));
    match state.outbound_peers.get(&peer) {
        Some(OutboundIntent::Connected(bearer)) => assert_eq!(bearer.wanted, MiniProtocolUse::None),
        other => panic!("old socket lowered, got {other:?}"),
    }
    let sends = manager_sends(&running);
    assert!(sends.iter().any(|msg| matches!(msg, ManagerMessage::ForgetStatic(forgotten) if *forgotten == peer)));
    assert!(sends.iter().any(|msg| matches!(
        msg,
        ManagerMessage::SetLocalUse { peer: lowered, local_use, .. }
            if *lowered == peer && *local_use == MiniProtocolUse::None
    )));
    assert!(!sends.iter().any(|msg| matches!(msg, ManagerMessage::Disconnect(_, _))));
}

#[test]
fn a_failed_static_lookup_keeps_the_socket() {
    let name = PeerCandidate::host("host-a.example".parse().unwrap(), 3001);
    let peer = TestPrep::peer("9.9.9.9:9");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), peer);
    prep.state
        .outbound_peers
        .insert(peer, connected(peer, conn_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
            candidate: name.clone(),
            origin: crate::performance::PeerSource::Static,
            peer: None,
            failure: Some(amaru_ouroboros::LookupClass::Other),
            recheck_after: Some(Duration::from_secs(60)),
        })],
    );

    let state = ps_state(&running);
    assert_eq!(state.bound.get(&name).copied(), Some(peer));
    assert!(matches!(state.outbound_peers.get(&peer), Some(OutboundIntent::Connected(_))));
    assert!(state.static_monitored.contains(&name));
    let sends = manager_sends(&running);
    assert!(!sends.iter().any(|msg| matches!(msg, ManagerMessage::ForgetStatic(_))));
    assert!(!sends.iter().any(|msg| matches!(msg, ManagerMessage::Disconnect(_, _))));
}

#[test]
fn a_failed_dial_is_matched_by_its_id() {
    let failed = TestPrep::peer("10.0.0.1:1");
    let kept = TestPrep::peer("10.0.0.2:2");
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    let dialing = |peer, raw| OutboundIntent::Dialing {
        id: amaru_protocols::dialer::DialId::new(raw),
        conn: None,
        since: sim_t0(),
        candidate: PeerCandidate::from(peer),
    };
    prep.state.outbound_peers.insert(failed, dialing(failed, 7));
    prep.state.outbound_peers.insert(kept, dialing(kept, 8));

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::DialReported(amaru_protocols::dialer::DialReport::Failed {
            id: amaru_protocols::dialer::DialId::new(7),
        })],
    );

    let state = ps_state(&running);
    assert!(!state.outbound_peers.contains_key(&failed));
    assert!(matches!(state.outbound_peers.get(&kept), Some(OutboundIntent::Dialing { id, .. }) if id.raw() == 8));
}

#[test]
fn a_connected_later_address_covers_the_static_name() {
    let head = TestPrep::peer("9.9.9.9:9");
    let other = TestPrep::peer("8.8.8.8:8");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, head), (NON_SRV_PRIORITY, other)]);
    prep.state.bound.insert(name.clone(), other);
    prep.state.outbound_peers.insert(
        other,
        connected(other, ConnectionId::initial(), MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion),
    );
    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Initialize);
    assert!(dialer_sends(&running).is_empty(), "the live address already covers the name");
    assert!(ps_state(&running).outbound_peers.contains_key(&other));
    assert!(!ps_state(&running).outbound_peers.contains_key(&head));
}

#[test]
fn a_reresolve_keeps_a_later_address_that_is_still_listed() {
    let head = TestPrep::peer("9.9.9.9:9");
    let other = TestPrep::peer("8.8.8.8:8");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, head), (NON_SRV_PRIORITY, other)]);
    prep.state.bound.insert(name.clone(), other);
    prep.state.outbound_peers.insert(
        other,
        connected(other, ConnectionId::initial(), MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion),
    );

    let (running, _guards, _logs) = setup(
        &prep,
        PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
            candidate: name.clone(),
            origin: crate::performance::PeerSource::Static,
            peer: Some(head),
            failure: None,
            recheck_after: None,
        }),
    );
    assert!(dialer_sends(&running).is_empty(), "the head is not dialled over the live address");
    assert!(!manager_sends(&running).iter().any(|msg| matches!(
        msg,
        ManagerMessage::SetLocalUse { peer, local_use, .. }
            if *peer == other && *local_use == MiniProtocolUse::None
    )));
    let state = ps_state(&running);
    assert_eq!(state.bound.get(&name).copied(), Some(other));
    assert_eq!(wanted(&state, other), MiniProtocolUse::Diffusion);
    assert!(!state.outbound_peers.contains_key(&head));
}

#[test]
fn a_forgotten_head_dials_the_next_address() {
    let head = TestPrep::peer("9.9.9.9:9");
    let other = TestPrep::peer("8.8.8.8:8");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.forgotten.insert(head);
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, head), (NON_SRV_PRIORITY, other)]);

    let (running, _guards, _logs) = setup(&prep, resolved(name, head));
    assert_eq!(
        dialer_sends(&running),
        vec![DialerMsg::Dial { id: amaru_protocols::dialer::DialId::new(1), peer: other, alternatives: Vec::new() }]
    );
}

#[test]
fn a_forgotten_head_does_not_take_an_address_another_dial_owns() {
    let head = TestPrep::peer("9.9.9.9:9");
    let other = TestPrep::peer("8.8.8.8:8");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.forgotten.insert(head);
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, head), (NON_SRV_PRIORITY, other)]);
    prep.state.outbound_peers.insert(
        other,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(7),
            since: sim_t0(),
            candidate: PeerCandidate::from(other),
            conn: None,
        },
    );

    let (running, _guards, _logs) = setup(&prep, resolved(name.clone(), head));

    assert!(dialer_sends(&running).is_empty());
    match ps_state(&running).outbound_peers.get(&other) {
        Some(OutboundIntent::Dialing { id, .. }) => {
            assert_eq!(*id, amaru_protocols::dialer::DialId::new(7));
        }
        other_intent => panic!("the other dial stays, got {other_intent:?}"),
    }
    assert!(ps_state(&running).dial_holdoff.contains_key(&name));
}

#[test]
fn a_failover_rebinds_only_the_name_it_dialled() {
    let head = TestPrep::peer("9.9.9.9:9");
    let other = TestPrep::peer("8.8.8.8:8");
    let dialled = relay();
    let shared = PeerCandidate::host("other.example".parse().unwrap(), 3001);
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(dialled.clone(), head);
    prep.state.bound.insert(shared.clone(), head);
    prep.state.outbound_peers.insert(
        head,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(4),
            since: sim_t0(),
            candidate: dialled.clone(),
            conn: None,
        },
    );

    let (running, _guards, _logs) = setup(
        &prep,
        PeerSelectionMsg::DialReported(amaru_protocols::dialer::DialReport::Established {
            id: amaru_protocols::dialer::DialId::new(4),
            peer: other,
            conn_id: ConnectionId::initial(),
        }),
    );

    let state = ps_state(&running);
    assert_eq!(state.bound.get(&dialled).copied(), Some(other));
    assert!(!state.bound.contains_key(&shared), "a name that only shared the head is free");
    assert!(state.outbound_peers.contains_key(&other));
    assert!(!state.outbound_peers.contains_key(&head));
}

#[test]
fn a_failover_keeps_a_name_bound_to_a_live_inbound() {
    let head = TestPrep::peer("9.9.9.9:9");
    let other = TestPrep::peer("8.8.8.8:8");
    let dialled = relay();
    let shared = PeerCandidate::host("other.example".parse().unwrap(), 3001);
    let mut ids = ConnectionId::initial();
    let inbound_id = ids.get_and_increment();
    let outbound_id = ids.get_and_increment();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(dialled.clone(), head);
    prep.state.bound.insert(shared.clone(), head);
    let mut inbound =
        adopt(&view_conn(head, inbound_id, ConnectionDirection::Inbound, MiniProtocolUse::None), MiniProtocolUse::None);
    inbound.local_use_sent_at = Some(sim_t0());
    prep.state.inbound_peers.insert(head, inbound);
    prep.state.outbound_peers.insert(
        head,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(4),
            since: sim_t0(),
            candidate: dialled.clone(),
            conn: None,
        },
    );

    let (running, _guards, _logs) = setup(
        &prep,
        PeerSelectionMsg::DialReported(amaru_protocols::dialer::DialReport::Established {
            id: amaru_protocols::dialer::DialId::new(4),
            peer: other,
            conn_id: outbound_id,
        }),
    );

    let state = ps_state(&running);
    assert_eq!(state.bound.get(&dialled).copied(), Some(other));
    assert_eq!(state.bound.get(&shared).copied(), Some(head));
}

#[test]
fn a_forgotten_head_skips_an_address_another_dial_has_queued() {
    let head = TestPrep::peer("9.9.9.9:9");
    let busy = TestPrep::peer("8.8.8.8:8");
    let free = TestPrep::peer("7.7.7.7:7");
    let owner = TestPrep::peer("6.6.6.6:6");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.forgotten.insert(head);
    prep.resolutions
        .insert(name.clone(), vec![(NON_SRV_PRIORITY, head), (NON_SRV_PRIORITY, busy), (NON_SRV_PRIORITY, free)]);
    prep.state.outbound_peers.insert(
        owner,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(3),
            since: sim_t0(),
            candidate: PeerCandidate::from(owner),
            conn: None,
        },
    );
    prep.state.dial_addresses.insert(amaru_protocols::dialer::DialId::new(3), BTreeSet::from([owner, busy]));

    let (running, _guards, _logs) = setup(&prep, resolved(name, head));

    assert_eq!(
        dialer_sends(&running),
        vec![DialerMsg::Dial { id: amaru_protocols::dialer::DialId::new(1), peer: free, alternatives: Vec::new() }]
    );
    assert!(ps_state(&running).outbound_peers.contains_key(&owner));
}

#[test]
fn a_claimed_head_dials_the_next_free_address() {
    let head = TestPrep::peer("9.9.9.9:9");
    let free = TestPrep::peer("7.7.7.7:7");
    let owner = TestPrep::peer("6.6.6.6:6");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, head), (NON_SRV_PRIORITY, free)]);
    prep.state.outbound_peers.insert(
        owner,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(3),
            since: sim_t0(),
            candidate: PeerCandidate::from(owner),
            conn: None,
        },
    );
    prep.state.dial_addresses.insert(amaru_protocols::dialer::DialId::new(3), BTreeSet::from([owner, head]));

    let (running, _guards, _logs) = setup(&prep, resolved(name, head));

    assert_eq!(
        dialer_sends(&running),
        vec![DialerMsg::Dial { id: amaru_protocols::dialer::DialId::new(1), peer: free, alternatives: Vec::new() }]
    );
}

#[test]
fn an_added_peer_does_not_take_an_address_another_dial_has_queued() {
    let busy = TestPrep::peer("8.8.8.8:8");
    let owner = TestPrep::peer("6.6.6.6:6");
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.outbound_peers.insert(
        owner,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(3),
            since: sim_t0(),
            candidate: PeerCandidate::from(owner),
            conn: None,
        },
    );
    prep.state.dial_addresses.insert(amaru_protocols::dialer::DialId::new(3), BTreeSet::from([owner, busy]));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::AddPeer(busy));

    assert!(dialer_sends(&running).is_empty());
    assert!(ps_state(&running).outbound_peers.contains_key(&owner));
    assert!(!ps_state(&running).outbound_peers.contains_key(&busy));
}

#[test]
fn a_forgotten_static_peer_does_not_block_the_next() {
    let forgotten = TestPrep::peer("1.1.1.1:1");
    let later = TestPrep::peer("9.9.9.9:9");
    let mut prep = test_prep(&["1.1.1.1:1", "9.9.9.9:9"]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.forgotten.insert(forgotten);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Initialize);

    assert_eq!(dialer_sends(&running), vec![socket_dial(later)]);
    assert!(ps_state(&running).dial_holdoff.contains_key(&PeerCandidate::from(forgotten)));
}

#[test]
fn a_lost_dial_keeps_a_queued_address_until_the_dialer_answers() {
    let head = TestPrep::peer("4.4.4.4:4");
    let busy = TestPrep::peer("8.8.8.8:8");
    let later = TestPrep::peer("9.9.9.9:9");
    let mut prep = test_prep(&["8.8.8.8:8", "9.9.9.9:9"]);
    prep.state.target_upstream_peers = 0;
    prep.state.connection_timeout = Duration::ZERO;
    far_deadlines(&mut prep.state);
    let since = amaru_pure_stage::Instant::at_offset(Duration::from_secs(2), start_in_era().relative_time);
    let id = amaru_protocols::dialer::DialId::new(3);
    prep.state
        .outbound_peers
        .insert(head, OutboundIntent::Dialing { id, conn: None, since, candidate: PeerCandidate::from(head) });
    prep.state.dial_addresses.insert(id, BTreeSet::from([head, busy]));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);

    assert!(dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Cancel(peer) if *peer == head)));
    assert_eq!(
        dialer_sends(&running).into_iter().filter(|msg| matches!(msg, DialerMsg::Dial { .. })).collect::<Vec<_>>(),
        vec![socket_dial(later)]
    );
    assert!(ps_state(&running).dial_addresses.get(&id).is_some_and(|addrs| addrs.contains(&busy)));
    assert!(!ps_state(&running).outbound_peers.contains_key(&busy));
}

#[test]
fn a_lost_dial_keeps_its_address_through_the_holdoff_wake() {
    let head = TestPrep::peer("4.4.4.4:4");
    let busy = TestPrep::peer("8.8.8.8:8");
    let later = TestPrep::peer("9.9.9.9:9");
    let mut prep = test_prep(&["8.8.8.8:8", "9.9.9.9:9"]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    let since = amaru_pure_stage::Instant::at_offset(Duration::ZERO, start_in_era().relative_time);
    let id = amaru_protocols::dialer::DialId::new(3);
    prep.state
        .outbound_peers
        .insert(head, OutboundIntent::Dialing { id, conn: None, since, candidate: PeerCandidate::from(head) });
    prep.state.dial_addresses.insert(id, BTreeSet::from([head, busy]));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    drive_until(&mut running, sim_t0() + DIAL_HOLDOFF);

    let dials: Vec<_> =
        dialer_sends(&running).into_iter().filter(|msg| matches!(msg, DialerMsg::Dial { .. })).collect();
    assert_eq!(dials, vec![socket_dial(later)]);
    assert!(ps_state(&running).dial_addresses.get(&id).is_some_and(|addrs| addrs.contains(&busy)));
    assert!(!ps_state(&running).outbound_peers.contains_key(&busy));
}

#[test]
fn a_dial_with_several_addresses_is_not_cancelled_at_the_first_timeout() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.target_downstream_peers = 0;
    prep.state.connection_timeout = Duration::from_secs(2);
    far_deadlines(&mut prep.state);
    let id = amaru_protocols::dialer::DialId::new(4);
    prep.state.dial_widths.insert(id, 4);
    prep.state
        .outbound_peers
        .insert(peer, OutboundIntent::Dialing { id, conn: None, since: sim_t0(), candidate: relay() });
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let one = prep.state.connection_timeout + super::DIAL_LOST_GRACE + Duration::from_secs(1);
    drive_until(&mut running, sim_t0() + one);
    assert!(matches!(ps_state(&running).outbound_peers.get(&peer), Some(OutboundIntent::Dialing { conn: None, .. })));
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Cancel(_))));

    let all = prep.state.connection_timeout.saturating_mul(4) + super::DIAL_LOST_GRACE;
    drive_until(&mut running, sim_t0() + all);
    assert!(!ps_state(&running).outbound_peers.contains_key(&peer));
    assert!(dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Cancel(cancelled) if *cancelled == peer)));
}

#[test]
fn a_resolved_name_dials_every_address_in_order() {
    let head = TestPrep::peer("9.9.9.9:9");
    let other = TestPrep::peer("8.8.8.8:8");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.resolutions.insert(name.clone(), vec![(NON_SRV_PRIORITY, head), (NON_SRV_PRIORITY, other)]);

    let (running, _guards, _logs) = setup(&prep, resolved(name, head));
    assert_eq!(
        dialer_sends(&running),
        vec![DialerMsg::Dial { id: amaru_protocols::dialer::DialId::new(1), peer: head, alternatives: vec![other] }]
    );
}

#[test]
fn a_peer_is_forgotten_after_five_failed_dials() {
    let peer = TestPrep::peer("10.0.0.1:1");
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.dial_failures.insert(peer, 4);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(3),
            conn: None,
            since: sim_t0(),
            candidate: PeerCandidate::from(peer),
        },
    );

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::DialReported(amaru_protocols::dialer::DialReport::Failed {
            id: amaru_protocols::dialer::DialId::new(3),
        })],
    );
    let state = ps_state(&running);
    assert!(state.forgotten.contains(&peer));
    assert!(!state.outbound_peers.contains_key(&peer));
    assert!(!state.dial_holdoff.contains_key(&PeerCandidate::from(peer)));
}

#[test]
fn a_configured_peer_is_not_forgotten_after_five_failed_dials() {
    let peer = TestPrep::peer("10.0.0.1:1");
    let mut prep = test_prep(&["10.0.0.1:1"]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.dial_failures.insert(peer, 4);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(3),
            conn: None,
            since: sim_t0(),
            candidate: PeerCandidate::from(peer),
        },
    );

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::DialReported(amaru_protocols::dialer::DialReport::Failed {
            id: amaru_protocols::dialer::DialId::new(3),
        })],
    );
    let state = ps_state(&running);
    let hold = failed_dial_hold(5, [0x42; 32]);
    assert!(!state.forgotten.contains(&peer));
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(peer)).copied(), Some(sim_t0() + hold));
}

#[test]
fn a_banned_static_peer_is_not_dialed() {
    let peer = TestPrep::peer("10.0.0.1:1");
    let mut prep = test_prep(&["10.0.0.1:1"]);
    prep.state.target_upstream_peers = 0;
    prep.state.cooldowns.cooldown_until.insert(peer, sim_t0() + Duration::from_secs(60));
    far_deadlines(&mut prep.state);
    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
}

#[test]
fn initialize_dials_static_peers_and_arms_one_timeout() {
    let prep = test_prep(&["10.0.0.1:1", "10.0.0.2:2"]);
    let (running, _guards, mut logs) = setup(&prep, PeerSelectionMsg::Initialize);
    assert_eq!(dialer_sends(&running).iter().filter(|msg| matches!(msg, DialerMsg::Dial { .. })).count(), 2);
    let delays = timeout_delays(&running);
    assert_eq!(delays.len(), 1);
    assert_eq!(delays[0], Duration::from_secs(1));
    logs.assert_and_remove(Level::INFO, &["peer_selection.connect_initial", "static_peers=2"])
        .assert_no_remaining_at([Level::WARN, Level::ERROR]);
}

#[test]
fn refill_after_a_close_dials_the_next_static_peer() {
    let gone = TestPrep::peer("1.1.1.1:1");
    let next = TestPrep::peer("2.2.2.2:2");
    let mut prep = test_prep(&["2.2.2.2:2"]);
    prep.state.target_upstream_peers = 1;
    prep.state
        .outbound_peers
        .insert(gone, connected(gone, ConnectionId::initial(), MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(dialer_sends(&running), vec![socket_dial(next)]);
    assert!(!ps_state(&running).outbound_peers.contains_key(&gone));
}

#[test]
fn connect_and_close_between_ticks_resolves_on_the_next_round() {
    let gone = TestPrep::peer("1.1.1.1:1");
    let next = TestPrep::peer("2.2.2.2:2");
    let at = ObservedAt::new(
        Duration::from_secs(crate::stages::peer_selection::test_setup::SIM_INITIAL_CLOCK_SECS),
        start_in_era().relative_time,
    );
    let conn_id = ConnectionId::initial();
    let mut peers = PeerPerformance::new();
    peers.record_connection_established(
        ConnectionRecord {
            peer: PeerCandidate::from(gone),
            conn_id,
            direction: ConnectionDirection::Outbound,
            full_duplex: false,
            advertisable: false,
            local_use: MiniProtocolUse::None,
            remote_initiators: RemoteInitiators::default(),
            established_at: at,
        },
        at,
    );
    peers.record_connection_closed(&PeerCandidate::from(gone), conn_id, CloseReason::BearerEnded, at);
    let view = peers.query_peer_view(0).expect("establish and close move the generation");
    assert!(view.connections.is_empty(), "the bearer is already gone");
    assert_eq!(
        view.closes.get(&PeerCandidate::from(gone)).copied(),
        Some(DialOutcome::Closed { at, reason: CloseReason::BearerEnded, conn_id, uninteresting: false })
    );

    let mut prep = test_prep(&["2.2.2.2:2"]);
    prep.state.target_upstream_peers = 1;
    // The clock is still the dial start, ten seconds short of the lost-dial deadline.
    prep.state.outbound_peers.insert(
        gone,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: Some(conn_id),
            since: sim_t0(),
            candidate: PeerCandidate::from(gone),
        },
    );
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(view);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(!state.outbound_peers.contains_key(&gone), "the dial is still in flight");
    assert!(!state.dial_holdoff.contains_key(&PeerCandidate::from(gone)), "a close is not a connect failure");
    assert_eq!(dialer_sends(&running), vec![socket_dial(next)]);
    assert!(matches!(state.outbound_peers.get(&next), Some(OutboundIntent::Dialing { .. })));
}

#[test]
fn an_uninteresting_close_while_dialing_holds_a_static_peer() {
    let gone = TestPrep::peer("1.1.1.1:1");
    let next = TestPrep::peer("2.2.2.2:2");
    let host = PeerCandidate::host("relay.example".parse().unwrap(), 4201);
    let at = ObservedAt::new(Duration::from_secs(SIM_INITIAL_CLOCK_SECS), start_in_era().relative_time);
    let conn_id = ConnectionId::initial();
    let mut closes = BTreeMap::new();
    closes.insert(
        PeerCandidate::from(gone),
        DialOutcome::Closed { at, reason: CloseReason::BearerEnded, conn_id, uninteresting: true },
    );
    let view = PeerView {
        generation: 1,
        connections: Vec::new(),
        connect_failures: BTreeMap::new(),
        closes,
        uninteresting: Vec::new(),
        idle_closes: Vec::new(),
    };

    let mut prep = test_prep(&["1.1.1.1:1", "2.2.2.2:2"]);
    prep.state.target_upstream_peers = 1;
    prep.state.outbound_peers.insert(
        gone,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: Some(conn_id),
            since: sim_t0(),
            candidate: PeerCandidate::from(gone),
        },
    );
    prep.state.bound.insert(host.clone(), gone);
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(view);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(!state.outbound_peers.contains_key(&gone));
    assert!(!state.bound.contains_key(&host), "the hostname is unbound after the close");
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(gone)).copied(), Some(sim_t0() + DIAL_HOLDOFF));
    assert_eq!(state.dial_holdoff.get(&host).copied(), Some(sim_t0() + DIAL_HOLDOFF));
    assert_eq!(dialer_sends(&running), vec![socket_dial(next)]);
}

#[test]
fn an_uninteresting_close_after_adopt_holds_a_static_peer() {
    let gone = TestPrep::peer("1.1.1.1:1");
    let next = TestPrep::peer("2.2.2.2:2");
    let host = PeerCandidate::host("relay.example".parse().unwrap(), 4201);
    let at = ObservedAt::new(Duration::from_secs(SIM_INITIAL_CLOCK_SECS), start_in_era().relative_time);
    let conn_id = ConnectionId::initial();
    let mut closes = BTreeMap::new();
    closes.insert(
        PeerCandidate::from(gone),
        DialOutcome::Closed { at, reason: CloseReason::BearerEnded, conn_id, uninteresting: true },
    );
    let view = PeerView {
        generation: 1,
        connections: Vec::new(),
        connect_failures: BTreeMap::new(),
        closes,
        uninteresting: Vec::new(),
        idle_closes: Vec::new(),
    };

    let mut prep = test_prep(&["1.1.1.1:1", "2.2.2.2:2"]);
    prep.state.target_upstream_peers = 1;
    prep.state
        .outbound_peers
        .insert(gone, connected(gone, conn_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
    prep.state.bound.insert(host.clone(), gone);
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(view);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(!state.outbound_peers.contains_key(&gone));
    assert!(!state.bound.contains_key(&host), "the hostname is unbound after the close");
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(gone)).copied(), Some(sim_t0() + DIAL_HOLDOFF));
    assert_eq!(state.dial_holdoff.get(&host).copied(), Some(sim_t0() + DIAL_HOLDOFF));
    assert_eq!(dialer_sends(&running), vec![socket_dial(next)]);
}

#[test]
fn dial_with_no_outcome_is_held_off() {
    let peer = TestPrep::peer("4.4.4.4:4");
    let mut prep = test_prep(&["4.4.4.4:4"]);
    prep.state.target_upstream_peers = 1;
    prep.state.connection_timeout = Duration::ZERO;
    let since = amaru_pure_stage::Instant::at_offset(Duration::from_secs(2), start_in_era().relative_time);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since,
            candidate: PeerCandidate::from(peer),
        },
    );
    far_deadlines(&mut prep.state);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(state.outbound_peers.is_empty());
    assert!(state.dial_holdoff.contains_key(&PeerCandidate::from(peer)));
    assert!(manager_sends(&running).is_empty());
}

#[test]
fn a_dial_handed_over_after_cancel_is_disconnected_by_id() {
    let peer = TestPrep::peer("5.5.5.6:6");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: PeerCandidate::from(peer),
        },
    );
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, conn_id, ConnectionDirection::Outbound, MiniProtocolUse::Diffusion)],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::adversarial(peer), PeerSelectionMsg::Tick],
    );
    assert!(dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Cancel(p) if *p == peer)));
    assert!(
        manager_sends(&running)
            .iter()
            .any(|msg| matches!(msg, ManagerMessage::Disconnect(p, id) if *p == peer && *id == conn_id))
    );
}

#[test]
fn banning_a_live_connection_disconnects_it_by_id_on_the_next_round() {
    let peer = TestPrep::peer("5.5.5.7:7");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state
        .outbound_peers
        .insert(peer, connected(peer, conn_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, conn_id, ConnectionDirection::Outbound, MiniProtocolUse::Diffusion)],
        BTreeMap::new(),
    ));

    let (banned, _guards, _logs) = setup(&prep, PeerSelectionMsg::adversarial(peer));
    assert!(manager_sends(&banned).is_empty(), "the ban waits for the next round");
    assert!(matches!(ps_state(&banned).outbound_peers.get(&peer), Some(OutboundIntent::Connected(_))));

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::adversarial(peer), PeerSelectionMsg::Tick],
    );
    assert_eq!(manager_sends(&running), vec![ManagerMessage::Disconnect(peer, conn_id)]);
    assert!(!ps_state(&running).outbound_peers.contains_key(&peer));
}

#[test]
fn a_banned_connection_is_disconnected_when_the_view_is_unchanged() {
    let peer = TestPrep::peer("5.5.5.8:8");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state
        .outbound_peers
        .insert(peer, connected(peer, conn_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
    far_deadlines(&mut prep.state);

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::adversarial(peer), PeerSelectionMsg::Tick],
    );
    assert_eq!(manager_sends(&running), vec![ManagerMessage::Disconnect(peer, conn_id)]);
    assert!(!ps_state(&running).outbound_peers.contains_key(&peer));
}

#[test]
fn banned_inbound_reconnect_is_disconnected() {
    let peer = TestPrep::peer("5.5.5.5:5");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.cooldowns.cooldown_until.insert(peer, sim_t0() + Duration::from_secs(60));
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None)],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(manager_sends(&running), vec![ManagerMessage::Disconnect(peer, conn_id)]);
    assert!(!ps_state(&running).inbound_peers.contains_key(&peer));
}

#[test]
fn repeated_adversarial_reports_record_one_ban() {
    let peer = TestPrep::peer("6.6.6.6:6");
    let prep = test_prep(&[]);
    let (running, _guards, mut logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::adversarial(peer), PeerSelectionMsg::adversarial(peer), PeerSelectionMsg::adversarial(peer)],
    );
    assert!(manager_sends(&running).is_empty());
    assert_eq!(counted_external::<crate::performance::PeerAdversarialEffect>(&running), 1);
    assert_eq!(
        ps_state(&running).cooldowns.cooldown_until.get(&peer).copied(),
        Some(sim_t0() + Duration::from_secs(1))
    );
    logs.assert_and_remove(Level::DEBUG, &["peer_selection.peer.adversarial_duplicate"])
        .assert_and_remove(Level::DEBUG, &["peer_selection.peer.adversarial_duplicate"]);
    let _ = logs;
}

#[test]
fn a_round_sends_at_most_upstream_plus_downstream_commands() {
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    prep.state.target_downstream_peers = 1;
    far_deadlines(&mut prep.state);
    let mut ids = ConnectionId::initial();
    let mut connections = Vec::new();
    for n in 1..=5u16 {
        let peer = TestPrep::peer(&format!("7.0.0.{n}:7"));
        let conn_id = ids.get_and_increment();
        prep.state.cooldowns.cooldown_until.insert(peer, sim_t0() + Duration::from_secs(60));
        connections.push(view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None));
    }
    let peers: Vec<Peer> = connections.iter().map(|conn| literal_socket(&conn.peer).expect("socket")).collect();
    for conn in &connections {
        prep.state
            .inbound_peers
            .insert(literal_socket(&conn.peer).expect("socket"), adopt(conn, MiniProtocolUse::None));
    }
    prep.scripted_view = Some(peer_view(1, connections, BTreeMap::new()));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let disconnects = |running: &SimulationRunning| {
        manager_sends(running).into_iter().filter(|msg| matches!(msg, ManagerMessage::Disconnect(..))).count()
    };
    assert_eq!(disconnects(&running), 2);
    let state = ps_state(&running);
    assert_eq!(state.seen_generation, 0, "a deferred disconnect keeps the view for the next tick");
    for peer in &peers[..2] {
        assert!(!state.inbound_peers.contains_key(peer), "{peer} was disconnected");
    }
    for peer in &peers[2..] {
        assert!(state.inbound_peers.contains_key(peer), "{peer} is still tracked");
    }

    // The next tick is armed from the clock after this round's effect durations, and the
    // round itself suspends on later sampled effects. One millisecond covers those tails
    // without reaching the tick after that.
    let next = running.now() + super::TICK_INTERVAL + Duration::from_millis(1);
    drive_until(&mut running, next);
    assert_eq!(disconnects(&running), 4);
    let state = ps_state(&running);
    assert_eq!(state.seen_generation, 0);
    assert!(state.inbound_peers.contains_key(&peers[4]));
    assert!(!state.inbound_peers.contains_key(&peers[2]));
    assert!(!state.inbound_peers.contains_key(&peers[3]));

    let next = running.now() + super::TICK_INTERVAL + Duration::from_millis(1);
    drive_until(&mut running, next);
    assert_eq!(disconnects(&running), 5);
    let state = ps_state(&running);
    assert!(state.inbound_peers.is_empty());
    assert_eq!(state.seen_generation, 1);
}

#[test]
fn idle_tick_skips_the_round_when_nothing_is_due() {
    let mut prep = test_prep(&["8.8.8.8:8"]);
    far_deadlines(&mut prep.state);
    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(counted_external::<crate::performance::SelectOutboundEffect>(&running), 0);
    assert_eq!(counted_external::<crate::effects::GenerateRandomSeed>(&running), 0);
    assert_eq!(timeout_delays(&running), vec![Duration::from_secs(1)]);
    assert!(manager_sends(&running).is_empty());
}

#[test]
fn a_due_sweep_runs_a_round_without_a_new_view() {
    let mut prep = test_prep(&[]);
    prep.state.next_churn_at = Some(sim_t0() + Duration::from_secs(3600));
    prep.state.next_sweep_at = Some(sim_t0());
    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(counted_external::<crate::performance::SelectOutboundEffect>(&running), 1);
    assert_eq!(counted_external::<crate::performance::EvictRecordsEffect>(&running), 0);
    assert_eq!(ps_state(&running).next_evict_at, Some(sim_t0() + EVICTION_INTERVAL));
}

#[test]
fn a_due_eviction_deadline_enqueues_one_batch() {
    let banned = TestPrep::peer("1.2.3.4:1");
    let dialing = TestPrep::peer("1.2.3.5:2");
    let mut prep = test_prep(&[]);
    prep.state.next_churn_at = Some(sim_t0() + Duration::from_secs(3600));
    prep.state.next_sweep_at = Some(sim_t0() + Duration::from_secs(30));
    prep.state.next_evict_at = Some(sim_t0());
    prep.state.cooldowns.cooldown_until.insert(banned, sim_t0() + Duration::from_secs(60));
    prep.state.outbound_peers.insert(
        dialing,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: PeerCandidate::from(dialing),
        },
    );

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let effects = suspends(&running)
        .into_iter()
        .filter_map(|effect| {
            let Effect::External { effect, .. } = effect else {
                return None;
            };
            effect.cast::<crate::performance::EvictRecordsEffect>().ok().map(|effect| *effect)
        })
        .collect::<Vec<_>>();
    assert_eq!(effects.len(), 1);
    assert!(effects[0].protected_peers.contains(&PeerCandidate::from(banned)));
    assert!(effects[0].protected_peers.contains(&PeerCandidate::from(dialing)));
    assert!(effects[0].protected_candidates.contains(&PeerCandidate::from(dialing)));
    assert_eq!(ps_state(&running).next_evict_at, Some(sim_t0() + EVICTION_INTERVAL));
}

#[test]
fn the_timeout_is_armed_for_the_earliest_deadline() {
    let mut prep = test_prep(&[]);
    far_deadlines(&mut prep.state);
    prep.state
        .dial_holdoff
        .insert(PeerCandidate::from(TestPrep::peer("9.9.9.1:9")), sim_t0() + Duration::from_millis(200));
    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(counted_external::<crate::performance::SelectOutboundEffect>(&running), 0);
    assert_eq!(timeout_delays(&running), vec![Duration::from_millis(200)]);
}

#[test]
fn a_failure_next_to_a_live_outbound_keeps_that_connection() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let conn_id = ConnectionId::initial();
    let alias = PeerCandidate::host("relay.example".parse().unwrap(), 3001);
    let mut prep = test_prep(&[]);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: PeerCandidate::from(peer),
        },
    );
    // A failed dial unbinds the name. Keeping this binding shows the failure was not applied.
    prep.state.bound.insert(alias.clone(), peer);
    far_deadlines(&mut prep.state);
    let mut connect_failures = BTreeMap::new();
    connect_failures.insert(peer, ObservedAt::new(Duration::from_secs(10), start_in_era().relative_time));
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, conn_id, ConnectionDirection::Outbound, MiniProtocolUse::Diffusion)],
        connect_failures,
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    match state.outbound_peers.get(&peer) {
        Some(OutboundIntent::Connected(bearer)) => {
            assert_eq!(bearer.id, conn_id);
            assert_eq!(bearer.wanted, MiniProtocolUse::Diffusion);
        }
        other => panic!("live outbound was not kept: {other:?}"),
    }
    assert!(state.bound.contains_key(&alias), "failure must not unbind the live peer");
    assert!(!manager_sends(&running).iter().any(|msg| matches!(msg, ManagerMessage::Disconnect(..))));
}

#[test]
fn churn_demotes_the_worst_non_static_peer_without_asking_per_peer() {
    let mut prep = test_prep(&[]);
    prep.state.next_churn_at = Some(sim_t0());
    prep.state.next_sweep_at = Some(sim_t0() + Duration::from_secs(30));
    let mut ids = ConnectionId::initial();
    let mut connections = Vec::new();
    for name in ["1.1.1.1:1", "2.2.2.2:2", "3.3.3.3:3"] {
        let peer = TestPrep::peer(name);
        let conn_id = ids.get_and_increment();
        prep.state
            .outbound_peers
            .insert(peer, connected(peer, conn_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
        connections.push(view_conn(peer, conn_id, ConnectionDirection::Outbound, MiniProtocolUse::Diffusion));
    }
    prep.scripted_view = Some(peer_view(1, connections, BTreeMap::new()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let demoted: Vec<_> = manager_sends(&running)
        .into_iter()
        .filter_map(|msg| {
            if let ManagerMessage::SetLocalUse { peer, local_use: MiniProtocolUse::Maintenance, .. } = msg {
                Some(peer)
            } else {
                None
            }
        })
        .collect();
    assert_eq!(demoted, vec![TestPrep::peer("1.1.1.1:1")]);
    assert_eq!(counted_external::<crate::performance::IsStaticPeerEffect>(&running), 0);
}

#[test]
fn a_share_result_with_new_candidates_dials_on_the_next_round() {
    let learned = TestPrep::peer("8.8.8.8:8");
    let donor = TestPrep::peer("9.9.9.9:9");
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    prep.peer_mix = "shared~1".parse().expect("shared-only mix");
    far_deadlines(&mut prep.state);
    prep.learned_share = Some((donor, std::net::SocketAddr::from(learned)));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(dialer_sends(&running), vec![socket_dial(learned)]);
}

fn set_local_uses(running: &SimulationRunning) -> Vec<(Peer, MiniProtocolUse)> {
    manager_sends(running)
        .into_iter()
        .filter_map(|msg| {
            if let ManagerMessage::SetLocalUse { peer, local_use, .. } = msg { Some((peer, local_use)) } else { None }
        })
        .collect()
}

fn wanted_any(state: &PeerSelection, peer: Peer) -> MiniProtocolUse {
    if let Some(bearer) = state.inbound_peers.get(&peer) {
        return bearer.wanted;
    }
    wanted(state, peer)
}

fn wanted(state: &PeerSelection, peer: Peer) -> MiniProtocolUse {
    match state.outbound_peers.get(&peer) {
        Some(OutboundIntent::Connected(bearer)) => bearer.wanted,
        other => panic!("expected a connected bearer for {peer}, got {other:?}"),
    }
}

fn drive_until(running: &mut SimulationRunning, until: amaru_pure_stage::Instant) {
    use amaru_pure_stage::simulation::{Externals, Run, TimeAdvance};
    running.run(Run { time: TimeAdvance::Until(until), externals: Externals::Resolve });
}

#[test]
fn an_uninteresting_mark_demotes_on_the_next_round_and_promotes_when_due() {
    let peer = TestPrep::peer("1.2.3.4:4");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&["1.2.3.4:4"]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.established = Some((peer, conn_id));
    prep.uninteresting = Some((peer, conn_id));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert_eq!(wanted(&state, peer), MiniProtocolUse::Maintenance);
    assert_eq!(state.demoted_until.get(&peer).copied(), Some(sim_t0() + UNINTERESTING_RETRY));
    assert_eq!(set_local_uses(&running), vec![(peer, MiniProtocolUse::Maintenance)]);

    let deadline = sim_t0() + UNINTERESTING_RETRY;
    // The promotion's `SetLocalUse` resumes a few microseconds after the deadline.
    drive_until(&mut running, deadline + Duration::from_millis(1));
    let state = ps_state(&running);
    assert_eq!(wanted(&state, peer), MiniProtocolUse::Diffusion);
    assert!(!state.demoted_until.contains_key(&peer));
    let uses = set_local_uses(&running);
    assert_eq!(uses.first().copied(), Some((peer, MiniProtocolUse::Maintenance)));
    assert_eq!(uses.last().copied(), Some((peer, MiniProtocolUse::Diffusion)));
    assert_eq!(uses.iter().filter(|(_, local_use)| *local_use == MiniProtocolUse::Diffusion).count(), 1);
}

#[test]
fn a_repeated_uninteresting_mark_keeps_the_demotion_deadline() {
    let peer = TestPrep::peer("1.2.3.5:5");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&["1.2.3.5:5"]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.established = Some((peer, conn_id));
    prep.uninteresting = Some((peer, conn_id));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let deadline = ps_state(&running).demoted_until.get(&peer).copied();
    assert_eq!(deadline, Some(sim_t0() + UNINTERESTING_RETRY));

    let performance = running.resources().get::<ResourcePerformance>().expect("performance").clone();
    performance.record_uninteresting(
        PeerCandidate::from(peer),
        conn_id,
        ObservedAt::new(Duration::from_secs(SIM_INITIAL_CLOCK_SECS), start_in_era().relative_time),
    );
    drive_until(&mut running, sim_t0() + Duration::from_secs(1));

    let state = ps_state(&running);
    assert_eq!(wanted(&state, peer), MiniProtocolUse::Maintenance);
    assert_eq!(state.demoted_until.get(&peer).copied(), deadline);
    assert_eq!(set_local_uses(&running), vec![(peer, MiniProtocolUse::Maintenance)]);
}

#[test]
fn an_idle_close_holds_a_static_peer_for_two_seconds() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let mut prep = test_prep(&["9.9.9.9:9"]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    let mut view = peer_view(1, Vec::new(), BTreeMap::new());
    view.idle_closes = vec![PeerCandidate::from(peer)];
    prep.scripted_view = Some(view);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(peer)).copied(), Some(sim_t0() + DIAL_HOLDOFF));
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
}

fn relay() -> PeerCandidate {
    PeerCandidate::host("relay.example".parse().unwrap(), 3001)
}

fn close_at_start(peer: Peer, conn_id: ConnectionId) -> PeerView {
    let at = ObservedAt::new(Duration::from_secs(SIM_INITIAL_CLOCK_SECS), start_in_era().relative_time);
    let mut closes = BTreeMap::new();
    closes.insert(
        PeerCandidate::from(peer),
        DialOutcome::Closed { at, reason: CloseReason::BearerEnded, conn_id, uninteresting: false },
    );
    PeerView {
        generation: 1,
        connections: Vec::new(),
        connect_failures: BTreeMap::new(),
        closes,
        uninteresting: Vec::new(),
        idle_closes: Vec::new(),
    }
}

fn resolved(candidate: PeerCandidate, peer: Peer) -> PeerSelectionMsg {
    PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
        candidate,
        origin: crate::performance::PeerSource::Ledger,
        peer: Some(peer),
        failure: None,
        recheck_after: None,
    })
}

#[test]
fn a_resolved_name_dials_when_the_peer_is_free() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);

    let (running, _guards, mut logs) = setup(&prep, resolved(name.clone(), peer));
    let state = ps_state(&running);
    assert_eq!(
        dialer_sends(&running),
        vec![DialerMsg::Dial { id: amaru_protocols::dialer::DialId::new(1), peer, alternatives: Vec::new() }]
    );
    assert!(matches!(
        state.outbound_peers.get(&peer),
        Some(OutboundIntent::Dialing { candidate, .. }) if candidate == &name
    ));
    assert_eq!(state.bound.get(&name).copied(), Some(peer));
    assert!(state.dial_holdoff.is_empty());
    assert_eq!(counted_external::<crate::performance::NoteDialEffect>(&running), 1);
    logs.assert_and_remove(
        Level::INFO,
        &["peer_selection.peer.added", "peer=\"9.9.9.9:9\"", "candidate=\"relay.example:3001\"", "was_banned=false"],
    );
}

#[test]
fn adopting_a_name_dial_keeps_that_candidate() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), peer);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: name.clone(),
        },
    );
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, conn_id, ConnectionDirection::Outbound, MiniProtocolUse::None)],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    match ps_state(&running).outbound_peers.get(&peer) {
        Some(OutboundIntent::Connected(bearer)) => assert_eq!(bearer.candidate, name),
        other => panic!("expected the dial's candidate on the bearer, got {other:?}"),
    }
}

#[test]
fn a_duplex_inbound_cancels_the_open_dial_and_keeps_its_name() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.bound.insert(name.clone(), peer);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: name.clone(),
        },
    );
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(
        1,
        vec![
            ViewConn::new(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None).full_duplex(true).build(),
        ],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(matches!(
        state.outbound_peers.get(&peer),
        Some(OutboundIntent::Dialing { candidate, .. }) if candidate == &name
    ));
    assert_eq!(state.bound.get(&name).copied(), Some(peer));
    assert!(dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Cancel(cancelled) if *cancelled == peer)));
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
}

#[test]
fn an_open_dial_is_not_replaced_while_it_is_in_flight() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut prep = test_prep(&["9.9.9.9:9"]);
    prep.state.target_upstream_peers = 0;
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: name.clone(),
        },
    );
    far_deadlines(&mut prep.state);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(matches!(
        state.outbound_peers.get(&peer),
        Some(OutboundIntent::Dialing { candidate, .. }) if candidate == &name
    ));
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
}

#[test]
fn a_close_of_another_socket_leaves_the_open_dial() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut prep = test_prep(&["9.9.9.9:9"]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), peer);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: name.clone(),
        },
    );
    prep.scripted_view = Some(close_at_start(peer, ConnectionId::initial()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(matches!(
        state.outbound_peers.get(&peer),
        Some(OutboundIntent::Dialing { candidate, conn: None, .. }) if candidate == &name
    ));
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
    assert!(state.applied_close.is_empty());
}

#[test]
fn a_dropped_dial_releases_its_name() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), peer);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(4),
            conn: None,
            since: sim_t0(),
            candidate: name.clone(),
        },
    );

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::DialReported(amaru_protocols::dialer::DialReport::Dropped {
            id: amaru_protocols::dialer::DialId::new(4),
        })],
    );
    let state = ps_state(&running);
    assert!(state.outbound_peers.is_empty());
    assert!(!state.bound.contains_key(&name));
    assert!(state.dial_holdoff.contains_key(&name));
}

#[test]
fn a_dropped_dial_keeps_a_name_an_inbound_still_uses() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), peer);
    let inbound = view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None);
    prep.state.inbound_peers.insert(peer, adopt(&inbound, MiniProtocolUse::None));
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(4),
            conn: None,
            since: sim_t0(),
            candidate: name.clone(),
        },
    );

    let (running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::DialReported(amaru_protocols::dialer::DialReport::Dropped {
            id: amaru_protocols::dialer::DialId::new(4),
        })],
    );
    let state = ps_state(&running);
    assert!(state.outbound_peers.is_empty());
    assert_eq!(state.bound.get(&name).copied(), Some(peer));
}

#[test]
fn an_opened_dial_stays_past_the_connect_deadline() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.target_downstream_peers = 0;
    prep.state.connection_timeout = Duration::ZERO;
    far_deadlines(&mut prep.state);
    let lost_after = prep.state.dial_lost_after();
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(1),
            conn: Some(conn_id),
            since: sim_t0(),
            candidate: relay(),
        },
    );
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    drive_until(&mut running, sim_t0() + lost_after + Duration::from_secs(1));
    let state = ps_state(&running);
    assert!(
        matches!(state.outbound_peers.get(&peer), Some(OutboundIntent::Dialing { conn: Some(id), .. }) if *id == conn_id)
    );
    assert!(state.dial_holdoff.is_empty());
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Cancel(_))));
}

#[test]
fn a_duplex_inbound_lowers_an_opened_outbound() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let mut ids = ConnectionId::initial();
    let conn_id = ids.get_and_increment();
    let outbound = ids.get_and_increment();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.target_downstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(1),
            conn: Some(outbound),
            since: sim_t0(),
            candidate: relay(),
        },
    );
    prep.scripted_view = Some(peer_view(
        1,
        vec![
            view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::Diffusion),
            view_conn(peer, outbound, ConnectionDirection::Outbound, MiniProtocolUse::Diffusion),
        ],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    match ps_state(&running).outbound_peers.get(&peer) {
        Some(OutboundIntent::Connected(bearer)) => {
            assert_eq!(bearer.id, outbound);
            assert_eq!(bearer.wanted, MiniProtocolUse::None);
        }
        other => panic!("opened outbound lowered, got {other:?}"),
    }
    assert!(set_local_uses(&running).contains(&(peer, MiniProtocolUse::None)));
    assert!(disconnects(&running).is_empty());
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Cancel(_))));
}

#[test]
fn a_close_of_the_dialled_socket_ends_that_dial_once() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut ids = ConnectionId::initial();
    let _inbound = ids.get_and_increment();
    let closed = ids.get_and_increment();
    let mut prep = test_prep(&["9.9.9.9:9"]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), peer);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: Some(closed),
            since: sim_t0(),
            candidate: name.clone(),
        },
    );
    prep.scripted_view = Some(close_at_start(peer, closed));

    let (mut running, _guards, mut logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(state.outbound_peers.is_empty(), "the close holds the refill: {:?}", state.outbound_peers);
    assert_eq!(state.applied_close.get(&peer).copied(), Some(sim_t0()));
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(peer)).copied(), Some(sim_t0() + DIAL_HOLDOFF));
    logs.assert_and_remove(
        Level::DEBUG,
        &["peer_selection.peer.disconnected", "peer=\"9.9.9.9:9\"", "candidate=\"relay.example:3001\""],
    );

    drive_until(&mut running, sim_t0() + DIAL_HOLDOFF + Duration::from_millis(1));
    let state = ps_state(&running);
    assert!(
        matches!(state.outbound_peers.get(&peer), Some(OutboundIntent::Dialing { conn: None, .. })),
        "the refill survives the close that ended the previous dial: {:?}",
        state.outbound_peers.get(&peer)
    );
}

#[test]
fn a_failed_dial_holds_off_and_the_refill_survives_a_stale_close() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut prep = test_prep(&["9.9.9.9:9"]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(7),
            conn: None,
            since: sim_t0(),
            candidate: name,
        },
    );
    prep.scripted_view = Some(close_at_start(peer, ConnectionId::initial()));

    let (mut running, _guards, _logs) = crate::stages::peer_selection::test_setup::setup_preload(
        &prep,
        [PeerSelectionMsg::DialReported(amaru_protocols::dialer::DialReport::Failed {
            id: amaru_protocols::dialer::DialId::new(7),
        })],
    );
    let state = ps_state(&running);
    let hold = failed_dial_hold(1, [0x42; 32]);
    assert!(state.outbound_peers.is_empty(), "the failure holds the refill: {:?}", state.outbound_peers);
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(peer)).copied(), Some(sim_t0() + hold));

    drive_until(&mut running, sim_t0() + hold + Duration::from_millis(1));
    let state = ps_state(&running);
    assert!(
        matches!(state.outbound_peers.get(&peer), Some(OutboundIntent::Dialing { .. })),
        "the refill survives the close that was already in the view: {:?}",
        state.outbound_peers.get(&peer)
    );
}

#[test]
fn a_close_of_the_dialled_socket_ends_the_dial_while_an_inbound_is_up() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut ids = ConnectionId::initial();
    let inbound = ids.get_and_increment();
    let outbound = ids.get_and_increment();
    let mut prep = test_prep(&["9.9.9.9:9"]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), peer);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: Some(outbound),
            since: sim_t0(),
            candidate: name,
        },
    );
    let mut view = close_at_start(peer, outbound);
    view.connections = vec![view_conn(peer, inbound, ConnectionDirection::Inbound, MiniProtocolUse::None)];
    prep.scripted_view = Some(view);

    let (running, _guards, mut logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(state.outbound_peers.is_empty(), "the outbound close holds the refill: {:?}", state.outbound_peers);
    assert_eq!(state.applied_close.get(&peer).copied(), Some(sim_t0()));
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(peer)).copied(), Some(sim_t0() + DIAL_HOLDOFF));
    logs.assert_and_remove(
        Level::DEBUG,
        &["peer_selection.peer.disconnected", "peer=\"9.9.9.9:9\"", "candidate=\"relay.example:3001\""],
    );
}

#[test]
fn a_dial_is_due_when_its_lost_deadline_passes() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let mut prep = test_prep(&[]);
    prep.state.connection_timeout = Duration::ZERO;
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: relay(),
        },
    );
    let lost_after = prep.state.dial_lost_after();

    assert!(!prep.state.lost_dial_due(sim_t0()));
    assert!(prep.state.lost_dial_due(sim_t0() + lost_after));
}

#[test]
fn dropping_a_name_bearer_logs_that_candidate() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    far_deadlines(&mut prep.state);
    let conn = view_conn(peer, conn_id, ConnectionDirection::Outbound, MiniProtocolUse::Diffusion);
    let mut bearer = DesiredBearer::adopt(&conn, MiniProtocolUse::Diffusion, name.clone());
    bearer.local_use_sent_at = Some(sim_t0());
    prep.state.outbound_peers.insert(peer, OutboundIntent::Connected(bearer));
    prep.state.bound.insert(name.clone(), peer);
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (running, _guards, mut logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(!ps_state(&running).outbound_peers.contains_key(&peer));
    logs.assert_and_remove(
        Level::DEBUG,
        &["peer_selection.peer.disconnected", "peer=\"9.9.9.9:9\"", "candidate=\"relay.example:3001\""],
    );
}

#[test]
fn a_ledger_hostname_with_a_duplex_inbound_uses_that_connection() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    prep.peer_mix = "ledger~1".parse().expect("ledger-only mix");
    far_deadlines(&mut prep.state);
    let inbound = view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None);
    prep.state.inbound_peers.insert(peer, adopt(&inbound, MiniProtocolUse::None));

    let (running, _guards, _logs) = setup(&prep, resolved(name.clone(), peer));
    let state = ps_state(&running);
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
    assert_eq!(set_local_uses(&running), vec![(peer, MiniProtocolUse::Diffusion)]);
    assert_eq!(state.bound.get(&name).copied(), Some(peer));
    assert_eq!(wanted_any(&state, peer), MiniProtocolUse::Diffusion);
}

#[test]
fn a_ledger_hostname_with_a_one_way_inbound_is_dialed() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    prep.peer_mix = "ledger~1".parse().expect("ledger-only mix");
    far_deadlines(&mut prep.state);
    let inbound =
        ViewConn::new(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None).full_duplex(false).build();
    prep.state.inbound_peers.insert(peer, adopt(&inbound, MiniProtocolUse::None));

    let (running, _guards, _logs) = setup(&prep, resolved(name.clone(), peer));
    assert!(
        dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { peer: dialed, .. } if *dialed == peer))
    );
}

#[test]
fn a_demoted_duplex_inbound_parks_the_resolved_name() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let conn_id = ConnectionId::initial();
    let until = sim_t0() + Duration::from_secs(10);
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    prep.peer_mix = "ledger~1".parse().expect("ledger-only mix");
    far_deadlines(&mut prep.state);
    prep.state.demoted_until.insert(peer, until);
    let inbound = view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::Maintenance);
    prep.state.inbound_peers.insert(peer, adopt(&inbound, MiniProtocolUse::Maintenance));

    let (running, _guards, _logs) = setup(&prep, resolved(name.clone(), peer));
    let state = ps_state(&running);
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
    assert!(set_local_uses(&running).is_empty());
    assert!(state.bound.is_empty());
    assert_eq!(state.dial_holdoff.get(&name).copied(), Some(until));
}

#[test]
fn an_inbound_close_unbinds_a_name_with_no_outbound() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), peer);
    let inbound = view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::Diffusion);
    prep.state.inbound_peers.insert(peer, adopt(&inbound, MiniProtocolUse::Diffusion));
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(!state.inbound_peers.contains_key(&peer));
    assert!(state.bound.is_empty());
}

#[test]
fn an_inbound_close_keeps_a_name_bound_to_an_outbound() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut ids = ConnectionId::initial();
    let inbound_id = ids.get_and_increment();
    let outbound_id = ids.get_and_increment();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.state.bound.insert(name.clone(), peer);
    let inbound = view_conn(peer, inbound_id, ConnectionDirection::Inbound, MiniProtocolUse::None);
    prep.state.inbound_peers.insert(peer, adopt(&inbound, MiniProtocolUse::None));
    prep.state
        .outbound_peers
        .insert(peer, connected(peer, outbound_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, outbound_id, ConnectionDirection::Outbound, MiniProtocolUse::Diffusion)],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(!state.inbound_peers.contains_key(&peer));
    assert_eq!(state.bound.get(&name).copied(), Some(peer));
}

#[test]
fn a_static_hostname_with_a_duplex_inbound_is_not_dialed_again() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.extra_static.insert(name.clone());
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    let inbound = view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None);
    prep.state.inbound_peers.insert(peer, adopt(&inbound, MiniProtocolUse::None));

    let (running, _guards, _logs) = setup(
        &prep,
        PeerSelectionMsg::Resolved(ResolvePeerCandidateResult {
            candidate: name.clone(),
            origin: crate::performance::PeerSource::Static,
            peer: Some(peer),
            failure: None,
            recheck_after: None,
        }),
    );
    let state = ps_state(&running);
    assert!(!dialer_sends(&running).iter().any(|msg| matches!(msg, DialerMsg::Dial { .. })));
    assert_eq!(set_local_uses(&running), vec![(peer, MiniProtocolUse::Diffusion)]);
    assert_eq!(state.bound.get(&name).copied(), Some(peer));
    assert_eq!(wanted_any(&state, peer), MiniProtocolUse::Diffusion);
}

#[test]
fn a_resolved_name_for_a_live_outbound_is_bound_without_another_dial() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: None,
            since: sim_t0(),
            candidate: PeerCandidate::from(peer),
        },
    );

    let (running, _guards, _logs) = setup(&prep, resolved(name.clone(), peer));
    let state = ps_state(&running);
    assert!(manager_sends(&running).is_empty());
    assert_eq!(state.bound.get(&name).copied(), Some(peer));
    assert!(state.dial_holdoff.is_empty());
    assert_eq!(counted_external::<crate::performance::NoteDialEffect>(&running), 1);
}

#[test]
fn a_resolved_name_for_an_idle_held_peer_is_parked_until_that_deadline() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let until = sim_t0() + UNINTERESTING_RETRY;
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.state.dial_holdoff.insert(PeerCandidate::from(peer), until);

    let (running, _guards, _logs) = setup(&prep, resolved(name.clone(), peer));
    let state = ps_state(&running);
    assert!(manager_sends(&running).is_empty());
    assert!(state.bound.is_empty());
    assert_eq!(state.dial_holdoff.get(&name).copied(), Some(until));
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(peer)).copied(), Some(until));
    assert_eq!(counted_external::<crate::performance::NoteDialEffect>(&running), 0);
}

#[test]
fn a_resolved_name_for_a_cooling_peer_is_parked_until_the_ban_ends() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let until = sim_t0() + Duration::from_secs(60);
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.state.cooldowns.cooldown_until.insert(peer, until);

    let (running, _guards, _logs) = setup(&prep, resolved(name.clone(), peer));
    let state = ps_state(&running);
    assert!(manager_sends(&running).is_empty());
    assert!(state.bound.is_empty());
    assert_eq!(state.dial_holdoff.get(&name).copied(), Some(until));
    assert!(!state.dial_holdoff.contains_key(&PeerCandidate::from(peer)));
    assert_eq!(counted_external::<crate::performance::NoteDialEffect>(&running), 0);
}

#[test]
fn a_resolved_name_is_parked_until_the_later_of_ban_and_holdoff() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let ban = sim_t0() + Duration::from_secs(30);
    let hold = sim_t0() + UNINTERESTING_RETRY;
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.state.cooldowns.cooldown_until.insert(peer, ban);
    prep.state.dial_holdoff.insert(PeerCandidate::from(peer), hold);

    let (running, _guards, _logs) = setup(&prep, resolved(name.clone(), peer));
    assert_eq!(ps_state(&running).dial_holdoff.get(&name).copied(), Some(hold));
    assert!(manager_sends(&running).is_empty());
}

#[test]
fn an_idle_close_holds_off_a_name_that_resolves_to_that_peer() {
    let peer = TestPrep::peer("9.9.9.9:9");
    let name = relay();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    prep.peer_mix = "ledger~1".parse().expect("ledger-only mix");
    far_deadlines(&mut prep.state);
    prep.ledger_write = Some(BTreeSet::from([name.clone()]));
    prep.resolve.insert(name.clone(), BTreeSet::from([peer]));
    let mut view = peer_view(1, Vec::new(), BTreeMap::new());
    view.idle_closes = vec![PeerCandidate::from(peer)];
    prep.scripted_view = Some(view);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    let until = sim_t0() + UNINTERESTING_RETRY;
    assert!(manager_sends(&running).is_empty(), "{:?}", manager_sends(&running));
    assert!(state.bound.is_empty());
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(peer)).copied(), Some(until));
    assert_eq!(state.dial_holdoff.get(&name).copied(), Some(until));
    assert_eq!(counted_external::<crate::performance::NoteDialEffect>(&running), 0);
}

#[test]
fn an_uninteresting_mark_for_a_gone_peer_does_nothing() {
    let peer = TestPrep::peer("5.5.5.5:5");
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.uninteresting = Some((peer, ConnectionId::initial()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert_eq!(state.seen_generation, 0, "a mark with no bearer does not move the generation");
    assert!(!state.demoted_until.contains_key(&peer));
    assert!(!state.outbound_peers.contains_key(&peer));
    assert!(set_local_uses(&running).is_empty());
}

#[test]
fn a_ledger_candidate_write_dials_on_the_next_round() {
    let peer = TestPrep::peer("8.8.8.8:8");
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 1;
    prep.peer_mix = "ledger~1".parse().expect("ledger-only mix");
    far_deadlines(&mut prep.state);
    prep.ledger_write = Some(BTreeSet::from([PeerCandidate::from(peer)]));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(dialer_sends(&running), vec![socket_dial(peer)]);
}

#[test]
fn a_started_dial_does_not_set_holdoff() {
    let peer = TestPrep::peer("10.0.0.1:1");
    let mut prep = test_prep(&["10.0.0.1:1"]);
    prep.state.target_upstream_peers = 1;
    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Initialize);
    let state = ps_state(&running);
    assert!(matches!(state.outbound_peers.get(&peer), Some(OutboundIntent::Dialing { .. })));
    assert!(state.dial_holdoff.is_empty(), "starting a dial is not a connect failure");
}

#[test]
fn a_repeated_close_leaves_the_refill_dial_in_flight() {
    let peer = TestPrep::peer("1.1.1.1:1");
    let at = ObservedAt::new(Duration::from_secs(SIM_INITIAL_CLOCK_SECS), start_in_era().relative_time);
    let mut closes = BTreeMap::new();
    closes.insert(
        PeerCandidate::from(peer),
        DialOutcome::Closed {
            at,
            reason: CloseReason::BearerEnded,
            conn_id: ConnectionId::initial(),
            uninteresting: false,
        },
    );
    let view = PeerView {
        generation: 1,
        connections: Vec::new(),
        connect_failures: BTreeMap::new(),
        closes,
        uninteresting: Vec::new(),
        idle_closes: Vec::new(),
    };

    let mut prep = test_prep(&["1.1.1.1:1"]);
    prep.state.target_upstream_peers = 1;
    prep.state.outbound_peers.insert(
        peer,
        OutboundIntent::Dialing {
            id: amaru_protocols::dialer::DialId::new(0),
            conn: Some(ConnectionId::initial()),
            since: sim_t0(),
            candidate: PeerCandidate::from(peer),
        },
    );
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(view);

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(!state.outbound_peers.contains_key(&peer), "the close waits out the dial hold-off");
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(peer)).copied(), Some(sim_t0() + DIAL_HOLDOFF));
    assert_eq!(state.applied_close.get(&peer).copied(), Some(sim_t0()));
    assert!(manager_sends(&running).is_empty());

    // The scripted view is returned on every tick, which is what a later generation bump does
    // when it repeats the same close. The hold-off must elapse before the refill, and that
    // repeated close must not drop the refill.
    drive_until(&mut running, sim_t0() + DIAL_HOLDOFF + Duration::from_millis(1));
    let state = ps_state(&running);
    assert!(
        matches!(state.outbound_peers.get(&peer), Some(OutboundIntent::Dialing { .. })),
        "the refill survives a repeated close: {:?}",
        state.outbound_peers.get(&peer)
    );
    assert_eq!(dialer_sends(&running), vec![socket_dial(peer)]);
}

#[test]
fn a_due_demotion_lifts_while_upstream_slots_stay_full() {
    let keeper = TestPrep::peer("1.1.1.1:1");
    let refill = TestPrep::peer("2.2.2.2:2");
    let demoted = TestPrep::peer("3.3.3.3:3");
    let mut ids = ConnectionId::initial();
    let keeper_id = ids.get_and_increment();
    let refill_id = ids.get_and_increment();
    let demoted_id = ids.get_and_increment();

    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 2;
    prep.state.next_churn_at = Some(sim_t0() + Duration::from_secs(3600));
    prep.state.next_sweep_at = Some(sim_t0() + Duration::from_secs(3600));
    prep.state
        .outbound_peers
        .insert(keeper, connected(keeper, keeper_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
    prep.state
        .outbound_peers
        .insert(refill, connected(refill, refill_id, MiniProtocolUse::Diffusion, MiniProtocolUse::Diffusion));
    prep.state
        .outbound_peers
        .insert(demoted, connected(demoted, demoted_id, MiniProtocolUse::Maintenance, MiniProtocolUse::Maintenance));
    let deadline = sim_t0() + Duration::from_secs(1);
    prep.state.demoted_until.insert(demoted, deadline);

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert_eq!(state.demoted_until.get(&demoted).copied(), Some(deadline), "a future deadline stays");
    assert_eq!(wanted(&state, demoted), MiniProtocolUse::Maintenance);

    drive_until(&mut running, deadline);
    let state = ps_state(&running);
    assert!(!state.demoted_until.contains_key(&demoted));
    assert_eq!(wanted(&state, demoted), MiniProtocolUse::Maintenance);
    assert!(set_local_uses(&running).is_empty());
    let sweep_after_deadline = state.next_sweep_at;

    drive_until(&mut running, deadline + Duration::from_secs(1));
    let state = ps_state(&running);
    assert!(!state.demoted_until.contains_key(&demoted));
    assert_eq!(wanted(&state, demoted), MiniProtocolUse::Maintenance);
    assert!(set_local_uses(&running).is_empty());
    assert_eq!(state.next_sweep_at, sweep_after_deadline, "the following tick must not run another full round");
    assert_eq!(timeout_delays(&running).last().copied(), Some(Duration::from_secs(1)));
}

#[test]
fn an_inbound_disconnect_clears_a_future_demotion_deadline() {
    let peer = TestPrep::peer("3.3.3.3:3");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    far_deadlines(&mut prep.state);
    let mut bearer = adopt(
        &view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::Maintenance),
        MiniProtocolUse::Maintenance,
    );
    bearer.local_use_sent_at = Some(sim_t0());
    prep.state.inbound_peers.insert(peer, bearer);
    prep.state.demoted_until.insert(peer, sim_t0() + Duration::from_secs(120));
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(!state.inbound_peers.contains_key(&peer));
    assert!(!state.demoted_until.contains_key(&peer));
    assert!(!state.dial_holdoff.contains_key(&PeerCandidate::from(peer)));
}

#[test]
fn an_uninteresting_inbound_close_holds_the_peer_off() {
    let peer = TestPrep::peer("3.3.3.3:3");
    let next = TestPrep::peer("4.4.4.4:4");
    let conn_id = ConnectionId::initial();
    let at = ObservedAt::new(Duration::from_secs(SIM_INITIAL_CLOCK_SECS), start_in_era().relative_time);
    let mut closes = BTreeMap::new();
    closes.insert(
        PeerCandidate::from(peer),
        DialOutcome::Closed { at, reason: CloseReason::BearerEnded, conn_id, uninteresting: true },
    );
    let view = PeerView {
        generation: 1,
        connections: Vec::new(),
        connect_failures: BTreeMap::new(),
        closes,
        uninteresting: Vec::new(),
        idle_closes: Vec::new(),
    };

    let mut prep = test_prep(&["4.4.4.4:4"]);
    prep.state.target_upstream_peers = 1;
    let mut bearer = adopt(
        &view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::Diffusion),
        MiniProtocolUse::Diffusion,
    );
    bearer.local_use_sent_at = Some(sim_t0());
    prep.state.inbound_peers.insert(peer, bearer);
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(view);

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let state = ps_state(&running);
    assert!(!state.inbound_peers.contains_key(&peer));
    assert_eq!(state.dial_holdoff.get(&PeerCandidate::from(peer)).copied(), Some(sim_t0() + UNINTERESTING_RETRY));
    assert_eq!(dialer_sends(&running), vec![socket_dial(next)]);
}

#[test]
fn a_cooling_inbound_disconnect_clears_a_future_demotion_deadline() {
    let peer = TestPrep::peer("3.3.3.4:4");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    far_deadlines(&mut prep.state);
    prep.state.cooldowns.cooldown_until.insert(peer, sim_t0() + Duration::from_secs(60));
    let mut bearer = adopt(
        &view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::Maintenance),
        MiniProtocolUse::Maintenance,
    );
    bearer.local_use_sent_at = Some(sim_t0());
    prep.state.inbound_peers.insert(peer, bearer);
    prep.state.demoted_until.insert(peer, sim_t0() + Duration::from_secs(120));
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::Maintenance)],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(manager_sends(&running), vec![ManagerMessage::Disconnect(peer, conn_id)]);
    let state = ps_state(&running);
    assert!(!state.inbound_peers.contains_key(&peer));
    assert!(!state.demoted_until.contains_key(&peer));
}

fn disconnects(running: &SimulationRunning) -> Vec<(Peer, ConnectionId)> {
    manager_sends(running)
        .into_iter()
        .filter_map(
            |msg| if let ManagerMessage::Disconnect(peer, conn_id) = msg { Some((peer, conn_id)) } else { None },
        )
        .collect()
}

fn observed_now() -> ObservedAt {
    ObservedAt::new(Duration::from_secs(SIM_INITIAL_CLOCK_SECS), start_in_era().relative_time)
}

fn cold_inbound(peer: Peer, conn_id: ConnectionId, full_duplex: bool) -> ConnectionRecord {
    ConnectionRecord {
        peer: PeerCandidate::from(peer),
        conn_id,
        direction: ConnectionDirection::Inbound,
        full_duplex,
        advertisable: false,
        local_use: MiniProtocolUse::None,
        remote_initiators: RemoteInitiators::default(),
        established_at: observed_now(),
    }
}

#[test]
fn a_new_non_duplex_cold_bearer_waits_out_the_startup_dwell() {
    let peer = TestPrep::peer("5.5.5.6:6");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.established_connections.push(cold_inbound(peer, conn_id, false));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let deadline = sim_t0() + REMOTE_COLD_DWELL;
    let state = ps_state(&running);
    let bearer = state.inbound_peers.get(&peer).expect("bearer kept");
    assert!(!bearer.remote_was_hot);
    assert_eq!(bearer.remote_cold_until, Some(deadline));
    assert!(disconnects(&running).is_empty());

    drive_until(&mut running, deadline);
    assert_eq!(disconnects(&running), vec![(peer, conn_id)]);
    assert!(!ps_state(&running).inbound_peers.contains_key(&peer));
}

#[test]
fn a_demoted_diffusion_bearer_stays_until_local_use_is_none() {
    let peer = TestPrep::peer("5.5.5.11:11");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    let mut record = cold_inbound(peer, conn_id, false);
    record.direction = ConnectionDirection::Outbound;
    record.local_use = MiniProtocolUse::Diffusion;
    prep.established_connections.push(record);
    let mut bearer = adopt(
        &view_conn(peer, conn_id, ConnectionDirection::Outbound, MiniProtocolUse::Diffusion),
        MiniProtocolUse::None,
    );
    bearer.remote_was_hot = true;
    bearer.local_use_sent_at = Some(sim_t0());
    prep.state.outbound_peers.insert(peer, OutboundIntent::Connected(bearer));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let past = sim_t0() + REMOTE_COLD_DWELL + Duration::from_secs(5);
    drive_until(&mut running, past);
    assert!(disconnects(&running).is_empty(), "the stop has not reported None");
    match ps_state(&running).outbound_peers.get(&peer) {
        Some(OutboundIntent::Connected(bearer)) => {
            assert_eq!(bearer.wanted, MiniProtocolUse::None);
            assert_eq!(bearer.applied, MiniProtocolUse::Diffusion);
        }
        other => panic!("bearer kept while diffusion is still applied, got {other:?}"),
    }

    let performance = running.resources().get::<ResourcePerformance>().expect("performance").clone();
    performance.record_local_use_applied(PeerCandidate::from(peer), conn_id, MiniProtocolUse::None, observed_now());
    // The query is behind the record on the same worker, so the view has the new use.
    prep.rt.block_on(performance.remote_use(conn_id));
    drive_until(&mut running, past + Duration::from_secs(1));
    assert_eq!(disconnects(&running), vec![(peer, conn_id)]);
    assert!(!ps_state(&running).outbound_peers.contains_key(&peer));
}

#[test]
fn a_non_duplex_bearer_that_has_been_hot_closes_when_it_goes_cold() {
    let peer = TestPrep::peer("5.5.5.6:16");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    let mut bearer = adopt(
        &ViewConn::new(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None).full_duplex(false).build(),
        MiniProtocolUse::None,
    );
    bearer.remote_was_hot = true;
    prep.state.inbound_peers.insert(peer, bearer);
    prep.scripted_view = Some(peer_view(
        1,
        vec![
            ViewConn::new(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None)
                .full_duplex(false)
                .build(),
        ],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(disconnects(&running), vec![(peer, conn_id)]);
    assert!(!ps_state(&running).inbound_peers.contains_key(&peer));
}

#[test]
fn a_non_duplex_bearer_with_remote_maintenance_is_kept() {
    let peer = TestPrep::peer("5.5.5.7:7");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(
        1,
        vec![
            ViewConn::new(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None)
                .full_duplex(false)
                .remote_use(MiniProtocolUse::Maintenance)
                .build(),
        ],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(disconnects(&running).is_empty());
    let state = ps_state(&running);
    let bearer = state.inbound_peers.get(&peer).expect("bearer kept");
    assert_eq!(bearer.wanted, MiniProtocolUse::None);
    assert_eq!(bearer.remote_use, MiniProtocolUse::Maintenance);
    assert!(bearer.remote_cold_until.is_none());
}

#[test]
fn a_duplex_cold_bearer_stays_until_the_dwell_elapses() {
    let peer = TestPrep::peer("5.5.5.8:8");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.established_connections.push(cold_inbound(peer, conn_id, true));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    let deadline = sim_t0() + REMOTE_COLD_DWELL;
    let state = ps_state(&running);
    let bearer = state.inbound_peers.get(&peer).expect("duplex bearer kept");
    assert_eq!(bearer.wanted, MiniProtocolUse::None);
    assert_eq!(bearer.remote_use, MiniProtocolUse::None);
    assert_eq!(bearer.remote_cold_until, Some(deadline));
    assert!(disconnects(&running).is_empty());

    drive_until(&mut running, deadline - Duration::from_secs(1));
    let state = ps_state(&running);
    assert_eq!(state.inbound_peers.get(&peer).and_then(|bearer| bearer.remote_cold_until), Some(deadline));
    assert!(disconnects(&running).is_empty());

    drive_until(&mut running, deadline);
    assert_eq!(disconnects(&running), vec![(peer, conn_id)]);
    assert!(!ps_state(&running).inbound_peers.contains_key(&peer));
}

#[test]
fn a_duplex_cold_deadline_is_cancelled_when_remote_use_rises() {
    let peer = TestPrep::peer("5.5.5.9:9");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    prep.established_connections.push(cold_inbound(peer, conn_id, true));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(
        ps_state(&running).inbound_peers.get(&peer).and_then(|bearer| bearer.remote_cold_until),
        Some(sim_t0() + REMOTE_COLD_DWELL)
    );

    let performance = running.resources().get::<ResourcePerformance>().expect("performance").clone();
    prep.rt.block_on(performance.record_remote_use(
        PeerCandidate::from(peer),
        conn_id,
        RemoteProtocol::KeepAlive,
        true,
        observed_now(),
    ));
    drive_until(&mut running, sim_t0() + Duration::from_secs(1));

    assert!(disconnects(&running).is_empty());
    let state = ps_state(&running);
    let bearer = state.inbound_peers.get(&peer).expect("bearer kept");
    assert_eq!(bearer.remote_use, MiniProtocolUse::Maintenance);
    assert!(bearer.remote_cold_until.is_none());
}

#[test]
fn a_cold_deadline_wakes_a_round_before_the_sweep() {
    let peer = TestPrep::peer("5.5.5.10:10");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    far_deadlines(&mut prep.state);
    let mut bearer = adopt(
        &ViewConn::new(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None).build(),
        MiniProtocolUse::None,
    );
    let deadline = sim_t0() + Duration::from_secs(5);
    bearer.remote_cold_until = Some(deadline);
    prep.state.inbound_peers.insert(peer, bearer);

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(disconnects(&running).is_empty(), "the dwell is still ahead of the first tick");
    assert!(ps_state(&running).inbound_peers.contains_key(&peer));

    drive_until(&mut running, deadline - Duration::from_secs(1));
    assert!(disconnects(&running).is_empty());

    drive_until(&mut running, deadline);
    assert_eq!(disconnects(&running), vec![(peer, conn_id)]);
    assert!(!ps_state(&running).inbound_peers.contains_key(&peer));
}

fn attempt_at(
    peer: Peer,
    attempts: u8,
    first: amaru_pure_stage::Instant,
    last: amaru_pure_stage::Instant,
    sent_round: u64,
) -> DisconnectAttempt {
    DisconnectAttempt { peer, first_sent: first, attempts, last_sent: last, sent_round, reset_sent: false }
}

fn clock_before(secs: u64) -> amaru_pure_stage::Instant {
    amaru_pure_stage::Instant::at_offset(
        Duration::from_secs(SIM_INITIAL_CLOCK_SECS.saturating_sub(secs)),
        start_in_era().relative_time,
    )
}

#[test]
fn a_lost_disconnect_is_sent_again_after_three_rounds() {
    let peer = TestPrep::peer("8.8.8.1:1");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.target_downstream_peers = 1;
    prep.state.cooldowns.cooldown_until.insert(peer, sim_t0() + Duration::from_secs(60));
    far_deadlines(&mut prep.state);
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None)],
        BTreeMap::new(),
    ));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(disconnects(&running), vec![(peer, conn_id)]);

    let started = running.now();
    // Two later rounds are not enough. The send round itself does not count.
    drive_until(&mut running, started + 2 * super::TICK_INTERVAL + Duration::from_millis(50));
    assert_eq!(disconnects(&running), vec![(peer, conn_id)]);

    drive_until(&mut running, started + 3 * super::TICK_INTERVAL + Duration::from_millis(50));
    assert_eq!(disconnects(&running), vec![(peer, conn_id), (peer, conn_id)]);
    let state = ps_state(&running);
    let attempt = state.disconnect_sent.get(&conn_id).expect("attempt still tracked");
    assert_eq!(attempt.attempts, 2);
    assert!(!attempt.reset_sent);
}

#[test]
fn a_cold_disconnect_is_sent_again_while_the_connection_stays_up() {
    let peer = TestPrep::peer("8.8.8.6:6");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.target_downstream_peers = 1;
    far_deadlines(&mut prep.state);
    let mut bearer = adopt(
        &ViewConn::new(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None).full_duplex(false).build(),
        MiniProtocolUse::None,
    );
    bearer.remote_was_hot = true;
    prep.state.inbound_peers.insert(peer, bearer);
    prep.scripted_view = Some(peer_view(
        1,
        vec![
            ViewConn::new(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None)
                .full_duplex(false)
                .build(),
        ],
        BTreeMap::new(),
    ));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(disconnects(&running), vec![(peer, conn_id)]);
    assert!(ps_state(&running).disconnect_sent.contains_key(&conn_id));
    assert!(!ps_state(&running).inbound_peers.contains_key(&peer));

    let started = running.now();
    drive_until(&mut running, started + 2 * super::TICK_INTERVAL + Duration::from_millis(50));
    assert_eq!(disconnects(&running), vec![(peer, conn_id)]);

    drive_until(&mut running, started + 3 * super::TICK_INTERVAL + Duration::from_millis(50));
    assert_eq!(disconnects(&running), vec![(peer, conn_id), (peer, conn_id)]);
    let state = ps_state(&running);
    let attempt = state.disconnect_sent.get(&conn_id).expect("attempt still tracked");
    assert_eq!(attempt.attempts, 2);
    assert!(!attempt.reset_sent);
    assert!(!ps_state(&running).inbound_peers.contains_key(&peer), "a lost close is not adopted again");
}

#[test]
fn a_lost_disconnect_is_sent_again_after_five_seconds() {
    let peer = TestPrep::peer("8.8.8.2:2");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.target_downstream_peers = 1;
    prep.state.cooldowns.cooldown_until.insert(peer, sim_t0() + Duration::from_secs(60));
    far_deadlines(&mut prep.state);
    prep.state.disconnect_sent.insert(conn_id, attempt_at(peer, 1, clock_before(5), clock_before(5), u64::MAX));
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None)],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert_eq!(disconnects(&running), vec![(peer, conn_id)]);
    let attempt = ps_state(&running).disconnect_sent.get(&conn_id).expect("attempt").clone();
    assert_eq!(attempt.attempts, 2);
    assert!(!attempt.reset_sent);
    assert_eq!(counted_external::<amaru_protocols::network_effects::ResetEffect>(&running), 0);
}

#[test]
fn a_disconnect_is_reset_once_after_three_attempts() {
    let peer = TestPrep::peer("8.8.8.3:3");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.target_downstream_peers = 1;
    prep.state.cooldowns.cooldown_until.insert(peer, sim_t0() + Duration::from_secs(60));
    far_deadlines(&mut prep.state);
    prep.state.disconnect_sent.insert(conn_id, attempt_at(peer, 3, sim_t0(), sim_t0(), u64::MAX));
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None)],
        BTreeMap::new(),
    ));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(disconnects(&running).is_empty());
    assert_eq!(counted_external::<amaru_protocols::network_effects::ResetEffect>(&running), 1);
    assert!(ps_state(&running).disconnect_sent.get(&conn_id).expect("entry stays").reset_sent);

    let after = running.now() + super::TICK_INTERVAL + Duration::from_millis(50);
    drive_until(&mut running, after);
    assert!(disconnects(&running).is_empty());
    assert_eq!(counted_external::<amaru_protocols::network_effects::ResetEffect>(&running), 1);
}

#[test]
fn a_disconnect_is_reset_once_after_fifteen_seconds() {
    let peer = TestPrep::peer("8.8.8.4:4");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.target_downstream_peers = 1;
    prep.state.cooldowns.cooldown_until.insert(peer, sim_t0() + Duration::from_secs(60));
    far_deadlines(&mut prep.state);
    prep.state.disconnect_sent.insert(conn_id, attempt_at(peer, 1, clock_before(10), sim_t0(), u64::MAX));
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None)],
        BTreeMap::new(),
    ));

    let (mut running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(disconnects(&running).is_empty(), "ten seconds is short of the reset");
    assert_eq!(counted_external::<amaru_protocols::network_effects::ResetEffect>(&running), 0);

    drive_until(&mut running, sim_t0() + Duration::from_secs(5) + Duration::from_millis(50));
    assert!(disconnects(&running).is_empty());
    assert_eq!(counted_external::<amaru_protocols::network_effects::ResetEffect>(&running), 1);
    let state = ps_state(&running);
    let attempt = state.disconnect_sent.get(&conn_id).expect("entry stays");
    assert_eq!(attempt.attempts, 1);
    assert!(attempt.reset_sent);
}

#[test]
fn an_id_that_leaves_the_view_is_not_retried() {
    let peer = TestPrep::peer("8.8.8.5:5");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.target_downstream_peers = 1;
    far_deadlines(&mut prep.state);
    prep.state.disconnect_sent.insert(conn_id, attempt_at(peer, 1, clock_before(5), clock_before(5), u64::MAX));
    prep.scripted_view = Some(peer_view(1, Vec::new(), BTreeMap::new()));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(disconnects(&running).is_empty());
    assert_eq!(counted_external::<amaru_protocols::network_effects::ResetEffect>(&running), 0);
    assert!(ps_state(&running).disconnect_sent.is_empty());
}

#[test]
fn a_deferred_disconnect_retry_is_not_an_attempt() {
    let peer = TestPrep::peer("8.8.8.6:6");
    let conn_id = ConnectionId::initial();
    let mut prep = test_prep(&[]);
    prep.state.target_upstream_peers = 0;
    prep.state.target_downstream_peers = 0;
    prep.state.cooldowns.cooldown_until.insert(peer, sim_t0() + Duration::from_secs(60));
    far_deadlines(&mut prep.state);
    prep.state.disconnect_sent.insert(conn_id, attempt_at(peer, 1, clock_before(5), clock_before(5), u64::MAX));
    prep.scripted_view = Some(peer_view(
        1,
        vec![view_conn(peer, conn_id, ConnectionDirection::Inbound, MiniProtocolUse::None)],
        BTreeMap::new(),
    ));

    let (running, _guards, _logs) = setup(&prep, PeerSelectionMsg::Tick);
    assert!(disconnects(&running).is_empty());
    let state = ps_state(&running);
    let attempt = state.disconnect_sent.get(&conn_id).expect("attempt");
    assert_eq!(attempt.attempts, 1);
    assert_eq!(attempt.sent_round, u64::MAX);
    assert!(!attempt.reset_sent);
}
