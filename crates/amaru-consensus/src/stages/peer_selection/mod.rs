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

//! Outbound peer selection.
//!
//! This stage keeps intent (whom we want, at what local use, and which deadlines are pending).
//! Live bearers, applied local use, dial failures, and intersection-not-found marks live in the
//! performance resource. A single timeout wakes the stage at the earlier of one second and the
//! next stored deadline. The wake copies a peer view only when the resource generation has moved,
//! and runs a full round when that view changed, a deadline is due, or thirty seconds have passed
//! since the last full round. An eviction deadline every five minutes enqueues one bounded
//! retention batch and does not wait for the worker to finish it. A mark for a live Using bearer
//! sets Maintenance until its deadline. A close of a bearer that reported no intersection holds
//! that peer, and the name it was dialled under, off for two minutes. A bearer that is cold on
//! both sides closes at once when it is not duplex, and thirty seconds after both sides go cold
//! when it is.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::{self, Display},
    time::Duration,
};

use amaru_kernel::{BlockHeight, Peer, PeerCandidate};
use amaru_observability::{CarriedHeader, Instrument, TraceContext, debug, debug_span, info, trace, warn};
use amaru_ouroboros::{ConnectionDirection, ConnectionId, LookupClass, ObservedAt};
use amaru_protocols::{
    connection::MiniProtocolUse,
    dialer::DialerMsg,
    manager::ManagerMessage,
    network_effects::{Network, NetworkOps},
};
use amaru_pure_stage::{Effects, Instant, StageRef};

mod static_peers;

pub use crate::performance::{PeerMix, PeerMixParseError};
use crate::{
    effects::{GenerateRandomSeed, Ledger, LedgerOps, ResolvePeerCandidate, ResolvePeerCandidateResult},
    performance::{
        ChurnRank, DialOutcome, NoteResolveFailureEffect, NoteResolveSuccessEffect, PeerView, Performance,
        QueryAlternativesEffect, QueryCandidateNamesEffect, QueryResolveFailuresEffect, RetainResolveFailuresEffect,
        SelectOutboundParams, SelectUsing, UninterestingMark, ViewConnection,
    },
};

const STATIC_PEER_BAN_PERIOD: Duration = Duration::from_secs(10);
/// Caught-up churn interval before fuzz (Haskell default).
const CHURN_INTERVAL_BASE: Duration = Duration::from_secs(3300);
/// Extra delay drawn uniformly from `0..=CHURN_INTERVAL_FUZZ`.
const CHURN_INTERVAL_FUZZ: Duration = Duration::from_secs(600);
/// Fraction of Using peers to demote each cycle (at least one).
const CHURN_FRACTION_PERCENT: usize = 20;
/// After clean churn, the bearer stays; do not re-promote for this long.
pub(crate) const CHURN_REPROMOTE_DELAY: Duration = Duration::from_secs(10);
/// How long a socket a static name has left stays ineligible for promotion.
/// The bearer is closing for at least this long. Once the deadline is due it is kept
/// while that bearer still wants [`MiniProtocolUse::None`], and dropped with the bearer.
pub(crate) const RETIRED_SOCKET_HOLD: Duration = Duration::from_secs(24 * 60 * 60);
/// Retry Using after no usable intersection (which is not hostility).
///
/// A bearer that reported no intersection is held off for this long when it closes, whether
/// or not selection had adopted it, including the name it was resolved from.
pub(crate) const UNINTERESTING_RETRY: Duration = Duration::from_secs(120);
/// After a connect failure or a lost dial, do not dial that peer again until this elapses.
/// A configured peer also waits this long after any close, so the same round does not redial it.
/// Starting a dial or adopting it does not set this hold-off. An ordinary close of a dynamic peer clears it.
const DIAL_HOLDOFF: Duration = Duration::from_secs(2);
/// A peer that is not configured is not dialled again after this many failed dials.
const DIAL_FORGET_AFTER: u32 = 5;

/// Backoff after a dial whose every address failed.
///
/// `5 · 2^min(n−1, 5)` seconds, then a ±2s offset taken from `seed`. The first failure
/// waits about five seconds. The sixth and later wait about 160 seconds.
fn failed_dial_hold(failures: u32, seed: [u8; 32]) -> Duration {
    let exp = u32::min(failures.saturating_sub(1), 5);
    let base_ms = 5_000u64.saturating_mul(1u64 << exp);
    let draw = u64::from(u16::from_le_bytes([seed[0], seed[1]])) % 4_001;
    let signed = draw as i64 - 2_000;
    Duration::from_millis((base_ms as i64 + signed).max(0) as u64)
}
/// Upper bound on how often the timeout fires when nothing is due sooner.
const TICK_INTERVAL: Duration = Duration::from_secs(1);
/// Resend `Disconnect` after this many full rounds since the last send.
const DISCONNECT_RETRY_ROUNDS: u64 = 3;
/// Resend `Disconnect` when the last send is at least this old.
const DISCONNECT_RETRY_AFTER: Duration = Duration::from_secs(5);
/// Reset the connection after this many `Disconnect` sends.
const DISCONNECT_RESET_AFTER_ATTEMPTS: u8 = 3;
/// Reset the connection when the first `Disconnect` is at least this old.
const DISCONNECT_RESET_AFTER: Duration = Duration::from_secs(15);
/// A full round runs at least this often, even when the view is unchanged.
const SWEEP_INTERVAL: Duration = Duration::from_secs(30);
/// How often one bounded retention batch is enqueued.
const EVICTION_INTERVAL: Duration = Duration::from_secs(5 * 60);
/// Do not repeat `SetLocalUse` for one bearer more often than this.
const LOCAL_USE_MIN_INTERVAL: Duration = Duration::from_secs(30);
/// How long a duplex bearer stays up after both the local intent and the remote side are cold.
pub(crate) const REMOTE_COLD_DWELL: Duration = Duration::from_secs(30);
/// A dial with no outcome after the connect timeout plus this grace is treated as lost.
const DIAL_LOST_GRACE: Duration = Duration::from_secs(8);
/// Lost-dial deadline before [`DIAL_LOST_GRACE`]. Same length as
/// [`amaru_protocols::dialer::DEFAULT_CONNECTION_TIMEOUT`].
const DEFAULT_CONNECTION_TIMEOUT: Duration = Duration::from_secs(5);

fn churn_interval(seed: [u8; 32]) -> Duration {
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&seed[0..8]);
    let fuzz_secs = u64::from_le_bytes(bytes) % (CHURN_INTERVAL_FUZZ.as_secs() + 1);
    CHURN_INTERVAL_BASE + Duration::from_secs(fuzz_secs)
}

fn observed_instant(at: ObservedAt) -> Instant {
    Instant::at_offset(at.elapsed, at.global_epoch_offset)
}

/// A connect failure recorded at or after `since` belongs to the dial that started then.
fn connect_failed_since(view: Option<&PeerView>, peer: Peer, since: Instant) -> bool {
    let Some(view) = view else { return false };
    view.connect_failures.get(&peer).copied().is_some_and(|at| observed_instant(at) >= since)
}

fn duplex_inbound(view: Option<&PeerView>, peer: Peer) -> bool {
    view.is_some_and(|view| {
        view.connections
            .iter()
            .any(|conn| conn.peer == peer && conn.direction == ConnectionDirection::Inbound && conn.full_duplex)
    })
}

/// How many commands one round may send to the manager and the dialer.
struct SendBudget {
    left: usize,
}

impl SendBudget {
    fn new(upstream: usize, downstream: usize) -> Self {
        Self { left: upstream.saturating_add(downstream) }
    }

    async fn send(
        &mut self,
        eff: &Effects<PeerSelectionMsg>,
        manager: &StageRef<ManagerMessage>,
        msg: ManagerMessage,
    ) -> bool {
        if self.left == 0 {
            return false;
        }
        eff.send(manager, msg).await;
        self.left -= 1;
        true
    }

    async fn send_dial(
        &mut self,
        eff: &Effects<PeerSelectionMsg>,
        dialer: &StageRef<DialerMsg>,
        id: amaru_protocols::dialer::DialId,
        peer: Peer,
        alternatives: Vec<Peer>,
    ) -> bool {
        if self.left == 0 {
            return false;
        }
        eff.send(dialer, DialerMsg::Dial { id, peer, alternatives }).await;
        self.left -= 1;
        true
    }

    /// Take one send slot without sending. A reset uses the same budget as a manager command.
    fn reserve(&mut self) -> bool {
        if self.left == 0 {
            return false;
        }
        self.left -= 1;
        true
    }
}

/// Desired bearer. `wanted` is intent; `applied` is the last local use seen in a view.
/// `remote_use` is the derived remote temperature from that view.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
struct DesiredBearer {
    id: ConnectionId,
    full_duplex: bool,
    wanted: MiniProtocolUse,
    applied: MiniProtocolUse,
    remote_use: MiniProtocolUse,
    local_use_sent_at: Option<Instant>,
    /// When a bearer that is cold on both sides may be closed.
    remote_cold_until: Option<Instant>,
    /// The remote side has run an initiator protocol on this bearer at least once.
    #[serde(default)]
    remote_was_hot: bool,
    /// Candidate this bearer was opened for. An inbound records the socket from the view.
    candidate: PeerCandidate,
}

impl DesiredBearer {
    fn adopt(conn: &ViewConnection, wanted: MiniProtocolUse, candidate: PeerCandidate) -> Self {
        Self {
            id: conn.conn_id,
            full_duplex: conn.full_duplex,
            wanted,
            applied: conn.local_use,
            remote_use: conn.remote_use,
            local_use_sent_at: None,
            remote_cold_until: None,
            remote_was_hot: false,
            candidate,
        }
    }

    /// A socket the dialer already opened, cooled before the handshake is in the view.
    ///
    /// `applied` stays hot until a view reports otherwise, so the cold path waits for that report.
    fn cooling(id: ConnectionId, candidate: PeerCandidate, now: Instant) -> Self {
        Self {
            id,
            full_duplex: false,
            wanted: MiniProtocolUse::None,
            applied: MiniProtocolUse::Diffusion,
            remote_use: MiniProtocolUse::None,
            local_use_sent_at: Some(now),
            remote_cold_until: None,
            remote_was_hot: false,
            candidate,
        }
    }

    fn observe(&mut self, conn: &ViewConnection) {
        self.full_duplex = conn.full_duplex;
        self.applied = conn.local_use;
        self.remote_use = conn.remote_use;
    }

    fn set_wanted(&mut self, wanted: MiniProtocolUse) {
        self.wanted = wanted;
        if wanted != MiniProtocolUse::None {
            self.remote_cold_until = None;
        }
    }
}

impl Display for DesiredBearer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Connection(id={}, duplex={}, use={})", self.id.as_u64(), self.full_duplex, self.wanted.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
enum OutboundIntent {
    Dialing {
        id: amaru_protocols::dialer::DialId,
        since: Instant,
        candidate: PeerCandidate,
        /// Set once the dialer has a socket. Closes match this id.
        conn: Option<ConnectionId>,
    },
    Connected(DesiredBearer),
}

/// One `Disconnect` for a connection that is still in the view.
///
/// `sent_round` is [`PeerSelection::disconnect_round`] of the round that sent it. A later
/// round resends after [`DISCONNECT_RETRY_ROUNDS`] rounds or [`DISCONNECT_RETRY_AFTER`], and
/// resets once after [`DISCONNECT_RESET_AFTER_ATTEMPTS`] sends or [`DISCONNECT_RESET_AFTER`].
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
struct DisconnectAttempt {
    peer: Peer,
    first_sent: Instant,
    attempts: u8,
    last_sent: Instant,
    sent_round: u64,
    reset_sent: bool,
}

/// Peer selection stage for the Amaru consensus node.
///
/// Outbound candidate sources and the admin peer-mix formula live in the performance resource.
/// This stage stores desired bearers, in-flight dials, and deadlines. A failed name's retry time
/// lives in the resolutions mapping; this stage reads it through a query and still wakes when it
/// expires. It asks the resource for a view and for outbound inputs; sampling and churn ranking
/// run here, after those copies return.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct PeerSelection {
    target_upstream_peers: usize,
    target_downstream_peers: usize,
    manager: StageRef<ManagerMessage>,
    /// Outbound connects. A finished dial is handed back to [`Self::manager`].
    dialer: StageRef<DialerMsg>,
    peer_removal_cooldown: Duration,
    /// Outbound TCP connect budget. A dial with no outcome after this plus the lost-dial grace is lost.
    connection_timeout: Duration,
    cooldowns: Cooldowns,
    inbound_peers: BTreeMap<Peer, DesiredBearer>,
    outbound_peers: BTreeMap<Peer, OutboundIntent>,
    /// Host/SRV candidates with an in-flight [`ResolvePeerCandidate`] (not yet dialled).
    pending_resolve: BTreeSet<PeerCandidate>,
    /// Host/SRV candidates bound to the socket of a live dial.
    bound: BTreeMap<PeerCandidate, Peer>,
    /// Candidates not dialled again until this instant.
    dial_holdoff: BTreeMap<PeerCandidate, Instant>,
    /// Latest close instant already applied for a peer. A later view that repeats that close does
    /// not cancel a dial started afterwards; only a strictly newer close does.
    applied_close: BTreeMap<Peer, Instant>,
    /// `Disconnect` attempts for connections still in the latest view.
    disconnect_sent: BTreeMap<ConnectionId, DisconnectAttempt>,
    /// Full rounds so far. A lost `Disconnect` is counted from this, not from a timer per connection.
    disconnect_round: u64,
    /// Next churn. `None` until [`PeerSelectionMsg::Initialize`].
    next_churn_at: Option<Instant>,
    /// Peers demoted from Using that must not be re-promoted until this instant.
    /// A due entry is dropped at the start of the next full round, even when the peer is not promoted.
    demoted_until: BTreeMap<Peer, Instant>,
    /// Resource generation last copied into a round. The next query passes this as `since`.
    seen_generation: u64,
    /// Next forced full round. `None` until the first full round.
    next_sweep_at: Option<Instant>,
    /// Next retention batch. `None` until [`PeerSelectionMsg::Initialize`] or the first full round.
    next_evict_at: Option<Instant>,
    /// Configured `--peer` addresses. They are dialled outside [`Self::target_upstream_peers`].
    static_candidates: BTreeSet<PeerCandidate>,
    /// Next [`amaru_protocols::dialer::DialId`]. Stage state, so a replay mints the same ids.
    next_dial_id: u64,
    /// Stage that schedules the next static lookup. The timer lives there.
    resolver_monitor: StageRef<crate::stages::resolver_reload::ResolverReloadMsg>,
    /// Static names whose next lookup is already scheduled on `resolver_monitor`.
    static_monitored: BTreeSet<PeerCandidate>,
    /// Failed dials of a peer. A success clears the count. Five failures forget a peer that
    /// is not configured.
    #[serde(default)]
    dial_failures: BTreeMap<Peer, u32>,
    /// Peers that failed five dials and are not configured. Selection does not dial them again.
    #[serde(default)]
    forgotten: BTreeSet<Peer>,
    /// How many addresses a dial was given. The lost-dial deadline scales with this.
    /// One when the dial was built before the count was stored.
    #[serde(default)]
    dial_widths: BTreeMap<amaru_protocols::dialer::DialId, u32>,
    /// Every address handed to the dialer for one attempt, including ones not started yet.
    ///
    /// `outbound_peers` only records the head. An address that is still queued on another
    /// dial is here, so a forgotten head does not take it.
    #[serde(default)]
    dial_addresses: BTreeMap<amaru_protocols::dialer::DialId, BTreeSet<Peer>>,
    /// A claim whose intent is gone. The dialer may still be connecting, so the addresses
    /// stay taken until this time. A report before then releases the claim itself.
    #[serde(default)]
    dial_release_after: BTreeMap<amaru_protocols::dialer::DialId, Instant>,
}

impl PartialEq for PeerSelection {
    fn eq(&self, other: &Self) -> bool {
        self.target_upstream_peers == other.target_upstream_peers
            && self.target_downstream_peers == other.target_downstream_peers
            && self.manager == other.manager
            && self.dialer == other.dialer
            && self.peer_removal_cooldown == other.peer_removal_cooldown
            && self.connection_timeout == other.connection_timeout
            && self.cooldowns == other.cooldowns
            && self.inbound_peers == other.inbound_peers
            && self.outbound_peers == other.outbound_peers
            && self.pending_resolve == other.pending_resolve
            && self.bound == other.bound
            && self.dial_holdoff == other.dial_holdoff
            && self.applied_close == other.applied_close
            && self.disconnect_sent == other.disconnect_sent
            && self.disconnect_round == other.disconnect_round
            && self.next_churn_at == other.next_churn_at
            && self.demoted_until == other.demoted_until
            && self.seen_generation == other.seen_generation
            && self.next_sweep_at == other.next_sweep_at
            && self.next_evict_at == other.next_evict_at
            && self.static_candidates == other.static_candidates
            && self.resolver_monitor == other.resolver_monitor
            && self.static_monitored == other.static_monitored
            && self.next_dial_id == other.next_dial_id
            && self.dial_failures == other.dial_failures
            && self.forgotten == other.forgotten
            && self.dial_widths == other.dial_widths
            && self.dial_addresses == other.dial_addresses
            && self.dial_release_after == other.dial_release_after
    }
}

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum PeerSelectionMsg {
    /// Connect to initial peers, start the ledger check, and arm the timeout.
    Initialize,
    /// The peer has performed an adversarial action, such as sending invalid blocks or headers.
    ///
    /// The first report while no ban is active removes and bans the peer. A repeat report during
    /// that ban is logged and ignored. Refill waits for the next tick.
    Adversarial(Peer, TraceContext<CarriedHeader>),
    /// Manually add a peer, mostly for testing.
    AddPeer(Peer),
    /// DNS result for a selected bootstrap [`amaru_kernel::PeerCandidate`] (at most one [`Peer`]).
    Resolved(ResolvePeerCandidateResult),
    /// The dialer finished one attempt. Matched by [`amaru_protocols::dialer::DialId`].
    DialReported(amaru_protocols::dialer::DialReport),
    /// Wake from the single timeout.
    Tick,
}

impl PeerSelectionMsg {
    /// Shortcut for creating an adversarial message when no trace context is available.
    pub fn adversarial(peer: Peer) -> PeerSelectionMsg {
        PeerSelectionMsg::Adversarial(peer, TraceContext::detached())
    }
}

#[cfg(any(test, feature = "test-utils"))]
impl PeerSelection {
    /// Socket a resolved name is dialled as, when that name is bound.
    pub fn bound_peer(&self, candidate: &PeerCandidate) -> Option<Peer> {
        self.bound.get(candidate).copied()
    }
}

impl PeerSelection {
    /// Construct connection-selection state only.
    ///
    /// Outbound candidate sources and the peer-mix formula are installed exclusively when
    /// constructing the [`Performance`] resource (`with_peer_sources`).
    pub fn new(
        manager: StageRef<ManagerMessage>,
        dialer: StageRef<DialerMsg>,
        target_upstream_peers: usize,
        target_downstream_peers: usize,
        peer_removal_cooldown: Duration,
    ) -> Self {
        Self {
            target_upstream_peers,
            target_downstream_peers,
            manager,
            dialer,
            peer_removal_cooldown,
            connection_timeout: DEFAULT_CONNECTION_TIMEOUT,
            cooldowns: Cooldowns::default(),
            inbound_peers: BTreeMap::new(),
            outbound_peers: BTreeMap::new(),
            pending_resolve: BTreeSet::new(),
            bound: BTreeMap::new(),
            dial_holdoff: BTreeMap::new(),
            applied_close: BTreeMap::new(),
            disconnect_sent: BTreeMap::new(),
            disconnect_round: 0,
            next_churn_at: None,
            demoted_until: BTreeMap::new(),
            seen_generation: 0,
            next_sweep_at: None,
            next_evict_at: None,
            static_candidates: BTreeSet::new(),
            resolver_monitor: StageRef::blackhole(),
            static_monitored: BTreeSet::new(),
            next_dial_id: 1,
            dial_failures: BTreeMap::new(),
            forgotten: BTreeSet::new(),
            dial_widths: BTreeMap::new(),
            dial_addresses: BTreeMap::new(),
            dial_release_after: BTreeMap::new(),
        }
    }

    /// Static re-resolution is scheduled on `monitor`.
    pub fn with_resolver_monitor(
        mut self,
        monitor: StageRef<crate::stages::resolver_reload::ResolverReloadMsg>,
    ) -> Self {
        self.resolver_monitor = monitor;
        self
    }

    /// Configured peers that stay connected outside the upstream cap.
    pub fn with_static_candidates(mut self, static_candidates: BTreeSet<PeerCandidate>) -> Self {
        self.static_candidates = static_candidates;
        self
    }

    /// Align lost-dial detection with the manager's connect timeout.
    pub fn with_connection_timeout(mut self, connection_timeout: Duration) -> Self {
        self.connection_timeout = connection_timeout;
        self
    }
}

impl PeerSelection {
    fn dial_lost_after(&self) -> Duration {
        self.connection_timeout + DIAL_LOST_GRACE
    }

    fn budget(&self) -> SendBudget {
        SendBudget::new(
            self.target_upstream_peers.saturating_add(self.static_candidates.len()),
            self.target_downstream_peers,
        )
    }

    /// Candidate a live outbound dial of `peer` was for.
    ///
    /// The dial intent and the connected bearer store that candidate. A socket with neither
    /// is its own candidate.
    fn outbound_candidate(&self, peer: Peer) -> PeerCandidate {
        match self.outbound_peers.get(&peer) {
            Some(OutboundIntent::Dialing { candidate, .. }) => return candidate.clone(),
            Some(OutboundIntent::Connected(bearer)) => return bearer.candidate.clone(),
            None => {}
        }
        self.bound
            .iter()
            .find(|(_, bound)| **bound == peer)
            .map(|(candidate, _)| candidate.clone())
            .unwrap_or(PeerCandidate::Socket(peer))
    }

    async fn ban_peer(&mut self, peer: Peer, eff: &Effects<PeerSelectionMsg>) {
        let outbound = self.outbound_peers.contains_key(&peer);
        let inbound = self.inbound_peers.contains_key(&peer);
        let candidate = if outbound { self.outbound_candidate(peer) } else { PeerCandidate::Socket(peer) };
        let is_static =
            eff.external(Performance::is_static_peer(candidate.clone())).await || self.is_static_peer(&peer, eff).await;
        let now = eff.clock().await;

        if let Some(bearer) = self.inbound_peers.get(&peer) {
            warn!(
                protocols::peer_selection::peer::REMOVED,
                peer,
                direction = "inbound",
                peer_state = bearer.to_string(),
                is_static
            );
        }
        if let Some(intent) = self.outbound_peers.get(&peer) {
            let dialing = matches!(intent, OutboundIntent::Dialing { .. });
            warn!(
                protocols::peer_selection::peer::REMOVED,
                peer,
                direction = "outbound",
                peer_state = format!("{intent:?}"),
                is_static
            );
            if dialing {
                if let Some(OutboundIntent::Dialing { id, .. }) = self.outbound_peers.get(&peer) {
                    let id = *id;
                    // Cancel does not stop a connect that has already started.
                    self.defer_claim_release(id, now);
                }
                self.outbound_peers.remove(&peer);
                self.unbind_peer(&peer);
                self.demoted_until.remove(&peer);
                eff.send(&self.dialer, DialerMsg::Cancel(peer)).await;
            }
        }

        // The peer is cooling. The next round disconnects each bearer still tracked here, by id.
        // A connection the view shows later is disconnected the same way.
        if outbound {
            eff.external(Performance::peer_adversarial(candidate, now)).await;
        }
        if inbound || !outbound {
            eff.external(Performance::peer_adversarial(PeerCandidate::Socket(peer), now)).await;
        }
        let ban_period = if is_static { STATIC_PEER_BAN_PERIOD } else { self.peer_removal_cooldown };
        self.cooldowns.cooldown_until.insert(peer, now + ban_period);
    }

    fn unbind_peer(&mut self, peer: &Peer) {
        self.bound.retain(|_, bound| bound != peer);
    }

    /// Remember every address this attempt may connect, so another dial leaves them alone.
    fn claim_dial(&mut self, id: amaru_protocols::dialer::DialId, head: Peer, alternatives: &[Peer]) {
        let mut addrs = BTreeSet::from([head]);
        addrs.extend(alternatives.iter().copied());
        self.dial_addresses.insert(id, addrs);
    }

    /// `addr` is a dial head, or an address a dial still has queued.
    fn address_claimed(&self, addr: Peer) -> bool {
        self.outbound_peers.contains_key(&addr) || self.dial_addresses.values().any(|addrs| addrs.contains(&addr))
    }

    fn release_dial(&mut self, id: amaru_protocols::dialer::DialId) {
        self.dial_addresses.remove(&id);
        self.dial_release_after.remove(&id);
    }

    /// Drop dial sources for this attempt. `keep` stays until that bearer closes.
    async fn forget_dial_sources(
        &self,
        id: amaru_protocols::dialer::DialId,
        keep: Option<Peer>,
        eff: &Effects<PeerSelectionMsg>,
    ) {
        let addrs = self.dial_source_addrs(id);
        self.forget_addrs(&addrs, keep, eff).await;
    }

    fn dial_source_addrs(&self, id: amaru_protocols::dialer::DialId) -> BTreeSet<Peer> {
        match self.dial_addresses.get(&id) {
            Some(addrs) => addrs.clone(),
            None => self.peer_for_dial(id).into_iter().collect(),
        }
    }

    async fn forget_addrs(&self, addrs: &BTreeSet<Peer>, keep: Option<Peer>, eff: &Effects<PeerSelectionMsg>) {
        for addr in addrs {
            if keep != Some(*addr) {
                eff.external(Performance::forget_dial(*addr)).await;
            }
        }
    }

    /// The intent is gone and Cancel has been sent. Keep the addresses until the dialer
    /// reports. The next round wakes after the hold-off, while a connect that started
    /// as the cancel was sent may still be running. The backstop waits out the hold-off
    /// and one more connect timeout.
    fn defer_claim_release(&mut self, id: amaru_protocols::dialer::DialId, now: Instant) {
        if self.dial_addresses.contains_key(&id) {
            self.dial_release_after.insert(id, now + DIAL_HOLDOFF + self.connection_timeout);
        }
    }

    fn release_deferred_claims(&mut self, now: Instant) {
        let due: Vec<_> = self.dial_release_after.iter().filter(|(_, at)| **at <= now).map(|(id, _)| *id).collect();
        for id in due {
            let live = self
                .outbound_peers
                .values()
                .any(|intent| matches!(intent, OutboundIntent::Dialing { id: dial_id, .. } if *dial_id == id));
            if live {
                continue;
            }
            self.dial_release_after.remove(&id);
            self.dial_addresses.remove(&id);
        }
    }

    async fn start_dial(
        &mut self,
        candidate: PeerCandidate,
        origin: crate::performance::PeerSource,
        peer: Peer,
        now: Instant,
        eff: &Effects<PeerSelectionMsg>,
        budget: &mut SendBudget,
    ) -> bool {
        // The dialer stores only the peer. Selection keeps the candidate an open connect
        // was made for. A forgotten head is skipped so a later address is still tried.
        let listed = eff.external(QueryAlternativesEffect::new(candidate.clone())).await.alternatives;
        let addrs: Vec<Peer> = listed.into_iter().map(|(_, addr)| addr).collect();
        // The caller picked `peer`. Skip it when it is forgotten or another dial still
        // holds it, and take the next address that is free. A claimed peer must not
        // stop the caller from dialling its other peers.
        let requested = peer;
        let peer = if !self.forgotten.contains(&requested) && !self.address_claimed(requested) {
            requested
        } else if let Some(addr) =
            addrs.iter().copied().find(|addr| !self.forgotten.contains(addr) && !self.address_claimed(*addr))
        {
            addr
        } else {
            // No free address. Holding this name must not stop the caller's later peers.
            self.hold_dial_many(requested, std::iter::once(candidate), now, DIAL_HOLDOFF);
            return true;
        };
        let alternatives: Vec<Peer> = addrs
            .into_iter()
            .filter(|addr| *addr != peer && !self.forgotten.contains(addr) && !self.address_claimed(*addr))
            .collect();
        let width = u32::try_from(alternatives.len().saturating_add(1)).unwrap_or(u32::MAX);
        let recorded = candidate.clone();
        let dialer = self.dialer.clone();
        let id = self.mint_dial_id();
        if !budget.send_dial(eff, &dialer, id, peer, alternatives.clone()).await {
            return false;
        }
        eff.external(Performance::note_dial(origin, candidate.clone(), peer, alternatives.clone(), now)).await;
        if self.resolves_by_name(&candidate, eff).await {
            self.bound.insert(candidate.clone(), peer);
        }
        info!(protocols::peer_selection::peer::ADDED, peer, candidate = recorded.clone(), was_banned = false);
        self.dial_widths.insert(id, width);
        self.claim_dial(id, peer, &alternatives);
        self.outbound_peers.insert(peer, OutboundIntent::Dialing { id, since: now, candidate: recorded, conn: None });
        true
    }

    /// Lost-dial budget for one dial. Each address gets the connect timeout, then the grace.
    fn dial_lost_after_for(&self, id: amaru_protocols::dialer::DialId) -> Duration {
        let width = self.dial_widths.get(&id).copied().unwrap_or(1).max(1);
        self.connection_timeout.saturating_mul(width - 1) + self.dial_lost_after()
    }

    fn mint_dial_id(&mut self) -> amaru_protocols::dialer::DialId {
        let id = amaru_protocols::dialer::DialId::new(self.next_dial_id);
        self.next_dial_id = self.next_dial_id.wrapping_add(1);
        id
    }

    fn peer_for_dial(&self, id: amaru_protocols::dialer::DialId) -> Option<Peer> {
        self.outbound_peers.iter().find_map(|(peer, intent)| match intent {
            OutboundIntent::Dialing { id: dial_id, .. } if *dial_id == id => Some(*peer),
            OutboundIntent::Dialing { .. } | OutboundIntent::Connected(_) => None,
        })
    }

    async fn apply_dial_report(
        &mut self,
        report: amaru_protocols::dialer::DialReport,
        eff: &Effects<PeerSelectionMsg>,
    ) {
        use amaru_protocols::dialer::DialReport;
        let (id, established) = match report {
            DialReport::Established { id, peer, conn_id } => (id, Some((peer, conn_id))),
            DialReport::Failed { id } => (id, None),
            DialReport::Dropped { id } => {
                self.forget_dial_sources(id, None, eff).await;
                self.release_dial(id);
                if let Some(peer) = self.peer_for_dial(id) {
                    let candidate = match self.outbound_peers.remove(&peer) {
                        Some(OutboundIntent::Dialing { candidate, .. }) => Some(candidate),
                        Some(other) => {
                            self.outbound_peers.insert(peer, other);
                            None
                        }
                        None => None,
                    };
                    // An inbound still covers the name. Otherwise the binding would keep the
                    // hostname out of later dials after this attempt is gone.
                    if !self.inbound_peers.contains_key(&peer) {
                        self.unbind_peer(&peer);
                    }
                    // The dialer refused or cancelled this attempt. Without a hold the next
                    // round would send the same dial again.
                    if let Some(candidate) = candidate {
                        let now = eff.clock().await;
                        self.hold_dial_many(peer, std::iter::once(candidate), now, DIAL_HOLDOFF);
                    }
                }
                return;
            }
        };
        let Some(peer) = self.peer_for_dial(id) else {
            self.forget_dial_sources(id, None, eff).await;
            self.release_dial(id);
            return;
        };
        let keep = established.as_ref().map(|(connected, _)| *connected);
        let settled = self.dial_source_addrs(id);
        self.release_dial(id);
        if let Some((connected, conn_id)) = established {
            self.forget_addrs(&settled, keep, eff).await;
            self.dial_failures.remove(&peer);
            if let Some(OutboundIntent::Dialing { conn, .. }) = self.outbound_peers.get_mut(&peer) {
                *conn = Some(conn_id);
            }
            if connected != peer
                && let Some(intent) = self.outbound_peers.remove(&peer)
            {
                let owned = match &intent {
                    OutboundIntent::Dialing { candidate, .. } => Some(candidate.clone()),
                    OutboundIntent::Connected(bearer) => Some(bearer.candidate.clone()),
                };
                self.outbound_peers.insert(connected, intent);
                // Only the name this dial was opened for follows the socket.
                if let Some(candidate) = owned
                    && self.bound.get(&candidate).copied() == Some(peer)
                {
                    self.bound.insert(candidate, connected);
                }
                // The head socket is gone unless an inbound is still there.
                if !self.inbound_peers.contains_key(&peer) {
                    self.bound.retain(|_, bound| *bound != peer);
                }
            }
            return;
        }
        let candidate = match self.outbound_peers.remove(&peer) {
            Some(OutboundIntent::Dialing { candidate, .. }) => candidate,
            other => {
                if let Some(intent) = other {
                    self.outbound_peers.insert(peer, intent);
                }
                self.forget_addrs(&settled, None, eff).await;
                return;
            }
        };
        let now = eff.clock().await;
        let static_peer = self.is_static_peer(&peer, eff).await;
        let names = self.related_candidates(peer, eff).await;
        self.unbind_peer(&peer);
        let failures = {
            let count = self.dial_failures.entry(peer).or_insert(0);
            *count = count.saturating_add(1);
            *count
        };
        if failures >= DIAL_FORGET_AFTER && !static_peer {
            self.forgotten.insert(peer);
            self.forget_addrs(&settled, None, eff).await;
            return;
        }
        let seed: [u8; 32] = eff.external(GenerateRandomSeed).await;
        let hold = failed_dial_hold(failures, seed);
        self.hold_dial_many(peer, names.into_iter().chain(std::iter::once(candidate)), now, hold);
        self.forget_addrs(&settled, None, eff).await;
    }

    /// Hold the dialled candidate until `now + hold`. A later call keeps the further deadline.
    ///
    /// A name is the hold-off key. A literal socket, or a socket the operator also listed, is
    /// held as that socket.
    fn hold_dial_many(
        &mut self,
        peer: Peer,
        also: impl IntoIterator<Item = PeerCandidate>,
        now: Instant,
        hold: Duration,
    ) {
        let until = now + hold;
        let names: Vec<PeerCandidate> = also.into_iter().collect();
        if names.is_empty() || self.static_candidates.contains(&PeerCandidate::from(peer)) {
            self.push_dial_holdoff(PeerCandidate::from(peer), until);
        }
        for candidate in names {
            self.push_dial_holdoff(candidate, until);
        }
    }

    fn push_dial_holdoff(&mut self, candidate: PeerCandidate, until: Instant) {
        let slot = self.dial_holdoff.entry(candidate).or_insert(until);
        if *slot < until {
            *slot = until;
        }
    }

    /// When `peer` must not be dialled, the instant that refusal ends.
    ///
    /// A ban and a dial hold-off both count. The later deadline wins.
    async fn suppress_until(&self, peer: Peer, now: Instant, eff: &Effects<PeerSelectionMsg>) -> Option<Instant> {
        let ban = self.cooldowns.cooldown_until.get(&peer).copied().filter(|until| *until > now);
        let mut hold = self.dial_holdoff.get(&PeerCandidate::from(peer)).copied().filter(|until| *until > now);
        for candidate in self.related_candidates(peer, eff).await {
            if let Some(until) = self.dial_holdoff.get(&candidate).copied().filter(|until| *until > now) {
                hold = hold.max(Some(until));
            }
        }
        ban.max(hold)
    }

    /// Drop hold-off for this peer, the name it was dialled under, and any alias.
    async fn clear_dial_holdoff(&mut self, peer: Peer, dialing: &PeerCandidate, eff: &Effects<PeerSelectionMsg>) {
        let names = self.related_candidates(peer, eff).await;
        self.dial_holdoff.remove(&PeerCandidate::from(peer));
        self.dial_holdoff.remove(dialing);
        for candidate in names {
            self.dial_holdoff.remove(&candidate);
        }
    }

    /// Close of the socket this dial was given, when that close has not been applied.
    ///
    /// A dial with no socket yet has nothing to match. An older close of some other bearer
    /// does not end it.
    fn close_of_dial(&self, view: Option<&PeerView>, peer: Peer, conn_id: ConnectionId) -> Option<(Instant, bool)> {
        let DialOutcome::Closed { at, conn_id: closed, uninteresting, .. } = view?.closes.get(&peer).copied()?;
        if closed != conn_id {
            return None;
        }
        let at = observed_instant(at);
        if self.applied_close.get(&peer).is_some_and(|applied| at <= *applied) {
            return None;
        }
        Some((at, uninteresting))
    }

    /// The latest close of `peer` is this bearer, and it had reported no intersection.
    fn close_recorded_uninteresting(&self, view: &PeerView, peer: Peer, conn_id: ConnectionId) -> bool {
        matches!(
            view.closes.get(&peer).copied(),
            Some(DialOutcome::Closed { conn_id: closed, uninteresting: true, .. }) if closed == conn_id
        )
    }

    /// Two seconds before the next dial of a configured peer, including names that resolve to it.
    ///
    /// Call this before [`Self::unbind_peer`]. `ensure_static_peers` runs in the same round.
    async fn hold_static_close(&mut self, peer: Peer, now: Instant, eff: &Effects<PeerSelectionMsg>) {
        if !self.is_static_peer(&peer, eff).await {
            return;
        }
        let names = self.related_candidates(peer, eff).await;
        self.hold_dial_many(peer, names, now, DIAL_HOLDOFF);
    }

    async fn hold_uninteresting_close(&mut self, peer: Peer, now: Instant, eff: &Effects<PeerSelectionMsg>) {
        if self.is_static_peer(&peer, eff).await {
            self.hold_static_close(peer, now, eff).await;
            return;
        }
        let names = self.related_candidates(peer, eff).await;
        self.hold_dial_many(peer, names, now, UNINTERESTING_RETRY);
    }

    /// Names bound to `peer`, plus names the resolutions table lists for it.
    async fn related_candidates(&self, peer: Peer, eff: &Effects<PeerSelectionMsg>) -> Vec<PeerCandidate> {
        let mut names: BTreeSet<PeerCandidate> =
            self.bound.iter().filter(|(_, bound)| **bound == peer).map(|(candidate, _)| candidate.clone()).collect();
        let snapshot = eff.external(QueryCandidateNamesEffect::new(peer)).await;
        names.extend(snapshot.candidates);
        names.into_iter().collect()
    }

    async fn using_occupancy(&self, eff: &Effects<PeerSelectionMsg>) -> usize {
        let pending =
            self.pending_resolve.iter().filter(|candidate| !self.static_candidates.contains(*candidate)).count();
        let outbound: Vec<(Peer, bool)> = self
            .outbound_peers
            .iter()
            .map(|(peer, state)| {
                let counts = match state {
                    OutboundIntent::Dialing { .. } => true,
                    OutboundIntent::Connected(bearer) => bearer.wanted == MiniProtocolUse::Diffusion,
                };
                (*peer, counts)
            })
            .collect();
        let inbound: Vec<Peer> = self
            .inbound_peers
            .iter()
            .filter(|(_, bearer)| bearer.wanted == MiniProtocolUse::Diffusion)
            .map(|(peer, _)| *peer)
            .collect();
        let mut count = pending;
        for (peer, counts) in outbound {
            if counts && !self.is_static_peer(&peer, eff).await {
                count += 1;
            }
        }
        for peer in inbound {
            if !self.is_static_peer(&peer, eff).await {
                count += 1;
            }
        }
        count
    }

    async fn using_peers(&self, eff: &Effects<PeerSelectionMsg>) -> Vec<Peer> {
        let connected: Vec<Peer> = self
            .outbound_peers
            .iter()
            .filter_map(|(peer, state)| match state {
                OutboundIntent::Connected(bearer) if bearer.wanted == MiniProtocolUse::Diffusion => Some(*peer),
                OutboundIntent::Dialing { .. } | OutboundIntent::Connected(_) => None,
            })
            .collect();
        let mut peers = Vec::new();
        for peer in connected {
            if !self.is_static_peer(&peer, eff).await {
                peers.push(peer);
            }
        }
        peers
    }

    fn bearer_mut(&mut self, peer: Peer, conn_id: ConnectionId) -> Option<&mut DesiredBearer> {
        if let Some(OutboundIntent::Connected(bearer)) = self.outbound_peers.get_mut(&peer)
            && bearer.id == conn_id
        {
            return Some(bearer);
        }
        if let Some(bearer) = self.inbound_peers.get_mut(&peer)
            && bearer.id == conn_id
        {
            return Some(bearer);
        }
        None
    }

    #[expect(clippy::too_many_arguments)]
    async fn demote_to_maintenance(
        &mut self,
        peer: Peer,
        conn_id: ConnectionId,
        reason: &'static str,
        until: Instant,
        now: Instant,
        eff: &Effects<PeerSelectionMsg>,
        budget: &mut SendBudget,
    ) -> bool {
        let Some(bearer) = self.bearer_mut(peer, conn_id) else {
            return false;
        };
        if bearer.wanted != MiniProtocolUse::Diffusion {
            return false;
        }
        let manager = self.manager.clone();
        if !budget
            .send(eff, &manager, ManagerMessage::SetLocalUse { peer, conn_id, local_use: MiniProtocolUse::Maintenance })
            .await
        {
            return false;
        }
        let Some(bearer) = self.bearer_mut(peer, conn_id) else {
            return false;
        };
        bearer.set_wanted(MiniProtocolUse::Maintenance);
        bearer.local_use_sent_at = Some(now);
        self.demoted_until.insert(peer, until);
        info!(protocols::peer_selection::peer::DEMOTED, peer, conn_id = conn_id.as_u64(), reason);
        true
    }

    async fn try_promote(
        &mut self,
        peer: Peer,
        conn_id: ConnectionId,
        now: Instant,
        eff: &Effects<PeerSelectionMsg>,
        budget: &mut SendBudget,
    ) {
        if self.using_occupancy(eff).await >= self.target_upstream_peers {
            return;
        }
        self.promote_to_diffusion(peer, conn_id, now, eff, budget).await;
    }

    /// Raise a bearer to Diffusion without consulting the upstream cap.
    ///
    /// A demotion deadline still blocks the raise. The deadline is cleared once it has passed.
    async fn promote_to_diffusion(
        &mut self,
        peer: Peer,
        conn_id: ConnectionId,
        now: Instant,
        eff: &Effects<PeerSelectionMsg>,
        budget: &mut SendBudget,
    ) {
        if self.promotion_held(peer, now) {
            return;
        }
        self.demoted_until.remove(&peer);
        let Some(bearer) = self.bearer_mut(peer, conn_id) else {
            return;
        };
        if bearer.wanted == MiniProtocolUse::Diffusion {
            return;
        }
        let manager = self.manager.clone();
        if !budget
            .send(eff, &manager, ManagerMessage::SetLocalUse { peer, conn_id, local_use: MiniProtocolUse::Diffusion })
            .await
        {
            return;
        }
        if let Some(bearer) = self.bearer_mut(peer, conn_id) {
            bearer.set_wanted(MiniProtocolUse::Diffusion);
            bearer.local_use_sent_at = Some(now);
        }
    }

    async fn churn(&mut self, now: Instant, eff: &Effects<PeerSelectionMsg>, budget: &mut SendBudget) {
        let using = self.using_peers(eff).await;
        if using.is_empty() {
            return;
        }
        let want = (using.len() * CHURN_FRACTION_PERCENT / 100).max(1).min(using.len());
        let ranked = eff
            .external(Performance::rank_peers_for_churn(
                using.iter().copied().map(|peer| self.outbound_candidate(peer)).collect(),
                now,
            ))
            .await;
        let mut demoted = 0;
        for ChurnRank { peer: candidate, .. } in ranked {
            if demoted >= want {
                break;
            }
            let Some(peer) = self.outbound_peers.iter().find_map(|(peer, intent)| match intent {
                OutboundIntent::Connected(_) if self.outbound_candidate(*peer) == candidate => Some(*peer),
                OutboundIntent::Dialing { .. } | OutboundIntent::Connected(_) => None,
            }) else {
                continue;
            };
            let Some(OutboundIntent::Connected(bearer)) = self.outbound_peers.get(&peer) else {
                continue;
            };
            if bearer.wanted != MiniProtocolUse::Diffusion {
                continue;
            }
            let conn_id = bearer.id;
            if self.demote_to_maintenance(peer, conn_id, "churn", now + CHURN_REPROMOTE_DELAY, now, eff, budget).await {
                demoted += 1;
            }
        }
    }

    async fn promotable_duplex_inbounds(
        &self,
        now: Instant,
        eff: &Effects<PeerSelectionMsg>,
    ) -> Vec<(Peer, ConnectionId)> {
        let inbound: Vec<(Peer, ConnectionId, bool)> = self
            .inbound_peers
            .iter()
            .map(|(peer, bearer)| {
                let eligible = bearer.full_duplex
                    && bearer.wanted != MiniProtocolUse::Diffusion
                    && !self.promotion_held(*peer, now)
                    && !self.cooldowns.is_cooling(peer);
                (*peer, bearer.id, eligible)
            })
            .collect();
        let mut found = Vec::new();
        for (peer, conn_id, eligible) in inbound {
            if eligible && !self.is_static_peer(&peer, eff).await {
                found.push((peer, conn_id));
            }
        }
        found
    }

    async fn promote_duplex_inbounds(
        &mut self,
        now: Instant,
        limit: usize,
        eff: &Effects<PeerSelectionMsg>,
        budget: &mut SendBudget,
    ) {
        if limit == 0 {
            return;
        }
        let candidates = self.promotable_duplex_inbounds(now, eff).await;
        let mut promoted = 0;
        for (peer, conn_id) in candidates {
            if promoted >= limit || self.using_occupancy(eff).await >= self.target_upstream_peers {
                break;
            }
            let before = self.using_occupancy(eff).await;
            self.try_promote(peer, conn_id, now, eff, budget).await;
            if self.using_occupancy(eff).await > before {
                promoted += 1;
            }
        }
    }

    async fn promote_eligible_maintenance(
        &mut self,
        now: Instant,
        eff: &Effects<PeerSelectionMsg>,
        budget: &mut SendBudget,
    ) {
        let candidates: Vec<(Peer, ConnectionId)> = self
            .outbound_peers
            .iter()
            .filter_map(|(peer, state)| match state {
                OutboundIntent::Connected(bearer)
                    if bearer.wanted == MiniProtocolUse::Maintenance
                        && !self.demoted_until.get(peer).is_some_and(|until| *until > now) =>
                {
                    Some((*peer, bearer.id))
                }
                OutboundIntent::Dialing { .. } | OutboundIntent::Connected(_) => None,
            })
            .collect();
        for (peer, conn_id) in candidates {
            if self.is_static_peer(&peer, eff).await {
                continue;
            }
            if self.using_occupancy(eff).await >= self.target_upstream_peers {
                break;
            }
            self.try_promote(peer, conn_id, now, eff, budget).await;
        }
    }

    async fn regulate_peers(&mut self, now: Instant, eff: &Effects<PeerSelectionMsg>, budget: &mut SendBudget) {
        self.promote_eligible_maintenance(now, eff, budget).await;
        let occupancy = self.using_occupancy(eff).await;
        eff.external(RetainResolveFailuresEffect::new(now)).await;
        if occupancy >= self.target_upstream_peers {
            self.dial_holdoff.retain(|_, until| *until > now);
            return;
        }
        let open = self.target_upstream_peers - occupancy;
        let eligible_inbound = self.promotable_duplex_inbounds(now, eff).await.len();

        let seed: [u8; 32] = eff.external(GenerateRandomSeed).await;
        let mut excluded: BTreeSet<PeerCandidate> =
            self.outbound_peers.keys().copied().map(|peer| self.outbound_candidate(peer)).collect();
        excluded.extend(self.outbound_peers.keys().copied().map(PeerCandidate::from));
        excluded.extend(
            self.inbound_peers
                .iter()
                .filter(|(_, bearer)| bearer.wanted == MiniProtocolUse::Diffusion)
                .map(|(peer, _)| PeerCandidate::from(*peer)),
        );
        for peer in self.cooldowns.cooling_peers() {
            excluded.insert(PeerCandidate::from(peer));
            excluded.insert(self.outbound_candidate(peer));
        }
        excluded.extend(self.pending_resolve.iter().cloned());
        excluded.extend(self.bound.keys().cloned());
        excluded.extend(self.failure_deadlines(eff).await.into_keys());
        self.dial_holdoff.retain(|_, until| *until > now);
        excluded.extend(self.dial_holdoff.keys().cloned());
        excluded.extend(self.forgotten.iter().copied().map(PeerCandidate::from));
        excluded.extend(self.static_candidates.iter().cloned());
        let static_candidates: Vec<PeerCandidate> = self.static_candidates.iter().cloned().collect();
        for candidate in static_candidates {
            let alternatives = eff.external(QueryAlternativesEffect::new(candidate)).await.alternatives;
            if let Some((_, peer)) = alternatives.first() {
                excluded.insert(PeerCandidate::from(*peer));
            }
        }
        let SelectUsing { inbound, outbound } = eff
            .external(Performance::select_outbound(SelectOutboundParams {
                open,
                excluded,
                eligible_inbound,
                seed,
                now,
            }))
            .await;
        self.promote_duplex_inbounds(now, inbound, eff, budget).await;
        for pick in outbound {
            let alternatives = eff.external(QueryAlternativesEffect::new(pick.candidate.clone())).await.alternatives;
            if let Some(peer) = static_peers::literal_resolution(&pick.candidate, &alternatives) {
                if self.outbound_peers.contains_key(&peer) {
                    continue;
                }
                if !self.start_dial(pick.candidate, pick.origin, peer, now, eff, budget).await {
                    break;
                }
            } else if self.pending_resolve.insert(pick.candidate.clone()) {
                eff.detach(ResolvePeerCandidate::new(pick.candidate, pick.origin), PeerSelectionMsg::Resolved).await;
            }
        }
    }

    async fn expire_lost_dials(&mut self, view: Option<&PeerView>, now: Instant, eff: &Effects<PeerSelectionMsg>) {
        self.release_deferred_claims(now);
        let peers: Vec<(Peer, amaru_protocols::dialer::DialId, Instant, PeerCandidate, Option<ConnectionId>)> = self
            .outbound_peers
            .iter()
            .filter_map(|(peer, intent)| match intent {
                OutboundIntent::Dialing { id, since, candidate, conn, .. } => {
                    Some((*peer, *id, *since, candidate.clone(), *conn))
                }
                OutboundIntent::Connected(_) => None,
            })
            .collect();
        for (peer, id, since, candidate, conn) in peers {
            let established = view.and_then(|view| {
                view.connections
                    .iter()
                    .find(|conn| conn.peer == peer && conn.direction == ConnectionDirection::Outbound)
            });
            // The handshake is in the view. Leave the dial in place so this round's adopt
            // records it and emits `connected`. Installing the bearer here skipped that span,
            // and the peers view never learned the negotiated duplex flag.
            // A duplex inbound already carries our initiators, so that record is a cooled bearer.
            if established.is_some() {
                if let Some(conn_id) = conn
                    && duplex_inbound(view, peer)
                {
                    self.cool_opened_dial(peer, conn_id, candidate, now, eff).await;
                }
                continue;
            }
            // The dialer named this socket. Only that socket's close ends the dial.
            // The connect deadline is from dial start and is shorter than a handshake, so it
            // does not apply once the socket exists.
            if let Some(conn_id) = conn {
                // The handshake died before the peers view installed this id, so there is no
                // close to match. The manager already dropped the socket.
                if connect_failed_since(view, peer, since) {
                    self.forget_dial_sources(id, None, eff).await;
                    self.release_dial(id);
                    self.outbound_peers.remove(&peer);
                    if !self.inbound_peers.contains_key(&peer) {
                        self.unbind_peer(&peer);
                    }
                    // The inbound may still be lowered. The hold is what stops promotion.
                    self.forget_demotion(peer);
                    let names = self.related_candidates(peer, eff).await;
                    self.hold_dial_many(
                        peer,
                        names.into_iter().chain(std::iter::once(candidate.clone())),
                        now,
                        DIAL_HOLDOFF,
                    );
                    continue;
                }
                if let Some((at, uninteresting)) = self.close_of_dial(view, peer, conn_id) {
                    self.applied_close.insert(peer, at);
                    if uninteresting {
                        self.hold_uninteresting_close(peer, now, eff).await;
                    } else if self.is_static_peer(&peer, eff).await {
                        self.hold_static_close(peer, now, eff).await;
                    } else {
                        self.clear_dial_holdoff(peer, &candidate, eff).await;
                    }
                    self.forget_dial_sources(id, None, eff).await;
                    self.release_dial(id);
                    self.outbound_peers.remove(&peer);
                    self.unbind_peer(&peer);
                    // The inbound may still be lowered. The hold is what stops promotion.
                    self.forget_demotion(peer);
                    debug!(
                        protocols::peer_selection::peer::DISCONNECTED,
                        peer,
                        candidate,
                        conn_id = conn_id.as_u64(),
                        direction = ConnectionDirection::Outbound,
                    );
                } else if duplex_inbound(view, peer) {
                    // The socket is not in the view yet. A cooled bearer would be dropped as
                    // already gone. Ask the manager to stop and keep the dial until it appears.
                    eff.send(
                        &self.manager,
                        ManagerMessage::SetLocalUse { peer, conn_id, local_use: MiniProtocolUse::None },
                    )
                    .await;
                }
                continue;
            }
            // No socket yet. The dialer may still be walking this dial's addresses.
            if now >= since + self.dial_lost_after_for(id) {
                let names = self.related_candidates(peer, eff).await;
                // The worker may still be connecting. A report releases the claim; this is the backstop.
                self.defer_claim_release(id, now);
                self.outbound_peers.remove(&peer);
                self.unbind_peer(&peer);
                self.hold_dial_many(peer, names, now, DIAL_HOLDOFF);
                eff.send(&self.dialer, DialerMsg::Cancel(peer)).await;
                continue;
            }
            // A duplex inbound already carries our initiators, so the dial is redundant.
            // Cancel it and keep the entry until the dialer reports the attempt finished.
            // A one-way inbound does not: cancelling would make the next round dial again
            // while this connect is still in the dialer.
            if duplex_inbound(view, peer) {
                eff.send(&self.dialer, DialerMsg::Cancel(peer)).await;
            }
        }
    }

    /// Lower a socket the dialer opened and keep it, so the cold path disconnects it.
    async fn cool_opened_dial(
        &mut self,
        peer: Peer,
        conn_id: ConnectionId,
        candidate: PeerCandidate,
        now: Instant,
        eff: &Effects<PeerSelectionMsg>,
    ) {
        if let Some(OutboundIntent::Dialing { id, .. }) = self.outbound_peers.get(&peer) {
            let id = *id;
            self.forget_dial_sources(id, Some(peer), eff).await;
            self.release_dial(id);
        }
        let bearer = DesiredBearer::cooling(conn_id, candidate, now);
        eff.send(&self.manager, ManagerMessage::SetLocalUse { peer, conn_id, local_use: MiniProtocolUse::None }).await;
        self.outbound_peers.insert(peer, OutboundIntent::Connected(bearer));
        // A duplex inbound would otherwise promote this bearer. The hold lasts until it is dropped.
        self.demoted_until.insert(peer, now + RETIRED_SOCKET_HOLD);
    }

    /// Returns whether a cooling bearer still needs `Disconnect` after this round.
    async fn reconcile(
        &mut self,
        view: &PeerView,
        now: Instant,
        eff: &Effects<PeerSelectionMsg>,
        budget: &mut SendBudget,
    ) -> bool {
        let mut deferred = false;
        self.expire_lost_dials(Some(view), now, eff).await;
        let live: BTreeSet<ConnectionId> = view.connections.iter().map(|conn| conn.conn_id).collect();
        self.disconnect_sent.retain(|id, _| live.contains(id));
        let dropped_in: Vec<(Peer, ConnectionId, PeerCandidate)> = self
            .inbound_peers
            .iter()
            .filter(|(_, bearer)| !live.contains(&bearer.id))
            .map(|(peer, bearer)| (*peer, bearer.id, bearer.candidate.clone()))
            .collect();
        for (peer, conn_id, candidate) in dropped_in {
            if self.close_recorded_uninteresting(view, peer, conn_id) {
                self.hold_uninteresting_close(peer, now, eff).await;
            } else {
                self.hold_static_close(peer, now, eff).await;
            }
            self.inbound_peers.remove(&peer);
            // The outbound may still be lowered. Dropping the hold would promote it.
            self.forget_demotion(peer);
            // An outbound still uses the bound name. With only this inbound, the name has to be
            // free so a later round can dial.
            if !self.outbound_peers.contains_key(&peer) {
                self.unbind_peer(&peer);
            }
            debug!(
                protocols::peer_selection::peer::DISCONNECTED,
                peer,
                candidate,
                conn_id = conn_id.as_u64(),
                direction = ConnectionDirection::Inbound,
            );
        }
        let dropped_out: Vec<(Peer, ConnectionId, PeerCandidate)> = self
            .outbound_peers
            .iter()
            .filter_map(|(peer, intent)| match intent {
                OutboundIntent::Connected(bearer) if !live.contains(&bearer.id) => {
                    Some((*peer, bearer.id, bearer.candidate.clone()))
                }
                OutboundIntent::Dialing { .. } | OutboundIntent::Connected(_) => None,
            })
            .collect();
        for (peer, conn_id, candidate) in dropped_out {
            if self.close_recorded_uninteresting(view, peer, conn_id) {
                self.hold_uninteresting_close(peer, now, eff).await;
            } else {
                self.hold_static_close(peer, now, eff).await;
            }
            self.outbound_peers.remove(&peer);
            self.unbind_peer(&peer);
            // The inbound may still be lowered. Dropping the hold would promote it.
            self.forget_demotion(peer);
            debug!(
                protocols::peer_selection::peer::DISCONNECTED,
                peer,
                candidate,
                conn_id = conn_id.as_u64(),
                direction = ConnectionDirection::Outbound,
            );
        }

        for conn in &view.connections {
            let peer = conn.peer;
            // A Disconnect that has not removed the connection is owned by the retry.
            // Adopting it again would raise a bearer this close is still trying to drop.
            if self.disconnect_sent.contains_key(&conn.conn_id) {
                continue;
            }
            if self.cooldowns.is_cooling(&peer) {
                let manager = self.manager.clone();
                if budget.send(eff, &manager, ManagerMessage::Disconnect(peer, conn.conn_id)).await {
                    self.note_disconnect(conn.conn_id, peer, now);
                    self.drop_bearer(peer, conn.conn_id);
                } else {
                    deferred = true;
                }
                continue;
            }
            match conn.direction {
                ConnectionDirection::Inbound => self.adopt_inbound(conn),
                ConnectionDirection::Outbound => self.adopt_outbound(conn, now, eff).await,
            }
            self.consider_remote_cold(peer, conn.conn_id, now, eff, budget).await;
        }
        self.apply_uninteresting(&view.uninteresting, now);
        self.apply_idle_closes(&view.idle_closes, now, eff).await;
        self.sync_local_use(now, eff, budget).await;
        deferred
    }

    /// Demote a live bearer named by a mark. A missing bearer, or one already in Maintenance, is ignored.
    fn apply_uninteresting(&mut self, marks: &[UninterestingMark], now: Instant) {
        for mark in marks {
            {
                let Some(bearer) = self.bearer_mut(mark.peer, mark.conn_id) else {
                    continue;
                };
                if bearer.wanted != MiniProtocolUse::Diffusion {
                    continue;
                }
                bearer.set_wanted(MiniProtocolUse::Maintenance);
            }
            let peer = mark.peer;
            let conn_id = mark.conn_id;
            self.demoted_until.insert(peer, now + UNINTERESTING_RETRY);
            let reason = "uninteresting";
            info!(protocols::peer_selection::peer::DEMOTED, peer, conn_id = conn_id.as_u64(), reason);
        }
    }

    /// Keep an idle-closed peer out of the next outbound picks.
    ///
    /// An uninteresting mark demotes a live Using bearer for [`UNINTERESTING_RETRY`]. An idle
    /// close has already dropped the bearer. A dynamic peer is held off for that same interval,
    /// which is the set [`Self::regulate_peers`] excludes. A configured peer waits
    /// [`DIAL_HOLDOFF`]. A name still bound to the peer is parked until the same deadline.
    async fn apply_idle_closes(&mut self, peers: &[Peer], now: Instant, eff: &Effects<PeerSelectionMsg>) {
        for peer in peers {
            if self.is_static_peer(peer, eff).await {
                self.hold_static_close(*peer, now, eff).await;
            } else {
                let names = self.related_candidates(*peer, eff).await;
                self.hold_dial_many(*peer, names, now, UNINTERESTING_RETRY);
            }
        }
    }

    /// A cooling peer still has a bearer this stage adopted from an earlier view.
    fn cooling_disconnect_due(&self) -> bool {
        let cooling = |peer: &Peer| self.cooldowns.is_cooling(peer);
        self.inbound_peers.keys().any(cooling)
            || self
                .outbound_peers
                .iter()
                .any(|(peer, intent)| matches!(intent, OutboundIntent::Connected(_)) && cooling(peer))
    }

    /// Disconnect bearers of cooling peers by the id already tracked here.
    ///
    /// Used when this round has no fresh view. [`Self::reconcile`] covers ids the view shows,
    /// including one that arrives after the ban.
    async fn disconnect_cooling(&mut self, now: Instant, eff: &Effects<PeerSelectionMsg>, budget: &mut SendBudget) {
        let mut bearers = Vec::new();
        for (peer, bearer) in &self.inbound_peers {
            if self.cooldowns.is_cooling(peer) {
                bearers.push((*peer, bearer.id));
            }
        }
        for (peer, intent) in &self.outbound_peers {
            if let OutboundIntent::Connected(bearer) = intent
                && self.cooldowns.is_cooling(peer)
            {
                bearers.push((*peer, bearer.id));
            }
        }
        bearers.sort_by_key(|(_, conn_id)| *conn_id);
        for (peer, conn_id) in bearers {
            if self.disconnect_sent.contains_key(&conn_id) {
                self.drop_bearer(peer, conn_id);
                continue;
            }
            let manager = self.manager.clone();
            if budget.send(eff, &manager, ManagerMessage::Disconnect(peer, conn_id)).await {
                self.note_disconnect(conn_id, peer, now);
                self.drop_bearer(peer, conn_id);
            }
        }
    }

    fn note_disconnect(&mut self, conn_id: ConnectionId, peer: Peer, now: Instant) {
        self.disconnect_sent.insert(
            conn_id,
            DisconnectAttempt {
                peer,
                first_sent: now,
                attempts: 1,
                last_sent: now,
                sent_round: self.disconnect_round,
                reset_sent: false,
            },
        );
    }

    /// Resend or reset a `Disconnect` that is still outstanding.
    ///
    /// A send the budget cannot carry is left as it was, so it is not an attempt.
    /// A reset that finds the socket, or finds it already gone, is done. Any other
    /// error leaves the entry so the next round tries again. The entry stays until
    /// the id leaves the view.
    async fn follow_up_disconnects(&mut self, now: Instant, eff: &Effects<PeerSelectionMsg>, budget: &mut SendBudget) {
        let round = self.disconnect_round;
        let outstanding: Vec<ConnectionId> = self
            .disconnect_sent
            .iter()
            .filter(|(_, attempt)| !attempt.reset_sent)
            .map(|(conn_id, _)| *conn_id)
            .collect();
        for conn_id in outstanding {
            let Some(attempt) = self.disconnect_sent.get(&conn_id).cloned() else {
                continue;
            };
            if attempt.attempts >= DISCONNECT_RESET_AFTER_ATTEMPTS || now >= attempt.first_sent + DISCONNECT_RESET_AFTER
            {
                if !budget.reserve() {
                    continue;
                }
                let outcome = Network::new(eff).reset(conn_id).await;
                if let Some(slot) = self.disconnect_sent.get_mut(&conn_id)
                    && reset_settled(&outcome)
                {
                    slot.reset_sent = true;
                }
                continue;
            }
            let rounds_since = round.saturating_sub(attempt.sent_round);
            if rounds_since < DISCONNECT_RETRY_ROUNDS && now < attempt.last_sent + DISCONNECT_RETRY_AFTER {
                continue;
            }
            let manager = self.manager.clone();
            if budget.send(eff, &manager, ManagerMessage::Disconnect(attempt.peer, conn_id)).await
                && let Some(slot) = self.disconnect_sent.get_mut(&conn_id)
            {
                slot.attempts = slot.attempts.saturating_add(1);
                slot.last_sent = now;
                slot.sent_round = round;
            }
        }
    }

    /// An outstanding `Disconnect` makes the next tick a full round, so rounds accumulate
    /// while the connection stays up. The 5s and 15s deadlines are the same wake when a
    /// tick is late.
    fn disconnect_outstanding(&self) -> bool {
        self.disconnect_sent.values().any(|attempt| !attempt.reset_sent)
    }

    fn drop_bearer(&mut self, peer: Peer, conn_id: ConnectionId) {
        let mut dropped = false;
        if self.inbound_peers.get(&peer).is_some_and(|bearer| bearer.id == conn_id) {
            self.inbound_peers.remove(&peer);
            dropped = true;
        }
        if let Some(OutboundIntent::Connected(bearer)) = self.outbound_peers.get(&peer)
            && bearer.id == conn_id
        {
            self.outbound_peers.remove(&peer);
            self.unbind_peer(&peer);
            dropped = true;
        }
        if dropped {
            self.forget_demotion(peer);
        }
    }

    /// Forget a demotion once neither direction is still stopping.
    ///
    /// One bearer can leave the view while the other is lowered. Clearing the
    /// hold at that moment lets promotion send Diffusion again. A retired
    /// handshake stays dialling until the view lists it, and adopt uses this
    /// hold to install that bearer cooled.
    fn forget_demotion(&mut self, peer: Peer) {
        if self.closing_bearer(peer) {
            return;
        }
        if matches!(self.outbound_peers.get(&peer), Some(OutboundIntent::Dialing { conn: Some(_), .. })) {
            return;
        }
        self.demoted_until.remove(&peer);
    }

    fn adopt_inbound(&mut self, conn: &ViewConnection) {
        match self.inbound_peers.get_mut(&conn.peer) {
            Some(bearer) if bearer.id == conn.conn_id => bearer.observe(conn),
            _ => {
                let peer = conn.peer;
                let conn_id = conn.conn_id;
                let candidate = PeerCandidate::Socket(conn.peer);
                self.inbound_peers.insert(peer, DesiredBearer::adopt(conn, MiniProtocolUse::None, candidate.clone()));
                let _span = debug_span!(
                    protocols::peer_selection::peer::CONNECTED,
                    peer,
                    candidate,
                    conn_id = conn_id.as_u64(),
                    direction = ConnectionDirection::Inbound,
                    full_duplex = conn.full_duplex,
                    local_use = conn.local_use.as_str(),
                )
                .entered();
            }
        }
    }

    async fn adopt_outbound(&mut self, conn: &ViewConnection, now: Instant, eff: &Effects<PeerSelectionMsg>) {
        if let Some(OutboundIntent::Connected(bearer)) = self.outbound_peers.get_mut(&conn.peer)
            && bearer.id == conn.conn_id
        {
            bearer.observe(conn);
            return;
        }
        let peer = conn.peer;
        if let Some(OutboundIntent::Dialing { id, .. }) = self.outbound_peers.get(&peer) {
            let id = *id;
            self.forget_dial_sources(id, Some(peer), eff).await;
            self.release_dial(id);
        }
        // A retired socket kept dialling until this handshake appeared. Install it cooled,
        // not at Diffusion. This round's time is the send time, so a later round can resend
        // None once the interval has passed.
        let cooled = match self.outbound_peers.get(&peer) {
            Some(OutboundIntent::Dialing { conn: Some(id), candidate, .. })
                if *id == conn.conn_id && self.demoted_until.contains_key(&peer) =>
            {
                Some(candidate.clone())
            }
            Some(OutboundIntent::Dialing { .. }) | Some(OutboundIntent::Connected(_)) | None => None,
        };
        if let Some(candidate) = cooled {
            let mut bearer = DesiredBearer::cooling(conn.conn_id, candidate, now);
            bearer.observe(conn);
            self.outbound_peers.insert(peer, OutboundIntent::Connected(bearer));
            return;
        }
        let conn_id = conn.conn_id;
        let candidate = match self.outbound_peers.get(&peer) {
            Some(OutboundIntent::Dialing { candidate, .. }) => candidate.clone(),
            _ => PeerCandidate::Socket(conn.peer),
        };
        self.outbound_peers.insert(
            peer,
            OutboundIntent::Connected(DesiredBearer::adopt(conn, MiniProtocolUse::Diffusion, candidate.clone())),
        );
        let _span = debug_span!(
            protocols::peer_selection::peer::CONNECTED,
            peer,
            candidate,
            conn_id = conn_id.as_u64(),
            direction = ConnectionDirection::Outbound,
            full_duplex = conn.full_duplex,
            local_use = conn.local_use.as_str(),
        )
        .entered();
    }

    async fn sync_local_use(&mut self, now: Instant, eff: &Effects<PeerSelectionMsg>, budget: &mut SendBudget) {
        let mut pending = Vec::new();
        for (peer, bearer) in &self.inbound_peers {
            if local_use_ready(bearer, now) {
                pending.push((*peer, bearer.id, bearer.wanted));
            }
        }
        for (peer, intent) in &self.outbound_peers {
            if let OutboundIntent::Connected(bearer) = intent
                && local_use_ready(bearer, now)
            {
                pending.push((*peer, bearer.id, bearer.wanted));
            }
        }
        for (peer, conn_id, local_use) in pending {
            let manager = self.manager.clone();
            if !budget.send(eff, &manager, ManagerMessage::SetLocalUse { peer, conn_id, local_use }).await {
                break;
            }
            if let Some(bearer) = self.bearer_mut(peer, conn_id) {
                bearer.local_use_sent_at = Some(now);
            }
        }
    }

    /// Close a bearer whose local intent, reported local use, and remote temperature are all
    /// [`MiniProtocolUse::None`].
    ///
    /// The reported use is what the connection last applied. A demotion only changes the intent,
    /// so the close waits until that report is `None`: the stop finished, or its timeout did.
    /// A bearer that has not yet shown a remote initiator, and every duplex bearer, then waits
    /// [`REMOTE_COLD_DWELL`] from the first round that sees all three cold. That deadline is not
    /// moved while they stay cold. A one-way bearer that has already been hot closes on this round.
    /// A spent send budget leaves the deadline due so the next round retries with one close.
    async fn consider_remote_cold(
        &mut self,
        peer: Peer,
        conn_id: ConnectionId,
        now: Instant,
        eff: &Effects<PeerSelectionMsg>,
        budget: &mut SendBudget,
    ) {
        let close = {
            let Some(bearer) = self.bearer_mut(peer, conn_id) else {
                return;
            };
            if bearer.remote_use != MiniProtocolUse::None {
                bearer.remote_was_hot = true;
            }
            if bearer.wanted != MiniProtocolUse::None
                || bearer.applied != MiniProtocolUse::None
                || bearer.remote_use != MiniProtocolUse::None
            {
                bearer.remote_cold_until = None;
                return;
            }
            // A brand-new one-way inbound has no remote initiator yet. Closing it on the first
            // round drops the bearer before that initiator can open.
            if bearer.full_duplex || !bearer.remote_was_hot {
                let until = *bearer.remote_cold_until.get_or_insert(now + REMOTE_COLD_DWELL);
                until <= now
            } else {
                // Due immediately. A later round must still find it due if this send did not happen.
                if !bearer.remote_cold_until.is_some_and(|until| until <= now) {
                    bearer.remote_cold_until = Some(now);
                }
                true
            }
        };
        if !close {
            return;
        }
        // The retry resends this close, and resets it, while the connection stays in the view.
        if self.disconnect_sent.contains_key(&conn_id) {
            return;
        }
        let manager = self.manager.clone();
        if budget.send(eff, &manager, ManagerMessage::Disconnect(peer, conn_id)).await {
            self.note_disconnect(conn_id, peer, now);
            self.drop_bearer(peer, conn_id);
        }
    }

    async fn consider_stored_cold(&mut self, now: Instant, eff: &Effects<PeerSelectionMsg>, budget: &mut SendBudget) {
        let mut bearers = Vec::new();
        for (peer, bearer) in &self.inbound_peers {
            bearers.push((*peer, bearer.id));
        }
        for (peer, intent) in &self.outbound_peers {
            if let OutboundIntent::Connected(bearer) = intent {
                bearers.push((*peer, bearer.id));
            }
        }
        for (peer, conn_id) in bearers {
            self.consider_remote_cold(peer, conn_id, now, eff, budget).await;
        }
    }

    fn remote_cold_deadlines(&self) -> impl Iterator<Item = Instant> + '_ {
        let inbound = self.inbound_peers.values().filter_map(|bearer| bearer.remote_cold_until);
        let outbound = self.outbound_peers.values().filter_map(|intent| match intent {
            OutboundIntent::Connected(bearer) => bearer.remote_cold_until,
            OutboundIntent::Dialing { .. } => None,
        });
        inbound.chain(outbound)
    }

    async fn failure_deadlines(&self, eff: &Effects<PeerSelectionMsg>) -> BTreeMap<PeerCandidate, Instant> {
        eff.external(QueryResolveFailuresEffect).await.deadlines
    }

    fn due(&self, now: Instant, failures: &BTreeMap<PeerCandidate, Instant>) -> bool {
        self.cooldowns.cooldown_until.values().any(|until| *until <= now)
            || self.cooling_disconnect_due()
            || self.dial_holdoff.values().any(|until| *until <= now)
            || failures.values().any(|until| *until <= now)
            || self.demoted_until.values().any(|until| *until <= now)
            || self.remote_cold_deadlines().any(|until| until <= now)
            || self.next_churn_at.is_some_and(|at| at <= now)
            || self.next_sweep_at.is_some_and(|at| at <= now)
            || self.next_evict_at.is_some_and(|at| at <= now)
            || self.lost_dial_due(now)
            || self.local_use_due(now)
            || self.disconnect_outstanding()
    }

    fn lost_dial_due(&self, now: Instant) -> bool {
        self.outbound_peers.values().any(|intent| match intent {
            OutboundIntent::Dialing { id, since, conn: None, .. } => now >= *since + self.dial_lost_after_for(*id),
            OutboundIntent::Dialing { conn: Some(_), .. } | OutboundIntent::Connected(_) => false,
        })
    }

    fn local_use_due(&self, now: Instant) -> bool {
        self.inbound_peers.values().any(|bearer| local_use_ready(bearer, now))
            || self.outbound_peers.values().any(|intent| match intent {
                OutboundIntent::Connected(bearer) => local_use_ready(bearer, now),
                OutboundIntent::Dialing { .. } => false,
            })
    }

    fn earliest_future(&self, now: Instant, failures: &BTreeMap<PeerCandidate, Instant>) -> Option<Instant> {
        let mut best: Option<Instant> = None;
        let mut consider = |when: Instant| {
            if when <= now {
                return;
            }
            best = Some(match best {
                Some(current) if current <= when => current,
                _ => when,
            });
        };
        for when in self.cooldowns.cooldown_until.values().copied() {
            consider(when);
        }
        for when in self.dial_holdoff.values().copied() {
            consider(when);
        }
        for when in failures.values().copied() {
            consider(when);
        }
        for when in self.demoted_until.values().copied() {
            consider(when);
        }
        for when in self.remote_cold_deadlines() {
            consider(when);
        }
        if let Some(when) = self.next_churn_at {
            consider(when);
        }
        if let Some(when) = self.next_sweep_at {
            consider(when);
        }
        if let Some(when) = self.next_evict_at {
            consider(when);
        }
        for intent in self.outbound_peers.values() {
            if let OutboundIntent::Dialing { id, since, conn: None, .. } = intent {
                consider(*since + self.dial_lost_after_for(*id));
            }
        }
        for attempt in self.disconnect_sent.values() {
            if attempt.reset_sent {
                continue;
            }
            consider(attempt.last_sent + DISCONNECT_RETRY_AFTER);
            consider(attempt.first_sent + DISCONNECT_RESET_AFTER);
        }
        for bearer in self.inbound_peers.values() {
            if bearer.wanted != bearer.applied
                && let Some(sent) = bearer.local_use_sent_at
            {
                consider(sent + LOCAL_USE_MIN_INTERVAL);
            }
        }
        for intent in self.outbound_peers.values() {
            if let OutboundIntent::Connected(bearer) = intent
                && bearer.wanted != bearer.applied
                && let Some(sent) = bearer.local_use_sent_at
            {
                consider(sent + LOCAL_USE_MIN_INTERVAL);
            }
        }
        best
    }

    fn arm_delay(&self, now: Instant, failures: &BTreeMap<PeerCandidate, Instant>) -> Duration {
        self.earliest_future(now, failures)
            .map(|when| when.saturating_since(now))
            .unwrap_or(TICK_INTERVAL)
            .min(TICK_INTERVAL)
    }

    async fn arm_timeout(&self, eff: &Effects<PeerSelectionMsg>) {
        let now = eff.clock().await;
        let failures = self.failure_deadlines(eff).await;
        eff.set_timeout(self.arm_delay(now, &failures), PeerSelectionMsg::Tick).await;
    }

    async fn on_tick(&mut self, eff: &Effects<PeerSelectionMsg>) {
        let now = eff.clock().await;
        let view = eff.external(Performance::query_peer_view(self.seen_generation)).await;
        let failures = self.failure_deadlines(eff).await;
        let full = view.is_some() || self.due(now, &failures);
        trace!(protocols::peer_selection::TICK, full);
        if !full {
            return;
        }
        self.run_round(now, view, eff).await;
    }

    fn lift_due_demotions(&mut self, now: Instant) {
        let due: Vec<Peer> = self
            .demoted_until
            .iter()
            .filter(|(peer, until)| **until <= now && !self.closing_bearer(**peer))
            .map(|(peer, _)| *peer)
            .collect();
        for peer in due {
            self.demoted_until.remove(&peer);
        }
    }

    /// A lowered bearer is still finishing its stop. Promoting it would send Diffusion again.
    fn closing_bearer(&self, peer: Peer) -> bool {
        let closing =
            |bearer: &DesiredBearer| bearer.wanted == MiniProtocolUse::None && bearer.local_use_sent_at.is_some();
        self.inbound_peers.get(&peer).is_some_and(closing)
            || match self.outbound_peers.get(&peer) {
                Some(OutboundIntent::Connected(bearer)) => closing(bearer),
                Some(OutboundIntent::Dialing { .. }) | None => false,
            }
    }

    /// A future demotion blocks promotion. A due one blocks it only while the bearer is closing.
    fn promotion_held(&self, peer: Peer, now: Instant) -> bool {
        match self.demoted_until.get(&peer) {
            Some(until) if *until > now => true,
            Some(_) => self.closing_bearer(peer),
            None => false,
        }
    }

    async fn run_round(&mut self, now: Instant, view: Option<PeerView>, eff: &Effects<PeerSelectionMsg>) {
        self.disconnect_round = self.disconnect_round.saturating_add(1);
        self.lift_due_demotions(now);
        let mut budget = self.budget();
        if let Some(view) = view.as_ref() {
            let deferred = self.reconcile(view, now, eff, &mut budget).await;
            // A cooling disconnect that did not fit stays outstanding. The next tick reads this
            // view again. Ids already sent are skipped, so the budget reaches the ones still waiting.
            if !deferred {
                self.seen_generation = view.generation;
            }
        } else {
            self.expire_lost_dials(None, now, eff).await;
            // The view generation did not move, so reconcile does not run. A ban still has to
            // name the bearer it already tracked. The bearer set is unchanged, so an outstanding
            // disconnect is still for a connection in that view.
            self.disconnect_cooling(now, eff, &mut budget).await;
            // Generation unchanged means the bearer set and remote temperature are unchanged.
            // A cold deadline that came due still closes from the last observation.
            self.consider_stored_cold(now, eff, &mut budget).await;
        }
        self.follow_up_disconnects(now, eff, &mut budget).await;
        self.cooldowns.lift_due(now);
        self.ensure_static_peers(now, eff, &mut budget).await;
        self.promote_eligible_maintenance(now, eff, &mut budget).await;
        if self.next_churn_at.is_some_and(|at| at <= now) {
            self.churn(now, eff, &mut budget).await;
            let seed: [u8; 32] = eff.external(GenerateRandomSeed).await;
            self.next_churn_at = Some(now + churn_interval(seed));
        }
        self.regulate_peers(now, eff, &mut budget).await;
        // A mark sets desired use during reconcile. If that round's rate limit held the command,
        // a later round whose deadline is this interval still has to send it.
        self.sync_local_use(now, eff, &mut budget).await;
        self.schedule_eviction(now, eff).await;
        self.next_sweep_at = Some(now + SWEEP_INTERVAL);
    }

    async fn schedule_eviction(&mut self, now: Instant, eff: &Effects<PeerSelectionMsg>) {
        if self.next_evict_at.is_some_and(|at| at > now) {
            return;
        }
        if self.next_evict_at.is_some() {
            let protected_peers = self.eviction_protected_peers();
            let protected_candidates = self.eviction_protected_candidates(&protected_peers, eff).await;
            eff.external(Performance::evict_records(
                now,
                protected_peers.into_iter().map(PeerCandidate::from).collect(),
                protected_candidates,
            ))
            .await;
        }
        self.next_evict_at = Some(now + EVICTION_INTERVAL);
    }

    fn eviction_protected_peers(&self) -> BTreeSet<Peer> {
        let mut peers = BTreeSet::new();
        peers.extend(self.cooldowns.cooling_peers());
        peers.extend(self.inbound_peers.keys().copied());
        peers.extend(self.outbound_peers.keys().copied());
        peers.extend(self.bound.values().copied());
        peers
    }

    async fn eviction_protected_candidates(
        &self,
        peers: &BTreeSet<Peer>,
        eff: &Effects<PeerSelectionMsg>,
    ) -> BTreeSet<PeerCandidate> {
        let mut candidates = BTreeSet::new();
        candidates.extend(self.pending_resolve.iter().cloned());
        candidates.extend(self.bound.keys().cloned());
        for peer in self.outbound_peers.keys() {
            candidates.insert(self.outbound_candidate(*peer));
        }
        for peer in peers {
            let names = eff.external(QueryCandidateNamesEffect::new(*peer)).await;
            candidates.extend(names.candidates);
        }
        candidates
    }
}

/// A reset is finished when the socket was reset, or when it is already gone.
fn reset_settled(outcome: &Result<(), impl std::fmt::Display>) -> bool {
    match outcome {
        Ok(()) => true,
        Err(error) => error.to_string().contains("not found"),
    }
}

fn local_use_ready(bearer: &DesiredBearer, now: Instant) -> bool {
    if bearer.wanted == bearer.applied {
        return false;
    }
    match bearer.local_use_sent_at {
        None => true,
        Some(sent) => now >= sent + LOCAL_USE_MIN_INTERVAL,
    }
}

#[derive(Debug, Clone, Default, PartialEq, serde::Serialize, serde::Deserialize)]
struct Cooldowns {
    cooldown_until: BTreeMap<Peer, Instant>,
}

impl Cooldowns {
    fn is_cooling(&self, peer: &Peer) -> bool {
        self.cooldown_until.contains_key(peer)
    }

    fn cooling_peers(&self) -> impl Iterator<Item = Peer> + '_ {
        self.cooldown_until.keys().copied()
    }

    fn lift_due(&mut self, now: Instant) {
        self.cooldown_until.retain(|_, until| *until > now);
    }
}

pub async fn stage(mut state: PeerSelection, msg: PeerSelectionMsg, eff: Effects<PeerSelectionMsg>) -> PeerSelection {
    match msg {
        PeerSelectionMsg::Initialize => {
            let counts = eff.external(Performance::source_counts()).await;
            info!(
                protocols::peer_selection::CONNECT_INITIAL,
                static_peers = counts.static_peers,
                snapshot_peers = counts.snapshot_candidates
            );
            let now = eff.clock().await;
            let mut budget = state.budget();
            state.ensure_static_peers(now, &eff, &mut budget).await;
            state.regulate_peers(now, &eff, &mut budget).await;
            let seed: [u8; 32] = eff.external(GenerateRandomSeed).await;
            state.next_churn_at = Some(now + churn_interval(seed));
            state.next_sweep_at = Some(now + SWEEP_INTERVAL);
            state.next_evict_at = Some(now + EVICTION_INTERVAL);
            // NOTE: no supervision, failure in ledger-check shall tear down the node.
            let ledger_check = eff
                .wire_up(eff.stage("peer-selection/ledger-check", get_ledger_candidates).await, LedgerCheck::new())
                .await;
            eff.send(&ledger_check, ()).await;
        }
        PeerSelectionMsg::Adversarial(peer, trace_context) => {
            if state.cooldowns.is_cooling(&peer) {
                debug!(protocols::peer_selection::peer::ADVERSARIAL_DUPLICATE, peer);
            } else {
                debug!(protocols::peer_selection::peer::ADVERSARIAL, peer);
                let span = debug_span!(parent_context: &trace_context, consensus::peer::BAN, peer);
                state.ban_peer(peer, &eff).instrument(span.into()).await;
            }
        }
        PeerSelectionMsg::AddPeer(peer) => {
            let was_banned = state.cooldowns.cooldown_until.remove(&peer).is_some();
            if !state.address_claimed(peer) {
                let candidate = PeerCandidate::from(peer);
                info!(protocols::peer_selection::peer::ADDED, peer, candidate = candidate.clone(), was_banned);
                let now = eff.clock().await;
                let id = state.mint_dial_id();
                eff.send(&state.dialer, DialerMsg::Dial { id, peer, alternatives: Vec::new() }).await;
                state.claim_dial(id, peer, &[]);
                state.outbound_peers.insert(peer, OutboundIntent::Dialing { id, since: now, candidate, conn: None });
            } else {
                info!(protocols::peer_selection::peer::ADD_SKIPPED, peer, reason = "already_added");
            }
        }
        PeerSelectionMsg::DialReported(report) => {
            state.apply_dial_report(report, &eff).await;
        }
        PeerSelectionMsg::Resolved(ResolvePeerCandidateResult { candidate, origin, peer, failure, recheck_after }) => {
            state.pending_resolve.remove(&candidate);
            let now = eff.clock().await;
            if let Some(wait) = recheck_after {
                state.static_monitored.insert(candidate.clone());
                eff.external(crate::performance::NoteValidUntilEffect::new(candidate.clone(), now + wait)).await;
                if !state.resolver_monitor.is_blackhole() {
                    eff.send(
                        &state.resolver_monitor,
                        crate::stages::resolver_reload::ResolverReloadMsg::Arm {
                            candidate: candidate.clone(),
                            after: wait,
                        },
                    )
                    .await;
                }
            }
            let Some(peer) = peer else {
                if origin == crate::performance::PeerSource::Static
                    && failure == Some(LookupClass::NoData)
                    && let Some(previous) = state.bound.remove(&candidate)
                    && !state.is_static_peer(&previous, &eff).await
                {
                    state.retire_replaced_static(previous, &eff).await;
                }
                eff.external(NoteResolveFailureEffect::new(candidate, now)).await;
                let mut budget = state.budget();
                state.regulate_peers(now, &eff, &mut budget).await;
                state.arm_timeout(&eff).await;
                return state;
            };
            eff.external(NoteResolveSuccessEffect::new(candidate.clone(), now)).await;
            let mut budget = state.budget();
            if origin == crate::performance::PeerSource::Static {
                if let Some(previous) = state.replace_static_resolution(&candidate, peer, &eff).await {
                    state.retire_replaced_static(previous, &eff).await;
                }
                state.remember_static(peer, &eff).await;
            }
            // A live outbound keeps the name as its alias. A duplex inbound is the connection
            // itself: bind the name and raise that bearer, instead of opening a second one.
            // A ban or a live demotion parks the name. A one-way inbound cannot carry our
            // initiators, so that name is dialled.
            let duplex = state
                .inbound_peers
                .get(&peer)
                .filter(|bearer| bearer.full_duplex)
                .map(|bearer| (bearer.id, bearer.wanted));
            if state.outbound_peers.contains_key(&peer) {
                eff.external(Performance::note_dial(origin, candidate.clone(), peer, Vec::new(), now)).await;
                if state.resolves_by_name(&candidate, &eff).await {
                    state.bound.insert(candidate.clone(), peer);
                }
            } else if let Some((conn_id, wanted)) = duplex {
                if let Some(until) = state.suppress_until(peer, now, &eff).await {
                    state.push_dial_holdoff(candidate, until);
                } else if let Some(until) = state.demoted_until.get(&peer).copied().filter(|until| *until > now) {
                    state.push_dial_holdoff(candidate, until);
                } else {
                    if wanted != MiniProtocolUse::Diffusion {
                        state.promote_to_diffusion(peer, conn_id, now, &eff, &mut budget).await;
                    }
                    let raised = state
                        .inbound_peers
                        .get(&peer)
                        .is_some_and(|bearer| bearer.wanted == MiniProtocolUse::Diffusion);
                    if raised && state.resolves_by_name(&candidate, &eff).await {
                        eff.external(Performance::note_dial(origin, candidate.clone(), peer, Vec::new(), now)).await;
                        state.bound.insert(candidate, peer);
                    }
                }
            } else if let Some(until) = state.suppress_until(peer, now, &eff).await {
                state.push_dial_holdoff(candidate, until);
            } else if state.listed_cover(&candidate, &eff).await.is_some() {
                // A later address of this answer already carries the name.
            } else {
                state.start_dial(candidate, origin, peer, now, &eff, &mut budget).await;
            }
            if origin == crate::performance::PeerSource::Static {
                state.ensure_static_peers(now, &eff, &mut budget).await;
            }
            state.regulate_peers(now, &eff, &mut budget).await;
        }
        PeerSelectionMsg::Tick => {
            state.on_tick(&eff).await;
        }
    }
    state.arm_timeout(&eff).await;
    state
}

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
struct LedgerCheck {
    last_height: BlockHeight,
    cadence: Duration,
    min_height_change: u64,
}

impl LedgerCheck {
    fn new() -> Self {
        Self { last_height: BlockHeight::from(0), cadence: Duration::from_secs(60), min_height_change: 3000 }
    }
}

async fn get_ledger_candidates(state: LedgerCheck, msg: (), eff: Effects<()>) -> LedgerCheck {
    let span =
        debug_span!(protocols::peer_selection::ledger::CHECK_CANDIDATES, last_height = state.last_height.as_u64());
    get_ledger_candidates_inner(state, msg, eff).instrument(span.into()).await
}

async fn get_ledger_candidates_inner(mut state: LedgerCheck, _msg: (), eff: Effects<()>) -> LedgerCheck {
    let ledger = Ledger::new(eff.clone());
    let current_height = ledger.volatile_tip().await.block_height();
    if current_height < state.last_height + state.min_height_change {
        return reschedule_check(state, eff).await;
    }
    let ledger_entries = ledger.registered_relay_candidates().await;
    let ledger_entries = match ledger_entries {
        Ok(entries) => entries,
        Err(error) => {
            warn!(protocols::peer_selection::ledger::CANDIDATES_FAILED, error = error.to_string());
            return reschedule_check(state, eff).await;
        }
    };
    // The write bumps the resource generation. The parent's next tick refills; this child
    // does not send a message.
    eff.external(Performance::set_ledger_candidates(ledger_entries)).await;
    state.last_height = current_height;
    reschedule_check(state, eff).await
}

async fn reschedule_check(state: LedgerCheck, eff: Effects<()>) -> LedgerCheck {
    eff.schedule_after((), state.cadence).await;
    state
}

#[cfg(test)]
mod test_setup;
#[cfg(test)]
mod tests;
