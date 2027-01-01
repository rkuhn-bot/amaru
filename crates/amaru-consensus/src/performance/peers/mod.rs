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

//! Peer map owned by the performance worker: claims, quality, reputation, and source pools.

mod claims;
mod connections;
mod peer_mix;
mod quality;
mod record;
mod reputation;
mod retention;
mod select_outbound;
mod select_share;
mod sources;
mod view;

use std::collections::{BTreeMap, BTreeSet};

use amaru_kernel::{HeaderHash, Peer, PeerCandidate};
use amaru_ouroboros::{ConnectionDirection, ConnectionId, PeerResolutions};
use amaru_pure_stage::Instant;
pub use claims::{BlockClaim, ClaimKind, FetchPeerSet, PeerSnapshot, SelectPeersParams};
use claims::{ClaimMeta, ParentInfo};
pub(crate) use connections::instant_of;
pub use connections::{SHARE_REQUEST_WINDOW, ShareRequestRecord};
pub use peer_mix::{
    DEFAULT_MALUS_HALF_LIFE, DEFAULT_PEERS_MIX, MixEntry, PeerMix, PeerMixParseError, PeerSource,
    STATIC_MALUS_HALF_LIFE,
};
pub use quality::{ChurnInput, ChurnRank, PeerScores, rank_churn};
use record::PeerState;
pub use reputation::{
    ADVERSARIAL_IMPULSE, CONNECT_FAIL_IMPULSE, DEFAULT_PEER_MALUS_HALF_LIFE, PeerShareFlags, SHARE_MALUS_THRESHOLD,
    UNINTERESTING_IMPULSE, malus_at,
};
pub use retention::{
    BAN_STUB_GRACE, EVICTION_BATCH, EvictBatch, PEER_RECORD_CAP, PEER_RECORD_RETENTION, SHARED_PEERS_CAP,
};
pub use select_outbound::{
    NEVER_CONNECTED_BONUS, OutboundInputs, OutboundPick, SelectOutboundParams, SelectUsing, select_outbound_from,
};
pub use select_share::SHARE_POLICY_MAX;
pub(crate) use select_share::{ShareCandidate, sample_share_peers, share_reply_seed};
pub use sources::{SharedIngestResult, SourceCounts};
pub use view::{DialOutcome, PeerView, UninterestingMark, ViewConnection};

/// Handshake facts for one socket. Share replies read these, not a candidate's score row.
#[derive(Debug, Clone)]
pub(super) struct SocketShare {
    pub(super) advertisable: bool,
    /// Candidate whose reputation row the last handshake was attributed to.
    pub(super) candidate: PeerCandidate,
}

/// Peer performance map (availability + scores + source pools). Owned by the performance worker.
#[derive(Debug, Default)]
pub struct PeerPerformance {
    /// header tree link edges
    parents: BTreeMap<HeaderHash, ParentInfo>,
    /// announcements and deliveries by socket, per hash
    direct: BTreeMap<HeaderHash, BTreeMap<Peer, ClaimMeta>>,
    /// tip claims of the socket that announced or delivered them
    tips: BTreeMap<Peer, BTreeMap<HeaderHash, ClaimMeta>>,
    /// scores, share flags, and connection malus, keyed by the attributed candidate
    peers: BTreeMap<PeerCandidate, PeerState>,
    /// Admin mix formula (floors, weights, per-source malus half-lives).
    peer_mix: PeerMix,
    static_peers: BTreeSet<PeerCandidate>,
    shared_peers: BTreeSet<PeerCandidate>,
    snapshot_candidates: BTreeSet<PeerCandidate>,
    ledger_candidates: BTreeSet<PeerCandidate>,
    /// Latest successful resolutions. Bound with the worker; attribution does not read it.
    ///
    /// `None` in a unit test that never binds a table. The node worker holds the same
    /// read handle the resolve effect writes.
    resolutions: Option<PeerResolutions>,
    /// Outbound socket to the candidate its dial was for. Not the resolution inverse.
    dial_sources: BTreeMap<Peer, PeerCandidate>,
    /// Successful handshake and share willingness, keyed by the socket that connected.
    share_facts: BTreeMap<Peer, SocketShare>,
    /// Established bearers. Absent after close.
    connections: BTreeMap<ConnectionId, connections::LiveConnection>,
    /// Only the latest close for each socket is kept; an earlier close is replaced.
    last_close: BTreeMap<Peer, connections::CloseRecord>,
    /// Latest outbound dial that failed before handshake.
    last_connect_failure: BTreeMap<Peer, amaru_ouroboros::ObservedAt>,
    /// Latest share-reply ingest, including a repeat that added nothing.
    last_shared_at: BTreeMap<PeerCandidate, amaru_ouroboros::ObservedAt>,
    /// Share requests this node has answered. One bounded row per peer.
    share_requests: BTreeMap<PeerCandidate, connections::ShareRequests>,
    /// Latest intersection-not-found mark per socket. Dropped when that bearer is gone.
    uninteresting: BTreeMap<Peer, connections::UninterestingRecord>,
    /// Inbound idle closes. Kept after the bearer is gone so selection can hold the next dial.
    idle_closes: BTreeMap<Peer, u64>,
    /// Latest observation instant. It only moves forward. See `retention`.
    activity: BTreeMap<PeerCandidate, Instant>,
    /// Oldest activity first. Eviction reads a bounded prefix.
    activity_order: BTreeSet<(Instant, PeerCandidate)>,
    /// Exclusive lower bound of the next record scan. `None` starts at the oldest entry.
    activity_cursor: Option<(Instant, PeerCandidate)>,
    /// When a shared address was first learned. A repeat ingest does not move it.
    shared_learned: BTreeMap<PeerCandidate, Instant>,
    /// Oldest learned instant first.
    shared_order: BTreeSet<(Instant, PeerCandidate)>,
    /// Exclusive lower bound of the next shared-candidate scan.
    shared_cursor: Option<(Instant, PeerCandidate)>,
    /// Hashes each socket claims, so dropping one socket does not scan every hash.
    claim_index: BTreeMap<Peer, BTreeSet<HeaderHash>>,
    /// Advances when a lifecycle write, a ledger-candidate replacement, a share ingest that adds
    /// candidates, or an intersection-not-found mark changes what selection reads.
    generation: u64,
}

impl PeerPerformance {
    pub(super) fn bump_generation(&mut self) {
        self.generation = self.generation.saturating_add(1);
    }

    pub fn generation(&self) -> u64 {
        self.generation
    }

    pub fn new() -> Self {
        Self::default()
    }

    /// Bootstrap candidate pools and the admin mix (typically once at node start).
    ///
    /// All four sources are [`PeerCandidate`] sets. Host/SRV names stay in the pool and are
    /// resolved again each time they are selected (DNS can change).
    pub fn with_sources(
        static_peers: BTreeSet<PeerCandidate>,
        snapshot_candidates: BTreeSet<PeerCandidate>,
        ledger_candidates: BTreeSet<PeerCandidate>,
        peer_mix: PeerMix,
    ) -> Self {
        Self { static_peers, snapshot_candidates, ledger_candidates, peer_mix, ..Self::default() }
    }

    /// Use `resolutions` for selection, source, and retention.
    ///
    /// The caller keeps the writer. The node path binds the handle the resolve effect writes.
    pub(crate) fn bind_resolutions(&mut self, resolutions: PeerResolutions) {
        self.resolutions = Some(resolutions);
    }

    /// Candidate that owns observations of `peer`.
    ///
    /// A connection-scoped event reads that bearer's direction. An event with no connection id
    /// is inbound when a live bearer of this socket is inbound.
    pub(super) fn attribute_peer(&self, peer: Peer, conn_id: Option<ConnectionId>) -> PeerCandidate {
        let inbound = match conn_id.and_then(|id| self.connections.get(&id)) {
            Some(live) => live.record.direction == ConnectionDirection::Inbound,
            None => self
                .connections
                .values()
                .any(|live| live.record.peer == peer && live.record.direction == ConnectionDirection::Inbound),
        };
        if inbound {
            // NOTE: an inbound socket may also be looked up in the resolution map in the future, in case the remote socket uses the listen port.
            // NOTE: direction wins over dial_sources so that the owner of a DNS name or ledger pool registration cannot steal observations by adding some socket address.
            return PeerCandidate::Socket(peer);
        }
        self.dial_sources.get(&peer).cloned().unwrap_or(PeerCandidate::Socket(peer))
    }

    /// Attribute a caller key. A socket is translated; a name is already the candidate.
    pub(super) fn observation_candidate(&self, peer: &PeerCandidate) -> PeerCandidate {
        match peer.as_peer() {
            Some(socket) => self.attribute_peer(socket, None),
            None => peer.clone(),
        }
    }

    /// Socket a candidate is using, for callers that still name a connection by address.
    pub(super) fn socket_of(&self, candidate: &PeerCandidate) -> Option<Peer> {
        if let Some(peer) = candidate.as_peer() {
            return Some(peer);
        }
        self.connections.values().find_map(|live| {
            (self.attribute_peer(live.record.peer, Some(live.record.conn_id)) == *candidate).then_some(live.record.peer)
        })
    }

    /// Drop the dial entry once no outbound bearer to `peer` remains.
    pub(super) fn forget_dial_if_idle(&mut self, peer: Peer) {
        let outbound_live = self
            .connections
            .values()
            .any(|live| live.record.peer == peer && live.record.direction == ConnectionDirection::Outbound);
        if !outbound_live {
            self.dial_sources.remove(&peer);
        }
    }
}
