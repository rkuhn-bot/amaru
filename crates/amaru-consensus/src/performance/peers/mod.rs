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
use amaru_ouroboros::{ConnectionId, PeerResolutions};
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

/// Socket stored in a performance row.
///
/// Rows are [`PeerCandidate::Socket`] values, which order as [`Peer`].
pub(super) fn row_peer(key: &PeerCandidate) -> Peer {
    key.as_peer().unwrap_or_else(|| unreachable!("performance row is a socket"))
}

/// Peer performance map (availability + scores + source pools). Owned by the performance worker.
#[derive(Debug, Default)]
pub struct PeerPerformance {
    /// header tree link edges
    parents: BTreeMap<HeaderHash, ParentInfo>,
    /// announcements and deliveries by peer, per hash
    direct: BTreeMap<HeaderHash, BTreeMap<PeerCandidate, ClaimMeta>>,
    /// announcements by peer, with EWMA scores and tip claims
    peers: BTreeMap<PeerCandidate, PeerState>,
    /// Admin mix formula (floors, weights, per-source malus half-lives).
    peer_mix: PeerMix,
    static_peers: BTreeSet<PeerCandidate>,
    shared_peers: BTreeSet<PeerCandidate>,
    snapshot_candidates: BTreeSet<PeerCandidate>,
    ledger_candidates: BTreeSet<PeerCandidate>,
    /// Latest successful resolutions. Scoring, source, and retention read this.
    ///
    /// `None` in a unit test that never binds a table. The node worker holds the same
    /// read handle the resolve effect writes.
    resolutions: Option<PeerResolutions>,
    /// Established bearers. Absent after close.
    connections: BTreeMap<ConnectionId, connections::LiveConnection>,
    /// Only the latest close for each peer is kept; an earlier close is replaced.
    last_close: BTreeMap<PeerCandidate, connections::CloseRecord>,
    /// Latest outbound dial that failed before handshake.
    last_connect_failure: BTreeMap<PeerCandidate, amaru_ouroboros::ObservedAt>,
    /// Latest share-reply ingest, including a repeat that added nothing.
    last_shared_at: BTreeMap<PeerCandidate, amaru_ouroboros::ObservedAt>,
    /// Share requests this node has answered. One bounded row per peer.
    share_requests: BTreeMap<PeerCandidate, connections::ShareRequests>,
    /// Latest intersection-not-found mark per peer. Dropped when that bearer is gone.
    uninteresting: BTreeMap<PeerCandidate, connections::UninterestingRecord>,
    /// Inbound idle closes. Kept after the bearer is gone so selection can hold the next dial.
    idle_closes: BTreeMap<PeerCandidate, u64>,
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
    /// Hashes each peer claims, so dropping one peer does not scan every hash.
    claim_index: BTreeMap<PeerCandidate, BTreeSet<HeaderHash>>,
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

    /// Use `resolutions` for name scoring, source, and retention.
    ///
    /// The caller keeps the writer. The node path binds the handle the resolve effect writes.
    pub(crate) fn bind_resolutions(&mut self, resolutions: PeerResolutions) {
        self.resolutions = Some(resolutions);
    }

    /// First address of the latest successful resolution, in stored order.
    ///
    /// That head is the address a dial uses. A name is scored from the best
    /// address in the same list. Priorities are not re-sorted here.
    pub(super) fn latest_resolved_peer(&self, candidate: &PeerCandidate) -> Option<Peer> {
        self.resolutions.as_ref()?.alternatives(candidate).first().map(|(_, peer)| *peer)
    }

    /// Names whose latest successful resolution lists `peer`.
    pub(super) fn names_resolving_to(&self, peer: &Peer) -> BTreeSet<PeerCandidate> {
        self.resolutions.as_ref().map(|resolutions| resolutions.names_of(peer)).unwrap_or_default()
    }
}
