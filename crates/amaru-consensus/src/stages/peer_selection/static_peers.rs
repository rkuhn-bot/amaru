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

//! Configured peers, outside the dynamic mix and the upstream cap.
//!
//! Each `--peer` address is dialled until an outbound bearer exists, or an inbound bearer has
//! negotiated full duplex. A one-way inbound keeps its socket and still gets an outbound dial.
//! The current address of a hostname is the resolutions table, read through
//! [`QueryAlternativesEffect`](crate::performance::QueryAlternativesEffect). This stage does not
//! keep its own copy. A live dial is still recorded in [`PeerSelection`]'s `bound` map.

use amaru_kernel::{Peer, PeerCandidate};
use amaru_ouroboros::{ConnectionId, NON_SRV_PRIORITY};
use amaru_protocols::{connection::MiniProtocolUse, manager::ManagerMessage};
use amaru_pure_stage::{Effects, Instant};

use super::{OutboundIntent, PeerSelection, PeerSelectionMsg};
use crate::{
    effects::ResolvePeerCandidate,
    performance::{PeerSource, QueryAlternativesEffect, QueryCandidateNamesEffect},
};

/// Socket when the alternatives read is the trivial socket case.
///
/// A hostname that resolved to one priority-0 address is not this case: the
/// candidate is the name, not that socket.
pub(super) fn literal_resolution(candidate: &PeerCandidate, alternatives: &[(u16, Peer)]) -> Option<Peer> {
    let [(priority, peer)] = alternatives else {
        return None;
    };
    (*priority == NON_SRV_PRIORITY && candidate == &PeerCandidate::from(*peer)).then_some(*peer)
}

/// What one configured peer still needs this round.
pub(super) enum StaticStep {
    Wait,
    Resolve,
    Promote { peer: Peer, conn_id: ConnectionId },
    Dial { peer: Peer },
}

/// Facts [`static_step`] needs. Demotion deadlines are applied by the caller when promoting.
pub(super) struct StaticLook {
    pub needs_resolution: bool,
    pub pending_or_backoff: bool,
    /// The unresolved name is already in `dial_holdoff`.
    pub held: bool,
    pub suppressed: bool,
    pub outbound_dialing: bool,
    pub outbound_connected: Option<(ConnectionId, MiniProtocolUse)>,
    pub inbound: Option<(ConnectionId, bool, MiniProtocolUse)>,
    pub peer: Option<Peer>,
}

pub(super) fn static_step(look: &StaticLook) -> StaticStep {
    let Some(peer) = look.peer else {
        if look.needs_resolution && !look.pending_or_backoff && !look.held {
            return StaticStep::Resolve;
        }
        return StaticStep::Wait;
    };
    if look.outbound_dialing {
        return StaticStep::Wait;
    }
    if let Some((conn_id, wanted)) = look.outbound_connected {
        if wanted != MiniProtocolUse::Diffusion {
            return StaticStep::Promote { peer, conn_id };
        }
        // The outbound already covers the peer. A second duplex inbound is still raised, and
        // this arm does not dial.
        if let Some((conn_id, true, wanted)) = look.inbound
            && wanted != MiniProtocolUse::Diffusion
        {
            return StaticStep::Promote { peer, conn_id };
        }
        return StaticStep::Wait;
    }
    if let Some((conn_id, true, wanted)) = look.inbound {
        if wanted != MiniProtocolUse::Diffusion {
            return StaticStep::Promote { peer, conn_id };
        }
        return StaticStep::Wait;
    }
    if look.suppressed {
        return StaticStep::Wait;
    }
    StaticStep::Dial { peer }
}

impl PeerSelection {
    async fn alternatives(&self, candidate: &PeerCandidate, eff: &Effects<PeerSelectionMsg>) -> Vec<(u16, Peer)> {
        eff.external(QueryAlternativesEffect::new(candidate.clone())).await.alternatives
    }

    /// Whether `candidate` is a name rather than a literal socket.
    ///
    /// The alternatives effect answers this. A socket is `(NON_SRV_PRIORITY, that socket)`
    /// and does not consult the table. A name is never that pair.
    pub(super) async fn resolves_by_name(&self, candidate: &PeerCandidate, eff: &Effects<PeerSelectionMsg>) -> bool {
        literal_resolution(candidate, &self.alternatives(candidate, eff).await).is_none()
    }

    pub(super) async fn is_static_peer(&self, peer: &Peer, eff: &Effects<PeerSelectionMsg>) -> bool {
        if self.static_candidates.contains(&PeerCandidate::from(*peer)) {
            return true;
        }
        if self.bound.iter().any(|(candidate, bound)| bound == peer && self.static_candidates.contains(candidate)) {
            return true;
        }
        // The table lists every address of a name. Only the dial head is the
        // configured socket; a later alternative stays an ordinary peer.
        let names = eff.external(QueryCandidateNamesEffect::new(*peer)).await;
        for name in names.candidates {
            if !self.static_candidates.contains(&name) {
                continue;
            }
            let alternatives = self.alternatives(&name, eff).await;
            if alternatives.first().is_some_and(|(_, head)| head == peer) {
                return true;
            }
        }
        false
    }

    /// Previous live socket of a configured hostname, when it must be dropped.
    ///
    /// The resolutions table already holds the new address when this runs, so the
    /// previous address is the live binding. Only this name is unbound. The socket
    /// stays when the operator listed it, or when another static name still resolves
    /// to it. A literal socket candidate has no previous name.
    pub(super) async fn replace_static_resolution(
        &mut self,
        candidate: &PeerCandidate,
        peer: Peer,
        eff: &Effects<PeerSelectionMsg>,
    ) -> Option<Peer> {
        if !self.resolves_by_name(candidate, eff).await {
            return None;
        }
        let previous = self.bound.get(candidate).copied().filter(|bound| *bound != peer)?;
        // `peer` is only the first address. A later address that this answer still
        // lists is the connection we already have, so the name stays there.
        if self.alternatives(candidate, eff).await.iter().any(|(_, addr)| *addr == previous) {
            return None;
        }
        self.bound.remove(candidate);
        if self.is_static_peer(&previous, eff).await {
            return None;
        }
        Some(previous)
    }

    /// Whether `peer` is already the connection opened for `candidate`.
    fn address_covers(&self, candidate: &PeerCandidate, peer: Peer) -> bool {
        let named = self.bound.get(candidate).copied() == Some(peer);
        match self.outbound_peers.get(&peer) {
            Some(OutboundIntent::Dialing { candidate: dialled, .. }) if dialled == candidate => true,
            Some(OutboundIntent::Connected(bearer)) if &bearer.candidate == candidate => true,
            Some(OutboundIntent::Dialing { .. } | OutboundIntent::Connected(_)) | None => named,
        }
    }

    /// An address of this answer that already carries the name.
    pub(super) async fn listed_cover(
        &self,
        candidate: &PeerCandidate,
        eff: &Effects<PeerSelectionMsg>,
    ) -> Option<Peer> {
        self.alternatives(candidate, eff)
            .await
            .into_iter()
            .map(|(_, peer)| peer)
            .find(|peer| self.address_covers(candidate, *peer))
    }

    /// A configured hostname no longer resolves to this socket.
    ///
    /// An in-flight dial with no socket yet is cancelled. A socket the dialer already
    /// opened, and a live bearer, are lowered to [`MiniProtocolUse::None`] and left in
    /// place, so the cold path disconnects them once the connection reports that use.
    /// The name binding is dropped either way.
    pub(super) async fn retire_replaced_static(&mut self, peer: Peer, eff: &Effects<PeerSelectionMsg>) {
        self.dial_holdoff.remove(&PeerCandidate::from(peer));
        self.unbind_peer(&peer);
        let inbound = self.inbound_peers.remove(&peer);
        let outbound = self.outbound_peers.remove(&peer);
        eff.send(&self.manager, ManagerMessage::ForgetStatic(peer)).await;
        let now = eff.clock().await;
        if let Some(mut bearer) = inbound {
            lower_to_none(&mut bearer, now);
            eff.send(
                &self.manager,
                ManagerMessage::SetLocalUse { peer, conn_id: bearer.id, local_use: MiniProtocolUse::None },
            )
            .await;
            self.inbound_peers.insert(peer, bearer);
        }
        match outbound {
            Some(OutboundIntent::Dialing { id, conn: None, .. }) => {
                // The connect can still be in flight. Cancel does not free that address yet.
                self.defer_claim_release(id, now);
                eff.send(&self.dialer, amaru_protocols::dialer::DialerMsg::Cancel(peer)).await;
            }
            Some(OutboundIntent::Dialing { id, since, candidate, conn: Some(conn_id) }) => {
                // The dialer has handed this socket over, so Cancel does not stop it.
                // Leave it dialling until the handshake is in the view. A Connected bearer
                // the view does not list yet is removed as already gone, and the handshake
                // then comes back at Diffusion.
                eff.send(
                    &self.manager,
                    ManagerMessage::SetLocalUse { peer, conn_id, local_use: MiniProtocolUse::None },
                )
                .await;
                self.outbound_peers.insert(peer, OutboundIntent::Dialing { id, since, candidate, conn: Some(conn_id) });
            }
            Some(OutboundIntent::Connected(mut bearer)) => {
                lower_to_none(&mut bearer, now);
                eff.send(
                    &self.manager,
                    ManagerMessage::SetLocalUse { peer, conn_id: bearer.id, local_use: MiniProtocolUse::None },
                )
                .await;
                self.outbound_peers.insert(peer, OutboundIntent::Connected(bearer));
            }
            None => {}
        }
        // A duplex inbound with wanted None is otherwise eligible for promotion, which
        // would undo this close. The hold lasts until the bearer is dropped.
        let kept = self.inbound_peers.contains_key(&peer)
            || matches!(
                self.outbound_peers.get(&peer),
                Some(OutboundIntent::Connected(_)) | Some(OutboundIntent::Dialing { conn: Some(_), .. })
            );
        if kept {
            self.demoted_until.insert(peer, now + super::RETIRED_SOCKET_HOLD);
        } else {
            self.demoted_until.remove(&peer);
        }
    }

    /// Dial or promote every configured peer that is not already covered.
    ///
    /// Promotions run before dials so a live duplex inbound is raised even when the send budget
    /// is then spent on new dials.
    pub(super) async fn ensure_static_peers(
        &mut self,
        now: Instant,
        eff: &Effects<PeerSelectionMsg>,
        budget: &mut super::SendBudget,
    ) {
        let failures = self.failure_deadlines(eff).await;
        let candidates: Vec<PeerCandidate> = self.static_candidates.iter().cloned().collect();
        let mut dials = Vec::new();
        for candidate in candidates {
            let alternatives = self.alternatives(&candidate, eff).await;
            // A later address covers this name when the name is bound to it, or that dial
            // was opened for the name. Another peer's dial of the same socket does not.
            let named = self.bound.get(&candidate).copied();
            let covered =
                alternatives.iter().map(|(_, peer)| *peer).find(|peer| self.address_covers(&candidate, *peer));
            let peer = covered.or_else(|| alternatives.first().map(|(_, peer)| *peer)).or(named);
            let outbound = peer.and_then(|peer| self.outbound_peers.get(&peer));
            let (outbound_dialing, outbound_connected) = match outbound {
                Some(OutboundIntent::Dialing { .. }) => (true, None),
                Some(OutboundIntent::Connected(bearer)) => (false, Some((bearer.id, bearer.wanted))),
                None => (false, None),
            };
            let inbound = peer.and_then(|peer| {
                self.inbound_peers.get(&peer).map(|bearer| (bearer.id, bearer.full_duplex, bearer.wanted))
            });
            let suppressed = match peer {
                Some(peer) => self.suppress_until(peer, now, eff).await.is_some(),
                None => false,
            };
            let step = static_step(&StaticLook {
                needs_resolution: literal_resolution(&candidate, &alternatives).is_none(),
                pending_or_backoff: self.pending_resolve.contains(&candidate)
                    || failures.get(&candidate).is_some_and(|until| *until > now),
                held: self.dial_holdoff.get(&candidate).is_some_and(|until| *until > now),
                suppressed,
                outbound_dialing,
                outbound_connected,
                inbound,
                peer,
            });
            match step {
                StaticStep::Wait => {}
                StaticStep::Resolve => {
                    if self.static_monitored.contains(&candidate) {
                        continue;
                    }
                    if self.pending_resolve.insert(candidate.clone()) {
                        eff.detach(
                            ResolvePeerCandidate::new(candidate, PeerSource::Static),
                            PeerSelectionMsg::Resolved,
                        )
                        .await;
                    }
                }
                StaticStep::Promote { peer, conn_id } => {
                    self.promote_to_diffusion(peer, conn_id, now, eff, budget).await;
                }
                StaticStep::Dial { peer } => dials.push((candidate, peer)),
            }
        }
        for (candidate, peer) in dials {
            if self.outbound_peers.contains_key(&peer) {
                continue;
            }
            if !self.start_dial(candidate, PeerSource::Static, peer, now, eff, budget).await {
                break;
            }
        }
    }

    /// Tell the manager this socket is a configured peer, so a later inbound stays durable.
    pub(super) async fn remember_static(&self, peer: Peer, eff: &Effects<PeerSelectionMsg>) {
        eff.send(&self.manager, ManagerMessage::RememberStatic(peer)).await;
    }
}

fn lower_to_none(bearer: &mut super::DesiredBearer, now: Instant) {
    bearer.set_wanted(MiniProtocolUse::None);
    bearer.local_use_sent_at = Some(now);
}
