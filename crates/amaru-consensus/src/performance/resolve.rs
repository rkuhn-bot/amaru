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

//! Name resolution and the socket↔name mapping.
//!
//! [`ResolvePeerCandidate`] reads [`ResolverResource`], records the full
//! alternative list, and returns the first address. Dialling still uses that
//! one [`Peer`]. The writer is stored under [`ResolutionsWriterResource`],
//! which only this module can name, so no other effect can update the
//! installed table. A missing resolver, writer, or reader fails the effect.
//! A successful lookup emits `RESOLVED` once. An empty lookup emits
//! `RESOLVE_FAILED` once when the resolver returned a reason. Both events
//! stay on `protocols::peer_selection::peer`.
//!
//! Reads are [`QueryAlternativesEffect`], [`QueryCandidateNamesEffect`], and
//! [`QueryResolveFailuresEffect`]. The retry deadline is written by
//! [`NoteResolveFailureEffect`] and dropped by [`RetainResolveFailuresEffect`].
//! Those effects are synchronous: simulated duration stays zero, so the
//! deadline is the stage clock the caller passes in. A socket candidate is
//! its own alternative and does not consult the table.

use std::{
    collections::{BTreeMap, BTreeSet},
    time::Duration,
};

use amaru_kernel::{Peer, PeerCandidate};
use amaru_observability::{info, warn};
use amaru_ouroboros::{
    LookupClass, LookupResult, NON_SRV_PRIORITY, PeerResolutions, ResolutionTime, ResolutionsWriter, ResolverAdmit,
    ResolverResource,
};
use amaru_pure_stage::{BoxFuture, DurationDist, ExternalEffectAPI, Instant, Resources, SendData};

use super::PeerSource;

/// Writer half of the installed mapping. Not nameable outside this module.
struct ResolutionsWriterResource {
    writer: ResolutionsWriter,
}

/// Install the mapping the performance worker already reads, or a fresh table
/// when that worker does not share one.
///
/// The reader is [`PeerResolutions`]. The writer is private to this module.
/// A worker started with its pools shares one table, and a later call leaves
/// that table in place. A worker built from an existing map, or no worker at
/// all, gets a private table, and a later call replaces both halves.
pub fn install_peer_resolutions(resources: &Resources) {
    let claim = {
        let Ok(performance) = resources.get::<crate::performance::ResourcePerformance>() else {
            install_private_resolutions(resources);
            return;
        };
        performance.claim_resolutions()
    };
    match claim {
        crate::performance::ResolutionsClaim::Shared { writer, reader } => {
            resources.put::<PeerResolutions>(reader);
            resources.put(ResolutionsWriterResource { writer });
        }
        #[cfg(test)]
        crate::performance::ResolutionsClaim::Private => install_private_resolutions(resources),
        crate::performance::ResolutionsClaim::Installed => {}
    }
}

fn install_private_resolutions(resources: &Resources) {
    let (writer, reader) = PeerResolutions::new();
    resources.put::<PeerResolutions>(reader);
    resources.put(ResolutionsWriterResource { writer });
}

/// Ordered alternatives copied out for one candidate.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct AlternativesSnapshot {
    pub candidate: PeerCandidate,
    pub alternatives: Vec<(u16, Peer)>,
}

/// Candidates that currently resolve to one peer.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CandidateNamesSnapshot {
    pub peer: Peer,
    pub candidates: BTreeSet<PeerCandidate>,
}

/// Result of resolving a selected candidate to at most one [`Peer`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ResolvePeerCandidateResult {
    pub candidate: PeerCandidate,
    pub origin: PeerSource,
    pub peer: Option<Peer>,
    pub failure: Option<LookupClass>,
    pub recheck_after: Option<Duration>,
}

/// Resolve a [`PeerCandidate`] that is not already a [`PeerCandidate::Socket`].
///
/// The airlock is acked immediately via [`amaru_pure_stage::Effects::detach`]; the mapped
/// [`ResolvePeerCandidateResult`] is later enqueued on the calling stage. The full alternative
/// list is recorded before that result is returned. An empty `NOERROR` clears the previous
/// row. Any other failure leaves it. The result is still `peer: None` when there is no
/// address. The resolution event
/// is emitted here, once, before that result is returned.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ResolvePeerCandidate {
    pub candidate: PeerCandidate,
    pub origin: PeerSource,
}

impl ResolvePeerCandidate {
    pub fn new(candidate: PeerCandidate, origin: PeerSource) -> Self {
        Self { candidate, origin }
    }
}

impl ExternalEffectAPI for ResolvePeerCandidate {
    type Response = ResolvePeerCandidateResult;
    const SIMULATED_DURATION: DurationDist =
        DurationDist::UntilResolved.ignore(crate::effect_timings::effects__resolve__ResolvePeerCandidate);

    fn run(self: Box<Self>, resources: Resources) -> BoxFuture<'static, Box<dyn SendData>> {
        self.wrap(|this| async move {
            let lookup = lookup(&resources, &this.candidate, this.origin).await;
            let peer = lookup.alternatives.first().map(|(_, peer)| *peer);
            if let Some(peer) = peer {
                info!(
                    protocols::peer_selection::peer::RESOLVED,
                    candidate = this.candidate.to_string(),
                    origin = this.origin.as_str(),
                    peer,
                );
            } else if let Some(failure) = lookup.failure.as_ref() {
                warn!(
                    protocols::peer_selection::peer::RESOLVE_FAILED,
                    candidate = failure.candidate.as_str(),
                    reason = failure.reason.as_str(),
                );
            }
            let failure = lookup.failure.as_ref().map(|failure| failure.class);
            if failure == Some(LookupClass::NoData) {
                record(&resources, this.candidate.clone(), Vec::new());
            } else if failure.is_none() {
                record(&resources, this.candidate.clone(), lookup.alternatives.clone());
            }
            let recheck_after = (this.origin == PeerSource::Static).then(|| match failure {
                Some(class) => next_failure_wait(class, previous_wait(&resources, &this.candidate)),
                None => answer_validity(&lookup),
            });
            if this.origin == PeerSource::Static {
                let stored = if failure.is_some() { recheck_after.unwrap_or_default() } else { Duration::ZERO };
                note_wait(&resources, this.candidate.clone(), stored);
            }
            ResolvePeerCandidateResult { candidate: this.candidate, origin: this.origin, peer, failure, recheck_after }
        })
    }
}

/// How long a failed name stays out of selection.
///
/// Static and dynamic names use the same delay. Ledger peer selection in
/// Haskell does not keep a per-name backoff for dynamic names; this is the
/// delay already applied to both. A host lookup that has already failed is
/// answered from the resolver cache for longer than this, so asking again
/// does not call `getaddrinfo` until that cache expires.
pub const RESOLUTION_RETRY_DELAY: Duration = Duration::from_secs(30);

/// Failure deadlines still stored for every candidate, including expired ones.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ResolveFailures {
    pub deadlines: BTreeMap<PeerCandidate, Instant>,
}

/// Synchronous copy of every stored failure deadline.
///
/// Expired deadlines are included. The stage drops them with
/// [`RetainResolveFailuresEffect`]. Until then, an expired deadline still
/// makes a round due. Simulated duration stays zero.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct QueryResolveFailuresEffect;

impl ExternalEffectAPI for QueryResolveFailuresEffect {
    type Response = ResolveFailures;

    fn run(self: Box<Self>, resources: Resources) -> BoxFuture<'static, Box<dyn SendData>> {
        #[expect(clippy::expect_used)]
        let table = resources.get::<PeerResolutions>().expect("QueryResolveFailuresEffect requires PeerResolutions");
        let deadlines = table.failures().into_iter().map(|(candidate, time)| (candidate, instant_of(time))).collect();
        self.wrap_sync(ResolveFailures { deadlines })
    }
}

/// Record that `candidate` failed at `at`.
///
/// The stored deadline is `at` plus [`RESOLUTION_RETRY_DELAY`]. Simulated
/// duration stays zero, so `at` remains the stage clock the caller read.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NoteResolveFailureEffect {
    pub candidate: PeerCandidate,
    pub at: Instant,
}

impl NoteResolveFailureEffect {
    pub fn new(candidate: PeerCandidate, at: Instant) -> Self {
        Self { candidate, at }
    }
}

impl ExternalEffectAPI for NoteResolveFailureEffect {
    type Response = ();

    fn run(self: Box<Self>, resources: Resources) -> BoxFuture<'static, Box<dyn SendData>> {
        #[expect(clippy::expect_used)]
        let installed = resources
            .get::<ResolutionsWriterResource>()
            .expect("NoteResolveFailureEffect requires a ResolutionsWriterResource");
        let until = resolution_time(self.at + RESOLUTION_RETRY_DELAY);
        installed.writer.note_failed(self.candidate.clone(), until);
        self.wrap_sync(())
    }
}

/// Record that `candidate` resolved at `at`.
///
/// A stored failure deadline is left in place. Selection drops it when it
/// expires, through [`RetainResolveFailuresEffect`]. Simulated duration stays
/// zero.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NoteResolveSuccessEffect {
    pub candidate: PeerCandidate,
    pub at: Instant,
}

impl NoteResolveSuccessEffect {
    pub fn new(candidate: PeerCandidate, at: Instant) -> Self {
        Self { candidate, at }
    }
}

impl ExternalEffectAPI for NoteResolveSuccessEffect {
    type Response = ();

    fn run(self: Box<Self>, resources: Resources) -> BoxFuture<'static, Box<dyn SendData>> {
        #[expect(clippy::expect_used)]
        let installed = resources
            .get::<ResolutionsWriterResource>()
            .expect("NoteResolveSuccessEffect requires a ResolutionsWriterResource");
        installed.writer.note_resolved(self.candidate.clone(), resolution_time(self.at));
        self.wrap_sync(())
    }
}

/// Drop failure deadlines that are at or before `now`.
///
/// Simulated duration stays zero.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RetainResolveFailuresEffect {
    pub now: Instant,
}

impl RetainResolveFailuresEffect {
    pub fn new(now: Instant) -> Self {
        Self { now }
    }
}

impl ExternalEffectAPI for RetainResolveFailuresEffect {
    type Response = ();

    fn run(self: Box<Self>, resources: Resources) -> BoxFuture<'static, Box<dyn SendData>> {
        #[expect(clippy::expect_used)]
        let installed = resources
            .get::<ResolutionsWriterResource>()
            .expect("RetainResolveFailuresEffect requires a ResolutionsWriterResource");
        installed.writer.retain_failures(resolution_time(self.now));
        self.wrap_sync(())
    }
}

/// Synchronous read of one candidate's alternatives.
///
/// A socket is `(NON_SRV_PRIORITY, that socket)` and does not consult the
/// table. Simulated duration stays zero: the copy does not advance the clock.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct QueryAlternativesEffect {
    pub candidate: PeerCandidate,
}

impl QueryAlternativesEffect {
    pub fn new(candidate: PeerCandidate) -> Self {
        Self { candidate }
    }
}

impl ExternalEffectAPI for QueryAlternativesEffect {
    type Response = AlternativesSnapshot;

    fn run(self: Box<Self>, resources: Resources) -> BoxFuture<'static, Box<dyn SendData>> {
        let candidate = self.candidate.clone();
        let alternatives = if let Some(peer) = literal_socket(&candidate) {
            vec![(NON_SRV_PRIORITY, peer)]
        } else {
            #[expect(clippy::expect_used)]
            let table = resources.get::<PeerResolutions>().expect("QueryAlternativesEffect requires PeerResolutions");
            table.alternatives(&candidate)
        };
        self.wrap_sync(AlternativesSnapshot { candidate, alternatives })
    }
}

/// Synchronous read of the candidates that resolve to one peer.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct QueryCandidateNamesEffect {
    pub peer: Peer,
}

impl QueryCandidateNamesEffect {
    pub fn new(peer: Peer) -> Self {
        Self { peer }
    }
}

impl ExternalEffectAPI for QueryCandidateNamesEffect {
    type Response = CandidateNamesSnapshot;

    fn run(self: Box<Self>, resources: Resources) -> BoxFuture<'static, Box<dyn SendData>> {
        #[expect(clippy::expect_used)]
        let table = resources.get::<PeerResolutions>().expect("QueryCandidateNamesEffect requires PeerResolutions");
        let candidates = table.names_of(&self.peer);
        self.wrap_sync(CandidateNamesSnapshot { peer: self.peer, candidates })
    }
}

/// Reload the system DNS client.
///
/// `true` means the new client is installed. `false` means the previous one
/// was kept. A graph with no resolver installed returns `true` and does nothing.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RebuildResolverEffect;

impl ExternalEffectAPI for RebuildResolverEffect {
    type Response = bool;

    fn run(self: Box<Self>, resources: Resources) -> BoxFuture<'static, Box<dyn SendData>> {
        let Ok(resolver) = resources.get::<ResolverResource>() else {
            return self.wrap_sync(true);
        };
        let resolver = resolver.clone();
        self.wrap(move |_this| async move { resolver.rebuild().await })
    }
}

async fn lookup(resources: &Resources, candidate: &PeerCandidate, origin: PeerSource) -> LookupResult {
    // Drop the resource-map guard before the lookup. Holding it across the
    // await would serialize every other resource.
    #[expect(clippy::expect_used)]
    let resolver =
        resources.get::<ResolverResource>().expect("ResolvePeerCandidate requires a ResolverResource").clone();
    let admit = if origin == PeerSource::Static { ResolverAdmit::Reserved } else { ResolverAdmit::General };
    resolver.resolve_for(candidate.clone(), admit).await
}

fn resolution_time(at: Instant) -> ResolutionTime {
    let elapsed = at.sim_elapsed();
    let epoch_offset = at.duration_since_global_epoch().saturating_sub(elapsed);
    ResolutionTime::new(elapsed, epoch_offset)
}

fn instant_of(time: ResolutionTime) -> Instant {
    Instant::at_offset(time.elapsed(), time.epoch_offset())
}

fn record(resources: &Resources, candidate: PeerCandidate, alternatives: Vec<(u16, Peer)>) {
    #[expect(clippy::expect_used)]
    let installed = resources
        .get::<ResolutionsWriterResource>()
        .expect("ResolvePeerCandidate requires a ResolutionsWriterResource");
    installed.writer.record(candidate, alternatives);
}

const MIN_RECHECK: Duration = Duration::from_secs(60);
const MAX_RECHECK: Duration = Duration::from_secs(900);

fn clip_recheck(wait: Duration) -> Duration {
    wait.clamp(MIN_RECHECK, MAX_RECHECK)
}

/// How long a static answer stays current.
///
/// The lifetime is the longest record TTL, clipped to one minute and fifteen
/// minutes. A lookup that has no record TTL uses its own lifetime the same way.
fn answer_validity(lookup: &LookupResult) -> Duration {
    let raw = lookup.record_ttls.iter().copied().max().or(lookup.ttl).unwrap_or(MIN_RECHECK);
    clip_recheck(raw)
}

/// Next wait after a static lookup that produced no new addresses.
///
/// `NXDOMAIN` waits fifteen minutes. An empty `NOERROR` waits one minute. Any
/// other error doubles the previous wait and adds five seconds, inside the
/// same bounds. The first such error waits one minute.
fn next_failure_wait(class: LookupClass, previous: Duration) -> Duration {
    match class {
        LookupClass::NxDomain => MAX_RECHECK,
        LookupClass::NoData => MIN_RECHECK,
        LookupClass::Other => clip_recheck(previous.saturating_mul(2) + Duration::from_secs(5)),
    }
}

fn previous_wait(resources: &Resources, candidate: &PeerCandidate) -> Duration {
    resources.get::<PeerResolutions>().ok().and_then(|table| table.previous_wait(candidate)).unwrap_or_default()
}

fn note_wait(resources: &Resources, candidate: PeerCandidate, wait: Duration) {
    let Ok(installed) = resources.get::<ResolutionsWriterResource>() else {
        return;
    };
    installed.writer.note_wait(candidate, wait);
}

fn note_valid_until(resources: &Resources, candidate: PeerCandidate, until: Instant) {
    let Ok(installed) = resources.get::<ResolutionsWriterResource>() else {
        return;
    };
    installed.writer.note_valid_until(candidate, resolution_time(until));
}

/// Store when a static answer should be looked up again.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NoteValidUntilEffect {
    candidate: PeerCandidate,
    until: Instant,
}

impl NoteValidUntilEffect {
    pub fn new(candidate: PeerCandidate, until: Instant) -> Self {
        Self { candidate, until }
    }
}

impl ExternalEffectAPI for NoteValidUntilEffect {
    type Response = ();

    fn run(self: Box<Self>, resources: Resources) -> BoxFuture<'static, Box<dyn SendData>> {
        note_valid_until(&resources, self.candidate.clone(), self.until);
        self.wrap_sync(())
    }
}

/// The socket when `candidate` is already an address.
///
/// Host and SRV names return [`None`]. [`QueryAlternativesEffect`] uses this for
/// its socket short-circuit and does not consult the resolutions table.
pub fn literal_socket(candidate: &PeerCandidate) -> Option<Peer> {
    match candidate {
        PeerCandidate::Socket(peer) => Some(*peer),
        PeerCandidate::Host { .. } | PeerCandidate::Srv { .. } => None,
    }
}

/// Record one resolution into the installed table.
///
/// An empty list clears the row. A failure does not call this.
#[cfg(any(test, feature = "test-utils"))]
pub fn record_resolution(resources: &Resources, candidate: PeerCandidate, alternatives: Vec<(u16, Peer)>) {
    record(resources, candidate, alternatives);
}

/// Store a failure deadline exactly, without adding [`RESOLUTION_RETRY_DELAY`].
#[cfg(any(test, feature = "test-utils"))]
pub fn note_failed_until(resources: &Resources, candidate: PeerCandidate, until: Instant) {
    #[expect(clippy::expect_used)]
    let installed =
        resources.get::<ResolutionsWriterResource>().expect("note_failed_until requires a ResolutionsWriterResource");
    installed.writer.note_failed(candidate, resolution_time(until));
}

#[cfg(test)]
mod tests {
    use std::{
        collections::{BTreeMap, BTreeSet, VecDeque},
        sync::Arc,
        time::Duration,
    };

    use amaru_kernel::{DnsName, Peer, PeerCandidate};
    use amaru_ouroboros::{LookupClass, LookupResult, PeerResolutions, Resolver, ResolverResource};
    use amaru_pure_stage::{
        BoxFuture, Effects, ExternalEffectAPI, Instant, Resources, StageGraph, StageResponse,
        register_data_deserializer, register_effect_deserializer,
        simulation::{Run, SimulationBuilder},
        trace_buffer::TraceEntry,
    };
    use parking_lot::Mutex;

    use super::{
        AlternativesSnapshot, CandidateNamesSnapshot, NoteResolveFailureEffect, NoteResolveSuccessEffect,
        QueryAlternativesEffect, QueryCandidateNamesEffect, QueryResolveFailuresEffect, RESOLUTION_RETRY_DELAY,
        ResolvePeerCandidate, ResolvePeerCandidateResult, RetainResolveFailuresEffect, answer_validity,
        install_peer_resolutions, instant_of, next_failure_wait,
    };
    use crate::performance::PeerSource;

    fn runtime() -> tokio::runtime::Runtime {
        tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap()
    }

    fn host() -> PeerCandidate {
        PeerCandidate::host(DnsName::new("relay.example").unwrap(), 3001)
    }

    #[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
    struct ProbeState {
        candidate: PeerCandidate,
        first: Peer,
        second: Peer,
    }

    fn drive<E>(rt: &tokio::runtime::Runtime, resources: &Resources, effect: E) -> E::Response
    where
        E: ExternalEffectAPI,
    {
        let sent = rt.block_on(ExternalEffectAPI::run(Box::new(effect), resources.clone()));
        *sent.cast::<E::Response>().unwrap()
    }

    struct Scripted {
        answers: Mutex<VecDeque<Vec<(u16, Peer)>>>,
        seen: Mutex<Vec<Vec<(u16, Peer)>>>,
        table: PeerResolutions,
    }

    impl Resolver for Scripted {
        fn resolve(&self, candidate: PeerCandidate) -> BoxFuture<'static, LookupResult> {
            self.seen.lock().push(self.table.alternatives(&candidate));
            let answer = self.answers.lock().pop_front().unwrap_or_default();
            let result = if answer.is_empty() {
                LookupResult::failed(candidate.to_string(), "no viable address")
            } else {
                LookupResult::addresses(answer)
            };
            Box::pin(async move { result })
        }
    }

    #[test]
    fn write_finishes_before_the_effect_returns() {
        let rt = runtime();
        let resources = Resources::default();
        install_peer_resolutions(&resources);
        let table = resources.get::<PeerResolutions>().unwrap().clone();
        let candidate = host();
        let first = Peer::for_test(4001);
        let second = Peer::for_test(4002);
        let scripted = Arc::new(Scripted {
            answers: Mutex::new(VecDeque::from([vec![(10, second), (0, first)]])),
            seen: Mutex::new(Vec::new()),
            table: table.clone(),
        });
        let resolver: ResolverResource = scripted.clone();
        resources.put::<ResolverResource>(resolver);

        let result = drive::<ResolvePeerCandidate>(
            &rt,
            &resources,
            ResolvePeerCandidate::new(candidate.clone(), PeerSource::Static),
        );

        assert_eq!(result.peer, Some(second));
        assert_eq!(scripted.seen.lock().as_slice(), &[Vec::new()]);
        assert_eq!(table.alternatives(&candidate), vec![(10, second), (0, first)]);
        let snapshot =
            drive::<QueryAlternativesEffect>(&rt, &resources, QueryAlternativesEffect::new(candidate.clone()));
        assert_eq!(snapshot, AlternativesSnapshot { candidate, alternatives: vec![(10, second), (0, first)] });
        let names = drive::<QueryCandidateNamesEffect>(&rt, &resources, QueryCandidateNamesEffect::new(first));
        assert_eq!(names, CandidateNamesSnapshot { peer: first, candidates: BTreeSet::from([host()]) });
    }

    #[test]
    fn a_static_failure_waits_then_backs_off() {
        assert_eq!(next_failure_wait(LookupClass::Other, Duration::ZERO), Duration::from_secs(60));
        assert_eq!(next_failure_wait(LookupClass::Other, Duration::from_secs(60)), Duration::from_secs(125));
        assert_eq!(next_failure_wait(LookupClass::Other, Duration::from_secs(125)), Duration::from_secs(255));
        assert_eq!(next_failure_wait(LookupClass::Other, Duration::from_secs(255)), Duration::from_secs(515));
        assert_eq!(next_failure_wait(LookupClass::Other, Duration::from_secs(515)), Duration::from_secs(900));
        assert_eq!(next_failure_wait(LookupClass::NxDomain, Duration::from_secs(60)), Duration::from_secs(900));
        assert_eq!(next_failure_wait(LookupClass::NoData, Duration::from_secs(900)), Duration::from_secs(60));
    }

    #[test]
    fn answer_validity_is_the_longest_record_ttl_inside_the_bounds() {
        let mut lookup = LookupResult::addresses(Vec::new()).with_record_ttls(vec![
            Duration::from_secs(10),
            Duration::from_secs(120),
            Duration::from_secs(2_000),
        ]);
        assert_eq!(answer_validity(&lookup), Duration::from_secs(900));
        lookup.record_ttls = vec![Duration::from_secs(30)];
        assert_eq!(answer_validity(&lookup), Duration::from_secs(60));
        lookup.record_ttls.clear();
        lookup.ttl = Some(Duration::from_secs(180));
        assert_eq!(answer_validity(&lookup), Duration::from_secs(180));
    }

    #[test]
    fn empty_resolution_keeps_the_previous_alternatives() {
        let rt = runtime();
        let resources = Resources::default();
        install_peer_resolutions(&resources);
        let table = resources.get::<PeerResolutions>().unwrap().clone();
        let candidate = host();
        let peer = Peer::for_test(4001);
        let scripted = Arc::new(Scripted {
            answers: Mutex::new(VecDeque::from([vec![(0, peer)], Vec::new()])),
            seen: Mutex::new(Vec::new()),
            table: table.clone(),
        });
        let resolver: ResolverResource = scripted.clone();
        resources.put::<ResolverResource>(resolver);

        let first = drive::<ResolvePeerCandidate>(
            &rt,
            &resources,
            ResolvePeerCandidate::new(candidate.clone(), PeerSource::Ledger),
        );
        let second = drive::<ResolvePeerCandidate>(
            &rt,
            &resources,
            ResolvePeerCandidate::new(candidate.clone(), PeerSource::Ledger),
        );

        assert_eq!(first.peer, Some(peer));
        assert_eq!(second.peer, None);
        assert_eq!(scripted.seen.lock().as_slice(), &[Vec::new(), vec![(0, peer)]]);
        assert_eq!(table.alternatives(&candidate), vec![(0, peer)]);
        assert_eq!(
            drive::<QueryAlternativesEffect>(&rt, &resources, QueryAlternativesEffect::new(candidate.clone())),
            AlternativesSnapshot { candidate, alternatives: vec![(0, peer)] }
        );
    }

    #[test]
    fn socket_candidate_is_its_own_alternative() {
        let rt = runtime();
        let resources = Resources::default();
        install_peer_resolutions(&resources);
        let peer = Peer::for_test(4001);
        let candidate = PeerCandidate::from(peer);

        let snapshot =
            drive::<QueryAlternativesEffect>(&rt, &resources, QueryAlternativesEffect::new(candidate.clone()));

        assert_eq!(snapshot.alternatives, vec![(amaru_ouroboros::NON_SRV_PRIORITY, peer)]);
        assert!(
            drive::<QueryCandidateNamesEffect>(&rt, &resources, QueryCandidateNamesEffect::new(peer))
                .candidates
                .is_empty()
        );
        assert!(resources.get::<PeerResolutions>().unwrap().alternatives(&candidate).is_empty());
    }

    #[test]
    #[should_panic(expected = "ResolvePeerCandidate requires a ResolutionsWriterResource")]
    fn missing_writer_fails_the_resolve_effect() {
        let rt = runtime();
        let resources = Resources::default();
        let candidate = host();
        let peer = Peer::for_test(4001);
        let mut alternatives = BTreeMap::new();
        alternatives.insert(candidate.clone(), vec![(0, peer)]);
        resources.put::<ResolverResource>(Arc::new(amaru_ouroboros::FakeResolver::new(alternatives)));

        drive::<ResolvePeerCandidate>(&rt, &resources, ResolvePeerCandidate::new(candidate, PeerSource::Shared));
    }

    #[test]
    #[should_panic(expected = "QueryAlternativesEffect requires PeerResolutions")]
    fn missing_reader_fails_a_name_query() {
        let rt = runtime();
        let resources = Resources::default();

        drive::<QueryAlternativesEffect>(&rt, &resources, QueryAlternativesEffect::new(host()));
    }

    #[test]
    #[should_panic(expected = "NoteResolveFailureEffect requires a ResolutionsWriterResource")]
    fn missing_writer_fails_the_note_effect() {
        let rt = runtime();
        let resources = Resources::default();
        let at = Instant::at_offset(Duration::ZERO, Duration::ZERO);

        drive::<NoteResolveFailureEffect>(&rt, &resources, NoteResolveFailureEffect::new(host(), at));
    }

    #[test]
    #[should_panic(expected = "QueryResolveFailuresEffect requires PeerResolutions")]
    fn missing_reader_fails_the_failure_query() {
        let rt = runtime();

        drive::<QueryResolveFailuresEffect>(&rt, &Resources::default(), QueryResolveFailuresEffect);
    }

    #[test]
    fn the_worker_reads_the_table_the_resolve_effect_writes() {
        let rt = runtime();
        let resources = Resources::default();
        let performance = crate::performance::Performance::with_peer_sources(
            BTreeSet::new(),
            BTreeSet::new(),
            BTreeSet::new(),
            crate::performance::PeerMix::default(),
            Default::default(),
        );
        let reader = performance.peer_resolutions();
        let _join = performance.install(&resources);
        let candidate = host();
        let peer = Peer::for_test(4001);
        let mut alternatives = BTreeMap::new();
        alternatives.insert(candidate.clone(), vec![(0, peer)]);
        resources.put::<ResolverResource>(Arc::new(amaru_ouroboros::FakeResolver::new(alternatives)));

        let result = drive::<ResolvePeerCandidate>(
            &rt,
            &resources,
            ResolvePeerCandidate::new(candidate.clone(), PeerSource::Ledger),
        );

        assert_eq!(result.peer, Some(peer));
        assert_eq!(reader.alternatives(&candidate), vec![(0, peer)]);
        assert_eq!(resources.get::<PeerResolutions>().unwrap().alternatives(&candidate), vec![(0, peer)]);
        install_peer_resolutions(&resources);
        assert_eq!(reader.alternatives(&candidate), vec![(0, peer)]);
        assert_eq!(resources.get::<PeerResolutions>().unwrap().alternatives(&candidate), vec![(0, peer)]);
    }

    #[test]
    fn the_stage_reads_the_recorded_snapshot_from_the_trace() {
        let _guards = [
            register_effect_deserializer::<ResolvePeerCandidate>().boxed(),
            register_data_deserializer::<ResolvePeerCandidateResult>().boxed(),
            register_effect_deserializer::<QueryAlternativesEffect>().boxed(),
            register_data_deserializer::<AlternativesSnapshot>().boxed(),
            register_effect_deserializer::<QueryCandidateNamesEffect>().boxed(),
            register_data_deserializer::<CandidateNamesSnapshot>().boxed(),
        ];
        let rt = runtime();
        let candidate = host();
        let first = Peer::for_test(4001);
        let second = Peer::for_test(4002);
        let mut network = SimulationBuilder::default()
            .with_trace_buffer(amaru_pure_stage::trace_buffer::TraceBuffer::new_shared(100, 1_000_000))
            .with_epoch_clock();
        install_peer_resolutions(network.resources());
        let mut alternatives = BTreeMap::new();
        alternatives.insert(candidate.clone(), vec![(10, second), (0, first)]);
        network.resources().put::<ResolverResource>(Arc::new(amaru_ouroboros::FakeResolver::new(alternatives)));

        let probe = network.stage("probe", async |state: ProbeState, _: (), eff: Effects<()>| {
            let resolved = eff.external(ResolvePeerCandidate::new(state.candidate.clone(), PeerSource::Static)).await;
            let snapshot = eff.external(QueryAlternativesEffect::new(state.candidate.clone())).await;
            assert_eq!(resolved.peer, Some(state.second));
            assert_eq!(snapshot.alternatives, vec![(10, state.second), (0, state.first)]);
            eff.terminate().await
        });
        let probe = network.wire_up(probe, ProbeState { candidate: candidate.clone(), first, second });
        network.preload(&probe, [()]).unwrap();

        let mut running = network.run(rt.handle());
        running.run(Run::skip_and_resolve()).assert_terminated("probe");

        let entries = running.trace_buffer().lock().hydrate_without_timestamps();
        let mut resolved = None;
        let mut snapshot = None;
        for entry in entries {
            let TraceEntry::Resume { response: StageResponse::ExternalResponse(response), .. } = entry else {
                continue;
            };
            match response.try_cast::<ResolvePeerCandidateResult>() {
                Ok(value) => resolved = Some(*value),
                Err(response) => {
                    if let Ok(value) = response.try_cast::<AlternativesSnapshot>() {
                        snapshot = Some(*value);
                    }
                }
            }
        }
        assert_eq!(resolved.map(|result| result.peer), Some(Some(second)));
        assert_eq!(snapshot, Some(AlternativesSnapshot { candidate, alternatives: vec![(10, second), (0, first)] }));
    }

    #[test]
    fn failure_deadline_keeps_the_stage_clock() {
        let rt = runtime();
        let resources = Resources::default();
        install_peer_resolutions(&resources);
        let candidate = host();
        let at = Instant::at_offset(Duration::from_secs(10), Duration::from_secs(100));
        let until = at + RESOLUTION_RETRY_DELAY;
        drive::<NoteResolveFailureEffect>(&rt, &resources, NoteResolveFailureEffect::new(candidate.clone(), at));

        let stored = drive::<QueryResolveFailuresEffect>(&rt, &resources, QueryResolveFailuresEffect)
            .deadlines
            .get(&candidate)
            .copied();
        let stored = stored.expect("the failure deadline is stored");
        assert_eq!(stored.sim_elapsed(), until.sim_elapsed());
        assert_eq!(stored.duration_since_global_epoch(), until.duration_since_global_epoch());

        drive::<NoteResolveSuccessEffect>(&rt, &resources, NoteResolveSuccessEffect::new(candidate.clone(), at));
        assert_eq!(
            drive::<QueryResolveFailuresEffect>(&rt, &resources, QueryResolveFailuresEffect)
                .deadlines
                .get(&candidate)
                .map(|deadline| deadline.duration_since_global_epoch()),
            Some(until.duration_since_global_epoch())
        );
        assert_eq!(
            resources
                .get::<PeerResolutions>()
                .unwrap()
                .resolved_at(&candidate)
                .map(instant_of)
                .map(|time| { (time.sim_elapsed(), time.duration_since_global_epoch()) }),
            Some((at.sim_elapsed(), at.duration_since_global_epoch()))
        );

        drive::<RetainResolveFailuresEffect>(&rt, &resources, RetainResolveFailuresEffect::new(at));
        assert!(
            drive::<QueryResolveFailuresEffect>(&rt, &resources, QueryResolveFailuresEffect)
                .deadlines
                .contains_key(&candidate)
        );

        drive::<RetainResolveFailuresEffect>(&rt, &resources, RetainResolveFailuresEffect::new(until));
        assert!(drive::<QueryResolveFailuresEffect>(&rt, &resources, QueryResolveFailuresEffect).deadlines.is_empty());
        assert!(resources.get::<PeerResolutions>().unwrap().resolved_at(&candidate).is_some());
    }
}
