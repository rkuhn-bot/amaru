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

//! Name resolution for a [`PeerCandidate`], injected like [`crate::ConnectionProvider`].

#[cfg(any(test, feature = "test-utils"))]
use std::collections::BTreeMap;
use std::{pin::Pin, sync::Arc, time::Duration};

use amaru_kernel::{Peer, PeerCandidate};

/// Which semaphore slots a host lookup may take.
///
/// [`ResolverAdmit::General`] is the shared pool. [`ResolverAdmit::Reserved`] may
/// also take the slots kept for static and local-root names when that pool is full.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResolverAdmit {
    General,
    Reserved,
}

/// Priority of an address that did not come from an SRV record.
///
/// Socket and host results use this. SRV results use the record's priority.
/// Lower values are preferred, matching RFC 2782.
pub const NON_SRV_PRIORITY: u16 = 0;

/// Why a lookup produced no dialable address.
///
/// [`LookupClass::NxDomain`] and [`LookupClass::Other`] keep the previous
/// addresses. [`LookupClass::NoData`] is an empty `NOERROR` and clears them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum LookupClass {
    NxDomain,
    NoData,
    Other,
}

/// Why a lookup produced no dialable address.
///
/// `candidate` is the string recorded on `RESOLVE_FAILED`. A host lookup uses
/// `host:port`. An SRV lookup uses the CIP-0155 query name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LookupFailure {
    pub candidate: String,
    pub reason: String,
    pub class: LookupClass,
}

/// One name lookup.
///
/// `alternatives` is ordered with lower priority first. An empty vector means
/// there is no dialable address. `failure` is the reason when the resolver has
/// one. A non-empty list leaves `failure` empty: a target that failed inside a
/// successful SRV lookup is not a failure of the candidate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LookupResult {
    pub alternatives: Vec<(u16, Peer)>,
    pub failure: Option<LookupFailure>,
    /// How long the caller may treat this answer as current.
    ///
    /// `None` when the lookup was not cached and did not carry a record
    /// lifetime. A `getaddrinfo` answer uses [`HOST_LOOKUP_TTL`]. A hickory
    /// answer uses the lookup's `valid_until`.
    pub ttl: Option<Duration>,
    /// TTL of each address record, when the lookup had records.
    ///
    /// Empty for sockets and for `getaddrinfo`. A later re-resolution decides
    /// how these combine. Hickory's `valid_until` is the sooner of the two
    /// families and is what [`Self::ttl`] reports.
    pub record_ttls: Vec<Duration>,
}

/// Fixed validity of a host lookup. `getaddrinfo` does not return a record TTL.
pub const HOST_LOOKUP_TTL: Duration = Duration::from_secs(60);

impl LookupResult {
    pub fn addresses(alternatives: Vec<(u16, Peer)>) -> Self {
        Self { alternatives, failure: None, ttl: None, record_ttls: Vec::new() }
    }

    pub fn failed(candidate: impl Into<String>, reason: impl Into<String>) -> Self {
        Self {
            alternatives: Vec::new(),
            failure: Some(LookupFailure {
                candidate: candidate.into(),
                reason: reason.into(),
                class: LookupClass::Other,
            }),
            ttl: None,
            record_ttls: Vec::new(),
        }
    }

    pub fn with_class(mut self, class: LookupClass) -> Self {
        if let Some(failure) = self.failure.as_mut() {
            failure.class = class;
        }
        self
    }

    pub fn with_ttl(mut self, ttl: Duration) -> Self {
        self.ttl = Some(ttl);
        self
    }

    pub fn with_record_ttls(mut self, record_ttls: Vec<Duration>) -> Self {
        self.record_ttls = record_ttls;
        self
    }
}

/// Resolves a [`PeerCandidate`] to ordered dial alternatives.
///
/// - [`PeerCandidate::Socket`] yields [`NON_SRV_PRIORITY`] and that socket, with no lookup.
/// - [`PeerCandidate::Host`] is an A/AAAA lookup of the hostname at the candidate's port.
///   Each address uses [`NON_SRV_PRIORITY`].
/// - [`PeerCandidate::Srv`] is a CIP-0155 SRV lookup. The query is
///   `_cardano._tcp.<name>`, unless `name` already begins with that prefix
///   compared case-insensitively, in which case the name is queried as written.
///   Usable records are ordered by RFC 2782 priority (lower first), without
///   weighted sampling. Each item uses the record's priority and port.
pub trait Resolver: Send + Sync + 'static {
    fn resolve(&self, candidate: &PeerCandidate) -> BoxFuture<'static, LookupResult>;

    /// Resolve `candidate`, taking slots according to `admit`.
    ///
    /// The default ignores `admit` and calls [`Self::resolve`]. A resolver that
    /// limits concurrent host lookups overrides this.
    fn resolve_for(&self, candidate: &PeerCandidate, admit: ResolverAdmit) -> BoxFuture<'static, LookupResult> {
        let _ = admit;
        self.resolve(candidate)
    }

    /// Reload the system resolver configuration.
    ///
    /// `true` means the new configuration is in use. `false` means the previous
    /// one was kept. The default does nothing and returns `true`, so a
    /// simulation resolver does not read the operating system.
    fn rebuild(&self) -> BoxFuture<'static, bool> {
        Box::pin(async { true })
    }
}

/// This type alias makes the signature above easier to write.
pub(crate) type BoxFuture<'a, T> = Pin<Box<dyn Future<Output = T> + Send + 'a>>;

/// [`Resolver`] installed in a stage graph's resource map.
pub type ResolverResource = Arc<dyn Resolver>;

/// Deterministic [`Resolver`] whose answers are fixed at construction.
///
/// A [`PeerCandidate::Socket`] yields itself and ignores the map. Any other
/// candidate returns the stored alternatives in the stored order. An absent
/// name has no addresses and a failure reason. The map is not reordered: the
/// caller decides which address is first.
#[cfg(any(test, feature = "test-utils"))]
#[derive(Clone, Debug, Default)]
pub struct FakeResolver {
    alternatives: BTreeMap<PeerCandidate, Vec<(u16, Peer)>>,
}

#[cfg(any(test, feature = "test-utils"))]
impl FakeResolver {
    /// `alternatives` is returned as stored for non-socket candidates.
    pub fn new(alternatives: BTreeMap<PeerCandidate, Vec<(u16, Peer)>>) -> Self {
        Self { alternatives }
    }
}

#[cfg(any(test, feature = "test-utils"))]
impl Resolver for FakeResolver {
    fn resolve(&self, candidate: &PeerCandidate) -> BoxFuture<'static, LookupResult> {
        let result = match candidate {
            PeerCandidate::Socket(peer) => LookupResult::addresses(vec![(NON_SRV_PRIORITY, *peer)]),
            PeerCandidate::Host { .. } | PeerCandidate::Srv { .. } => match self.alternatives.get(candidate).cloned() {
                Some(alternatives) => LookupResult::addresses(alternatives),
                None => LookupResult::failed(candidate.to_string(), "no viable address"),
            },
        };
        Box::pin(std::future::ready(result))
    }
}

#[cfg(test)]
mod tests {
    use std::{
        collections::BTreeMap,
        task::{Context, Poll, Waker},
    };

    use amaru_kernel::DnsName;

    use super::*;

    fn peer(addr: &str) -> Peer {
        addr.parse().unwrap_or_else(|e| panic!("test peer {addr:?} must be a literal IP:port: {e}"))
    }

    fn host(name: &str) -> PeerCandidate {
        PeerCandidate::host(DnsName::new(name).unwrap(), 3001)
    }

    fn ready<T>(future: impl Future<Output = T>) -> T {
        let mut future = std::pin::pin!(future);
        match future.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
            Poll::Ready(value) => value,
            Poll::Pending => panic!("fake resolver must answer immediately"),
        }
    }

    #[test]
    fn returns_stored_alternatives_in_the_stored_order() {
        let first = peer("10.0.0.2:3001");
        let second = peer("10.0.0.1:3001");
        let candidate = host("relay.example");
        let resolver = FakeResolver::new(BTreeMap::from([(candidate.clone(), vec![(10, first), (1, second)])]));

        let result = ready(resolver.resolve(&candidate));
        assert_eq!(result.alternatives, vec![(10, first), (1, second)]);
        assert!(result.failure.is_none());
    }

    #[test]
    fn unknown_name_returns_no_addresses() {
        let resolver = FakeResolver::default();

        let result = ready(resolver.resolve(&host("missing.example")));
        assert!(result.alternatives.is_empty());
        let failure = result.failure.expect("an absent name has a reason");
        assert_eq!(failure.candidate, "missing.example:3001");
        assert_eq!(failure.reason, "no viable address");
    }

    #[test]
    fn socket_yields_itself_even_when_the_map_says_otherwise() {
        let socket = peer("10.0.0.1:3001");
        let other = peer("10.0.0.2:3001");
        let candidate = PeerCandidate::socket(socket);
        let resolver = FakeResolver::new(BTreeMap::from([(candidate.clone(), vec![(4, other)])]));

        let result = ready(resolver.resolve(&candidate));
        assert_eq!(result.alternatives, vec![(NON_SRV_PRIORITY, socket)]);
        assert!(result.failure.is_none());
    }
}
