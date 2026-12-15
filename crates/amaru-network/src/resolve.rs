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

//! System [`Resolver`](amaru_ouroboros::Resolver) for [`PeerCandidate`].
//!
//! What each candidate resolves to, and in what order, is defined on
//! [`Resolver`](amaru_ouroboros::Resolver). This client loads the system DNS
//! configuration. A host name is a hickory A and AAAA lookup, run together,
//! bounded by 3 seconds. Either family is enough. `NXDOMAIN` and an empty
//! answer fall back to a blocking `getaddrinfo` behind the resolver's
//! semaphores. A timeout or a server failure does not. A name the global
//! resolver answers, including a public address for a VPN-internal name, is
//! not checked with `getaddrinfo`. SRV lookup uses the hickory client and
//! returns every usable target. Each target hostname uses that same
//! `getaddrinfo` admission. Duplicate addresses are dropped. The ordered list
//! is what a dial walks later. The first address is the one dialled until
//! then. Probe uses the same list.
//!
//! A missing or unreadable config fails construction. Lookup failures stay
//! per-candidate: the list is empty and the reason is returned. The caller
//! logs that reason once. A target that fails inside a successful SRV lookup
//! is not a failure of the candidate.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    net::{IpAddr, SocketAddr, ToSocketAddrs},
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};

use amaru_kernel::{DnsName, Peer, PeerCandidate};
use amaru_observability::warn;
use amaru_ouroboros::{HOST_LOOKUP_TTL, LookupClass, LookupResult, NON_SRV_PRIORITY, Resolver, ResolverAdmit};
use amaru_pure_stage::BoxFuture;
use hickory_resolver::{
    TokioResolver,
    config::LookupIpStrategy,
    lookup::Lookup,
    proto::rr::{RData, Record, RecordType},
};

#[path = "host_gate.rs"]
mod host_gate;

/// System DNS configuration could not be loaded (`/etc/resolv.conf` or the Windows registry).
#[derive(Debug)]
pub struct ResolverInitError {
    message: String,
}

impl fmt::Display for ResolverInitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "failed to load system DNS configuration: {}", self.message)
    }
}

impl std::error::Error for ResolverInitError {}

/// DNS client used by the node and by `amaru peer probe`.
///
/// Host lookup asks hickory first. `getaddrinfo` is the fallback for a name
/// the server says is missing, behind eight shared slots and two slots kept
/// for static and local-root names. Rebuilding this client drops only
/// hickory's cache. SRV lookup uses the same hickory client.
pub struct SystemResolver {
    dns: Arc<Mutex<TokioResolver>>,
    hosts: host_gate::HostGate<host_gate::StdClock>,
}

impl SystemResolver {
    /// Load the system DNS configuration.
    ///
    /// The Tokio node does this at start, before opening stores, so a missing
    /// or unreadable resolver config aborts instead of starving later dials.
    pub fn from_system() -> Result<Self, ResolverInitError> {
        let dns = Arc::new(Mutex::new(load_resolver()?));
        let hosts = host_gate::HostGate::new(
            host_gate::StdClock,
            host_gate::LOOKUP_DEADLINE,
            HOST_LOOKUP_TTL,
            host_gate::GENERAL_SLOTS,
            host_gate::RESERVED_SLOTS,
            Arc::new(blocking_lookup),
        );
        Ok(Self { dns, hosts })
    }
}

fn load_resolver() -> Result<TokioResolver, ResolverInitError> {
    let mut builder =
        TokioResolver::builder_tokio().map_err(|error| ResolverInitError { message: error.to_string() })?;
    // AAAA and A run together. An answer from either family is enough.
    builder.options_mut().ip_strategy = LookupIpStrategy::Ipv6AndIpv4;
    builder.build().map_err(|error| ResolverInitError { message: error.to_string() })
}

impl Resolver for SystemResolver {
    fn resolve(&self, candidate: &PeerCandidate) -> BoxFuture<'static, LookupResult> {
        self.resolve_for(candidate, ResolverAdmit::General)
    }

    fn resolve_for(&self, candidate: &PeerCandidate, admit: ResolverAdmit) -> BoxFuture<'static, LookupResult> {
        let candidate = candidate.clone();
        let dns = self.dns.lock().unwrap_or_else(|err| err.into_inner()).clone();
        let hosts = self.hosts.clone();
        Box::pin(async move { lookup(&dns, &hosts, &candidate, admit).await })
    }

    fn rebuild(&self) -> BoxFuture<'static, bool> {
        let slot = Arc::clone(&self.dns);
        Box::pin(async move {
            let loaded = tokio::task::spawn_blocking(load_resolver).await;
            match loaded {
                Ok(Ok(dns)) => {
                    *slot.lock().unwrap_or_else(|err| err.into_inner()) = dns;
                    true
                }
                _ => false,
            }
        })
    }
}

#[derive(Clone)]
enum HostLookup {
    Found(Vec<Peer>),
    Failed { candidate: String, reason: String },
}

async fn lookup<C: host_gate::MonoClock>(
    dns: &TokioResolver,
    hosts: &host_gate::HostGate<C>,
    candidate: &PeerCandidate,
    admit: ResolverAdmit,
) -> LookupResult {
    match candidate {
        PeerCandidate::Socket(peer) => LookupResult::addresses(vec![(NON_SRV_PRIORITY, *peer)]),
        PeerCandidate::Host { host, port } => resolve_hostname(dns, hosts, host.as_str(), *port, admit).await,
        PeerCandidate::Srv { name } => resolve_srv(dns, hosts, name, admit).await,
    }
}

fn host_result(lookup: HostLookup) -> LookupResult {
    match lookup {
        HostLookup::Found(peers) => {
            LookupResult::addresses(peers.into_iter().map(|peer| (NON_SRV_PRIORITY, peer)).collect())
                .with_ttl(HOST_LOOKUP_TTL)
        }
        HostLookup::Failed { candidate, reason } if reason == host_gate::TIMEOUT_REASON => {
            LookupResult::failed(candidate, reason)
        }
        HostLookup::Failed { candidate, reason } => LookupResult::failed(candidate, reason).with_ttl(HOST_LOOKUP_TTL),
    }
}

enum NameQuery {
    Answer {
        addrs: Vec<SocketAddr>,
        ttl: Duration,
        record_ttls: Vec<Duration>,
    },
    /// The name is absent or has no address records. Fall back to `getaddrinfo`.
    Missing {
        class: LookupClass,
    },
    /// Timeout or a server failure. Do not fall back.
    Failed {
        reason: String,
    },
}

async fn resolve_hostname<C: host_gate::MonoClock>(
    dns: &TokioResolver,
    hosts: &host_gate::HostGate<C>,
    host: &str,
    port: u16,
    admit: ResolverAdmit,
) -> LookupResult {
    let started = Instant::now();
    let query = query_hickory(dns, host, port).await;
    let fallback = match &query {
        NameQuery::Missing { .. } => {
            let left = hosts.budget().saturating_sub(started.elapsed());
            if left.is_zero() { None } else { Some(hosts.resolve_within(host, port, admit, left).await) }
        }
        NameQuery::Answer { .. } | NameQuery::Failed { .. } => None,
    };
    decide(host, port, query, fallback)
}

/// One family's lookup. A server failure is not an empty answer.
enum FamilyAnswer {
    Records { addrs: Vec<SocketAddr>, ttl: Duration, record_ttls: Vec<Duration> },
    NxDomain,
    NoData,
    Failed(String),
    TimedOut,
}

fn family_from_lookup(result: Result<Lookup, hickory_resolver::net::NetError>, port: u16) -> FamilyAnswer {
    let lookup = match result {
        Ok(lookup) => lookup,
        Err(error) if error.is_nx_domain() => return FamilyAnswer::NxDomain,
        Err(error) if error.is_no_records_found() => return FamilyAnswer::NoData,
        Err(error) => return FamilyAnswer::Failed(error.to_string()),
    };
    let mut addrs = Vec::new();
    let mut record_ttls = Vec::new();
    for record in lookup.answers() {
        if let Some(ip) = record.data.ip_addr() {
            addrs.push(SocketAddr::new(ip, port));
            record_ttls.push(Duration::from_secs(u64::from(record.ttl)));
        }
    }
    if addrs.is_empty() {
        return FamilyAnswer::NoData;
    }
    let ttl = lookup.valid_until().saturating_duration_since(Instant::now());
    FamilyAnswer::Records { addrs, ttl, record_ttls }
}

/// Addresses from either family are enough. A timeout or a server failure, with nothing
/// usable from the other family, is a failure. Only two empty answers fall back.
fn combine_families(v6: FamilyAnswer, v4: FamilyAnswer) -> NameQuery {
    let mut addrs = Vec::new();
    let mut record_ttls = Vec::new();
    let mut ttl = None;
    for family in [&v6, &v4] {
        if let FamilyAnswer::Records { addrs: found, ttl: family_ttl, record_ttls: ttls } = family {
            addrs.extend(found.iter().copied());
            record_ttls.extend(ttls.iter().copied());
            ttl = Some(ttl.map_or(*family_ttl, |kept: Duration| kept.min(*family_ttl)));
        }
    }
    if let Some(ttl) = ttl
        && !addrs.is_empty()
    {
        return NameQuery::Answer { addrs, ttl, record_ttls };
    }
    for family in [&v6, &v4] {
        match family {
            FamilyAnswer::Failed(reason) => return NameQuery::Failed { reason: reason.clone() },
            FamilyAnswer::TimedOut => {
                return NameQuery::Failed { reason: host_gate::TIMEOUT_REASON.to_string() };
            }
            FamilyAnswer::Records { .. } | FamilyAnswer::NxDomain | FamilyAnswer::NoData => {}
        }
    }
    let class = if matches!(v6, FamilyAnswer::NoData) || matches!(v4, FamilyAnswer::NoData) {
        LookupClass::NoData
    } else {
        LookupClass::NxDomain
    };
    NameQuery::Missing { class }
}

enum FamilyQuery {
    V6(FamilyAnswer),
    V4(FamilyAnswer),
}

/// A and AAAA run together. A family that has already answered is kept when the other
/// one is still waiting at the deadline.
async fn query_hickory(dns: &TokioResolver, host: &str, port: u16) -> NameQuery {
    let host = host.to_string();
    let v6_dns = dns.clone();
    let v4_dns = dns.clone();
    let v6_host = host.clone();
    let mut tasks = tokio::task::JoinSet::new();
    tasks.spawn(
        async move { FamilyQuery::V6(family_from_lookup(v6_dns.lookup(v6_host, RecordType::AAAA).await, port)) },
    );
    tasks.spawn(async move { FamilyQuery::V4(family_from_lookup(v4_dns.lookup(host, RecordType::A).await, port)) });
    let deadline = tokio::time::Instant::now() + host_gate::LOOKUP_DEADLINE;
    let mut v6 = FamilyAnswer::TimedOut;
    let mut v4 = FamilyAnswer::TimedOut;
    let mut finished = 0;
    while finished < 2 {
        let left = deadline.saturating_duration_since(tokio::time::Instant::now());
        if left.is_zero() {
            break;
        }
        match tokio::time::timeout(left, tasks.join_next()).await {
            Ok(Some(Ok(FamilyQuery::V6(answer)))) => {
                v6 = answer;
                finished += 1;
            }
            Ok(Some(Ok(FamilyQuery::V4(answer)))) => {
                v4 = answer;
                finished += 1;
            }
            Ok(Some(Err(_))) => {
                finished += 1;
            }
            Ok(None) | Err(_) => break,
        }
    }
    // `join_next` stops at the deadline. A family that already finished is still in the
    // set; aborting without taking it would report that answer as a timeout.
    while let Some(joined) = tasks.try_join_next() {
        match joined {
            Ok(FamilyQuery::V6(answer)) => v6 = answer,
            Ok(FamilyQuery::V4(answer)) => v4 = answer,
            Err(_) => {}
        }
    }
    tasks.abort_all();
    combine_families(v6, v4)
}

fn decide(host: &str, port: u16, query: NameQuery, fallback: Option<HostLookup>) -> LookupResult {
    let candidate = format!("{host}:{port}");
    match query {
        NameQuery::Answer { addrs, ttl, record_ttls } => answer_result(&candidate, addrs, ttl, record_ttls),
        NameQuery::Missing { class } => match fallback {
            Some(lookup) => {
                // A failed fallback did not confirm an empty NOERROR. Keeping NoData would
                // clear addresses the previous lookup stored.
                let fallback_failed = matches!(lookup, HostLookup::Failed { .. });
                let result = host_result(lookup);
                if result.alternatives.is_empty() {
                    let reason =
                        result.failure.map(|failure| failure.reason).unwrap_or_else(|| "no viable address".to_string());
                    let class =
                        if fallback_failed && class == LookupClass::NoData { LookupClass::Other } else { class };
                    LookupResult::failed(candidate, reason).with_class(class)
                } else {
                    result
                }
            }
            None => {
                let class = if class == LookupClass::NoData { LookupClass::Other } else { class };
                LookupResult::failed(candidate, host_gate::TIMEOUT_REASON).with_class(class)
            }
        },
        NameQuery::Failed { reason } => LookupResult::failed(candidate, reason),
    }
}

fn answer_result(candidate: &str, addrs: Vec<SocketAddr>, ttl: Duration, record_ttls: Vec<Duration>) -> LookupResult {
    let peers = interleave_families(viable_peers(addrs));
    if peers.is_empty() {
        LookupResult::failed(candidate, "no viable address").with_ttl(ttl).with_record_ttls(record_ttls)
    } else {
        LookupResult::addresses(peers.into_iter().map(|peer| (NON_SRV_PRIORITY, peer)).collect())
            .with_ttl(ttl)
            .with_record_ttls(record_ttls)
    }
}

fn blocking_lookup(host: &str, port: u16) -> HostLookup {
    let candidate = format!("{host}:{port}");
    match (host, port).to_socket_addrs() {
        Ok(addrs) => {
            let peers = interleave_families(viable_peers(addrs));
            if peers.is_empty() {
                HostLookup::Failed { candidate, reason: "no viable address".to_string() }
            } else {
                HostLookup::Found(peers)
            }
        }
        Err(error) => HostLookup::Failed { candidate, reason: error.to_string() },
    }
}

/// RFC 2782 SRV fields used for ordered resolution (no weighted sampling).
#[derive(Clone, Debug, PartialEq, Eq)]
struct SrvChoice {
    priority: u16,
    port: u16,
    target: String,
    ttl: Duration,
}

impl SrvChoice {
    fn is_usable(&self) -> bool {
        self.port != 0 && self.target != "." && !self.target.is_empty()
    }
}

fn srv_choice(record: &Record) -> Option<SrvChoice> {
    let RData::SRV(srv) = &record.data else {
        return None;
    };
    if srv.port == 0 || srv.target.is_root() {
        return None;
    }
    let target = srv.target.to_string();
    let target = target.trim_end_matches('.').to_string();
    let choice =
        SrvChoice { priority: srv.priority, port: srv.port, target, ttl: Duration::from_secs(u64::from(record.ttl)) };
    choice.is_usable().then_some(choice)
}

fn ordered_usable_srv(records: impl IntoIterator<Item = SrvChoice>) -> Vec<SrvChoice> {
    let mut records: Vec<_> = records.into_iter().filter(SrvChoice::is_usable).collect();
    records.sort_by_key(|r| r.priority);
    records
}

/// An empty `NOERROR` carries an SOA. A `NOERROR` whose records are not SRV does not.
fn authoritative_empty_srv(error: &hickory_resolver::net::NetError) -> bool {
    let hickory_resolver::net::NetError::Dns(hickory_resolver::net::DnsError::NoRecordsFound(records)) = error else {
        return false;
    };
    records.response_code == hickory_resolver::proto::op::ResponseCode::NoError && records.soa.is_some()
}

/// Look up CIP-0155 SRV records for `name`.
///
/// The query name is the one specified on [`Resolver`](amaru_ouroboros::Resolver).
/// Every usable target that resolves to a peer is returned, in that priority
/// order, with duplicate addresses dropped.
async fn resolve_srv<C: host_gate::MonoClock>(
    dns: &TokioResolver,
    hosts: &host_gate::HostGate<C>,
    name: &DnsName,
    admit: ResolverAdmit,
) -> LookupResult {
    let query = cardano_srv_name(name);
    let lookup = match dns.srv_lookup(query.as_str()).await {
        Ok(lookup) => lookup,
        Err(error) if error.is_nx_domain() => {
            return LookupResult::failed(query, error.to_string()).with_class(LookupClass::NxDomain);
        }
        Err(error) if error.is_no_records_found() => {
            // Hickory reports NoRecordsFound both for an empty NOERROR and for NOERROR whose
            // answer section has a different type. Only an SOA marks the empty one. The other
            // must not clear stored addresses.
            let class = if authoritative_empty_srv(&error) { LookupClass::NoData } else { LookupClass::Other };
            return LookupResult::failed(query, error.to_string()).with_class(class);
        }
        Err(error) => return LookupResult::failed(query, error.to_string()),
    };
    let answered = lookup.answers().len();
    let records = ordered_usable_srv(lookup.answers().iter().filter_map(srv_choice));
    if records.is_empty() {
        // An empty answer is a missing name. Records we cannot use are not that:
        // the previous addresses stay.
        let class = if answered == 0 { LookupClass::NoData } else { LookupClass::Other };
        return LookupResult::failed(query, "no viable SRV address").with_class(class);
    }
    let record_ttls = records.iter().map(|record| record.ttl).collect();
    let mut groups: BTreeMap<u16, Vec<Peer>> = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for record in &records {
        for peer in resolve_host_peers(hosts, &record.target, record.port, admit).await {
            if seen.insert(peer) {
                groups.entry(record.priority).or_default().push(peer);
            }
        }
    }
    let peers: Vec<(u16, Peer)> = groups
        .into_iter()
        .flat_map(|(priority, peers)| interleave_families(peers).into_iter().map(move |peer| (priority, peer)))
        .collect();
    if peers.is_empty() {
        LookupResult::failed(query, "no viable SRV address")
    } else {
        LookupResult::addresses(peers).with_record_ttls(record_ttls)
    }
}

/// A literal address skips `getaddrinfo`. A hostname uses the same admission as a host candidate.
async fn resolve_host_peers<C: host_gate::MonoClock>(
    hosts: &host_gate::HostGate<C>,
    host: &str,
    port: u16,
    admit: ResolverAdmit,
) -> Vec<Peer> {
    if let Ok(ip) = host.parse::<IpAddr>() {
        return viable_peers(std::iter::once(SocketAddr::new(ip, port)));
    }
    let budget = hosts.budget();
    match hosts.resolve_within(host, port, admit, budget).await {
        HostLookup::Found(peers) => peers,
        HostLookup::Failed { candidate, reason } => {
            warn!(protocols::peer_selection::peer::RESOLVE_FAILED, candidate = candidate.as_str(), reason = reason);
            Vec::new()
        }
    }
}

/// CIP-0155 query name from [`Resolver`](amaru_ouroboros::Resolver).
fn cardano_srv_name(name: &DnsName) -> String {
    const PREFIX: &str = "_cardano._tcp.";
    let name = name.as_str();
    if name.len() >= PREFIX.len() && name[..PREFIX.len()].eq_ignore_ascii_case(PREFIX) {
        name.to_string()
    } else {
        format!("{PREFIX}{name}")
    }
}

#[cfg(test)]
fn first_viable_peer(addrs: impl IntoIterator<Item = SocketAddr>) -> Option<Peer> {
    viable_peers(addrs).into_iter().next()
}

fn viable_peers(addrs: impl IntoIterator<Item = SocketAddr>) -> Vec<Peer> {
    let mut peers = Vec::new();
    for addr in addrs {
        match Peer::try_from(addr) {
            Ok(peer) => peers.push(peer),
            Err(reason) => {
                warn!(
                    protocols::peer_selection::peer::ADDRESS_REJECTED,
                    address = addr.to_string(),
                    reason = reason.to_string()
                );
            }
        }
    }
    peers
}

/// IPv6, then IPv4, then IPv6, keeping the order inside each family.
fn interleave_families(peers: Vec<Peer>) -> Vec<Peer> {
    let mut v6 = Vec::new();
    let mut v4 = Vec::new();
    for peer in peers {
        if peer.ip().is_ipv6() { v6.push(peer) } else { v4.push(peer) }
    }
    let mut out = Vec::with_capacity(v6.len() + v4.len());
    let mut v6 = v6.into_iter();
    let mut v4 = v4.into_iter();
    loop {
        match (v6.next(), v4.next()) {
            (Some(left), Some(right)) => {
                out.push(left);
                out.push(right);
            }
            (Some(left), None) => {
                out.push(left);
                out.extend(v6);
                break;
            }
            (None, Some(right)) => {
                out.push(right);
                out.extend(v4);
                break;
            }
            (None, None) => break,
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use std::{
        future::Future,
        net::{Ipv4Addr, Ipv6Addr, SocketAddr},
        str::FromStr,
        task::{Context, Poll, Waker},
    };

    use super::*;

    fn family_v4(addr: &str) -> FamilyAnswer {
        FamilyAnswer::Records {
            addrs: vec![addr.parse().unwrap()],
            ttl: Duration::from_secs(30),
            record_ttls: vec![Duration::from_secs(30)],
        }
    }

    #[test]
    fn an_address_is_kept_when_the_other_family_times_out() {
        let query = combine_families(FamilyAnswer::TimedOut, family_v4("1.2.3.4:3001"));
        assert!(matches!(query, NameQuery::Answer { addrs, .. } if addrs.len() == 1));
    }

    #[test]
    fn a_server_failure_does_not_fall_back_when_the_other_family_is_empty() {
        let query = combine_families(FamilyAnswer::NoData, FamilyAnswer::Failed("servfail".to_string()));
        assert!(matches!(query, NameQuery::Failed { reason } if reason == "servfail"));
    }

    #[test]
    fn two_empty_families_fall_back() {
        let query = combine_families(FamilyAnswer::NxDomain, FamilyAnswer::NoData);
        assert!(matches!(query, NameQuery::Missing { class: LookupClass::NoData }));
    }

    fn v4(octet: u8, port: u16) -> SocketAddr {
        SocketAddr::from((Ipv4Addr::new(10, 0, 0, octet), port))
    }

    fn ready<T>(future: impl Future<Output = T>) -> T {
        let mut future = std::pin::pin!(future);
        match future.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
            Poll::Ready(value) => value,
            Poll::Pending => panic!("socket resolution must not wait"),
        }
    }

    #[test]
    fn first_viable_peer_skips_rejected_then_takes_first_ok() {
        let mapped = SocketAddr::from((Ipv6Addr::from_str("::ffff:127.0.0.1").unwrap(), 3001));
        let ok = v4(1, 3001);
        let later = v4(2, 3001);
        assert_eq!(first_viable_peer([mapped, ok, later]), Some(Peer::try_from(ok).unwrap()));
    }

    #[test]
    fn families_alternate_starting_with_ipv6() {
        let v4a = Peer::try_from(v4(1, 3001)).unwrap();
        let v4b = Peer::try_from(v4(2, 3001)).unwrap();
        let v6a = Peer::try_from(SocketAddr::from((Ipv6Addr::from_str("2001:db8::1").unwrap(), 3001))).unwrap();
        let v6b = Peer::try_from(SocketAddr::from((Ipv6Addr::from_str("2001:db8::2").unwrap(), 3001))).unwrap();
        assert_eq!(interleave_families(vec![v4a, v4b, v6a, v6b]), vec![v6a, v4a, v6b, v4b]);
    }

    #[test]
    fn a_host_answer_keeps_every_address() {
        let v4a = v4(1, 3001);
        let v6 = SocketAddr::from((Ipv6Addr::from_str("2001:db8::1").unwrap(), 3001));
        let result = answer_result("relay.example:3001", vec![v4a, v6], HOST_LOOKUP_TTL, Vec::new());
        assert_eq!(
            result.alternatives,
            vec![(NON_SRV_PRIORITY, Peer::try_from(v6).unwrap()), (NON_SRV_PRIORITY, Peer::try_from(v4a).unwrap()),]
        );
    }

    #[test]
    fn first_viable_peer_none_when_all_rejected() {
        let mapped = SocketAddr::from((Ipv6Addr::from_str("::ffff:10.0.0.1").unwrap(), 3001));
        assert_eq!(first_viable_peer([mapped]), None);
    }

    #[test]
    fn from_system_returns_socket_candidates_unchanged() {
        let resolver = SystemResolver::from_system().expect("test hosts have a system DNS resolver");
        let _again = SystemResolver::from_system().expect("a second resolver loads the system config on its own");
        let peer = Peer::try_from(v4(1, 3001)).unwrap();
        assert_eq!(
            ready(resolver.resolve(&PeerCandidate::socket(peer))),
            LookupResult::addresses(vec![(NON_SRV_PRIORITY, peer)])
        );
    }

    #[test]
    fn srv_query_adds_the_cardano_prefix() {
        let name = DnsName::new("example.com").unwrap();
        assert_eq!(cardano_srv_name(&name), "_cardano._tcp.example.com");
    }

    #[test]
    fn srv_query_keeps_a_name_that_already_has_the_prefix() {
        let prefixed = DnsName::new("_cardano._tcp.example.com").unwrap();
        assert_eq!(cardano_srv_name(&prefixed), "_cardano._tcp.example.com");
        let upper = DnsName::new("_CARDANO._TCP.example.com").unwrap();
        assert_eq!(cardano_srv_name(&upper), "_CARDANO._TCP.example.com");
    }

    #[test]
    fn srv_records_are_tried_in_priority_order_skipping_unavailable() {
        let records = ordered_usable_srv([
            SrvChoice { priority: 10, port: 3001, target: "b.example".into(), ttl: std::time::Duration::ZERO },
            SrvChoice { priority: 0, port: 3001, target: "a.example".into(), ttl: std::time::Duration::ZERO },
            SrvChoice { priority: 0, port: 0, target: "skip-port.example".into(), ttl: std::time::Duration::ZERO },
            SrvChoice { priority: 5, port: 3001, target: ".".into(), ttl: std::time::Duration::ZERO },
            SrvChoice { priority: 1, port: 3001, target: String::new(), ttl: std::time::Duration::ZERO },
        ]);
        assert_eq!(records.iter().map(|r| r.target.as_str()).collect::<Vec<_>>(), vec!["a.example", "b.example"]);
    }

    #[test]
    fn a_hickory_answer_keeps_its_ttl_and_skips_getaddrinfo() {
        let addr = SocketAddr::from((Ipv4Addr::new(203, 0, 113, 5), 3001));
        let ttl = std::time::Duration::from_secs(30);
        let result = decide(
            "relay.example",
            3001,
            NameQuery::Answer { addrs: vec![addr], ttl, record_ttls: vec![ttl] },
            Some(HostLookup::Found(vec![Peer::try_from(v4(9, 3001)).unwrap()])),
        );
        assert_eq!(result.alternatives, vec![(NON_SRV_PRIORITY, Peer::try_from(addr).unwrap())]);
        assert_eq!(result.ttl, Some(ttl));
        assert_eq!(result.record_ttls, vec![ttl]);
        assert!(result.failure.is_none());
    }

    #[test]
    fn a_missing_name_uses_the_getaddrinfo_answer() {
        let peer = Peer::try_from(v4(8, 3001)).unwrap();
        let result = decide(
            "missing.example",
            3001,
            NameQuery::Missing { class: LookupClass::NxDomain },
            Some(HostLookup::Found(vec![peer])),
        );
        assert_eq!(result.alternatives, vec![(NON_SRV_PRIORITY, peer)]);
        assert_eq!(result.ttl, Some(HOST_LOOKUP_TTL));
        assert!(result.record_ttls.is_empty());
    }

    #[test]
    fn a_missing_name_whose_fallback_fails_keeps_the_dns_class() {
        let result = decide(
            "missing.example",
            3001,
            NameQuery::Missing { class: LookupClass::NxDomain },
            Some(HostLookup::Failed {
                candidate: "missing.example:3001".into(),
                reason: "name or service not known".into(),
            }),
        );
        assert!(result.alternatives.is_empty());
        assert_eq!(result.failure.as_ref().map(|failure| failure.class), Some(LookupClass::NxDomain));
    }

    #[test]
    fn an_empty_answer_whose_fallback_fails_does_not_clear_addresses() {
        let timed_out = decide(
            "missing.example",
            3001,
            NameQuery::Missing { class: LookupClass::NoData },
            Some(HostLookup::Failed {
                candidate: "missing.example:3001".into(),
                reason: host_gate::TIMEOUT_REASON.into(),
            }),
        );
        assert_eq!(timed_out.failure.as_ref().map(|failure| failure.class), Some(LookupClass::Other));

        let no_time = decide("missing.example", 3001, NameQuery::Missing { class: LookupClass::NoData }, None);
        assert_eq!(no_time.failure.as_ref().map(|failure| failure.class), Some(LookupClass::Other));
    }

    #[test]
    fn an_srv_answer_of_another_type_is_not_an_empty_name() {
        use hickory_resolver::{
            net::{DnsError, NetError, NoRecords},
            proto::{
                op::{Query, ResponseCode},
                rr::{Name, RecordType},
            },
        };

        let query = Query::query(Name::root(), RecordType::SRV);
        let records = NoRecords::new(query, ResponseCode::NoError);
        let error = NetError::Dns(DnsError::NoRecordsFound(records));
        assert!(!authoritative_empty_srv(&error));
    }

    #[test]
    fn a_hickory_timeout_does_not_use_getaddrinfo() {
        let result = decide(
            "slow.example",
            3001,
            NameQuery::Failed { reason: host_gate::TIMEOUT_REASON.to_string() },
            Some(HostLookup::Found(vec![Peer::try_from(v4(8, 3001)).unwrap()])),
        );
        assert!(result.alternatives.is_empty());
        assert_eq!(result.failure.as_ref().unwrap().reason, host_gate::TIMEOUT_REASON);
        assert!(result.ttl.is_none());
    }

    #[test]
    fn a_server_failure_does_not_use_getaddrinfo() {
        let result = decide(
            "broken.example",
            3001,
            NameQuery::Failed { reason: "no connections available".to_string() },
            Some(HostLookup::Found(vec![Peer::try_from(v4(8, 3001)).unwrap()])),
        );
        assert_eq!(result.failure.as_ref().unwrap().reason, "no connections available");
        assert!(result.ttl.is_none());
    }

    #[tokio::test]
    async fn rebuilding_reloads_the_system_resolver() {
        let resolver = SystemResolver::from_system().expect("test hosts have a system DNS resolver");
        assert!(resolver.rebuild().await);
    }
}
