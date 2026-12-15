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

//! Socket↔name mapping written by name resolution.
//!
//! The forward row is the resolver's ordered `(priority, address)` list, kept
//! in the order it was returned. The inverse row is the set of candidates that
//! currently list that address. An empty resolution clears that candidate.
//! A lookup failure does not call this with an empty list, so the previous
//! addresses stay.
//!
//! Each candidate also stores when it last resolved and, after a failure, the
//! instant until which selection leaves it alone. Those fields sit beside the
//! address list. A success does not clear a failure, and neither field changes
//! the alternatives. Expired failures are dropped by
//! [`ResolutionsWriter::retain_failures`].
//!
//! [`ResolutionsWriter`] updates one table. The installed writer is held where
//! only the resolve effect can name it. [`PeerResolutions`] is the read side
//! installed in the resource map. Stage transitions do not take that handle;
//! they read through the synchronous query effects, which copy a snapshot into
//! the trace.

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
    time::Duration,
};

use amaru_kernel::{Peer, PeerCandidate};
use parking_lot::Mutex;

/// Simulation instant stored as the two durations the stage clock serializes.
///
/// `elapsed` is time since the simulation epoch. `epoch_offset` is the
/// configured global epoch offset. [`is_after`](Self::is_after) compares
/// `elapsed + epoch_offset`, which is that clock's order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ResolutionTime {
    elapsed: Duration,
    epoch_offset: Duration,
}

impl ResolutionTime {
    pub fn new(elapsed: Duration, epoch_offset: Duration) -> Self {
        Self { elapsed, epoch_offset }
    }

    pub fn elapsed(self) -> Duration {
        self.elapsed
    }

    pub fn epoch_offset(self) -> Duration {
        self.epoch_offset
    }

    fn position(self) -> Duration {
        self.elapsed + self.epoch_offset
    }

    /// Whether this instant is strictly later than `earlier`.
    pub fn is_after(self, earlier: Self) -> bool {
        self.position() > earlier.position()
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct EntryState {
    resolved_at: Option<ResolutionTime>,
    failed_until: Option<ResolutionTime>,
    valid_until: Option<ResolutionTime>,
    previous_wait: Option<Duration>,
}

#[derive(Debug, Default)]
struct Table {
    forward: BTreeMap<PeerCandidate, Vec<(u16, Peer)>>,
    inverse: BTreeMap<Peer, BTreeSet<PeerCandidate>>,
    entries: BTreeMap<PeerCandidate, EntryState>,
}

impl Table {
    fn record(&mut self, candidate: PeerCandidate, alternatives: Vec<(u16, Peer)>) {
        if alternatives.is_empty() {
            self.clear(&candidate);
            return;
        }
        let new_peers: BTreeSet<Peer> = alternatives.iter().map(|(_, peer)| *peer).collect();
        let old_peers: BTreeSet<Peer> = self
            .forward
            .insert(candidate.clone(), alternatives)
            .map(|previous| previous.into_iter().map(|(_, peer)| peer).collect())
            .unwrap_or_default();
        for peer in old_peers.difference(&new_peers) {
            let remove_peer = {
                let Some(names) = self.inverse.get_mut(peer) else {
                    continue;
                };
                names.remove(&candidate);
                names.is_empty()
            };
            if remove_peer {
                self.inverse.remove(peer);
            }
        }
        for peer in new_peers.difference(&old_peers) {
            self.inverse.entry(*peer).or_default().insert(candidate.clone());
        }
    }

    fn clear(&mut self, candidate: &PeerCandidate) {
        let Some(previous) = self.forward.remove(candidate) else {
            return;
        };
        for (_, peer) in previous {
            let remove_peer = {
                let Some(names) = self.inverse.get_mut(&peer) else {
                    continue;
                };
                names.remove(candidate);
                names.is_empty()
            };
            if remove_peer {
                self.inverse.remove(&peer);
            }
        }
    }

    fn note_valid_until(&mut self, candidate: PeerCandidate, until: ResolutionTime) {
        self.entries.entry(candidate).or_default().valid_until = Some(until);
    }

    fn note_wait(&mut self, candidate: PeerCandidate, wait: Duration) {
        self.entries.entry(candidate).or_default().previous_wait = Some(wait);
    }

    fn note_resolved(&mut self, candidate: PeerCandidate, at: ResolutionTime) {
        self.entries.entry(candidate).or_default().resolved_at = Some(at);
    }

    fn note_failed(&mut self, candidate: PeerCandidate, until: ResolutionTime) {
        self.entries.entry(candidate).or_default().failed_until = Some(until);
    }

    fn retain_failures(&mut self, now: ResolutionTime) {
        self.entries.retain(|_, entry| {
            if entry.failed_until.is_some_and(|until| !until.is_after(now)) {
                entry.failed_until = None;
            }
            entry.resolved_at.is_some()
                || entry.failed_until.is_some()
                || entry.valid_until.is_some()
                || entry.previous_wait.is_some()
        });
    }

    fn failures(&self) -> BTreeMap<PeerCandidate, ResolutionTime> {
        self.entries
            .iter()
            .filter_map(|(candidate, entry)| entry.failed_until.map(|until| (candidate.clone(), until)))
            .collect()
    }

    fn resolved_at(&self, candidate: &PeerCandidate) -> Option<ResolutionTime> {
        self.entries.get(candidate).and_then(|entry| entry.resolved_at)
    }

    fn valid_until(&self, candidate: &PeerCandidate) -> Option<ResolutionTime> {
        self.entries.get(candidate).and_then(|entry| entry.valid_until)
    }

    fn previous_wait(&self, candidate: &PeerCandidate) -> Option<Duration> {
        self.entries.get(candidate).and_then(|entry| entry.previous_wait)
    }
}

/// Read side of the socket↔name mapping.
///
/// [`alternatives`](Self::alternatives) and [`names_of`](Self::names_of) copy
/// under the lock and return owned values. Effect code uses them to build a
/// snapshot; a stage transition does not hold this handle.
#[derive(Clone, Debug)]
pub struct PeerResolutions {
    table: Arc<Mutex<Table>>,
}

/// Updates the mapping created with it.
///
/// `record` replaces one candidate's alternatives. An empty list clears that
/// candidate. The installed value is not placed in the resource map under this
/// type.
#[derive(Debug)]
pub struct ResolutionsWriter {
    table: Arc<Mutex<Table>>,
}

impl PeerResolutions {
    /// A fresh table, split into its writer and its reader.
    pub fn new() -> (ResolutionsWriter, Self) {
        let table = Arc::new(Mutex::new(Table::default()));
        (ResolutionsWriter { table: Arc::clone(&table) }, Self { table })
    }

    /// Ordered alternatives from the last successful resolution, or empty.
    pub fn alternatives(&self, candidate: &PeerCandidate) -> Vec<(u16, Peer)> {
        self.table.lock().forward.get(candidate).cloned().unwrap_or_default()
    }

    /// Candidates whose latest successful resolution lists `peer`.
    pub fn names_of(&self, peer: &Peer) -> BTreeSet<PeerCandidate> {
        self.table.lock().inverse.get(peer).cloned().unwrap_or_default()
    }

    /// Failure deadlines still stored, including ones that have already expired.
    ///
    /// An expired deadline stays until [`ResolutionsWriter::retain_failures`].
    /// Until that call, it is still a reason for a selection round to run.
    pub fn failures(&self) -> BTreeMap<PeerCandidate, ResolutionTime> {
        self.table.lock().failures()
    }

    /// When `candidate` last resolved, if a success has been recorded.
    pub fn resolved_at(&self, candidate: &PeerCandidate) -> Option<ResolutionTime> {
        self.table.lock().resolved_at(candidate)
    }

    /// When the stored answer stops being current.
    pub fn valid_until(&self, candidate: &PeerCandidate) -> Option<ResolutionTime> {
        self.table.lock().valid_until(candidate)
    }

    /// Wait applied after the previous failed lookup.
    pub fn previous_wait(&self, candidate: &PeerCandidate) -> Option<Duration> {
        self.table.lock().previous_wait(candidate)
    }
}

impl ResolutionsWriter {
    /// Replace `candidate`'s alternatives and update the inverse.
    ///
    /// An empty `alternatives` removes the row and its inverse entries. A
    /// non-empty list is stored as given: priorities are not re-sorted, and
    /// duplicate addresses are kept. The inverse is the set difference of the
    /// addresses.
    pub fn record(&self, candidate: PeerCandidate, alternatives: Vec<(u16, Peer)>) {
        self.table.lock().record(candidate, alternatives);
    }

    /// Remember how long this answer stays current.
    pub fn note_valid_until(&self, candidate: PeerCandidate, until: ResolutionTime) {
        self.table.lock().note_valid_until(candidate, until);
    }

    /// Remember the wait used after the previous lookup failure.
    pub fn note_wait(&self, candidate: PeerCandidate, wait: Duration) {
        self.table.lock().note_wait(candidate, wait);
    }

    /// Remember that `candidate` resolved at `at`.
    ///
    /// The address list is left as it is. A stored failure deadline is also
    /// left as it is: selection drops that deadline when it expires.
    pub fn note_resolved(&self, candidate: PeerCandidate, at: ResolutionTime) {
        self.table.lock().note_resolved(candidate, at);
    }

    /// Remember that `candidate` stays out of selection until `until`.
    ///
    /// The address list is left as it is, including a previous success.
    pub fn note_failed(&self, candidate: PeerCandidate, until: ResolutionTime) {
        self.table.lock().note_failed(candidate, until);
    }

    /// Drop failure deadlines that are at or before `now`.
    ///
    /// A resolved-at timestamp on the same candidate stays.
    pub fn retain_failures(&self, now: ResolutionTime) {
        self.table.lock().retain_failures(now);
    }
}

#[cfg(test)]
mod tests {
    use std::{collections::BTreeSet, time::Duration};

    use amaru_kernel::{DnsName, Peer, PeerCandidate};

    use super::{PeerResolutions, ResolutionTime, ResolutionsWriter};

    fn host(name: &str, port: u16) -> PeerCandidate {
        PeerCandidate::host(DnsName::new(name).unwrap(), port)
    }

    fn srv(name: &str) -> PeerCandidate {
        PeerCandidate::srv(DnsName::new(name).unwrap())
    }

    fn peers(ports: &[u16]) -> Vec<Peer> {
        ports.iter().copied().map(Peer::for_test).collect()
    }

    fn record(writer: &ResolutionsWriter, candidate: PeerCandidate, ports_in_order: &[(u16, u16)]) {
        let alternatives = ports_in_order.iter().map(|(priority, port)| (*priority, Peer::for_test(*port))).collect();
        writer.record(candidate, alternatives);
    }

    #[test]
    fn replace_diffs_the_inverse_and_keeps_resolver_order() {
        let (writer, reader) = PeerResolutions::new();
        let relay = host("relay.example", 3001);
        let other = srv("pool.example");
        let [first, second, third] = peers(&[4001, 4002, 4003]).try_into().unwrap();

        record(&writer, relay.clone(), &[(2, 4002), (1, 4001)]);
        record(&writer, other.clone(), &[(0, 4002)]);

        assert_eq!(reader.alternatives(&relay), vec![(2, second), (1, first)]);
        assert_eq!(reader.names_of(&first), BTreeSet::from([relay.clone()]));
        assert_eq!(reader.names_of(&second), BTreeSet::from([relay.clone(), other.clone()]));
        assert!(reader.names_of(&third).is_empty());

        record(&writer, relay.clone(), &[(5, 4003)]);

        assert_eq!(reader.alternatives(&relay), vec![(5, third)]);
        assert!(reader.names_of(&first).is_empty());
        assert_eq!(reader.names_of(&second), BTreeSet::from([other.clone()]));
        assert_eq!(reader.names_of(&third), BTreeSet::from([relay.clone()]));

        record(&writer, relay.clone(), &[(1, 4001), (2, 4002)]);
        record(&writer, relay.clone(), &[(9, 4002), (8, 4001)]);
        assert_eq!(reader.alternatives(&relay), vec![(9, second), (8, first)]);
        assert_eq!(reader.names_of(&first), BTreeSet::from([relay.clone()]));
        assert_eq!(reader.names_of(&second), BTreeSet::from([relay.clone(), other]));
        assert!(reader.names_of(&third).is_empty());
    }

    #[test]
    fn empty_resolution_clears_the_previous_alternatives() {
        let (writer, reader) = PeerResolutions::new();
        let relay = host("relay.example", 3001);
        let peer = Peer::for_test(4001);

        writer.record(relay.clone(), Vec::new());
        assert!(reader.alternatives(&relay).is_empty());
        assert!(reader.names_of(&peer).is_empty());

        writer.record(relay.clone(), vec![(0, peer), (0, peer)]);
        writer.record(relay.clone(), Vec::new());

        assert!(reader.alternatives(&relay).is_empty());
        assert!(reader.names_of(&peer).is_empty());
    }

    #[test]
    fn failure_stays_until_it_expires_and_does_not_clear_alternatives() {
        let (writer, reader) = PeerResolutions::new();
        let relay = host("relay.example", 3001);
        let peer = Peer::for_test(4001);
        let now = ResolutionTime::new(Duration::from_secs(10), Duration::from_secs(5));
        let until = ResolutionTime::new(Duration::from_secs(40), Duration::from_secs(5));

        writer.record(relay.clone(), vec![(0, peer)]);
        writer.note_failed(relay.clone(), until);
        writer.note_resolved(relay.clone(), now);

        assert_eq!(reader.alternatives(&relay), vec![(0, peer)]);
        assert_eq!(reader.failures().get(&relay).copied(), Some(until));
        assert_eq!(reader.resolved_at(&relay), Some(now));

        writer.retain_failures(now);
        assert_eq!(reader.failures().get(&relay).copied(), Some(until));

        writer.retain_failures(until);
        assert!(reader.failures().is_empty());
        assert_eq!(reader.resolved_at(&relay), Some(now));
        assert_eq!(reader.alternatives(&relay), vec![(0, peer)]);
    }

    #[test]
    fn retain_compares_elapsed_plus_epoch_offset() {
        let (writer, reader) = PeerResolutions::new();
        let relay = host("relay.example", 3001);
        let stored = ResolutionTime::new(Duration::from_secs(50), Duration::ZERO);
        let now = ResolutionTime::new(Duration::ZERO, Duration::from_secs(60));

        writer.note_failed(relay.clone(), stored);
        assert!(!stored.is_after(now));
        writer.retain_failures(now);
        assert!(reader.failures().is_empty());
    }
}
