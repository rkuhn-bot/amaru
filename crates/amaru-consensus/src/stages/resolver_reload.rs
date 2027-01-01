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

//! Reload the system DNS client on a schedule and on hangup, and re-resolve
//! static names when their answers expire.
//!
//! Both schedules are `schedule_after` on this stage. A hangup is an input
//! message. The signal handler does not touch this state. Each static name has
//! a due time, and one check is armed for the earliest of them.

use std::{collections::BTreeMap, time::Duration};

use amaru_kernel::PeerCandidate;
use amaru_pure_stage::{Effects, Instant, ScheduleId, StageRef};
use serde::{Deserialize, Serialize};

use crate::{
    performance::{PeerSource, RebuildResolverEffect, ResolvePeerCandidate},
    stages::peer_selection::PeerSelectionMsg,
};

const PERIOD: Duration = Duration::from_secs(60);
const RETRY_SECS: [u64; 5] = [1, 3, 6, 9, 12];

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolverReload {
    generation: u64,
    pending: Option<ScheduleId>,
    failures: u32,
    peer_selection: StageRef<PeerSelectionMsg>,
    /// When each static name should be looked up again.
    dues: BTreeMap<PeerCandidate, Instant>,
    /// The one armed check, for the earliest due name.
    next_check: Option<ScheduleId>,
}

impl Default for ResolverReload {
    fn default() -> Self {
        Self {
            generation: 0,
            pending: None,
            failures: 0,
            peer_selection: StageRef::blackhole(),
            dues: BTreeMap::new(),
            next_check: None,
        }
    }
}

impl ResolverReload {
    pub fn watching(peer_selection: StageRef<PeerSelectionMsg>) -> Self {
        Self { peer_selection, ..Self::default() }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ResolverReloadMsg {
    Start,
    Due {
        generation: u64,
    },
    Sighup,
    /// Look up `candidate` again after `after`.
    Arm {
        candidate: PeerCandidate,
        after: Duration,
    },
    Check {
        candidate: PeerCandidate,
    },
}

pub async fn stage(state: ResolverReload, msg: ResolverReloadMsg, eff: Effects<ResolverReloadMsg>) -> ResolverReload {
    match msg {
        ResolverReloadMsg::Start => arm(state, eff, PERIOD).await,
        ResolverReloadMsg::Sighup => reload(state, eff).await,
        ResolverReloadMsg::Due { generation } if generation == state.generation => reload(state, eff).await,
        ResolverReloadMsg::Due { .. } => state,
        ResolverReloadMsg::Arm { candidate, after } => arm_check(state, eff, candidate, after).await,
        ResolverReloadMsg::Check { candidate } => check_name(state, eff, candidate).await,
    }
}

async fn arm_check(
    mut state: ResolverReload,
    eff: Effects<ResolverReloadMsg>,
    candidate: PeerCandidate,
    after: Duration,
) -> ResolverReload {
    let now = eff.clock().await;
    state.dues.insert(candidate, now + after);
    rearm(&mut state, &eff, now).await;
    state
}

async fn check_name(
    mut state: ResolverReload,
    eff: Effects<ResolverReloadMsg>,
    _candidate: PeerCandidate,
) -> ResolverReload {
    let now = eff.clock().await;
    if state.next_check.is_some_and(|id| id.time() <= now) {
        state.next_check = None;
    }
    let due: Vec<PeerCandidate> =
        state.dues.iter().filter(|(_, at)| **at <= now).map(|(candidate, _)| candidate.clone()).collect();
    for candidate in due {
        state.dues.remove(&candidate);
        let result = eff.external(ResolvePeerCandidate::new(candidate, PeerSource::Static)).await;
        if !state.peer_selection.is_blackhole() {
            eff.send(&state.peer_selection, PeerSelectionMsg::Resolved(result)).await;
        }
    }
    rearm(&mut state, &eff, now).await;
    state
}

/// Keep a single check schedule, aimed at the earliest due name.
async fn rearm(state: &mut ResolverReload, eff: &Effects<ResolverReloadMsg>, now: Instant) {
    let earliest = state.dues.iter().min_by_key(|(_, at)| *at).map(|(name, at)| (name.clone(), *at));
    let Some((name, at)) = earliest else {
        if let Some(pending) = state.next_check.take() {
            eff.cancel_schedule(pending).await;
        }
        return;
    };
    if state.next_check.is_some_and(|id| id.time() == at) {
        return;
    }
    if let Some(pending) = state.next_check.take() {
        eff.cancel_schedule(pending).await;
    }
    let id = eff.schedule_after(ResolverReloadMsg::Check { candidate: name }, at.saturating_since(now)).await;
    state.next_check = Some(id);
}

async fn reload(mut state: ResolverReload, eff: Effects<ResolverReloadMsg>) -> ResolverReload {
    let rebuilt = eff.external(RebuildResolverEffect).await;
    state.generation = state.generation.wrapping_add(1);
    if rebuilt {
        state.failures = 0;
        arm(state, eff, PERIOD).await
    } else {
        state.failures = state.failures.saturating_add(1);
        let delay = retry_after(state.failures);
        arm(state, eff, delay).await
    }
}

async fn arm(mut state: ResolverReload, eff: Effects<ResolverReloadMsg>, delay: Duration) -> ResolverReload {
    if let Some(pending) = state.pending.take() {
        eff.cancel_schedule(pending).await;
    }
    let generation = state.generation;
    let id = eff.schedule_after(ResolverReloadMsg::Due { generation }, delay).await;
    state.pending = Some(id);
    state
}

fn retry_after(failures: u32) -> Duration {
    let index = usize::try_from(failures.saturating_sub(1)).unwrap_or(0).min(RETRY_SECS.len() - 1);
    Duration::from_secs(RETRY_SECS[index])
}

#[cfg(test)]
mod tests {
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };

    use amaru_pure_stage::{
        StageGraph,
        simulation::{Externals, Run, TimeAdvance, running::OverrideResult},
        trace_buffer::{TraceBuffer, TraceEntry},
    };

    use super::*;

    fn latest(running: &amaru_pure_stage::simulation::SimulationRunning) -> ResolverReload {
        let mut found = None;
        for (_, entry) in running.trace_buffer().lock().iter_entries() {
            if let TraceEntry::State { stage, state } = entry
                && stage.as_str().starts_with("resolver_reload")
                && let Ok(state) = state.cast::<ResolverReload>()
            {
                found = Some(*state);
            }
        }
        found.expect("resolver reload state")
    }

    #[test]
    fn a_failed_reload_backs_off_and_a_hangup_reloads_immediately() {
        let _guards = [
            amaru_pure_stage::register_data_deserializer::<ResolverReload>().boxed(),
            amaru_pure_stage::register_data_deserializer::<ResolverReloadMsg>().boxed(),
            amaru_pure_stage::register_effect_deserializer::<RebuildResolverEffect>().boxed(),
        ];
        let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        let mut network = amaru_pure_stage::simulation::SimulationBuilder::default()
            .with_trace_buffer(TraceBuffer::new_shared(100, 1_000_000))
            .with_epoch_clock();
        let stage_ref = network.stage("resolver_reload", stage);
        let stage_ref = network.wire_up(stage_ref, ResolverReload::default());
        network.preload(&stage_ref, [ResolverReloadMsg::Start]).unwrap();
        let mut running = network.run(rt.handle());

        let calls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&calls);
        running.override_external_effect::<RebuildResolverEffect>(usize::MAX, move |_| {
            let n = seen.fetch_add(1, Ordering::SeqCst);
            OverrideResult::handled(n >= 2)
        });

        running.run(Run { time: TimeAdvance::Until(running.now()), externals: Externals::Resolve });
        let started = running.now();
        let state = latest(&running);
        assert_eq!(state.pending.map(|id| id.time()), Some(started + PERIOD));
        assert_eq!(calls.load(Ordering::SeqCst), 0);

        running.run(Run { time: TimeAdvance::Until(started + PERIOD), externals: Externals::Resolve });
        let state = latest(&running);
        assert_eq!(state.failures, 1);
        assert_eq!(state.pending.map(|id| id.time()), Some(started + PERIOD + Duration::from_secs(1)));

        running.run(Run {
            time: TimeAdvance::Until(started + PERIOD + Duration::from_secs(1)),
            externals: Externals::Resolve,
        });
        let state = latest(&running);
        assert_eq!(state.failures, 2);
        assert_eq!(state.pending.map(|id| id.time()), Some(started + PERIOD + Duration::from_secs(1 + 3)));

        running.run(Run {
            time: TimeAdvance::Until(started + PERIOD + Duration::from_secs(4)),
            externals: Externals::Resolve,
        });
        let state = latest(&running);
        assert_eq!(state.failures, 0);
        assert_eq!(calls.load(Ordering::SeqCst), 3);
        let after_success = state.pending.unwrap().time();

        let sighup_at = after_success - Duration::from_secs(30);
        running.run(Run { time: TimeAdvance::Until(sighup_at), externals: Externals::Resolve });
        running.enqueue_msg(&stage_ref, [ResolverReloadMsg::Sighup]);
        running.run(Run { time: TimeAdvance::Until(sighup_at), externals: Externals::Resolve });
        let state = latest(&running);
        assert_eq!(calls.load(Ordering::SeqCst), 4);
        assert_eq!(state.failures, 0);
        assert_eq!(state.pending.map(|id| id.time()), Some(sighup_at + PERIOD));
        assert_ne!(state.pending.unwrap().time(), after_success);
    }

    #[test]
    fn one_schedule_per_name_fires_at_the_later_due_time() {
        let name = amaru_kernel::PeerCandidate::host("relay.example".parse().unwrap(), 3001);
        let _guards = [
            amaru_pure_stage::register_data_deserializer::<ResolverReload>().boxed(),
            amaru_pure_stage::register_data_deserializer::<ResolverReloadMsg>().boxed(),
            amaru_pure_stage::register_effect_deserializer::<ResolvePeerCandidate>().boxed(),
        ];
        let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        let mut network = amaru_pure_stage::simulation::SimulationBuilder::default()
            .with_trace_buffer(TraceBuffer::new_shared(100, 1_000_000))
            .with_epoch_clock();
        let stage_ref = network.stage("resolver_reload", stage);
        let stage_ref = network.wire_up(stage_ref, ResolverReload::default());
        let mut running = network.run(rt.handle());

        let calls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&calls);
        let answered = name.clone();
        running.override_external_effect::<ResolvePeerCandidate>(usize::MAX, move |_| {
            seen.fetch_add(1, Ordering::SeqCst);
            OverrideResult::handled(crate::performance::ResolvePeerCandidateResult {
                candidate: answered.clone(),
                origin: PeerSource::Static,
                peer: None,
                failure: Some(amaru_ouroboros::LookupClass::Other),
                recheck_after: Some(Duration::from_secs(125)),
            })
        });

        let now = running.now();
        running.enqueue_msg(
            &stage_ref,
            [ResolverReloadMsg::Arm { candidate: name.clone(), after: Duration::from_secs(60) }],
        );
        running.run(Run { time: TimeAdvance::Until(now), externals: Externals::Resolve });
        assert_eq!(latest(&running).next_check.map(|id| id.time()), Some(now + Duration::from_secs(60)));
        assert_eq!(calls.load(Ordering::SeqCst), 0);

        running.enqueue_msg(
            &stage_ref,
            [ResolverReloadMsg::Arm { candidate: name.clone(), after: Duration::from_secs(125) }],
        );
        running.run(Run { time: TimeAdvance::Until(now), externals: Externals::Resolve });
        assert_eq!(latest(&running).next_check.map(|id| id.time()), Some(now + Duration::from_secs(125)));

        running.run(Run { time: TimeAdvance::Until(now + Duration::from_secs(60)), externals: Externals::Resolve });
        assert_eq!(calls.load(Ordering::SeqCst), 0);

        running.run(Run { time: TimeAdvance::Until(now + Duration::from_secs(125)), externals: Externals::Resolve });
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        assert!(latest(&running).dues.is_empty());
        assert!(latest(&running).next_check.is_none());
    }

    #[test]
    fn two_names_share_one_check() {
        let first = amaru_kernel::PeerCandidate::host("a.example".parse().unwrap(), 3001);
        let second = amaru_kernel::PeerCandidate::host("b.example".parse().unwrap(), 3001);
        let _guards = [
            amaru_pure_stage::register_data_deserializer::<ResolverReload>().boxed(),
            amaru_pure_stage::register_data_deserializer::<ResolverReloadMsg>().boxed(),
            amaru_pure_stage::register_effect_deserializer::<ResolvePeerCandidate>().boxed(),
        ];
        let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        let mut network = amaru_pure_stage::simulation::SimulationBuilder::default()
            .with_trace_buffer(TraceBuffer::new_shared(100, 1_000_000))
            .with_epoch_clock();
        let stage_ref = network.stage("resolver_reload", stage);
        let stage_ref = network.wire_up(stage_ref, ResolverReload::default());
        let mut running = network.run(rt.handle());

        let calls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&calls);
        running.override_external_effect::<ResolvePeerCandidate>(usize::MAX, move |effect| {
            seen.fetch_add(1, Ordering::SeqCst);
            OverrideResult::handled(crate::performance::ResolvePeerCandidateResult {
                candidate: effect.candidate.clone(),
                origin: PeerSource::Static,
                peer: None,
                failure: Some(amaru_ouroboros::LookupClass::Other),
                recheck_after: None,
            })
        });

        let now = running.now();
        running.enqueue_msg(
            &stage_ref,
            [
                ResolverReloadMsg::Arm { candidate: first.clone(), after: Duration::from_secs(60) },
                ResolverReloadMsg::Arm { candidate: second.clone(), after: Duration::from_secs(125) },
            ],
        );
        running.run(Run { time: TimeAdvance::Until(now), externals: Externals::Resolve });
        let state = latest(&running);
        assert_eq!(state.dues.len(), 2);
        assert_eq!(state.next_check.map(|id| id.time()), Some(now + Duration::from_secs(60)));

        running.run(Run { time: TimeAdvance::Until(now + Duration::from_secs(60)), externals: Externals::Resolve });
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        let state = latest(&running);
        assert!(!state.dues.contains_key(&first));
        assert!(state.dues.contains_key(&second));
        assert_eq!(state.next_check.map(|id| id.time()), Some(now + Duration::from_secs(125)));

        running.run(Run { time: TimeAdvance::Until(now + Duration::from_secs(125)), externals: Externals::Resolve });
        assert_eq!(calls.load(Ordering::SeqCst), 2);
        assert!(latest(&running).dues.is_empty());
    }

    #[test]
    fn retry_delays_are_one_three_six_nine_then_twelve_seconds() {
        assert_eq!(retry_after(1), Duration::from_secs(1));
        assert_eq!(retry_after(2), Duration::from_secs(3));
        assert_eq!(retry_after(3), Duration::from_secs(6));
        assert_eq!(retry_after(4), Duration::from_secs(9));
        assert_eq!(retry_after(5), Duration::from_secs(12));
        assert_eq!(retry_after(6), Duration::from_secs(12));
    }
}
