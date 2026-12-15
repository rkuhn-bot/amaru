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

//! Reload the system DNS client on a schedule and on hangup.
//!
//! The schedule is `schedule_after` on this stage. A hangup is an input
//! message. The signal handler does not touch this state.

use std::time::Duration;

use amaru_pure_stage::{Effects, ScheduleId};
use serde::{Deserialize, Serialize};

use crate::performance::RebuildResolverEffect;

const PERIOD: Duration = Duration::from_secs(60);
const RETRY_SECS: [u64; 5] = [1, 3, 6, 9, 12];

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolverReload {
    generation: u64,
    pending: Option<ScheduleId>,
    failures: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ResolverReloadMsg {
    Start,
    Due { generation: u64 },
    Sighup,
}

pub async fn stage(state: ResolverReload, msg: ResolverReloadMsg, eff: Effects<ResolverReloadMsg>) -> ResolverReload {
    match msg {
        ResolverReloadMsg::Start => arm(state, eff, PERIOD).await,
        ResolverReloadMsg::Sighup => reload(state, eff).await,
        ResolverReloadMsg::Due { generation } if generation == state.generation => reload(state, eff).await,
        ResolverReloadMsg::Due { .. } => state,
    }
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
    fn retry_delays_are_one_three_six_nine_then_twelve_seconds() {
        assert_eq!(retry_after(1), Duration::from_secs(1));
        assert_eq!(retry_after(2), Duration::from_secs(3));
        assert_eq!(retry_after(3), Duration::from_secs(6));
        assert_eq!(retry_after(4), Duration::from_secs(9));
        assert_eq!(retry_after(5), Duration::from_secs(12));
        assert_eq!(retry_after(6), Duration::from_secs(12));
    }
}
