# Amaru node, as a deadlock-checker graph

The checker input is `node.json`. It was written from the Rust of `rkuhn-bot/main` at `50636d460061a9fa8acba26d9951f51edd14d5f8` ("Merge pull request #1801 from diorwave/fix/demoted-peer-block-claims"). The checker and the schema are the ones on this branch, `170f0ad85d11fe8e2b04684cf3b38f55e4bbcfc8`. No Lean file was changed.

Paths below are relative to that Amaru commit. Line numbers are the lines the effect is issued from, or the constant's definition.

## What was counted

`World.N` in the checker is unbounded. The occupancies use the default `Config`, not a baked-in peer count:

| Quantity | Value | Where |
| --- | --- | --- |
| Bulk mailbox when nobody overrides it | 10 | `amaru-pure-stage/src/types.rs:53` |
| Priority mailbox | 10 | `types.rs:44` |
| Upstream target | 50 | `amaru-node/src/lib.rs:102`, applied at `stages/config.rs:170` |
| Downstream soft target | 100 | `lib.rs:104`, `config.rs:171` |
| Downstream hard limit | 130 | `soft * 13 / 10`, and at least `soft + 1` (`amaru-protocols/src/manager/mod.rs:345`) |
| Static peers | 0 | `config.rs:167` leaves `upstream_peers` empty |
| Manager and peer-selection mailbox | 190 | `10 + 50 + 130 + 0` (`stages/build_stage_graph.rs:74`) |
| Send budget for one peer-selection round | 150 | `50 + 0 + 100` (`peer_selection/mod.rs:338`) |
| Live bearers used as a fan-out cap | 180 | 50 upstream plus the hard inbound limit. One peer can be both, so this over-states a real population |
| Parallel dials | 10 | `manager/connector.rs:32` |
| Block-fetch pipeline passed by the node | 1 | `config.rs:185` (`NonZeroU8::MIN`) |
| Peer sharing | on | `config.rs:188` |
| Forging credentials | absent | `config.rs:192` |

A coefficient `a` on a per-peer edge is the per-instance count. Two peers, one outbound and one inbound, are a picture of that coefficient. The checker still quantifies over every `N`.

`TokioBuilder::default()` (`stages/build_node.rs:255`) does not call `with_mailbox_size`. A stage created with `eff.stage` therefore gets bulk size 10, including a child of a stage whose own mailbox is larger: the child copies the spawning effect's mailbox size (`amaru-pure-stage/src/effect.rs:567` and `:601`, `tokio.rs:285`). The exceptions are the calls to `stage_with_mailbox_size`: mux 24 (`connection.rs:386`, `mux.rs:65`), chain-sync initiator 14 (`chainsync/mod.rs:33` and `:63`), and the block-fetch initiator (`blockfetch/initiator.rs:461`). At pipeline depth 1 that mailbox is `max(10, 2 * 1 + 4) = 10` (`initiator.rs:66`), and the stage function is the lock-step `drive`, not the pipeliner (`initiator.rs:462`). `BLOCKFETCH_PIPELINE_N = 2` in `initiator.rs:42` is not what the node passes.

## How a number becomes a wait

Lemma 1 adds every edge into a template and compares that sum with the template capacity, coefficient by coefficient, for every `N`. A per-peer source must store its count in `a`. A core must store it in `b`. `mustFit` is left at the schema default, true, so a sum that does not fit is also reported as an overflowing mailbox. A blocking send into a mailbox that fails Lemma 1 stays in the residual graph. A call always stays.

Three consequences are not properties of the Rust mailboxes:

1. A per-instance mailbox is a constant `{a: 0, b: C}`. Any per-peer producer with `a ≥ 1` makes that mailbox fail Lemma 1 for every `N ≥ 1`, even when one instance's session bound fits in `C`. The mux holds 24 messages. One `WantNext` from each of its own handlers still has `a > 0`, so the whole mux mailbox stays residual.
2. Edges that leave different states of one source are added together. A connection is only in one of `initial`, `handshake`, and `established`. The checker counts the Register burst from `handshake` and the burst from `established` at once.
3. A core that emits one message per peer cannot be written as `a * N`. `occShape` forces that count into `b`. `b = 180` is the production bearer cap: it over-states a smaller population and under-states a population the node would refuse. The checker has no such cap.

Where the Rust has no ceiling, the occupancy is one past the destination mailbox. That is a stand-in for "this producer can park", not a measured queue:

| Edge | Number | Why it is not a measurement |
| --- | --- | --- |
| `track_peers` → `select_chain` `TipFromUpstream` | `b = 11` | One `NewTip` per accepted header (`track_peers/mod.rs:871`), no credit. `max_peer_lead = 1000` (`build_stage_graph.rs:139`) is how far a header may sit ahead of the ledger (`track_peers/mod.rs:74`), not a send window |
| `track_peers` → `peer_selection` `Adversarial` | `b = 191` | One ban per bad header (`track_peers/mod.rs:789` and `:963`), no credit |
| `fetch_blocks` → `validate_block` `DownloadedBlock` | `b = 11` | Recovery walks the stored chain and sends once per block (`fetch_blocks/mod.rs:302`) |

Counts that do come from the code: chain-sync `WantNext` `a = 10` (`PIPELINE_DEPTH`, `chainsync/mod.rs:27`); block-fetch `Block` `a = 25` (`MAX_MISSING_BLOCKS_PER_BATCH`, `blockfetch/initiator.rs:55`); cleanup forwards that batch as `b = 25`; dial jobs and their results `b = 10`; manager `NewTip` / `Disconnect` / `SetLocalUse` toward connections `b = 180`; `FetchBlocks` toward initiators `b = 50`; `Initialize` `b = 11` (ten workers plus the listener); mempool wakeups `b = 180`; block-source bans for one invalid point `b = 180` (the announcer set has no ceiling, so a long history can exceed this).

Peer-selection's gated commands share one budget of 150 (`SendBudget`, `peer_selection/mod.rs:98` and `:338`). The three edges are `AddPeer` 50, `Disconnect` 50, `SetLocalUse` 50. Their sum matches one round. Any one label can consume the whole budget, so 50 under-states that label. `RemovePeer`, `RememberStatic`, and `ForgetStatic` are not on that budget (`ban_peer` sends `RemovePeer` directly). They are counted as one each, which under-states a burst of bans. `RememberStatic` / `ForgetStatic` are empty at the default static set; the edges are the configured-peer path.

## Compatibility

`compatibility` is `"all"`. Every declared state of a destination is a residual target. That cannot hide a cycle behind a co-occurrence list. The `may_fetch_blocks` flag is still in the graph, as `select_chain` states `holding` (flag false, the initial value at `select_chain/mod.rs:115`) and `idle` (flag true). A group in the style of `token-relation.json` could refuse the pairs that the flag forbids. This file does not, so a residual cycle through those two states is not evidence that the flag fails to cut it.

## Subtree

The connection and everything it spawns share subtree `conn`. Members are per-peer and terminable. `supervisor` is `manager`. `writer` is `timeoutKills` and has a timed `peer` edge: each outgoing SDU carries the mux send budget (`mux.rs:381`).

That flag is the schema's only way to give the cohort one lifetime. Rust does not abort the cohort from the writer's timer. A reader or handler failure delivers a tombstone (`ConnectionDied` is the message stored at `manager/mod.rs:641`, not a bulk send). The reader is `untimedPeer`: after the first segment, the wait for the next leading byte has no timeout (`mux.rs:57` and `:508`). Marking the writer as the kill that ends the reader's wait over-states the coupling. Without some `timeoutKills` member the schema rejects the subtree, and without the subtree a reliable per-peer send to another per-peer stage is not a `permanentTarget`.

`accept` is the other untimed peer. `Network::accept` has no timeout (`accept.rs:27`). It is one listener, so it is multiplicity `one`, and a subtree member must be per-peer. The schema therefore reports it as a pure untimed peer, and the manager's `PullAccept` as an interior wait. Both are left in place.

## Stages

Cores are multiplicity `one`, not terminable, priority capacity 10. `accept` is the exception on `terminable` and `untimedPeer`.

| Template | Mailbox | States | Rust entry |
| --- | --- | --- | --- |
| `manager` | 190 | `idle` | `manager/mod.rs:995` |
| `peer_selection` | 190 | `idle` | `peer_selection/mod.rs:1357` |
| `ledger_check` | 10 | `idle` | spawned at `peer_selection/mod.rs:1375`, name `peer-selection/ledger-check` |
| `track_peers` | 10 | `idle` | `track_peers/mod.rs:348` |
| `select_chain` | 10 | `holding`, `idle` | `select_chain/mod.rs:161` |
| `fetch_blocks` | 10 | `idle`, `fetching` | `fetch_blocks/mod.rs:813` |
| `cleanup_replies` | 10 | `idle` | `fetch_blocks/mod.rs:855` |
| `validate_block` | 10 | `idle` | `validate_block/mod.rs:173` |
| `adopt_chain` | 10 | `idle` | `adopt_chain/mod.rs:163` |
| `mempool` | 10 | `idle` | `mempool/stage.rs:64` |
| `block_source` | 10 | `idle` | `block_source/mod.rs:171` |
| `forge_block` | 10 | `idle` | `forge_block/protocol.rs:185` |
| `connector` | 10 | `idle` | `manager/connector.rs:95` |
| `connect_worker` | 10 | `idle` | `connector.rs:121` |
| `accept` | 10 | `idle` | `accept.rs:26` |

The connection cohort is per-peer, terminable, subtree `conn`. `reader` is `untimedPeer`. `writer` is `timeoutKills`.

| Template | Mailbox | States in the JSON | Rust states |
| --- | --- | --- | --- |
| `connection` | 10 | `initial`, `handshake`, `established` | `connection.rs:221` |
| `mux` | 24 | `live` | `mux.rs:413` |
| `reader` | 10 | `live` | `mux.rs:504` |
| `writer` | 10 | `live` | `mux.rs:378` |
| `handshake_i` | 10 | `propose`, `confirm`, `done` | `StPropose`, `Confirm`, `Done` (`handshake/initiator.rs:37`) |
| `handshake_r` | 10 | `init`, `propose`, `confirm`, `done` | `Init`, `StPropose`, `Confirm`, `Done` (`handshake/responder.rs:39`). `Confirm` is a local witness in the same turn as the proposal, not a mailbox park |
| `chainsync_i` | 14 | `live`, `done` | `Idle`, `CanAwait(u8)`, `MustReply(u8)`, `Intersect`, `Done` (`chainsync/initiator.rs:298`) |
| `chainsync_r` | 10 | `live`, `done` | lock-step responder |
| `blockfetch_i` | 10 | `live`, `done` | lock-step at `n = 1`: `Idle`, `Busy`, `Streaming`, `Done` |
| `blockfetch_r` | 10 | `live`, `done` | responder, one range at a time |
| `txsub_i`, `txsub_r` | 10 | `live`, `done` | `Init`, `Idle`, `TxIdsBlocking`, `TxIdsNonBlocking`, `Txs`, `Done` |
| `keepalive_i`, `keepalive_r` | 10 | `live`, `done` | one message at a time |
| `peer_sharing_i`, `peer_sharing_r` | 10 | `live`, `done` | one share at a time |
| `done_trap` | 10 | `live` | `mux.rs:252`, installed when an initiator has sent `MsgDone` |

`live` means every non-terminal protocol state. Putting the session edge on each typestate would add those occupancies together, and the protocols send again without leaving the state. `done` is the terminal state. `forge_block` is one state for the same reason: `DueLead` runs through the signing states before it reads the mailbox again (`Idle`, `Window`, `AfterTake`, `Signing` in `forge_block/protocol.rs`).

`forge_block` is in the graph. A relay, which is the default configuration, is this graph without that template and without the `AdoptedTip` / `TipFromUpstream` edges that touch it.

## Session bounds the schema cannot mark

There is no session or back-pressure field on an edge. The bound is the occupancy, and only there.

| Loop | Bound in the JSON | What the code does |
| --- | --- | --- |
| Handler `call` `Send` to the mux | `a = 1` | One `eff.call` of 1s (`protocol/mod.rs:49`, `miniprotocol.rs:232`) |
| Handler `WantNext` | `a = 1`, chain-sync initiator `a = 10` | Credit. Chain-sync's mailbox comment allows `PIPELINE_DEPTH` local `RequestNext`s during one call (`chainsync/mod.rs:31`). The state machine then does `CanAwait(n + 1)` with no ceiling (`initiator.rs:357`) |
| Mux `wanted` | not given a finite `a` | `WantNext` increments a counter with no maximum (`mux.rs` per protocol). The mailbox of 24 is a queue, not that window (`mux.rs:61`) |
| Writer | one SDU | `OutgoingSdu` is one buffer plus the send timeout |
| Block-fetch initiator at `n = 1` | one range, `WantNext` `a = 1` | The pipeliner's slot ceiling is not the production stage |
| Tx-submission window | one call, and `SubscribeCapacity` `a = 1` | Responder insert call times out at 5s and the stage terminates (`tx_submission/responder_params.rs:45`, `responder.rs:633`) |
| Handshake record | one call | 10s (`connection.rs:50` and `:486`) |
| Handshake wire receive | priority `ReceiveTimeout` | 10s (`handshake/wire.rs:36`) |

Wire-byte caps installed at `Register` (`protocol/limits.rs`, the asserts at `:112`) are not mailbox occupancies. They are ingress queues inside the mux: handshake 5760 both ways; chain-sync initiator 462000, responder 6199; block-fetch initiator 23068694, responder 9900; tx-submission 721424 both ways; keep-alive 1408; peer-sharing initiator 5760, responder 64.

## Edges

Scope is `intra` for core to core and for a self-edge, `cross` for per-peer to per-peer, and `coreInst` for a core talking to one connection's stages. Every blocking send and every call is `reliable`. Calls set `repliesInDequeue`. Peer waits are non-blocking edges of occupancy 0: `accept` `Accept`, `connect_worker` `Connect`, `reader` `Recv`, `writer` `Send`.

`internal` in a program is a ledger, store, or metric read. The schema has no resource name. The resources touched by the node include `Ledger`, `Store`, `Mempool`, `Performance`, and `ResolverResource` (installed at `build_node.rs:258`, read by `ResolvePeerCandidate` in `consensus/src/effects/resolve.rs:52`). `peer` is `Network::accept`, `connect`, `recv`, or `send`. A timer is `selfSchedule`. `eff.stage` is not an effect the program schema can name.

### Dial, listen, peer selection

| From | To | Label | Occupancy | Issued at |
| --- | --- | --- | --- | --- |
| `manager` | `connector` | `Connect` | 50 | manager turns `AddPeer` into a dial |
| `connector` | `connect_worker` | `Job` | 10 | `connector.rs:86` keeps `DEFAULT_PARALLEL_CONNECTION` workers |
| `connect_worker` | `connector` | `WorkerDone` | 10 | `connector.rs:124` |
| `connector` | `manager` | `ConnectionResult` | 10 | `connector.rs:101`, one result per in-flight dial |
| `manager` | `accept` | `PullAccept` | 1 | `Listen` starts the loop; the stage then rearms itself |
| `accept` | `manager` | `Accepted` | 1 | `accept.rs:29` |
| `peer_selection` | `manager` | `AddPeer`, `Disconnect`, `SetLocalUse` | 50 each | `peer_selection/mod.rs:117`, inside `budget` |
| `peer_selection` | `manager` | `RemovePeer` | 1 | `ban_peer` |
| `peer_selection` | `manager` | `RememberStatic`, `ForgetStatic` | 1 each | static resolution |
| `peer_selection` | `ledger_check` | `Tick` | 1 | `peer_selection/mod.rs:1378` sends `()` once; the child rearms itself |

`connect_worker` is one multiplicity-one stage. The runtime has up to ten. A core cannot address a per-peer worker (`route` rejects it), so the pool is collapsed. All ten jobs share one mailbox of 10. That over-states any single worker and matches the pool's total.

`ledger_check` is not supervised (`peer_selection/mod.rs:1374`). Its failure tears the node down. It writes ledger candidates and does not send back.

### Chain

| From | To | Label | Occupancy | Issued at |
| --- | --- | --- | --- | --- |
| `track_peers` | `select_chain` | `TipFromUpstream` | 11 | `track_peers/mod.rs:871` |
| `track_peers` | `peer_selection` | `Adversarial` | 191 | `track_peers/mod.rs:789`, `:963` |
| `track_peers` | `chainsync_i` | `RequestNext` | 10 | `track_peers/mod.rs:880`, `:1018`, `:1052`, `:1065`. `b = 10` is the designed depth for one handler and fits that handler's mailbox of 14. It does not grow with `N`, which a core edge cannot express |
| `track_peers` | `chainsync_i` | `Done` | 1 | `track_peers/mod.rs:914` and `:934` |
| `select_chain` `holding` | `fetch_blocks` | `NewTip` | 1 | `select_chain/mod.rs:304` and `:477`. At most one outstanding tip while the flag is false |
| `fetch_blocks` `idle` | `select_chain` | `FetchNextFrom` | 1 | `fetch_blocks/mod.rs:762` |
| `fetch_blocks` `fetching` | `validate_block` | `DownloadedBlock` | 11 | `fetch_blocks/mod.rs:313` and `:645` |
| `fetch_blocks` `fetching` | `manager` | `FetchBlocks` | 1 | one range request per attempt (`fetch_blocks/mod.rs:443`) |
| `fetch_blocks` `fetching` | `peer_selection` | `Adversarial` | 1 | body-hash mismatch (`fetch_blocks/mod.rs:579`) |
| `cleanup_replies` | `fetch_blocks` | `Block` | 25 | `fetch_blocks/mod.rs:881` |
| `cleanup_replies` | `fetch_blocks` | `NoBlocks`, `NoPeersAvailable`, `PeersAsked` | 1 | `:859`, `:863`, `:867` |
| `cleanup_replies` | `block_source` | `BlockReceived` | 25 | `:879` |
| `cleanup_replies` | `peer_selection` | `Adversarial` | 1 | header decode failure (`:875`) |
| `validate_block` | `select_chain` | `BlockValidationResult` | 1 | `validate_block/mod.rs:111` and `:142` |
| `validate_block` | `block_source` | `Validation` | 1 | `:117` and `:149` |
| `validate_block` | `adopt_chain` | `Adopted` | 1 | `:119`, success only |
| `adopt_chain` | `mempool`, `manager` | `NewTip` | 1 | `adopt_chain/mod.rs:275` and `:277` |
| `adopt_chain` | `block_source`, `forge_block` | `AdoptedTip` | 1 | `:279` and `:285` |
| `forge_block` | `select_chain` | `TipFromUpstream` | 1 | the forged header, sent when `DueLead` finishes |
| `block_source` | `peer_selection` | `Adversarial` | 180 | one per announcer of an invalid point (`block_source/mod.rs:128` and `:152`) |

`FetchBlocks` asks at most `MAX_FETCH_PEERS` (5) peers (`fetch_blocks/mod.rs:36`). That is not five messages to the manager. The manager then fans the one request out to initiators.

### Connection and manager

| From | To | Label | Occupancy | Issued at |
| --- | --- | --- | --- | --- |
| `manager` | `connection` | `Initialize` | 11 | `manager/mod.rs:661` |
| `manager` | `connection` | `Disconnect` | 180 | `:579`, `:778`, `:1034`, `:1170` |
| `manager` | `connection` | `FetchBlocks` | 50 | `:959` and `:972`, initiators only |
| `manager` | `connection` | `NewTip` | 180 | `:1081`, one per downstream bearer |
| `manager` | `connection` | `SetLocalUse` | 180 | `:1109` |
| `connection` `established` | `manager` | `HandshakeComplete` | call, `a = 1` | `connection.rs:486`, timeout 10s |
| `connection` `established` | `track_peers` | `Terminated` | `a = 1` | `connection.rs:362` |
| `connection` `handshake` | `mux` | `Register` | `a = 1` | the handshake protocol (`connection.rs:430`) |
| `connection` `established` | `mux` | `Register` | `a = 12` | both directions of chain-sync, block-fetch, tx-submission, keep-alive, and peer-sharing. `done_trap` registers later (`mux.rs:280`) and is not in this 12 |
| `connection` `established` | `chainsync_r` | `NewTip` | `a = 1` | `connection.rs:296` |
| `connection` `established` | `blockfetch_i` | `Fetch` | `a = 1` | `connection.rs:290` (`RequestRange`) |
| `connection` `established` | `chainsync_i` | `Done` | `a = 1` | `connection.rs:718` |
| `connection` `established` | `blockfetch_i`, `txsub_i`, `keepalive_i`, `peer_sharing_i` | `Close` | `a = 1` | `:722`, `:726`, `:732`, `:736` |

`ConnectionDied` is the tombstone passed to `supervise` (`manager/mod.rs:641`). The manager transition is in the file so the handler is visible. There is no edge: it is not a bulk send, and this schema has no tombstone field. `Listen`, `Initialize` on `peer_selection` and `select_chain`, and `RecoverStoredBlocks` on `fetch_blocks` are preloads (`build_stage_graph.rs`). They have transitions and no inbound edge.

The handshake call moves the JSON state to `established` before the reply. Rust stays inside `do_handshake` until the call returns, and only then spawns mini-protocols. The residual edge is the same wait.

### Mux and mini-protocols

Each of `chainsync_i`, `chainsync_r`, `blockfetch_i`, `blockfetch_r`, `txsub_i`, `txsub_r`, `keepalive_i`, `keepalive_r`, `peer_sharing_i`, and `peer_sharing_r` has, from `live`, a `WantNext` send and a `Send` call to `mux`. Chain-sync initiator's `WantNext` is `a = 10`. The others are `a = 1`. The call is the `eff.call` in `miniprotocol.rs:232`. `WantNext` is the send beside it (`:228`).

`handshake_i` issues that pair from `confirm` (`handshake/initiator.rs:40`: `Call` `Propose`, `WantNext`, `SetTimeout`). `handshake_r` issues `WantNext` from `propose` and the reply `Call` from `done` (`handshake/responder.rs:42` and `:48`). Both handshake stages send `Handshake` to `connection` from `done`. The result is a blocking send, not the call's reply.

`mux` sends `Registered` and `FromNetwork` to every handler, including `done_trap`, each `a = 1`. It sends `Read` to `reader` and `OutgoingSdu` to `writer`, and they send `FromNetwork` and `Written` back. One demux step delivers to one protocol. The `FromNetwork` and `Registered` programs list every handler, because one transition cannot select on the protocol id. That over-states a single step. The edges, one per handler, are the wiring.

`chainsync_i` sends `FromUpstream` to `track_peers`. Each responder (`chainsync_r`, `blockfetch_r`, `txsub_r`, `keepalive_r`, `peer_sharing_r`) sends `RemoteUse` to `connection` (`connection.rs:943`).

`blockfetch_i` sends `Block` (`a = 25`), `NoBlocks`, `NoPeersAvailable`, `PeersAsked`, and `Done` to `cleanup_replies`. `Done` is issued as the stage leaves `live`.

`txsub_i` sends `WaitForAtLeast` to `mempool` (`tx_submission/initiator.rs:116`). `txsub_r` calls `InsertBatch` (`responder.rs:628`) and sends `SubscribeCapacity` (`:711`). `mempool` sends `WaitReached` and `CapacityAvailable` back (`mempool/stage.rs:72` and `:218`). Those replies are `eff.send` to a `StageRef` carried in the message. The JSON names `txsub_i` and `txsub_r` as the callers. `Insert` (`mempool/stage.rs:77`) has the same shape and no edge: its caller is not one of these stages (the submit path). `InsertBatch`'s `eff.send(&caller, results)` is the call reply, modelled as `reply`, not as a second bulk edge.

## Programs that are one branch too few

The schema allows one program per template, source state, and label. Where Rust branches, the program is the union of the effects, or one branch is missing. Unions over-state a single run. A missing branch under-states it.

| Transition | What the program does | What it does not |
| --- | --- | --- |
| `manager` `HandshakeComplete` | `Disconnect`, a transient `Disconnect` timer (`manager/mod.rs:733`, 1s), and `reply` | Success does not disconnect. Refusal terminates the connection after the reply (`HandshakeAdmission::Refused`). The error path can fail to reply; this program always replies, because `acceptsCall` requires one |
| `select_chain` `FetchNextFrom` from `holding` | sends `NewTip` and stays in `holding` | The other branch sets `may_fetch_blocks` and sends nothing (`select_chain/mod.rs:488`). `idle` receiving `FetchNextFrom` is the assert at `:442` |
| `select_chain` `TipFromUpstream` from `idle` | sends `NewTip` | A header that is not a new best sends nothing (`:301` is guarded by the flag and the comparison) |
| `fetch_blocks` `Block` | `DownloadedBlock` and `Adversarial` | A normal block does not ban the peer. The completion path also sends `FetchNextFrom` (`:399`, `:410`, `:656`). That send is on the `Timeout` program (`:754`), because this program stays in `fetching` and the token edge leaves `idle` |
| `cleanup_replies` `Block` | `BlockReceived`, `Block`, and `Adversarial` | A decodable current block does not ban. A stale id does not forward |
| `validate_block` `DownloadedBlock` | the success sends, including `Adopted` | The invalid path sends the select and block-source messages and not `Adopted` (`validate_block/mod.rs:142`) |
| `peer_selection` `Tick` | one `AddPeer`, one `Disconnect`, one `SetLocalUse` | The round can send up to the budget, and it can send nothing. One `send` op stands for that loop |
| `track_peers` `FromUpstream` | `TipFromUpstream`, `Adversarial`, `RequestNext`, and `RecheckLedger` | One header does one of those, not all |
| `mux` `FromNetwork` and `Registered` | a send to every handler | One frame goes to one handler |
| `accept` `PullAccept` | `peer`, `Accepted`, rearm | `AcceptError::Other` terminates (`accept.rs:35`) and does not send. `ConnectionAborted` does not send. A program that terminates cannot also send |
| `connection` `Disconnect` from `established` | `Terminated` to `track_peers` | `teardown` then `eff.terminate` (`connection.rs:358`). A terminable program cannot send and terminate |
| `connection` `SetLocalUse` | every `Done` / `Close` | Raising the use spawns initiators. Lowering it sends a subset. Spawning is not in the schema |
| `connection` `Handshake` | the admission call and the twelve `Register`s | Registers run only after `Accepted`. `Refused` and a timed-out call terminate (`connection.rs:503`) |
| `txsub_r` `FromNetwork` | `InsertBatch`, a mux call, and `InflightTimeout` | The insert call is the `ReplyTxs` turn, not every frame. A `None` from that call terminates; the mempool program still replies |
| `txsub_r` `InflightTimeout` | `terminate` | A stale generation is ignored (`responder.rs:722`) |
| `mempool` `InsertBatch` | both wakeups and `reply` | Not every insert wakes both waiters |

Store errors on `select_chain`, `fetch_blocks`, `validate_block`, `adopt_chain`, `track_peers`, and `forge_block` call `eff.terminate`. Those programs do not. A core is not `terminable`, and this checker's step relation does not treat core `terminate` as "the node crashes" (the decision of 2026-11-19 says that mapping comes later). Putting `terminate` on the core would fail the local check; leaving it out under-states the error path.

`fetch_blocks` `NewTip` while `fetching` is `internal` only. Rust asserts if a new tip arrives with a fetch outstanding.

## Priority labels

The bound is the number of distinct `selfSchedule` labels in that template's programs, and it is at most 10.

| Template | Labels |
| --- | --- |
| `manager` | `Disconnect` |
| `peer_selection`, `ledger_check` | `Tick` |
| `track_peers` | `RecheckLedger` |
| `fetch_blocks` | `Timeout`, `Widen` |
| `forge_block` | `DueLead` |
| `accept` | `PullAccept` |
| `connection` | `FetchBlocks`, `NewTip`, `SetLocalUse`, `InboundIdle`, `StopTimeout` |
| `handshake_i`, `handshake_r` | `ReceiveTimeout` |
| `blockfetch_i` | `Timeout` |
| `txsub_r` | `InflightTimeout` |
| `keepalive_i` | `SendKeepAlive` |
| `peer_sharing_i` | `Tick` |

`FetchBlocks`, `NewTip`, and `SetLocalUse` on `connection` are also bulk labels. Before `established`, the same message is handed back with `schedule_after` (`connection.rs:310`). Tombstones and these timers share the priority lane. The fairness note in `DECISIONS.md` (a priority-first runtime need not drain bulk) is not encoded.

## Spawns

The graph is the shape after these exist. The checker does not run `eff.stage`. `freshNames` is true.

- `manager` spawns `connector` (not supervised), `accept` (supervised, tombstone `Listen`), and `connection` (supervised, tombstone `ConnectionDied`).
- `connector` spawns up to ten `connect_worker`s.
- `connection` spawns `mux`, one handshake direction, then the mini-protocols. This graph includes both directions on every connection, which is the pessimistic full-duplex sizing from the decision of 2026-11-19. An inbound-only or outbound-only bearer is a subset.
- `mux` spawns `reader` and `writer`.
- `fetch_blocks` spawns `cleanup_replies`.
- `peer_selection` `Initialize` spawns `ledger_check`.

## Left out

- The peer-probe binary, and the oneshot keep-alive and peer-sharing entry points. `connection::stage` does not start them.
- World-test injectors and the sim stage names. `tests/world/names.rs` names simulated nodes. It is not a production stage. The resolver merge adds `ResolverResource`, which is an external effect, not a stage.
- `block_validator`'s thread `try_send`. The node does not use `eff.try_send` between stages.
- Dynamic `StageRef` callers other than the tx-submission stages, in particular `MempoolMsg::Insert`.
- Header-chain and block bytes beyond the one `internal` that stands for a store walk.

## What this checker cannot say

This commit's JSON schema, compared with the programs:

1. A call is one edge. Rust's `eff.call` returns `Reply`, `NotAdmitted`, or `TimedOut` (`amaru-pure-stage` `CallAdmission`). Most handlers drop `None`. Tx-submission's insert timeout terminates. The snapshot `9e5a8c223` (`snapshot/lean-r5-wip`) adds `onNotAdmitted` and `onTimedOut` on the call, and `toNotAdmitted` / `toTimedOut` on the transition. This commit does not.
2. `trySend` has no `onFull` / `onGone`. The snapshot does. The node barely uses `try_send`.
3. `peer` has no timeout branch. The snapshot does.
4. There is no `spawn`. The snapshot has `spawn` and `abort`.
5. `internal` and `peer` carry no name and no callee. `ResolverResource` is invisible except as `internal` on `peer_selection`'s `Resolved` path. `Resolved` itself is the detached effect's reply, enqueued by the runtime (`peer_selection/mod.rs:788`), so it has a transition and no edge.
6. No cell. The node does not write a pure-stage cell. The mux's thread-local buffer is not one.
7. No session, credit, or back-pressure flag. Bounds live in the occupancy column above, and Lemma 1 does not read them as "each of `N` mailboxes of size `C` holds `B`".
8. A transition that stays in its state cannot send, call, or `trySend` (`sendsOk`: the floor of the state you leave must pay for the send). The node sends while staying in a state. The token example on this branch has the same shape and fails that local check.
9. One program per label. The snapshot's outcome fields are how a later schema splits `FetchNextFrom` and `HandshakeComplete`.
10. `terminable` forbids a bulk send or a `selfSchedule` in the program. A reliable send or call may leave the sender's subtree only toward a non-terminable core. Subtree members must be per-peer and terminable. Chain-sync is terminable, is sent to by `track_peers`, and sends to the mux. No setting of these flags satisfies all three. The flags here are the subtree reading. The local check would reject the sends. See below.
11. Core `terminate` is not "crash the node" in this step relation.
12. `accept` cannot be a multiplicity-one untimed peer. Subtree members must be per-peer, and a lone untimed peer is rejected.
13. A core cannot address a per-peer stage in `route`. The graph still allows `coreInst` edges. The worker pool is collapsed because of that.
14. The ten `connect_worker`s are one stage.
15. Tombstones are not a field. The snapshot adds `tombstone` and makes `supervisor` optional. Supervision here is a priority message chosen by the parent, not an atomic subtree kill.

`examples/accept.json` exists on the snapshot and not on this commit. It models accept as ingress `trySend` self-edges. Current `accept.rs` is a blocking `Network::accept`, a blocking send of `Accepted`, and `schedule_after`.

## Local obligations the graph check hides

`lake exe check` prints local failures only when the graph check passes. This file is not expected to pass the graph check. If it did, the local check would still fail, at least on:

- `permanentTarget`: `track_peers` and `manager` send reliably to terminable per-peer stages outside their subtree. Inside `conn`, mux and handlers may send to each other.
- `noBulkSend`: every terminable program that sends, calls, or self-schedules. That is the connection cohort, including `accept`.
- `sendsOk`: any program that sends while staying in the state that already holds the edge, and any return from a high-debt state to a low-debt one (`fetch_blocks` `Timeout` leaves `fetching`).
- `transitionOk` on a core `terminate`, if those error paths were added without marking the core terminable. Marking the core terminable would forbid its ordinary sends.

None of those were edited out to chase a passing check.
