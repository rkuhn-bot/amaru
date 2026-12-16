# Checker run

Amaru source: `50636d460061a9fa8acba26d9951f51edd14d5f8`. Checker: this branch at `170f0ad85d11fe8e2b04684cf3b38f55e4bbcfc8`. The Lean sources were not modified.

## Build

```sh
cd formal/deadlock
/usr/bin/time -v lake build
```

Exit 0. Wall clock 6.78 s. User time 15.46 s. Maximum resident set size 705956 kB, from GNU `time -v`. The toolchain was already installed (`leanprover/lean4:v4.35.0`). One `lake build` ran; no other Lean build was in progress.

## Check

```sh
cd formal/deadlock
lake exe check examples/amaru/node.json
```

Exit 1. Stdout, in full:

```text
fail: manager depends on accept, whose untimed peer wait is interior and no timed peer in the cohort can end the chain
fail: accept is a pure untimed peer and its own timeout does not kill the subtree
fail: residual cycle
  (connector, idle) -> (manager, idle) -> (connector, idle)
fail: overflowing mailbox
  mailbox manager: occupancy 1*N+166 > capacity 0*N+190
  mailbox peer_selection: occupancy 0*N+373 > capacity 0*N+190
  mailbox track_peers: occupancy 2*N+0 > capacity 0*N+10
  mailbox select_chain: occupancy 0*N+14 > capacity 0*N+10
  mailbox fetch_blocks: occupancy 0*N+29 > capacity 0*N+10
  mailbox cleanup_replies: occupancy 29*N+0 > capacity 0*N+10
  mailbox validate_block: occupancy 0*N+11 > capacity 0*N+10
  mailbox mempool: occupancy 3*N+1 > capacity 0*N+10
  mailbox block_source: occupancy 0*N+27 > capacity 0*N+10
  mailbox connector: occupancy 0*N+60 > capacity 0*N+10
  mailbox connection: occupancy 7*N+601 > capacity 0*N+10
  mailbox mux: occupancy 48*N+0 > capacity 0*N+24
  mailbox reader: occupancy 1*N+0 > capacity 0*N+10
  mailbox writer: occupancy 1*N+0 > capacity 0*N+10
  mailbox handshake_i: occupancy 2*N+0 > capacity 0*N+10
  mailbox handshake_r: occupancy 2*N+0 > capacity 0*N+10
  mailbox chainsync_i: occupancy 3*N+11 > capacity 0*N+14
  mailbox chainsync_r: occupancy 3*N+0 > capacity 0*N+10
  mailbox blockfetch_i: occupancy 4*N+0 > capacity 0*N+10
  mailbox blockfetch_r: occupancy 2*N+0 > capacity 0*N+10
  mailbox txsub_i: occupancy 3*N+180 > capacity 0*N+10
  mailbox txsub_r: occupancy 2*N+180 > capacity 0*N+10
  mailbox keepalive_i: occupancy 3*N+0 > capacity 0*N+10
  mailbox keepalive_r: occupancy 2*N+0 > capacity 0*N+10
  mailbox peer_sharing_i: occupancy 3*N+0 > capacity 0*N+10
  mailbox peer_sharing_r: occupancy 2*N+0 > capacity 0*N+10
  mailbox done_trap: occupancy 2*N+0 > capacity 0*N+10
```

`lake exe check` also printed the Lean library's existing linter warnings on stderr while it replayed `Deadlock.Graph`, `Deadlock.Semantics`, and `Deadlock.Occupy`. Those warnings are about unused `simp` arguments on this commit. They are not a verdict on `node.json`.

`acceptReport` prints the local check only after the graph check returns `pass`. The local obligations this file would fail are listed in `MAPPING.md`. They were not printed.

## The cycle, in Rust

The printed cycle is the dial.

`manager` handles `AddPeer` by `eff.send` of `Connect` to `connector`. The connector mailbox holds 10. Peer selection can ask for up to 50 upstream dials in the default configuration, so that send parks once 10 jobs are queued (`manager/connector.rs:32`, `connector.rs:95`).

`connector` handles `WorkerDone` by `eff.send` of `ConnectionResult` to `manager` (`connector.rs:101`; the worker's own send is `connector.rs:124`). At most 10 results are in flight. The manager mailbox holds 190, and 10 fits in 190.

That return edge stays in the residual graph because Lemma 1 rejects the manager mailbox as a whole. Its sum is `1*N+166`. The constant 166 is the peer-selection round (150, split across `AddPeer`, `Disconnect`, and `SetLocalUse`) plus `RemovePeer`, `RememberStatic`, `ForgetStatic`, ten `ConnectionResult`s, one `Accepted`, one `FetchBlocks`, and one adopt `NewTip`. 166 is within 190. The coefficient is the `HandshakeComplete` call, one per connection (`connection.rs:486`). A call is never discharged, and any `a > 0` into a constant capacity fails Lemma 1 for every `N`. For `N ≤ 24` the evaluated sum `166 + N` is still within 190. The reported overflow is the coefficient comparison.

While that call is outstanding the connection is inside `do_handshake` and is not reading its mailbox. If the manager is parked on `Connect`, it is not producing the `HandshakeAdmission` reply. The printed cycle closes through `ConnectionResult` rather than through that call. Both waits sit on the manager mailbox, and Lemma 1 keeps every blocking send into it.

## Other residual waits the tool did not print

`render` reports one cycle. The same discharge rule leaves these edges in the residual graph as well. Removing only the dial edge would leave them.

`connection` in `established` calls `HandshakeComplete`. `manager` sends `NewTip` (`b = 180`), `Disconnect` (`b = 180`), `SetLocalUse` (`b = 180`), `FetchBlocks` (`b = 50`), and `Initialize` (`b = 11`) to `connection`. The connection sum is `7*N+601` against a mailbox of 10. The fan-out caps do not fit in that mailbox, so the manager parks on the first connection whose mailbox is full, while that connection may still be waiting for the handshake reply. The `7*N` is five `RemoteUse` sends plus the two handshake results. Those are one message per instance. Lemma 1 still fails them because their coefficient is compared with a capacity coefficient of 0.

Each handler `call`s `Send` on `mux`, and `mux` sends `FromNetwork` back. Calls stay. The mux sum is `48*N` against 24, so the `WantNext` sends stay too. Chain-sync initiator is the clear case of a bound that fits one mailbox and still fails: constant term 11 against capacity 14, coefficient `3*N` against `0*N`. `PIPELINE_DEPTH` is 10 and the mailbox is 14 (`chainsync/mod.rs:27` and `:33`). One instance's pipeline fits. The summed `a` does not. `reader` is the same shape at a smaller scale: one `Read` (`a = 1`) against a mailbox of 10.

`select_chain` in `holding` sends `NewTip` to `fetch_blocks`, and `fetch_blocks` in `idle` sends `FetchNextFrom` back. Select's sum is 14 against 10. Eleven of that is the stand-in for headers with no credit, plus one validation result, one forged tip, and the token itself. Fetch's sum is 29 against 10. Twenty-five of that is one block-fetch batch (`MAX_MISSING_BLOCKS_PER_BATCH`). `compatibility` is `"all"`, so both directions are drawn. A group that keeps `holding` off `fetching` could cut this pair. This file does not supply one, so the cycle is what `"all"` can see, not a proof that `may_fetch_blocks` fails to cut it.

## Overflows that are the stand-in

`peer_selection` prints `0*N+373` against 190. 191 of that is the stand-in for an uncredited `Adversarial` from `track_peers` (one past the mailbox). 180 is one invalid block's announcers, capped at the live-bearer figure. The stand-in alone is over 190. A single ban message fits.

`select_chain`'s 14 and `validate_block`'s 11 are the same kind of stand-in (one past a mailbox of 10) plus, for select, three real single-message producers.

`fetch_blocks` 29, `cleanup_replies` `29*N`, `block_source` 27, and `connector` 60 are production batch or fan-out sizes that really exceed those mailboxes: a block batch of 25, and 50 dials into a mailbox of 10.

## Mailboxes that satisfy Lemma 1

These names are absent from the overflow list. Their blocking sends are discharged. `accept`'s `PullAccept` is among them; the two `accept` lines above are the untimed-peer rules, not the credit check.

- `ledger_check`: one `Tick`, mailbox 10
- `adopt_chain`: one `Adopted`, mailbox 10
- `forge_block`: one `AdoptedTip`, mailbox 10
- `connect_worker`: ten `Job`s, mailbox 10
- `accept`: one `PullAccept`, mailbox 10

`mustFit` was left at the default true. Setting it false would drop the overflow section and leave the cycle and the `accept` lines. It would not discharge any send that Lemma 1 still rejects.
