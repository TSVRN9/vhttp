# cl-acts-paths: what recovery's acts still lack of several paths

## mm-left-outlived: closed
The statement, not the server: a challenge that went to a path no longer ago than three of the longest PTOs before the client left it is a
validation underway (RFC 9000 §8.2.4, §9.3): `master::underway`, asked by `owes_left` at the act that left.
`critic::debt::lemma_left_outlived_rejects` refuses the old rule; `lemma_left_path_unasked_rejects` still refuses a server that left a path
with none underway.
Not excused: a path that answered a later challenge before it was left (`lemma_answered_since_underway_rejects`); the first form of
`underway` did.

## mm-dropped-act: closed, its premise was false
No running server evicts a path. `Paths::evict_for_new` and `replace_path` have no caller in a connection or in the shell:
a step of a connection keeps every path it held (`conn_paths_kept`, and `conn_paths_within` of a datagram, in quic's `conn_step` relations),
and a slot's address of a path only goes in, never changes (`theorem::path_of`). So recovery never starts a path's round trip or window a
second time for an address it had, and there is no `Act::Dropped` to write. The act is owed by the change that wires the eviction
(row sc-cf-path-evict). phase-cl-paths and phase-cl-actok close the same row by a proof (`lemma_none_dropped`); at a merge theirs stands.

## mm-path-act: two of six gone, open
- (6) `roads::led_there` had an excuse: no act where the slot had no address for the active path before or after. `quictls`'s `receive_step` and
  `pump_step` now say `conn_fed::trs_lawful` of the connection before and after (exec code unchanged: `wf` gave it), so the active path is held;
  with `slot_paths::lemma_slots_on_paths` the slot has its address. `critic::roads::lemma_silent_stay_rejects` lost its `on_road` premise.
- (2) was closed by dq-migrate-zero-cid before this branch.
- Left: (1), (3), (4) and (5) of the row, each a lift through the ID table, the MTU probe or `last_valid`. None started.

## mm-rec-paths: not started
phase-cl-paths has most of the whole-life acts of several paths, against its own `on_path`; porting them is row mm-int-path (that branch).

## Where it stopped (2026-12-28, usage limit)

**Done**, handed over at b2389c50c (Ready: 42b1c046f): mm-left-outlived, mm-dropped-act, dq-ack-path closed; mm-path-act (6) and the
server half of (1) (a DCID shared across paths); `path_ok`, `challenge_out` and `underway` narrowed. This supersedes the older text above
where it says a lost challenge still counts, or that (1) is not started.
Not run on that: seeds 1-4 of the dq-ack-path and shared-ID modules, crates that depend on quic since those merges, cargo test on the
final tree, ct-check since f2db1e968, prepush, mutants.

**Left**
- mm-chal-lost (the server fails `underway`): WIP, unverified, in docs/wip/chal-lost.patch on branch claude/http3-recovery-acts-paths-f92731
  (notes in docs/wip/README.md there). No PTO resend timer; a loss recovery declares never reaches the path table; a further
  challenge restarts the three PTOs; quictls, shell, the new test and `PATH_BYTES` 152 -> 184 unchecked.
- mm-path-act (1) statement half (row text: per-path ID history, or a ruling), (3), (4), (5); mm-rec-paths; rows path-* and the second
  half of path-challenge-out-wide.
- The other patches in docs/wip on that branch are merged now; ignore them.

**Next step:** in chal-lost.patch, have the sent record name the challenge and the lost backlog mark its path, then draw fresh data in
`on_datagram` / `on_timeout` with a deadline in `next_timeout`.
