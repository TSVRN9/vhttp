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
