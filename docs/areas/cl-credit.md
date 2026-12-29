# cl-credit: what `lives_asleep_rest` asks of credit, and of a drained slot

## Done
- `b6487abfd`: a client with no credit left is given more by the first delivery that takes any (`flow::credit_due`'s `spent`);
  `docs/rca/2026-12-29-credit-kept-from-a-blocked-client.md`.
- `40757a125`: the same as an invariant of `Streams` (`streams::spent::wf_spent`, `recv_stream::spent_ok`). Ready: seeds 0-4
  and `cargo test` pass.

- A queued open connection, its client not moved, owes no credit for data at a clock read (`rest_credit::lemma_slot_heard`,
  `uses_rest::settled_duty`). Ready: seeds 0-4 and `cargo test` pass. `moves::keeps` did not have to grow: recovery has handed on all it found at every clock read
  (`settled::clocked_ok`), output is flushed, and what the delivery queue still holds the limits leave room past
  (`streams::spent`). So no `done_soon` bound for `Data` was needed; one would have been false by pumps alone, as a pump serves one
  queue entry and an entry may hold only a FIN.

## Left: the wake (row `closed-wake`), waiting for a ruling
- A Closed connection keeps its slot until it is droppable. Its timer is gone (`next_timeout()` is `None`), so at each clock read
  `Wake` is owed and `keeps` refuses it.
- How long: `backlog_step` reaps one stream entry a pump (`streams::DeadStreams::reap`). Measured with a throwaway probe at quic's
  level (64 peer streams, `close`, `on_timeout` far ahead, `retire`, events and CID updates polled): 66 `backlog_step` calls until
  `is_droppable`. A queued connection is pumped once in up to 204 turns and `moves` allows 1024 for `Wake`. The drain period is time,
  not turns, so it can end before any of those pumps.
- So the two ruled fixes do not work: the closing unit cannot free it (the teardown is bounded per step), and counting it in hand
  while queued has no `done_soon` bound.
- Proposed (not started): the server keeps a timer on such a slot, no later than the connection's end, until it drops it. Then
  `debt` has no `Wake` and `keeps`, `moves` and the statement stand. The cost: the timer unit runs again on a slot that is queued
  anyway, and the contracts on who has a timer (`settled::clocked_ok`'s `timers_armed`, quic's `next_timeout`) change.

## For the merge
- `phase-srv-int` b460a5db0 is not merged here: it conflicts with `phase-cl-asleep4` (the base) in `quic/src/conn/cids.rs`,
  `quic/tests/path_given_up.rs`, `shell/src/{amps_named,answers,born_shut,gone_idle,gone_pn,gone_tls}.rs` and
  `tools/textgate-pins.txt`. This branch's own commits conflict with it only in `docs/carryovers.tsv`.
- `rfc-quantity` asks for a new digest of `quic::recv_stream::recv_allowed_err` (no predicate changed).
- `carryovers` fails on the base's merge of `phase-cl-asleep4-spent`, which names no roadmap phase.
