# cl-credit: what `lives_asleep_rest` asks of credit, and of a drained slot

## Done
- `b6487abfd`: a client with no credit left is given more by the first delivery that takes any (`flow::credit_due`'s `spent`);
  `docs/rca/2026-12-29-credit-kept-from-a-blocked-client.md`.
- `40757a125`: the same as an invariant of `Streams` (`streams::spent::wf_spent`, `recv_stream::spent_ok`).

- A queued open connection, its client not moved, owes no credit for data at a clock read (`rest_credit::lemma_slot_heard`,
  `uses_rest::settled_duty`). `moves::keeps` did not have to grow: recovery has handed on all it found at every clock read
  (`settled::clocked_ok`), output is flushed, and what the delivery queue still holds the limits leave room past
  (`streams::spent`). So no `done_soon` bound for `Data` was needed; one would have been false by pumps alone, as a pump serves one
  queue entry and an entry may hold only a FIN.

## Left
- A drained connection's slot closed at its timer and still in place owes `Wake` at the next clock read: no test written yet.

## For the merge
- `phase-srv-int` b460a5db0 is not merged here: it conflicts with `phase-cl-asleep4` (the base) in `quic/src/conn/cids.rs`,
  `quic/tests/path_given_up.rs`, `shell/src/{amps_named,answers,born_shut,gone_idle,gone_pn,gone_tls}.rs` and
  `tools/textgate-pins.txt`. This branch's own commits conflict with it only in `docs/carryovers.tsv`.
- `rfc-quantity` asks for a new digest of `quic::recv_stream::recv_allowed_err` (no predicate changed).
- `carryovers` fails on the base's merge of `phase-cl-asleep4-spent`, which names no roadmap phase.
