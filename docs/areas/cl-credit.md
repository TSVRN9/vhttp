# cl-credit: what `lives_asleep_rest` asks of credit, and of a drained slot

## Done
- `b6487abfd`: a client with no credit left is given more by the first delivery that takes any (`flow::credit_due`'s `spent`);
  `docs/rca/2026-12-29-credit-kept-from-a-blocked-client.md`.
- `40757a125`: the same as an invariant of `Streams` (`streams::spent::wf_spent`, `recv_stream::spent_ok`).

## Left (row `credit-queued`, and the wake)
- An update of a queued connection can be pending and not yet sent, or in a record loss recovery has not handed on. So flushed
  output does not settle it: `moves::keeps` has to count `Data` and `StreamData` in hand while the slot is in the backlog, with the
  `done_soon` bound (the ruling). The invariant gives "sent or pending" for that proof. A queued connection with no gap and nothing
  delivered untaken owes nothing more than that.
- A drained connection's slot closed at its timer and still in place owes `Wake` at the next clock read: no test written yet.

## For the merge
- `phase-srv-int` b460a5db0 is not merged here: it conflicts with `phase-cl-asleep4` (the base) in `quic/src/conn/cids.rs`,
  `quic/tests/path_given_up.rs`, `shell/src/{amps_named,answers,born_shut,gone_idle,gone_pn,gone_tls}.rs` and
  `tools/textgate-pins.txt`. This branch's own commits conflict with it only in `docs/carryovers.tsv`.
- `rfc-quantity` asks for a new digest of `quic::recv_stream::recv_allowed_err` (no predicate changed).
- `carryovers` fails on the base's merge of `phase-cl-asleep4-spent`, which names no roadmap phase.
- `b6487abfd`'s commit message carries attribution lines, against the rules; not rewritten.
