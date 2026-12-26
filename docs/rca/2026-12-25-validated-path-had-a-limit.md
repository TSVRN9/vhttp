# A validated path had a limit all the same (cl-r7, 2026-12-25)

- **Defect**: `AmpBudget` went on counting the bytes sent after the address was validated, and its budget was then `u64::MAX - sent`. RFC 9000 §8.1 limits a server only "prior to validating the client address". After 2^64 bytes to one address a
  connection would have had nothing it may send, for ever, with no ground in the RFC. No run gets there; the contract said so all the same, and a proof has to take it as it is.
- **Escape**: `budget_spec` said what the code did, and its doc comment repeated it. What it was read for, "the limit is not passed", holds of a budget too small. Nobody had asked that a validated path is held back by nothing.
  Found stating why a connection with a close to send goes silent (e5-deadlines): "§8.1 held it back" needs "the address was not validated", which was false.
- **Class**: C6, a contract that says what the code does and not what the RFC asks.
- **Fix**: once validated the budget is `u64::MAX`, and the bytes are not counted any more.
- **Catch**: a proof. `AmpBudget::lemma_budget_valid` (path.rs has it by path), which `api_spec/held.rs` needs for the ground of a silent end (`gone::lemma_over` over the run, `unproved` of the lives).
- **Evidence**: with `budget_spec` as it was, `lemma_budget_valid`'s ensures is false for every `sent > 0`.
- **Sweep**: every other `u64::MAX - x` in crates/quic saturates a time (lifecycle.rs, ack_track.rs, recovery/spaces.rs, p10a.rs); none is a limit on bytes.
