# The budgeted chain's mirrors would go stale once the ACK and send paths move to `rs` (found 2026-12-08, QC6-CUT4/QC6-CUT5)

- **Defect**:
  - On the budgeted chain (`accept_b` connections), QC-6 moves loss recovery onto `rs` (RFC 9002). The connection
    keeps its old per-space records `sent_i/sent_h/sent_1` (the "mirrors") because their next packet number and largest
    acknowledged are read elsewhere.
  - Once `on_frame_b`'s ACK runs on `rs` (`on_ack_frame_rs`), nothing raises the mirror's `largest_acked`. Yet
    `pn_encode_len` (RFC 9000 §17.1) and `room_for` read it. Every packet number would then be encoded at the length
    for "nothing acknowledged" (full range). That still meets §17.1's bound but is pessimal, and it would grow the
    header for the whole life of the connection.
  - Two more fields of the same kind:
    - The probe flags `probe_i/h/1`: tx_collect read them to add the PING probe, while the PTO now fires on `rs`
      (`probes_owed`, A.9). A probe owed on `rs` would never be sent, and its space's timer stays disarmed while it is
      owed (QC6CUT5-R3), so loss recovery would stall.
    - The placeholder PTO: `pto_spec` reads the placeholder `recovery` (constant `PLACEHOLDER_PTO_US`, its own
      `pto_count`) for the idle timeout, path expiry and drain (RFC 9000 §10.1, §10.2), not `rs`'s PTO period.
  - Found by QC6-CUT4's design review, before the ACK switch landed. No release carried it.
- **Escape**:
  - Each mirror field had its own invariant (`SentPackets::wf`: largest acknowledged below the next number) but none
    tying it to the store that is now its source of truth. A field nobody writes keeps its last value forever and still
    satisfies its own invariant, so every proof went through.
  - The readers (`pn_encode_len`, `probe`, `pto_spec`) prove facts about the field, never about what it stands for.
- **Class**: C7 (completeness: a required write missing). Subclass "stale mirror": a ghost or exec copy of another
  component's state, written by a path that a migration bypasses, with no invariant tying it to its source.
- **Catch** (a proof obligation, preference 1):
  - The tie in `wf_pn` (conn/parts.rs, ruling QC6CUT4-R5): with `rs` present, every mirror holds no record, and its
    `largest_acked_spec()` equals the store's. Any step that changes a store's largest acknowledged and not the mirror's
    (or the reverse) fails `wf` at its next `ensures`. `on_ack_frame_rs` raises the mirror (`raise_largest_acked`), and
    `lemma_rs_conn` requires the equality for every `rs` step.
  - `lt_ok` beside it: a space with no records has no loss time, so a send never meets a stale loss time.
  - The probe flags are no longer read on the budgeted chain: `probe_owed(k)` reads `rs`'s `probes_owed`, and
    `commit_record_b` consumes the probe through `rec_step_sent`. The pre-cutover chain, gated `!budgeted()`, still
    reads the flags.
  - The placeholder PTO goes through the same discipline: `pto_spec` reads `rs` (closed in QC6-CUT6: `pto_max`, ruling QC6CUT6-R6).
- **Evidence**: with the tie in `wf_pn` and `on_frame_b`'s ACK on `rs`, leaving out `raise_largest_acked` fails
  `on_ack_frame_rs`'s `final(self).wf()`, through `lemma_rs_conn`'s requirement
  `c1.sent(k).largest_acked_spec() == c1.rs->0.store(k).largest_acked_spec()`.
