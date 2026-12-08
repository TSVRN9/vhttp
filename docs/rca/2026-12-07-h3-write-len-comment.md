# `H3Api` left its outputs' lengths unbounded: the section bound lived in a comment (phase sc, H3-WLEN)

Status: fixed on phase-sc-h3wlen (515f2efe interface, 5ae931ea proofs).

- **Defect**:
  - No `H3Api` ensures bounded the length of a `StreamWrite` h3 emits. `response_wire` (crates/h3/src/conn/spec_responses.rs)
    constrained only the decoded field section. A non-minimal QPACK encoding could pad the HEADERS payload without limit,
    and the relation still held.
  - `one_response_f` (send_response) and `answered_outs` (h3's own 501 and 421) both go through it. The other ops'
    writes were bounded by their relations, but no ensures stated that bound.
  - The bound the design relied on was "the encoded section is at most `fields_size + 2`", and it was only a comment
    (crates/h3/src/api.rs:46). `encode_section_c` proved it inside h3, but no contract exported it.
  - Consequence: the glue (`H3ServerG`, crates/quic/src/h3s_*.rs) could not prove its pending-queue byte bound,
    `h3s_inv`'s `h3s_pending_bytes <= H3S_PENDING_BYTES`, after it queued h3's outputs. h3 has already committed to those
    outputs, so the glue cannot refuse them. That makes `H3ServerApi`'s memory cap unimplementable over `H3Api` as frozen.
    H34F2 found this as obligation E (.superpowers ledger, H34F-report.md).
  - Fix (ruling H34F-R6):
    - Every output-emitting `H3Api` op ensures `h3_writes_le(outs_view(..), bound)`, with the bounds as named open spec
      fns in api.rs: `h3_resp_write_max(resp)` (`fields_size + 2 + body + 32`, the glue's `h3s_resp_over` expression),
      `h3_body_write_max(d)`, `h3_ctrl_write_max()`, `h3_answer_write_max()`, and 0 for reset and STOP_SENDING.
    - `response_wire` now carries the encoder's bound. `H3Conn` proves the trait clauses over the step relations
      (api_spec/h3_wlen.rs), and `lemma_write_wire` proves the bound from `encode_section_c`'s and
      `encode_field_section`'s length ensures.
- **Escape**:
  - The bound was true of the code and stated in prose next to the contract, so nobody reading the contract saw a gap.
  - `sat_H3Api` and the P6 lemmas check satisfiability and close codes, not resource bounds on outputs.
  - The only consumer that needs the bound is the glue's byte invariant, and that was the last thing written: H34F2
    reached it before the queue ops.
- **Class**: C25 (unimplementable contract). The caller's memory bound depends on a callee bound that the callee's
  contract omits. Related: C29 (a gap recorded in prose: the claim lived in a comment), defined on phase-sc-cfix.
- **Catch**:
  - Proof obligation: the glue's queue invariant is proved against `H3Api`'s ensures. Verus proves each
    `h3_writes_le` clause in `impl H3Api for H3Conn`.
  - Mechanical: `tools/sc_rel.py --check` (quick.sh, verify.sh, cheapgates) has an `out_bound` check. Every `H3Api` fn
    whose signature returns `CapVec<Output>` must state `h3_writes_le(outs_view(` in its ensures (code, not a comment),
    and a trait with no such fn fails too.
    - Demos: gate-demos.sh "sc_rel: an output-returning H3Api fn without a write-length ensures" and "... only in a
      comment".
    - The script carries no guarantee: it is a text check, and Verus proves the clause.
- **Evidence**: before the fix, api.rs:46's comment was the only statement of the section bound. The glue's H34F2 attempt
  stopped at obligation E. After the fix, h3 verifies whole (1571 verified), and `sc_rel.py --check` fails when the
  clause is removed from `send_body` or commented out on `on_stream_data`.
