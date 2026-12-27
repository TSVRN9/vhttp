# A hide of a spec fn its query does not use stops the whole-crate run (2026-12-22, cl-ptoloss2-reset)

- **Defect**: `quic::conn::rec_ack::rs_on_ack` said `hide(ld_step)`, and nothing its query uses reaches `ld_step`. Verus
  prunes the definition from the query and still names its fuel constant, so the whole-crate run panics: "generated ill-typed
  AIR code: use of undeclared variable `fuel%quic!api_spec.ld_run.ld_step.`", with 0 verified. The panic also hid that the
  fn took 8,181,988 in the module's shared query, over the cap.
- **Escape**: `scripts/dev.sh` accepted the fn: it verifies a cut copy, and says itself that it is no check. The whole-crate
  run is the first to see it, and it had not passed since the hide was written (389359ce1).
- **Class**: C11 PROOF-BUDGET FRAGILITY (a hide added for cost).
- **Catch**: fail closed: the run exits 1, so nothing false was accepted. The hide is gone, and the fn has a query of its
  own (`spinoff_prover`): 5,124,370.
- **Class status**: open. A useless `hide` is still found only by the whole-crate run. Run `scripts/quick.sh CRATE` before
  committing a `hide`.
- **Evidence**: `scripts/quick.sh quic` exit 1 with the hide; exit 0 on ce3ef6450.
- **Again (2026-12-26, cl-owes3)**: `Streams::send_op_at` and `send_op_at_b` kept `hide(ent_told)` and `hide(marks_by)` after 94455de2f moved
  the proof that used them into `lemma_op_done`. Five seeds of quic, over an hour, gave 0 verified. dev.sh had passed the module on
  every seed. The module form of quick.sh meets the crash too, in 2 minutes: `scripts/quick.sh quic/streams::acked`.
  So: after a proof is moved out of a fn that has `hide`s, that run on its module, before the commit.
