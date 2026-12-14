# ct-structure demos planted nothing after a codegen-unit split (2026-12-08, KX-COST merge)

- **Defect**: scripts/gate-demos.sh's ct-structure demos edited the split crypto dump with patterns that matched only a
  call's section form (`.text._R…_6crypto6bignum8select_n-0x4`). KX-COST (21c483dd) grew the crypto rlib from one codegen
  unit to two, so `pow_step_ct` now calls `select_n`, and `p256_ecdh` calls `scalar_in_range`, by symbol
  (`crypto::bignum::select_n-0x4`). The demo's `sed` deleted nothing, the unchanged dump passed, and gate-demos failed with
  "ct-structure: select_n inlined into pow_step_ct: the gate PASSED the bad input". ct-structure.sh itself was right: its
  `relre` accepts both forms, and ct-binary passed (209 fns).
- **Escape**: the demos copied one of the gate's two relocation forms by hand instead of sharing `relre`. KX-COST ran
  ct-binary but not gate-demos, so the mismatch surfaced at the coordinator's merge gates.
- **Class**: C4 GATE-FAIL-OPEN (a demo whose planted edit can match nothing would report the gate as weak, or, if the
  expected text also appeared, pass while exercising nothing).
- **Catch**: the demos now build every pattern with `csre`, a copy of `relre`'s construction that sits beside it in
  scripts/gate-demos.sh, and edit through `csdel` and `csget`, which die when the call they plant or delete is absent.
  A demo can no longer run on an edit that changed nothing.
- **Evidence**: on the KX-COST merge tree the old demo planted nothing (above); with `csdel`, `pow_step_ct`'s dump loses
  its one `select_n` call, and gate-demos passes.
