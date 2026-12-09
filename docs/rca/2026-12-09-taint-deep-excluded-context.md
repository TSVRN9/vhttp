# An excluded fn's instance held no secret, so the deep test passed what it calls (2026-12-09, CT-PROVE9)

- **Defect**: in the deep tables (crates/ctmir/src/taint_deep.rs), `d_call` took a context instance (`dctx_ok`) only for
  a followed callee. An excluded fn has a body and is analysed but not followed, so it ran only its entry instance, and
  that instance held no secret. The fns it calls then got instances whose contexts were secret-free.
  - **Shipped-claim effect.** A fn reached only through an excluded fn was judged clean by `dflow_ok`, and `allowed_d`
    allowed it, even if it branched on the secret it was handed.
  - **Hygiene effect.** An excluded fn's own flows also read as clean, so its `exclude` was reported needless.
  - **Found** by ct-check's fixture run, the first run of the claim switch (commit 4abc2852). The passing input exited 3
    with `fail needless-exclude ct_taint::decode`. `decode` indexes a table by a secret, so it can never be clean.
  - **Never shipped**: the switch had not been merged.
- **Escape**:
  - `d_closed` is closure under the rules, so a rule that never states a context closes trivially.
  - The exec is proved to imply the spec, so it reproduced the spec's gap.
  - `lemma_dflow_kflow` relates the deep test to the shallow one only where the deep tables cover the shallow ones
    (`dcov`). An empty instance covers nothing, so the lemma is silent there.
  - The prototype (`probe_deep2.rs`, plain Rust) had the same gap: only a followed callee got a context instance. Its
    retire counts therefore rested on it: the 4 under R9-R13 and the 8 under R14 (CT-PROVE9 report, sh3/sh6/sh8). Every
    one of those retired fns reads a value its excluded callers hand it. The first measurement with contexts for
    excluded callees is the exec's, and it retires none of the 28.
- **Class**: C12 TRUSTED SEMANTICS / TRANSLATOR UNFAITHFUL. A rule left out what the semantics does: an excluded fn's
  body runs with the arguments it is handed.
- **Fix**: `d_call` is now `d_call_eff` (the effects, unchanged) plus a second conjunct. When the target is analysed and
  not followed, block `bb`'s instance must hold the arguments' facts (`dctx_ok`). The result and writes stay opaque.
  - Exec: `taint_dcall::x_call_ctx` picks or creates that instance, and `taint_dterm::x_dterm` runs it before the
    effects.
  - `lemma_dcall_top` covers the full table.
- **Catch**:
  - The deep tables were removed from the tree after the measurement (CT-PROVE9: they retired none of the 28 excludes;
    last at 6b5a52d3, wired at 2afdf8f8). The shipped claim has the obligation the deep rule missed: `taint_kind::k_call`
    gives the parameters of every callee with a body (`inst_body is Some`), followed or excluded, its arguments' bits,
    so the kind tables judge what an excluded fn calls with the secret it was handed. Any future refinement of the call
    rule must keep that conjunct.
  - The fixture input of scripts/ct-check.sh fails on any `needless-exclude`, so a context hole that clears an excluded
    fn shows up there.
  - Gate demo "taint: a fn reached only through an excluded fn branches on the secret it is handed" (fixture
    `via_excl` -> excluded `pass_on` -> `branchy`) expects `fail unlisted ct_taint ct_taint::branchy`.
  - The class closes only with the semantic proof (carryover sc-ct-taint-sem).
- **Evidence**: the holed ct-front (built at 4abc2852) on the demo's input prints no failure for `branchy`, only
  `needless-exclude` lines. It fails after the fix (scripts/gate-demos.sh).
