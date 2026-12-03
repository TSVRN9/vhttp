# Spec fns imported by name broke the plain (non-Verus) build of h3, quic, quictls and shell (phase sc, Task 19)

Status: fixed for h3 (h3_step.rs, its generator header tools/sc_rel/h3_step.json) and for Task 21's own modules on
phase-sc-t21; open on phase-sc-t19's quic and quictls `api_spec` modules (the integrator's, see below). C22.

- **Defect**:
  - `verus!` emits spec fns only where ghost code is kept (`--cfg verus_keep_ghost`: Verus's own runs and the
    shipped Erase-mode build of `.cargo/shipped.toml`). A plain `cargo build`/`cargo test` has no such fn, so a `use`
    that names one fails with E0432. A glob (`use m::*;`) does not.
  - Task 19 (phase-sc-t19, 0abbbc9/dd3d9fb) wrote spec modules that import spec fns by name: h3
    `api_spec/h3_step.rs:25` (`h3_vocab::{v_frame, ..}`), quic `api_spec/{conn_api,conn_step,conn_vocab,h3s_ensures,
    pipe_step}.rs` (12 sites), and so quictls and shell, which depend on quic. Every plain build of h3 and of each
    crate above it failed, `server` included, so `scripts/test-gate.sh` (quick.sh's and verify.sh's tests) could not
    build the workspace.
  - Task 21's first commit (59c92da) repeated it in its four `api.rs` files.
- **Escape**:
  - The wave's dev loop (common-brief: `quick.sh CRATE`, `vcache quick`, `vcache seeds`) runs Verus only. Verus sets
    `verus_keep_ghost`, so every name resolves and every gate the loop runs is green. No step of the loop builds the
    crates the way `cargo test` does.
  - The test gate, which would have failed, runs only in the full quick.sh and verify.sh, which the brief leaves to
    the integrator.
- **Class**: new, C22 DUAL-BUILD DIVERGENCE. The tree is compiled two ways (with and without ghost code); code valid in
  one and not the other passes every gate that compiles only the first. Spec-fn imports by name are the instance;
  a `cfg(verus_keep_ghost)`-only item used from exec code would be another.
- **Catch**: `scripts/test-gate.sh` (quick.sh, verify.sh: a build failure is a failure) builds every crate without
  ghost code, so no instance reaches main. Fix pattern: a spec fn is imported by glob or under
  `#[cfg(verus_keep_ghost)]` (declared in the crate's `check-cfg`). Proposed for the dev loop (coordinator's call):
  `vcache test CRATE` for each crate a task changes, so the divergence shows on the task's branch, not at the merge.
- **Open**: phase-sc-t19's quic sites above, listed for the integrator in T21-report.md; Task 20 edits the same
  modules, so the fix belongs at the merge (and in tools/sc_conn_view.py and tools/sc_rel.py's headers, so `--check`
  stays green).
