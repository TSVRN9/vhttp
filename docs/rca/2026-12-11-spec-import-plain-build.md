# Spec-fn imports that only the Verus build resolves (2026-12-11, CUTOVER)

- **Defect**: commit 367ae770 (CUTOVER/N7) added `crates/quictls/src/qsg/paths.rs` with `use super::receive::refeed_post;`
  and `use super::pump::{crypto_post, drain_post, refeed_post2, step_post};`, imports of spec fns. A plain `cargo build`
  erases spec fns, so the imports did not resolve and quictls (and every crate above it) stopped building outside
  Verus. Fixed in the CUTOVER cutover commit: both imports carry `#[cfg(verus_keep_ghost)]`, as every other spec import
  in the tree does.
- **Escape**: the step was judged green by Verus alone (quic, quictls, shell verified) and pushed; the plain build,
  which `scripts/quick.sh` and `~/.cache/vgate/cheapgates` both run (`cargo check --workspace --all-targets`), was not
  run before the push. The next cheapgates run caught it.
- **Class**: C22 DUAL-BUILD DIVERGENCE (the Verus build and the plain build disagree).
- **Catch**: the existing one, the all-targets plain build in quick.sh and cheapgates; the fix is in the workflow: an
  implementer runs cheapgates before every push, not only at the end of a task (CUTOVER followed it from this point).
