# `decode_pn` failed its overflow check under Z3 seed 1 after unrelated additions (found 2026-12-09, CONN-MEM)

- **Defect**: `crate::pn::decode_pn`'s `expected - low + truncated` (crates/quic/src/pn.rs) failed Verus's arithmetic
  overflow check under `smt.random_seed=1` in the whole-crate seed run on phase-sc-connmem. pn.rs had not changed. The
  fn verified alone under the same seed, and the whole crate verified under seeds 0 and 2. The facts the check needs
  (`low <= expected`, `expected <= PN_MAX`, `truncated < win`) were all in context, but only implicitly, through the
  `lemma_win` and `lemma_decode_pn_bound` ensures and the match on `largest`. Whether Z3 found them depended on the
  solver state that the module's earlier queries left behind, and that state moved when CONN-MEM added declarations
  elsewhere in the crate.
- **Escape**: none. The seed gate (scripts/rlimit-seeds.sh) caught it before merge, which is that gate's purpose.
- **Class**: C11 (proof budget fragility, Z3 path perturbation; docs/rca/2026-11-16-smt-order-fragility.md).
- **Fix**: `decode_pn` states the three bounds in one assert before the subtraction, and runs in its own solver
  process (`#[verifier::spinoff_prover]`), so the module's earlier queries no longer steer it. The ensures are
  unchanged.
- **Catch**: the seed gate, unchanged. It runs every crate under 3 seeds in development and 5 in the final run.
