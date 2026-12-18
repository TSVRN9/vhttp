# infer_gfm `put` dropped the goal row on a tie (2026-12-18)

- **Defect**: C5-FIX's parallel-row subsumption (`infer_gfm::put`, 42324bc0) kept the old row when a new row with the
  same terms had an equal constant. On a `!=` edge, the row that carries the goal (`ne_lin`'s split, `uses_goal`) can
  tie a premise row. The goal row was then dropped, so `keep`'s dead row, which prefers goal rows, was never found.
  infer missed the dead `!=` edge of `cmp %rax,%rsi; je` in `tests/infer.rs::len_to_num_frame`, and the out-of-bounds
  store behind it was judged. Fix: on a tie, `put` keeps the goal row (phase-ctasm-lenrel).
- **Escape**: C5-FIX's witness tests did not include a dead `!=` edge decided by two equal-constant parallel rows.
  infer is search, not trust (check_cert re-checks every certificate), so the defect cost precision only, not
  soundness.
- **Class**: C12 (an optimisation drops data that a later step depends on).
- **Catch**: `len_to_num_frame` fails at pc 0x100d with the old tie rule. The dedup now follows the same preference
  that `keep` applies to dead rows.
- **Evidence**: on 7ce0f2f7 (`put` with the old tie rule), `cargo test -p ctasm --test infer len_to_num` fails with
  "rule fails at pc 0x100d". With `put` reverted to `push`, or with the tie fix, it passes.
