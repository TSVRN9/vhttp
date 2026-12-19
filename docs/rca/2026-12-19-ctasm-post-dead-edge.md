# RCA 2026-12-19: infer missed a dead edge whose contradiction lies in `Post` rows (NUM-C)

## Defect

`infer_g::edge` found a dead edge only through `const_dead` (a premise with no variables and a positive constant) or
a J snap. The projection eliminates `Pre` variables only, so a contradiction among the `Post` rows it keeps was never
derived. rsa_arith_ok's mul_into reaches `test %r8,%r8; je` at 5ad7d with the facts `r8 = r2`, `r2 = 0` and the
window `r8 ∈ [0, 1536]`: the fallthrough's rows `r8' <= r2'`, `r2' <= 0`, `r8' >= 1` contradict each other, yet the
edge stayed live, and its infeasible successor stopped the root at 5ad84.

## Fix

`infer_g::win_dead`: for each register whose window the edge refines, the best one- or two-row upper and lower bounds
(`ubound2`); when they cross, their sum is the `Dead` row. The checker is unchanged (`Dead` is checked by Farkas as
before). rsa_arith_ok now stops at 5acc4.

## Why it escaped

The fixtures for dead edges (`tests/infer.rs::empty_window_kills_edge`) refine a window to empty directly; none had a
contradiction that needs a relational fact.

## Class and catch

Class: infer precision (NUM-W), not soundness: a missed dead edge only rejects. Catch: `tests/witness.rs::rel_dead_edge`
(`r8 = rdx`, `rdx = 0`, then `test %r8,%r8; je` guards a store through an unknown pointer), which fails without
`win_dead`, with a `jne` control that `accepts_g` rejects.
