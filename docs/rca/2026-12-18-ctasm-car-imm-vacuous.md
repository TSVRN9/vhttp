# CT-ASM: C1 `Car`'s immediate form never fires

## Defect

`gdom_prem::p_car` gives a carry fact's relation only when the written register's window is unsigned (`uvl`).
For `add $k, x` or `sub $k, x` the judge shifts a window that may wrap below zero: a full window plus 16 becomes
`[16 - 2^64, 15]`. Every case where the carry is undecided by the windows therefore leaves a window with `lo < 0`,
and the guard fails. In the remaining cases the windows already decide the carry, so the fact adds nothing.

The register form (`add %rdx, %rax`) does fire, because a sum of two wide windows is clamped to the full unsigned
window. `tests/witness.rs::c1_car` witnesses it. The immediate fixture (`mov %rsi,%rax; add $16,%rax; jb; cmp $64;
ja; movzbl -16(%rdi,%rax)`) is rejected at the read, and the state dump shows `rax` in `[-(2^64-16), 15]`.

This is an incompleteness, not unsoundness.

## How it escaped

The rule was written and proved against its statement, and no fixture exercised it end to end. Its guard and the
judge's window shape were never checked together.

## Class

A rule whose guard cannot hold in any state its trigger produces (a vacuous rule).

## Catch

- The COORD-CT63 witness policy: every premise part and checker extension has a fixture in `tests/witness.rs`
  that must be accepted through gdom. A rule with no such fixture is reported as vacuous.
- Open, for the coordinator: the fix is to make the judge's result window of a 64-bit `add`/`sub` by an immediate
  the full unsigned window when the shifted window crosses zero, as the register form already gets. The Car fact
  then fires on both edges. This changes `judge_post`'s window rule and its proofs, so it is outside C5-FIX.
