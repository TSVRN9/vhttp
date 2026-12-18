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
- Fix (CAR-IMM, COORD-CT66): `taint_ops::win8u`. For a 64-bit `add` or `sub` of a constant to an unsigned number
  (`judge_mem::add_range`/`sub_range`, exec `post_xv::win8u_x`), a result window that crosses zero becomes the full
  unsigned window `[0, 2^64)`: the result reads as the machine value. That is the case where the carry is undecided,
  and `p_car` now fires on it.
  - It is proved by `sound_val::lemma_win8u` from `lemma_win8`, since a coarser window still holds the value.
  - Windows that were signed before the step (C8's negative counters) keep `win8`.
  - `tests/witness.rs::c1_car_imm` witnesses the form: on the carry edge of `add $16`, `rax < 16` bounds a read. The
    control, with the `jae` replaced by a nop, is rejected. Without `win8u` the positive fixture is rejected too.
