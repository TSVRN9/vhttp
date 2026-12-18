# CT-ASM: infer's projection pivoted on a point equality and erased the relations through it

## Defect

`loader::load::pemshape::pem_shape_into` passed on the CAR-IMM branch and was rejected at pc 59aa5 ("rule fails")
once CAR-IMM was merged with L7-IMM. L7-IMM's `pair_snaps` turns a point window and its congruence
(`G1 ≡ c (mod 2^64)` with window `[c, c]`) into the equality `Pre G1 = c` before projection. `infer_gfm::project`
then took that equality as its pivot (`take_eq`) and substituted `c` for `G1` in every row, so a relation such as
`G0 + G1 - L1 + 1 <= 0` became one on `G0` alone and the relation between the loop counter and the length was lost
at `inc %rcx` and again at the spill kill (`mov %ebp,%ecx`, 599c8). The checker was right to reject: the facts the
next entry needs were no longer derived.

This was an incompleteness, not unsoundness: projection only drops facts.

## How it escaped

Each branch was gated alone. CAR-IMM's fixtures had no point window, and L7-IMM's had no relation through the
point-windowed variable, so neither exercised the pair. The merge was the first tree with both.

## Class

Gaussian elimination on a single-variable equality: the pivot is exact, but it replaces a variable by its current
value, so every relation that variable carried is gone once the value changes. FM on the two inequalities keeps
them (`v <= c` and `v >= c` combine with each relation row by row).

## Catch

- `infer_gfm::take_eq` never pivots on a single-variable equality. It prefers a multi-term `±1` pivot, then any
  multi-term one; with none, it moves each point equality into two inequality rows and leaves the variable to FM.
- `tests/witness.rs::infer_point_pivot`: a counter reset to a point value, spilled length, relation needed after the
  reset; accepted with the fix, rejected with the old `take_eq` (checked by swapping the file), control rejected.
