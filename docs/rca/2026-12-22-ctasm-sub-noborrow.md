# RCA 2026-12-22: a subslice's length lost its link to the subslice's end (prime_listed)

## Defect

prime_listed compares `&oct[a..b]` for public `a`, `b` read from memory. The code checks `b - a` for a borrow and then
`b <= oct.len()`. infer kept `n + a <= 2^64 - 1` and `n + a ≡ b (mod 2^64)` and not `n + a = b`, so the slice's end was not
tied to the buffer's, and the first read in `big::eqv` was rejected (5a747).

## Escape

J snaps a form its bounds leave one multiple in, and the judge accepts this one. infer tried a form's bound only as one row,
or as a sum of single bounds when a length is among the terms, and below 2^62, where these are at 2^64.

## Class

Infer narrower than the judge: the certificate exists and is not looked for. Rejects only; soundness is unaffected.

## Fix (infer only)

`pair_snap`: three unit terms, congruent mod 2^64, bounded by a row on two of them and one on the third. Only a snap to a
point is kept, so the projections stay small.

## Catch

The witness `sub_noborrow_slice` fails with `pair_snap` off; its control reads the byte after the slice. prime_listed has
left tools/ct-asm-pending.txt.
