# RCA 2026-12-22: a parity known in two pieces, and a fact that names a register twice (key_cert_fill_into)

## Defect

key_cert_fill_into's loop steps `r8` by 2 up to `r9 = 2n`. The store needs `r8 + 2 <= r9`: from `r8 != r9` and both even.

1. On the loop's sixth visit infer derived only `r8 + 1 <= r9`. The projection had used `r9 ≡ 2s` to remove the old `r9`,
   which turned `r9 ≡ 0 (mod 2)` into `2s ≡ 0 (mod 2)`. `cong0` reads only rows over the form's own variables, so it saw no
   parity for `r9`. Which row the projection picks depends on the order of the rows.
2. With that fixed, infer converged and emission then cut the no-wrap fact of `add %r9, %r9`, written `r9 + r9 <= 2^64 - 1`.
   The search for its witness matches one term a variable, so it found none, and dropping it took away `r9 = 2n`.

## Class

The same fact in another form (docs/rca/2026-12-22-ctasm-point-links.md). Rejects only; soundness is unaffected.

## Fix (infer only)

- `cong_in`: a row partly outside the form, plus or minus one wholly outside it, where the outside terms cancel.
- `post_of` sums a variable's terms.

## Catch

ct-check's asm gate: key_cert_fill_into has left tools/ct-asm-pending.txt. No small program was found that needs either
change, as the row order that hides the parity comes from the loop's widening.
