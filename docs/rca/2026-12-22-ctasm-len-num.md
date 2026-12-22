# RCA 2026-12-22: a loop head forgot that a register is a slice's length (key_cert_fill_into, prime_listed)

## Defect

key_cert_fill_into and prime_listed were rejected at a read guarded by `cmp %len, %i; jae` (583bf, 5a760). `rbx` holds the
slice's length on the way into the loop. The compare's edges cut it to a window, which makes it a number on the back edge,
and the head joined the two as a number with no fact: `rbx = L1` was gone, and with it the bound of the read.

## Escape

`rel::win_le` keeps a fact's variable across a join only between equal kinds, which is sound but took "a length" and "a
number" for values that cannot be compared. Single-loop witnesses compare a length once and leave, so none joined the two.

## Class

One value, two kinds: a fact dropped where only the description of the register changed, not its value.

## Fix

Judge rule LEN-NUM (docs/design/ct-asm.md §15.3), proved in `sound_rel::lemma_len_num` and used by `lemma_rep_eq`. In infer,
`len_links` proposes `r = L(k)` at such a join.

## Catch

Soundness: the proof. Precision: the witness `len_num_loop`, which fails with the rule off (`len_num_x` returning false); its
control has no length check. Both roots have left tools/ct-asm-pending.txt, so ct-check fails if either stops passing.

## Follow-up

The rule's context moved `gdom_eff::lemma_p_rem_r2` past its rlimit under Z3 seed 2 (`scripts/rlimit-seeds.sh ctasm 5`); under
seed 0 it still passed. It had not been given its sibling `lemma_p_rem_r1`'s hides and its own prover. With them its maximum
over 5 seeds is 3,770,600.
