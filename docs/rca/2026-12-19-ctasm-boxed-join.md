# RCA 2026-12-19: a box-implied row dropped below FCAP broke a loop join (der_shape_into, INF-REG)

## Defect

NUMB5's `infer_g::boxed` drops an entry fact of three or more variables that the windows' box alone gives. It applied
on every edge, also when the entry was far below FCAP. At der_shape_into's loop head (0x58ec0) the first visit has point
windows (`r14 = 1`), so the loop's three-variable link to the length is box-implied there and was dropped. The join
with the second visit then had no row on that side to keep, and the widened entry lost `r14 <= L0`. The load
`movzbl -0x1(%rax,%r14,1)` at 0x58f08 failed.

## Fix

`facts_of` now has three tiers. The first pass in row order keeps a box-implied row when one of its terms has a point
window (`boxed`'s `pts` false): the window holds the row only until a join widens it. If that pass reaches FCAP, the
NUMB5 pass runs as before (row order, every box-implied row dropped), and after it, at the cap, the ranked pass. So
an entry gets either a superset of its NUMB5 facts, while they fit, or exactly the NUMB5 facts.

der_shape_into passes again. key_cert_fill_into (0x5821f), hkdf_expand_label_into and verify_data (0xaf275) keep their
stops. A first attempt that kept every box-implied row below the cap moved hkdf_expand_label_into back to 0xaf250: the
extra rows pushed its entries over FCAP, and the ranked pass replaced the row-order one.

## Why it escaped

NUMB5 was measured on its own branch, which had FCAP 256 (INF-5 lowered it to 64 on phase-sc-ctasm). There the facts
around the loop came out differently, and der_shape_into passed. The two changes met first in NUMB5's merge of
phase-sc-ctasm (760c3201), and no ct-check ran on it. The STMT2 merge (6cfaf2d9) brought the root back to the gdom
stage, where it failed.

Bisect (STMT2 merge tree, infer files swapped in): a744bd03 (INF-5/6, no NUMB5) passes; 6951f60c (NUMB5, FCAP 256)
passes; 760c3201 (both) fails; HEAD with `boxed` removed passes.

## Class and catch

Class: infer precision (a window-implied fact is no longer implied once a join widens the window). This only
rejects; soundness is unaffected. Catch: ct-check's asm gate fails on a reject of any root that tools/ct-asm-pending.txt
does not list, so a passing root that regresses fails the merge gate. That is how this one surfaced, and it was pended
as INF-REG.
