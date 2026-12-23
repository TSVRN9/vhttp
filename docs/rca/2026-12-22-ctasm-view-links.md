# RCA 2026-12-22: the link of two view lengths dropped at the cap (pkcs8_fill_into)

## Defect

pkcs8_fill_into was rejected at its copy loop's store (5f76f, `out[j]`). The entry there held 47 facts and none between the
index and the loop's end. With the links of the view lengths ranked first but not derived it stopped earlier instead (5f68f).

## Class

Infer precision by luck of a cap (docs/rca/2026-12-22-ctasm-point-links.md is the same class): a fact `L(i) + c <= L(j)`
between two view lengths was held only through registers and slots between them, or as one row in an entry's 64, with no
rank of its own. No instruction can end such a fact, so it is worth more than any other. This only rejects; soundness is
unaffected.

## Fix (infer only; no judge rule)

- `view_links`: a conditional jump's edge gains `L(i) + c <= L(j)` for each pair of lengths that a chain of at most four
  unit two-variable rows links.
- `facts_of` takes these pairs (`len_pair`) first, whatever the cap. Taking every row over lengths alone first instead
  (`-L1 - L2 + 16 <= 0`) broke pem_shape_into.

Both are needed: without either one pkcs8_fill_into is rejected.

## Not fixed

hkdf_expand_into needs `info.len() + 33 <= buf.len()` inside `byte_at`, two calls deep, and there even this link, twice the
cap and longer chains did not carry it on every path (docs/design/ct-asm.md, INF-8).

## Catch

ct-check's asm gate: pkcs8_fill_into has left tools/ct-asm-pending.txt, so ct-check fails if it stops passing. A small
witness program was tried and dropped: it passed without the change, since a register that dies alone is already
projected away.
