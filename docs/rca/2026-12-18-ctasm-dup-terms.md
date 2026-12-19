# CT-ASM: infer's projection read one of two terms on the same variable and dropped every fact on it

## Defect

`loader::load::pratt::key_cert_fill_into` lost every fact on `r15` at `add %r15,%r15` (581e3), so the loop's
`L0 = 8·r15` was gone at its head (581f0) and the load from `fx` was rejected. The checker's effect premise for an
`add` is `aff_eq(d, x)`, `Post(d) - sy·Pre(y) - sz·Pre(z) - c == 0`, which for `y == z` names `Pre(r15)` twice. The
checker sums terms, so the premise is right. `infer_gfm::sys_of2` copied premise rows as they came, and the
projection reads a variable's coefficient with `coef`, which returns the first term only. It saw `Post(r15) -
Pre(r15)` and pivoted on that, so each substitution was wrong by one `Pre(r15)` and the rows after it were dropped or
weakened.

This was an incompleteness, not unsoundness: infer is untrusted, and the checker (`gcert_x`) rejects any fact the
premises do not give.

## How it escaped

No fixture or root had an instruction whose two sources are the same register on a path that needed a relation
through it. Before NUMB5's `rep` frame, memcpy's `rep movsb` killed the stack-slot link anyway, so key_cert stopped
earlier, at 5824c.

## Class

New class: infer's linear algebra assumes rows in normal form (each variable once), but the rows come from the
checker's premise builders, which do not promise it. `coef`, `nz` and `scale_of` all read a row as if it were
normal.

## Catch

`infer_gfm::sys_of2`, the one place premise rows enter infer's system, puts every row through `merge_ts`: each
variable once, no zero term. Every row FM, `take_eq`, `cpivot` and `pair_snaps` see is built from these by
`ev_comb`, which keeps the normal form (`ev_add`). So the class is closed by construction at its only entry.
A proof obligation is not used because infer is untrusted exec code with no spec; its results are checked by
`gcert_x`.

## Evidence

`key_cert_fill_into` with NUMB5's `rep` frame and a trial `take_eq` tie-break (fewest variables, not shipped): before
`merge_ts` no `r15` fact was left at 581e6 and the gdom stop was g@581f0; after it `L0 = 16·r15` carried through
`add %r15,%r15` and the stop was g@5821f, on the loop's second iteration. The shipped configuration (no tie-break)
still stops at 581f0, for the separate pivot reason recorded in ctasm-numb5-report.md.
