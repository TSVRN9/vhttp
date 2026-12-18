# `neg` dropped every relation through its register (2026-12-18)

- **Defect**: `rel_alu::aff` (and `aff_x`) list the 64-bit register forms whose result is affine in a source (mov,
  add, sub, inc, dec, lea, shl, imul by a constant) but not `neg` (`d = -d`). Without the transfer equality the
  edge out of `neg %r11` has no premise linking `r11'` to `r11`, so every fact through `r11` is dropped.
  seal_ct_into's vector prologue computes `r10 = n - r11; neg %r11; rax = n + r11 + 1`; after `neg` the relation
  `r10 = n - r11` was gone, so the loop exit lost `rax = r10 + 1` and with it `rax + 1 <= rbx`.
- **Escape**: the affine list was built from the forms the first roots used; nothing checks it against the ISA's
  affine forms.
- **Class**: transfer coverage (a sound rule's case list misses a form, so precision is lost silently).
- **Fix**: CONG (137e9028, COORD-CT78) added `Neg` to `aff` independently; this branch found the same gap from
  seal_ct_into and drops its own copy. With it seal_ct_into still stops at a5369: the join at a5360 drops
  `rax + 1 <= rbx`, which the vector-exit edge states only as `rax - rbx - r11 <= 0` with the window `r11 <= -1`
  (the other entry has `rax = 1`, `rbx >= 2`). That join is the next root (ptrnar-report.md).
- **Catch**: `tests/infer.rs`'s wrap_img fixture (`neg %rax`, with `not %rax` as its control), from CONG. Still
  open: `not` (`d = -d - 1`) is affine too and missing from `aff`.
