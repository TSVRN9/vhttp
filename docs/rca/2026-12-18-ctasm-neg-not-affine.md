# `neg` dropped every relation through its register (2026-12-18)

- **Defect**: `rel_alu::aff` (and `aff_x`) list the 64-bit register forms whose result is affine in a source (mov,
  add, sub, inc, dec, lea, shl, imul by a constant) but not `neg` (`d = -d`). Without the transfer equality the
  edge out of `neg %r11` has no premise linking `r11'` to `r11`, so every fact through `r11` is dropped.
  seal_ct_into's vector prologue computes `r10 = n - r11; neg %r11; rax = n + r11 + 1`; after `neg` the relation
  `r10 = n - r11` was gone, so the loop exit lost `rax = r10 + 1` and with it `rax + 1 <= rbx`.
- **Escape**: the affine list was built from the forms the first roots used; nothing checks it against the ISA's
  affine forms.
- **Class**: transfer coverage (a sound rule's case list misses a form, so precision is lost silently).
- **Fix**: 0666a8f7 (branch phase-ctasm-ptrnar-neg) adds `Neg` (`aff1(d, -1, 0)`), proves `val_alu` for it
  (`lemma_fv_un`), and the witness `tests/witness.rs::neg_aff` (accepted only with the case; control rejected). It is held: with it pem_shape_into
  rejects at 59990 (infer fragility, COORD-CT74/CT77), and seal_ct_into still stops at a5369 because the join at
  a5360 drops `rax + 1 <= rbx` (the vector edge states it only as `rax - rbx - r11 <= 0` with `r11 <= -1`).
  phase-ctasm-ptrnar does not carry it; the coordinator decides.
- **Catch**: `neg_aff` (with 0666a8f7). Still open: `not` (`d = -d - 1`) is affine too and missing.
