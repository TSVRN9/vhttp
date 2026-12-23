# gdom's window premise claimed a stack slot's window outside the stack (2026-12-18, CT-ASM GDOM-G3)

- **Defect**: `gdom_prem::bnd` turned every variable's window into facts. For a stack slot `S(o)` it used the slot's
  `AbsVal` window. But `rel::val` reads a slot outside the stack (`!in_slot`) as 0, and `desc` says nothing of such
  a slot (`slot_ok` is vacuous there). So a slot entry at an offset outside the stack with a window not holding 0
  (a number in `[5, 10]`, say) made `p_bound` claim `5 <= S(o)` of a state where `S(o)` is 0. The frozen statement
  `st_p_bound` (L8) was false, and a certificate could have used that premise. No checker used it yet: `gok_at_x` was
  a stub that rejects.
- **Fix**: a slot's window is widened to hold 0 (`[min(lo, 0), max(hi, 0)]`), with no `lt` and no `Len(k)` form,
  since neither holds of 0. Registers keep their exact window. `p_bound`'s signature cannot see the frame or `Env`, so
  it cannot test `in_slot`. The `st_p_bound` statement is unchanged.
- **Escape**: the interface (GDOM-IF) froze the premise parts and their lemma statements before any proof. The window
  facts were transcribed from the old 3-term domain's register rules, which never named slots. The slot case was not
  checked against `val`'s out-of-stack branch.
- **Class**: C-new "an interface spec frozen ahead of its proof states something false". It is the risk of rule 14's
  interface-first order.
- **Catch**: a proof obligation. `gdom_edge::lemma_p_bound` proves `st_p_bound()`, and `st_gdom()` (which G4's
  `lemma_st_gdom` proves) includes it. That puts every premise part behind a lemma that Verus checks, so a false
  premise fails verification. With the old `bnd`, `lemma_bnd_s` cannot be proved: its out-of-stack case needs
  `lo <= 0`.
