# gdom's step context omits the facts `acc` reads (2026-12-18, CT-ASM GDOM-G2)

- **Defect**: the frozen statements `gdom_sound::st_p_frame` and `st_p_xfer` (and `g_one`, which G4 composes from
  them) quantify over `gctx`, which has `desc` but not `rel::rel_ok`. A store's or load's slot is `judge_mem::acc`'s,
  and `acc` may bound an access with a span fact of `a.rel` (`span_rel`, Stack and View regions). Every existing
  soundness lemma for a memory access (`sound_acc::lemma_acc_off`, and through it `sound_rel_mem::lemma_step_mem` and
  `sound_rel_keep::lemma_same_keep`) requires `rel_ok`. Without it, the statements are false. Take a View pointer plus
  a wide Num index with a false span fact in `a.rel`. `acc` places the store in the view, so `hit_at` spares every
  stack slot and `p_frame` claims `Post(S(o)) = Pre(S(o))`. The real store can still land on slot `o`, whose window is
  wide enough that `desc(b, t)` holds. Spill and reload (`p_xfer`'s `eq_mem`) fail the same way. L9 (`st_p_rem`) is
  register-only and holds as frozen.
- **Fix (proposed; the frozen statement is the coordinator's)**: add `rel_ok(e, f, a, s)` to `gctx`, and add it to
  `g_one`'s antecedent, so the soundness invariant during the transition is `desc ∧ rel_ok`. At the cutover (§16.7)
  `a.rel` becomes the `GRelS`, and `rel_ok` becomes `grel_ok` of the same entry. G2 proved L5 and L6 over
  `gdom_eff::gctx_r` (`gctx ∧ rel_ok`). With the fix, `st_p_frame_r` and `st_p_xfer_r` are `st_p_frame` and
  `st_p_xfer`.
- **Escape**: the interface froze the `st_*` predicates with no proof attempt. A false `forall` verifies as a spec
  definition, and nothing checks it until someone tries to prove it.
- **Class**: an interface statement over a step whose context drops part of the soundness invariant, which the step's
  semantics lemmas need.
- **Catch**: the statements are proof obligations. `lemma_st_gdom() ensures st_gdom()` (G4) cannot verify while any
  `st_*` is false. The stub gate fails `main` until `gok_at_x` and `gseed_x` are real, and they need G4's composition.
  So the defect cannot reach `main` unproved, and G2 surfaced it at the first proof attempt.
