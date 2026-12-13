# CT-ASM judgement: a secret `rsp` could stop two runs at different steps

- **Defect**: `judge_post::post` (CT-ASM B1) accepted a successor state whose `rsp` had a secret lane. `run_root`
  stops when `rip == ret && rsp == rsp0 + 8`, so its stop depends on `rsp`'s value. A certificate with a secret `rsp`
  at a pc whose address equals the return address could make one run return while the other went on: the two
  traces then differ in length, which `ct_asm`'s `same_obs` forbids, yet `cert_ok` held. No shipped verdict changed:
  no certificate is checked yet (B2's `check_cert` is in flight), and `infer` keeps `rsp` an exact public stack
  pointer. Fix (CT-ASM B3a, sound.rs commit e516f694): `post` returns `None` for a state whose `rsp` is not public
  (`gpr(a, Gpr::Rsp).sec != 0`); the judge witnesses (`judge_wit`) state the hypothesis; design §6.4 records the rule.
  B2's exec `check_cert` must mirror it.
- **Escape**: B1 wrote the judgement before the soundness proof existed. The judgement's rules were reviewed against
  the leakage model (the trace's events), not against every value the run's stop condition reads; `run_root`'s stop
  is outside the trace.
- **Class**: C8 INVARIANT TOO WEAK (a judgement rule weaker than what the semantics observes).
- **Catch**: a proof obligation. `sound::lemma_run2` (the lockstep induction for two runs) needs `rsp` public at every
  certified pc to show both runs return at the same step; without `post`'s rule it does not verify, and
  `lemma_cert_ct_given`/`sound_opnd::lemma_cert_ct_steps` (`cert_ok ==> ct_asm` given the group lemmas) call it. The
  whole class (any judgement rule weaker than the semantics) is closed by that theorem: a rule too weak for
  anything `ct_asm` observes fails its proof.
- **Evidence**: before the fix, `lemma_run2`'s two-run return case failed (`returned` in one run, not the other, with
  `a.gpr[4].sec != 0`); with it, sound.rs verifies (quick sound, exit 0).
