# infer_g re-queued an unchanged loop entry until gdom fuel ran out (2026-12-18, CT-ASM LOADER2)

- **Defect**: `infer_g::absorb` treats a successor as covered only when `gcovers` shows the stored entry's facts and
  congruences from the successor's facts, windows and congruences. A `gjoin` at pkcs8's tail copy loop (5f836) kept
  a congruence on a point register, `r10 ≡ 2^63 - 32 (mod 2^64)`, which the back edge carries only as `r10`'s
  window. `cent` reads congruences only, so every visit failed the cover test, joined, produced the same entry and
  queued it again. The loop ran until `GFUEL` (300M) was spent and the root reported `gdom fuel` instead of its real
  stop. Completeness only: the certificate is still checked by `check_cert`, and infer is untrusted search.
- **Fix**: `gcovers` also accepts a congruence whose terms are unit multiples of point registers with the right sum
  (`cwin`), and a fact the span-fact chain search (`ent_chain`) gives, the same evidence `mirror` used to add it.
- **Escape**: the cover test and the join use different evidence (the join's facts come with windows and snaps;
  the cover test sees congruences alone). Before LOADER2 the loop was never iterated: its first access failed.
- **Class**: precision class of NUM-W (an untrusted search step weaker than the step it must agree with).
- **Catch**: `absorb` no longer queues a joined entry equal to the stored one (`le_base_x` both ways and `gsub` both
  ways): a join that changes nothing is a fixpoint, whatever the cover test missed. With `cwin` disabled, pkcs8
  still reaches its real stop (5f810) instead of `gdom fuel`.
