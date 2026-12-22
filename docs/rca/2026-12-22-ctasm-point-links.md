# RCA 2026-12-22: passing roots leaned on facts no rule kept (der_shape_into, b64_dec_into)

## Defect

der_shape_into was rejected at the head of phase-sc-ctasm (18ce0032) and nothing had said so. 077d00cb's register-point
thresholds (`reg_points`) broke it: 6c7331e2, the commit before, passes. While this was fixed, dropping dead stack slots
(docs/rca/2026-12-22-ctasm-dead-slots.md) broke b64_dec_into the same way. Neither change is wrong. Each only moved which
facts fill an entry's 64, and both roots passed by a fact kept by luck:

1. **der_shape_into.** At the loop head's second visit `r14 <= L0` was known as `s416 + 1 <= s184`, through a slot the first
   visit lacks. A join keeps a fact only over variables both sides have, so the link died there unless `facts_of`
   had also kept the direct one.
2. **b64_dec_into.** `len_caps` stops a widening at a length when a two-variable fact bounds the register. The entry held the
   same bound as the span fact `rdi + r9 <= L1 + 1` with `rdi = 0`, which `len_caps` did not read.
3. **b64_dec_into, behind that.** `run` narrows a successor to its target's window (`pick`), and the join then widened that
   target. The narrow no longer applied, the edge was not looked at again, and emission found it uncovered.

## Escape

ct-check would have failed on der_shape_into, but it was not run on 077d00cb or the three commits after it: the p256 roots
had made the asm stage too slow and too large. The handoff therefore listed the root as passing. For the third, the report
gave only the reason of the retry without caps, which names a stop the first attempt is past.

## Class

Infer precision by luck of a cap (docs/rca/2026-12-19-ctasm-boxed-join.md is the same root and class): a needed fact is
one of several equivalent forms, and only one of them is read. This only rejects; soundness is unaffected.

## Fix

- `point_links`: a join proposes `x + d <= L(k)` for each number `x` that is a different point on each side, and keeps it
  when both sides entail it.
- `less_points`: `len_caps` also reads a fact less its variables whose window is one point.
- `run` repeats a narrowed edge until its target covers it, the last time without the narrow.
- `has_fact` compares terms in any order: `-L0 + r9` and `r9 - L0` were two of the 64.
- The report gives both attempts' reasons (`...; uncapped: ...`).

## Catch

ct-check's asm gate, which fails on a rejected root that tools/ct-asm-pending.txt does not list. It is only a catch when it
runs, so it has to run on every infer change: the asm stage now ends inside its CPU guard and memory cap, about 1,350 s
of CPU for the 40 roots (docs/rca/2026-12-22-ctasm-num-quadratic.md).
