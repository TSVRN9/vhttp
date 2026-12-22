# RCA 2026-12-22: a zeroed stack buffer took the caller's spilled registers with it (packet_keys_into, verify_data)

## Defect

Two, met one after the other in `memset(info, 0, 514)`, whose buffer ends where hkdf_expand_label_into's saved
registers start:

1. `judge_sse::rep_reg` ended a `rep stos`'s span at the pointer's largest offset plus the count's largest. memset
   aligns with a head `rep stosb` of `k <= 7` bytes and then stores the rest, so the pointer is `dst + k` and the count
   falls as `k` grows: the two largest never meet, and the span reached up to 12 bytes past the buffer. The saved `rbx`
   (the output pointer) was in those bytes and came back unknown.
2. With the end taken from the facts, infer still did not find the fact. `infer_g::pair_snaps` gave all single
   congruences one budget, spent it on those modulo 2^64 (one per copied register) and never reached the residue
   modulo 8 the tail's count needs.

## Escape

The gdom facts were there (the span access was proved by one), but only the bounds check read them (`span_rel`); the
write's effect on the slots used the window. No witness had live data right after a `rep` buffer: the memcpy and memset
witnesses return at once. The stop showed 100 instructions later, at the first use of the lost pointer, in the caller.

## Class

One quantity, two derivations: a check by facts with an effect by windows.

## Fix

Rule REP-END (docs/design/ct-asm.md §15.3): a span ends at the least of the window's end and `-c` for each NUM fact
`ptr + eb*rcx + c <= 0`. It only narrows the span of a write already proved in bounds (`sound_rel_acc::lemma_rep_end`).
`pair_snaps` takes the residues under 2^64 first, each with its own budget.

## Catch

Soundness: `sound_sse_rep::lemma_rep_reg` (a proof). Precision: the witness `rep_end_spill`, a pointer spilled right
above a buffer that a head and a tail `rep stosb` zero. It fails with the rule off, and its control (one byte more, the
spill's) must be rejected. A proof cannot stand for precision, since rejecting is always sound.
