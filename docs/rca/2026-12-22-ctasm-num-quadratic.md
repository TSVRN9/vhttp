# RCA 2026-12-22: the two p256 roots took 20 minutes each

## Defect

`infer::run` kept every entry in one vector sorted by pc. p256's NUM pass keeps about 10^5 entries, one per call
string, so each new entry moved on average half of a vector of tens of MB, each lookup walked the return chains of all
the entries at the pc, and every `GSTEP` steps `over_mem` read every state again. p256_ecdh took 1190 s of a core on the
machine this was found on, against ct-check's `ta=2000` s for the whole asm stage.

## Escape

The entry count grew with the call strings (docs/rca/2026-12-20-ctfront-oom-past-stop.md), and that fix bounded memory
and counted only it. ct-check's CPU guard is for the whole stage, and a single root's time is printed nowhere. The
commit that let p256 through again (GMEM 3.4e9) was not timed.

## Class

Work quadratic in a structure whose size a later change grew.

## Fix

- Entries are grouped by pc, each with a key of its return chain (`infer_call::chain_key`, compared before `chain_eq`)
  and its estimated bytes, whose total is kept instead of recounted. The entries and their order are the same.
- `rel_x::got_x` (the checker, proved) tries each fact alone before the pairs: most facts an entry keeps are the
  successor's own, and each was found only after every pair with a fact before it.

p256_ecdh went from 1190 s to 350 s with the first, and to 110 s with the second and dead slots dropped
(docs/rca/2026-12-22-ctasm-dead-slots.md), with the same verdict and stack.

## Catch

ct-check's `ta` guard fails the stage. infer is untrusted and carries no cost proof, so nothing higher in the order
applies: its result is checked, its time is only waited for.
