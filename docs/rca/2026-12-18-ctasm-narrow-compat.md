# CT-ASM: target facts were compared with the successor before its Narrow, so a narrowed register's facts never transferred

## Defect

An edge's `Narrow` (J's window use) narrows the successor `b` to `wnar(b, ws)`. infer's fixpoint (`absorb`,
`keep_ok`) kept a target fact when its variables mean the same in the narrowed successor and the target
(`tgt_ok(nb, c, ..)`). The checker (`gedge_ok`'s `tgt_cov(q, b, ..)`) and infer's emit (`cover`) compared them with
`b` before the narrowing. Narrow exists to give the target a tighter window, for example NUMB2's signed `[-7, 64]`
narrowed to `[0, 64]`. Once it does, `win_le(b's value, target's value)` fails for that register, so every fact
naming it was uncoverable. infer then dropped those facts at emit and re-ran, which lost memcpy's `rdx + r8 <= 64` at
`sub` and with it the `rep movsq` bound (fixture `memcpy_tail`).

This was an incompleteness, not unsoundness: the checker only refused.

## How it escaped

No fixture narrowed a register that a later fact names. NUMB2's `narrow_signed_win` reads the narrowed value once
through its window, and the per-root runs stopped in the fixpoint before emit ever reached the mismatch.

## Class

The same as docs/rca/2026-12-18-ctasm-seed-prem.md: infer and the checker each decide inline which state an edge's
target is compared with, and they drift.

## Catch

- `gedge_ok` compares the target with `wnar(b, ws)`, the state the target's window order (`le_base`) already uses.
  Infer's fixpoint and emit compare with the same `nb`.
- Proof: `gdom_sound_cert::lemma_wnar_nu2`. The narrowed successor reads every variable as `b` does, because a
  narrowed register's representative is its value under both.
- `tests/witness.rs::memcpy_tail` names a narrowed register in a later fact.
