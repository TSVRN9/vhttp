# RCA 2026-12-22: gdom's certificate ran out of fuel and said "uncovered successor" (finished_key)

## Defect

`infer_g::emit` makes every entry's witnesses, drops the facts some edge cannot witness, and starts over until a round
drops nothing. Each round made all the entries' witnesses again. finished_key's 1,889 entries spent the 265 M units of
fuel the fixpoint had left before the drops settled. A witness search without fuel answers "none", so from there every
fact was dropped, the loop bound `rax < 0x100` in sha2::compress lost its premises, and the root was rejected with
`uncovered successor of at pc` of the loop's `jne`.

## Escape

The fixpoint (`run`) stops with `gdom fuel` when none is left; `emit`, written later, did not look. The message named a
pc and a rule, so the stop read as a missing domain rule. The five tls::schedule roots shared it or stood behind it.

## Class

A resource bound reported as a verdict (the class of docs/rca/2026-12-20-ctfront-oom-past-stop.md: a limit met in one
place shows up as a reason in another).

## Fix

- A round makes only the witnesses of entries that lost facts since. A witness into such an entry stays, less the lost
  facts' (`cut_all`), and an entry whose edge finds an uncovered fact keeps the witnesses it did find.
- The witnesses get their own `GFUEL`, not what the fixpoint left.
- `emit` rejects with `gdom fuel (witnesses)` once the fuel is gone.

verify_data's witnesses take 55 M units, packet_keys_into's 215 M in 17 rounds.

## Catch

The message: a reject caused by fuel can no longer name a rule. finished_key and verify_data are no longer in
tools/ct-asm-pending.txt, so ct-check fails if either stops passing. infer is untrusted: `check_cert` proves each
certificate, and whether infer finds one carries no proof.
