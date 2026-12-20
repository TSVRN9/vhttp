# RCA 2026-12-20: clearing one root's stop sent a later root's analysis into a ct-front OOM (seal_ct_into)

## Defect

CT-SRC-2 unrolled AES rounds 1-9 in `crypto::aes::encrypt_rk` through an out-of-line `full_round`, which cleared
quic::hp::hp_mask's stop (0xa9b9a, the round loop's round-key index). quic::pkt_ct::seal_ct_into (pending, DOM-LEN)
had stopped at the same encrypt_rk pc. With that stop gone its analysis ran on into gcm_sel and the header copy, and
ct-front aborted with "memory allocation of 14336 bytes failed" under ct-check's 6 GiB `ulimit -v` (`front_kib`)
before gdom's fuel (GFUEL 300M) ran out. ct-check fails a run whose ct-front exits without a report, so the whole asm
step failed, not just the pending root.

## Why it escaped

ct-asm-one runs one root at a time and printed the abort as `error <root>`, which read like a pending root's reject.
Gdom bounds its work by fuel but not its memory (`GSt.cache`, `gs`, `work` grow per visited state), so a root can
exhaust memory before it exhausts fuel. Nothing showed that a stop removed in one root moves the stop of every root
that shares the callee.

## Class

A checker pass bounded in steps but not in space: progress on a shared callee turns a sound reject into an abort.

## Fix and catch

On this branch the unroll is reverted (hp_mask goes back to pending) so ct-check stays green; commit 4983688e keeps
the unroll for when it can land. The catch belongs to ct-front's owner: gdom should count its states against a cap
and reject with `gdom memory` (as it does for fuel) instead of aborting, so a memory limit is a sound reject and never
a lost report. Until then ct-asm-one's `error` lines must be read as tool aborts, not rejects.
