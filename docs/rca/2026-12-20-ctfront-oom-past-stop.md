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

## Correction (2026-12-22, measured)

The memory was not gdom's. `infer::infer` runs the NUM pass first (`infer::run`), and that pass held it all: 145,000
entries (3.7 GB resident) when it aborted, against 5,000 to 10,000 for a gdom pass. An entry is kept per call string,
and the unroll's 9 `full_round` call sites times `sbox_ct`'s call sites below them give `sbox_ct` over 180 strings, each
with its own copy of the callee's states. The NUM pass had a fuel (`ASM_FUEL`, 100M steps) that this never reached.

## Fix and catch

Both passes now estimate the bytes of their entries and worklist (`infer_call::state_mem`) every `GSTEP` steps and
reject past `GMEM` (`memory` for the NUM pass, after which the gdom pass still runs; `gdom memory` for gdom), so a
memory limit is a reject with a report line and never a lost report. With the unroll applied again, seal_ct_into
reports `memory; gdom: rule fails` at its header copy instead of aborting. infer is untrusted, so the bound carries no
proof obligation: a wrong estimate costs a reject or, at worst, the old abort, never an accept.
