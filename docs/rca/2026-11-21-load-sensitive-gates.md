# Gates and tests whose pass criterion was a clock (C19)

Rule 11: tests count operations or bytes, never wall-clock time. Six sites broke it, and each failed on a busy machine with
no code change (the carryover `load-sensitive-gates`, 9b4 Task 7a, 2026-11-17).

## Defect

- `scripts/ct-check.sh`: the crypto selftest ran under `timeout 150` (the 8d addendum's "74 s against 150 s"), the other
  `ct-front` runs under `timeout 300` or `60`, and the ctmir `cargo test` runs under `timeout 600` and `300`. On 2026-11-23
  (this scaffold task) the unchanged script went red at load 10-20: the same selftest took 241 s of CPU and 327 s of wall,
  against 74 s and 117 s of CPU measured earlier on this tree. CPU time moved by 3x with the load (shared cores and caches),
  so a CPU limit set near the measurement would fail the same way, and so would a wall limit.
- quic `tests/input_cost.rs` (slowest single call > 4x + 1 ms) and `tests/crypto_cost.rs` (a time ratio) failed at load 10-40.
  These are on phase 9b5's branch (9b2 Task 8 item 4 removed the quic wall-clock half on 9b2); they are not on this branch.
- `crates/server/tests/initial_exchange.rs`: a client socket read timeout of 500 ms decided both "the reply arrived" (a
  slow server thread under load failed `recv().unwrap()`) and "nothing was sent" (`assert_silent` passed when 500 ms went by).
- `crates/crypto/tests/sha256.rs::sha256_1mib` had `dt < 2 s`; 9b2 Task 10c already replaced it with an allocator-call count.
- Print-only timings (`Instant` in rsa, p256, ecdsa, gcm, ctmir tests) carried no verdict but looked like benchmarks a gate
  could grow out of. Fix commit: the one that carries this file.

## Escape

- Nothing stated the rule mechanically: rule 11 was prose, so each new cost or selftest test chose a time bound as the easy
  upper limit, and review read "a bound" as "a gate".
- A bound set at 2x a measurement on a quiet machine is a performance gate: the measurement does not hold under load. The
  8d addendum fixed 150 s from one 74 s run.
- `ct-check` had a deterministic number available the whole time (`pass <path> steps=<n>`, MIR steps of the verified
  evaluator) and used it only for per-vector equality in `eval_probe`; the selftest's cost was never gated by it.
- A reply-or-silence socket test has no count to read, so its author used a timer for both directions.

## Class

C19 LOAD-SENSITIVE GATE: a pass or fail that depends on elapsed time or machine load. Also a sibling of C4 (a gate that
fails the wrong way), with the direction reversed: this one fails closed on noise.

## Catch

- ct-check: `budget` (scripts/ct-lib.sh) sums the `pass <path> steps=<n>` lines of each selftest report against
  `tools/ct-driver/step-budget.txt` (crypto 915,000,000 for a measured 832,487,277; wire 60 for 53; h3 7,400 for 6,707;
  quic 1,200 for 1,086; semconf 110,000 for 100,316). Steps are deterministic, so load cannot move them, and a change
  that makes a vector do more work fails. The time bounds survive only as `hang` (RLIMIT_CPU per process, so wall time and
  waiting do not count), each at least 10x the CPU measured for that command: crypto selftest 3000 s (241 s measured under
  load), other fronts 300 s (at most 1.2 s), ctmir tests 800 s (76 s with a cold build), eval_probe 600 s (48 s).
- A budget does not see an evaluator that got slower per step; only a hang guard sees that, and only past 10x. This is a
  stated limit, not a gap in the pass criterion: per-step speed is performance, which no gate claims.
- initial_exchange: the read timeout is a 30 s hang guard. Silence is proved by order: the server answers one socket's
  datagrams in order, so after the datagram under test the client sends an unknown-version Initial (answered statelessly with
  Version Negotiation) and the next datagram read must be that reply.
- gate-demos' wait for a worker running Verus was `upto 1200` (a 120 s wall bound) and a fixed `sleep 1`. Both now poll
  process state (`until_or_ended`: until the condition holds or the awaited process has ended).
- `scripts/lint-scripts.sh` with `scripts/wallclock-allow.txt`: every time source (Rust `Instant`, `SystemTime`, `elapsed()`,
  `Duration::`, `thread::sleep`, socket timeouts; scripts' `timeout`, `sleep N`, `ulimit -t`, `date +%s`, `time.time`) must be
  listed with its kind (print-only, measurement, hang-guard, protocol-timer, poll) and its exact line count, so a new one
  fails until a reviewer lists it with a reason; a stale entry fails; and a Rust line that asserts on `elapsed`, `Instant`
  or `SystemTime` fails even in a listed file. quick.sh runs it on every change.
- Print-only `Instant` uses in tests were deleted rather than listed (rsa_speed, sign_speed, p256_speed, the timings in
  gcm_64kib, eval_probe, ctmir's json and schema tests).

## Limits and residue

- crates/crypto/tests/dudect.rs measures time and always will: constant time at the binary level is a property of cycle
  counts, and no operation count stands in for it (MIR-level constant time is what ct-check proves, by counting, and
  ct-binary pins the binary's digests). It is `#[ignore]`d, run by hand, in no script, and cited by no verdict; its load
  average is printed, never compared, and a noisy run fails its own control. It is listed as `measurement`. The wall-seconds
  print was removed.
- The lint is a shell script over a regex: it does not see a time compared through a variable (`let dt = ..; assert!(dt <
  ..)`) in a listed file, a clock read through a path it does not name, or a wall bound written in another language. That is
  why a listed file is reviewed by a person and the count is exact. Like every shell gate it is an unproved script and carries
  no guarantee (TRUSTED.md); the guarantee is the deterministic counts in the gates themselves.
- The 9b5 sites (tls `reader_cost`, quic `input_cost` and `crypto_cost` on phase-9b5) must be converted when that branch
  merges; the lint will list them as unlisted time sources there.
