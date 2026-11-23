# Gates and tests whose pass criterion was a clock (C19)

Rule 11: tests count operations or bytes, never wall-clock time. Six sites broke it, and each failed on a busy machine with
no code change (the carryover `load-sensitive-gates`, 9b4 Task 7a, 2026-11-17). A seventh effect: a gate that failed on load
hid the gates after it.

## Defect

- `scripts/ct-check.sh`: the crypto selftest ran under `timeout 150` (the 8d addendum's "74 s against 150 s"), the other
  `ct-front` runs under `timeout 300` or `60`, and the ctmir `cargo test` runs under `timeout 600` and `300`. On 2026-11-23
  the unchanged script went red at load 10-20: the same selftest took 241 s of CPU and 327 s of wall, against 74 s and 117 s
  of CPU measured earlier on this tree. CPU time moved by 2-3x with the load (shared cores and caches), so a CPU limit set
  near the measurement would fail the same way, and so would a wall limit.
- quic `tests/input_cost.rs` (slowest single call > 4x + 1 ms) and `tests/crypto_cost.rs` (a time ratio) failed at load 10-40,
  and tls `tests/reader_cost.rs` has the same shape. All three are on phase 9b5's branch, not on phase-sc (open row
  `load-sensitive-9b5`).
- `crates/server/tests/initial_exchange.rs`: a client socket read timeout of 500 ms decided both "the reply arrived" (a slow
  server thread under load failed `recv().unwrap()`) and "nothing was sent" (`assert_silent` passed when 500 ms went by).
- `crates/server/tests/interop.rs`: `curl --max-time 10` made a slow exchange a failure (curl exits 28), in a test verify.sh
  runs through interop.sh. Missed by the first survey.
- `crates/crypto/tests/sha256.rs::sha256_1mib` had `dt < 2 s`; 9b2 Task 10c already replaced it with an allocator-call count.
- Print-only timings (`Instant` in rsa, p256, ecdsa, gcm, ctmir tests) carried no verdict but looked like benchmarks a gate
  could grow out of.
- Incident, 2026-11-23, the masking. On phase-sc, ct-check never got past its 150 s bound under load, and quick.sh and
  verify.sh run the `declassify` gate after ct-check, so declassify did not run at FD-8's close. FD-8 round 2 (4fd4757's
  line) moved `aes128_gcm_open#1` in gcm.rs from line 811 to 894 without updating TRUSTED.md's row; Task 18 was closed with
  "ct-check re-run owed", so the result of the masked gate was never seen. The stale row reached phase-sc and was found only
  when GT-1's own quick.sh run got past ct-check and failed at declassify; fixed in 413811b. The defect itself is C2 (a stale
  line reference), which the declassify gate catches once it runs.

## Escape

- Nothing stated the rule mechanically: rule 11 was prose, so each new cost or selftest test chose a time bound as the easy
  upper limit, and review read "a bound" as "a gate".
- A bound set at 2x a measurement on a quiet machine is a performance gate: the measurement does not hold under load. The
  8d addendum fixed 150 s from one 74 s run.
- `ct-check` had a deterministic number available the whole time (`pass <path> steps=<n>`, MIR steps of the verified
  evaluator) and used it only for per-vector equality in `eval_probe`; the selftest's cost was never gated by it.
- A reply-or-silence socket test has no count to read, so its author used a timer for both directions.
- A sequence of gates that stops at its first failure hides every gate after it. A failure that is noise (load) hides real
  ones, and closing a task with a re-run owed turns the hidden result into an assumption.

## Class

C19 LOAD-SENSITIVE GATE: a pass or fail that depends on elapsed time or machine load, or a gate whose load-induced failure
masks the gates behind it. Status partial (see Limits).

## Catch

- ct-check pins its step counts exactly. `steps_diff` (scripts/ct-lib.sh) diffs each selftest's `pass` lines against
  `tools/ct-driver/expected-steps.txt` vector by vector (crypto, wire, h3, quic; panic vectors included), and `budget`
  compares each run's total with `tools/ct-driver/step-budget.txt` by equality (crypto 832,487,277; wire 53; h3 6,707; quic
  1,086; semconf 100,316, total only: its vectors are pinned by vectors.txt). Steps are deterministic (fixed vectors, fixed
  MIR, pinned toolchain), so load cannot move them and no slack is needed; any change is reviewed and re-pinned with its
  reason in the same commit. A line that is neither `pass <p> steps=<n>` nor `pass <p> panic` fails.
- The time bounds survive only as `hang` (RLIMIT_CPU per process; waiting does not count), each at least 10x the CPU measured
  under load: crypto selftest 3000 s (241 s), other fronts 300 s (at most 1.2 s), semconf 60 s, ctmir eval/interp tests 800 s
  (76 s with a cold build), eval_probe 600 s (48 s). interop.rs keeps `curl --max-time` only as a 300 s wall hang guard
  (the exchange takes 0.6-0.9 s under load); its verdict is curl's exit status and the response bytes.
- initial_exchange: the read timeout is a 30 s hang guard. Silence is checked by order, under stated premises (the shell
  answers one datagram before it reads the next, loopback delivers in order and loses nothing, a datagram creates no later
  sends): the client then sends an unknown-version Initial with its own connection IDs, answered statelessly with a Version
  Negotiation that names them, and that reply must be the next datagram read. The stateless cases are also checked exactly,
  in-process (`Server::on_datagram` queues the expected reply or nothing and holds no connection).
- gate-demos' wait for a worker running Verus was `upto 1200` (a 120 s wall bound) and a fixed `sleep 1`. Both now poll
  process state (`until_or_ended`), which relies on the awaited run ending by itself.
- `scripts/lint-scripts.sh` with `scripts/wallclock-allow.txt`: every time source and guard form (Rust `Instant`,
  `SystemTime`, `elapsed()`, `Duration::`, `thread::sleep`, socket timeouts, `--max-time`, `/proc/loadavg`, `_rdtsc`;
  scripts' `timeout` with any flag, `sleep N`, `hang N`, `front N`, `ulimit -[A-Za-z]*t`, `date +%s`, `$EPOCHSECONDS`,
  `time cmd`, `time.time`) must be listed with its kind and its exact line count, and a hang guard's reason states the loaded
  measurement. A new one fails until a reviewer lists it; a stale entry fails; and a Rust line that asserts on `elapsed`,
  `Instant` or `SystemTime` fails even in a listed file. quick.sh runs it on every change.
- Print-only `Instant` uses in tests were deleted rather than listed (rsa_speed, sign_speed, p256_speed, the timings in
  gcm_64kib, eval_probe, ctmir's json and schema tests).
- The masking is closed structurally (scripts/quick-lib.sh, used by quick.sh). A failing gate no longer stops the run: every
  gate whose inputs exist still runs, a gate that needs another's output (declassify needs ct-check's report) is NOT REACHED
  when that gate did not pass, and the end prints every gate as passed, FAILED or NOT REACHED with a count. A failed or
  unreached gate makes the exit non-zero, so "re-run owed" cannot close a task. Demo: a failing early gate still lets an
  independent later gate run, and all appear in the summary. verify.sh is not changed: it is a straight-line script whose
  final line needs every gate's output, with no loop to run through failures; it stops at the first failing gate, and the
  cat-C19 checker's scope includes it.

## Limits and residue

- Status partial, not closed. By rule 9 a class closes with a proof obligation or a verified checker. The lint, `budget`,
  `steps_diff` and `hang` are unproved shell and awk, and by rules 3 and 4 an unproved script carries no guarantee; the exact
  counts they check are the pass criterion, and a script that stopped checking them would not be noticed. The open row
  `cat-C19` (owner phase 12, as cat-C2 and cat-C4: the scaffold phase merges before a Verus checker exists) is the verified checker that replaces them. The 9b5 sites are the open row `load-sensitive-9b5`.
- The lint does not see a time compared through a variable (`let dt = ..; assert!(dt < ..)`) in a listed file, a clock read
  through a path it does not name, or a wall bound in another language; and a guard's value can change without changing its
  line count, so the reviewer reads the entry's reason. That is why a listed file is reviewed by a person and the count is
  exact.
- A step pin does not see an evaluator that got slower per step; only a hang guard sees that, and only past 10x. Per-step
  speed is performance, which no gate claims. `hang` does not stop a command that blocks without using CPU.
- crates/crypto/tests/dudect.rs measures time and always will: constant time at the binary level is a property of cycle
  counts, and no operation count stands in for it (MIR-level constant time is what ct-check proves, by counting, and
  ct-binary pins the binary's digests). It is `#[ignore]`d and run by hand, in no script. Its hand runs are recorded in
  docs/crypto-binary-audit.md and cited by TRUSTED.md's "Compiler and CPU preserve MIR-level CT" row as unverified sanity
  evidence only: they carry no guarantee (rules 4, 10, 11), which rests on premise P-CPU and the ct-binary digest checks.
  Its load average is printed, never compared, and a noisy run fails its own control. It is listed as `measurement`. The
  wall-seconds print was removed. (Round 1 corrected this paragraph, which first said no verdict cites the file.)
