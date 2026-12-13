# CT-ASM judgement: an indirect transfer through a RELRO slot could fault on an import slot across 2^64

- **Defect**: `judge_ctl::ind_target` (CT-ASM B1) accepts `jmp/call [m]` through an exact image address `o` whose
  RELATIVE slot `rel_slot(img, o)` is "alone" (`judge_mem::rel_alone`). `rel_alone` compares offsets as integers
  (`off_j + 8 <= o || o + 8 <= off_j`), but the run's import-slot check (`sem_ctl::hits_slot` over
  `theorem::ctx_of(img, b).import_slots = {wrap(b + off_j)}`) is modulo 2^64. Counterexample shape: `relro_lo = 0`, a
  RELATIVE rel at `off = 0` (in RELRO), a GLOB_DAT or JUMP_SLOT rel at `off = 2^64 - 1` (any of `2^64-7 .. 2^64-1`),
  an image segment covering offsets `0..8`, and `jmp [rip + d]` with `next + d == 0`. `rel_alone` holds
  (`0 + 8 <= 2^64 - 1`) and `post` gives the successor, but `wrap(wrap(b + 0) - 1) == wrap(b + 2^64 - 1)` is an
  import slot, so `hits_slot` holds and `step` faults: `sound::one_ok` (and `steps_ok(e, Grp::Ctl)`) is false for
  that `Env`. No shipped verdict changed (no certificate is checked yet; a real ELF has no relocation offset near
  2^64).
- **Escape**: B1 wrote the rule against the image's offsets as integers; the run's addresses are modulo 2^64. The
  stated invariant ("no import slot within 8 bytes", judge_ctl.rs) was not checked against `hits_slot`'s arithmetic
  until B3c's step proof.
- **Class**: C8 INVARIANT TOO WEAK (a judgement rule weaker than what the semantics observes), integer vs modular
  address arithmetic.
- **Catch**: a proof obligation. `sound_ctl::lemma_step_ctl` (B3c, `steps_ok(e, Grp::Ctl)` for every `Env`) cannot
  verify while the rule admits the case; with the rule fixed it is the mechanical catch.
- **Fix (proposed, for the coordinator; judge_mem/judge_ctl are B1's shared files)**: make `rel_alone`'s
  disjointness modular, e.g. `forall j != k: 8 <= (off_j - o) mod 2^64 <= 2^64 - 8` (implies today's integer form,
  so `sound_rd`'s `mem_byte` proof is unaffected), and mirror it in B2's exec check.
