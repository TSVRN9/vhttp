# CT-ASM statement: writable image bytes were pinned to their ELF values and public

## Defect

`entry_ok`'s `elf::loaded` fixed every image byte to its value in the ELF file (or the zero fill), the writable
`.data` and `.bss` bytes included. `pub_eq` then made all image bytes public. Two consequences:

- **The theorem was vacuous for real runs.** std writes `.bss` and `.data` during startup (argv, the panic count,
  thread and allocator state), so by the time a root runs no real entry state meets `entry_ok`. `ct_asm` therefore
  said nothing about any real execution. Recovering it would have needed a frame argument ("the run never reads a
  byte that changed") that nothing stated or proved.
- **Mutable statics were treated as public constants.** The judge read a writable static as public and accepted a
  branch on it, whatever secret code outside the root had stored there.

CTASM-ATTACK reproduced the second: a branch on a `.bss` word was accepted.

## How it escaped

`loaded` was written as the loader's postcondition, the state right after `execve`. That is the right model for code
and RELRO, but not for the state at a root's entry, which comes later. Non-vacuity was checked by `entry_sat`, which
exhibits *a* state, not a real one, so the gap between "satisfiable" and "met by the program's real states" went
unnoticed. No adversarial review asked whether the hypotheses hold where the claim is meant to apply.

## Class

A hypothesis of the theorem that real executions do not meet: it pins state that other code mutates between load and
entry. The non-vacuity witness passes, but the claim does not apply.

## Catch

- `elf::img_w` names the image bytes that are writable once loaded: those of the segment the loader maps there, if
  it is writable and they are outside RELRO.
  - `loaded` fixes only the other bytes.
  - `seed::in_image_ro` names the remaining bytes, and `pub_eq` equates only those, so a writable image byte is
    secret.
- **The judge reads only read-only image bytes.**
  - `judge::code_byte` decodes only non-writable bytes.
  - An image access needs `judge_mem::span_ro`: inside RELRO, or reached by no writable segment.
- **The proof follows.** `sound::agree` and `in_reg` cover read-only image bytes only, and `lemma_span_image` and
  `lemma_code_byte` derive `!img_w` from the judge's checks.
- `tests/attack.rs::writable_static_is_secret` covers it.
- **Class sweep:** each `entry_ok` clause was checked against the state at a real root entry.
  - Mapped canonical addresses, the stack range, and views (the caller's) hold there.
  - The read-only image and RELRO hold there (never written after loading, P-OS 2).
  - The writable image bytes were the only clause pinning mutable state.
