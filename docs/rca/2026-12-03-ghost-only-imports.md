# Spec-only imports broke the plain build while every Verus run passed (phase sc, Task 19)

Status: fixed on phase-sc-t22 (the commit "api_spec spec-fn imports under cfg(verus_keep_ghost)"). The class is caught
by `scripts/quick.sh`, whose Verus step now runs the plain `cargo build -p CRATE` first. New class C22 GHOST-ONLY
BUILD.

- **Defect**:
  - SC-3 (0abbbc9, dd3d9fb) added `api_spec` modules to h3, quic, quictls and the new shell crate. They import spec fns
    by name, for example `use super::h3_vocab::{v_frame, ..};` in h3's `api_spec/h3_step.rs`.
  - `verus!` erases spec fns from a plain rustc build. Each named import of one then fails to resolve with E0432.
    - 13 `use` lines failed across 11 files.
    - Glob imports (`use crate::conn::*;`) do not fail: an empty glob still resolves.
  - So `cargo build -p h3`, and every crate above it, stopped compiling. That includes `crates/server`, the shipped
    binary.
- **Escape**:
  - Verus sets `cfg(verus_keep_ghost)` and keeps the spec fns, so every Verus run passed. That covers `cargo verus
    focus`, `scripts/quick.sh CRATE` and `vcache quick` / `vcache seeds`.
  - The development loop the 2026-12-02/03 rules prescribe runs only those, plus the cheap gates:
    - `quick.sh CRATE` is Verus-only.
    - `vcache quick` runs it.
    - The full quick.sh, whose test gate compiles the plain build, is left to the integrator.
  - The integrator's merge caught it (phase-sc-int 69991c2 failed to build), one step later than it could have been
    caught.
- **Class**: new, C22 GHOST-ONLY BUILD. Code is well-formed under Verus's cfg and not under plain rustc. The usual
  forms are:
  - a named import of an erased spec or proof item;
  - a `cfg` only Verus sets;
  - an exec item that names an erased item.

  The verified build and the shipped build are two compilations of one source. A check that runs only one of them
  vouches for nothing about the other.
- **Catch**:
  - `scripts/quick.sh`'s `verus()` builds the crate plainly (`cargo build --locked -p CRATE`) before its Verus run, and
    fails if that build fails.
  - It applies to every CRATE, CRATE/MOD and CRATE/MOD/FN target, and so to `vcache quick`.
  - `scripts/verify.sh`'s test gate remains the merge-time catch.
  - Catch rank: a fail-closed script (README order 3). No proof obligation can see a compilation Verus does not run.
- **Evidence**: at dd3d9fb, with the new quick.sh copied in, `scripts/quick.sh h3` stops with
  `error[E0432]: unresolved imports super::h3_vocab::v_frame, ..`, then `quick: plain cargo build -p h3 failed`, then
  `quick: verus h3 failed`. Verus never runs.
- **Fix**: each spec-only named import moved under `#[cfg(verus_keep_ghost)]`, the form crypto and ctmir already use.
  `cfg(verus_keep_ghost)` was added to the `check-cfg` lists of h3, quic, quictls and shell.
  `tools/sc_conn_view.py`, the generator of `conn_vocab.rs` and `conn_step.rs`, emits the same attribute, and its
  `--check` passes.
