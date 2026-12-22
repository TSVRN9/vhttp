# Verified HTTP/3 server

This is an experiment to write an http server from scratch proving its correctness with verus-lang. With agents, code is cheap and exploits are too. I think it's likely that software will transition to being written by LLMs and formally verified at compile-time, and I'd like to get a peek into this potential future. WIP!

## Goals:
- write an HTTP/3 server that makes the same assumptions as verus (not checking LLVM, rustc) conformant to current standards
- crypto also only reliant on verus
- additional checker to prove bounds on running time (DOS mitigation)
- become actually usuable?

AI generated text below:

## Design
Rust + Verus. Design documents are kept outside the repository (the owner's working notes). Phases, their order and the open work: `docs/roadmap.md`. Names and RFC annotations: `docs/conventions.md`.

## Install Verus (pinned)

Download `verus-0.2026.10.04.426d8b0-x86-linux.zip` from the GitHub release `release/0.2026.10.04.426d8b0` and unzip it into `~/.local/opt/verus/0.2026.10.04.426d8b0/`, so the binary is at `~/.local/opt/verus/0.2026.10.04.426d8b0/verus-x86-linux/verus`. Rust toolchain 1.98.1 must be installed via rustup. Override the location with `VERUS_HOME`, which must point at the `verus-x86-linux` directory that contains `verus` and `cargo-verus`.

## Install ShellCheck (pinned)

`scripts/lint-scripts.sh` (in quick.sh and verify.sh) fails without the ShellCheck version `tools/shellcheck-pin.txt` names. It needs no
root: download `shellcheck-v0.11.0.linux.x86_64.tar.xz` from the GitHub release `v0.11.0` of `koalaman/shellcheck` (sha256
`8c3be12b05d5c177a04c29e3c78ce89ac86f1595681cab149b65b97c4e227198`) and put its `shellcheck` on `PATH`, for example in `~/.local/bin`.

## Verify

    scripts/verify.sh

verify.sh also needs binutils (`objdump`, `nm`, `ar`): its binary gate (`scripts/ct-binary.sh`) pins the `objdump --version` line, so a different binutils fails it until update protocol step 7 in `docs/crypto-binary-audit.md` is followed.

While working, `scripts/quick.sh` checks only what changed since the merge-base with main: Verus on the touched crates and
their dependents (dev-dependents too), their tests, the cheap gates, and ct-check, ct-binary, interop or gate-demos when the paths call for them.
`scripts/quick.sh quic/frags` (a module) or `scripts/quick.sh quic/conn/Connection::accept` (one fn) runs Verus alone.
Each step prints its time. A quick run is not a gate and vouches for no commit; only a clean verify.sh run does.

Between edits, `scripts/dev.sh` gives an answer in 2 to 6 s: it verifies only the items that differ from HEAD (or a named
`CRATE/MOD[/FN]`) in a cut copy of the crate under `~/.cache/devfast`, taking every other proof as true. It is not a check.

`cargo build` and `cargo test` work with the pinned toolchain (`.cargo/config.toml` lets rustc accept crypto's `ct` tool
registration). The shipped server is not a plain `cargo build --release`: it is the analysed build, Verus's Erase mode with
`-Zinline-mir=no` under the MIR dumper (`.cargo/shipped.toml`, `scripts/ct-lib.sh`'s `shipped`); `scripts/ct-binary.sh`
builds it as `target/ct-binary/release/server`.

## Requirements coverage (Duvet)

    cargo install duvet --version 0.4.3 --locked
    scripts/duvet.sh

It fails on an unannotated MUST that `tools/duvet-open.txt` does not list. The report is written to `.duvet/reports/report.html`.
