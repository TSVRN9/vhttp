#!/bin/sh
set -eu
set -o pipefail
# x86-cold.sh: the first of the two tables of docs/x86/calls.md, from `rt_start` to where the allocator is set up, holds of the static
# executable and its MIR (scripts/static-build.sh dump). And three tables that are wrong are refused: one with a call left out,
# one whose entry takes for granted what no caller gives, and one where a function's result is said to be what it is not. Four minutes at most.
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
T=$root/target/static
bin=$T/x86_64-unknown-linux-gnu/release/os-static
fail() { echo "x86-cold: $*" >&2; exit 1; }
for f in "$bin" "$T/mir/mir-os_static-bin.json" "$T/mir/image.txt"; do [ -s "$f" ] || fail "no $f: scripts/static-build.sh dump"; done
out=$(mktemp -d)
export X86_STATIC="$bin" TV_STATIC="$T" ONLY=all_f ALL=1 ROOT=rt_start SECS="${SECS:-240}"
for c in 1 less more gives; do
    COLD=$c cargo test --release --locked -p x86 --test walk all_functions -- --exact --nocapture > "$out/$c" 2>&1 || { tail -20 "$out/$c" >&2; fail "COLD=$c"; }
done
# the test says so itself; a run that skips the check is none
grep -q '^THE FIRST TABLE HOLDS, ' "$out/1" || fail "the table was not checked"
for c in less more gives; do grep -q '^the first table: a walk' "$out/$c" || fail "the wrong table ($c) was not refused by a walk"; done
grep '^THE FIRST TABLE HOLDS, ' "$out/1" | sed 's/^/x86-cold: /'
