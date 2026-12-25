#!/bin/sh
set -eu
set -o pipefail
# static-build.sh [dump] [cargo build options]: builds the server as a static executable without libc (docs/x86/runtime.md) at
# target/static/x86_64-unknown-linux-gnu/release/os-static and fails if it still imports anything
# or has a relocation left.
# ct-driver is the compiler's workspace wrapper, as in the shipped build, so the MIR it writes is that of the executable. With
# `dump` it writes target/static/mir/mir-os_static-bin.json (CT_LAYOUTS=all, docs/x86/mir.md §4) and image.txt beside it: for each symbol
# of the executable's code a line `<address> <size> <symbol> <id>`, the id of its row in `insts`, `-` for a symbol with none.
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
fail() { echo "static-build: $*" >&2; exit 1; }
. "$root/scripts/ct-lib.sh"
T=$root/target/static
crates=
if [ "${1:-}" = dump ]; then
    shift
    crates=os_static
    # the driver never overwrites a dump, and cargo does not know that a dump is missing: this crate is always built again
    rm -rf "$T/mir"
    touch crates/rt/src/main.rs
fi
drv=$(ct_driver "$T/driver") || exit 1
bin=target/static/x86_64-unknown-linux-gnu/release/os-static
# cargo does not know either that the compiler's wrapper has changed: every crate is built again by a new one
if [ -e "$bin" ] && [ "$drv" -nt "$bin" ]; then find crates -path '*/src/lib.rs' -exec touch {} +; fi
CT_LAYOUTS=all shipped "$drv" "$T/mir" "$crates" --config .cargo/static.toml build --release --locked \
    --target x86_64-unknown-linux-gnu --target-dir target/static -p rt --bin os-static --no-default-features --features exe,nostd "$@"
und=$(nm -uD "$bin" 2>/dev/null; nm -u "$bin")
[ -z "$und" ] || fail "undefined symbols: $und"
if readelf -rW "$bin" | grep -q 'R_X86_64_'; then fail "$bin has relocations"; fi
if readelf -lW "$bin" | grep -q 'INTERP'; then fail "$bin names an interpreter"; fi
if [ -n "$crates" ]; then
    [ -s "$T/mir/mir-os_static-bin.json" ] && [ -s "$T/mir/syms-os_static-bin.txt" ] || fail "no dump"
    # one symbol can be the name of several instances (types that differ in lifetimes only): the first is kept
    nm -S --defined-only "$bin" | awk 'NR == FNR { if (!($2 in id)) id[$2] = $1; next }
        $(NF - 1) ~ /^[tTwW]$/ { s = $NF; sub(/\.llvm\.[0-9]+$/, "", s); print $1, (NF == 4 ? $2 : "?"), $NF, (s in id ? id[s] : "-") }' \
        "$T/mir/syms-os_static-bin.txt" - > "$T/mir/image.txt"
fi
echo "static-build: $bin"
