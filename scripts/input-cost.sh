#!/bin/sh
set -eu
set -o pipefail
# input-cost.sh [--old-open FILE] [--old-loops FILE] [--list]: the input-cost gate (9b4 D2) on the real tree.
# Dumps the `input` run under tools/ct-driver in two builds under $CT_TARGET_DIR/input (default target/ct/input):
# the libraries (wire, crypto, quic, tls, quictls, h3, and byteq once it exists), each with -Zalways-encode-mir; then
# server alone with --lib (its binary has the same crate name and would overwrite the lib's dump), then the server
# binary into $CT_TARGET_DIR/out/input/bin. The dumps go to
# $CT_TARGET_DIR/out/input with a stamp over the dumped crates' sources, the workspace Cargo.toml and Cargo.lock,
# rust-toolchain.toml and tools/ct-driver: an unchanged stamp skips the builds. Then tools/input_cost.py, with the
# arguments passed through. scripts/ct-zarr.py is not called: it guards ct-front's translator (a unit-like array
# local, which mir-quictls and mir-server hold) and this gate runs no translator; what this gate needs fails closed
# instead: a failed dump build, a missing mir-<crate>.json (the driver leaves only .tmp when an id dangles), and the
# tool's own refusal of a place, projection or terminator it cannot read.
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" # rust-toolchain.toml pins rustc 1.98.1, the one ct-driver links against
CT_TARGET_DIR=${CT_TARGET_DIR:-$root/target/ct}
unset CARGO_TARGET_DIR RUSTFLAGS CARGO_ENCODED_RUSTFLAGS CARGO_BUILD_RUSTFLAGS
# every per-target linker or rustflags override from the environment (a parent-directory or $CARGO_HOME cargo config
# is outside the threat model, spec D2; the tree's own is refused by the tool)
for v in $(env | sed -n 's/^\(CARGO_TARGET_[A-Z0-9_]*_\(LINKER\|RUSTFLAGS\)\)=.*/\1/p'); do unset "$v"; done
fail() { echo "input-cost: $*" >&2; exit 1; }

libs=wire,crypto,quic,tls,quictls,h3
[ ! -d crates/byteq ] || libs=$libs,byteq
td=$CT_TARGET_DIR/input
out=$CT_TARGET_DIR/out/input
crates="$(printf '%s' "$libs" | tr ',' ' ') server"

sr=$(rustc --print sysroot)
RUSTC_BOOTSTRAP=1 RUSTFLAGS="-L $sr/lib -C link-args=-Wl,-rpath,$sr/lib" \
    cargo build --release --locked -q --manifest-path "$root/tools/ct-driver/Cargo.toml" \
    --target-dir "$CT_TARGET_DIR/driver" || fail "driver build failed"
driver=$CT_TARGET_DIR/driver/release/ct-driver

dirs=""
for c in $crates; do dirs="$dirs crates/$c"; done
# shellcheck disable=SC2086 # $dirs is the word list of crate directories
stamp=$( { find $dirs tools/ct-driver -path '*/target' -prune -o -type f -print | LC_ALL=C sort | xargs sha256sum
           sha256sum Cargo.toml Cargo.lock rust-toolchain.toml "$driver"; } | sha256sum | cut -d' ' -f1)
fresh=1
[ -f "$out/stamp" ] && [ "$(cat "$out/stamp")" = "$stamp" ] || fresh=0
for c in $crates; do [ -f "$out/mir-$c.json" ] || fresh=0; done
[ -f "$out/bin/mir-server.json" ] || fresh=0
if [ "$fresh" -eq 0 ]; then
    rm -rf "$out"
    mkdir -p "$out"
    for c in $crates; do cargo clean --release -q -p "$c" --target-dir "$td"; done
    pkgs=$(printf '%s' "$libs" | tr ',' '\n' | sed 's/^/-p /' | tr '\n' ' ')
    # shellcheck disable=SC2086 # $pkgs is the word list `-p a -p b ..`
    RUSTC_WORKSPACE_WRAPPER=$driver RUSTC_BOOTSTRAP=1 CT_CRATES=$libs CT_ENCODE_MIR=$libs CT_OUT=$out \
        nice cargo build --release --locked -q -j 2 $pkgs --target-dir "$td" || fail "library dump build failed"
    RUSTC_WORKSPACE_WRAPPER=$driver RUSTC_BOOTSTRAP=1 CT_CRATES=server CT_ENCODE_MIR=server CT_OUT=$out \
        nice cargo build --release --locked -q -j 2 -p server --lib --target-dir "$td" || fail "server dump build failed"
    # the binary (main.rs) into its own dir: same crate name, so it would overwrite the lib's dump
    mkdir -p "$out/bin"
    RUSTC_WORKSPACE_WRAPPER=$driver RUSTC_BOOTSTRAP=1 CT_CRATES=server CT_ENCODE_MIR= CT_OUT=$out/bin \
        nice cargo build --release --locked -q -j 2 -p server --bin server --target-dir "$td" || fail "server binary dump build failed"
    for c in $crates; do
        [ -f "$out/mir-$c.json" ] || fail "no $out/mir-$c.json (a dangling id leaves only the .tmp)"
    done
    [ -f "$out/bin/mir-server.json" ] || fail "no $out/bin/mir-server.json"
    printf '%s\n' "$stamp" > "$out/stamp"
fi
# The binary backstop: the release build verify.sh tests (default target dir), its artifacts' symbol tables read by
# the tool (no workspace symbol exported unmangled; std's default allocator linked).
nice cargo build --release --locked -q -j 2 --message-format=json > "$out/bin.json" || fail "release build failed"
exec python3 -I "$root/tools/input_cost.py" --bin "$out/bin.json" --dump "$out" --src "$root" --roots "$root/tools/input-roots.txt" \
    --std "$root/tools/input-cost-std.txt" --wrappers "$root/tools/input-cost-wrappers.txt" \
    --open "$root/tools/input-cost-open.txt" --loops "$root/tools/input-loops.txt" "$@"
