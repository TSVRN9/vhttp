#!/bin/sh
# The differential test of ctmir::sem_eff, the MIR semantics of the whole program. tools/ct-fixtures/eff is run natively, which
# prints the digest of each program with a defined result and lists those that must be refused; then it is dumped by
# tools/ct-driver with core, alloc and std from source, and each program is run on its MIR through the semantics' verified
# twin (crates/ctmir/examples/eff.rs), with and without `strict`. Fails on any difference. Target dirs live under
# EFF_TARGET_DIR (default $root/target/eff).
set -eu
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
T=${EFF_TARGET_DIR:-$root/target/eff}
unset CARGO_TARGET_DIR RUSTFLAGS
fail() { echo "eff-check: $*" >&2; exit 1; }

. "$root/scripts/ct-lib.sh"
driver=$(ct_driver "$T/driver") || exit 1
cargo build --release --locked -q -p ctmir --example eff --target-dir "$T/front" || fail "runner build failed"
fix=$root/tools/ct-fixtures/eff
RUSTFLAGS=-Awarnings cargo build --release --locked -q --manifest-path "$fix/Cargo.toml" --target-dir "$T/native" || fail "native build failed"
rm -rf "${T:?}/out"
mkdir -p "$T/out"
"$T/native/release/eff" > "$T/out/list.txt" || fail "native run failed"

# profile rustflags and build-std need nightly cargo; cargo skips a fresh crate, so clean it first
export RUSTC_BOOTSTRAP=1
whole="--release --target x86_64-unknown-linux-gnu --manifest-path $fix/Cargo.toml --target-dir $T/whole"
# shellcheck disable=SC2086 # $whole is a word list
cargo --config "$fix/build.toml" clean $whole -q -p eff || fail "clean failed"
# shellcheck disable=SC2086
PATH=$driver:$PATH RUSTC_WORKSPACE_WRAPPER=ct-driver CT_LAYOUTS=all CT_CRATES=eff CT_OUT=$T/out \
    cargo --config "$fix/build.toml" build $whole --locked -q || fail "dump build failed"
[ -f "$T/out/mir-eff-bin.json" ] || fail "no dump"
"$T/front/release/examples/eff" "$T/out/mir-eff-bin.json" "$T/out/list.txt" || fail "the semantics and compiled code differ"
