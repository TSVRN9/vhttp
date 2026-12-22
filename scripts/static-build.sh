#!/bin/sh
# static-build.sh [cargo build options]: builds the server as a static executable without libc (docs/x86/runtime.md) at
# target/static/x86_64-unknown-linux-gnu/release/os-static and fails if it still imports anything
# or has a relocation left.
set -eu
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
export RUSTC_BOOTSTRAP=1
cargo --config .cargo/shipped.toml --config .cargo/static.toml build --release --locked \
    --target x86_64-unknown-linux-gnu --target-dir target/static -p rt --bin os-static --no-default-features --features exe,nostd "$@"
bin=target/static/x86_64-unknown-linux-gnu/release/os-static
und=$(nm -uD "$bin" 2>/dev/null; nm -u "$bin")
[ -z "$und" ] || { echo "static-build: undefined symbols: $und" >&2; exit 1; }
if readelf -rW "$bin" | grep -q 'R_X86_64_'; then echo "static-build: $bin has relocations" >&2; exit 1; fi
if readelf -lW "$bin" | grep -q 'INTERP'; then echo "static-build: $bin names an interpreter" >&2; exit 1; fi
echo "static-build: $bin"
