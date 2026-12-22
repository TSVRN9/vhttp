#!/bin/bash --posix
# ct-asm-one.sh [-b] [root..]: the CT-ASM asm step on single roots, for iterating on a stop (a dev tool, no guarantee:
# ct-check.sh is the gate). -b first rebuilds ct-front and the shipped build with fresh MIR dumps (about 1 min); without
# it the last build is reused. Each root (default: every tools/ct-asm-pending.txt root) prints its report line, about
# 1-60 s each instead of a full ct-check. Pass CT_DUMP=1 or CT_DUMPAT=<hex pc,..> in the environment for infer's state
# dumps (crates/ctasm/src/gdbg.rs), written to $CT_ONE/e-<root>.txt. Run it under ~/.cache/vgate/vrun (ct-front is uncapped).
set -eu
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
front=${CT_FRONT:-$root/target/ct/front/release/ct-front}
o=${CT_ONE:-$root/target/ct/one}
crates=byteq,crypto,h3,loader,os,quic,quictls,shell,tls,wire
mkdir -p "$o"
if [ "${1-}" = -b ]; then
    shift
    unset CARGO_TARGET_DIR RUSTFLAGS
    . "$root/scripts/ct-lib.sh"
    driver=$(ct_driver "$root/target/ct/driver")
    cargo build --release --locked -q --manifest-path tools/ct-front/Cargo.toml --target-dir target/ct/front
    rm -rf "$o/dumps" && mkdir -p "$o/dumps"
    # ct-driver refuses to overwrite a dump, and a fresh crate writes none: clean every dumped crate first
    for c in $(echo $crates | tr ',' ' '); do
        cargo clean --release -q --target x86_64-unknown-linux-gnu -p "$c" --target-dir "$o/tgt" 2>/dev/null || true
    done
    shipped "$driver" "$o/dumps" "$crates" build --release --locked -q -p shell -p os --target-dir "$o/tgt"
fi
bin=$o/tgt/x86_64-unknown-linux-gnu/release/os
[ -f "$bin" ] && [ -f "$o/dumps/mir-crypto.json" ] || { echo "ct-asm-one: no build in $o (run with -b)" >&2; exit 1; }
roots=${*:-$(grep -v '^#' tools/ct-asm-pending.txt | cut -f1)}
for r in $roots; do
    n=$(echo "$r" | tr ':' '_')
    { grep -v '^root' tools/ct-driver/manifest.txt; grep -x "root $r" tools/ct-driver/manifest.txt || true; } > "$o/cm-$n.txt"
    { grep -v '^root' tools/ct-driver/manifest-parsers.txt; grep -x "root $r" tools/ct-driver/manifest-parsers.txt || true; } > "$o/pm-$n.txt"
    rm -f "$o/r-$n.txt"
    (cd "$o/dumps" && ulimit -v 6291456 && GLIBC_TUNABLES=glibc.malloc.tcache_count=65000 "$front" "asm=$bin,$o/cm-$n.txt,$o/pm-$n.txt" mir-crypto.json "$o/r-$n.txt" \
        mir-tls.json mir-quictls.json mir-quic.json mir-loader.json mir-byteq.json) 2> "$o/e-$n.txt" || true
    if [ -s "$o/r-$n.txt" ]; then sed 's/rule fails at pc 0x0*/@/g' "$o/r-$n.txt"; else echo "error $r: $(tail -n 1 "$o/e-$n.txt")"; fi
done
