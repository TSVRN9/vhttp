#!/bin/sh
# ct-shell.sh [<extra manifest> [<extra selftest>]]: a development shortcut, not a gate: shell's glue run of
# scripts/ct-check.sh alone (the CT check of shell's roots and its selftest vectors) on a fresh shipped dump of shell and
# crypto, with optional extra manifest lines and vectors. Prints the run's root, reject and pass lines. ct-check.sh stays
# the gate.
set -eu
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
CT_TARGET_DIR=${CT_TARGET_DIR:-$root/target/ct}
CT_OUT=${CT_OUT:-$CT_TARGET_DIR/out-shell}
unset CARGO_TARGET_DIR RUSTFLAGS
fail() { echo "ct-shell: $*" >&2; exit 1; }
. "$root/scripts/ct-lib.sh"
driver=$(ct_driver "$CT_TARGET_DIR/driver") || exit 1
cargo build --release --locked -q --manifest-path "$root/tools/ct-front/Cargo.toml" --target-dir "$CT_TARGET_DIR/front" \
    || fail "ct-front build failed"
front_bin=$CT_TARGET_DIR/front/release/ct-front
ct=$root/tools/ct-driver
o=$CT_OUT
rm -rf "${o:?}"
mkdir -p "$o"
td=$CT_TARGET_DIR/shipped
cargo clean --release -q -p shell -p crypto --target-dir "$td"
shipped "$driver" "$o" shell,crypto build --release --locked -q -p shell --target-dir "$td" || fail "dump build failed"
ct_labels "$o/mir-crypto.json" > "$o/labels-crypto.txt"
roots_for shell "$ct/manifest-parsers.txt" > "$o/manifest-shell.txt"
[ -n "${1-}" ] && cat "$1" >> "$o/manifest-shell.txt"
hang 600 "$front_bin" check "$o/mir-shell.json" "$o/report-shell.txt" "$ct/manifest.txt" "$o/manifest-shell.txt" "$o/labels-crypto.txt" \
    || fail "ct-front check failed"
grep -E '^(root|reject|checked) ' "$o/report-shell.txt" | grep -E 'shell::|^reject|^root' || true
st=$o/selftest.txt
grep -E '^(#|$)|^shell::' "$ct/selftest.txt" > "$st"
[ -n "${2-}" ] && cat "$2" >> "$st"
hang 600 "$front_bin" "selftest=$st" "$o/mir-shell.json" "$o/selftest-shell.txt" "$ct/manifest.txt" "$o/manifest-shell.txt" \
    || fail "ct-front selftest failed"
grep -vE '^$' "$o/selftest-shell.txt" | tail -20
