#!/bin/bash --posix
set -eu
set -o pipefail
# sem-fuzz.sh [SEED..]: the MIR semantics (ctmir::sem) against native code on generated fns. For each seed (default 1 2)
# tools/ct-fixtures/semfuzz/gen.py writes a crate of random safe Rust in the model's
# subset and its inputs; the native release run gives each vector's result or panic, and ct-front's verified selftest runs the
# same vectors on ctmir::sem over the crate's dump. Fails unless every vector of a fn the translator takes passes, and it takes
# at least 3 of 4 (it refuses rustc's tuple constants, some niche constants and [T; 0]-like locals). A sanity check of the
# model (P-MIR), run by ct-check.sh: nothing rests on it, and a pass proves nothing. The seeds run side by side. FNS (default
# 150) and INPUTS (12) set a run's size, CT_TARGET_DIR as in ct-check.sh. Each seed's crate stays under $CT_TARGET_DIR/semfuzz/<seed>.
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
CT_TARGET_DIR=${CT_TARGET_DIR:-$root/target/ct}
unset CARGO_TARGET_DIR RUSTFLAGS
fail() { echo "sem-fuzz: $*" >&2; exit 1; }
. "$root/scripts/ct-lib.sh"
driver=$(ct_driver "$CT_TARGET_DIR/driver") || exit 1
cargo build --release --locked -q --manifest-path "$root/tools/ct-front/Cargo.toml" --target-dir "$CT_TARGET_DIR/front" \
    || fail "ct-front build failed"
[ $# -gt 0 ] || set -- 1 2
one() {
    d=$CT_TARGET_DIR/semfuzz/$1
    rm -rf "${d:?}"
    mkdir -p "$d/x"
    python3 -I "$root/tools/ct-fixtures/semfuzz/gen.py" "$1" "${FNS:-150}" "${INPUTS:-12}" "$d/x" || fail "seed $1: gen.py failed"
    cargo generate-lockfile --offline -q --manifest-path "$d/x/Cargo.toml"
    cargo run --release --locked -q --example vectors --manifest-path "$d/x/Cargo.toml" --target-dir "$d/native" > "$d/vectors.txt" \
        || fail "seed $1: the native run failed"
    shipped "$driver" "$d/dump" semfuzz build --release --locked -q --manifest-path "$d/x/Cargo.toml" --target-dir "$d/mir" 2> "$d/build.log" \
        || { cat "$d/build.log" >&2; fail "seed $1: dump build failed"; }
    : > "$d/manifest.txt"
    hang 600 "$CT_TARGET_DIR/front/release/ct-front" "selftest=$d/vectors.txt" "$d/dump/mir-semfuzz.json" "$d/report.txt" "$d/manifest.txt" \
        || fail "seed $1: ct-front failed (or hit its CPU hang guard)"
    grep_hits -v '^pass |^fail [^ ]+ translation failed: [0-9]+ error\(s\), first: Unsupported ' "$d/report.txt" > "$d/bad.txt" \
        && { head -20 "$d/bad.txt" >&2; fail "seed $1: $(wc -l < "$d/bad.txt") vectors differ (above; $d)"; }
    v=$(wc -l < "$d/vectors.txt") n=$(wc -l < "$d/report.txt") p=$(grep -c '^pass ' "$d/report.txt") || fail "seed $1: no vector passed"
    [ "$v" -eq "$n" ] || fail "seed $1: $n of $v vectors ran"
    [ "$((4 * p))" -ge "$((3 * v))" ] || fail "seed $1: only $p of $v vectors are in the subset (3 of 4 wanted)"
    echo "sem-fuzz: seed $1: $p vectors equal native ($(grep -c ' panic$' "$d/report.txt") panics), $((v - p)) refused by the translator"
}
pids=
for s in "$@"; do
    one "$s" &
    pids="$pids $!"
done
bad=0
for p in $pids; do wait "$p" || bad=1; done
exit "$bad"
