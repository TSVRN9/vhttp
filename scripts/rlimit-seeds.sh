#!/bin/sh
set -eu
set -o pipefail
# rlimit-seeds.sh CRATE [N]: C11 PROOF-BUDGET FRAGILITY, the seed gate (RCA docs/rca/2026-11-16-smt-order-fragility.md).
# Verifies crates/CRATE whole (`cargo verus focus`, its dependencies type-checked only) at `--rlimit 4` under Z3 seeds
# 0..N-1 (default 5), one run at a time, and fails (tools/rlseeds.py) if any fn fails under any seed or a fn of CRATE
# exceeds its tools/rlimit-ceilings.txt line, or 8,000,000 when it has none, under any seed, or if Verus exits non-zero
# under any seed (every seed is still read first), or if every seed gave identical runs. A proof that verifies only
# under seed 0 depends on the solver's path, which unrelated edits (a vstd declaration order, a new requires) move.
# RS_JOBS=N runs N seeds at once, each in its own target directory (<cargo's target dir>/seeds/<i>); the verdict is the same.
# Logs go to target/rlimit-seeds/CRATE/seed-<i>.json (RS_OUT overrides target/rlimit-seeds).
root=$(cd "$(dirname "$0")/.." && pwd)
tools=$root/tools
fail() { echo "rlimit-seeds: $*" >&2; exit 1; }
[ $# -ge 1 ] && [ $# -le 2 ] || fail "usage: rlimit-seeds.sh CRATE [N]"
crate=$1
n=${2:-5}
case $n in '' | *[!0-9]* | 0*) fail "N must be a positive integer, got '$n'" ;; esac
[ -d "$root/crates/$crate/src" ] || fail "no crates/$crate"
verus_ver=$(sed -n 's/^version //p' "$tools/verus-pin.txt")
[ -n "$verus_ver" ] || fail "no version line in tools/verus-pin.txt"
VERUS_HOME="${VERUS_HOME:-$HOME/.local/opt/verus/$verus_ver/verus-x86-linux}"
PATH="$VERUS_HOME:$PATH"
out=${RS_OUT:-$root/target/rlimit-seeds}/$crate
mkdir -p "$out"
rm -f "$out"/seed-*.json "$out"/seed-*.err
cd "$root"
tdir=$(cargo metadata --no-deps --format-version 1 | python3 -I -c 'import json, sys; print(json.load(sys.stdin)["target_directory"])') || fail "cargo metadata gave no target_directory"
vf=$("$root/scripts/verus-features.sh" "$crate") || fail "verus-features.sh $crate failed"
jobs=${RS_JOBS:-1}
case $jobs in '' | *[!0-9]* | 0*) fail "RS_JOBS must be a positive integer, got '$jobs'" ;; esac
# seed I: one run. A failing seed still writes its JSON (FAIL rows); rlseeds.py reads every seed before it judges.
seed() {
    t=$tdir
    [ "$jobs" -eq 1 ] || t=$tdir/seeds/$1
    # cargo does not fingerprint verus args: clean the crate, else a cached build verifies nothing.
    if [ -d "$t/verus-partial" ]; then
        CARGO_TARGET_DIR=$t cargo clean -q -p "$crate" --target-dir "$t/verus-partial" 2> "$out/seed-$1.err" || return 1
    fi
    # shellcheck disable=SC2086 # $vf is a word list
    (cd "crates/$crate" && CARGO_TARGET_DIR=$t cargo verus focus $vf -- --rlimit 4 --no-cheating --smt-option smt.random_seed="$1" --output-json --time-expanded) \
        > "$out/seed-$1.json" 2> "$out/seed-$1.err"
}
set --
bad=
i=0
while [ "$i" -lt "$n" ]; do
    pids=
    k=0
    while [ "$k" -lt "$jobs" ] && [ "$i" -lt "$n" ]; do
        seed "$i" &
        pids="$pids $i:$!"
        set -- "$@" "$out/seed-$i.json"
        i=$((i + 1))
        k=$((k + 1))
    done
    for p in $pids; do wait "${p#*:}" || bad="$bad ${p%%:*}"; done
done
rc=0
python3 -I "$tools/rlseeds.py" "$crate" --pin "$tools/verus-pin.txt" --ceilings "$tools/rlimit-ceilings.txt" "$@" || rc=$?
[ -z "$bad" ] || fail "verus exited non-zero under seed(s)$bad (see $out/seed-<i>.err)"
exit "$rc"
