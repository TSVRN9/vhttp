#!/bin/bash --posix
set -eu
set -o pipefail
# rlimit-seeds.sh CRATE [N]: C11 PROOF-BUDGET FRAGILITY, the seed gate (RCA docs/rca/2026-11-16-smt-order-fragility.md).
# Verifies crates/CRATE whole (`cargo verus focus`, its dependencies type-checked only) at `--rlimit 4` under Z3 seeds
# 0..N-1 (default 5) and fails (tools/rlseeds.py) if any fn fails under any seed or a fn of CRATE
# exceeds its tools/rlimit-ceilings.txt line, or 8,000,000 when it has none, under any seed, or if Verus exits non-zero
# under any seed (every seed is still read first), or if every seed gave identical runs. A proof that verifies only
# under seed 0 depends on the solver's path, which unrelated edits (a vstd declaration order, a new requires) move.
# Verus itself runs under seed 0; seeds 1..N-1 replay the SMT text that run sent, each through the same Z3 with only the
# seed line changed (tools/rlreplay.py says when that is exact; about half of a quic run's CPU is Verus making that text
# again). A seed under which any check is not `unsat`, or any seed if seed 0's run failed or its
# logs do not reproduce its own rows, gets its own Verus run, so a failure is always Verus's and its numbers are too.
# Memory: one replay per core, half as many while Verus runs. quic's peak (2026-12-22, anonymous memory of Verus, its Z3s,
# the replaying Z3s and rlreplay.py together) was 4.9 GB on 4 cores and 5.7 GB as on 8 (7 Verus threads, 8 replays): Verus
# 5.0 GB, a Z3 at most 0.15 GB. If memory still runs out, the kernel kills a replaying Z3 first (rlreplay.py raises its
# oom_score_adj), which costs that seed a Verus run, not the gate.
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
z3=${VERUS_Z3_PATH:-$VERUS_HOME/z3}
bad=
# seed I [VERUS ARG..]: one Verus run under seed I.
seed() {
    i=$1
    shift
    # cargo does not fingerprint verus args: clean the crate, else a cached build verifies nothing.
    cargo clean -q -p "$crate" --target-dir "$tdir/verus-partial" || fail "cargo clean -p $crate failed"
    # A failing seed still writes its JSON (FAIL rows); rlseeds.py reads every seed before it judges.
    # shellcheck disable=SC2086 # $vf is a word list
    (cd "crates/$crate" && cargo verus focus $vf -- --rlimit 4 --no-cheating ${VERUS_THREADS:+--num-threads "$VERUS_THREADS"} --smt-option smt.random_seed="$i" --output-json --time-expanded "$@") \
        > "$out/seed-$i.json" 2> "$out/seed-$i.err" || { bad="$bad $i"; return 0; }
}
if [ "$n" -gt 1 ]; then
    # a fresh dir per run: no log of an earlier run is ever replayed
    logs=$(mktemp -d "$out/logs.XXXXXX")
    rp=
    trap '[ -z "$rp" ] || kill "$rp" 2> /dev/null || true; rm -rf "$logs"' EXIT
    mkdir "$logs/smt"
    python3 -I "$tools/rlreplay.py" --logs "$logs/smt" --out "$out" --done "$logs/done" --z3 "$z3" --seeds "$n" &
    rp=$!
    seed 0 --log smt --log smt-transcript --log-dir "$logs/smt"
    if [ -z "$bad" ]; then echo 0; else echo 1; fi > "$logs/done.tmp"
    mv "$logs/done.tmp" "$logs/done"
    r=0
    wait "$rp" || r=$?
    rp=
    case $r in 0 | 3) ;; *) fail "rlreplay.py crashed (exit $r)" ;; esac
else
    seed 0
fi
set --
k=0
while [ "$k" -lt "$n" ]; do
    [ -e "$out/seed-$k.json" ] || { echo "rlimit-seeds: seed $k: running Verus"; seed "$k"; }
    set -- "$@" "$out/seed-$k.json"
    k=$((k + 1))
done
rc=0
python3 -I "$tools/rlseeds.py" "$crate" --pin "$tools/verus-pin.txt" --ceilings "$tools/rlimit-ceilings.txt" "$@" || rc=$?
[ -z "$bad" ] || fail "verus exited non-zero under seed(s)$bad (see $out/seed-<i>.err)"
exit "$rc"
