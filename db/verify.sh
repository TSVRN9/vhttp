#!/bin/sh
set -eu
set -o pipefail
# db/verify.sh [CRATE_DIR..]: the database's gate. For each crate dir under db/ (default: all): Verus over the whole crate at
# --rlimit 4 --no-cheating under Z3 seeds 0..SEEDS-1 (default 5), every fn under 8,000,000 (tools/rlseeds.py), a plain
# build, its tests; before that a grep that no escape hatch is in db/, and db/names.py: what the documents name is there. SEEDS=1 while working (one seed, tools/rl.py).
# LANES (default 4) crate-seed runs go at once, each lane in its own target dir (target/db/l<i>), so cargo's locks do not
# serialize them. Only the first use of a lane builds vstd.
root=$(cd "$(dirname "$0")/.." && pwd)
tools=$root/tools
fail() { echo "db/verify.sh: $*" >&2; exit 1; }
ver=$(sed -n 's/^version //p' "$tools/verus-pin.txt")
VERUS_HOME="${VERUS_HOME:-$HOME/.local/opt/verus/$ver/verus-x86-linux}"
PATH="$VERUS_HOME:$PATH"
seeds=${SEEDS:-5}
lanes=${LANES:-4}
out=$root/target/db
mkdir -p "$out"
cd "$root"
if grep -rnE 'admit[[:space:]]*\(|assume[[:space:]]*\(|external_body|assume_specification|external_type_specification|external_trait_specification|verifier[[:space:]]*(::|\()[[:space:]]*external|\baxiom\b|exec_allows_no_decreases_clause|assume_new|assume_termination' db --include='*.rs'; then
    fail "escape hatch in db/"
fi
# a document that calls a lemma proved must name one that is there
python3 -I "$root/db/names.py" "$root" || fail "a document or comment names what is not there"
: > "$out/ceilings.txt"
[ $# -gt 0 ] || set -- $(for f in db/*/Cargo.toml; do basename "$(dirname "$f")"; done)
name() { sed -n 's/^name = "\(.*\)"/\1/p' "db/$1/Cargo.toml" | head -1; }
proved() { grep -q '^\[package.metadata.verus\]' "db/$1/Cargo.toml"; }
: > "$out/jobs"
i=0
while [ "$i" -lt "$seeds" ]; do
    for d in "$@"; do
        n=$(name "$d")
        rm -f "$out/$n.$i.json" "$out/$n.$i.bad"
        ! proved "$d" || echo "$d $n $i" >> "$out/jobs"
    done
    i=$((i + 1))
done
cargo test -q $(for d in "$@"; do echo "-p $(name "$d")"; done) > "$out/test.log" 2>&1 || { cat "$out/test.log"; fail "tests failed"; }
# lane L takes jobs L, L+LANES, ..
lane() {
    awk -v l="$1" -v n="$lanes" 'NR % n == l' "$out/jobs" | while read -r d n i; do
        t=$out/l$1
        # cargo does not fingerprint verus args: clean the crate, else a cached build verifies nothing
        cargo clean -q -p "$n" --target-dir "$t/verus-partial" 2> /dev/null || true
        (cd "db/$d" && CARGO_TARGET_DIR=$t cargo verus focus -- --rlimit 4 --no-cheating --num-threads 1 --smt-option smt.random_seed="$i" \
            --output-json --time-expanded) > "$out/$n.$i.json" 2> "$out/$n.$i.err" || : > "$out/$n.$i.bad"
    done
}
pids= l=0
while [ "$l" -lt "$lanes" ]; do lane "$l" & pids="$pids $!"; l=$((l + 1)); done
for p in $pids; do wait "$p"; done
rc=0
for d in "$@"; do
    proved "$d" || { echo "$d: plain Rust, tests only"; continue; }
    n=$(name "$d")
    m=$(echo "$n" | tr - _)
    logs= i=0
    while [ "$i" -lt "$seeds" ]; do
        [ ! -e "$out/$n.$i.bad" ] || { cat "$out/$n.$i.err"; echo "db/verify.sh: $n failed under seed $i" >&2; rc=1; }
        logs="$logs $out/$n.$i.json"
        i=$((i + 1))
    done
    # shellcheck disable=SC2086 # a list of paths without blanks
    if [ "$seeds" -eq 1 ]; then
        python3 -I "$tools/rl.py" --gate "$m" --pin "$tools/verus-pin.txt" --max 8000000 $logs || rc=1
    else
        python3 -I "$tools/rlseeds.py" "$m" --pin "$tools/verus-pin.txt" --ceilings "$out/ceilings.txt" $logs || rc=1
    fi
done
[ "$rc" -eq 0 ] || fail "failed"
echo "db/verify.sh: ok ($*; $seeds seeds)"
