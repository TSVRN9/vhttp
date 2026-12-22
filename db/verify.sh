#!/bin/sh
set -eu
set -o pipefail
# db/verify.sh [CRATE_DIR..]: the database's gate. For each crate dir under db/ (default: all): Verus over the whole crate at
# --rlimit 4 --no-cheating under Z3 seeds 0..SEEDS-1 (default 5), every fn under 8,000,000 (tools/rlseeds.py), a plain
# build, its tests; then a grep that no escape hatch is in db/. SEEDS=1 while working (one seed, tools/rl.py).
root=$(cd "$(dirname "$0")/.." && pwd)
tools=$root/tools
fail() { echo "db/verify.sh: $*" >&2; exit 1; }
ver=$(sed -n 's/^version //p' "$tools/verus-pin.txt")
VERUS_HOME="${VERUS_HOME:-$HOME/.local/opt/verus/$ver/verus-x86-linux}"
PATH="$VERUS_HOME:$PATH"
seeds=${SEEDS:-5}
out=$root/target/db
mkdir -p "$out"
cd "$root"
if grep -rnE 'admit[[:space:]]*\(|assume[[:space:]]*\(|external_body|assume_specification|external_type_specification|external_trait_specification|verifier[[:space:]]*(::|\()[[:space:]]*external|\baxiom\b|exec_allows_no_decreases_clause|assume_new|assume_termination' db --include='*.rs'; then
    fail "escape hatch in db/"
fi
tdir=$(cargo metadata --no-deps --format-version 1 | python3 -I -c 'import json, sys; print(json.load(sys.stdin)["target_directory"])')
: > "$out/ceilings.txt"
[ $# -gt 0 ] || set -- $(for f in db/*/Cargo.toml; do basename "$(dirname "$f")"; done)
for d in "$@"; do
    n=$(sed -n 's/^name = "\(.*\)"/\1/p' "db/$d/Cargo.toml" | head -1)
    grep -q '^\[package.metadata.verus\]' "db/$d/Cargo.toml" || { echo "$n: plain Rust, tests only"; cargo test -q -p "$n"; continue; }
    logs= i=0
    while [ "$i" -lt "$seeds" ]; do
        # cargo does not fingerprint verus args: clean the crate, else a cached build verifies nothing
        cargo clean -q -p "$n" --target-dir "$tdir/verus-partial"
        (cd "db/$d" && cargo verus focus -- --rlimit 4 --no-cheating --smt-option smt.random_seed="$i" --output-json --time-expanded) \
            > "$out/$n.$i.json" 2> "$out/$n.$i.err" || { cat "$out/$n.$i.err"; fail "$n failed under seed $i"; }
        logs="$logs $out/$n.$i.json"
        i=$((i + 1))
    done
    # shellcheck disable=SC2086 # a list of paths without blanks
    if [ "$seeds" -eq 1 ]; then
        python3 -I "$tools/rl.py" --gate "$(echo "$n" | tr - _)" --pin "$tools/verus-pin.txt" --max 8000000 $logs
    else
        python3 -I "$tools/rlseeds.py" "$(echo "$n" | tr - _)" --pin "$tools/verus-pin.txt" --ceilings "$out/ceilings.txt" $logs
    fi
    cargo test -q -p "$n"
done
echo "db/verify.sh: ok ($*; $seeds seeds)"
