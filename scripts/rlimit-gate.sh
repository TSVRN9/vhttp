#!/bin/bash --posix
set -eu
set -o pipefail
# rlimit-gate.sh [ROOT]: verify every crate under ROOT/crates at `--rlimit 4 --no-cheating` (`cargo verus focus`: a crate's
# own fns, its dependencies type-checked only; `cargo verus verify -- --no-cheating` trips on vstd's own assumes, S5) and
# fail on any FAIL row, a run that left no JSON, or (quic, quictls, byteq) a fn above 8,000,000, and every fn above
# 8,000,000 in any other crate must be in the shrink-only tools/rlimit-ceilings.txt. C11 PROOF-BUDGET FRAGILITY. Under
# `cargo verus verify`, `-- --rlimit 4` reached vstd, whose lemma_indistinguishable_quotients needs more than 4; `focus`
# verifies only the crate's own fns and only type-checks their dependencies. So the one unflagged run, `cargo verus verify
# -p wire` at the default limit, is the only Verus run that re-checks vstd's and vest_lib's own proofs (TRUSTED.md relies on
# it); their assumes are counted in TRUSTED.md, so `--no-cheating` cannot apply to it, and no verdict row is read from it.
# Cargo does not fingerprint verus args, so each crate is cleaned (in focus's verus-partial dir) before its rlimit-4 run
# (otherwise a cached crate verifies nothing and prints no JSON). `os` is unverified adapter code (cargo
# verus only type-checks it, no rows), so it is the crate named as ungated; rlimit-ceilings.sh fails if its src has proofs.
# RL_SEEDS=N (N >= 2): each crate's run is scripts/rlimit-seeds.sh CRATE N instead, whose seed-0 run is the run above (Z3's default
# seed is 0) and is judged here as above; so a merge that wants N seeds of every crate does not verify each crate twice.
root=${1:-$(cd "$(dirname "$0")/.." && pwd)}
tools=$(cd "$(dirname "$0")/../tools" && pwd)
verus_ver=$(sed -n 's/^version //p' "$tools/verus-pin.txt")
[ -n "$verus_ver" ] || { echo "rlimit-gate: no version line in tools/verus-pin.txt" >&2; exit 1; }
VERUS_HOME="${VERUS_HOME:-$HOME/.local/opt/verus/$verus_ver/verus-x86-linux}"
PATH="$VERUS_HOME:$PATH"
ungated="os"
cap=8000000
out=${RL_OUT:-$root/target/rlimit}
mkdir -p "$out"
rm -f "$out"/*.json  # no log of a removed crate survives into the ceilings check
fail() { echo "rlimit-gate: $*" >&2; exit 1; }
cd "$root"
tdir=$(cargo metadata --no-deps --format-version 1 | python3 -I -c 'import json, sys; print(json.load(sys.stdin)["target_directory"])') || fail "cargo metadata gave no target_directory"
# Dependency order, so a crate is verified once (its dependencies are already built and cached); a crate dir missing from
# this list, or a name here with no dir, fails.
order="wire byteq crypto ctcore ctmir h3 tls loader quic quictls shell textgate os"
have=$(for d in crates/*/; do [ -d "$d" ] && basename "$d"; done | LC_ALL=C sort | tr '\n' ' ')
want=$(printf '%s\n' "$order" | tr ' ' '\n' | LC_ALL=C sort | tr '\n' ' ')
[ -n "$have" ] || fail "no crates under crates/"
[ "$have" = "$want" ] || fail "crates/ holds [$have] but the dependency order lists [$want]; update order in scripts/rlimit-gate.sh"
set --
for n in $order; do set -- "$@" "crates/$n/"; done
(cd "$root" && cargo verus verify -p wire > "$out/warm.log" 2>&1) || { cat "$out/warm.log"; fail "default-limit re-check of vstd's, vest_lib's and wire's proofs failed"; }
best=0 bestfn=
for c in "$@"; do
    n=$(basename "$c")
    cargo clean -p "$n" --target-dir "$tdir/verus-partial" > /dev/null 2>&1 || fail "cargo clean -p $n failed"
    vf=$("$root/scripts/verus-features.sh" "$n") || fail "verus-features.sh $n failed"
    if case " $ungated " in *" $n "*) true ;; *) false ;; esac; then
        # shellcheck disable=SC2086 # $vf is a word list
        (cd "$c" && cargo verus focus $vf -- --no-cheating) || fail "$n (ungated, type-check only) failed"
        continue
    fi
    if [ "${RL_SEEDS:-1}" -gt 1 ]; then
        RS_OUT=$out/seeds "$root/scripts/rlimit-seeds.sh" "$n" "$RL_SEEDS" || fail "$n failed its $RL_SEEDS seeds (see $out/seeds/$n)"
        cp "$out/seeds/$n/seed-0.json" "$out/$n.json" || fail "$n: no seed-0.json"
    else
        # shellcheck disable=SC2086 # $vf is a word list
        (cd "$c" && cargo verus focus $vf -- --rlimit 4 --no-cheating ${VERUS_THREADS:+--num-threads "$VERUS_THREADS"} --output-json --time-expanded > "$out/$n.json" 2> "$out/$n.err") || { cat "$out/$n.err"; fail "$n failed at rlimit 4 (see $out/$n.json)"; }
    fi
    case $n in quic|quictls|byteq|shell|loader|textgate) lim="--max $cap" ;; *) lim= ;; esac
    # shellcheck disable=SC2086 # $lim is an option and its value, or empty
    line=$(python3 -I "$tools/rl.py" --gate "$n" --pin "$root/tools/verus-pin.txt" $lim "$out/$n.json") || exit 1
    echo "$line"
    v=${line##* }
    if [ "$v" -gt "$best" ]; then best=$v; bestfn=$(printf '%s\n' "$line" | cut -d' ' -f4); fi
done
[ -n "$bestfn" ] || fail "no crate produced rows"
"$root/scripts/rlimit-ceilings.sh" "$root" "$out" || exit 1
echo "rlimit-gate: ok (max $bestfn $best)"
