#!/bin/bash --posix
set -eu
set -o pipefail
# quick.sh [TARGET..]: the inner loop. NOT a gate: it never prints verify.sh's line and vouches for no commit; only a clean
# scripts/verify.sh run does. Dirty trees are fine. Verus runs through `cargo verus focus` (the crate's own fns, its
# dependencies type-checked only, <cargo's target dir>/verus-partial) at --rlimit 4, the full gate's limit.
#   quick.sh                      every crate changed since `git merge-base HEAD main` (commits, edits, untracked files)
#                                 and its dependents, dev-dependents too (tools/quick.py scope): Verus per crate
#                                 (tools/rl.py --gate, the 8,000,000 cap on quic, quictls and byteq), their tests, the cheap gates,
#                                 and, when the paths call for them, ct-check + declassify, ct-binary, interop and gate-demos.
#                                 A failing gate does not stop the run: every gate whose inputs exist still runs (declassify needs
#                                 ct-check's report, so it is NOT REACHED when ct-check fails), the end prints each gate as passed,
#                                 FAILED or NOT REACHED (scripts/quick-lib.sh), and a failed or unreached gate makes the exit non-zero.
#   quick.sh CRATE[/MOD[/FN]]..   Verus only, on each target: a whole crate, one module (--verify-only-module, e.g. quic/frags)
#                                 or one fn in it (--verify-function, e.g. quic/conn/Connection::accept). A module or fn
#                                 run also passes --no-lifetime (no borrow check of proof code; the whole-crate run does it).
#   Every Verus run goes through tools/incr/incr.sh: a check whose text already passed is answered from the cache (INCR=0: not). Seed 0 is
#   Z3's own default; named, it makes the text the one scripts/rlimit-seeds.sh sends, so what passed here is not asked again there.
#   Verus loads the whole crate per run, so check a module in one run, not fn by fn.
root=$(cd "$(dirname "$0")/.." && pwd)
tools=$root/tools
verus_ver=$(sed -n 's/^version //p' "$tools/verus-pin.txt")
[ -n "$verus_ver" ] || { echo "quick: no version line in tools/verus-pin.txt" >&2; exit 1; }
VERUS_HOME="${VERUS_HOME:-$HOME/.local/opt/verus/$verus_ver/verus-x86-linux}"
PATH="$VERUS_HOME:$PATH"
out=${QUICK_OUT:-$root/target/quick}
mkdir -p "$out"
fail() { echo "quick: $*" >&2; exit 1; }
cd "$root"
t0=$(date +%s)
# cargo's own target dir (CARGO_TARGET_DIR, build.target-dir or target/): cargo verus focus builds under its verus-partial
tdir=$(cargo metadata --no-deps --format-version 1 | python3 -I -c 'import json, sys; print(json.load(sys.stdin)["target_directory"])') || fail "cargo metadata gave no target_directory"
. "$root/scripts/quick-lib.sh"
# verus CRATE [MOD [FN]]: cargo does not fingerprint verus args, so the crate is cleaned first (else a cached crate verifies nothing).
verus() {
    b=$out/$(printf '%s' "$*" | tr ' :' '._')
    # the plain build too: Verus sets cfg(verus_keep_ghost), so a crate can verify and still fail the shipped compile
    # (docs/rca/2026-12-03-ghost-only-imports.md). It runs beside Verus (its own target dir); its failure fails the target.
    cargo build -q -p "$1" > "$b.plain.log" 2>&1 &
    plain=$!
    r=0
    verus_run "$@" || r=$?
    wait "$plain" || { cat "$b.plain.log" >&2; echo "quick: plain cargo build -p $1 failed" >&2; return 1; }
    return $r
}
verus_run() {
    cargo clean -q -p "$1" --target-dir "$tdir/verus-partial" || return 1
    case $# in
        1) a= ;;
        2) a="--verify-only-module $2" ;;
        *) a="--verify-only-module $2 --verify-function $3" ;;
    esac
    # shellcheck disable=SC2086 # $a is a word list
    vf=$("$root/scripts/verus-features.sh" "$1") || { echo "quick: verus-features.sh $1 failed" >&2; return 1; }
    nl='' pre=${LD_PRELOAD:-}
    if [ $# -gt 1 ]; then
        nl=--no-lifetime
        # tcmalloc: about 10-20% less CPU on a loading-dominated run
        [ ! -e /usr/lib64/libtcmalloc_minimal.so.4 ] || pre=/usr/lib64/libtcmalloc_minimal.so.4
    fi
    # shellcheck disable=SC2086 # $vf, $nl and $a are word lists
    (cd "crates/$1" && LD_PRELOAD=$pre "$tools/incr/incr.sh" cargo verus focus $vf -- --rlimit 4 --no-cheating --smt-option smt.random_seed=0 $nl $a --output-json --time-expanded) > "$b.json" 2> "$b.log" || { cat "$b.log" >&2; return 1; }
    sed -n 's/^incr: /quick: /p' "$b.log"
    if [ $# -eq 1 ]; then
        case $1 in quic|quictls|byteq|shell|loader|textgate) lim="--max 8000000" ;; *) lim= ;; esac
        # shellcheck disable=SC2086 # $lim is an option and its value, or empty
        python3 -I "$tools/rl.py" --gate "$1" --pin "$tools/verus-pin.txt" $lim "$b.json"
    else
        python3 -I "$tools/quick.py" check "$b" "$@"
    fi
}

if [ $# -gt 0 ]; then
    for t in "$@"; do
        # CRATE/MOD/FN into words (MOD and FN keep their ::)
        IFS=/
        # shellcheck disable=SC2086 # split at IFS on purpose
        set -- $t
        unset IFS
        [ $# -le 3 ] && [ -n "${1-}" ] && [ -d "crates/$1" ] || fail "bad target $t (targets are CRATE, CRATE/MOD or CRATE/MOD/FN)"
        case $1 in os) fail "$1 has no proofs (cargo test -p $1 tests it)" ;; esac
        step "verus $t" verus "$@"
    done
    echo "quick: ok ($(($(date +%s) - t0)) s; Verus only) - not a verify.sh run, vouches for no commit"
    exit 0
fi

base=$(git merge-base HEAD main) || fail "cannot resolve the merge-base of HEAD and main"
# NUL-separated and unquoted (-z), both sides of a rename (--no-renames): a file moved out of a crate changes that crate too
git diff --name-only --no-renames -z "$base" > "$out/paths" || fail "git diff against the merge-base failed"
git ls-files -z --others --exclude-standard >> "$out/paths" || fail "git ls-files (untracked files) failed"
cargo metadata --no-deps --locked --format-version 1 > "$out/meta.json" || fail "cargo metadata --locked failed"
sc=$(python3 -I "$tools/quick.py" scope "$out/meta.json" "$out/paths") || exit 1
crates=$(printf '%s\n' "$sc" | sed -n 1p)
extra=$(printf '%s\n' "$sc" | sed -n 2p)
echo "quick: since $(git rev-parse --short "$base"): crates [$crates], extra [$extra]"
has() { case " $extra " in *" $1 "*) return 0 ;; esac; return 1; }

# From here a failing gate is recorded and the run goes on; the summary and the exit status say what failed or was not reached.
cont=1
for c in $crates; do
    case $c in os) ;; *) step "verus $c" verus "$c" ;; esac
done
if [ -n "$crates" ]; then
    # shellcheck disable=SC2086 # $crates is a word list
    pk=$(printf ' -p %s' $crates)
    # shellcheck disable=SC2086 # $pk is a list of -p options
    step "tests$pk" "$root/scripts/test-gate.sh" "$root" "$out/cargo-test.log" $pk
fi
step duvet "$root/scripts/duvet.sh"
step deps "$root/scripts/deps-gate.sh" "$root"
step cost-charge "$root/scripts/cost-charge.sh" "$root"
step quotes "$root/scripts/check-quotes.sh"
step textgate "$root/scripts/textgate.sh" "$root"
step proof-callers "$root/scripts/proof-callers.sh" "$root"
step exec-callers "$root/scripts/exec-callers.sh" "$root"
step shell-calls "$root/scripts/shell-calls.sh" "$root"
step gates-wired "$root/scripts/gates-wired.sh" "$root"
step stub-gate "$root/scripts/stub-gate.sh" "$root"  # lists SC-STUB markers off main; verify.sh fails on any
step acceptance "$root/scripts/acceptance.sh"
step conn-view python3 -I "$tools/sc_conn_view.py" --check "$root/crates/quic/src/conn" "$root/crates/quic/src/api_spec"
step sc-rel python3 -I "$tools/sc_rel.py" --check
step tls-twin python3 -I "$tools/tls_twin.py" --check
step gen-tables python3 -I "$root/scripts/gen_tables.py" --check
step gen-static-sum python3 -I "$root/scripts/gen_static_sum.py" --check
step gen-p256 python3 -I "$root/scripts/gen_p256_group.py" --check
step citations python3 -I "$tools/citations.py" cite "$root"
step closes python3 -I "$tools/citations.py" closes "$root" "$tools/mutants.tsv"
step rfc-quantity "$root/scripts/rfc-quantity.sh"
step mutants-check "$root/scripts/mutants.sh" check
step carryovers "$root/scripts/carryovers.sh" "$root"
step requirements "$root/scripts/requirements.sh" "$root"
step doclint python3 -I "$tools/doclint.py" "$root"
step lint "$root/scripts/lint-scripts.sh"
if has ct; then
    export CT_TARGET_DIR="${CT_TARGET_DIR:-$root/target/ct}"
    export CT_OUT="${CT_OUT:-$CT_TARGET_DIR/out}"
    mkdir -p "$CT_OUT"
    ct_check() { "$root/scripts/ct-check.sh" > "$CT_OUT/ct-check.log" || { cat "$CT_OUT/ct-check.log"; return 1; }; }
    step ct-check ct_check
    stepd ct-check declassify "$root/scripts/declassify-gate.sh" "$root" "$CT_OUT/crypto/report-crypto.txt" "$CT_OUT/gate"
fi
if has binary; then step ct-binary "$root/scripts/ct-binary.sh"; fi
if has interop; then step interop "$root/scripts/interop.sh" "$root"; fi
if has demos; then step gate-demos "$root/scripts/gate-demos.sh"; fi
summary || { echo "quick: FAILED ($(($(date +%s) - t0)) s; crates [$crates], extra [$extra]): a gate failed or was not reached" >&2; exit 1; }
echo "quick: ok ($(($(date +%s) - t0)) s; crates [$crates], extra [$extra]) - not a verify.sh run, vouches for no commit"
