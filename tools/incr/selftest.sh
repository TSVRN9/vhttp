#!/bin/bash --posix
set -eu
set -o pipefail
# selftest.sh: a real change is never answered from the cache of tools/incr/z3.py. Two small crates, `dep` and `app` (which calls it),
# go through the pinned Verus and Z3: first unchanged (all replayed, the same rows), then each with one change that must be put to
# Z3, and must fail where the change breaks a proof. About 20 s.
root=$(cd "$(dirname "$0")/../.." && pwd)
ver=$(sed -n 's/^version //p' "$root/tools/verus-pin.txt")
vh=${VERUS_HOME:-$HOME/.local/opt/verus/$ver/verus-x86-linux}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export INCR_DIR="$tmp/cache" INCR_Z3="$vh/z3"
unset VERUS_Z3_PATH
die() { echo "incr selftest: $*" >&2; exit 1; }
cat > "$tmp/dep.rs" <<'RS'
use vstd::prelude::*;
verus! {
pub open spec fn cap() -> nat { 100 }
pub fn half(x: u64) -> (r: u64)
    ensures
        r <= x / 2,
        r <= x,
{
    x / 2
}
pub fn unused(x: u64) -> (r: u64)
    ensures
        r == x,
{
    x
}
}
RS
cat > "$tmp/app.rs" <<'RS'
use vstd::prelude::*;
verus! {
mod a {
    use vstd::prelude::*;
    pub fn first(x: u64) -> (r: u64)
        requires
            x < 10,
        ensures
            r < 11,
    {
        x + 1
    }
    // three fields: Verus's macro writes their accessors in the order of a HashMap (tools/incr/fixhash.c)
    pub enum E { A { p: u64, q: u64, s: u64 }, B }
    pub fn field(e: &E) -> (r: u64)
        ensures
            e is A ==> r == e->p || r == e->q || r == e->s,
    {
        match e { E::A { p, .. } => *p, E::B => 0 }
    }
    pub fn quarter(x: u64) -> (r: u64)
        ensures
            r <= x / 4,
    {
        let h = dep::half(x);
        dep::half(h)
    }
    proof fn mask(x: u64)
        ensures
            x & 7 < 8,
    {
        assert(x & 7 < 8) by (bit_vector);
    }
}
mod b {
    use vstd::prelude::*;
    pub fn other(x: u64) -> (r: u64)
        ensures
            r <= x,
    {
        if x > 3 { x - 3 } else { 0 }
    }
}
}
RS
# build DIR: dep's .vir and .rlib, from DIR/dep.rs
build() { (cd "$1" && "$vh/verus" --crate-type=lib --crate-name dep --no-cheating --export dep.vir --compile dep.rs > dep.log 2>&1) || { cat "$1/dep.log"; die "dep does not verify"; }; }
# app DIR [ARG..]: verify DIR/app.rs through the cache; its log, its rows (time apart), and the two counts in $rep and $new
app() {
    d=$1
    shift
    r=0
    (cd "$d" && "$root/tools/incr/incr.sh" "$vh/verus" --crate-type=lib --no-cheating --import dep=dep.vir --extern dep=libdep.rlib --output-json --time-expanded "$@" app.rs > app.json 2> app.err) || r=$?
    python3 -I - "$d/app.json" > "$d/rows" <<'PY' || { cat "$d/app.err"; die "$d/app.json has no rows"; }
import json, sys
t = open(sys.argv[1]).read()
o = json.JSONDecoder().raw_decode(t[t.index('{'):])[0]
for r in sorted((m['module'], f['function'], f['rlimit'], f['success']) for m in o['times-ms']['smt']['smt-run-module-times'] for f in m['function-breakdown']):
    print(*r)
PY
    # shellcheck disable=SC2046 # three numbers
    set -- $(sed -n 's/^incr: \([0-9]*\) checks replayed (\([0-9]*\) of them put to Z3 again), \([0-9]*\) new$/\1 \2 \3/p' "$d/app.err")
    [ $# -eq 3 ] || { cat "$d/app.json" "$d/app.err"; die "no count from incr.sh"; }
    rep=$1 new=$3
    return $r
}
# case_ NAME: a copy of the base in $c
case_() { name=$1; c=$tmp/$1; cp -r "$tmp/base" "$c"; }
ok() { echo "incr selftest: $name: $1"; }
# fails MESSAGE: $c's app.rs must fail with Verus's MESSAGE, twice (a failure is not kept)
fails() {
    for i in 1 2; do
        ! app "$c" || die "$name: PASSED (run $i)"
        [ "$new" -gt 0 ] || die "$name: nothing was put to Z3 (run $i)"
        grep -F -- "$1" "$c/app.err" > /dev/null || { cat "$c/app.err"; die "$name: failed without '$1'"; }
    done
    ok "put to Z3 and refused, twice"
}
# passes N NAME: it passes, with nothing new (N=0) or with every check new (N=all) or some (N=some)
passes() {
    want=$1
    shift
    app "$c" "$@" || { cat "$c/app.err"; die "$name: failed"; }
    case $want in
        0) [ "$new" -eq 0 ] && [ "$rep" -eq "$all" ] || die "$name: $new checks were new, expected none" ;;
        all) [ "$rep" -eq 0 ] && [ "$new" -eq "$all" ] || die "$name: $rep checks were replayed, expected none" ;;
        some) [ "$new" -gt 0 ] && [ "$rep" -gt 0 ] || die "$name: $new new and $rep replayed, expected some of each" ;;
    esac
    ok "$rep replayed, $new new"
}

mkdir "$tmp/base"
mv "$tmp/dep.rs" "$tmp/app.rs" "$tmp/base/"
build "$tmp/base"
c=$tmp/base name=first
app "$c" || { cat "$c/app.err"; die "the fixture does not verify"; }
all=$new
[ "$rep" -eq 0 ] && [ "$all" -ge 4 ] || die "first run: $rep replayed, $new new"
cp "$c/rows" "$tmp/rows"

case_ unchanged; passes 0; passes 0; passes 0; passes 0
diff "$tmp/rows" "$c/rows" || die "unchanged: other rows than Z3's own run"
case_ comment-and-lines; sed -i '1i // one\n// two' "$c/app.rs"; passes 0
case_ dep-body; sed -i 's|^    x / 2$|    let y = x / 2; y|' "$c/dep.rs"; build "$c"; passes 0
case_ dep-ensures-elsewhere; sed -i 's/^        r == x,/&\n        r <= x,/' "$c/dep.rs"; build "$c"; passes 0

case_ broken-exec; sed -i 's/x < 10,/true,/' "$c/app.rs"; fails "possible arithmetic underflow/overflow"
case_ broken-ensures; sed -i 's/r <= x,/r < x,/' "$c/app.rs"; fails "postcondition not satisfied"
case_ broken-bit-vector; sed -i 's/x & 7 < 8/x \& 7 < 7/' "$c/app.rs"; fails "bitvector assertion not satisfied"
case_ dep-ensures-weakened; sed -i 's|r <= x / 2,|true,|' "$c/dep.rs"; build "$c"; fails "postcondition not satisfied"
case_ dep-requires-added; sed -i 's|^pub fn half(x: u64) -> (r: u64)|&\n    requires x < cap(),|' "$c/dep.rs"; build "$c"; fails "precondition not satisfied"
case_ dep-ensures-stronger; sed -i 's|r <= x / 2,|r == x / 2,|' "$c/dep.rs"; build "$c"; passes some

case_ another-seed; passes all --smt-option smt.random_seed=1
case_ another-rlimit; passes all --rlimit 4
case_ another-smt-option; passes all --smt-option smt.arith.solver=6
case_ another-z3
cp "$vh/z3" "$tmp/z3"
echo >> "$tmp/z3"
INCR_Z3=$tmp/z3 passes all
case_ another-verus # a Verus that sends other text: here, by a flag that puts each fn's query in a Z3 of its own
passes some -V spinoff-all

# the bare protocol: a last question with no echo after it is answered and counted too, both when new and when replayed
name=no-last-echo
printf '(declare-const x Int)\n(push)\n(assert (< x x))\n(check-sat)\n(echo "<<DONE>>")\n' > "$tmp/one"
{ cat "$tmp/one"; printf '(pop)\n(assert (< x x))\n(check-sat)\n'; } > "$tmp/two"
# bare FILE ANSWERS COUNTS: the stand-in, given FILE, prints ANSWERS and logs COUNTS
bare() {
    : > "$tmp/log"
    a=$(INCR_LOG=$tmp/log "$root/tools/incr/z3.py" -smt2 -in < "$1" | tr '\n' ' ')
    [ "$a" = "$2" ] && [ "$(cat "$tmp/log")" = "$3" ] || die "$name: answered '$a', logged '$(cat "$tmp/log")'; expected '$2', '$3'"
}
bare "$tmp/one" "unsat <<DONE>> " "replayed 0 asked 1 again 0"
bare "$tmp/two" "unsat <<DONE>> unsat " "replayed 1 asked 1 again 1"
bare "$tmp/two" "unsat <<DONE>> unsat " "replayed 2 asked 0 again 0"
ok "answered and counted"

# a damaged row is not used; a row that is whole but not what Z3 says is found when Z3 is brought up to a new query
db() { python3 -I -c 'import sqlite3, sys; c = sqlite3.connect(sys.argv[1] + "/answers.db"); c.execute(sys.argv[2]); c.commit()' "$INCR_DIR" "$1"; }
db "update answer set answer = cast(x'00' || substr(answer, 2) as blob)"
case_ damaged; passes all
INCR_DIR=$tmp/cache2
case_ fresh-cache; passes all
python3 -I - "$INCR_DIR" <<'PY'
import hashlib, re, sqlite3, sys, zlib
c = sqlite3.connect(sys.argv[1] + '/answers.db')
for k, a in c.execute('select key, answer from answer').fetchall():
    z = zlib.compress(re.sub(rb'(:rlimit-count\s+)', rb'\g<1>1', zlib.decompress(a)))
    c.execute('update answer set answer = ?, seal = ? where key = ?', (z, hashlib.sha256(k + z).digest(), k))
c.commit()
PY
case_ false-answer; sed -i 's/r <= x \/ 4,/&\n            r <= x,/' "$c/app.rs"
! app "$c" || die "false-answer: PASSED"
grep -F "the cache was wrong" "$c/app.err" > /dev/null || die "false-answer: not reported"
ok "reported"
echo "incr selftest: ok"
