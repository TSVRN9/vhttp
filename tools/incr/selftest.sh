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

# affected.py: which modules a change reaches
g=$tmp/ws
for f in dep/a dep/b dep/c dep/d dep/lib app/u app/w app/x app/y app/lib; do
    mkdir -p "$g/crates/${f%/*}/src"
    echo 'verus! { }' > "$g/crates/${f%/*}/src/${f#*/}.rs"
done
printf '[workspace]\nresolver = "2"\nmembers = ["crates/*"]\n' > "$g/Cargo.toml"
printf '[package]\nname = "dep"\nversion = "0.0.0"\nedition = "2021"\n' > "$g/crates/dep/Cargo.toml"
printf '[package]\nname = "app"\nversion = "0.0.0"\nedition = "2021"\n[dependencies]\ndep = { path = "../dep" }\n' > "$g/crates/app/Cargo.toml"
cat > "$g/crates/dep/src/a.rs" <<'RS'
verus! {
pub struct S { pub n: u64 }
impl S {
    /// half
    #[inline]
    pub fn half(&self, b: Ghost<nat>) -> (r: u64)
        requires self.n > 0, match b@ { 0 => true, _ => false },
        ensures bound(r as nat), if r == 0 { true } else { r < self.n },
    { let r = self.n / 2; assert(r < self.n) by { }; r }
}
}
RS
echo 'verus! { pub open spec fn bound(n: nat) -> bool { n < 100 } }' > "$g/crates/dep/src/b.rs"
# a trait with a bound, its impl; a view that its user writes `@`; two owners of one method name, one called through a field
cat > "$g/crates/dep/src/c.rs" <<'RS'
verus! {
pub trait Api: Sized { fn go(&self) -> (r: u64) ensures r > 1; }
pub trait Other { fn go(&self); }
pub struct V { v: u64 }
impl View for V { type V = nat; closed spec fn view(&self) -> nat { self.v as nat } }
pub struct H { pub inner: V }
impl V { pub fn len(&self) -> (r: u64) ensures r == self@, { self.v } }
}
RS
echo 'verus! { pub struct Z; impl dep::c::Api for Z { fn go(&self) -> u64 { 2 } } }' > "$g/crates/app/src/w.rs"
echo 'verus! { pub fn f(h: &dep::c::H) { let n = h.inner.len(); proof { closed_q(); } } }' > "$g/crates/app/src/x.rs"
echo 'verus! { pub open spec fn has(x: dep::c::V) -> bool { x@ > 0 } }' > "$g/crates/app/src/y.rs"
echo 'verus! { pub fn use_it(s: &dep::a::S) -> u64 { s.half(Ghost(0)) } }' > "$g/crates/app/src/u.rs"
(cd "$g" && cargo generate-lockfile -q --offline && git init -q && git add . && git -c user.name=t -c user.email=t@t commit -qm base)
# aff NAME WANT FILE SED: affected.py's lines after SED on FILE, then FILE as before
aff() {
    sed -i "$4" "$g/crates/$3"
    git -C "$g" diff --quiet && die "affected, $1: the edit changed nothing"
    got=$(python3 -I "$root/tools/incr/affected.py" "$g" HEAD | tr '\n' ';')
    [ "$got" = "$2" ] || die "affected, $1: got '$got', want '$2'"
    git -C "$g" checkout -q .
    echo "incr selftest: affected, $1: ${got:-nothing}"
}
# ck NAME CRATES FILE SED: cratekey.py gives a new key after SED on FILE to CRATES, and to no other
ck() {
    python3 -I "$root/tools/incr/cratekey.py" "$g" dep app > "$tmp/k0"
    sed -i "$4" "$g/crates/$3"
    python3 -I "$root/tools/incr/cratekey.py" "$g" dep app > "$tmp/k1"
    git -C "$g" checkout -q .
    got=$({ diff "$tmp/k0" "$tmp/k1" || [ $? -eq 1 ]; } | sed -n 's/^> \([a-z]*\) .*/\1/p' | tr '\n' ' ')
    [ "$got" = "$2" ] || die "cratekey, $1: new keys for '$got', want '$2'"
    echo "incr selftest: cratekey, $1: ${got:-none}"
}
ck "a comment and a line" "" dep/src/a.rs 's|/// half|/// a half\n|'
ck "a dependency's exec body" "dep " dep/src/a.rs 's|n / 2|n / 3|'
ck "a dependency's proof block" "dep " dep/src/a.rs 's|by { }|by { reveal(bound); }|'
ck "a dependency's ensures" "dep app " dep/src/a.rs 's|r < self.n }|r <= self.n }|'
ck "a dependency's closed spec" "dep app " dep/src/c.rs 's|self.v as nat|self.v as nat + 1|'
ck "a dependency's attribute" "dep app " dep/src/a.rs 's|#.inline.|#[verifier::external_body]|'
ck "its own body" "app " app/src/u.rs 's|Ghost(0)|Ghost(1)|'
ck "the lock file" "dep app " ../Cargo.lock 's|version = 4|version = 3|'
aff "a comment and a line" "" dep/src/a.rs 's|/// half|/// a half\n|'
aff "an exec body" "dep a;" dep/src/a.rs 's|n / 2|n / 3|'
aff "a proof block in it" "dep a;" dep/src/a.rs 's|by { }|by { reveal(bound); }|'
aff "an ensures" "dep a;app u;" dep/src/a.rs 's|r < self.n }|r <= self.n }|'
aff "a requires" "dep a;app u;" dep/src/a.rs 's|self.n > 0|self.n > 1|'
aff "a spec under an ensures" "dep a b;app u;" dep/src/b.rs 's|< 100|< 101|'
aff "a bounded trait's ensures" "dep c;app w;" dep/src/c.rs 's|r > 1|r > 0|'
aff "a view" "dep c;app x y;" dep/src/c.rs 's|self.v as nat|self.v as nat + 1|'
aff "a method called through a field" "dep c;app x;" dep/src/c.rs 's|r == self@|r <= self@|'
aff "a dependency's manifest" "dep all;app all;" dep/Cargo.toml 's|0.0.0|0.0.1|'
echo "incr selftest: ok"
