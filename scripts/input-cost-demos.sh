#!/bin/sh
set -eu
set -o pipefail
# input-cost-demos.sh: the input-cost gate's demos (9b4 D2; standalone until Task 4 folds it into gate-demos.sh).
# Each demo applies one change to a fresh copy of the fixture (tools/gate-demos/input-cost: its own workspace, crates
# fx_lib and fx_shell, vendor/fx_vendor standing in for a third-party crate), dumps it under tools/ct-driver when a
# source changed, and runs tools/input_cost.py on it with the fixture's ledgers as the old ledgers: the gate must fail
# with the demo's reason. Then the same run with that demo's rule switched off (a copy of the tool whose Rules.on
# returns False for it) must not print the reason, so each demo fails because of its rule. A "pass" demo is a property
# of the unchanged fixture (a startup push, a cleanup-only drop, a PhantomData field, a budgeted loop): the gate passes
# it and fails with the rule off. The unchanged fixture passes first. Env: INPUT_COST_PY (the tool; a missing one
# makes every demo fail, Step 1's red run), INPUT_COST_KEEP_GOING=1 (count failed demos instead of stopping).
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" # rust-toolchain.toml pins the rustc ct-driver links against
unset CARGO_TARGET_DIR RUSTFLAGS
tool=${INPUT_COST_PY:-$root/tools/input_cost.py}
keep=${INPUT_COST_KEEP_GOING:-}
fx=$root/tools/gate-demos/input-cost
# the fixture std table's digest (the real tree's is STD_DIGEST in the tool)
fxd=a8195cb91a9781e4de6cb29a725c31522455de2fef0963e81880cbda22ae8e0f
td=$root/target/input-cost-demos
mkdir -p "$td"
tmp=$(mktemp -d "$td/run.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
n=0 bad=0
die() { echo "input-cost-demos: $*" >&2; exit 1; }
miss() {
    if [ -n "$keep" ]; then echo "input-cost-demos: FAILED: $*" >&2; bad=$((bad + 1)); else die "$*"; fi
}

sr=$(rustc --print sysroot)
RUSTC_BOOTSTRAP=1 RUSTFLAGS="-L $sr/lib -C link-args=-Wl,-rpath,$sr/lib" \
    cargo build --release --locked -q --manifest-path "$root/tools/ct-driver/Cargo.toml" \
    --target-dir "$root/target/ct/driver" || die "driver build failed"
driver=$root/target/ct/driver/release/ct-driver

# dump <out> [<crates> <encode>]: a fresh dump build of the copy in $tmp/fx (CT_* are not cargo inputs: clean first).
dump() {
    rm -rf "$1"
    mkdir -p "$1"
    cargo clean --release -q -p fx_lib -p fx_shell --manifest-path "$tmp/fx/Cargo.toml" --target-dir "$td/build"
    RUSTC_WORKSPACE_WRAPPER=$driver RUSTC_BOOTSTRAP=1 CT_CRATES=${2:-fx_lib,fx_shell,x} CT_ENCODE_MIR=${3-fx_lib,fx_shell} \
        CT_OUT=$1 nice cargo build --release --locked -q -j 2 -p fx_shell --manifest-path "$tmp/fx/Cargo.toml" \
        --target-dir "$td/build" 2> "$1.log" || { cat "$1.log" >&2; die "fixture dump build failed"; }
    # a binary `x` (some demos add one) is dumped beside the libs: into <out>/bin, as input-cost.sh dumps the server
    if [ -f "$1/mir-x.json" ]; then mkdir -p "$1/bin"; mv "$1/mir-x.json" "$1/bin/"; fi
}
# fresh: a clean copy of the fixture, its ledgers kept as the old ledgers.
fresh() {
    rm -rf "$tmp/fx"
    cp -r "$fx" "$tmp/fx"
    cp "$fx/tools/input-cost-open.txt" "$tmp/old-open.txt"
    cp "$fx/tools/input-loops.txt" "$tmp/old-loops.txt"
    binf=
}
# gate <tool> <dump>: the gate on the copy.
gate() {
    t=$1 o=$2
    shift 2
    gd=$fxd
    [ -z "${rd:-}" ] || gd=$(sha256sum "$tmp/fx/tools/input-cost-std.txt" | cut -d' ' -f1)
    python3 -I "$t" --dump "$o" --src "$tmp/fx" --roots "$tmp/fx/tools/input-roots.txt" \
        --std "$tmp/fx/tools/input-cost-std.txt" --wrappers "$tmp/fx/tools/input-cost-wrappers.txt" \
        --open "$tmp/fx/tools/input-cost-open.txt" --loops "$tmp/fx/tools/input-loops.txt" \
        --old-open "$tmp/old-open.txt" --old-loops "$tmp/old-loops.txt" --std-digest "$gd" ${binf:+--bin "$binf"} "$@"
}
# rd=1: re-derive the table digest (demos that edit the std table); nb=1: no dump (source-rule demos whose edit need not
# compile, e.g. libc paths the fixture does not depend on); bin=1: also a plain release build, its messages passed as --bin
rd= nb= bin= binf= absent=
# off <rules>: a copy of the tool (beside a copy of acceptance.py) with each comma-separated rule switched off.
off() {
    mkdir -p "$tmp/off"
    cp "$root/tools/acceptance.py" "$tmp/off/acceptance.py"
    cp "$tool" "$tmp/off/input_cost.py" 2> /dev/null || : > "$tmp/off/input_cost.py"
    for r in $(printf '%s' "$1" | tr ',' ' '); do
        sed -i "/^    def on(self, rule):\$/a\\        if rule == '$r': return False" "$tmp/off/input_cost.py"
        c=$(grep -cF "if rule == '$r': return False" "$tmp/off/input_cost.py") || c=0
        [ "$c" -eq 1 ] || miss "rule $r: the switch went in $c times (want 1)"
    done
}
# changed: whether the copy's sources differ from the fixture's (a dump is needed).
changed() { ! { diff -rq "$fx/crates" "$tmp/fx/crates" && diff -rq "$fx/vendor" "$tmp/fx/vendor"; } > /dev/null 2>&1; }
# demo <name> <rules> <reason> <edit..>: the edit makes the gate fail with <reason>; with <rules> off it does not.
demo() {
    name=$1 rules=$2 msg=$3
    shift 3
    fresh
    "$@"
    o=$base
    if changed && [ -z "$nb" ]; then o=$tmp/out; dump "$o"; fi
    binf=
    if [ -n "$bin" ]; then
        binf=$tmp/bin.json
        nice cargo build --release --locked -q -j 2 --message-format=json --manifest-path "$tmp/fx/Cargo.toml" \
            --target-dir "$td/plain" > "$binf" 2> "$tmp/plain.log" || { cat "$tmp/plain.log" >&2; die "plain build failed"; }
    fi
    rc=0
    out=$(gate "$tool" "$o" 2>&1) || rc=$?
    if [ "$rc" -eq 0 ]; then miss "$name: the gate PASSED the bad input"; return 0; fi
    if ! printf '%s\n' "$out" | grep -F -- "$msg" > /dev/null; then
        miss "$name: failed (rc=$rc) without the reason '$msg':
$out"
        return 0
    fi
    if [ -n "$absent" ] && printf '%s\n' "$out" | grep -F -- "$absent" > /dev/null; then
        miss "$name: the output also names '$absent', which the demo shows is accepted:
$out"
        return 0
    fi
    if [ -n "$rd" ] && printf '%s\n' "$out" | grep -F "the std table's digest" > /dev/null; then
        miss "$name: also failed on the table digest (the harness re-derives it for this demo)"
        return 0
    fi
    if [ -n "$rd" ] && printf '%s\n' "$out" | grep -v -F -- "$msg" | grep -E "the (pin|body) of INDIRECT" > /dev/null; then
        miss "$name: also failed on a stale pin of its own line (set the line's pins)"
        return 0
    fi
    off "$rules"
    out=$(gate "$tmp/off/input_cost.py" "$o" 2>&1) || :
    if printf '%s\n' "$out" | grep -F 'Traceback' > /dev/null; then
        miss "$name: the tool with $rules off crashed (no evidence either way):
$out"
        return 0
    fi
    if printf '%s\n' "$out" | grep -F -- "$msg" > /dev/null; then
        miss "$name: with rule $rules off the gate still gives '$msg' (the demo does not rest on its rule)"
        return 0
    fi
    echo "input-cost-demos: $name: fails as expected (and not with $rules off)"
    n=$((n + 1))
}
# pass <name> <rules> <reason>: the unchanged fixture passes; with <rules> off it fails with <reason>.
pass() {
    name=$1 rules=$2 msg=$3
    fresh
    if ! out=$(gate "$tool" "$base" 2>&1); then miss "$name: the unchanged fixture fails:
$out"; return 0; fi
    off "$rules"
    rc=0
    out=$(gate "$tmp/off/input_cost.py" "$base" 2>&1) || rc=$?
    if printf '%s\n' "$out" | grep -F 'Traceback' > /dev/null; then
        miss "$name: the tool with $rules off crashed:
$out"
        return 0
    fi
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -F -- "$msg" > /dev/null; then
        miss "$name: with rule $rules off the fixture does not fail with '$msg' (rc=$rc):
$out"
        return 0
    fi
    echo "input-cost-demos: $name: passes (and fails with $rules off)"
    n=$((n + 1))
}

L=crates/fx_shell/src/lib.rs
LL=crates/fx_lib/src/lib.rs
# ins <fn> <code>: <code> as the first line of fn <fn>'s body in the shell.
ins() { sed -i "/^    pub fn $1(/a\\        $2" "$tmp/fx/$L"; grep -qF -- "$2" "$tmp/fx/$L" || die "ins: no fn $1"; }
# app <file> <text>: <text> appended to a fixture file.
app() { printf '%s\n' "$2" >> "$tmp/fx/$1"; }
# sub <file> <sed expression>: one substitution that must change the file.
sub() { cp "$tmp/fx/$1" "$tmp/sub.bak"; sed -i "$2" "$tmp/fx/$1"; ! cmp -s "$tmp/fx/$1" "$tmp/sub.bak" || die "sub: '$2' changed nothing in $1"; }

fresh
base=$tmp/base
dump "$base"
out=$(gate "$tool" "$base" 2>&1) || miss "the unchanged fixture fails:
$out"
echo "input-cost-demos: the unchanged fixture passes"

# ---- classes (D2) and the walk
demo "GROW: a push in a reachable fn" class-GROW 'GROW: fx_shell::Server::on_datagram calls std::vec::Vec::push 1x' \
    ins on_datagram 'self.v.push(7);'
demo "SHIFT: remove(0)" class-SHIFT 'SHIFT: fx_shell::Server::on_datagram calls std::vec::Vec::remove 1x' \
    ins on_datagram 'if !self.v.is_empty() { self.v.remove(0); }'
pass "startup: load_config's push is not on the input path" roots-only 'GROW: fx_shell::load_config calls std::vec::Vec::push'
demo "a push in a generic helper of fx_lib instantiated from the shell" cross-crate \
    'GROW: fx_lib::add_one::<u8> calls std::vec::Vec::push' ins on_datagram 'fx_lib::add_one(&mut self.v, 3u8);'
demo "a pushing closure passed to Option::map (O1): re-entered from the std body" reentry \
    'GROW: fx_shell::Server::on_datagram::{closure#0} calls std::vec::Vec::push' \
    ins on_datagram 'let _ = Some(5u8).map(|x| self.v.push(x));'
e_clone() {
    sub "$LL" 's/        Item { v: self.v.clone() }/        let mut v = Vec::new();\n        v.push(1);\n        Item { v }/'
    ins on_datagram 'let c = self.items.clone(); self.n += c.len() as u64;'
}
demo "a workspace impl Clone that pushes, reached only through Vec::clone" reentry \
    'GROW: <fx_lib::Item as std::clone::Clone>::clone calls std::vec::Vec::push' e_clone
demo "DROP: a recursive Box type dropped by assignment" class-DROP \
    'DROP: fx_shell::Server::on_datagram calls drop std::option::Option<std::boxed::Box<fx_lib::Node' \
    ins on_datagram 'self.tree = None;'
demo "DROP: a recursive type dropped inside a std body (mem::drop's glue)" class-DROP \
    'DROP: fx_shell::Server::on_datagram calls std::mem::drop' ins on_datagram 'drop(self.tree.take());'
demo "RCLONE: a recursive Box type cloned" class-RCLONE \
    'RCLONE: fx_shell::Server::on_datagram calls <std::option::Option<std::boxed::Box<fx_lib::Node>> as std::clone::Clone>::clone' \
    ins on_datagram 'let t = self.tree.clone(); std::mem::forget(t);'
demo "LDROP: Vec<Vec<u8>>::clear in a budgeted file" class-LDROP \
    'LDROP: fx_lib::budgeted::reset_w calls std::vec::Vec::clear 1x' \
    sub crates/fx_lib/src/budgeted.rs 's/    let _ = lines;/    lines.clear();/'
pass "cleanup: a drop only on the unwind path is not flagged" cleanup 'DROP: fx_shell::Server::churn calls drop'
pass "a PhantomData<Node> field (Ghost<Seq>'s shape) owns nothing" phantom 'DROP: fx_shell::Server::on_datagram calls drop fx_lib::Marked'
demo "a same-named push in another impl (not the listed wrapper)" wrapper-path \
    'GROW: fx_lib::Other::push calls std::vec::Vec::push' \
    sh -c "printf '%s\n' 'impl Other { pub fn push(&mut self, x: u8) { self.v.push(x); } }' >> '$tmp/fx/$LL' && sed -i '/^    pub fn on_datagram(/a\\        self.other.push(2);' '$tmp/fx/$L'"
demo "a fn item passed by value (a FnDef-typed place in std's shim)" fnitem-place \
    'GROW: fx_lib::push_one calls std::vec::Vec::push' ins on_datagram 'let _ = Some(&mut self.v).map(fx_lib::push_one);'

# ---- fail closed
demo "a fn-pointer call" unresolved 'unresolved calls (fx_shell::Server::on_wake crates/fx_shell/src/lib.rs' \
    ins on_wake 'let mut r = [0u8; 4]; (self.rng)(&mut r);'
e_dyn() {
    app "$L" 'pub trait Hook { fn hit(&self) -> u64; }
pub struct H;
impl Hook for H { fn hit(&self) -> u64 { 1 } }'
    ins on_datagram 'let h: &dyn Hook = &H; self.n += h.hit();'
}
demo "a dyn call" dyn 'dyn calls (' e_dyn
demo "a workspace fn pointer passed where the call through it is unseen" fnptr \
    'fn pointers or dyn values made in workspace code and passed where a call through them cannot be seen (fx_shell::Server::on_datagram' \
    ins on_datagram 'let _ = Some(&mut self.v).map(fx_lib::push_one as fn(&mut Vec<u8>));'
e_display() {
    app "$LL" 'pub struct Shown(pub u8);
impl std::fmt::Display for Shown {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { let mut v = Vec::new(); v.push(self.0); write!(f, "{}", v.len()) }
}'
    ins on_datagram 'eprintln!("{}", fx_lib::Shown(1));'
}
demo "a workspace Display impl reified inside a std body for body-less _eprint" fnptr-std \
    'fn pointers or dyn values made over workspace code in a std body (core::fmt::rt::Argument::new_display::<fx_lib::Shown>' e_display
e_ext() {
    app "$LL" 'extern "C" { pub fn fx_ext(x: u8) -> u8; }'
    ins on_datagram 'self.n += unsafe { fx_lib::fx_ext(1) } as u64;'
}
demo "a reachable workspace fn without a body" bodyless-ws 'workspace instances without a body (fx_lib::fx_ext)' e_ext
demo "a body-less third-party growth (vest_lib's write_byte's shape)" bodyless-3p \
    'body-less third-party growth (its body cannot be seen) (fx_vendor::grow (GROW))' \
    ins on_datagram 'fx_vendor::grow(&mut self.v, 9);'
demo "an unclassified std key (Iterator::collect)" unclassified 'as std::iter::Iterator>::collect' \
    ins on_datagram 'let c: Vec<u8> = d.iter().copied().collect(); self.n += c.len() as u64;'
e_intr() {
    sub "$L" '1a #![feature(core_intrinsics)]\n#![allow(internal_features)]'
    ins on_datagram 'let a = [1u8; 4]; let mut b2 = [0u8; 4]; unsafe { std::intrinsics::copy_nonoverlapping(a.as_ptr(), b2.as_mut_ptr(), 4) }; self.n += b2[0] as u64;'
}
# fn pointers and dyn values, decided by the type at the boundary into non-workspace code (where they were made does
# not matter): a field set in a startup fn, Box/Rc/Arc<dyn>, statics, LazyLock's stored fn
e_field() {
    sub "$L" 's/^    rng: Rng,$/    rng: Rng,\n    f: fn(\&mut Vec<u8>),/'
    sub "$L" 's/rng: zero, n: 0 }/rng: zero, f: fx_lib::push_one, n: 0 }/'
    ins on_datagram 'let _ = Some(&mut self.v).map(self.f);'
}
pp='fn pointers or dyn values passed from workspace code into non-workspace code (fx_shell::Server::on_datagram'
demo "a fn pointer stored in a field by a startup fn, passed to Option::map" ptr-arg "$pp" e_field
# the call-site rule (the guarantee): an indirect call reached in any instance fails unless the std table allows that
# call site with its target set; a class line (the fixture's O1 for the call_once shim) never does
pass "call site: the table's INDIRECT allowances (the panics' formatters, once at exit)" indirect-allow \
    'INDIRECT: fx_shell::'
demo "call site: the fn-pointer shim's indirect call (its key classed O1 in the table)" class-INDIRECT \
    'INDIRECT: fx_shell::Server::on_datagram calls std::option::Option::map' e_field
e_ioerr() {
    app "$LL" '#[derive(Debug)]
pub struct MyErr(pub u8);
impl std::fmt::Display for MyErr {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { let mut v = Vec::new(); v.push(self.0); write!(f, "{}", v.len()) }
}
impl std::error::Error for MyErr {}'
    sub "$L" 's/^    rng: Rng,$/    rng: Rng,\n    err: Option<std::io::Error>,/'
    sub "$L" 's/rng: zero, n: 0 }/rng: zero, err: Some(std::io::Error::other(fx_lib::MyErr(1))), n: 0 }/'
    ins on_datagram 'if let Some(e) = &self.err { eprintln!("{}", e); }'
}
demo "call site: a dyn Error inside io::Error, printed through body-less _eprint" bodyless-ptr \
    'INDIRECT: fx_shell::Server::on_datagram calls std::io::_eprint' e_ioerr
e_anydrop() {
    app "$LL" 'pub struct Holder { pub b: Box<dyn std::any::Any> }'
    sub "$L" 's/^    rng: Rng,$/    rng: Rng,\n    h: Option<fx_lib::Holder>,/'
    sub "$L" 's/rng: zero, n: 0 }/rng: zero, h: Some(fx_lib::Holder { b: Box::new(Some(Box::new(Node { next: None, val: 0 }))) }), n: 0 }/'
    ins on_datagram 'self.h = None;'
}
demo "call site: a Box<dyn Any> holding a recursive type, dropped (a drop through a vtable)" dyn-drop \
    'INDIRECT: fx_shell::Server::on_datagram calls drop std::option::Option<fx_lib::Holder>' e_anydrop
e_errdrop() {
    sub "$LL" 's/^#\[derive(Clone)\]$/#[derive(Clone, Debug)]/'
    app "$LL" '#[derive(Debug)]
pub struct MyErr2(pub Option<Box<Node>>);
impl std::fmt::Display for MyErr2 {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "e") }
}
impl std::error::Error for MyErr2 {}'
    sub "$L" 's/^    rng: Rng,$/    rng: Rng,\n    err: Option<std::io::Error>,/'
    sub "$L" 's/rng: zero, n: 0 }/rng: zero, err: Some(std::io::Error::other(fx_lib::MyErr2(None))), n: 0 }/'
    ins on_datagram 'self.err = None;'
}
demo "call site: an io::Error with a recursive payload, dropped (body-less CustomOwner::drop, classed O1)" bodyless-ptr \
    'INDIRECT: fx_shell::Server::on_datagram calls drop std::option::Option<std::io::Error>' e_errdrop
e_waker() {
    app "$L" 'fn wclone(p: *const ()) -> std::task::RawWaker { std::task::RawWaker::new(p, &VT) }
fn wwake(_: *const ()) { let mut v = Vec::new(); v.push(1u8); std::mem::forget(v); }
static VT: std::task::RawWakerVTable = std::task::RawWakerVTable::new(wclone, wwake, wwake, wwake);'
    ins on_datagram 'let w = unsafe { std::task::Waker::from_raw(std::task::RawWaker::new(std::ptr::null(), &VT)) }; w.wake_by_ref(); std::mem::forget(w);'
}
demo "call site: a RawWakerVTable of workspace fns, called by Waker::wake_by_ref (its keys classed O1)" class-INDIRECT \
    'INDIRECT: fx_shell::Server::on_datagram calls std::task::Waker::wake_by_ref' e_waker
# these edit the std table: the harness re-derives its digest (rd=1), so each fails for its own reason only
e_holder2g() {
    e_anydrop
    app tools/input-cost-std.txt "INDIRECT std::ptr::drop_glue | targets: none-from-dump: std's own Box<dyn Error> io::Error payload | pin 0000000000000000 body 0000000000000000"
}
rd=1
demo "an INDIRECT line by generic key does not vouch another instantiation (drop_glue::<dyn Any>)" indirect-generic \
    'an INDIRECT line names std::ptr::drop_glue, but the reached instance is' e_holder2g
demo "an INDIRECT allowance whose site pin no longer matches its sites" indirect-pin \
    'the pin of INDIRECT std::rt::panic_fmt is 0123456789abcdef' \
    sub tools/input-cost-std.txt 's/| pin dac1bdbc990704b1 /| pin 0123456789abcdef /'
# fix round 4: an allowance is not vouched by name across erasure; a list of targets is refused; a static read fails
e_holderfull() { e_anydrop; app tools/input-cost-std.txt "$holderfull_line"; }
e_wakerfull() { e_waker; app tools/input-cost-std.txt "$wakerfull_line"; }
holderfull_line="INDIRECT std::ptr::drop_glue::<std::boxed::Box<dyn std::any::Any>> | targets: none-from-dump: a Box<dyn Any> std makes and drops itself (a panic payload) | pin 9c62543c45a26f59 body f7591ed9108be45f"
demo "holderfull: a full-instance allowance for drop_glue::<Box<dyn Any>>, while workspace code boxes a recursive type as dyn Any" \
    indirect-erasure 'INDIRECT std::ptr::drop_glue::<std::boxed::Box<dyn std::any::Any>> calls through' \
    e_holderfull
wakerfull_line="INDIRECT std::task::Waker::wake_by_ref | targets: none-from-dump: std's own Waker::noop vtable | pin 2d348cb5650b059b body f394778ad31514c5"
demo "wakerfull: an allowance for Waker::wake_by_ref, while a workspace static vtable holds workspace fns" \
    indirect-erasure 'INDIRECT std::task::Waker::wake_by_ref calls through' \
    e_wakerfull
demo "holdertg2: an allowance listing targets (the dump cannot show an indirect call's targets)" indirect-form \
    'an allowance cannot list targets' \
    app tools/input-cost-std.txt "INDIRECT std::rt::panic_fmt | targets: std::fmt::write, core::fmt::write | pin 0000000000000000 body 0000000000000000"
rd=
e_vstat2() {
    app vendor/fx_vendor/src/lib.rs 'fn pusher(v: &mut Vec<u8>) { let mut i = 0; while i < 1000 { v.push(1); i += 1; } }
static S1: fn(&mut Vec<u8>) = noop;
static S2: fn(&mut Vec<u8>) = pusher;'
    sub vendor/fx_vendor/src/lib.rs 's/if n > 3 { noop } else { noop2 }/if n > 3 { S2 } else { noop2 }/'
}
demo "vstat2: an allowed body that reads a static (the dump shows neither its path nor its contents)" indirect-static \
    'INDIRECT fx_vendor::tick reads' e_vstat2
demo "an allowed non-workspace body changed inside (no site or callee moved): its body pin fails" indirect-body \
    'the body of INDIRECT fx_vendor::tick has digest' sub vendor/fx_vendor/src/lib.rs 's/if n > 3 {/if n > 4 {/'
demo "the ghost-closure exception is pinned to Ghost::assume_new_fallback (not identity)" ghost-pin \
    'fn pointers or dyn values made in workspace code and passed where a call through them cannot be seen (fx_shell::Server::on_datagram' \
    ins on_datagram 'let p: fn(u8) -> u8 = |x| x + 1; let q = std::convert::identity(p); self.n += q(3) as u64;'
# a stand-in crate named verus_builtin (as vendor/fx_vendor stands in for vest_lib): its `Ghost::other` is no member of GHOST_KEYS
e_vbi() {
    d=$tmp/fx/vendor/verus_builtin
    mkdir -p "$d/src"
    printf '[package]\nname = "verus_builtin"\nversion = "0.1.0"\nedition = "2021"\n' > "$d/Cargo.toml"
    printf 'pub struct Ghost<A>(core::marker::PhantomData<A>);\nimpl<A> Ghost<A> {\n    pub fn other(_: fn() -> A) -> Self { Ghost(core::marker::PhantomData) }\n}\n' > "$d/src/lib.rs"
    sub crates/fx_shell/Cargo.toml 's|^fx_vendor = .*|&\nverus_builtin = { path = "../../vendor/verus_builtin" }|'
    cargo generate-lockfile --offline -q --manifest-path "$tmp/fx/Cargo.toml" || die "no lockfile for the verus_builtin stand-in"
    ins on_datagram 'let p: fn() -> u8 = || 1; let _g = verus_builtin::Ghost::other(p);'
}
demo "the ghost-closure exception does not reach another verus_builtin callee (GHOST_KEYS is its two members)" ghost-pin \
    'fn pointers or dyn values made in workspace code and passed where a call through them cannot be seen (fx_shell::Server::on_datagram' \
    e_vbi
e_shown2() {
    app "$LL" 'pub struct Shown2(pub u8);
impl std::fmt::Display for Shown2 {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { let mut v = Vec::new(); v.push(self.0); write!(f, "{}", v.len()) }
}'
}
e_box() { e_shown2; ins on_datagram 'let b: Box<dyn std::fmt::Display> = Box::new(fx_lib::Shown2(1)); eprintln!("{}", b); std::mem::forget(b);'; }
demo "a Box<dyn Display> printed through body-less _eprint" ptr-arg "$pp" e_box
e_rc() { e_shown2; ins on_datagram 'let r: std::rc::Rc<dyn std::fmt::Display> = std::rc::Rc::new(fx_lib::Shown2(2)); eprintln!("{}", r); std::mem::forget(r);'; }
demo "an Rc<dyn Display> printed through body-less _eprint" ptr-arg "$pp" e_rc
e_arc() { e_shown2; ins on_datagram 'let r: std::sync::Arc<dyn std::fmt::Display> = std::sync::Arc::new(fx_lib::Shown2(3)); eprintln!("{}", r); std::mem::forget(r);'; }
demo "an Arc<dyn Display> printed through body-less _eprint" ptr-arg "$pp" e_arc
e_static() {
    app "$L" 'static F: fn(&mut Vec<u8>) = fx_lib::push_one;'
    ins on_datagram 'let _ = Some(&mut self.v).map(F);'
}
demo "a fn pointer in a static" ptr-arg "$pp" e_static
e_sdyn() {
    e_shown2
    app "$L" 'static D: &(dyn std::fmt::Display + Sync) = &fx_lib::Shown2(4);'
    ins on_datagram 'eprintln!("{}", D);'
}
demo "a &dyn Display in a static" ptr-arg "$pp" e_sdyn
e_lazy() {
    app "$L" 'static LZ: std::sync::LazyLock<u8> = std::sync::LazyLock::new(|| 3);'
    ins on_datagram 'self.n += *LZ as u64;'
}
demo "a LazyLock (its stored init fn)" ptr-arg "$pp" e_lazy
e_store() {
    sub "$L" 's/^    rng: Rng,$/    rng: Rng,\n    f: fn(\&mut Vec<u8>),/'
    sub "$L" 's/rng: zero, n: 0 }/rng: zero, f: fx_lib::push_one, n: 0 }/'
    ins on_wake 'self.f = fx_lib::push_one;'
}
demo "a fn pointer stored into a field on the input path" ptr-store \
    'fn pointers or dyn values stored into a place in workspace code (fx_shell::Server::on_wake' e_store
e_store2() {
    app "$L" 'static FS: fn(&mut Vec<u8>) = fx_lib::push_one;'
    sub "$L" 's/^    rng: Rng,$/    rng: Rng,\n    f: fn(\&mut Vec<u8>),/'
    sub "$L" 's/rng: zero, n: 0 }/rng: zero, f: fx_lib::push_one, n: 0 }/'
    ins on_wake 'self.f = FS;'
}
demo "a fn pointer from a static stored into a field (no cast in the block)" ptr-store \
    'fn pointers or dyn values stored into a place in workspace code (fx_shell::Server::on_wake' e_store2
demo "an intrinsic statement in workspace code" intrinsic 'intrinsic statements in workspace code (an inlined std op) (fx_shell::Server::on_datagram' e_intr
fresh
nodump=$tmp/nodump
dump "$nodump" fx_shell ""
rc=0
out=$(gate "$tool" "$nodump" 2>&1) || rc=$?
if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -F 'workspace crates without a dump (fx_lib)' > /dev/null; then
    miss "a workspace crate without a dump: rc=$rc:
$out"
else
    off nodump
    out=$(gate "$tmp/off/input_cost.py" "$nodump" 2>&1) || :
    if printf '%s\n' "$out" | grep -F 'workspace crates without a dump' > /dev/null; then
        miss "a workspace crate without a dump: still reported with nodump off"
    else
        echo "input-cost-demos: a workspace crate without a dump: fails as expected (and not with nodump off)"
        n=$((n + 1))
    fi
fi

# ---- F4: nothing catches a panic (cleanup blocks are skipped)
f4='panic catchers or workspace Drop impls'
demo "F4: catch_unwind" f4-src,f4-dump "$f4" app "$L" 'pub fn guard1() { let _ = std::panic::catch_unwind(|| ()); }'
demo "F4: resume_unwind" f4-src,f4-dump "$f4" app "$L" 'pub fn guard2() { std::panic::resume_unwind(Box::new(1u8)); }'
demo "F4: panic::set_hook" f4-src,f4-dump "$f4" app "$L" 'pub fn guard3() { std::panic::set_hook(Box::new(|_| ())); }'
demo "F4: panic::take_hook" f4-src,f4-dump "$f4" app "$L" 'pub fn guard4() { let _ = std::panic::take_hook(); }'
demo "F4: thread::spawn" f4-src,f4-dump "$f4" app "$L" 'pub fn guard5() { let _ = std::thread::spawn(|| ()); }'
demo "F4: thread::scope" f4-src,f4-dump "$f4" app "$L" 'pub fn guard6() { std::thread::scope(|_s| ()); }'
demo "F4: a workspace Drop impl" f4-src,f4-dump "$f4" app "$L" 'pub struct Guard; impl Drop for Guard { fn drop(&mut self) {} }'
demo "F4, source only: catch_unwind in cfg'd-out code (no dump has it)" f4-src "$f4 (an unwind could run cleanup per input call) (crates/fx_shell/src/lib.rs" \
    app "$L" '#[cfg(any())] pub fn guard9() { let _ = std::panic::catch_unwind(|| ()); }'
e_vcatch() {
    app vendor/fx_vendor/src/lib.rs 'pub fn guarded<F: FnOnce() + std::panic::UnwindSafe>(f: F) { let _ = std::panic::catch_unwind(f); }'
    app "$L" 'pub fn guard10() { fx_vendor::guarded(|| ()); }'
}
demo "F4, dump only: catch_unwind inside a third-party generic (no workspace source names it)" f4-dump \
    'mir-fx_shell.json: std::intrinsics::catch_unwind' e_vcatch

# ---- link-time symbol binding (code reached by symbol, not by a call the MIR shows) and unstable features
lk='link-time symbol bindings or unstable features in workspace src'
e_galloc2() {
    app "$L" 'struct A;
unsafe impl std::alloc::GlobalAlloc for A {
    unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 { let mut i = 0usize; while i < l.size() * 1000 { i = std::hint::black_box(i + 1); } unsafe { std::alloc::System.alloc(l) } }
    unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) { unsafe { std::alloc::System.dealloc(p, l) } }
}
#[global_allocator]
static G: A = A;'
    ins on_datagram 'std::mem::forget(Box::new(1u8));'
}
demo "a workspace #[global_allocator] (every std allocation runs its loop)" link-src,link-dump "$lk" e_galloc2
demo "#[no_mangle] (a symbol std or compiled code could call)" link-src "$lk" app "$L" '#[no_mangle] pub extern "C" fn fx_sym() {}'
demo "#[export_name]" link-src "$lk" app "$L" '#[export_name = "fx_sym2"] pub extern "C" fn fx_sym2() {}'
demo "#[link_section]" link-src "$lk" app "$L" '#[link_section = ".data.fx"] pub static FXS: u8 = 0;'
demo "#[link_name]" link-src "$lk" app "$L" 'extern "C" { #[link_name = "abs"] fn fx_abs(x: i32) -> i32; }'
demo "#![feature] (the dump build's RUSTC_BOOTSTRAP would accept an unstable hook)" feature-src "$lk" \
    sub "$L" '1a #![feature(never_type)]'
# asynchronous entries: a handler runs with no call path from an input root, so only the source shows it
ak='asynchronous entry registrations in workspace src'
extern_demo() { app "$L" "extern \"C\" { fn $1; }
extern \"C\" fn fx_handler() {}
pub fn fx_register() { unsafe { $2; } }"; }
demo "signal( (a handler per datagram through O_ASYNC)" async-src "$ak" \
    extern_demo 'signal(sig: i32, h: usize) -> usize' 'signal(29, fx_handler as usize)'
demo "sigaction" async-src "$ak" extern_demo 'sigaction(sig: i32, a: *const u8, o: *mut u8) -> i32' \
    'sigaction(29, std::ptr::null(), std::ptr::null_mut())'
demo "pthread_atfork" async-src "$ak" extern_demo 'pthread_atfork(a: Option<extern "C" fn()>, b: Option<extern "C" fn()>, c: Option<extern "C" fn()>) -> i32' \
    'pthread_atfork(Some(fx_handler), None, None)'
demo "atexit" async-src "$ak" extern_demo 'atexit(f: extern "C" fn()) -> i32' 'atexit(fx_handler)'
demo "at_quick_exit" async-src "$ak" extern_demo 'at_quick_exit(f: extern "C" fn()) -> i32' 'at_quick_exit(fx_handler)'

# ---- the source rules ban names as tokens, not spellings (fix round 4: probe srcev and sigev's shapes)
pk='source or build the rules cannot read'
demo "no_mangle through cfg_attr" link-src "$lk" app "$L" '#[cfg_attr(all(), no_mangle)] pub extern "C" fn fx_sym1() {}'
demo "export_name through cfg_attr and unsafe(..)" link-src "$lk" \
    app "$L" '#[cfg_attr(all(), unsafe(export_name = "fx_sym2"))] pub extern "C" fn fx_sym2x() {}'
demo "no_mangle as a macro's \$meta argument" link-src "$lk" \
    app "$L" 'macro_rules! sym { ($a:meta) => { #[$a] pub extern "C" fn fx_sym3() {} } }
sym!(no_mangle);'
demo "global_allocator through cfg_attr" link-src,link-dump "$lk" sh -c "printf '%s\n' 'struct A;' 'unsafe impl std::alloc::GlobalAlloc for A { unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 { unsafe { std::alloc::System.alloc(l) } } unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) { unsafe { std::alloc::System.dealloc(p, l) } } }' '#[cfg_attr(all(), global_allocator)]' 'static G: A = A;' >> '$tmp/fx/$L'"
e_pathmod() {
    mkdir -p "$tmp/fx/crates/fx_shell/gen"
    printf '%s\n' '#[no_mangle] pub extern "C" fn fx_sym4() {}' > "$tmp/fx/crates/fx_shell/gen/x.rs"
    app "$L" '#[path = "../gen/x.rs"] mod genx;'
}
demo "#[path] to a file outside src/ (the rules read it)" path-src 'crates/fx_shell/gen/x.rs:1 `no_mangle`' e_pathmod
e_incl() {
    mkdir -p "$tmp/fx/crates/fx_shell/gen"
    printf '%s\n' '#[unsafe(no_mangle)] pub extern "C" fn fx_sym5() {}' > "$tmp/fx/crates/fx_shell/gen/y.rs"
    app "$L" 'include!("../gen/y.rs");'
}
demo "include! of a file outside src/ (the rules read it)" path-src 'crates/fx_shell/gen/y.rs:1 `no_mangle`' e_incl
nb=1
demo "include! of a computed path" path-src 'not a string literal naming a tracked file' \
    app "$L" 'include!(concat!(env!("OUT_DIR"), "/x.rs"));'
demo "a workspace build.rs" build-src 'a build script' sh -c "printf 'fn main() {}\n' > '$tmp/fx/crates/fx_shell/build.rs'"
demo "a workspace proc-macro crate" build-src 'a proc-macro crate' sh -c "printf '[lib]\nproc-macro = true\n' >> '$tmp/fx/crates/fx_lib/Cargo.toml'"
demo "feature( through cfg_attr" feature-src "$lk" sub "$L" '1a #![cfg_attr(all(), feature(core_io_internals))]'
demo "signal through a use alias" async-src "$ak" app "$L" 'use libc::signal as s;
pub fn sa() { unsafe { s(29, 0); } }'
demo "signal as a value" async-src "$ak" app "$L" 'pub fn sb() { let f = libc::signal; let _ = f; }'
demo "rt_sigaction through syscall" async-src "$ak" app "$L" 'pub fn sc() { unsafe { libc::syscall(libc::SYS_rt_sigaction, 29); } }'
demo "pthread_create" async-src "$ak" app "$L" 'pub fn sd() { let mut t: libc::pthread_t = 0; unsafe { libc::pthread_create(&mut t, core::ptr::null(), th, core::ptr::null_mut()); } }'
demo "timer_create (SIGEV_THREAD)" async-src "$ak" app "$L" 'pub fn se() { let _ = libc::SIGEV_THREAD; unsafe { libc::timer_create(0, core::ptr::null_mut(), core::ptr::null_mut()); } }'
demo "a libc item not on the allow list (libc::fork)" libc-src 'every libc item is a `libc::NAME` path' \
    app "$L" 'pub fn sf() { unsafe { libc::fork(); } }'
demo "libc through an alias" libc-src 'every libc item is a `libc::NAME` path' app "$L" 'use libc as l;'
demo "a foreign block" foreign-src "$pk" app "$L" 'extern "C" { fn fx_ff(); }'
nb=
# the binary backstop: symbols the release build actually exports, whatever the source said
e_srcev() {
    mkdir -p "$tmp/fx/crates/fx_shell/src/bin"
    app "$L" '#[cfg_attr(all(), no_mangle)] pub extern "C" fn fx_sym1() {}'
    printf '%s\n' 'struct A;' \
        'unsafe impl std::alloc::GlobalAlloc for A { unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 { unsafe { std::alloc::System.alloc(l) } } unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) { unsafe { std::alloc::System.dealloc(p, l) } } }' \
        '#[cfg_attr(all(), global_allocator)]' 'static G: A = A;' \
        'fn main() { let s = std::net::UdpSocket::bind("127.0.0.1:0").unwrap(); let _ = fx_shell::run(s); }' \
        > "$tmp/fx/crates/fx_shell/src/bin/x.rs"
}
bin=1
demo "binary: a workspace symbol exported unmangled (whatever its spelling)" bin-symbols 'exports `fx_sym1` unmangled' e_srcev
demo "binary: a #[global_allocator] in a binary (std's default allocator not linked)" bin-alloc \
    'not one jump to std' e_srcev
bin=

# ---- fix round 5: read what rustc read (dep-info of the release build), the build's configuration, more token bans
gen() { mkdir -p "$tmp/fx/crates/fx_shell/$(dirname "$1")"; printf '%s\n' "$2" > "$tmp/fx/crates/fx_shell/$1"; }
bin=1
e_cfgpath() { gen gen/x.rs '#[no_mangle] pub extern "C" fn fx_sym4() {}'; app "$L" '#[cfg_attr(all(), path = "../gen/x.rs")] mod genx;'; }
demo "cfg_attr(path = ..): the file is read because rustc read it" dep-read 'crates/fx_shell/gen/x.rs:1 `no_mangle`' e_cfgpath
e_metapath() { gen gen/x.rs '#[no_mangle] pub extern "C" fn fx_sym4() {}'; app "$L" 'macro_rules! m { ($a:meta) => { #[$a] mod genz; } }
m!(path = "../gen/x.rs");'; }
demo "a path passed through a macro's \$meta" dep-read 'crates/fx_shell/gen/x.rs:1 `no_mangle`' e_metapath
e_inclalias() { gen gen/y.rs '#[unsafe(no_mangle)] pub extern "C" fn fx_sym5() {}'; app "$L" 'use std::include as inc;
inc!("../gen/y.rs");'; }
demo "include! through a use alias" dep-read 'crates/fx_shell/gen/y.rs:1 `no_mangle`' e_inclalias
e_nested() {
    gen gen/x.rs 'mod inner;'
    gen gen/inner.rs '#[no_mangle] pub extern "C" fn fx_sym6() {}'
    app "$L" '#[path = "../gen/x.rs"] mod genx;'
}
demo "a mod nested under a #[path] file" dep-read 'crates/fx_shell/gen/inner.rs:1 `no_mangle`' e_nested
e_tgtdir() { gen src/target/mod.rs '#[no_mangle] pub extern "C" fn fx_sym7() {}'; app "$L" 'mod target;'; }
demo "a module in a src/**/target/ directory" dep-read 'crates/fx_shell/src/target/mod.rs:1 `no_mangle`' e_tgtdir
e_binesc() {
    gen src/bin/x.rs 'mod target;
fn main() { target::keep(); let s = std::net::UdpSocket::bind("127.0.0.1:0").unwrap(); let _ = fx_shell::run(s); }'
    gen src/bin/target/mod.rs 'pub struct A;
unsafe impl std::alloc::GlobalAlloc for A {
    unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 { let mut i = 0usize; while i < l.size() * 1000 { i = std::hint::black_box(i + 1); } unsafe { std::alloc::System.alloc(l) } }
    unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) { unsafe { std::alloc::System.dealloc(p, l) } }
}
#[cfg_attr(all(), global_allocator)]
static G: A = A;
pub fn keep() {}'
}
demo "binesc: an allocator in a src/bin/target/ module of a binary (shim disassembled, not a name match)" bin-alloc \
    'not one jump to std' e_binesc
bin=
nb=1
demo "a dependency renamed in a manifest (package =)" cargo-src '`lc = { package = "libc", version = "=0.2.191" }`' \
    app crates/fx_shell/Cargo.toml 'lc = { package = "libc", version = "=0.2.191" }'
demo "a crate-type key" cargo-src '`crate-type = ["rlib"]`' sh -c "printf '[lib]\ncrate-type = [\"rlib\"]\n' >> '$tmp/fx/crates/fx_lib/Cargo.toml'"
demo "a .cargo/config.toml in the tree" cargo-src 'a cargo config' \
    sh -c "mkdir -p '$tmp/fx/.cargo' && printf '[build]\nrustflags = []\n' > '$tmp/fx/.cargo/config.toml'"
demo "asm (a syscall at startup, no libc token)" asm-src '`asm`' \
    app "$L" 'pub fn fx_install() { unsafe { std::arch::asm!("syscall", in("rax") 13usize); } }'
demo "global_asm" asm-src '`global_asm`' app "$L" 'std::arch::global_asm!("nop");'
demo "thread as a path segment (use std::thread as t)" f4-src '`thread`' app "$L" 'use std::thread as t;'
demo "transmute (launders the type of a pointer past the erasure check)" transmute-src '`transmute`' \
    app "$L" 'pub fn tx(x: usize) -> *const u8 { unsafe { std::mem::transmute(x) } }'
demo "a workspace fn named like the allocator shims of std" link-src '`__rdl_alloc`' app "$L" 'pub fn __rdl_alloc() {}'
demo "a [patch] table in the root manifest" cargo-src '`[patch.crates-io]`' app Cargo.toml '[patch.crates-io]'
nb=
# ---- one event loop (adjudication): loops around run, a root or Server::new outside run, in the lib or the binary
bin=1
e_ownloop() { gen src/bin/x.rs 'fn main() {
    let s = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
    let mut srv = fx_shell::Server::new();
    let mut stats: Vec<usize> = Vec::new();
    let mut buf = [0u8; 1500];
    loop {
        let (n, _) = s.recv_from(&mut buf).unwrap();
        srv.on_datagram(&buf[..n]);
        stats.push(n);
    }
}'; }
demo "ownloop: the binary runs its own datagram loop around on_datagram" event-loop 'x::main -> fx_shell::Server::on_datagram' e_ownloop
e_retry() { gen src/bin/x.rs 'fn main() {
    let mut log: Vec<u8> = Vec::new();
    loop {
        let s = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
        if fx_shell::run(s).is_err() { log.push(1); }
    }
}'; }
demo "retry: the binary loops around run" event-loop 'x::main -> fx_shell::run' e_retry
e_mainloop() { gen src/bin/x.rs 'fn main() {
    let s = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
    let mut seen: Vec<usize> = Vec::new();
    let mut buf = [0u8; 1500];
    loop {
        let (n, _) = s.recv_from(&mut buf).unwrap();
        seen.push(n);
    }
}'; }
demo "a datagram loop in main that touches no root (main walked like run)" main-walk 'GROW: x::main calls std::vec::Vec::push' e_mainloop
demo "a binary whose main does not reach run" main-run 'does not reach fx_shell::run' gen src/bin/x.rs 'fn main() {}'
bin=
demo "serve: a lib fn loops around run" event-loop 'fx_shell::serve -> fx_shell::run' app "$L" 'pub fn serve() -> std::io::Result<()> {
    let mut log: Vec<u8> = Vec::new();
    loop {
        let s = std::net::UdpSocket::bind("127.0.0.1:0")?;
        if run(s).is_err() { log.push(1); }
    }
}'
e_vfn() {
    app vendor/fx_vendor/src/lib.rs 'fn pusher(v: &mut Vec<u8>) { let mut i = 0; while i < 1000 { v.push(1); i += 1; } }'
    sub vendor/fx_vendor/src/lib.rs 's/if n > 3 { noop } else { noop2 }/if n > 3 { pusher } else { noop2 }/'
}
demo "vfn: an allowed body reifying a fn item the dump cannot name" indirect-static 'a fn item the dump cannot name' e_vfn
e_vpick4() {
    app vendor/fx_vendor/src/lib.rs 'fn pusher(v: &mut Vec<u8>) { let mut i = 0; while i < 1000 { v.push(1); i += 1; } }
static S2: fn(&mut Vec<u8>) = pusher;
#[inline(never)]
pub fn pick<T>(n: u8) -> fn(&mut Vec<u8>) { if n > 3 { S2 } else { noop2 } }'
    sub vendor/fx_vendor/src/lib.rs 's/let f: fn(&mut Vec<u8>) = if n > 3 { noop } else { noop2 };/let f: fn(\&mut Vec<u8>) = pick::<u8>(n);/'
}
demo "vpick4: the static read sits in a non-inlined callee of the allowed body (callee bodies are pinned)" indirect-callees \
    'INDIRECT fx_vendor::tick reads fx_vendor::pick::<u8>' e_vpick4

# ---- roots (read from run's loop and the source)
demo "a new fn called from run's loop, not in the roots file" roots-loop \
    "fx_shell::idle is called from fx_shell::run's loop but is not a \`root\` line" \
    sh -c "printf '%s\n' 'fn idle(srv: &mut Server) { srv.n += 1; }' >> '$tmp/fx/$L' && sed -i 's/^        srv.on_wake(0);/        srv.on_wake(0);\n        idle(\&mut srv);/' '$tmp/fx/$L'"
demo "a new pub fn on Server, neither root nor startup" roots-entry \
    'fx_shell::Server::stats is an entry point of Server' \
    sed -i '/^impl Server {/a\    pub fn stats(\&self) -> u64 { self.n }' "$tmp/fx/$L"
demo "a startup line naming a loop callee" roots-startup "fx_shell::Server::on_wake is called from fx_shell::run's loop, so it cannot be a \`startup\` line" \
    app tools/input-roots.txt 'startup fx_shell::Server::on_wake not really'
demo "a stale roots line" roots-stale 'stale roots line: no fn fx_shell::Server::gone' app tools/input-roots.txt 'root fx_shell::Server::gone'

# ---- loops (D2's blind spot)
demo "a new while in a reachable fn, neither budgeted nor ledgered" loop \
    'loop: fx_shell::Server::on_datagram has 1 loop(s) on the input path' \
    ins on_datagram 'let mut i = 0; while i < d.len() { self.n += d[i] as u64; i += 1; }'
demo "a loop inside a std body re-entering a workspace closure (Iter::position)" stdloop \
    'loop: fx_shell::Server::on_datagram has 1 loop(s) on the input path' \
    ins on_datagram 'self.n += d.iter().position(|b| *b == 0).unwrap_or(0) as u64;'
pass "a budgeted loop (a Tracked<&mut Budget> parameter)" budget 'loop: fx_lib::budgeted::sum_w has 1 loop(s)'
e_shellbud() {
    app "$L" 'fn spin_w(d: &[u8], b: Tracked<&mut Budget>) -> u64 { let _ = b; let (mut s, mut i) = (0, 0); while i < d.len() { s += d[i] as u64; i += 1; } s }'
    ins on_datagram 'let mut b3 = Budget::mint(d.len() as u64); self.n += spin_w(d, Tracked::new(&mut b3));'
}
demo "a budget parameter in the unverified shell (its budget is not proved)" budget-verified \
    'loop: fx_shell::spin_w has 1 loop(s)' e_shellbud
e_shellbud_v() {
    app "$L" 'macro_rules! verus { ($($t:tt)*) => { $($t)* }; }
verus! {
fn spin_w(d: &[u8], b: Tracked<&mut Budget>) -> u64 { let _ = b; let (mut s, mut i) = (0, 0); while i < d.len() { s += d[i] as u64; i += 1; } s }
}'
    ins on_datagram 'let mut b3 = Budget::mint(d.len() as u64); self.n += spin_w(d, Tracked::new(&mut b3));'
}
demo "a budget parameter in the shell inside a local macro_rules! verus (no text match exempts it)" budget-verified \
    'loop: fx_shell::spin_w has 1 loop(s)' e_shellbud_v
demo "a loop inside run's event loop" run-loops "loop: fx_shell::run has 1 loop(s)" \
    sed -i 's/^        srv.on_wake(0);/        srv.on_wake(0);\n        let mut k = 0;\n        while k < n { srv.n += buf[k] as u64; k += 1; }/' "$tmp/fx/$L"
demo "a std-body closure loop inside run's event loop" stdloop "loop: fx_shell::run has 1 loop(s)" \
    sed -i 's/^        srv.on_wake(0);/        srv.on_wake(0);\n        buf[..n].iter().for_each(|b| srv.n += *b as u64);/' "$tmp/fx/$L"
e_iter() { ins on_datagram 'let mut it = Vec::<Option<Box<fx_lib::Node>>>::new().into_iter(); if let Some(t) = it.next() { std::mem::forget(t); }'; }
demo "DROP through drop glue: a recursive vec::IntoIter dropped (its glue drops the rest)" glue-drop \
    'DROP: fx_shell::Server::on_datagram calls drop std::vec::IntoIter<std::option::Option<std::boxed::Box<fx_lib::Node' e_iter
e_budget2() {
    app "$L" 'pub mod budget { pub struct Budget; }'
    ins on_datagram 'let b2 = budget::Budget; let _ = &b2;'
}
demo "a second Budget type" budget-unique 'more than one Budget type' e_budget2

# ---- the ledgers
TAB=$(printf '\t')
e_newline() {
    ins on_datagram 'self.v.push(7);'
    app tools/input-cost-open.txt "fx_shell::Server::on_datagram${TAB}std::vec::Vec::push${TAB}GROW${TAB}1${TAB}9b4${TAB}Task 3: demo"
}
demo "a new open-ledger line" ledger-new 'a new open ledger line' e_newline
e_newloop() {
    ins on_datagram 'let mut i = 0; while i < d.len() { self.n += d[i] as u64; i += 1; }'
    app tools/input-loops.txt "fx_shell::Server::on_datagram${TAB}1${TAB}9b4${TAB}Task 3: demo"
}
demo "a new loops-ledger line" ledger-new 'a new loops ledger line' e_newloop
e_raise() {
    ins on_wake 'self.v.push(2);'
    sub tools/input-cost-open.txt "s/${TAB}GROW${TAB}1${TAB}/${TAB}GROW${TAB}2${TAB}/"
}
demo "a raised count" ledger-raised 'count raised from 1 to 2' e_raise
demo "a count that is not the tree's" ledger-count 'count 1, but the tree has 2' ins on_wake 'self.v.push(2);'
demo "an owner that is a merged phase" ledger-merged 'owner 9b1 is a merged phase' \
    sub tools/input-cost-open.txt "s/${TAB}9b4${TAB}/${TAB}9b1${TAB}/"
demo "owner startup on a line the walk from main does not find" ledger-startup 'owner `startup` is only for' \
    sub tools/input-cost-open.txt "s/${TAB}9b4${TAB}/${TAB}startup${TAB}/"
e_startup2() {
    gen src/bin/x.rs 'fn main() {
    let mut v: Vec<u8> = Vec::new();
    v.push(1);
    std::mem::forget(v);
    let s = unsafe { std::os::fd::FromRawFd::from_raw_fd(3) };
    std::mem::forget(fx_shell::run(s));
}'
    app tools/input-cost-open.txt "x::main${TAB}std::vec::Vec::push${TAB}GROW${TAB}1${TAB}startup${TAB}startup: once per process"
    sub tools/input-cost-open.txt "s/^fx_shell::Server::on_wake\(${TAB}.*${TAB}\)9b4${TAB}/fx_shell::Server::on_wake\1startup${TAB}/"
}
absent='subtree: x::main'
demo "owner startup: accepted on a site only main reaches, refused on a run-reachable one (one binary dump)" ledger-startup \
    "subtree: fx_shell::Server::on_wake" e_startup2
absent=
demo "an owner that is not a phase" ledger-owner 'owner zz is not a phase' sub tools/input-cost-open.txt "s/${TAB}9b4${TAB}/${TAB}zz${TAB}/"
demo "a 9b4 line whose reason names no task" ledger-task "a 9b4 line's reason names its owning task" \
    sub tools/input-cost-open.txt 's/Task 3:/task three:/'
demo "a stale ledger line" ledger-stale 'stale open ledger line' sub "$L" '/^        self.v.push(1);$/d'
demo "an avl DROP in the open ledger" ledger-avl 'avl internals are never ledgered open' \
    app tools/input-cost-open.txt "quic::avl::split${TAB}drop quic::avl::Node${TAB}DROP${TAB}1${TAB}9b4${TAB}Task 6: demo"

# ---- the std table's pin
demo "a std-table edit without the digest" digest "the std table's digest is not STD_DIGEST" \
    sub tools/input-cost-std.txt 's/^GROW std::vec::Vec::push$/O1 std::vec::Vec::push/'
fresh
rc=0
out=$(python3 -I "$tool" --dump "$base" --src "$root" --roots "$root/tools/input-roots.txt" --std "$tmp/fx/tools/input-cost-std.txt" \
    --wrappers "$root/tools/input-cost-wrappers.txt" --open "$root/tools/input-cost-open.txt" \
    --loops "$root/tools/input-loops.txt" --std-digest "$fxd" 2>&1) || rc=$?
if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -F "for the demos' fixtures only" > /dev/null; then
    miss "--std-digest on the real tree: rc=$rc:
$out"
else
    off digest-real
    out=$(python3 -I "$tmp/off/input_cost.py" --dump "$base" --src "$root" --roots "$root/tools/input-roots.txt" \
        --std "$tmp/fx/tools/input-cost-std.txt" --wrappers "$root/tools/input-cost-wrappers.txt" \
        --open "$root/tools/input-cost-open.txt" --loops "$root/tools/input-loops.txt" --std-digest "$fxd" 2>&1) || :
    if printf '%s\n' "$out" | grep -F -e "for the demos' fixtures only" -e Traceback > /dev/null; then
        miss "--std-digest on the real tree: still refused (or crashed) with digest-real off"
    else
        echo "input-cost-demos: --std-digest on the real tree: refused (and not with digest-real off)"
        n=$((n + 1))
    fi
fi

fresh
rc=0
out=$(python3 -I "$tool" --dump "$base" --src "$tmp/fx" --roots "$tmp/fx/tools/input-roots.txt" \
    --std "$tmp/fx/tools/input-cost-std.txt" --wrappers "$tmp/fx/tools/input-cost-wrappers.txt" \
    --open "$tmp/fx/tools/input-cost-open.txt" --loops "$tmp/fx/tools/input-loops.txt" 2>&1) || rc=$?
if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -F -- "--bin is required" > /dev/null; then
    miss "a run without --bin outside the demos: rc=$rc:
$out"
else
    off bin-required
    out=$(python3 -I "$tmp/off/input_cost.py" --dump "$base" --src "$tmp/fx" --roots "$tmp/fx/tools/input-roots.txt" \
        --std "$tmp/fx/tools/input-cost-std.txt" --wrappers "$tmp/fx/tools/input-cost-wrappers.txt" \
        --open "$tmp/fx/tools/input-cost-open.txt" --loops "$tmp/fx/tools/input-loops.txt" 2>&1) || :
    if printf '%s\n' "$out" | grep -F -e "--bin is required" -e Traceback > /dev/null; then
        miss "a run without --bin: still refused (or crashed) with bin-required off"
    else
        echo "input-cost-demos: a run without --bin outside the demos: refused (and not with bin-required off)"
        n=$((n + 1))
    fi
fi

[ "$bad" -eq 0 ] || die "$bad demo(s) failed"
echo "input-cost-demos: ok ($n demos)"
