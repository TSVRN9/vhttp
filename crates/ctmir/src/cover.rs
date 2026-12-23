//! What of the shipped binary the MIR model holds (`ct-front cover=`). The binary's `main`, every fn a call or a drop in any
//! block of theirs names, and every fn rustc's collector says their code uses (directly, by a vtable, a fn pointer or a constant)
//! make a set, std's fns included. For each fn of it, the model has a rule for all its own body does when nothing panics
//! (`modelled`), or there is a line `out <name>: <why>`, and the lines are the reviewed file's
//! (tools/ct-driver/expected-cover.txt).
//!
//! A fn that at once calls one that never returns, with constants, has no line either (`ends`, `ends_by`): the compiler leaves that of every ghost
//! closure, and what is called is in the set.
//!
//! What this does not say:
//! - a fn in the model may call one that is outside; that one has a line. So no line of its own does not mean that `sem` can run
//!   it to the end (`sem::in_subset` is that);
//! - the blocks a body reaches by unwinding only are not judged (the model has no unwinding: a panic ends its run). What they call
//!   and drop is in the set;
//! - a line's reasons are the translator's words, which nothing proves. A fn that a row of the std model stands for
//!   (`sem::std_model`) is judged by its body like any other, and so mostly has a line;
//! - a fn whose code is in std's own object files has no collector's record: what it runs through `dyn` or a fn pointer that std
//!   made is not in the set (one the server's code made is), nor what a system call or a compiler-made intrinsic does;
//! - what a failed `assert` runs (std's panic), and what std runs before `main` and after it, are not in the set.
#[allow(unused_imports)]
use crate::boxes::*;
#[cfg(verus_keep_ghost)]
use crate::e9::{mono_row, static_row};
use crate::e9_check::{x_mono_row, x_static_row};
use crate::e9_rec::{dec_e9, E9Rec};
#[cfg(verus_keep_ghost)]
use crate::e9_rec::decode_e9;
#[cfg(verus_keep_ghost)]
use crate::fwd::bare;
use crate::fwd_run::{same, x_bare};
#[cfg(verus_keep_ghost)]
use crate::json::{print, Json};
#[cfg(verus_keep_ghost)]
use crate::schema::{fld, key, obj};
use crate::json::{bytes_eq, parse};
use crate::look::*;
use crate::lower::*;
use crate::lower_fn::*;
use crate::mir::*;
use crate::pipeline::{cat, insert_sorted};
#[cfg(verus_keep_ghost)]
use crate::pipeline::read_as;
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
use crate::schema::decode_parts;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
use crate::text::{copy, put};
#[cfg(verus_keep_ghost)]
use ctcore::syntax as c;
use vstd::prelude::*;

verus! {

/// The fn a run of the shipped server starts in.
pub open spec fn main_key() -> Seq<u8> { b"os::main"@ }

/// Every instance of the dump, in its order.
pub open spec fn every(m: MirCrate) -> Seq<usize> { Seq::new(m.insts@.len(), |k: int| k as usize) }

/// `r` marks the entry block of `b` and every block a marked one goes on to when nothing panics.
pub open spec fn live(b: Body, r: Seq<bool>) -> bool {
    r.len() == b.blocks@.len() && r.len() > 0 && r[0]
        && forall|x: int| 0 <= x < r.len() && #[trigger] r[x] ==> succs_in(b.blocks@[x].terminator.kind, marks(r))
}

/// `ctmir::sem` has a rule for each statement and terminator a run of fn `i`'s body meets.
pub open spec fn modelled(m: MirCrate, pol: Policy, i: nat) -> bool {
    inst_body(m, i) matches Some(b) && b.spread_arg is None && sig_ok(m, b) && locals_ok(m, b)
        && exists|r: Seq<bool>| #[trigger] live(b, r) && forall|x: int| 0 <= x < r.len() && #[trigger] r[x] ==> block_ok(m, cpol(pol), b, b.blocks@[x])
}

/// `t` calls insts[`j`], which it does not come back from (`stop`), or whatever.
pub open spec fn calls(m: MirCrate, t: TerminatorKind, j: nat, stop: bool) -> bool {
    t matches TerminatorKind::Call { func, target, .. } && callee_of(m, func) matches Some((k, _)) && k == j && (stop ==> target is None)
}

pub open spec fn all_const(t: TerminatorKind) -> bool {
    t matches TerminatorKind::Call { args, .. } && forall|k: int| 0 <= k < args@.len() ==> #[trigger] args@[k] is Constant
}

/// All fn `i` does is to call one that never returns, with constants: what the compiler leaves of a ghost closure (a panic).
pub open spec fn ends(m: MirCrate, i: nat) -> bool {
    inst_body(m, i) matches Some(b) && b.blocks@.len() > 0 && b.blocks@[0].statements@.len() == 0
        && all_const(b.blocks@[0].terminator.kind) && exists|j: nat| calls(m, b.blocks@[0].terminator.kind, j, true)
}

/// Before anything else fn `i` calls one that `ends`: the shim through which a pointer to a ghost closure is called.
pub open spec fn ends_by(m: MirCrate, i: nat) -> bool {
    inst_body(m, i) matches Some(b) && b.blocks@.len() > 0
        && (forall|k: int| 0 <= k < b.blocks@[0].statements@.len() ==> borrow_of_local((#[trigger] b.blocks@[0].statements@[k]).kind))
        && exists|j: nat| #[trigger] ends(m, j) && calls(m, b.blocks@[0].terminator.kind, j, false)
}

pub open spec fn borrow_of_local(s: StatementKind) -> bool {
    s matches StatementKind::Assign(p, Rvalue::Ref(_, _, q)) && p.projection@.len() == 0 && q.projection@.len() == 0
}

/// `out <name>: `, or `out intrinsic <name>: ` for the call of an intrinsic (its fallback body is a fn of the same name).
pub open spec fn out_head(m: MirCrate, i: nat) -> Seq<u8> {
    b"out "@ + (if m.insts@[i as int].kind is Intrinsic { b"intrinsic "@ } else { b""@ }) + m.insts@[i as int].name@ + b": "@
}

/// No fn of `s` but `i` has `i`'s name and kind.
pub open spec fn alone(m: MirCrate, s: Set<nat>, i: nat) -> bool {
    forall|j: nat| #[trigger] s.contains(j) && j < m.insts@.len() && m.insts@[j as int].name@ == m.insts@[i as int].name@
        && (m.insts@[j as int].kind is Intrinsic) == (m.insts@[i as int].kind is Intrinsic) ==> j == i
}

/// A line of `ls` names fn `i` as outside.
pub open spec fn told(m: MirCrate, i: nat, ls: Seq<Seq<u8>>) -> bool {
    exists|k: int| 0 <= k < ls.len() && starts(#[trigger] ls[k], out_head(m, i))
}

/// The dump names the fn that `t` calls or drops with, if it does either.
pub open spec fn known(m: MirCrate, b: Body, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Call { func, .. } => callee_of(m, func) is Some,
        TerminatorKind::Drop { place, .. } => place_ty(m, b, place) matches Some(ty) && drop_row(m, ty) matches Some(d)
            && (d.empty || inst_idx(m, d.glue) is Some),
        TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => false,
        _ => true,
    }
}

/// That fn is in `s`.
pub open spec fn met(m: MirCrate, b: Body, t: TerminatorKind, s: Set<nat>) -> bool {
    match t {
        TerminatorKind::Call { func, .. } => callee_of(m, func) matches Some((j, _)) ==> s.contains(j),
        TerminatorKind::Drop { place, .. } => match place_ty(m, b, place) {
            Some(ty) => match drop_row(m, ty) {
                Some(d) => d.empty || (inst_idx(m, d.glue) matches Some(j) ==> s.contains(j)),
                None => true,
            },
            None => true,
        },
        _ => true,
    }
}

pub open spec fn all_known(m: MirCrate, b: Body) -> bool { forall|x: int| 0 <= x < b.blocks@.len() ==> known(m, b, #[trigger] b.blocks@[x].terminator.kind) }

pub open spec fn all_met(m: MirCrate, b: Body, s: Set<nat>) -> bool { forall|x: int| 0 <= x < b.blocks@.len() ==> met(m, b, #[trigger] b.blocks@[x].terminator.kind, s) }

/// The dump has the fns with ids `us`, and they are in `s`.
pub open spec fn ids_met(m: MirCrate, us: Seq<usize>, s: Set<nat>) -> bool {
    forall|y: int| 0 <= y < us.len() ==> (inst_idx(m, #[trigger] us[y]) matches Some(k) && s.contains(k))
}

/// The fns that static `d`'s initial value points to are in `s`.
pub open spec fn static_met(m: MirCrate, e: E9Rec, d: DefId, s: Set<nat>) -> bool { static_row(e, d) matches Some(q) && ids_met(m, q.raw@, s) }

/// If fn `i`'s code is generated for the binary, what rustc's collector found it to use is in `s`: calls, drops, fns made into
/// pointers, and those its constants, vtables and statics point to.
pub open spec fn gen_met(m: MirCrate, e: E9Rec, i: nat, s: Set<nat>) -> bool {
    mono_row(e, m.insts@[i as int].id) matches Some(r) ==> {
        &&& r.uses matches Some(us) && ids_met(m, us@, s)
        &&& ids_met(m, r.raw@, s)
        &&& forall|y: int| 0 <= y < r.statics@.len() ==> static_met(m, e, #[trigger] r.statics@[y], s)
    }
}

/// Fn `i` has a line, or it only calls a fn that does not return (`ends`), or the model has a rule for all it does and the dump names
/// whatever it calls.
pub open spec fn covered_fn(m: MirCrate, e: E9Rec, pol: Policy, s: Set<nat>, ls: Seq<Seq<u8>>, i: nat) -> bool {
    &&& i < m.insts@.len() && (told(m, i, ls) && alone(m, s, i) || ends(m, i) || ends_by(m, i) || modelled(m, pol, i) && all_known(m, inst_body(m, i)->Some_0))
    &&& inst_body(m, i) matches Some(b) ==> all_met(m, b, s)
    &&& gen_met(m, e, i, s)
}

/// **No fn the dump shows the server running is left out**: `s` holds `main` and whatever fn a body of it calls or drops with or
/// its code uses, and each is in the model or named by a line of `ls`.
pub open spec fn covers(m: MirCrate, e: E9Rec, pol: Policy, s: Set<nat>, ls: Seq<Seq<u8>>) -> bool {
    &&& exists|i: int| 0 <= i < m.insts@.len() && (#[trigger] m.insts@[i]).key@ == main_key()
    &&& forall|i: int| 0 <= i < m.insts@.len() && (#[trigger] m.insts@[i]).key@ == main_key() ==> s.contains(i as nat)
    &&& forall|i: nat| #[trigger] s.contains(i) ==> covered_fn(m, e, pol, s, ls, i)
}

/// **What the check claims** of the binary's dump: report `out` covers it, and is the reviewed file `pin` (its `#` lines
/// aside) when `ok`.
pub open spec fn cover_ok(dump: Seq<u8>, manifests: Seq<Seq<u8>>, pin: Seq<u8>, out: Seq<u8>, ok: bool) -> bool {
    &&& exists|j: Json, m: MirCrate, e: E9Rec, pol: Policy, s: Set<nat>| print(j) == dump && #[trigger] read_as(dump, j, m)
        && decode_e9(j, e) && #[trigger] policy_of(manifests, pol) && #[trigger] covers(m, e, pol, s, split(out, 10u8))
    &&& ok ==> bare(split(pin, 10u8)) == split(out, 10u8)
}

// ------------------------------------------------------------------ the set

/// What the walk holds: `seen` marks the fns met, `todo` lists them, each once.
pub open spec fn walk(m: MirCrate, seen: Seq<bool>, todo: Seq<usize>) -> bool {
    &&& seen.len() == m.insts@.len()
    &&& forall|i: int| 0 <= i < seen.len() && #[trigger] seen[i] ==> todo.contains(i as usize)
    &&& forall|k: int| 0 <= k < todo.len() ==> (#[trigger] todo[k]) < seen.len() && seen[todo[k] as int]
}

/// The walk only grows.
pub open spec fn on(a: Seq<bool>, x: Seq<usize>, b: Seq<bool>, y: Seq<usize>) -> bool {
    &&& a.len() == b.len() && x.len() <= y.len() && y.subrange(0, x.len() as int) == x
    &&& forall|i: int| 0 <= i < a.len() && a[i] ==> #[trigger] b[i]
}

proof fn lemma_marks_on(a: Seq<bool>, b: Seq<bool>)
    requires a.len() == b.len(), forall|i: int| 0 <= i < a.len() && a[i] ==> #[trigger] b[i],
    ensures forall|i: nat| #[trigger] marks(a).contains(i) ==> marks(b).contains(i),
{
    assert forall|i: nat| #[trigger] marks(a).contains(i) implies marks(b).contains(i) by { lemma_marks(a, i); lemma_marks(b, i); }
}

/// Adds fn `j` to the walk.
fn meet(Ghost(m): Ghost<MirCrate>, seen: &mut Vec<bool>, todo: &mut Vec<usize>, j: usize)
    requires walk(m, old(seen)@, old(todo)@), j < m.insts@.len(),
    ensures walk(m, final(seen)@, final(todo)@), on(old(seen)@, old(todo)@, final(seen)@, final(todo)@), marks(final(seen)@).contains(j as nat),
{
    let ghost (a, x) = (seen@, todo@);
    if !seen[j] {
        seen.set(j, true);
        todo.push(j);
        proof {
            assert(todo@.subrange(0, x.len() as int) =~= x);
            assert forall|i: int| 0 <= i < seen@.len() && #[trigger] seen@[i] implies todo@.contains(i as usize) by {
                if i == j { assert(todo@[x.len() as int] == j); } else {
                    assert(a[i]);
                    let k = choose|k: int| 0 <= k < x.len() && x[k] == i as usize;
                    assert(todo@[k] == i as usize);
                }
            }
        }
    } else {
        proof { assert(todo@.subrange(0, x.len() as int) =~= x); }
    }
    proof { lemma_marks(seen@, j as nat); }
}

/// The fn a terminator calls or drops with, met; `known`.
fn meet_term(m: &MirCrate, b: &Body, t: &TerminatorKind, seen: &mut Vec<bool>, todo: &mut Vec<usize>) -> (r: bool)
    requires walk(*m, old(seen)@, old(todo)@),
    ensures walk(*m, final(seen)@, final(todo)@), on(old(seen)@, old(todo)@, final(seen)@, final(todo)@),
        r ==> known(*m, *b, *t), met(*m, *b, *t, marks(final(seen)@)),
{
    proof { assert(todo@.subrange(0, todo@.len() as int) =~= todo@); }
    match t {
        TerminatorKind::Call { func, .. } => {
            let (j, _) = match x_callee_of(m, func) { Some(c) => c, None => return false };
            meet(Ghost(*m), seen, todo, j);
            true
        },
        TerminatorKind::Drop { place, .. } => {
            let ty = match x_place_ty(m, b, place) { Some(ty) => ty, None => return false };
            let d = match x_drop_row(m, ty) { Some(d) => d, None => return false };
            if d.empty { return true; }
            let j = match x_inst_idx(m, d.glue) { Some(j) => j, None => return false };
            meet(Ghost(*m), seen, todo, j);
            true
        },
        TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => false,
        _ => true,
    }
}

proof fn lemma_on_trans(a: Seq<bool>, x: Seq<usize>, b: Seq<bool>, y: Seq<usize>, c: Seq<bool>, z: Seq<usize>)
    requires on(a, x, b, y), on(b, y, c, z),
    ensures on(a, x, c, z),
{
    assert(z.subrange(0, x.len() as int) =~= y.subrange(0, x.len() as int));
    assert forall|i: int| 0 <= i < a.len() && a[i] implies #[trigger] c[i] by { assert(b[i]); }
}

/// Every fn a body names, met; `all_known`.
fn meet_all(m: &MirCrate, b: &Body, seen: &mut Vec<bool>, todo: &mut Vec<usize>) -> (r: bool)
    requires walk(*m, old(seen)@, old(todo)@),
    ensures walk(*m, final(seen)@, final(todo)@), on(old(seen)@, old(todo)@, final(seen)@, final(todo)@),
        r ==> all_known(*m, *b), all_met(*m, *b, marks(final(seen)@)),
{
    proof { assert(todo@.subrange(0, todo@.len() as int) =~= todo@); }
    let mut all = true;
    let mut x: usize = 0;
    while x < b.blocks.len()
        invariant x <= b.blocks@.len(), walk(*m, seen@, todo@), on(old(seen)@, old(todo)@, seen@, todo@),
            forall|y: int| 0 <= y < x ==> met(*m, *b, #[trigger] b.blocks@[y].terminator.kind, marks(seen@)),
            all ==> forall|y: int| 0 <= y < x ==> known(*m, *b, #[trigger] b.blocks@[y].terminator.kind),
        decreases b.blocks.len() - x,
    {
        let ghost (a, z) = (seen@, todo@);
        if !meet_term(m, b, &b.blocks[x].terminator.kind, seen, todo) { all = false; }
        proof { lemma_on_trans(old(seen)@, old(todo)@, a, z, seen@, todo@); lemma_marks_on(a, seen@); }
        x += 1;
    }
    all
}

/// The fns with ids `us`, met; `ids_met`.
fn meet_ids(m: &MirCrate, us: &Vec<usize>, seen: &mut Vec<bool>, todo: &mut Vec<usize>) -> (r: bool)
    requires walk(*m, old(seen)@, old(todo)@),
    ensures walk(*m, final(seen)@, final(todo)@), on(old(seen)@, old(todo)@, final(seen)@, final(todo)@),
        r ==> ids_met(*m, us@, marks(final(seen)@)),
{
    proof { assert(todo@.subrange(0, todo@.len() as int) =~= todo@); }
    let mut y: usize = 0;
    while y < us.len()
        invariant y <= us@.len(), walk(*m, seen@, todo@), on(old(seen)@, old(todo)@, seen@, todo@),
            forall|z: int| 0 <= z < y ==> (inst_idx(*m, #[trigger] us@[z]) matches Some(k) && marks(seen@).contains(k)),
        decreases us.len() - y,
    {
        let ghost (a, z) = (seen@, todo@);
        let j = match x_inst_idx(m, us[y]) { Some(j) => j, None => return false };
        meet(Ghost(*m), seen, todo, j);
        proof { lemma_on_trans(old(seen)@, old(todo)@, a, z, seen@, todo@); lemma_marks_on(a, seen@); }
        y += 1;
    }
    true
}

/// What the collector found fn `i` to use, met; `gen_met`.
fn meet_gen(m: &MirCrate, e: &E9Rec, i: usize, seen: &mut Vec<bool>, todo: &mut Vec<usize>) -> (r: bool)
    requires walk(*m, old(seen)@, old(todo)@), i < m.insts@.len(),
    ensures walk(*m, final(seen)@, final(todo)@), on(old(seen)@, old(todo)@, final(seen)@, final(todo)@),
        r ==> gen_met(*m, *e, i as nat, marks(final(seen)@)),
{
    let ghost (a0, z0) = (seen@, todo@);
    proof { assert(todo@.subrange(0, todo@.len() as int) =~= todo@); }
    let q = match x_mono_row(e, m.insts[i].id) { Some(q) => q, None => return true };
    let row = &e.mono[q];
    let us = match &row.uses { Some(us) => us, None => return false };
    if !meet_ids(m, us, seen, todo) { return false; }
    let ghost (a1, z1) = (seen@, todo@);
    let ok = meet_ids(m, &row.raw, seen, todo);
    proof { lemma_on_trans(a0, z0, a1, z1, seen@, todo@); lemma_marks_on(a1, seen@); }
    if !ok { return false; }
    let mut y: usize = 0;
    while y < row.statics.len()
        invariant y <= row.statics@.len(), walk(*m, seen@, todo@), on(a0, z0, seen@, todo@), a0 == old(seen)@, z0 == old(todo)@,
            ids_met(*m, us@, marks(seen@)), ids_met(*m, row.raw@, marks(seen@)),
            forall|z: int| 0 <= z < y ==> static_met(*m, *e, #[trigger] row.statics@[z], marks(seen@)),
        decreases row.statics.len() - y,
    {
        let ghost (a, z) = (seen@, todo@);
        let sq = match x_static_row(e, row.statics[y]) { Some(sq) => sq, None => return false };
        let ok = meet_ids(m, &e.statics[sq].raw, seen, todo);
        proof { lemma_on_trans(a0, z0, a, z, seen@, todo@); lemma_marks_on(a, seen@); }
        if !ok { return false; }
        y += 1;
    }
    true
}

proof fn lemma_gen_grow(m: MirCrate, e: E9Rec, i: nat, s: Set<nat>, t: Set<nat>)
    requires gen_met(m, e, i, s), forall|k: nat| #[trigger] s.contains(k) ==> t.contains(k),
    ensures gen_met(m, e, i, t),
{
    if let Some(r) = mono_row(e, m.insts@[i as int].id) {
        assert forall|y: int| 0 <= y < r.statics@.len() implies static_met(m, e, #[trigger] r.statics@[y], t) by {
            assert(static_met(m, e, r.statics@[y], s));
        }
    }
}

/// `alone` in the set the walk made.
fn x_alone(m: &MirCrate, Ghost(seen): Ghost<Seq<bool>>, todo: &Vec<usize>, i: usize) -> (r: bool)
    requires walk(*m, seen, todo@), i < m.insts@.len(),
    ensures r ==> alone(*m, marks(seen), i as nat),
{
    let x = &m.insts[i];
    let n = m.insts.len();
    let intr = matches!(x.kind, InstanceKind::Intrinsic);
    let mut k: usize = 0;
    while k < todo.len()
        invariant k <= todo@.len(), walk(*m, seen, todo@), *x == m.insts@[i as int], intr == (x.kind is Intrinsic),
            forall|z: int| 0 <= z < k && m.insts@[(#[trigger] todo@[z]) as int].name@ == x.name@ && (m.insts@[todo@[z] as int].kind is Intrinsic) == intr
                ==> todo@[z] == i,
        decreases todo.len() - k,
    {
        let j = todo[k];
        if j != i && bytes_eq(m.insts[j].name.as_slice(), x.name.as_slice()) && matches!(m.insts[j].kind, InstanceKind::Intrinsic) == intr { return false; }
        k += 1;
    }
    proof {
        assert forall|j: nat| #[trigger] marks(seen).contains(j) && j < m.insts@.len() && m.insts@[j as int].name@ == x.name@
            && (m.insts@[j as int].kind is Intrinsic) == intr implies j == i by {
            lemma_marks(seen, j);
            let k = choose|k: int| 0 <= k < todo@.len() && todo@[k] == j as usize;
            assert(j < n && (todo@[k] as int) == j);
            assert(m.insts@[todo@[k] as int].name@ == x.name@);
        }
    }
    true
}

/// `ends`.
fn x_ends(m: &MirCrate, i: usize) -> (r: bool)
    ensures r ==> ends(*m, i as nat),
{
    let b = match x_inst_body(m, i) { Some(b) => b, None => return false };
    if b.blocks.len() == 0 || b.blocks[0].statements.len() != 0 { return false; }
    match &b.blocks[0].terminator.kind {
        TerminatorKind::Call { func, args, target: None, .. } => match x_callee_of(m, func) {
            Some((j, _)) => {
                let mut k: usize = 0;
                while k < args.len()
                    invariant k <= args@.len(), forall|z: int| 0 <= z < k ==> #[trigger] args@[z] is Constant,
                    decreases args.len() - k,
                {
                    if !matches!(&args[k], Operand::Constant(_)) { return false; }
                    k += 1;
                }
                proof { assert(calls(*m, b.blocks@[0].terminator.kind, j as nat, true)); }
                true
            },
            None => false,
        },
        _ => false,
    }
}

/// `ends_by`.
fn x_ends_by(m: &MirCrate, i: usize) -> (r: bool)
    ensures r ==> ends_by(*m, i as nat),
{
    let b = match x_inst_body(m, i) { Some(b) => b, None => return false };
    if b.blocks.len() == 0 { return false; }
    let ss = &b.blocks[0].statements;
    let mut k: usize = 0;
    while k < ss.len()
        invariant k <= ss@.len(), b.blocks@.len() > 0, *ss == b.blocks@[0].statements,
            forall|z: int| 0 <= z < k ==> borrow_of_local((#[trigger] ss@[z]).kind),
        decreases ss.len() - k,
    {
        match &ss[k].kind {
            StatementKind::Assign(p, Rvalue::Ref(_, _, q)) => if p.projection.len() != 0 || q.projection.len() != 0 { return false; },
            _ => return false,
        }
        k += 1;
    }
    match &b.blocks[0].terminator.kind {
        TerminatorKind::Call { func, .. } => match x_callee_of(m, func) {
            Some((j, _)) => {
                if !x_ends(m, j) { return false; }
                proof { assert(ends(*m, j as nat) && calls(*m, b.blocks@[0].terminator.kind, j as nat, false)); }
                true
            },
            None => false,
        },
        _ => false,
    }
}

proof fn lemma_modelled(m: MirCrate, pol: Policy, i: nat, cb: c::Body, r: Seq<bool>)
    requires lowers_body(m, pol, every(m), i, cb, r),
    ensures modelled(m, pol, i),
{
    let b = inst_body(m, i)->Some_0;
    assert forall|x: int| 0 <= x < r.len() && #[trigger] r[x] implies succs_in(b.blocks@[x].terminator.kind, marks(r))
        && block_ok(m, cpol(pol), b, b.blocks@[x]) by {
        assert(block_rel(m, pol, every(m), b, b.locals@.len(), cb.locals@.len(), r, b.blocks@[x], cb.blocks@[x], r[x]));
    }
    assert(live(b, r));
}

// ------------------------------------------------------------------ the lines

fn why(es: &Vec<Reject>, out: &mut Vec<Vec<u8>>) {
    let mut k: usize = 0;
    while k < es.len()
        decreases es.len() - k,
    {
        let t = match &es[k] {
            Reject::Unsupported { what, .. } => copy(what),
            Reject::Unresolved { callee, .. } => cat(b"a call of ", callee.as_slice()),
            Reject::Attr { msg, .. } => copy(msg),
            Reject::Root { msg, .. } => copy(msg),
        };
        insert_sorted(out, t);
        k += 1;
    }
}

/// Fn `i`'s line.
fn line(m: &MirCrate, i: usize, es: &Vec<Reject>) -> (l: Vec<u8>)
    requires i < m.insts@.len(),
{
    let x = &m.insts[i];
    let mut l = cat(if matches!(x.kind, InstanceKind::Intrinsic) { b"out intrinsic " } else { b"out " }, x.name.as_slice());
    let mut ws: Vec<Vec<u8>> = Vec::new();
    why(es, &mut ws);
    let mut k: usize = 0;
    while k < ws.len()
        decreases ws.len() - k,
    {
        put(&mut l, if k == 0 { b": " } else { b"; " });
        put(&mut l, ws[k].as_slice());
        k += 1;
    }
    l.push(10u8);
    l
}

fn x_told(m: &MirCrate, i: usize, ls: &Vec<Vec<u8>>) -> (r: bool)
    requires i < m.insts@.len(),
    ensures r ==> told(*m, i as nat, views(ls@)),
{
    let x = &m.insts[i];
    let mut h: Vec<u8> = Vec::new();
    put(&mut h, b"out ");
    if matches!(x.kind, InstanceKind::Intrinsic) { put(&mut h, b"intrinsic "); }
    put(&mut h, x.name.as_slice());
    put(&mut h, b": ");
    proof { assert(h@ =~= out_head(*m, i as nat)); }
    let mut k: usize = 0;
    while k < ls.len()
        invariant h@ == out_head(*m, i as nat),
        decreases ls.len() - k,
    {
        if starts_pub(&ls[k], h.as_slice()) {
            proof { assert(views(ls@)[k as int] == ls@[k as int]@); }
            return true;
        }
        k += 1;
    }
    false
}

/// `every`, built.
fn x_every(m: &MirCrate) -> (r: Vec<usize>)
    ensures r@ == every(*m),
{
    let mut r: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < m.insts.len()
        invariant k <= m.insts@.len(), r@ == Seq::new(k as nat, |i: int| i as usize),
        decreases m.insts.len() - k,
    {
        r.push(k);
        k += 1;
        proof { assert(r@ =~= Seq::new(k as nat, |i: int| i as usize)); }
    }
    proof { assert(r@ =~= every(*m)); }
    r
}

/// The walk's start: the fns of `main_key`.
fn mains(m: &MirCrate) -> (r: (Vec<bool>, Vec<usize>))
    ensures walk(*m, r.0@, r.1@), r.1@.len() > 0 ==> exists|i: int| 0 <= i < m.insts@.len() && (#[trigger] m.insts@[i]).key@ == main_key(),
        forall|i: int| 0 <= i < m.insts@.len() && (#[trigger] m.insts@[i]).key@ == main_key() ==> marks(r.0@).contains(i as nat),
{
    let mut seen: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < m.insts.len()
        invariant k <= m.insts@.len(), seen@.len() == k, forall|i: int| 0 <= i < k ==> !#[trigger] seen@[i],
        decreases m.insts.len() - k,
    {
        seen.push(false);
        k += 1;
    }
    let mut todo: Vec<usize> = Vec::new();
    k = 0;
    while k < m.insts.len()
        invariant k <= m.insts@.len(), walk(*m, seen@, todo@),
            todo@.len() > 0 ==> exists|i: int| 0 <= i < m.insts@.len() && (#[trigger] m.insts@[i]).key@ == main_key(),
            forall|i: int| 0 <= i < k && (#[trigger] m.insts@[i]).key@ == main_key() ==> marks(seen@).contains(i as nat),
        decreases m.insts.len() - k,
    {
        if bytes_eq(m.insts[k].key.as_slice(), b"os::main") {
            let ghost a = seen@;
            meet(Ghost(*m), &mut seen, &mut todo, k);
            proof { lemma_marks_on(a, seen@); assert(m.insts@[k as int].key@ == main_key()); }
        }
        k += 1;
    }
    (seen, todo)
}

/// The set and the lines (`covers`), or what stops it.
fn cover(m: &MirCrate, e: &E9Rec, pol: &Policy) -> (r: Result<(Vec<u8>, Ghost<Set<nat>>), Vec<u8>>)
    ensures r matches Ok((out, s)) ==> covers(*m, *e, *pol, s@, split(out@, 10u8)),
{
    let order = x_every(m);
    let (mut seen, mut todo) = mains(m);
    if todo.len() == 0 { return Err(cat(b"cover: no fn os::main", b"")); }
    let ghost start = seen@;
    let mut lines: Vec<Vec<u8>> = Vec::new();
    let mut bad: Vec<usize> = Vec::new();
    let mut w = no_types();
    let mut q: usize = 0;
    // each fn is listed once, so the bound on `q` stops no walk
    while q < todo.len() && q < m.insts.len()
        invariant q <= todo@.len(), order@ == every(*m), walk(*m, seen@, todo@), memo_ok(*m, w), start.len() == seen@.len(),
            forall|i: int| 0 <= i < start.len() && start[i] ==> #[trigger] seen@[i],
            forall|k: int| 0 <= k < bad@.len() ==> (#[trigger] bad@[k]) < m.insts@.len(),
            forall|k: int| 0 <= k < q ==> bad@.contains(#[trigger] todo@[k]) || ends(*m, todo@[k] as nat) || ends_by(*m, todo@[k] as nat)
                || modelled(*m, *pol, todo@[k] as nat) && all_known(*m, inst_body(*m, todo@[k] as nat)->Some_0),
            forall|k: int| 0 <= k < q ==> (inst_body(*m, (#[trigger] todo@[k]) as nat) matches Some(b) ==> all_met(*m, b, marks(seen@))),
            forall|k: int| 0 <= k < q ==> gen_met(*m, *e, (#[trigger] todo@[k]) as nat, marks(seen@)),
        decreases m.insts.len() - q,
    {
        let i = todo[q];
        let ghost (a, x, bad0) = (seen@, todo@, bad@);
        let mut es: Vec<Reject> = Vec::new();
        let mut ks = crate::lower_term::no_keys();
        let mut fits = match lower_body(m, pol, &order, &mut ks, i, false, &mut es, &mut w) {
            Some((cb, _info, rr)) => { proof { lemma_modelled(*m, *pol, i as nat, cb, rr@); } true },
            None => false,
        };
        if let Some(b) = x_inst_body(m, i) {
            if !meet_all(m, b, &mut seen, &mut todo) {
                fits = false;
                es.push(Reject::Root { path: copy(&m.insts[i].name), msg: cat(b"a call or drop the dump names no fn for", b"") });
            }
        } else { proof { assert(todo@.subrange(0, x.len() as int) =~= x); } }
        let ghost (a1, x1) = (seen@, todo@);
        if !meet_gen(m, e, i, &mut seen, &mut todo) { return Err(cat(b"cover: the dump's record of what this fn uses is not whole: ", m.insts[i].name.as_slice())); }
        proof { lemma_marks_on(a1, seen@); lemma_on_trans(a, x, a1, x1, seen@, todo@); }
        if !fits && !x_ends(m, i) && !x_ends_by(m, i) {
            insert_sorted(&mut lines, line(m, i, &es));
            bad.push(i);
            proof {
                assert(bad@[bad0.len() as int] == i);
                assert forall|k: int| 0 <= k < q && bad0.contains(#[trigger] x[k]) implies bad@.contains(x[k]) by {
                    let z = choose|z: int| 0 <= z < bad0.len() && bad0[z] == x[k];
                    assert(bad@[z] == x[k]);
                }
            }
        }
        proof {
            lemma_marks_on(a, seen@);
            assert forall|k: int| 0 <= k < q implies #[trigger] todo@[k] == x[k] by { assert(todo@.subrange(0, x.len() as int)[k] == x[k]); }
            assert(todo@.subrange(0, x.len() as int)[q as int] == x[q as int]);
            assert forall|k: int| 0 <= k < q + 1 implies (inst_body(*m, (#[trigger] todo@[k]) as nat) matches Some(b) ==> all_met(*m, b, marks(seen@))) by {
                if k < q && inst_body(*m, todo@[k] as nat) is Some { assert(todo@[k] == x[k]); assert(all_met(*m, inst_body(*m, x[k] as nat)->Some_0, marks(a))); }
            }
            assert forall|k: int| 0 <= k < q + 1 implies gen_met(*m, *e, (#[trigger] todo@[k]) as nat, marks(seen@)) by {
                if k < q { assert(todo@[k] == x[k]); lemma_gen_grow(*m, *e, x[k] as nat, marks(a), marks(seen@)); }
            }
        }
        q += 1;
    }
    if q < todo.len() { return Err(cat(b"cover: the walk did not end", b"")); }
    let mut out: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < lines.len()
        decreases lines.len() - k,
    {
        put(&mut out, lines[k].as_slice());
        k += 1;
    }
    let ls = split_exec(out.as_slice(), 10u8);
    k = 0;
    while k < bad.len()
        invariant k <= bad@.len(), forall|z: int| 0 <= z < bad@.len() ==> (#[trigger] bad@[z]) < m.insts@.len(),
            walk(*m, seen@, todo@), forall|z: int| 0 <= z < k ==> told(*m, (#[trigger] bad@[z]) as nat, views(ls@)) && alone(*m, marks(seen@), bad@[z] as nat),
        decreases bad.len() - k,
    {
        if !x_told(m, bad[k], &ls) { return Err(cat(b"cover: a fn name with a newline: ", m.insts[bad[k]].name.as_slice())); }
        if !x_alone(m, Ghost(seen@), &todo, bad[k]) { return Err(cat(b"cover: two fns have one name: ", m.insts[bad[k]].name.as_slice())); }
        k += 1;
    }
    let ghost s = marks(seen@);
    proof {
        lemma_marks_on(start, seen@);
        assert forall|i: nat| #[trigger] s.contains(i) implies covered_fn(*m, *e, *pol, s, split(out@, 10u8), i) by {
            lemma_marks(seen@, i);
            assert(todo@.contains(i as usize));
            let k = choose|k: int| 0 <= k < todo@.len() && todo@[k] == i as usize;
            assert(todo@[k] as nat == i);
        }
    }
    Ok((out, Ghost(s)))
}

/// **The coverage run**: `Ok((report, ok))`, `ok` when the report is the reviewed file.
pub fn cover_pipeline(dump: &[u8], manifests: &Vec<Vec<u8>>, pin: &[u8]) -> (r: Result<(Vec<u8>, bool), Vec<u8>>)
    ensures r matches Ok((out, ok)) ==> cover_ok(dump@, views(manifests@), pin@, out@, ok),
{
    let j = match parse(dump) { Some(j) => j, None => return Err(cat(b"dump: not JSON in the dump's subset", b"")) };
    let ghost jj = j;
    let (m, o) = match decode_parts(j) { Some(p) => p, None => return Err(cat(b"dump: does not decode as a MIR crate", b"")) };
    let e = match dec_e9(Ghost(jj), o) { Some(e) => e, None => return Err(cat(b"dump: its e9 record does not decode", b"")) };
    let ghost m0 = m;
    let pol = parse_manifests(manifests)?;
    let m = match crate::unbox::unbox(m) { Some(m) => m, None => return Err(cat(b"dump: no type ()", b"")) };
    proof {
        crate::schema_fun::lemma_dump_crate(jj, m0);
        assert(read_as(dump@, jj, m));
    }
    let (out, Ghost(s)) = cover(&m, &e, &pol)?;
    let ok = same(&x_bare(&split_exec(pin, 10u8)), &split_exec(out.as_slice(), 10u8));
    proof { assert(covers(m, e, pol, s, split(out@, 10u8))); }
    Ok((out, ok))
}

} // verus!
