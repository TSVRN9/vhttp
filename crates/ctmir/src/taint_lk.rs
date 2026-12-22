//! The link between the runs of the secret-reach theorem and `sem`'s: where `sem::mir_run` and `taint_nr::nrun`
//! with no release (`taint_nr::bare`) both complete, they emit the same events and end in frames that hold the same
//! (`linked`). `sem` copies the pointee of each `&mut` argument into a slot of the callee and writes it back when the callee
//! returns; `nrun` keeps one memory. The callee's slot `j` stands for the place the argument points to (`sg[j]`), and the
//! caller's cells hold the slots' values there (`taint_lp::lay`).
//!
//! **Premise on the run** (`run_sol`), nothing checks it (carryover sc-ct-taint-sem): at every call, each `&mut` argument
//! points to a part its cell's value has (`solid`), not to a field of a zero-sized value held as `Unit`: `sem` writes such a
//! field in the callee's slot and loses it at the write-back, so the two runs differ there. And a `declassify` leaf's argument
//! holds no `&mut`: its event would name the location, which the two runs number differently.
//!
//! `theorem_leak_sem` is the theorem over `mir_run`. A root's run is the case of a call (`lemma_lk_body`) from a frame whose locals are the root's `&mut` pointees and which has no slots.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::{cpol, Policy};
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::taint_er::leak;
#[cfg(verus_keep_ghost)]
use crate::taint_ind::*;
#[cfg(verus_keep_ghost)]
use crate::taint_lb::*;
#[cfg(verus_keep_ghost)]
use crate::taint_lp::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ni::*;
#[cfg(verus_keep_ghost)]
use crate::taint_nr::*;
#[cfg(verus_keep_ghost)]
use ctcore::ct::diverge;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{as_int, mark_ev, nth, read_at, write_at, Event, Frame, Root, PE};
use ctcore::sem::{Loc, Val};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the premise

/// A `&mut` points to a part of its cell's value.
pub open spec fn mut_sol(f: Frame, v: Val) -> bool {
    v matches Val::Mut(l) ==> (root_val(f, l.root) matches Some(x) && solid(x, l.path))
}

/// The run of `insts[j]` from `f` meets the premise in its calls, within `fuel` (as `ub::run_ub` walks a run).
pub open spec fn run_sol(m: MirCrate, pol: CallPolicy, j: nat, f: Frame, fuel: nat) -> bool
    decreases fuel, 3nat,
{
    inst_body(m, j) matches Some(b) ==> block_sol(m, pol, b, 0, f, fuel)
}

pub open spec fn block_sol(m: MirCrate, pol: CallPolicy, b: Body, bb: nat, f: Frame, fuel: nat) -> bool
    decreases fuel, 2nat,
{
    if fuel == 0 || bb >= b.blocks@.len() { true } else {
        let blk = b.blocks@[bb as int];
        exec_stmts(m, b, f, blk.statements@, blk.statements@.len()) matches Some((f1, _, _)) ==> {
            &&& term_sol(m, pol, b, blk.terminator.kind, f1, fuel)
            &&& step_term(m, pol, b, blk.terminator.kind, f1, fuel) matches Step::Jump(t, f2, _, _) ==> block_sol(m, pol, b, t, f2, (fuel - 1) as nat)
        }
    }
}

pub open spec fn term_sol(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, f: Frame, fuel: nat) -> bool
    decreases fuel, 1nat,
{
    match t {
        TerminatorKind::Drop { place, .. } => match (place_ty(m, b, place), eval_place(f, place)) {
            (Some(ty), Some((PRes::At(l), _))) => match drop_row(m, ty) {
                Some(d) => d.empty || vec_int(m, ty) || match glue_of(m, d.glue) { Some((j, gb)) => call_sol(m, pol, j, gb, seq![Val::Mut(l)], f, fuel), None => true },
                None => true,
            },
            _ => true,
        },
        TerminatorKind::Call { func, args, destination, target: Some(_), .. } => match (callee_of(m, func), eval_ops(m, f, args@, args@.len())) {
            (Some((j, g)), Some((vs, _, _))) => if j >= m.insts@.len() { true } else if is_leaf(m, pol, m.insts@[j as int].key@, g) {
                pol.declassify.contains(m.insts@[j as int].key@) && vs.len() == 1 ==> mut_free(vs[0])
            } else { match inst_body(m, j) { Some(cb) => call_sol(m, pol, j, cb, vs, f, fuel), None => true } },
            _ => true,
        },
        _ => true,
    }
}

/// The body call `sem::body_call` makes.
pub open spec fn call_sol(m: MirCrate, pol: CallPolicy, j: nat, cb: Body, vs: Seq<Val>, f: Frame, fuel: nat) -> bool
    decreases fuel, 0nat,
{
    &&& forall|x: int| 0 <= x < vs.len() ==> mut_sol(f, #[trigger] vs[x])
    &&& fuel > 0 ==> run_sol(m, pol, j, mir_entry(m, j, vs, call_slots(m, cb, f, vs)), (fuel - 1) as nat)
}

// ------------------------------------------------------------------ the two frames

/// `sem`'s frame `f` and `nrun`'s frame `n`: slot `j` of `f` stands for the place `sg[j]` in a slot of `n`, whose cells are
/// `bs` elsewhere.
pub open spec fn linked(bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame) -> bool {
    let r = Ren::Sub(sg, f.locals.len());
    &&& f.slots.len() == sg.len() && good(bs, sg)
    &&& n.locals == rsq(r, f.locals)
    &&& n.slots == lay(bs, sg, rsq(r, f.slots), sg.len())
}

pub open spec fn sub(sg: Seq<Option<Loc>>, f: Frame) -> Ren { Ren::Sub(sg, f.locals.len()) }

/// Two evaluated places, one renamed.
pub open spec fn pr_rel(r: Ren, p: PRes, q: PRes) -> bool {
    match (p, q) {
        (PRes::At(l), PRes::At(l2)) => mv(r, l) == Val::Mut(l2),
        (PRes::Snap(v), PRes::Snap(w)) => w == ren(r, v),
        _ => false,
    }
}

/// A place read in the two frames.
proof fn lemma_load(bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, l: Loc, l2: Loc)
    requires linked(bs, sg, f, n), mv(sub(sg, f), l) == Val::Mut(l2), load(f, l) is Some,
    ensures load(n, l2) == Some(ren(sub(sg, f), load(f, l)->Some_0)),
{
    let r = sub(sg, f);
    lemma_ren_read(r, root_val(f, l.root)->Some_0, l.path);
    if let Root::Slot(j) = l.root {
        let vs = rsq(r, f.slots);
        lemma_lay(bs, sg, vs, sg.len());
        let a = sg[j as int]->Some_0;
        lemma_read_cat(n.slots[a.root->Slot_0 as int], a.path, l.path);
        assert(at1(n.slots, a) == vs[j as int]);
    }
}

/// A place whose part is there in one frame is there in the other.
proof fn lemma_sol(bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, l: Loc, l2: Loc)
    requires linked(bs, sg, f, n), mv(sub(sg, f), l) == Val::Mut(l2), mut_sol(f, Val::Mut(l)),
    ensures mut_sol(n, Val::Mut(l2)),
{
    let r = sub(sg, f);
    lemma_ren_solid(r, root_val(f, l.root)->Some_0, l.path);
    if let Root::Slot(j) = l.root {
        let vs = rsq(r, f.slots);
        lemma_lay(bs, sg, vs, sg.len());
        let a = sg[j as int]->Some_0;
        assert(at1(n.slots, a) == vs[j as int]);
        assert(solid1(n.slots, a));
        lemma_solid_cat(n.slots[a.root->Slot_0 as int], a.path, l.path);
    }
}

/// A write to one place in the two frames.
proof fn lemma_st(bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, l: Loc, l2: Loc, v: Val)
    requires linked(bs, sg, f, n), mv(sub(sg, f), l) == Val::Mut(l2), store(f, l, v) is Some,
    ensures store(n, l2, ren(sub(sg, f), v)) matches Some(n2) && linked(bs, sg, store(f, l, v)->Some_0, n2)
        && n2.slots.len() == n.slots.len() && n2.locals.len() == n.locals.len(),
        store(f, l, v)->Some_0.locals.len() == f.locals.len(),
{
    let r = sub(sg, f);
    let f2 = store(f, l, v)->Some_0;
    let w = ren(r, v);
    match l.root {
        Root::Local(x) => {
            lemma_ren_write(r, f.locals[x as int], l.path, v);
            let n2 = store(n, l2, w)->Some_0;
            assert(n2.locals =~= rsq(r, f2.locals));
        },
        Root::Slot(j) => {
            let vs = rsq(r, f.slots);
            lemma_lay(bs, sg, vs, sg.len());
            let a = sg[j as int]->Some_0;
            let k = a.root->Slot_0 as int;
            let x = write_at(f.slots[j as int], l.path, v);
            lemma_ren_write(r, f.slots[j as int], l.path, v);
            lemma_write_cat(n.slots[k], a.path, l.path, w);
            assert(at1(n.slots, a) == vs[j as int]);
            lemma_lay_upd(bs, sg, vs, sg.len(), j as int, ren(r, x));
            assert(rsq(r, f2.slots) =~= vs.update(j as int, ren(r, x)));
        },
    }
}

/// A write to a slot that stands for nothing.
proof fn lemma_st_dead(bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, l: Loc, v: Val)
    requires linked(bs, sg, f, n), mv(sub(sg, f), l) == Val::Unit, store(f, l, v) is Some,
    ensures linked(bs, sg, store(f, l, v)->Some_0, n), store(f, l, v)->Some_0.locals.len() == f.locals.len(),
{
    let r = sub(sg, f);
    let f2 = store(f, l, v)->Some_0;
    let j = l.root->Slot_0 as int;
    let x = write_at(f.slots[j], l.path, v);
    lemma_lay_upd(bs, sg, rsq(r, f.slots), sg.len(), j, ren(r, x));
    assert(rsq(r, f2.slots) =~= rsq(r, f.slots).update(j, ren(r, x)));
}

// ------------------------------------------------------------------ places, operands, rvalues

proof fn lemma_pv(bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, p: PRes, q: PRes)
    requires linked(bs, sg, f, n), pr_rel(sub(sg, f), p, q), pres_val(f, p) is Some,
    ensures pres_val(n, q) == Some(ren(sub(sg, f), pres_val(f, p)->Some_0)),
{
    if let (PRes::At(l), PRes::At(l2)) = (p, q) { lemma_load(bs, sg, f, n, l, l2); }
}

proof fn lemma_ext(r: Ren, p: PRes, q: PRes, e: PE)
    requires pr_rel(r, p, q), r is Sub,
    ensures pr_rel(r, extend(p, e), extend(q, e)),
{
    match (p, q) {
        (PRes::At(l), PRes::At(l2)) => {
            let l3 = Loc { root: l.root, path: l.path.push(e) };
            if let Root::Slot(j) = l.root { assert(mv(r, l3)->Mut_0.path =~= l2.path.push(e)); }
        },
        (PRes::Snap(v), PRes::Snap(_)) => lemma_ren_get(r, v, e),
        _ => {},
    }
}

/// `sem` and `nrun` evaluate one place.
proof fn lemma_pls(bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, x: nat, ps: Seq<ProjectionElem>, k: nat)
    requires linked(bs, sg, f, n), x < f.locals.len(),
    ensures ({
        let b = PRes::At(Loc { root: Root::Local(x), path: seq![] });
        (places(f, b, ps, k) matches Some((p, e)) && places(n, b, ps, k) matches Some((q, e2))) ==>
            pr_rel(sub(sg, f), places(f, b, ps, k)->Some_0.0, places(n, b, ps, k)->Some_0.0) && places(f, b, ps, k)->Some_0.1 == places(n, b, ps, k)->Some_0.1
    }),
    decreases k,
{
    let b = PRes::At(Loc { root: Root::Local(x), path: seq![] });
    let r = sub(sg, f);
    if k > 0 && places(f, b, ps, k) is Some && places(n, b, ps, k) is Some {
        lemma_pls(bs, sg, f, n, x, ps, (k - 1) as nat);
        let (p, q) = (places(f, b, ps, (k - 1) as nat)->Some_0.0, places(n, b, ps, (k - 1) as nat)->Some_0.0);
        lemma_pv(bs, sg, f, n, p, q);
        let cur = pres_val(f, p)->Some_0;
        match cur { Val::Arr(vs) => lemma_ren_agg(r, vs), _ => {} }
        match ps[k - 1] {
            ProjectionElem::Field(i, _) => lemma_ext(r, p, q, PE::Field(i as nat)),
            ProjectionElem::Downcast(v) => lemma_ext(r, p, q, PE::Variant(v as nat)),
            ProjectionElem::Index(y) => {
                if let Some(Val::Int(i)) = root_val(f, Root::Local(y as nat)) { lemma_ext(r, p, q, PE::Index(i as nat)); assert(n.locals[y as int] == ren(r, f.locals[y as int])); }
            },
            ProjectionElem::ConstantIndex { offset, min_length: _, from_end } => {
                if let Val::Arr(vs) = cur { lemma_ext(r, p, q, PE::Index(if from_end { (vs.len() - offset) as nat } else { offset as nat })); }
            },
            _ => {},
        }
    }
}

/// A place whose root is a local (`false`: the run stops in both).
proof fn lemma_place(bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, p: Place)
    requires linked(bs, sg, f, n), p.local < f.locals.len(),
    ensures eval_place(f, p) is Some && eval_place(n, p) is Some ==> pr_rel(sub(sg, f), eval_place(f, p)->Some_0.0, eval_place(n, p)->Some_0.0)
        && eval_place(f, p)->Some_0.1 == eval_place(n, p)->Some_0.1,
        read_place(f, p) is Some && read_place(n, p) is Some ==> read_place(n, p) == Some((ren(sub(sg, f), read_place(f, p)->Some_0.0), read_place(f, p)->Some_0.1)),
{
    lemma_pls(bs, sg, f, n, p.local as nat, p.projection@, p.projection@.len());
    if read_place(f, p) is Some && read_place(n, p) is Some { lemma_pv(bs, sg, f, n, eval_place(f, p)->Some_0.0, eval_place(n, p)->Some_0.0); }
}

/// Two results of an evaluation: equal but for the renaming, if both are there.
pub open spec fn vrel(r: Ren, a: Option<(Val, Seq<Event>, nat)>, b: Option<(Val, Seq<Event>, nat)>) -> bool {
    a is Some && b is Some ==> b->Some_0.0 == ren(r, a->Some_0.0) && b->Some_0.1 == a->Some_0.1
}

pub open spec fn op_in(f: Frame, x: Operand) -> bool {
    match x { Operand::Copy(p) => p.local < f.locals.len(), Operand::Move(p) => p.local < f.locals.len(), _ => true }
}

proof fn lemma_op(m: MirCrate, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, x: Operand)
    requires linked(bs, sg, f, n), op_in(f, x),
    ensures vrel(sub(sg, f), eval_op(m, f, x), eval_op(m, n, x)),
{
    match x {
        Operand::Copy(p) => lemma_place(bs, sg, f, n, p),
        Operand::Move(p) => lemma_place(bs, sg, f, n, p),
        Operand::Constant(c) => { lemma_const_mf(m, c); if let Some((v, _)) = const_val(m, c) { lemma_ren_mf(sub(sg, f), v); } },
        _ => {},
    }
}

proof fn lemma_ops(m: MirCrate, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, xs: Seq<Operand>, k: nat)
    requires linked(bs, sg, f, n), k <= xs.len(), forall|j: int| 0 <= j < xs.len() ==> op_in(f, #[trigger] xs[j]),
    ensures eval_ops(m, f, xs, k) is Some && eval_ops(m, n, xs, k) is Some ==>
        eval_ops(m, n, xs, k)->Some_0.0 == rsq(sub(sg, f), eval_ops(m, f, xs, k)->Some_0.0) && eval_ops(m, n, xs, k)->Some_0.1 == eval_ops(m, f, xs, k)->Some_0.1,
    decreases k,
{
    let r = sub(sg, f);
    if k == 0 { assert(rsq(r, seq![]) =~= Seq::<Val>::empty()); } else {
        lemma_ops(m, bs, sg, f, n, xs, (k - 1) as nat);
        lemma_op(m, bs, sg, f, n, xs[k - 1]);
        if eval_ops(m, f, xs, k) is Some && eval_ops(m, n, xs, k) is Some {
            let vs = eval_ops(m, f, xs, (k - 1) as nat)->Some_0.0;
            let v = eval_op(m, f, xs[k - 1])->Some_0.0;
            assert(rsq(r, vs.push(v)) =~= rsq(r, vs).push(ren(r, v)));
        }
    }
}

/// The places an rvalue reads are in the frame.
pub open spec fn rv_in(f: Frame, rv: Rvalue) -> bool {
    match rv {
        Rvalue::Use(x, _) => op_in(f, x),
        Rvalue::BinaryOp(_, x, y) => op_in(f, x) && op_in(f, y),
        Rvalue::CheckedBinaryOp(_, x, y) => op_in(f, x) && op_in(f, y),
        Rvalue::UnaryOp(_, x) => op_in(f, x),
        Rvalue::Cast(_, x, _) => op_in(f, x),
        Rvalue::Aggregate(_, xs) => forall|j: int| 0 <= j < xs@.len() ==> op_in(f, #[trigger] xs@[j]),
        Rvalue::Repeat(x, _) => op_in(f, x),
        Rvalue::Ref(_, _, p) => p.local < f.locals.len(),
        Rvalue::Len(p) => p.local < f.locals.len(),
        Rvalue::Discriminant(p) => p.local < f.locals.len(),
        Rvalue::CopyForDeref(p) => p.local < f.locals.len(),
        _ => true,
    }
}

proof fn lemma_un(m: MirCrate, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, op: UnOp, x: Operand)
    requires linked(bs, sg, f, n), op_in(f, x),
    ensures vrel(sub(sg, f), rv_un(m, b, f, op, x), rv_un(m, b, n, op, x)),
{
    let r = sub(sg, f);
    lemma_op(m, bs, sg, f, n, x);
    if rv_un(m, b, f, op, x) is Some && rv_un(m, b, n, op, x) is Some {
        match eval_op(m, f, x)->Some_0.0 {
            Val::Shr(bx) => if let Val::Arr(vs) = *bx { lemma_ren_agg(r, vs); },
            Val::Mut(l) => { if let Val::Mut(l2) = mv(r, l) { lemma_load(bs, sg, f, n, l, l2); if let Some(Val::Arr(vs)) = load(f, l) { lemma_ren_agg(r, vs); } } },
            _ => {},
        }
    }
}

proof fn lemma_agg(m: MirCrate, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, ak: AggregateKind, xs: Seq<Operand>)
    requires linked(bs, sg, f, n), forall|j: int| 0 <= j < xs.len() ==> op_in(f, #[trigger] xs[j]),
    ensures vrel(sub(sg, f), rv_agg(m, f, ak, xs), rv_agg(m, n, ak, xs)),
{
    lemma_ops(m, bs, sg, f, n, xs, xs.len());
    if let Some((vs, _, _)) = eval_ops(m, f, xs, xs.len()) { lemma_ren_agg(sub(sg, f), vs); }
}

proof fn lemma_bin(m: MirCrate, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, op: BinOp, x: Operand, y: Operand)
    requires linked(bs, sg, f, n), op_in(f, x), op_in(f, y),
    ensures vrel(sub(sg, f), rv_bin(m, b, f, op, x, y), rv_bin(m, b, n, op, x, y)),
{
    lemma_op(m, bs, sg, f, n, x);
    lemma_op(m, bs, sg, f, n, y);
}

/// Two integers hold no location.
proof fn lemma_ren_pair(r: Ren, vs: Seq<Val>)
    requires vs.len() == 2, vs[0] is Int, vs[1] is Int,
    ensures ren(r, Val::Tup(vs)) == Val::Tup(vs),
{
    lemma_ren_agg(r, vs);
    assert(rsq(r, vs) =~= vs);
}

proof fn lemma_checked1(r: Ren, m: MirCrate, b: Body, f: Frame, n: Frame, op: BinOp, x: Operand, y: Operand)
    requires vrel(r, eval_op(m, f, x), eval_op(m, n, x)), vrel(r, eval_op(m, f, y), eval_op(m, n, y)),
    ensures vrel(r, rv_checked(m, b, f, op, x, y), rv_checked(m, b, n, op, x, y)),
{
    if let Some((v, _, _)) = rv_checked(m, b, f, op, x, y) { lemma_ren_pair(r, v->Tup_0); }
}

proof fn lemma_checked(m: MirCrate, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, op: BinOp, x: Operand, y: Operand)
    requires linked(bs, sg, f, n), op_in(f, x), op_in(f, y),
    ensures vrel(sub(sg, f), rv_checked(m, b, f, op, x, y), rv_checked(m, b, n, op, x, y)),
{
    lemma_op(m, bs, sg, f, n, x);
    lemma_op(m, bs, sg, f, n, y);
    lemma_checked1(sub(sg, f), m, b, f, n, op, x, y);
}

proof fn lemma_cast(m: MirCrate, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, ck: CastKind, x: Operand, to: Ty)
    requires linked(bs, sg, f, n), op_in(f, x),
    ensures vrel(sub(sg, f), rv_cast(m, b, f, ck, x, to), rv_cast(m, b, n, ck, x, to)),
{
    lemma_op(m, bs, sg, f, n, x);
}

proof fn lemma_repeat(m: MirCrate, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, rv: Rvalue)
    requires linked(bs, sg, f, n), rv_in(f, rv), rv is Repeat,
    ensures vrel(sub(sg, f), eval_rv(m, b, f, rv), eval_rv(m, b, n, rv)),
{
    let r = sub(sg, f);
    if let Rvalue::Repeat(x, c) = rv {
        lemma_op(m, bs, sg, f, n, x);
        if let (Some((v, _, _)), Some(k)) = (eval_op(m, f, x), const_usize(m, c.id)) {
            let vs = Seq::new(k as nat, |_i: int| v);
            lemma_ren_agg(r, vs);
            assert(rsq(r, vs) =~= Seq::new(k as nat, |_i: int| ren(r, v)));
        }
    }
}

proof fn lemma_len(m: MirCrate, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, rv: Rvalue)
    requires linked(bs, sg, f, n), rv_in(f, rv), rv is Len || rv is Discriminant || rv is Ref || rv is CopyForDeref,
    ensures vrel(sub(sg, f), eval_rv(m, b, f, rv), eval_rv(m, b, n, rv)),
{
    let r = sub(sg, f);
    let p = match rv { Rvalue::Len(p) => p, Rvalue::Discriminant(p) => p, Rvalue::Ref(_, _, p) => p, Rvalue::CopyForDeref(p) => p, _ => arbitrary() };
    lemma_place(bs, sg, f, n, p);
    match read_place(f, p) { Some((Val::Arr(vs), _)) => lemma_ren_agg(r, vs), Some((Val::Adt(_, vs), _)) => lemma_ren_agg(r, vs), _ => {} }
}

proof fn lemma_rv(m: MirCrate, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, rv: Rvalue)
    requires linked(bs, sg, f, n), rv_in(f, rv),
    ensures vrel(sub(sg, f), eval_rv(m, b, f, rv), eval_rv(m, b, n, rv)),
{
    match rv {
        Rvalue::Use(x, _) => lemma_op(m, bs, sg, f, n, x),
        Rvalue::BinaryOp(op, x, y) => lemma_bin(m, b, bs, sg, f, n, op, x, y),
        Rvalue::CheckedBinaryOp(op, x, y) => lemma_checked(m, b, bs, sg, f, n, op, x, y),
        Rvalue::UnaryOp(op, x) => lemma_un(m, b, bs, sg, f, n, op, x),
        Rvalue::Cast(ck, x, to) => lemma_cast(m, b, bs, sg, f, n, ck, x, to),
        Rvalue::Aggregate(ak, xs) => lemma_agg(m, bs, sg, f, n, ak, xs@),
        Rvalue::Repeat(..) => lemma_repeat(m, b, bs, sg, f, n, rv),
        Rvalue::Ref(..) | Rvalue::Len(_) | Rvalue::Discriminant(_) | Rvalue::CopyForDeref(_) => lemma_len(m, b, bs, sg, f, n, rv),
        _ => {},
    }
}

// ------------------------------------------------------------------ statements

/// `store` in the two frames, of one evaluated place.
proof fn lemma_put(bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, l: Loc, l2: Loc, v: Val)
    requires linked(bs, sg, f, n), mv(sub(sg, f), l) == Val::Mut(l2),
    ensures store(f, l, v) matches Some(f2) ==> store(n, l2, ren(sub(sg, f), v)) matches Some(n2) && linked(bs, sg, f2, n2)
        && f2.locals.len() == f.locals.len(),
{
    if store(f, l, v) is Some { lemma_st(bs, sg, f, n, l, l2, v); }
}

/// The two runs' frames and traces after a step both take.
pub open spec fn frel(bs: Seq<Val>, sg: Seq<Option<Loc>>, k: nat, a: Option<(Frame, Seq<Event>, nat)>, b: Option<(Frame, Seq<Event>)>) -> bool {
    (a matches Some((f, e, _)) && b matches Some((n, e2))) ==>
        linked(bs, sg, a->Some_0.0, b->Some_0.0) && b->Some_0.1 == a->Some_0.1 && a->Some_0.0.locals.len() == k
}

proof fn lemma_ok_in(m: MirCrate, b: Body, f: Frame, s: Statement)
    requires stmt_ok(m, b, s), f.locals.len() == b.locals@.len(),
    ensures s.kind matches StatementKind::Assign(p, rv) ==> p.local < f.locals.len() && rv_in(f, rv),
{
}

proof fn lemma_exec(m: MirCrate, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, s: Statement)
    requires linked(bs, sg, f, n), nstmt_ok(m, b, s), f.locals.len() == b.locals@.len(),
    ensures frel(bs, sg, f.locals.len(), exec_stmt(m, b, f, s), nexec(m, b, n, s)),
{
    reveal(exec_stmt);
    if pun_of(m, b, s) is None {
        lemma_ok_in(m, b, f, s);
        if let StatementKind::Assign(p, rv) = s.kind {
            lemma_rv(m, b, bs, sg, f, n, rv);
            lemma_place(bs, sg, f, n, p);
            if let (Some((v, _, _)), Some((PRes::At(l), _)), Some((PRes::At(l2), _))) = (eval_rv(m, b, f, rv), eval_place(f, p), eval_place(n, p)) {
                lemma_put(bs, sg, f, n, l, l2, v);
            }
        }
    }
}

proof fn lemma_stmts(m: MirCrate, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, ss: Seq<Statement>, k: nat)
    requires linked(bs, sg, f, n), k <= ss.len(), forall|j: int| 0 <= j < ss.len() ==> nstmt_ok(m, b, #[trigger] ss[j]), f.locals.len() == b.locals@.len(),
    ensures frel(bs, sg, f.locals.len(), exec_stmts(m, b, f, ss, k), nstmts(m, b, n, ss, k)),
    decreases k,
{
    if k > 0 {
        let p = (k - 1) as nat;
        lemma_stmts(m, b, bs, sg, f, n, ss, p);
        if let (Some((f1, _, _)), Some((n1, _))) = (exec_stmts(m, b, f, ss, p), nstmts(m, b, n, ss, p)) {
            lemma_exec(m, b, bs, sg, f1, n1, ss[p as int]);
        }
    }
}

// ------------------------------------------------------------------ leaves

/// The two results of a leaf or of a body call.
pub open spec fn crel(bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, a: Option<(Val, Frame, Seq<Event>, nat)>, b: Option<(Val, Frame, Seq<Event>)>) -> bool {
    a is Some && b is Some ==> {
        let (x, y) = (a->Some_0, b->Some_0);
        linked(bs, sg, x.1, y.1) && y.0 == ren(sub(sg, f), x.0) && y.2 == x.2 && x.1.locals.len() == f.locals.len()
    }
}

/// A result without its cost.
pub open spec fn nocost(a: Option<(Val, Frame, Seq<Event>, nat)>) -> Option<(Val, Frame, Seq<Event>)> {
    match a { Some((v, f, e, _)) => Some((v, f, e)), None => None }
}

/// An argument read in the two frames.
proof fn lemma_arg(bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, v: Val)
    requires linked(bs, sg, f, n),
    ensures ({
        let r = sub(sg, f);
        &&& int_arg(ren(r, v)) == int_arg(v)
        &&& shr_arr(v) matches Some(xs) ==> shr_arr(ren(r, v)) == Some(rsq(r, xs))
        &&& mut_arr(f, v) matches Some((l, xs)) ==> (mut_arr(n, ren(r, v)) matches Some((l2, ys)) ==> ys == rsq(r, xs) && mv(r, l) == Val::Mut(l2))
    }),
{
    let r = sub(sg, f);
    match v {
        Val::Shr(x) => if let Val::Arr(xs) = *x { lemma_ren_agg(r, xs); },
        Val::Mut(l) => if let (Some((_, xs)), Val::Mut(l2)) = (mut_arr(f, v), mv(r, l)) { lemma_load(bs, sg, f, n, l, l2); lemma_ren_agg(r, xs); },
        _ => {},
    }
}

/// The std rows that write a `Vec`.
proof fn lemma_std_mut(m: MirCrate, g: StdFn, dty: Option<Ty>, vs: Seq<Val>, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame)
    requires linked(bs, sg, f, n), g is VecTruncate || g is VecPush || g is VecExtendFromSlice || g is VecSet,
    ensures crel(bs, sg, f, std_apply(m, g, dty, vs, f), nocost(std_apply(m, g, dty, rsq(sub(sg, f), vs), n))),
{
    let r = sub(sg, f);
    if vs.len() >= 2 && mut_arr(f, vs[0]) is Some && mut_arr(n, ren(r, vs[0])) is Some {
        lemma_arg(bs, sg, f, n, vs[0]);
        lemma_arg(bs, sg, f, n, vs[1]);
        let (l, xs) = mut_arr(f, vs[0])->Some_0;
        let l2 = mut_arr(n, ren(r, vs[0]))->Some_0.0;
        let ws = match g {
            StdFn::VecTruncate => xs.take(int_arg(vs[1])->Some_0 as int),
            StdFn::VecPush => xs.push(vs[1]),
            StdFn::VecExtendFromSlice => xs + shr_arr(vs[1])->Some_0,
            _ => xs.update(int_arg(vs[1])->Some_0 as int, vs[2]),
        };
        lemma_ren_agg(r, ws);
        lemma_put(bs, sg, f, n, l, l2, Val::Arr(ws));
        match g {
            StdFn::VecTruncate => if let Some(k) = int_arg(vs[1]) { if k as nat <= xs.len() { assert(rsq(r, ws) =~= rsq(r, xs).take(k as int)); } },
            StdFn::VecPush => { assert(rsq(r, ws) =~= rsq(r, xs).push(ren(r, vs[1]))); },
            StdFn::VecExtendFromSlice => if let Some(ys) = shr_arr(vs[1]) { assert(rsq(r, ws) =~= rsq(r, xs) + rsq(r, ys)); },
            _ => if let Some(k) = int_arg(vs[1]) { if vs.len() == 3 && (k as nat) < xs.len() { assert(rsq(r, ws) =~= rsq(r, xs).update(k as int, ren(r, vs[2]))); } },
        }
    }
}

/// The other rows.
proof fn lemma_std_ro(m: MirCrate, g: StdFn, dty: Option<Ty>, vs: Seq<Val>, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame)
    requires linked(bs, sg, f, n), !(g is VecTruncate || g is VecPush || g is VecExtendFromSlice || g is VecSet),
    ensures crel(bs, sg, f, std_apply(m, g, dty, vs, f), nocost(std_apply(m, g, dty, rsq(sub(sg, f), vs), n))),
{
    let r = sub(sg, f);
    if vs.len() >= 1 { lemma_arg(bs, sg, f, n, vs[0]); }
    if vs.len() >= 2 { lemma_arg(bs, sg, f, n, vs[1]); }
    if vs.len() >= 3 { lemma_arg(bs, sg, f, n, vs[2]); }
    lemma_ren_agg(r, seq![]);
    assert(rsq(r, seq![]) =~= Seq::<Val>::empty());
    match g {
        StdFn::VecFromElem => if vs.len() == 2 { if let Some(k) = int_arg(vs[1]) {
            let ws = Seq::new(k as nat, |_i: int| vs[0]);
            lemma_ren_agg(r, ws);
            assert(rsq(r, ws) =~= Seq::new(k as nat, |_i: int| ren(r, vs[0])));
        } },
        StdFn::SliceSubrange => if vs.len() == 3 { if let (Some(xs), Some(lo), Some(hi)) = (shr_arr(vs[0]), int_arg(vs[1]), int_arg(vs[2])) {
            if lo <= hi && hi as nat <= xs.len() {
                let ws = xs.subrange(lo as int, hi as int);
                lemma_ren_agg(r, ws);
                assert(rsq(r, ws) =~= rsq(r, xs).subrange(lo as int, hi as int));
            }
        } },
        StdFn::SliceToVec => if vs.len() == 1 { if let Some(xs) = shr_arr(vs[0]) { lemma_ren_agg(r, xs); } },
        StdFn::BoxNew => if vs.len() == 1 {
            lemma_ren_agg(r, vs);
            assert(vs =~= seq![vs[0]] && rsq(r, vs) =~= seq![ren(r, vs[0])]);
            if mut_free(vs[0]) { lemma_ren_mf(r, vs[0]); }
        },
        _ => {},
    }
}

proof fn lemma_leaf(m: MirCrate, pol: CallPolicy, key: Seq<u8>, g: GenericArgs, dty: Option<Ty>, vs: Seq<Val>, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame)
    requires linked(bs, sg, f, n), pol.declassify.contains(key) && vs.len() == 1 ==> mut_free(vs[0]),
    ensures crel(bs, sg, f, leaf_call(m, pol, key, g, dty, vs, f), nocost(leaf_call(m, pol, key, g, dty, rsq(sub(sg, f), vs), n))),
{
    let r = sub(sg, f);
    if pol.declassify.contains(key) { if vs.len() == 1 { lemma_ren_mf(r, vs[0]); } }
    else if pol.ghost_unit.contains(key) { if let Some(t) = dty { lemma_ul_val_mf(m, t); lemma_ren_mf(r, ul_val(m, t)); } }
    else if let Some(h) = std_model(m, key, g) {
        if h is VecTruncate || h is VecPush || h is VecExtendFromSlice || h is VecSet { lemma_std_mut(m, h, dty, vs, bs, sg, f, n); }
        else { lemma_std_ro(m, h, dty, vs, bs, sg, f, n); }
    }
}

// ------------------------------------------------------------------ a call's entry

/// Every cell of a frame: the slots a callee is given.
pub open spec fn cells(n: Frame) -> Seq<Val> { n.slots + n.locals }

pub open spec fn out(n: Frame) -> Ren { Ren::Out(n.slots.len(), n.locals.len()) }

/// Where the callee's slots are, when `cb` is called on `ws` from `n`: argument `j`'s place, for a `&mut` parameter.
pub open spec fn csg(m: MirCrate, cb: Body, n: Frame, ws: Seq<Val>) -> Seq<Option<Loc>> {
    Seq::new(ws.len(), |j: int| if is_mut_ref(m, cb.locals@[j + 1].ty) {
        match ws[j] { Val::Mut(l) => match mv(out(n), l) { Val::Mut(l2) => Some(l2), _ => None }, _ => None }
    } else { None })
}

/// Place `l` of `n` among its cells.
proof fn lemma_cell(n: Frame, l: Loc)
    requires mut_sol(n, Val::Mut(l)),
    ensures mv(out(n), l) matches Val::Mut(l2) && solid1(cells(n), l2) && at1(cells(n), l2) == load(n, l)->Some_0,
{
    match l.root {
        Root::Local(x) => { assert(cells(n)[n.slots.len() as int + x] == n.locals[x as int]); },
        Root::Slot(k) => { assert(cells(n)[k as int] == n.slots[k as int]); },
    }
}

/// The callee's slots stand for places that are there and do not meet.
proof fn lemma_csg(m: MirCrate, cb: Body, n: Frame, ws: Seq<Val>)
    requires ws.len() == cb.arg_count, cb.arg_count < cb.locals@.len(), forall|x: int| 0 <= x < ws.len() ==> mut_sol(n, #[trigger] ws[x]),
        entry_apart(enter(m, cb, n, ws), cb.arg_count as nat),
    ensures good(rsq(out(n), cells(n)), csg(m, cb, n, ws)),
{
    let (o, sg, en) = (out(n), csg(m, cb, n, ws), enter(m, cb, n, ws));
    let bs = rsq(o, cells(n));
    assert forall|j: int| 0 <= j < sg.len() implies (#[trigger] sg[j] matches Some(l) ==> solid1(bs, l) && has_loc(en.locals[j + 1], l)) by {
        if let Some(l) = sg[j] {
            lemma_cell(n, ws[j]->Mut_0);
            lemma_ren_solid(o, cells(n)[l.root->Slot_0 as int], l.path);
            assert(en.locals[j + 1] == ren(o, ws[j]));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < sg.len() implies (#[trigger] sg[i] matches Some(a) ==> (#[trigger] sg[j] matches Some(c) ==> locs_apart(a, c))) by {
        if let (Some(a), Some(c)) = (sg[i], sg[j]) {
            assert(leads(en, en.locals[i + 1], a, 1));
            assert(leads(en, en.locals[j + 1], c, 1));
        }
    }
}

proof fn lemma_enter(m: MirCrate, j: nat, cb: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, vs: Seq<Val>, ws: Seq<Val>)
    requires linked(bs, sg, f, n), ws == rsq(sub(sg, f), vs), inst_body(m, j) == Some(cb), args_ok(m, cb, f, vs),
        forall|x: int| 0 <= x < vs.len() ==> mut_sol(f, #[trigger] vs[x]), entry_apart(enter(m, cb, n, ws), cb.arg_count as nat),
    ensures linked(rsq(out(n), cells(n)), csg(m, cb, n, ws), mir_entry(m, j, vs, call_slots(m, cb, f, vs)), enter(m, cb, n, ws)),
        forall|x: int| 0 <= x < ws.len() ==> mut_sol(n, #[trigger] ws[x]), good(rsq(out(n), cells(n)), csg(m, cb, n, ws)),
{
    let (r, o, sg2, en) = (sub(sg, f), out(n), csg(m, cb, n, ws), enter(m, cb, n, ws));
    let bs2 = rsq(o, cells(n));
    let fe = mir_entry(m, j, vs, call_slots(m, cb, f, vs));
    let r2 = sub(sg2, fe);
    assert forall|x: int| 0 <= x < ws.len() implies mut_sol(n, #[trigger] ws[x]) by {
        if let Val::Mut(l) = vs[x] { if let Val::Mut(l2) = mv(r, l) { lemma_sol(bs, sg, f, n, l, l2); } }
        else if ws[x] is Mut { assert(vs[x] is Mut); }
    }
    lemma_csg(m, cb, n, ws);
    assert forall|x: int| 0 <= x < fe.locals.len() implies #[trigger] en.locals[x] == ren(r2, fe.locals[x]) by {
        if 1 <= x <= vs.len() {
            assert(arg_ok(m, cb, f, vs, x - 1));
            if is_mut_ref(m, cb.locals@[x].ty) {
                assert(ws[x - 1] == ren(r, vs[x - 1]));
                if let Val::Mut(l) = ws[x - 1] {
                    lemma_cell(n, l);
                    assert(sg2[x - 1] is Some);
                    assert(sg2[x - 1]->Some_0.path + Seq::<PE>::empty() =~= sg2[x - 1]->Some_0.path);
                } else { assert(sg2[x - 1] is None); }
            } else { lemma_ren_mf(r, vs[x - 1]); lemma_ren_mf(o, vs[x - 1]); lemma_ren_mf(r2, vs[x - 1]); }
        } else { lemma_ul_val_mf(m, cb.locals@[x].ty); lemma_ren_mf(r2, fe.locals[x]); }
    }
    assert(en.locals =~= rsq(r2, fe.locals));
    let ss = rsq(r2, fe.slots);
    assert forall|x: int| 0 <= x < sg2.len() implies (#[trigger] sg2[x] matches Some(l) ==> ss[x] == at1(bs2, l)) by {
        if let Some(l) = sg2[x] {
            assert(arg_ok(m, cb, f, vs, x));
            assert(ws[x] == ren(r, vs[x]));
            let (la, lb) = (vs[x]->Mut_0, ws[x]->Mut_0);
            let v = load(f, la)->Some_0;
            lemma_load(bs, sg, f, n, la, lb);
            lemma_cell(n, lb);
            lemma_ren_read(o, cells(n)[l.root->Slot_0 as int], l.path);
            lemma_ren_mf(r, v);
            lemma_ren_mf(o, v);
            lemma_ren_mf(r2, v);
        }
    }
    lemma_lay_id(bs2, sg2, ss, sg2.len());
    assert(en.slots =~= bs2);
}

// ------------------------------------------------------------------ a call's return

/// The way back into frame `n`.
pub open spec fn bak(n: Frame) -> Ren { Ren::Back(n.slots.len(), n.locals.len()) }

/// The frame of `k` slots whose cells are `c`.
pub open spec fn split(k: nat, c: Seq<Val>) -> Frame { Frame { locals: c.skip(k as int), slots: c.take(k as int) } }

/// The caller's cells after a callee that wrote nothing.
proof fn lemma_split0(n: Frame)
    ensures split(n.slots.len(), rsq(bak(n), rsq(out(n), cells(n)))) == n,
{
    let g = split(n.slots.len(), rsq(bak(n), rsq(out(n), cells(n))));
    assert forall|t: int| 0 <= t < cells(n).len() implies #[trigger] rsq(bak(n), rsq(out(n), cells(n)))[t] == cells(n)[t] by {
        lemma_back_out(n.slots.len(), n.locals.len(), cells(n)[t]);
    }
    assert(rsq(bak(n), rsq(out(n), cells(n))) =~= cells(n));
    assert(g.locals =~= n.locals);
    assert(g.slots =~= n.slots);
}

/// A write to a cell is a `store`.
proof fn lemma_split_put(k: nat, nl: nat, c: Seq<Val>, l: Loc, l2: Loc, v: Val)
    requires c.len() == k + nl, mv(Ren::Out(k, nl), l) == Val::Mut(l2), l2.root->Slot_0 < c.len(),
    ensures store(split(k, c), l, v) == Some(split(k, put1(c, Some(l2), v))),
{
    let g = split(k, put1(c, Some(l2), v));
    let h = store(split(k, c), l, v)->Some_0;
    assert(g.locals =~= h.locals);
    assert(g.slots =~= h.slots);
}

/// `sem::write_back`'s first `i` writes, and the cells the callee left.
proof fn lemma_wb(m: MirCrate, cb: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, vs: Seq<Val>, ws: Seq<Val>, cs: Seq<Val>, nl: nat, i: nat)
    requires linked(bs, sg, f, n), ws == rsq(sub(sg, f), vs), forall|x: int| 0 <= x < ws.len() ==> mut_sol(n, #[trigger] ws[x]),
        good(rsq(out(n), cells(n)), csg(m, cb, n, ws)), cs.len() == ws.len(), i <= ws.len(),
    ensures write_back(m, cb, f, vs, cs, i) matches Some(fi) ==> fi.locals.len() == f.locals.len() && linked(bs, sg, fi, split(n.slots.len(),
        rsq(bak(n), lay(rsq(out(n), cells(n)), csg(m, cb, n, ws), rsq(Ren::Sub(csg(m, cb, n, ws), nl), cs), i)))),
    decreases i,
{
    let k = n.slots.len();
    let (sg2, bs2, b) = (csg(m, cb, n, ws), rsq(out(n), cells(n)), bak(n));
    let ds = rsq(Ren::Sub(sg2, nl), cs);
    if i == 0 { lemma_split0(n); } else {
        let p = (i - 1) as nat;
        lemma_wb(m, cb, bs, sg, f, n, vs, ws, cs, nl, p);
        lemma_lay(bs2, sg2, ds, p);
        if write_back(m, cb, f, vs, cs, i) is Some && is_mut_ref(m, cb.locals@[i as int].ty) {
            let fp = write_back(m, cb, f, vs, cs, p)->Some_0;
            let x = lay(bs2, sg2, ds, p);
            let np = split(k, rsq(b, x));
            let (l, c) = (vs[p as int]->Mut_0, cs[p as int]);
            lemma_ren_mf(sub(sg, f), c);
            lemma_ren_mf(b, c);
            lemma_ren_mf(Ren::Sub(sg2, nl), c);
            assert(ws[p as int] == mv(sub(sg, f), l));
            if let Val::Mut(l1) = ws[p as int] {
                lemma_cell(n, l1);
                let l2 = sg2[p as int]->Some_0;
                lemma_st(bs, sg, fp, np, l, l1, c);
                lemma_split_put(k, n.locals.len(), rsq(b, x), l1, l2, c);
                lemma_ren_write(b, x[l2.root->Slot_0 as int], l2.path, c);
                assert(rsq(b, put1(x, Some(l2), c)) =~= put1(rsq(b, x), Some(l2), c));
            } else { lemma_st_dead(bs, sg, fp, np, l, c); }
        }
    }
}

proof fn lemma_leave(m: MirCrate, cb: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, vs: Seq<Val>, ws: Seq<Val>, cf: Frame, cn: Frame)
    requires linked(bs, sg, f, n), ws == rsq(sub(sg, f), vs), forall|x: int| 0 <= x < ws.len() ==> mut_sol(n, #[trigger] ws[x]),
        good(rsq(out(n), cells(n)), csg(m, cb, n, ws)), linked(rsq(out(n), cells(n)), csg(m, cb, n, ws), cf, cn),
    ensures return_to(m, cb, f, vs, cf) matches Some((v, f2)) ==> linked(bs, sg, f2, leave(n.slots.len(), cn)) && f2.locals.len() == f.locals.len()
        && ren(bak(n), cn.locals[0]) == ren(sub(sg, f), v) && cn.slots.len() == n.slots.len() + n.locals.len(),
{
    if let Some((v, _)) = return_to(m, cb, f, vs, cf) {
        let k = n.slots.len();
        let sg2 = csg(m, cb, n, ws);
        lemma_wb(m, cb, bs, sg, f, n, vs, ws, cf.slots, cf.locals.len(), ws.len());
        lemma_lay(rsq(out(n), cells(n)), sg2, rsq(sub(sg2, cf), cf.slots), sg2.len());
        assert(cn.slots.len() == k + n.locals.len());
        let (g, h) = (leave(k, cn), split(k, rsq(bak(n), cn.slots)));
        assert(g.locals =~= h.locals);
        assert(g.slots =~= h.slots);
        lemma_ren_mf(sub(sg2, cf), v);
        lemma_ren_mf(bak(n), v);
        lemma_ren_mf(sub(sg, f), v);
    }
}

// ------------------------------------------------------------------ the runs

/// `sem::body_call`'s result, if it returns.
pub open spec fn okv(r: Result<(Val, Frame, Seq<Event>, nat), Out>) -> Option<(Val, Frame, Seq<Event>, nat)> { match r { Ok(x) => Some(x), Err(_) => None } }

/// A block's end in the two runs.
pub open spec fn trel(bs: Seq<Val>, sg: Seq<Option<Loc>>, k: nat, a: Step, b: NStep) -> bool {
    b matches Some((t, n, e2)) ==> match a {
        Step::Jump(u, f, e, _) => t == Some(u) && linked(bs, sg, f, n) && e2 == e && f.locals.len() == k,
        Step::Stop(Out::Done(f, e, _)) => t is None && linked(bs, sg, f, n) && e2 == e && f.locals.len() == k,
        _ => true,
    }
}

/// The two runs' ends.
pub open spec fn rrel(bs: Seq<Val>, sg: Seq<Option<Loc>>, k: nat, a: Out, b: Option<(Frame, Seq<Event>)>) -> bool {
    (a matches Out::Done(f, e, _) && b matches Some((n, e2))) ==> linked(bs, sg, a->Done_0, b->Some_0.0) && b->Some_0.1 == a->Done_1 && a->Done_0.locals.len() == k
}

/// The mark's event names an amount, not a location.
proof fn lemma_mark(k: ctcore::syntax::Mark, r: Ren, vs: Seq<Val>)
    ensures mark_ev(k, rsq(r, vs)) == mark_ev(k, vs),
{
    ctcore::sem::lemma_mark_ev(k, vs);
    ctcore::sem::lemma_mark_ev(k, rsq(r, vs));
    if vs.len() > 1 { assert(rsq(r, vs)[1] == ren(r, vs[1])); }
    assert(as_int(nth(rsq(r, vs), 1)) == as_int(nth(vs, 1)));
}

/// A body call. A root's run is the case where `f` and `n` hold the root's `&mut` pointees in their locals and have no slots.
proof fn lemma_lk_body(m: MirCrate, pol: Policy, j: nat, cb: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, vs: Seq<Val>, fuel: nat)
    requires linked(bs, sg, f, n), inst_body(m, j) == Some(cb), call_sol(m, cpol(pol), j, cb, vs, f, fuel),
    ensures crel(bs, sg, f, okv(body_call(m, cpol(pol), j, cb, vs, f, fuel)), nbody(bare(), m, pol, j, cb, rsq(sub(sg, f), vs), n, fuel)),
    decreases fuel, 0nat,
{
    let ws = rsq(sub(sg, f), vs);
    if okv(body_call(m, cpol(pol), j, cb, vs, f, fuel)) is Some && nbody(bare(), m, pol, j, cb, ws, n, fuel) is Some {
        let (fe, en) = (mir_entry(m, j, vs, call_slots(m, cb, f, vs)), enter(m, cb, n, ws));
        let q = (fuel - 1) as nat;
        lemma_enter(m, j, cb, bs, sg, f, n, vs, ws);
        lemma_lk_run(m, pol, j, cb, rsq(out(n), cells(n)), csg(m, cb, n, ws), fe, en, q);
        let (cf, cn) = (mir_run(m, cpol(pol), j, fe, q)->Done_0, nrun(bare(), m, pol, j, en, q)->Some_0.0);
        lemma_leave(m, cb, bs, sg, f, n, vs, ws, cf, cn);
        lemma_mark(key_mark(m.insts@[j as int]), sub(sg, f), vs);
        assert((cn.slots.len() - n.slots.len()) as nat == n.locals.len());
        let e = mark_ev(key_mark(m.insts@[j as int]), ws) + nrun(bare(), m, pol, j, en, q)->Some_0.1;
        assert(e + Seq::<Event>::empty() =~= e);
    }
}

proof fn lemma_lk_call(m: MirCrate, pol: Policy, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, t: TerminatorKind, fuel: nat)
    requires linked(bs, sg, f, n), t is Call, nterm_ok(m, cpol(pol), b, t), term_sol(m, cpol(pol), b, t, f, fuel), f.locals.len() == b.locals@.len(),
    ensures trel(bs, sg, f.locals.len(), step_term(m, cpol(pol), b, t, f, fuel), nterm(bare(), m, pol, b, t, n, fuel)),
    decreases fuel, 1nat,
{
    if let TerminatorKind::Call { func, args, destination, target: Some(tb), unwind: _ } = t {
        lemma_ops(m, bs, sg, f, n, args@, args@.len());
        lemma_place(bs, sg, f, n, destination);
        if let (Some((j, g)), Some((vs, e1, _)), Some((PRes::At(l), e2)), Some((PRes::At(l2), _))) =
            (callee_of(m, func), eval_ops(m, f, args@, args@.len()), eval_place(f, destination), eval_place(n, destination)) {
            if j < m.insts@.len() && eval_ops(m, n, args@, args@.len()) is Some {
                let key = m.insts@[j as int].key@;
                let ws = rsq(sub(sg, f), vs);
                let (a, c) = if is_leaf(m, cpol(pol), key, g) {
                    let dty = place_ty(m, b, destination);
                    lemma_leaf(m, cpol(pol), key, g, dty, vs, bs, sg, f, n);
                    (leaf_call(m, cpol(pol), key, g, dty, vs, f), nocost(leaf_call(m, cpol(pol), key, g, dty, ws, n)))
                } else if let Some(cb) = inst_body(m, j) {
                    lemma_lk_body(m, pol, j, cb, bs, sg, f, n, vs, fuel);
                    (okv(body_call(m, cpol(pol), j, cb, vs, f, fuel)), nbody(bare(), m, pol, j, cb, ws, n, fuel))
                } else { (None, None) };
                if let (Some((v, f2, e3, _)), Some((_, n2, _))) = (a, c) {
                    lemma_put(bs, sg, f2, n2, l, l2, v);
                }
            }
        }
    }
}

/// The glue's run on a `&mut` of the place.
proof fn lemma_lk_glue(m: MirCrate, pol: Policy, j: nat, gb: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, l: Loc, l2: Loc, fuel: nat)
    requires linked(bs, sg, f, n), inst_body(m, j) == Some(gb), mv(sub(sg, f), l) == Val::Mut(l2), call_sol(m, cpol(pol), j, gb, seq![Val::Mut(l)], f, fuel),
    ensures crel(bs, sg, f, okv(body_call(m, cpol(pol), j, gb, seq![Val::Mut(l)], f, fuel)), nbody(bare(), m, pol, j, gb, seq![Val::Mut(l2)], n, fuel)),
    decreases fuel, 1nat,
{
    lemma_lk_body(m, pol, j, gb, bs, sg, f, n, seq![Val::Mut(l)], fuel);
    assert(rsq(sub(sg, f), seq![Val::Mut(l)]) =~= seq![Val::Mut(l2)]);
}

proof fn lemma_lk_drop(m: MirCrate, pol: Policy, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, place: Place, tb: nat, fuel: nat)
    requires linked(bs, sg, f, n), place.local < f.locals.len(),
        place_ty(m, b, place) matches Some(ty) ==> (eval_place(f, place) matches Some((PRes::At(l), _)) ==> (drop_row(m, ty) matches Some(d) ==>
            d.empty || vec_int(m, ty) || (glue_of(m, d.glue) matches Some((j, gb)) ==> call_sol(m, cpol(pol), j, gb, seq![Val::Mut(l)], f, fuel)))),
    ensures trel(bs, sg, f.locals.len(), drop_step(m, cpol(pol), b, place, tb, f, fuel), ndrop(bare(), m, pol, b, place, tb, n, fuel)),
    decreases fuel, 2nat,
{
    lemma_place(bs, sg, f, n, place);
    if let (Some(ty), Some((PRes::At(l), e)), Some((PRes::At(l2), _))) = (place_ty(m, b, place), eval_place(f, place), eval_place(n, place)) {
        if let Some(d) = drop_row(m, ty) { if !(d.empty || vec_int(m, ty)) { if let Some((j, gb)) = glue_of(m, d.glue) {
            lemma_lk_glue(m, pol, j, gb, bs, sg, f, n, l, l2, fuel);
        } } }
    }
}

proof fn lemma_lk_term(m: MirCrate, pol: Policy, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, t: TerminatorKind, fuel: nat)
    requires linked(bs, sg, f, n), nterm_ok(m, cpol(pol), b, t), term_sol(m, cpol(pol), b, t, f, fuel), f.locals.len() == b.locals@.len(),
    ensures trel(bs, sg, f.locals.len(), step_term(m, cpol(pol), b, t, f, fuel), nterm(bare(), m, pol, b, t, n, fuel)),
    decreases fuel, 3nat,
{
    match t {
        TerminatorKind::SwitchInt { discr, .. } => lemma_op(m, bs, sg, f, n, discr),
        TerminatorKind::Assert { cond, .. } => lemma_op(m, bs, sg, f, n, cond),
        TerminatorKind::Drop { place, target, .. } => lemma_lk_drop(m, pol, b, bs, sg, f, n, place, target as nat, fuel),
        TerminatorKind::Call { .. } => lemma_lk_call(m, pol, b, bs, sg, f, n, t, fuel),
        _ => {},
    }
}

proof fn lemma_lk_block(m: MirCrate, pol: Policy, b: Body, bb: nat, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, fuel: nat)
    requires linked(bs, sg, f, n), block_sol(m, cpol(pol), b, bb, f, fuel), f.locals.len() == b.locals@.len(),
    ensures rrel(bs, sg, f.locals.len(), run_block(m, cpol(pol), b, bb, f, fuel), nblock(bare(), m, pol, b, bb, n, fuel)),
    decreases fuel, 4nat,
{
    if run_block(m, cpol(pol), b, bb, f, fuel) is Done && nblock(bare(), m, pol, b, bb, n, fuel) is Some {
        let blk = b.blocks@[bb as int];
        let ss = blk.statements@;
        lemma_stmts(m, b, bs, sg, f, n, ss, ss.len());
        let (f1, n1) = (exec_stmts(m, b, f, ss, ss.len())->Some_0.0, nstmts(m, b, n, ss, ss.len())->Some_0.0);
        lemma_lk_term(m, pol, b, bs, sg, f1, n1, blk.terminator.kind, fuel);
        if let (Step::Jump(t, f2, _, _), Some((_, n2, _))) = (step_term(m, cpol(pol), b, blk.terminator.kind, f1, fuel), nterm(bare(), m, pol, b, blk.terminator.kind, n1, fuel)) {
            lemma_lk_block(m, pol, b, t, bs, sg, f2, n2, (fuel - 1) as nat);
        }
    }
}

/// **The link**: from linked frames, completed runs of one fn end in linked frames with one trace.
proof fn lemma_lk_run(m: MirCrate, pol: Policy, i: nat, b: Body, bs: Seq<Val>, sg: Seq<Option<Loc>>, f: Frame, n: Frame, fuel: nat)
    requires linked(bs, sg, f, n), run_sol(m, cpol(pol), i, f, fuel), inst_body(m, i) == Some(b), f.locals.len() == b.locals@.len(),
    ensures rrel(bs, sg, f.locals.len(), mir_run(m, cpol(pol), i, f, fuel), nrun(bare(), m, pol, i, n, fuel)),
    decreases fuel, 5nat,
{
    lemma_lk_block(m, pol, b, 0, bs, sg, f, n, fuel);
}

/// **What an attacker sees of `sem`'s runs**: two completed `mir_run`s of a certified labelling, from frames whose linked ones agree,
/// show the same, unless the traces with the releases first differ at one. Premises beside the certificate: `run_sol`, and that the
/// linked runs complete too, i.e. have a meaning in `nrun` (its undefined runs are `sem`'s dead borrows).
pub proof fn theorem_leak_sem(m: MirCrate, pol: Policy, rel: Rel, ct: Cert, c: int, g: Sg, a1: Frame, a2: Frame, f1: Frame, f2: Frame,
    bs1: Seq<Val>, bs2: Seq<Val>, sg1: Seq<Option<Loc>>, sg2: Seq<Option<Loc>>, u: nat, v: nat)
    requires
        cert_ok(m, cpol(pol), rel, ct), 0 <= c < ct.insts@.len(), g.locals == ct.insts@[c].lab@, agree(ct.t@, g, f1, f2),
        linked(bs1, sg1, a1, f1), linked(bs2, sg2, a2, f2),
        inst_body(m, ct.insts@[c].f as nat) matches Some(b) && a1.locals.len() == b.locals@.len() && a2.locals.len() == b.locals@.len(),
        run_sol(m, cpol(pol), ct.insts@[c].f as nat, a1, u), run_sol(m, cpol(pol), ct.insts@[c].f as nat, a2, v),
        mir_run(m, cpol(pol), ct.insts@[c].f as nat, a1, u) is Done, mir_run(m, cpol(pol), ct.insts@[c].f as nat, a2, v) is Done,
        nrun(bare(), m, pol, ct.insts@[c].f as nat, f1, u) is Some, nrun(bare(), m, pol, ct.insts@[c].f as nat, f2, v) is Some,
    ensures ({
        let i = ct.insts@[c].f as nat;
        leak(mir_run(m, cpol(pol), i, a1, u)->Done_1) == leak(mir_run(m, cpol(pol), i, a2, v)->Done_1)
            || (nrun(rel, m, pol, i, f1, u) matches Some((_, e1)) && nrun(rel, m, pol, i, f2, v) matches Some((_, e2)) && diverge(e1, e2))
    }),
{
    let i = ct.insts@[c].f as nat;
    let b = inst_body(m, i)->Some_0;
    lemma_lk_run(m, pol, i, b, bs1, sg1, a1, f1, u);
    lemma_lk_run(m, pol, i, b, bs2, sg2, a2, f2, v);
    crate::taint_er::theorem_leak(m, pol, rel, ct, c, g, f1, f2, u, v);
}

} // verus!
