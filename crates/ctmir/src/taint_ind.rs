//! The proof of the secret-reach check's theorem (`taint_ni::taint_ni`): `theorem_ni`, by induction on the fuel of the first run.
//! Each lemma takes two frames that agree and one rule, and gives equal events and frames, or values, that agree again.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::sem_subset::lemma_find;
#[cfg(verus_keep_ghost)]
use crate::taint_lb::*;
#[cfg(verus_keep_ghost)]
use crate::taint_lp::{lemma_const_mf, lemma_dec_mf, lemma_ul_val_mf};
#[cfg(verus_keep_ghost)]
use crate::taint_ni::*;
#[cfg(verus_keep_ghost)]
use crate::taint_nr::*;
#[cfg(verus_keep_ghost)]
use crate::ub::*;
#[cfg(verus_keep_ghost)]
use ctcore::ct::{diverge, dv_at};
#[cfg(verus_keep_ghost)]
use ctcore::ni::{dv_append, dv_prefix};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{mark_ev, read_at, write_at, Event, Frame, Loc, Root, Val, PE};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ cells

/// A labelled location, not dead, read in both frames.
proof fn lemma_cell(t: Lt, g: Sg, f1: Frame, f2: Frame, l: Loc, p: u32)
    requires lt_wf(t), agree(t, g, f1, f2), root_in(g, l.root), pok(t, root_lb(g, l.root), l.path), lpath(t, root_lb(g, l.root), l.path) == p, !dead(f1, Val::Mut(l)),
    ensures load(f1, l) matches Some(x) && load(f2, l) matches Some(y) && la(t, p, x, y) && ptv(t, g, p, x),
{
    let (x, y) = (root_val(f1, l.root)->Some_0, root_val(f2, l.root)->Some_0);
    lemma_read(t, g, root_lb(g, l.root), x, y, l.path);
}

/// A labelled location, not dead, written in both.
proof fn lemma_store(t: Lt, g: Sg, f1: Frame, f2: Frame, l: Loc, p: u32, u: Val, w: Val)
    requires lt_wf(t), agree(t, g, f1, f2), loc_lb(t, g, l, p), !dead(f1, Val::Mut(l)), la(t, p, u, w), ptv(t, g, p, u),
    ensures store(f1, l, u) matches Some(h1) && store(f2, l, w) matches Some(h2) && agree(t, g, h1, h2),
{
    let (x, y) = (root_val(f1, l.root)->Some_0, root_val(f2, l.root)->Some_0);
    lemma_write(t, g, root_lb(g, l.root), x, y, l.path, u, w);
}

// ------------------------------------------------------------------ places

/// What the two runs hold after `n` projections: one location of label `a`, or two snapshots that agree under it.
spec fn pr_ok(t: Lt, g: Sg, f1: Frame, a: u32, whole: bool, q1: PRes, q2: PRes) -> bool {
    match (q1, q2) {
        (PRes::At(l), PRes::At(k)) => l == k && root_in(g, l.root) && pok(t, root_lb(g, l.root), l.path) && lpath(t, root_lb(g, l.root), l.path) == a
            && !dead(f1, Val::Mut(l)) && (whole ==> pend(l.path)),
        (PRes::Snap(x), PRes::Snap(y)) => la(t, a, x, y) && ptv(t, g, a, x),
        _ => false,
    }
}

proof fn lemma_pr_val(t: Lt, g: Sg, f1: Frame, f2: Frame, a: u32, w: bool, q1: PRes, q2: PRes)
    requires lt_wf(t), agree(t, g, f1, f2), pr_ok(t, g, f1, a, w, q1, q2),
    ensures pres_val(f1, q1) matches Some(x) && pres_val(f2, q2) matches Some(y) && la(t, a, x, y) && ptv(t, g, a, x),
{
    if let PRes::At(l) = q1 { lemma_cell(t, g, f1, f2, l, a); }
}

/// A part of a labelled place.
proof fn lemma_extend(t: Lt, g: Sg, f1: Frame, f2: Frame, a: u32, w: bool, q1: PRes, q2: PRes, e: PE)
    requires
        lt_wf(t), agree(t, g, f1, f2), pr_ok(t, g, f1, a, w, q1, q2), !(e is Field && is_enum(t, a)),
        e matches PE::Variant(k) ==> (pres_val(f1, q1) matches Some(Val::Adt(d, _)) ==> d == k),
    ensures pr_ok(t, g, f1, child(t, a, e), !(e is Variant), extend(q1, e), extend(q2, e)),
{
    lemma_pr_val(t, g, f1, f2, a, w, q1, q2);
    match (q1, q2) {
        (PRes::At(l), _) => {
            lemma_path_push(t, root_lb(g, l.root), l.path, e);
            lemma_live_push(root_val(f1, l.root)->Some_0, l.path, e);
        },
        (PRes::Snap(x), PRes::Snap(y)) => lemma_get(t, g, a, x, y, e),
        _ => {},
    }
}

/// One projection.
proof fn lemma_proj(t: Lt, g: Sg, f1: Frame, f2: Frame, a: u32, w: bool, q1: PRes, q2: PRes, e: ProjectionElem)
    requires
        lt_wf(t), agree(t, g, f1, f2), pr_ok(t, g, f1, a, w, q1, q2), proj_step(f1, q1, e) is Some, proj_step(f2, q2, e) is Some, !proj_ub(f1, q1, e),
        e is Deref ==> (pres_val(f1, q1) matches Some(x) ==> !dead(f1, x)),
        e is Field ==> !is_enum(t, a), e matches ProjectionElem::Index(x) ==> x < g.locals.len() && !is_sec(t, g.locals[x as int]),
    ensures
        pr_ok(t, g, f1, proj_lb(t, a, e), !(e is Downcast), proj_step(f1, q1, e)->Some_0.0, proj_step(f2, q2, e)->Some_0.0),
        proj_step(f1, q1, e)->Some_0.1 == proj_step(f2, q2, e)->Some_0.1,
{
    lemma_pr_val(t, g, f1, f2, a, w, q1, q2);
    match e {
        ProjectionElem::Field(i, _) => lemma_extend(t, g, f1, f2, a, w, q1, q2, PE::Field(i as nat)),
        ProjectionElem::Downcast(k) => lemma_extend(t, g, f1, f2, a, w, q1, q2, PE::Variant(k as nat)),
        ProjectionElem::Index(x) => {
            assert(la(t, g.locals[x as int], f1.locals[x as int], f2.locals[x as int]));
            lemma_extend(t, g, f1, f2, a, w, q1, q2, PE::Index(f1.locals[x as int]->Int_0 as nat));
        },
        ProjectionElem::ConstantIndex { offset, from_end, .. } => {
            let n = pres_val(f1, q1)->Some_0->Arr_0.len();
            lemma_extend(t, g, f1, f2, a, w, q1, q2, PE::Index(if from_end { (n - offset) as nat } else { offset as nat }));
        },
        _ => {},
    }
}

spec fn is_down(ps: Seq<ProjectionElem>, n: nat) -> bool { 0 < n <= ps.len() && ps[n - 1] is Downcast }

proof fn lemma_projs(t: Lt, g: Sg, f1: Frame, f2: Frame, p: Place, n: nat)
    requires
        lt_wf(t), agree(t, g, f1, f2), place_lok(t, g.locals, p), !place_ub(f1, p), !place_dead(f1, p), n <= p.projection@.len(),
        places(f1, place_base(p), p.projection@, n) is Some, places(f2, place_base(p), p.projection@, n) is Some,
    ensures ({
        let (r1, r2) = (places(f1, place_base(p), p.projection@, n)->Some_0, places(f2, place_base(p), p.projection@, n)->Some_0);
        r1.1 == r2.1 && pr_ok(t, g, f1, projs_lb(t, lat(g.locals, p.local as nat), p.projection@, n), !is_down(p.projection@, n), r1.0, r2.0)
    }),
    decreases n,
{
    let ps = p.projection@;
    if n == 0 {
        assert(f1.locals[p.local as int] == f1.locals[p.local as int]);
    } else {
        let k = (n - 1) as nat;
        lemma_projs(t, g, f1, f2, p, k);
        let (r1, r2) = (places(f1, place_base(p), ps, k)->Some_0, places(f2, place_base(p), ps, k)->Some_0);
        let _ = ps[k as int];
        lemma_proj(t, g, f1, f2, projs_lb(t, lat(g.locals, p.local as nat), ps, k), !is_down(ps, k), r1.0, r2.0, ps[k as int]);
    }
}

proof fn lemma_place(t: Lt, g: Sg, f1: Frame, f2: Frame, p: Place)
    requires lt_wf(t), agree(t, g, f1, f2), place_lok(t, g.locals, p), !place_ub(f1, p), !place_dead(f1, p), eval_place(f1, p) is Some, eval_place(f2, p) is Some,
    ensures
        eval_place(f1, p)->Some_0.1 == eval_place(f2, p)->Some_0.1,
        pr_ok(t, g, f1, place_lb(t, g.locals, p), dest_lok(t, g.locals, p), eval_place(f1, p)->Some_0.0, eval_place(f2, p)->Some_0.0),
{
    lemma_projs(t, g, f1, f2, p, p.projection@.len());
}

proof fn lemma_read_place(t: Lt, g: Sg, f1: Frame, f2: Frame, p: Place)
    requires lt_wf(t), agree(t, g, f1, f2), place_lok(t, g.locals, p), !place_ub(f1, p), !place_dead(f1, p), read_place(f1, p) is Some, read_place(f2, p) is Some,
    ensures ({
        let (r1, r2) = (read_place(f1, p)->Some_0, read_place(f2, p)->Some_0);
        r1.1 == r2.1 && la(t, place_lb(t, g.locals, p), r1.0, r2.0) && ptv(t, g, place_lb(t, g.locals, p), r1.0)
    }),
{
    lemma_place(t, g, f1, f2, p);
    lemma_pr_val(t, g, f1, f2, place_lb(t, g.locals, p), dest_lok(t, g.locals, p), eval_place(f1, p)->Some_0.0, eval_place(f2, p)->Some_0.0);
}

// ------------------------------------------------------------------ operands

/// Two values that agree under `a`, with one trace.
spec fn vok(t: Lt, g: Sg, a: u32, r1: Option<(Val, Seq<Event>, nat)>, r2: Option<(Val, Seq<Event>, nat)>) -> bool {
    r1 is Some && r2 is Some ==> r1->Some_0.1 == r2->Some_0.1 && la(t, a, r1->Some_0.0, r2->Some_0.0) && ptv(t, g, a, r1->Some_0.0)
}

proof fn lemma_op(m: MirCrate, t: Lt, g: Sg, f1: Frame, f2: Frame, x: Operand)
    requires lt_wf(t), agree(t, g, f1, f2), op_lok(t, g.locals, x), !op_ub(f1, x), !op_dead(f1, x),
    ensures
        vok(t, g, op_lb(t, g.locals, x), eval_op(m, f1, x), eval_op(m, f2, x)),
        eval_op(m, f1, x) matches Some((v, _, _)) ==> !dead(f1, v),
{
    match x {
        Operand::Copy(p) => if read_place(f1, p) is Some && read_place(f2, p) is Some { lemma_read_place(t, g, f1, f2, p); },
        Operand::Move(p) => if read_place(f1, p) is Some && read_place(f2, p) is Some { lemma_read_place(t, g, f1, f2, p); },
        Operand::Constant(c) => if let Some((v, _)) = const_val(m, c) {
            lemma_const_mf(m, c);
            lemma_la_refl(t, 0, v);
            lemma_ptv_free(t, g, 0, v);
        },
        _ => {},
    }
}

/// The operand's value under the label it is copied to.
proof fn lemma_op_to(m: MirCrate, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, x: Operand, a: u32)
    requires cp_closed(t, s), agree(t, g, f1, f2), op_lok(t, g.locals, x), !op_ub(f1, x), !op_dead(f1, x), cp(t, s, op_lb(t, g.locals, x), a),
    ensures vok(t, g, a, eval_op(m, f1, x), eval_op(m, f2, x)),
{
    lemma_op(m, t, g, f1, f2, x);
    if let (Some((v, _, _)), Some((w, _, _))) = (eval_op(m, f1, x), eval_op(m, f2, x)) {
        lemma_cp_la(t, s, op_lb(t, g.locals, x), a, v, w);
        lemma_cp_ptv(t, s, g, op_lb(t, g.locals, x), a, v);
    }
}

proof fn lemma_ops(m: MirCrate, t: Lt, g: Sg, f1: Frame, f2: Frame, xs: Seq<Operand>, n: nat)
    requires lt_wf(t), agree(t, g, f1, f2), ops_lok(t, g.locals, xs), !ops_ub(f1, xs), !ops_dead(f1, xs), n <= xs.len(), eval_ops(m, f1, xs, n) is Some, eval_ops(m, f2, xs, n) is Some,
    ensures ({
        let (r1, r2) = (eval_ops(m, f1, xs, n)->Some_0, eval_ops(m, f2, xs, n)->Some_0);
        &&& r1.1 == r2.1 && r1.0.len() == n && r2.0.len() == n
        &&& forall|k: int| 0 <= k < n ==> la(t, op_lb(t, g.locals, xs[k]), #[trigger] r1.0[k], r2.0[k]) && ptv(t, g, op_lb(t, g.locals, xs[k]), r1.0[k]) && !dead(f1, r1.0[k])
    }),
    decreases n,
{
    if n > 0 {
        lemma_ops(m, t, g, f1, f2, xs, (n - 1) as nat);
        let _ = xs[n - 1];
        lemma_op(m, t, g, f1, f2, xs[n - 1]);
    }
}

// ------------------------------------------------------------------ rvalues

/// Where an aggregate's operand `k` goes.
spec fn agg_to(t: Lt, ak: AggregateKind, a: u32, k: int) -> u32 {
    match ak { AggregateKind::Array(_) => el(t, a), AggregateKind::Adt(_, var, _, _, _) => fl(t, a, var as nat, k as nat), _ => fl(t, a, 0, k as nat) }
}

proof fn lemma_agg(m: MirCrate, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, ak: AggregateKind, ops: Seq<Operand>, rv: Rvalue, a: u32)
    requires cp_closed(t, s), agree(t, g, f1, f2), rv matches Rvalue::Aggregate(k, xs) && k == ak && xs@ == ops, rv_lb(t, s, g.locals, rv, a), !ops_ub(f1, ops), !ops_dead(f1, ops),
    ensures vok(t, g, a, rv_agg(m, f1, ak, ops), rv_agg(m, f2, ak, ops)),
{
    if rv_agg(m, f1, ak, ops) is Some && rv_agg(m, f2, ak, ops) is Some {
        lemma_ops(m, t, g, f1, f2, ops, ops.len());
        let (vs, ws) = (eval_ops(m, f1, ops, ops.len())->Some_0.0, eval_ops(m, f2, ops, ops.len())->Some_0.0);
        assert forall|k: int| 0 <= k < vs.len() implies la(t, agg_to(t, ak, a, k), #[trigger] vs[k], ws[k]) && ptv(t, g, agg_to(t, ak, a, k), vs[k]) by {
            let _ = ops[k];
            lemma_cp_la(t, s, op_lb(t, g.locals, ops[k]), agg_to(t, ak, a, k), vs[k], ws[k]);
            lemma_cp_ptv(t, s, g, op_lb(t, g.locals, ops[k]), agg_to(t, ak, a, k), vs[k]);
        }
        let (r1, r2) = (rv_agg(m, f1, ak, ops)->Some_0.0, rv_agg(m, f2, ak, ops)->Some_0.0);
        match ak {
            AggregateKind::Array(_) => { assert(la(t, a, Val::Arr(vs), Val::Arr(ws)) && ptv(t, g, a, Val::Arr(vs))); },
            AggregateKind::Tuple => { assert(la(t, a, Val::Tup(vs), Val::Tup(ws)) && ptv(t, g, a, Val::Tup(vs))); },
            AggregateKind::Adt(_, var, _, _, _) => { assert(la(t, a, Val::Adt(var as nat, vs), Val::Adt(var as nat, ws)) && ptv(t, g, a, Val::Adt(var as nat, vs))); },
            _ => {},
        }
    }
}

/// The two pairs of integers an operation takes are equal where its result is no secret.
proof fn lemma_ints(m: MirCrate, t: Lt, g: Sg, f1: Frame, f2: Frame, x: Operand)
    requires lt_wf(t), agree(t, g, f1, f2), op_lok(t, g.locals, x), !op_ub(f1, x), !op_dead(f1, x),
    ensures (eval_op(m, f1, x) matches Some((Val::Int(a), e, _)) && eval_op(m, f2, x) matches Some((Val::Int(c), h, _)) && true) ==>
        eval_op(m, f1, x)->Some_0.1 == eval_op(m, f2, x)->Some_0.1 && (!is_sec(t, op_lb(t, g.locals, x)) ==> eval_op(m, f1, x)->Some_0.0 == eval_op(m, f2, x)->Some_0.0),
{
    lemma_op(m, t, g, f1, f2, x);
}

proof fn lemma_len(m: MirCrate, b: Body, t: Lt, g: Sg, f1: Frame, f2: Frame, x: Operand, a: u32)
    requires lt_wf(t), agree(t, g, f1, f2), op_lok(t, g.locals, x), !op_ub(f1, x), !op_dead(f1, x),
    ensures vok(t, g, a, rv_un(m, b, f1, UnOp::PtrMetadata, x), rv_un(m, b, f2, UnOp::PtrMetadata, x)),
{
    lemma_op(m, t, g, f1, f2, x);
    if let (Some((v, _, _)), Some((w, _, _))) = (eval_op(m, f1, x), eval_op(m, f2, x)) {
        if let Val::Mut(l) = v { lemma_cell(t, g, f1, f2, l, dl(t, op_lb(t, g.locals, x))); }
        if let (Val::Shr(p), Val::Shr(q)) = (v, w) { assert(la(t, dl(t, op_lb(t, g.locals, x)), *p, *q)); }
    }
}

proof fn lemma_ref(t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, bk: BorrowKind, p: Place, a: u32)
    requires
        cp_closed(t, s), agree(t, g, f1, f2), !place_ub(f1, p), !place_dead(f1, p),
        match bk { BorrowKind::Mut { .. } => dest_lok(t, g.locals, p) && nd(t, a) == Ln::Mut(place_lb(t, g.locals, p)), _ => place_lok(t, g.locals, p) && cp(t, s, place_lb(t, g.locals, p), dl(t, a)) },
    ensures vok(t, g, a, rv_ref(f1, bk, p), rv_ref(f2, bk, p)),
{
    if rv_ref(f1, bk, p) is Some && rv_ref(f2, bk, p) is Some {
        lemma_place(t, g, f1, f2, p);
        if bk is Shared {
            lemma_read_place(t, g, f1, f2, p);
            let (v, w) = (read_place(f1, p)->Some_0.0, read_place(f2, p)->Some_0.0);
            lemma_cp_la(t, s, place_lb(t, g.locals, p), dl(t, a), v, w);
            lemma_cp_ptv(t, s, g, place_lb(t, g.locals, p), dl(t, a), v);
        }
    }
}

proof fn lemma_bin(m: MirCrate, b: Body, t: Lt, g: Sg, f1: Frame, f2: Frame, op: BinOp, x: Operand, y: Operand, a: u32)
    requires
        lt_wf(t), agree(t, g, f1, f2), bin_lb(t, g.locals, op, x, y, a), !op_ub(f1, x), !op_dead(f1, x), !op_ub(f1, y), !op_dead(f1, y),
    ensures vok(t, g, a, rv_bin(m, b, f1, op, x, y), rv_bin(m, b, f2, op, x, y)),
{
    lemma_ints(m, t, g, f1, f2, x);
    lemma_ints(m, t, g, f1, f2, y);
    if rv_bin(m, b, f1, op, x, y) is Some && rv_bin(m, b, f2, op, x, y) is Some {
        let (u, v) = (eval_op(m, f1, x)->Some_0.0->Int_0, eval_op(m, f1, y)->Some_0.0->Int_0);
        let (p, q) = (eval_op(m, f2, x)->Some_0.0->Int_0, eval_op(m, f2, y)->Some_0.0->Int_0);
        assert(bin_ev(op, u, v) == bin_ev(op, p, q));
    }
}

proof fn lemma_checked(m: MirCrate, b: Body, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, op: BinOp, x: Operand, y: Operand, a: u32)
    requires
        cp_closed(t, s), agree(t, g, f1, f2), op_lok(t, g.locals, x), op_lok(t, g.locals, y), join_ok(t, g.locals, x, y, fl(t, a, 0, 0)), join_ok(t, g.locals, x, y, fl(t, a, 0, 1)),
        !op_ub(f1, x), !op_dead(f1, x), !op_ub(f1, y), !op_dead(f1, y),
    ensures vok(t, g, a, rv_checked(m, b, f1, op, x, y), rv_checked(m, b, f2, op, x, y)),
{
    lemma_ints(m, t, g, f1, f2, x);
    lemma_ints(m, t, g, f1, f2, y);
    if rv_checked(m, b, f1, op, x, y) is Some && rv_checked(m, b, f2, op, x, y) is Some {
        let (v, w) = (rv_checked(m, b, f1, op, x, y)->Some_0.0, rv_checked(m, b, f2, op, x, y)->Some_0.0);
        let (vs, ws) = (v->Tup_0, w->Tup_0);
        assert(vs.len() == 2 && ws.len() == 2);
        assert(la(t, fl(t, a, 0, 0), vs[0], ws[0]) && la(t, fl(t, a, 0, 1), vs[1], ws[1]));
        assert forall|k: int| 0 <= k < 2 implies la(t, fl(t, a, 0, k as nat), #[trigger] vs[k], ws[k]) && ptv(t, g, fl(t, a, 0, k as nat), vs[k]) by {
            if k == 0 {} else { assert(k == 1); }
        }
        assert(la(t, a, Val::Tup(vs), Val::Tup(ws)) && ptv(t, g, a, Val::Tup(vs)));
    }
}

proof fn lemma_un(m: MirCrate, b: Body, t: Lt, g: Sg, f1: Frame, f2: Frame, op: UnOp, x: Operand, a: u32)
    requires lt_wf(t), agree(t, g, f1, f2), op_lok(t, g.locals, x), op is PtrMetadata || join_ok(t, g.locals, x, x, a), !op_ub(f1, x), !op_dead(f1, x),
    ensures vok(t, g, a, rv_un(m, b, f1, op, x), rv_un(m, b, f2, op, x)),
{
    if op is PtrMetadata { lemma_len(m, b, t, g, f1, f2, x, a); } else { lemma_ints(m, t, g, f1, f2, x); }
}

proof fn lemma_cast(m: MirCrate, b: Body, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, ck: CastKind, x: Operand, to: Ty, a: u32)
    requires cp_closed(t, s), agree(t, g, f1, f2), op_lok(t, g.locals, x), !op_ub(f1, x), !op_dead(f1, x),
        match ck { CastKind::IntToInt => join_ok(t, g.locals, x, x, a), CastKind::Transmute => true, _ => cp(t, s, op_lb(t, g.locals, x), a) },
    ensures vok(t, g, a, rv_cast(m, b, f1, ck, x, to), rv_cast(m, b, f2, ck, x, to)),
{
    match ck {
        CastKind::IntToInt => lemma_ints(m, t, g, f1, f2, x),
        CastKind::Transmute => {},
        _ => lemma_op_to(m, t, s, g, f1, f2, x, a),
    }
}

proof fn lemma_repeat(m: MirCrate, b: Body, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, x: Operand, c: TyConst, a: u32)
    requires cp_closed(t, s), agree(t, g, f1, f2), op_lok(t, g.locals, x), !op_ub(f1, x), !op_dead(f1, x), cp(t, s, op_lb(t, g.locals, x), el(t, a)),
    ensures vok(t, g, a, eval_rv(m, b, f1, Rvalue::Repeat(x, c)), eval_rv(m, b, f2, Rvalue::Repeat(x, c))),
{
    lemma_op_to(m, t, s, g, f1, f2, x, el(t, a));
}

/// The length or the variant of a place, or a copy of it.
proof fn lemma_of_place(m: MirCrate, b: Body, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, rv: Rvalue, p: Place, a: u32)
    requires
        cp_closed(t, s), agree(t, g, f1, f2), rv_lb(t, s, g.locals, rv, a), !place_ub(f1, p), !place_dead(f1, p),
        rv == Rvalue::Len(p) || rv == Rvalue::Discriminant(p) || rv == Rvalue::CopyForDeref(p),
    ensures vok(t, g, a, eval_rv(m, b, f1, rv), eval_rv(m, b, f2, rv)),
{
    if read_place(f1, p) is Some && read_place(f2, p) is Some {
        lemma_read_place(t, g, f1, f2, p);
        let (v, w) = (read_place(f1, p)->Some_0.0, read_place(f2, p)->Some_0.0);
        if rv is CopyForDeref {
            lemma_cp_la(t, s, place_lb(t, g.locals, p), a, v, w);
            lemma_cp_ptv(t, s, g, place_lb(t, g.locals, p), a, v);
        }
    }
}

/// An rvalue the rules let be stored at label `a`.
proof fn lemma_rv(m: MirCrate, b: Body, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, rv: Rvalue, a: u32)
    requires cp_closed(t, s), agree(t, g, f1, f2), rv_lb(t, s, g.locals, rv, a), !rv_ub(m, b, f1, rv), !rv_dead(f1, rv),
    ensures vok(t, g, a, eval_rv(m, b, f1, rv), eval_rv(m, b, f2, rv)),
{
    hide(vok); hide(rv_un); hide(rv_cast); hide(rv_bin); hide(rv_checked); hide(rv_agg); hide(rv_ref); hide(rv_discr);
    match rv {
        Rvalue::Use(x, _) => lemma_op_to(m, t, s, g, f1, f2, x, a),
        Rvalue::BinaryOp(op, x, y) => lemma_bin(m, b, t, g, f1, f2, op, x, y, a),
        Rvalue::CheckedBinaryOp(op, x, y) => lemma_checked(m, b, t, s, g, f1, f2, op, x, y, a),
        Rvalue::UnaryOp(op, x) => lemma_un(m, b, t, g, f1, f2, op, x, a),
        Rvalue::Cast(ck, x, to) => lemma_cast(m, b, t, s, g, f1, f2, ck, x, to, a),
        Rvalue::Aggregate(ak, xs) => lemma_agg(m, t, s, g, f1, f2, ak, xs@, rv, a),
        Rvalue::Repeat(x, c) => lemma_repeat(m, b, t, s, g, f1, f2, x, c, a),
        Rvalue::Ref(_, bk, p) => lemma_ref(t, s, g, f1, f2, bk, p, a),
        Rvalue::Len(p) => lemma_of_place(m, b, t, s, g, f1, f2, rv, p, a),
        Rvalue::Discriminant(p) => lemma_of_place(m, b, t, s, g, f1, f2, rv, p, a),
        Rvalue::CopyForDeref(p) => lemma_of_place(m, b, t, s, g, f1, f2, rv, p, a),
        _ => {},
    }
}

// ------------------------------------------------------------------ statements

/// Two frames that agree, with one trace.
spec fn fok(t: Lt, g: Sg, r1: Option<(Frame, Seq<Event>)>, r2: Option<(Frame, Seq<Event>)>) -> bool {
    r1 is Some && r2 is Some ==> r1->Some_0.1 == r2->Some_0.1 && agree(t, g, r1->Some_0.0, r2->Some_0.0)
}

/// The assignment of two agreeing values.
proof fn lemma_assign(t: Lt, g: Sg, f1: Frame, f2: Frame, p: Place, v: Val, w: Val)
    requires
        lt_wf(t), agree(t, g, f1, f2), dest_lok(t, g.locals, p), !place_ub(f1, p), !place_dead(f1, p), eval_place(f1, p) is Some, eval_place(f2, p) is Some,
        la(t, place_lb(t, g.locals, p), v, w), ptv(t, g, place_lb(t, g.locals, p), v),
    ensures
        eval_place(f1, p)->Some_0.1 == eval_place(f2, p)->Some_0.1,
        eval_place(f1, p)->Some_0.0 matches PRes::At(l) ==> (eval_place(f2, p)->Some_0.0 matches PRes::At(k) && l == k
            && (store(f1, l, v) matches Some(h1) && store(f2, l, w) matches Some(h2) && agree(t, g, h1, h2))),
{
    lemma_place(t, g, f1, f2, p);
    if let PRes::At(l) = eval_place(f1, p)->Some_0.0 { lemma_store(t, g, f1, f2, l, place_lb(t, g.locals, p), v, w); }
}

proof fn lemma_pun(m: MirCrate, b: Body, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, st: Statement)
    requires cp_closed(t, s), agree(t, g, f1, f2), stmt_lb(t, s, g.locals, st), pun_of(m, b, st) is Some, !stmt_ub(m, b, f1, st), !stmt_dead(f1, st),
    ensures fok(t, g, nexec(m, b, f1, st), nexec(m, b, f2, st)),
{
    let (p, x, to) = pun_of(m, b, st)->Some_0;
    if nexec(m, b, f1, st) is Some && nexec(m, b, f2, st) is Some {
        lemma_ints(m, t, g, f1, f2, x);
        let n = eval_op(m, f1, x)->Some_0.0->Int_0;
        let w = ibytes(int_ty(m, op_ty(m, b, x)->Some_0)->Some_0);
        let v = pun_val(m, n, w, to)->Some_0;
        lemma_dec_mf(m, to, choose|a: Allocation| int_bytes(a, n, w), 0, dfuel(m));
        lemma_la_refl(t, place_lb(t, g.locals, p), v);
        lemma_ptv_free(t, g, place_lb(t, g.locals, p), v);
        lemma_assign(t, g, f1, f2, p, v, v);
    }
}

proof fn lemma_set_discr(t: Lt, g: Sg, f1: Frame, f2: Frame, p: Place, k: nat)
    requires lt_wf(t), agree(t, g, f1, f2), dest_lok(t, g.locals, p), !is_enum(t, place_lb(t, g.locals, p)), !place_ub(f1, p), !place_dead(f1, p),
        read_place(f1, p) matches Some((Val::Adt(_, _), _)), read_place(f2, p) matches Some((Val::Adt(_, _), _)),
    ensures ({
        let a = place_lb(t, g.locals, p);
        let (v, w) = (Val::Adt(k, read_place(f1, p)->Some_0.0->Adt_1), Val::Adt(k, read_place(f2, p)->Some_0.0->Adt_1));
        la(t, a, v, w) && ptv(t, g, a, v)
    }),
{
    lemma_read_place(t, g, f1, f2, p);
    let a = place_lb(t, g.locals, p);
    assert forall|d: nat, e: nat, i: nat| #[trigger] fl(t, a, d, i) == #[trigger] fl(t, a, e, i) by {}
}

/// `lemma_stmt` for an assignment.
#[verifier::spinoff_prover]
proof fn lemma_stmt_assign(m: MirCrate, b: Body, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, st: Statement, p: Place, rv: Rvalue)
    requires cp_closed(t, s), agree(t, g, f1, f2), stmt_lb(t, s, g.locals, st), st.kind == StatementKind::Assign(p, rv), pun_of(m, b, st) is None,
    ensures fok(t, g, nstmt(m, b, f1, st), nstmt(m, b, f2, st)),
{
    if nstmt(m, b, f1, st) is Some && nstmt(m, b, f2, st) is Some {
        reveal(exec_stmt);
        lemma_rv(m, b, t, s, g, f1, f2, rv, place_lb(t, g.locals, p));
        lemma_assign(t, g, f1, f2, p, eval_rv(m, b, f1, rv)->Some_0.0, eval_rv(m, b, f2, rv)->Some_0.0);
    }
}

/// `lemma_stmt` for a discriminant.
#[verifier::spinoff_prover]
proof fn lemma_stmt_discr(m: MirCrate, b: Body, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, st: Statement)
    requires cp_closed(t, s), agree(t, g, f1, f2), stmt_lb(t, s, g.locals, st), st.kind is SetDiscriminant, pun_of(m, b, st) is None,
    ensures fok(t, g, nstmt(m, b, f1, st), nstmt(m, b, f2, st)),
{
    if nstmt(m, b, f1, st) is Some && nstmt(m, b, f2, st) is Some {
        reveal(exec_stmt);
        if let StatementKind::SetDiscriminant { place, variant_index } = st.kind {
            lemma_place(t, g, f1, f2, place);
            lemma_set_discr(t, g, f1, f2, place, variant_index as nat);
            lemma_assign(t, g, f1, f2, place, Val::Adt(variant_index as nat, read_place(f1, place)->Some_0.0->Adt_1), Val::Adt(variant_index as nat, read_place(f2, place)->Some_0.0->Adt_1));
        }
    }
}

/// `lemma_stmt` for the statements that write nothing.
#[verifier::spinoff_prover]
proof fn lemma_stmt_other(m: MirCrate, b: Body, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, st: Statement)
    requires cp_closed(t, s), stmt_lb(t, s, g.locals, st), agree(t, g, f1, f2), !(st.kind is Assign), !(st.kind is SetDiscriminant), pun_of(m, b, st) is None,
    ensures fok(t, g, nstmt(m, b, f1, st), nstmt(m, b, f2, st)),
{
    reveal(exec_stmt);
    if nstmt(m, b, f1, st) is Some && nstmt(m, b, f2, st) is Some {
        if let StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) = st.kind { lemma_op(m, t, g, f1, f2, x); }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_stmt(m: MirCrate, b: Body, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, st: Statement)
    requires cp_closed(t, s), agree(t, g, f1, f2), stmt_lb(t, s, g.locals, st),
    ensures fok(t, g, nstmt(m, b, f1, st), nstmt(m, b, f2, st)),
{
    if nstmt(m, b, f1, st) is Some && nstmt(m, b, f2, st) is Some {
        if pun_of(m, b, st) is Some { lemma_pun(m, b, t, s, g, f1, f2, st); } else { match st.kind {
            StatementKind::Assign(p, rv) => lemma_stmt_assign(m, b, t, s, g, f1, f2, st, p, rv),
            StatementKind::SetDiscriminant { .. } => lemma_stmt_discr(m, b, t, s, g, f1, f2, st),
            _ => lemma_stmt_other(m, b, t, s, g, f1, f2, st),
        } }
    }
}

proof fn lemma_stmts(m: MirCrate, b: Body, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, ss: Seq<Statement>, n: nat)
    requires cp_closed(t, s), agree(t, g, f1, f2), n <= ss.len(), forall|k: int| 0 <= k < ss.len() ==> stmt_lb(t, s, g.locals, #[trigger] ss[k]),
    ensures fok(t, g, nstmts(m, b, f1, ss, n), nstmts(m, b, f2, ss, n)),
    decreases n,
{
    if n > 0 && nstmts(m, b, f1, ss, n) is Some && nstmts(m, b, f2, ss, n) is Some {
        let k = (n - 1) as nat;
        lemma_stmts(m, b, t, s, g, f1, f2, ss, k);
        lemma_stmt(m, b, t, s, g, nstmts(m, b, f1, ss, k)->Some_0.0, nstmts(m, b, f2, ss, k)->Some_0.0, ss[k as int]);
    }
}

// ------------------------------------------------------------------ leaf calls

/// Arguments that agree under labels `xs`, none a dead `&mut`.
spec fn args_ag(t: Lt, g: Sg, f1: Frame, xs: Seq<u32>, vs: Seq<Val>, ws: Seq<Val>) -> bool {
    vs.len() == xs.len() && ws.len() == xs.len()
        && forall|k: int| 0 <= k < xs.len() ==> la(t, xs[k], #[trigger] vs[k], ws[k]) && ptv(t, g, xs[k], vs[k]) && !dead(f1, vs[k])
}

/// The two results of a call: values that agree under `a`, frames that agree, and one trace.
spec fn cok(t: Lt, g: Sg, a: u32, r1: Option<(Val, Frame, Seq<Event>, nat)>, r2: Option<(Val, Frame, Seq<Event>, nat)>) -> bool {
    r1 is Some && r2 is Some ==> r1->Some_0.2 == r2->Some_0.2 && agree(t, g, r1->Some_0.1, r2->Some_0.1) && la(t, a, r1->Some_0.0, r2->Some_0.0) && ptv(t, g, a, r1->Some_0.0)
}

/// The vector behind a `&mut` argument, in both runs.
proof fn lemma_mut_arr(t: Lt, g: Sg, f1: Frame, f2: Frame, a: u32, v: Val, w: Val)
    requires lt_wf(t), agree(t, g, f1, f2), la(t, a, v, w), ptv(t, g, a, v), !dead(f1, v), mut_arr(f1, v) is Some,
    ensures ({
        let (l, xs) = mut_arr(f1, v)->Some_0;
        mut_arr(f2, w) matches Some((k, ys)) && k == l && loc_lb(t, g, l, dl(t, a)) && v == Val::Mut(l) && la(t, dl(t, a), Val::Arr(xs), Val::Arr(ys)) && ptv(t, g, dl(t, a), Val::Arr(xs))
    }),
{
    lemma_cell(t, g, f1, f2, v->Mut_0, dl(t, a));
}

/// The elements behind a shared reference argument.
proof fn lemma_shr_arr(t: Lt, g: Sg, a: u32, v: Val, w: Val)
    requires la(t, a, v, w), ptv(t, g, a, v), shr_arr(v) is Some,
    ensures shr_arr(w) is Some, la(t, dl(t, a), Val::Arr(shr_arr(v)->Some_0), Val::Arr(shr_arr(w)->Some_0)), ptv(t, g, dl(t, a), Val::Arr(shr_arr(v)->Some_0)),
{
    if let (Val::Shr(p), Val::Shr(q)) = (v, w) { assert(la(t, dl(t, a), *p, *q)); }
}

/// The elements of two agreeing sequences, copied to label `e`.
proof fn lemma_elems(t: Lt, s: Sr, g: Sg, a: u32, e: u32, xs: Seq<Val>, ys: Seq<Val>)
    requires cp_closed(t, s), la(t, a, Val::Arr(xs), Val::Arr(ys)), ptv(t, g, a, Val::Arr(xs)), cp(t, s, el(t, a), e),
    ensures xs.len() == ys.len(), forall|k: int| 0 <= k < xs.len() ==> la(t, e, #[trigger] xs[k], ys[k]) && ptv(t, g, e, xs[k]),
{
    assert forall|k: int| 0 <= k < xs.len() implies la(t, e, #[trigger] xs[k], ys[k]) && ptv(t, g, e, xs[k]) by {
        lemma_cp_la(t, s, el(t, a), e, xs[k], ys[k]);
        lemma_cp_ptv(t, s, g, el(t, a), e, xs[k]);
    }
}

/// Two sequences whose elements agree under `e`, a label whose elements are `e`.
proof fn lemma_arr(t: Lt, g: Sg, a: u32, xs: Seq<Val>, ys: Seq<Val>)
    requires xs.len() == ys.len(), forall|k: int| 0 <= k < xs.len() ==> la(t, el(t, a), #[trigger] xs[k], ys[k]) && ptv(t, g, el(t, a), xs[k]),
    ensures la(t, a, Val::Arr(xs), Val::Arr(ys)), ptv(t, g, a, Val::Arr(xs)),
{
}

/// The rows that write the vector behind their first argument.
proof fn lemma_std_mut(m: MirCrate, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, f: StdFn, dty: Option<Ty>, xs: Seq<u32>, vs: Seq<Val>, ws: Seq<Val>, a: u32)
    requires
        cp_closed(t, s), agree(t, g, f1, f2), args_ag(t, g, f1, xs, vs, ws), std_lb(t, s, f, xs, a),
        f is VecTruncate || f is VecPush || f is VecExtendFromSlice || f is VecSet,
    ensures cok(t, g, a, std_apply(m, f, dty, vs, f1), std_apply(m, f, dty, ws, f2)),
{
    if std_apply(m, f, dty, vs, f1) is Some && std_apply(m, f, dty, ws, f2) is Some {
        let _ = (vs[0], vs[1]);
        let p = dl(t, xs[0]);
        lemma_mut_arr(t, g, f1, f2, xs[0], vs[0], ws[0]);
        let ((l, es), (_, hs)) = (mut_arr(f1, vs[0])->Some_0, mut_arr(f2, ws[0])->Some_0);
        lemma_elems(t, s, g, p, el(t, p), es, hs);
        lemma_la_refl(t, a, unit_val());
        lemma_ptv_free(t, g, a, unit_val());
        let (u, w) = match f {
            StdFn::VecTruncate => { let n = vs[1]->Int_0; if n as nat <= es.len() { (es.take(n as int), hs.take(n as int)) } else { (es, hs) } },
            StdFn::VecPush => {
                lemma_cp_la(t, s, xs[1], el(t, p), vs[1], ws[1]);
                lemma_cp_ptv(t, s, g, xs[1], el(t, p), vs[1]);
                (es.push(vs[1]), hs.push(ws[1]))
            },
            StdFn::VecExtendFromSlice => {
                lemma_shr_arr(t, g, xs[1], vs[1], ws[1]);
                let (ys, zs) = (shr_arr(vs[1])->Some_0, shr_arr(ws[1])->Some_0);
                lemma_elems(t, s, g, dl(t, xs[1]), el(t, p), ys, zs);
                (es + ys, hs + zs)
            },
            _ => {
                let _ = vs[2];
                lemma_cp_la(t, s, xs[2], el(t, p), vs[2], ws[2]);
                lemma_cp_ptv(t, s, g, xs[2], el(t, p), vs[2]);
                (es.update(vs[1]->Int_0 as int, vs[2]), hs.update(ws[1]->Int_0 as int, ws[2]))
            },
        };
        assert forall|k: int| 0 <= k < u.len() implies la(t, el(t, p), #[trigger] u[k], w[k]) && ptv(t, g, el(t, p), u[k]) by {
            if k < es.len() { let _ = es[k]; } else if f is VecExtendFromSlice { let _ = shr_arr(vs[1])->Some_0[k - es.len()]; }
        }
        lemma_arr(t, g, p, u, w);
        lemma_store(t, g, f1, f2, l, p, Val::Arr(u), Val::Arr(w));
    }
}

/// The rows that read.
proof fn lemma_std_read(m: MirCrate, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, f: StdFn, dty: Option<Ty>, xs: Seq<u32>, vs: Seq<Val>, ws: Seq<Val>, a: u32)
    requires
        cp_closed(t, s), agree(t, g, f1, f2), args_ag(t, g, f1, xs, vs, ws), std_lb(t, s, f, xs, a),
        f is VecAsSlice || f is ArrayAsSlice || f is VecLen || f is VecIndex || f is SliceSubrange || f is SliceToVec,
    ensures cok(t, g, a, std_apply(m, f, dty, vs, f1), std_apply(m, f, dty, ws, f2)),
{
    if std_apply(m, f, dty, vs, f1) is Some && std_apply(m, f, dty, ws, f2) is Some {
        let _ = vs[0];
        lemma_shr_arr(t, g, xs[0], vs[0], ws[0]);
        let (es, hs) = (shr_arr(vs[0])->Some_0, shr_arr(ws[0])->Some_0);
        match f {
            StdFn::VecAsSlice | StdFn::ArrayAsSlice => {
                lemma_cp_la(t, s, xs[0], a, vs[0], ws[0]);
                lemma_cp_ptv(t, s, g, xs[0], a, vs[0]);
            },
            StdFn::VecIndex => { let _ = vs[1]; lemma_elems(t, s, g, dl(t, xs[0]), dl(t, a), es, hs); let _ = es[vs[1]->Int_0 as int]; },
            StdFn::SliceSubrange => {
                let _ = (vs[1], vs[2]);
                lemma_elems(t, s, g, dl(t, xs[0]), el(t, dl(t, a)), es, hs);
                let (lo, hi) = (vs[1]->Int_0 as int, vs[2]->Int_0 as int);
                let (u, w) = (es.subrange(lo, hi), hs.subrange(lo, hi));
                assert forall|k: int| 0 <= k < u.len() implies la(t, el(t, dl(t, a)), #[trigger] u[k], w[k]) && ptv(t, g, el(t, dl(t, a)), u[k]) by { let _ = es[lo + k]; }
                lemma_arr(t, g, dl(t, a), u, w);
            },
            StdFn::SliceToVec => { lemma_elems(t, s, g, dl(t, xs[0]), el(t, a), es, hs); lemma_arr(t, g, a, es, hs); },
            _ => {},
        }
    }
}

proof fn lemma_std(m: MirCrate, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, f: StdFn, dty: Option<Ty>, xs: Seq<u32>, vs: Seq<Val>, ws: Seq<Val>, a: u32)
    requires cp_closed(t, s), agree(t, g, f1, f2), args_ag(t, g, f1, xs, vs, ws), std_lb(t, s, f, xs, a),
    ensures cok(t, g, a, std_apply(m, f, dty, vs, f1), std_apply(m, f, dty, ws, f2)),
{
    match f {
        StdFn::VecTruncate | StdFn::VecPush | StdFn::VecExtendFromSlice | StdFn::VecSet => lemma_std_mut(m, t, s, g, f1, f2, f, dty, xs, vs, ws, a),
        StdFn::VecNew | StdFn::VecWithCapacity => { if vs.len() > 0 { let _ = vs[0]; } },
        StdFn::VecFromElem => if std_apply(m, f, dty, vs, f1) is Some && std_apply(m, f, dty, ws, f2) is Some {
            let _ = (vs[0], vs[1]);
            let r = std_apply(m, f, dty, vs, f1)->Some_0.0;
            assert(r == std_apply(m, f, dty, ws, f2)->Some_0.0);
            assert forall|k: int| 0 <= k < r->Arr_0.len() implies mut_free(#[trigger] r->Arr_0[k]) by { assert(r->Arr_0[k] == vs[0] && vs[0] is Int); }
            assert(mut_free(Val::Arr(r->Arr_0)));
            lemma_la_refl(t, a, r);
            lemma_ptv_free(t, g, a, r);
        },
        StdFn::Wrapping(_, _) => if vs.len() == 2 { let _ = (vs[0], vs[1]); },
        StdFn::BoxNew => if vs.len() == 1 {
            let _ = vs[0];
            lemma_cp_la(t, s, xs[0], fl(t, a, 0, 0), vs[0], ws[0]);
            lemma_cp_ptv(t, s, g, xs[0], fl(t, a, 0, 0), vs[0]);
        },
        StdFn::BoxDrop => { lemma_la_refl(t, a, unit_val()); lemma_ptv_free(t, g, a, unit_val()); },
        _ => lemma_std_read(m, t, s, g, f1, f2, f, dty, xs, vs, ws, a),
    }
}

/// Two traces that agree so far, then two releases of what may differ.
proof fn lemma_declass(x: Val, y: Val)
    ensures x == y || diverge(seq![Event::Declass(x)], seq![Event::Declass(y)]),
{
    if x != y {
        let (e, h) = (seq![Event::Declass(x)], seq![Event::Declass(y)]);
        assert(e.take(0) =~= h.take(0));
        assert(dv_at(e, h, 0));
    }
}

proof fn lemma_leaf(m: MirCrate, pol: CallPolicy, t: Lt, s: Sr, g: Sg, f1: Frame, f2: Frame, key: Seq<u8>, gs: GenericArgs, dty: Option<Ty>, xs: Seq<u32>, vs: Seq<Val>, ws: Seq<Val>, a: u32)
    requires cp_closed(t, s), agree(t, g, f1, f2), args_ag(t, g, f1, xs, vs, ws), leaf_lb(t, s, m, pol, key, gs, xs, a),
    ensures ({
        let (r1, r2) = (leaf_call(m, pol, key, gs, dty, vs, f1), leaf_call(m, pol, key, gs, dty, ws, f2));
        cok(t, g, a, r1, r2) || (r1 is Some && r2 is Some && diverge(r1->Some_0.2, r2->Some_0.2))
    }),
{
    if pol.declassify.contains(key) {
        if vs.len() == 1 {
            let _ = vs[0];
            lemma_declass(vs[0], ws[0]);
            lemma_ptv_leaf(t, g, xs[0], vs[0]);
            lemma_ptv_free(t, g, a, vs[0]);
            lemma_la_refl(t, a, vs[0]);
        }
    } else if pol.ghost_unit.contains(key) {
        if let Some(d) = dty { lemma_ul_val_mf(m, d); lemma_ptv_free(t, g, a, ul_val(m, d)); lemma_la_refl(t, a, ul_val(m, d)); }
    } else if let Some(f) = std_model(m, key, gs) { lemma_std(m, t, s, g, f1, f2, f, dty, xs, vs, ws, a); }
}

// ------------------------------------------------------------------ calls

/// The labels a callee of locals `lab` sees: its own, over its caller's.
spec fn below(g: Sg, lab: Seq<u32>) -> Sg { Sg { locals: lab, slots: g.slots + g.locals } }

/// A renaming that keeps every location of `g`, or drops it, keeps agreement and pointers.
spec fn keeps(t: Lt, r: Ren, g: Sg, h: Sg) -> bool {
    forall|l: Loc, p: u32| #[trigger] loc_lb(t, g, l, p) ==> (mv(r, l) matches Val::Mut(k) ==> loc_lb(t, h, k, p))
}

proof fn lemma_ren_la(t: Lt, r: Ren, a: u32, x: Val, y: Val)
    requires la(t, a, x, y),
    ensures la(t, a, ren(r, x), ren(r, y)),
    decreases x,
{
    match (x, y) {
        (Val::Tup(xs), Val::Tup(ys)) => {
            let (u, w) = (ren(r, x)->Tup_0, ren(r, y)->Tup_0);
            assert forall|k: int| 0 <= k < u.len() implies la(t, fl(t, a, 0, k as nat), #[trigger] u[k], w[k]) by { lemma_ren_la(t, r, fl(t, a, 0, k as nat), xs[k], ys[k]); }
        },
        (Val::Adt(d, xs), Val::Adt(_, ys)) => {
            let (u, w) = (ren(r, x)->Adt_1, ren(r, y)->Adt_1);
            assert forall|k: int| 0 <= k < u.len() implies la(t, fl(t, a, d, k as nat), #[trigger] u[k], w[k]) by { lemma_ren_la(t, r, fl(t, a, d, k as nat), xs[k], ys[k]); }
        },
        (Val::Arr(xs), Val::Arr(ys)) => {
            let (u, w) = (ren(r, x)->Arr_0, ren(r, y)->Arr_0);
            assert forall|k: int| 0 <= k < u.len() implies la(t, el(t, a), #[trigger] u[k], w[k]) by { lemma_ren_la(t, r, el(t, a), xs[k], ys[k]); }
        },
        (Val::Shr(p), Val::Shr(q)) => lemma_ren_la(t, r, dl(t, a), *p, *q),
        (Val::Mut(l), _) => lemma_la_refl(t, a, mv(r, l)),
        _ => {},
    }
}

proof fn lemma_ren_ptv(t: Lt, r: Ren, g: Sg, h: Sg, a: u32, x: Val)
    requires keeps(t, r, g, h), ptv(t, g, a, x),
    ensures ptv(t, h, a, ren(r, x)),
    decreases x,
{
    match x {
        Val::Tup(xs) => {
            let u = ren(r, x)->Tup_0;
            assert forall|k: int| 0 <= k < u.len() implies ptv(t, h, fl(t, a, 0, k as nat), #[trigger] u[k]) by { lemma_ren_ptv(t, r, g, h, fl(t, a, 0, k as nat), xs[k]); }
        },
        Val::Adt(d, xs) => {
            let u = ren(r, x)->Adt_1;
            assert forall|k: int| 0 <= k < u.len() implies ptv(t, h, fl(t, a, d, k as nat), #[trigger] u[k]) by { lemma_ren_ptv(t, r, g, h, fl(t, a, d, k as nat), xs[k]); }
        },
        Val::Arr(xs) => {
            let u = ren(r, x)->Arr_0;
            assert forall|k: int| 0 <= k < u.len() implies ptv(t, h, el(t, a), #[trigger] u[k]) by { lemma_ren_ptv(t, r, g, h, el(t, a), xs[k]); }
        },
        Val::Shr(p) => lemma_ren_ptv(t, r, g, h, dl(t, a), *p),
        Val::Mut(l) => { assert(loc_lb(t, g, l, dl(t, a))); assert(mv(r, l) is Mut || mv(r, l) is Unit); },
        _ => {},
    }
}

/// The frames a callee starts in.
proof fn lemma_enter(m: MirCrate, cb: Body, t: Lt, s: Sr, g: Sg, lab: Seq<u32>, f1: Frame, f2: Frame, xs: Seq<u32>, vs: Seq<Val>, ws: Seq<Val>)
    requires
        cp_closed(t, s), agree(t, g, f1, f2), lab.len() == cb.locals@.len(), vs.len() < lab.len(), vs.len() == xs.len(), ws.len() == xs.len(),
        forall|k: int| 0 <= k < xs.len() ==> la(t, xs[k], #[trigger] vs[k], ws[k]) && ptv(t, g, xs[k], vs[k]) && cp(t, s, xs[k], lat(lab, (k + 1) as nat)),
    ensures agree(t, below(g, lab), enter(m, cb, f1, vs), enter(m, cb, f2, ws)),
{
    let h = below(g, lab);
    let r = Ren::Out(g.slots.len(), g.locals.len());
    assert(keeps(t, r, g, h));
    let (n1, n2) = (enter(m, cb, f1, vs), enter(m, cb, f2, ws));
    assert forall|x: int| 0 <= x < lab.len() implies la(t, lab[x], #[trigger] n1.locals[x], n2.locals[x]) && ptv(t, h, lab[x], n1.locals[x]) by {
        if 1 <= x <= vs.len() {
            let _ = vs[x - 1];
            lemma_cp_la(t, s, xs[x - 1], lab[x], vs[x - 1], ws[x - 1]);
            lemma_cp_ptv(t, s, g, xs[x - 1], lab[x], vs[x - 1]);
            lemma_ren_la(t, r, lab[x], vs[x - 1], ws[x - 1]);
            lemma_ren_ptv(t, r, g, h, lab[x], vs[x - 1]);
        } else {
            let v = ul_val(m, cb.locals@[x].ty);
            lemma_ul_val_mf(m, cb.locals@[x].ty);
            lemma_la_refl(t, lab[x], v);
            lemma_ptv_free(t, h, lab[x], v);
        }
    }
    assert forall|x: int| 0 <= x < h.slots.len() implies la(t, h.slots[x], #[trigger] n1.slots[x], n2.slots[x]) && ptv(t, h, h.slots[x], n1.slots[x]) by {
        let k = g.slots.len();
        let (v, w) = if x < k { (f1.slots[x], f2.slots[x]) } else { (f1.locals[x - k], f2.locals[x - k]) };
        lemma_ren_la(t, r, h.slots[x], v, w);
        lemma_ren_ptv(t, r, g, h, h.slots[x], v);
    }
}

/// The caller's frames when its callee ends.
proof fn lemma_leave(t: Lt, g: Sg, lab: Seq<u32>, c1: Frame, c2: Frame)
    requires agree(t, below(g, lab), c1, c2), lab.len() > 0,
    ensures ({
        let r = Ren::Back(g.slots.len(), g.locals.len());
        agree(t, g, leave(g.slots.len(), c1), leave(g.slots.len(), c2)) && la(t, lab[0], ren(r, c1.locals[0]), ren(r, c2.locals[0])) && ptv(t, g, lab[0], ren(r, c1.locals[0]))
    }),
{
    let (h, k) = (below(g, lab), g.slots.len());
    let r = Ren::Back(k, g.locals.len());
    assert((c1.slots.len() - k) as nat == g.locals.len());
    assert(keeps(t, r, h, g));
    let _ = c1.locals[0];
    lemma_ren_la(t, r, lab[0], c1.locals[0], c2.locals[0]);
    lemma_ren_ptv(t, r, h, g, lab[0], c1.locals[0]);
    let (n1, n2) = (leave(k, c1), leave(k, c2));
    assert forall|x: int| 0 <= x < g.locals.len() implies la(t, g.locals[x], #[trigger] n1.locals[x], n2.locals[x]) && ptv(t, g, g.locals[x], n1.locals[x]) by {
        let _ = c1.slots[k + x];
        lemma_ren_la(t, r, g.locals[x], c1.slots[k + x], c2.slots[k + x]);
        lemma_ren_ptv(t, r, h, g, g.locals[x], c1.slots[k + x]);
    }
    assert forall|x: int| 0 <= x < k implies la(t, g.slots[x], #[trigger] n1.slots[x], n2.slots[x]) && ptv(t, g, g.slots[x], n1.slots[x]) by {
        let _ = c1.slots[x];
        lemma_ren_la(t, r, g.slots[x], c1.slots[x], c2.slots[x]);
        lemma_ren_ptv(t, r, h, g, g.slots[x], c1.slots[x]);
    }
}

// ------------------------------------------------------------------ releases

/// Two results that agree under the callee's label, and whose released parts are equal, agree under the label its callers see.
proof fn lemma_rel(t: Lt, s: Sr, g: Sg, sh: Show, a: u32, b: u32, x: Val, y: Val)
    requires cp_closed(t, s), is_sec(t, SEC()), rl_ok(t, s, sh, a, b), la(t, a, x, y), ptv(t, g, a, x), msk(sh, x) == msk(sh, y),
    ensures la(t, b, x, y), ptv(t, g, b, x),
    decreases x,
{
    if nd(t, a) is Pub || sh is No {
        lemma_cp_la(t, s, a, b, x, y);
        lemma_cp_ptv(t, s, g, a, b, x);
    } else { match sh {
        Show::All => {
            lemma_la_refl(t, b, x);
            lemma_cp_ptv(t, s, g, a, SEC(), x);
            lemma_ptv_leaf(t, g, SEC(), x);
            lemma_ptv_free(t, g, b, x);
        },
        Show::Parts(ss) => match (x, y) {
            (Val::Tup(xs), Val::Tup(ys)) => lemma_rel_parts(t, s, g, sh, a, b, 0, x, y, xs, ys),
            (Val::Adt(d, xs), Val::Adt(_, ys)) => lemma_rel_parts(t, s, g, sh, a, b, d, x, y, xs, ys),
            _ => {},
        },
        Show::Under(z) => match (x, y) {
            (Val::Arr(xs), Val::Arr(ys)) => {
                let (u, w) = (msk(sh, x)->Arr_0, msk(sh, y)->Arr_0);
                assert forall|k: int| 0 <= k < xs.len() implies la(t, el(t, b), #[trigger] xs[k], ys[k]) && ptv(t, g, el(t, b), xs[k]) by {
                    assert(u[k] == w[k]);
                    if nd(t, a) is Arr { lemma_rel(t, s, g, *z, el(t, a), el(t, b), xs[k], ys[k]); }
                }
            },
            (Val::Shr(p), Val::Shr(q)) => if nd(t, a) is Shr { lemma_rel(t, s, g, *z, dl(t, a), dl(t, b), *p, *q); },
            (Val::Tup(xs), Val::Tup(ys)) => { assert forall|k: nat| #[trigger] fl(t, a, 0, k) == 0 && fl(t, b, 0, k) == 0 by {} },
            (Val::Adt(d, xs), Val::Adt(_, ys)) => { assert forall|k: nat| #[trigger] fl(t, a, d, k) == 0 && fl(t, b, d, k) == 0 by {} },
            _ => {},
        },
        _ => {},
    } }
}

/// The fields of a tuple, or of variant `d`.
proof fn lemma_rel_parts(t: Lt, s: Sr, g: Sg, sh: Show, a: u32, b: u32, d: nat, x: Val, y: Val, xs: Seq<Val>, ys: Seq<Val>)
    requires
        cp_closed(t, s), is_sec(t, SEC()), sh is Parts, !(nd(t, a) is Pub), rl_ok(t, s, sh, a, b), xs.len() == ys.len(), msk(sh, x) == msk(sh, y),
        (x == Val::Tup(xs) && y == Val::Tup(ys) && d == 0) || (x == Val::Adt(d, xs) && y == Val::Adt(d, ys)),
        la(t, a, x, y), ptv(t, g, a, x),
    ensures la(t, b, x, y), ptv(t, g, b, x),
    decreases x, 0nat,
{
    let ss = sh->Parts_0@;
    let (u, w) = match (msk(sh, x), msk(sh, y)) { (Val::Tup(u), Val::Tup(w)) => (u, w), (p, q) => (p->Adt_1, q->Adt_1) };
    let (p, q) = match (nd(t, a), nd(t, b)) { (Ln::Enum(vs), Ln::Enum(ws)) => (lat(vs@, d), lat(ws@, d)), _ => (a, b) };
    assert forall|k: int| 0 <= k < xs.len() implies la(t, fl(t, b, d, k as nat), #[trigger] xs[k], ys[k]) && ptv(t, g, fl(t, b, d, k as nat), xs[k]) by {
        assert(u[k] == msk(show_at(ss, k), xs[k]) && w[k] == msk(show_at(ss, k), ys[k]));
        let (i, j) = (fl1(t, p, k as nat), fl1(t, q, k as nat));
        assert(fl(t, a, d, k as nat) == i);
        if nd(t, i) is Pub {
            lemma_cp_la(t, s, i, fl(t, b, d, k as nat), xs[k], ys[k]);
            lemma_cp_ptv(t, s, g, i, fl(t, b, d, k as nat), xs[k]);
        } else {
            assert(nd(t, p) is Rec && nd(t, q) is Rec && rl_parts(t, s, ss, p, q, nd(t, p)->Rec_0@.len()));
            assert(fl(t, b, d, k as nat) == j);
            if k < ss.len() { lemma_rel(t, s, g, ss[k], i, j, xs[k], ys[k]); } else {
                lemma_cp_la(t, s, i, j, xs[k], ys[k]);
                lemma_cp_ptv(t, s, g, i, j, xs[k]);
            }
        }
    }
}

// ------------------------------------------------------------------ the induction

/// Two traces, a common part before each and any after.
proof fn lemma_dv(a: Seq<Event>, e1: Seq<Event>, e2: Seq<Event>, x: Seq<Event>, y: Seq<Event>)
    requires diverge(e1, e2),
    ensures diverge(a + e1 + x, a + e2 + y),
{
    dv_prefix(a, e1, e2);
    dv_append(a + e1, a + e2, x, y);
}

/// A body call's two results: they agree, or their traces part at a release.
spec fn bok(t: Lt, g: Sg, a: u32, r1: Option<(Val, Frame, Seq<Event>)>, r2: Option<(Val, Frame, Seq<Event>)>) -> bool {
    r1 is Some && r2 is Some ==> same_or(r1->Some_0.2, r2->Some_0.2, agree(t, g, r1->Some_0.1, r2->Some_0.1) && la(t, a, r1->Some_0.0, r2->Some_0.0) && ptv(t, g, a, r1->Some_0.0))
}

/// A terminator's.
spec fn tok(t: Lt, g: Sg, li: Li, r1: NStep, r2: NStep) -> bool {
    r1 is Some && r2 is Some ==> same_or(r1->Some_0.2, r2->Some_0.2,
        r1->Some_0.0 == r2->Some_0.0 && agree(t, g, r1->Some_0.1, r2->Some_0.1) && (r1->Some_0.0 matches Some(bb) ==> in_seen(li, bb)))
}

proof fn lemma_body(m: MirCrate, pol: Policy, rel: Rel, ct: Cert, c: u32, j: nat, cb: Body, g: Sg, f1: Frame, f2: Frame, xs: Seq<u32>, vs: Seq<Val>, ws: Seq<Val>, u: nat, v: nat)
    requires
        cert_ok(m, cpol(pol), rel, ct), agree(ct.t@, g, f1, f2), inst_body(m, j) == Some(cb), body_lb(ct.t@, ct.s(), m, ct, c, j, xs), vs.len() == xs.len(), ws.len() == xs.len(),
        forall|k: int| 0 <= k < xs.len() ==> la(ct.t@, xs[k], #[trigger] vs[k], ws[k]) && ptv(ct.t@, g, xs[k], vs[k]),
    ensures bok(ct.t@, g, ct.insts@[c as int].ret, nbody(rel, m, pol, j, cb, vs, f1, u), nbody(rel, m, pol, j, cb, ws, f2, v)),
    decreases u, 0nat,
{
    let (t, s, li) = (ct.t@, ct.s(), ct.insts@[c as int]);
    let (r1, r2) = (nbody(rel, m, pol, j, cb, vs, f1, u), nbody(rel, m, pol, j, cb, ws, f2, v));
    if r1 is Some && r2 is Some {
        let h = below(g, li.lab@);
        let (n1, n2) = (enter(m, cb, f1, vs), enter(m, cb, f2, ws));
        lemma_enter(m, cb, t, s, g, li.lab@, f1, f2, xs, vs, ws);
        lemma_run(m, pol, rel, ct, c as int, h, n1, n2, (u - 1) as nat, (v - 1) as nat);
        let ((c1, e1), (c2, e2)) = (nrun(rel, m, pol, j, n1, (u - 1) as nat)->Some_0, nrun(rel, m, pol, j, n2, (v - 1) as nat)->Some_0);
        let (k1, k2) = (mark_ev(key_mark(m.insts@[j as int]), vs), mark_ev(key_mark(m.insts@[j as int]), ws));
        assert(k1 == k2) by {
            ctcore::sem::lemma_mark_ev(key_mark(m.insts@[j as int]), vs);
            ctcore::sem::lemma_mark_ev(key_mark(m.insts@[j as int]), ws);
            if key_mark(m.insts@[j as int]) is Tick { let _ = vs[1]; }
        }
        let (x, y) = (r1->Some_0.0, r2->Some_0.0);
        if diverge(e1, e2) { lemma_dv(k1, e1, e2, rel_ev(rel, j, x), rel_ev(rel, j, y)); } else {
            lemma_leave(t, g, li.lab@, c1, c2);
            match rel(j) {
                Some(sh) => {
                    lemma_declass(msk(sh, x), msk(sh, y));
                    if msk(sh, x) == msk(sh, y) { lemma_rel(t, s, g, sh, li.lab@[0], li.ret, x, y); } else { dv_prefix(k1 + e1, rel_ev(rel, j, x), rel_ev(rel, j, y)); }
                },
                None => { lemma_cp_la(t, s, li.lab@[0], li.ret, x, y); lemma_cp_ptv(t, s, g, li.lab@[0], li.ret, x); },
            }
        }
    }
}

proof fn lemma_call(m: MirCrate, pol: Policy, rel: Rel, ct: Cert, li: Li, c: u32, b: Body, g: Sg, f1: Frame, f2: Frame, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, u: nat, v: nat)
    requires cert_ok(m, cpol(pol), rel, ct), agree(ct.t@, g, f1, f2), g.locals == li.lab@, call_lb(m, cpol(pol), ct, li.lab@, c, func, args, dest), in_seen(li, tb),
    ensures tok(ct.t@, g, li, ncall(rel, m, pol, b, func, args, dest, tb, f1, u), ncall(rel, m, pol, b, func, args, dest, tb, f2, v)),
    decreases u, 1nat,
{
    let (t, s) = (ct.t@, ct.s());
    let (r1, r2) = (ncall(rel, m, pol, b, func, args, dest, tb, f1, u), ncall(rel, m, pol, b, func, args, dest, tb, f2, v));
    if r1 is Some && r2 is Some {
        let (j, gs) = callee_of(m, func)->Some_0;
        let key = m.insts@[j as int].key@;
        let xs = ops_lb(t, li.lab@, args);
        lemma_ops(m, t, g, f1, f2, args, args.len());
        lemma_place(t, g, f1, f2, dest);
        let (vs, e1) = (eval_ops(m, f1, args, args.len())->Some_0.0, eval_ops(m, f1, args, args.len())->Some_0.1);
        let ws = eval_ops(m, f2, args, args.len())->Some_0.0;
        let (l, e2) = (eval_place(f1, dest)->Some_0.0->At_0, eval_place(f1, dest)->Some_0.1);
        let a = place_lb(t, li.lab@, dest);
        assert(args_ag(t, g, f1, xs, vs, ws)) by {
            assert forall|k: int| 0 <= k < xs.len() implies la(t, xs[k], #[trigger] vs[k], ws[k]) && ptv(t, g, xs[k], vs[k]) && !dead(f1, vs[k]) by {}
        }
        let (q1, q2) = if is_leaf(m, cpol(pol), key, gs) {
            let dty = place_ty(m, b, dest);
            lemma_leaf(m, cpol(pol), t, s, g, f1, f2, key, gs, dty, xs, vs, ws, a);
            let (p1, p2) = (leaf_call(m, cpol(pol), key, gs, dty, vs, f1)->Some_0, leaf_call(m, cpol(pol), key, gs, dty, ws, f2)->Some_0);
            ((p1.0, p1.1, p1.2), (p2.0, p2.1, p2.2))
        } else {
            let cb = inst_body(m, j)->Some_0;
            lemma_body(m, pol, rel, ct, c, j, cb, g, f1, f2, xs, vs, ws, u, v);
            let (p1, p2) = (nbody(rel, m, pol, j, cb, vs, f1, u)->Some_0, nbody(rel, m, pol, j, cb, ws, f2, v)->Some_0);
            if !diverge(p1.2, p2.2) {
                lemma_cp_la(t, s, ct.insts@[c as int].ret, a, p1.0, p2.0);
                lemma_cp_ptv(t, s, g, ct.insts@[c as int].ret, a, p1.0);
            }
            (p1, p2)
        };
        if diverge(q1.2, q2.2) { lemma_dv(e1, q1.2, q2.2, e2, e2); } else { lemma_store(t, g, q1.1, q2.1, l, a, q1.0, q2.0); }
    }
}

proof fn lemma_drop(m: MirCrate, pol: Policy, rel: Rel, ct: Cert, li: Li, c: u32, b: Body, g: Sg, f1: Frame, f2: Frame, p: Place, tb: nat, u: nat, v: nat)
    requires cert_ok(m, cpol(pol), rel, ct), agree(ct.t@, g, f1, f2), g.locals == li.lab@, drop_lb(m, b, ct, li.lab@, c, p), in_seen(li, tb),
    ensures tok(ct.t@, g, li, ndrop(rel, m, pol, b, p, tb, f1, u), ndrop(rel, m, pol, b, p, tb, f2, v)),
    decreases u, 1nat,
{
    let t = ct.t@;
    let (r1, r2) = (ndrop(rel, m, pol, b, p, tb, f1, u), ndrop(rel, m, pol, b, p, tb, f2, v));
    if r1 is Some && r2 is Some {
        lemma_place(t, g, f1, f2, p);
        let (l, e) = (eval_place(f1, p)->Some_0.0->At_0, eval_place(f1, p)->Some_0.1);
        let ty = place_ty(m, b, p)->Some_0;
        let d = drop_row(m, ty)->Some_0;
        if !(d.empty || vec_flat(m, ty)) {
            let (j, gb) = glue_of(m, d.glue)->Some_0;
            let x = lat(ct.insts@[c as int].lab@, 1);
            let vs = seq![Val::Mut(l)];
            assert(ptv(t, g, x, Val::Mut(l)) && la(t, x, Val::Mut(l), Val::Mut(l)));
            lemma_body(m, pol, rel, ct, c, j, gb, g, f1, f2, seq![x], vs, vs, u, v);
            let (p1, p2) = (nbody(rel, m, pol, j, gb, vs, f1, u)->Some_0, nbody(rel, m, pol, j, gb, vs, f2, v)->Some_0);
            if diverge(p1.2, p2.2) { dv_prefix(e, p1.2, p2.2); }
        }
    }
}

proof fn lemma_term(m: MirCrate, pol: Policy, rel: Rel, ct: Cert, li: Li, c: u32, b: Body, g: Sg, f1: Frame, f2: Frame, tk: TerminatorKind, u: nat, v: nat)
    requires cert_ok(m, cpol(pol), rel, ct), agree(ct.t@, g, f1, f2), g.locals == li.lab@, term_lb(m, cpol(pol), b, ct, li, c, tk),
    ensures tok(ct.t@, g, li, nterm(rel, m, pol, b, tk, f1, u), nterm(rel, m, pol, b, tk, f2, v)),
    decreases u, 2nat,
{
    let t = ct.t@;
    if nterm(rel, m, pol, b, tk, f1, u) is Some && nterm(rel, m, pol, b, tk, f2, v) is Some { match tk {
        TerminatorKind::SwitchInt { discr, targets } => {
            lemma_ints(m, t, g, f1, f2, discr);
            let d = eval_op(m, f1, discr)->Some_0.0->Int_0;
            if let Some(k) = find(targets.branches@, |br: (u128, BasicBlockIdx)| br.0 == d) {
                lemma_find(targets.branches@, |br: (u128, BasicBlockIdx)| br.0 == d, 0);
                let _ = targets.branches@[k as int];
            }
        },
        TerminatorKind::Assert { cond, .. } => lemma_ints(m, t, g, f1, f2, cond),
        TerminatorKind::Drop { place, target, .. } => lemma_drop(m, pol, rel, ct, li, c, b, g, f1, f2, place, target as nat, u, v),
        TerminatorKind::Call { func, args, destination, target: Some(tb), .. } => lemma_call(m, pol, rel, ct, li, c, b, g, f1, f2, func, args@, destination, tb as nat, u, v),
        _ => {},
    } }
}

proof fn lemma_block(m: MirCrate, pol: Policy, rel: Rel, ct: Cert, li: Li, b: Body, bb: nat, g: Sg, f1: Frame, f2: Frame, u: nat, v: nat)
    requires cert_ok(m, cpol(pol), rel, ct), li_ok(m, cpol(pol), rel, ct, li), inst_body(m, li.f as nat) == Some(b), agree(ct.t@, g, f1, f2), g.locals == li.lab@, in_seen(li, bb),
    ensures nblock(rel, m, pol, b, bb, f1, u) matches Some((h1, e1)) ==> nblock(rel, m, pol, b, bb, f2, v) matches Some((h2, e2)) ==> same_or(e1, e2, agree(ct.t@, g, h1, h2)),
    decreases u, 3nat,
{
    if nblock(rel, m, pol, b, bb, f1, u) is Some && nblock(rel, m, pol, b, bb, f2, v) is Some {
        assert(block_lb(m, cpol(pol), b, ct, li, bb as int));
        let (blk, c) = (b.blocks@[bb as int], li.callee@[bb as int]);
        let (ss, n) = (blk.statements@, blk.statements@.len());
        lemma_stmts(m, b, ct.t@, ct.s(), g, f1, f2, ss, n);
        let ((h1, e1), (h2, _)) = (nstmts(m, b, f1, ss, n)->Some_0, nstmts(m, b, f2, ss, n)->Some_0);
        lemma_term(m, pol, rel, ct, li, c, b, g, h1, h2, blk.terminator.kind, u, v);
        let ((t1, k1, x1), (t2, k2, x2)) = (nterm(rel, m, pol, b, blk.terminator.kind, h1, u)->Some_0, nterm(rel, m, pol, b, blk.terminator.kind, h2, v)->Some_0);
        let (y1, y2) = (if let Some(z) = t1 { nblock(rel, m, pol, b, z, k1, (u - 1) as nat)->Some_0.1 } else { seq![] }, if let Some(z) = t2 { nblock(rel, m, pol, b, z, k2, (v - 1) as nat)->Some_0.1 } else { seq![] });
        assert(e1 + x1 + Seq::<Event>::empty() =~= e1 + x1 && e1 + x2 + Seq::<Event>::empty() =~= e1 + x2);
        if diverge(x1, x2) { lemma_dv(e1, x1, x2, y1, y2); } else if let Some(z) = t1 {
            lemma_block(m, pol, rel, ct, li, b, z, g, k1, k2, (u - 1) as nat, (v - 1) as nat);
            if diverge(y1, y2) { dv_prefix(e1 + x1, y1, y2); }
        }
    }
}

proof fn lemma_run(m: MirCrate, pol: Policy, rel: Rel, ct: Cert, c: int, g: Sg, f1: Frame, f2: Frame, u: nat, v: nat)
    requires cert_ok(m, cpol(pol), rel, ct), 0 <= c < ct.insts@.len(), g.locals == ct.insts@[c].lab@, agree(ct.t@, g, f1, f2),
    ensures ni_at(m, pol, rel, ct, c, g, f1, f2, u, v),
    decreases u, 4nat,
{
    let li = ct.insts@[c];
    if let Some(b) = inst_body(m, li.f as nat) { lemma_block(m, pol, rel, ct, li, b, 0, g, f1, f2, u, v); }
}

/// **The theorem holds**: a program with a label certificate shows, in any two runs that complete and agree at entry on what is
/// no secret, one trace, or traces that first differ at two different releases.
pub proof fn theorem_ni(m: MirCrate, pol: Policy, rel: Rel, ct: Cert)
    ensures taint_ni(m, pol, rel, ct),
{
    if cert_ok(m, cpol(pol), rel, ct) {
        assert forall|c: int, g: Sg, f1: Frame, f2: Frame, u: nat, v: nat|
            0 <= c < ct.insts@.len() && g.locals == ct.insts@[c].lab@ && agree(ct.t@, g, f1, f2) implies #[trigger] ni_at(m, pol, rel, ct, c, g, f1, f2, u, v) by {
            lemma_run(m, pol, rel, ct, c, g, f1, f2, u, v);
        }
    }
}

} // verus!
