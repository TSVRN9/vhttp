//! Rvalues and statements of `tv_mir`, each saying what `ctmir::sem`'s gave if it succeeded.
use crate::tv_mir_int::*;
use crate::tv_mir_val::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, cast, unop, Event, Frame, Val};
use ctcore::syntax::{BinOp, IntTy, UnOp};
use ctmir::eval_tab::{t_adt_row, t_int_ty, t_op_ty, t_place_ty, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::interp_val::CVal;
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::{cv, lemma_cv};
use ctmir::mir;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The event of an rvalue, if it has one.
pub open spec fn opt_ev(ns: Seq<Node>, q: Rho, e: Option<SE>) -> Seq<Event> {
    match e { Some(x) => seq![sev(ns, q, x)], None => seq![] }
}

pub open spec fn opt_in(ns: Seq<Node>, e: Option<SE>) -> bool { e matches Some(x) ==> x.a < ns.len() && x.b < ns.len() }

/// `rv`, of the frame `f` meant in `a0`, gave `v` and `e` in `a1`, if it gave anything.
pub open spec fn rv_sim(m: MirCrate, b: Body, rv: Rvalue, a0: Arena, f: SF, a1: Arena, v: SV, e: Option<SE>) -> bool {
    forall|q: Rho| (#[trigger] eval_rv(m, b, sframe(a0.ns@, q, f), rv)) matches Some((w, ev, k))
        ==> w == sval(a1.ns@, q, v) && ev == opt_ev(a1.ns@, q, e)
}

pub open spec fn rv_done(m: MirCrate, b: Body, rv: Rvalue, a0: Arena, f: SF, a1: Arena, r: Option<(SV, Option<SE>)>) -> bool {
    &&& a1.wf() && ext(a0, a1)
    &&& r matches Some((v, e)) ==> sv_in(a1.ns@, v) && opt_in(a1.ns@, e) && rv_sim(m, b, rv, a0, f, a1, v, e)
}

/// `BinOp` as `ctcore`'s: the ops `ctmir::sem::core_bin` maps.
pub fn x_core_bin(op: &mir::BinOp) -> (r: Option<BinOp>)
    ensures r == core_bin(*op),
{
    match op {
        mir::BinOp::Add | mir::BinOp::AddUnchecked => Some(BinOp::Add),
        mir::BinOp::Sub | mir::BinOp::SubUnchecked => Some(BinOp::Sub),
        mir::BinOp::Mul | mir::BinOp::MulUnchecked => Some(BinOp::Mul),
        mir::BinOp::Div => Some(BinOp::Div),
        mir::BinOp::Rem => Some(BinOp::Rem),
        mir::BinOp::BitXor => Some(BinOp::BitXor),
        mir::BinOp::BitAnd => Some(BinOp::BitAnd),
        mir::BinOp::BitOr => Some(BinOp::BitOr),
        mir::BinOp::Shl | mir::BinOp::ShlUnchecked => Some(BinOp::Shl),
        mir::BinOp::Shr | mir::BinOp::ShrUnchecked => Some(BinOp::Shr),
        mir::BinOp::Eq => Some(BinOp::Eq),
        mir::BinOp::Lt => Some(BinOp::Lt),
        mir::BinOp::Le => Some(BinOp::Le),
        mir::BinOp::Ne => Some(BinOp::Ne),
        mir::BinOp::Ge => Some(BinOp::Ge),
        mir::BinOp::Gt => Some(BinOp::Gt),
        _ => None,
    }
}

/// An int operand: its raw term, its type and width, and the term narrowed to the width.
pub struct IntOp { pub raw: usize, pub low: usize, pub it: IntTy, pub w: u8 }

pub open spec fn int_op(m: MirCrate, b: Body, x: Operand, a0: Arena, f: SF, a1: Arena, o: IntOp) -> bool {
    &&& a1.has(o.raw) && a1.has(o.low) && w_ok(o.w) && ctcore::sem::bits(o.it) == o.w
    &&& op_ty(m, b, x) matches Some(t) && int_ty(m, t) == Some(o.it)
    &&& forall|q: Rho| (#[trigger] eval_op(m, sframe(a0.ns@, q, f), x)) matches Some((v, e, k))
        ==> v == Val::Int(val(a1.ns@, q, o.raw) as u128) && e == Seq::<Event>::empty()
            && val(a1.ns@, q, o.low) == val(a1.ns@, q, o.raw) as nat % md(o.w)
}

pub fn x_int_op(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, x: &Operand) -> (r: Option<IntOp>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f),
    ensures final(a).wf() && ext(*old(a), *final(a)), r matches Some(o) ==> int_op(*m, *b, *x, *old(a), *f, *final(a), o),
{
    let ghost a0 = *a;
    let ty = match t_op_ty(m, tb, b, x) { Some(t) => t, None => return None };
    let it = match t_int_ty(m, tb, ty) { Some(t) => t, None => return None };
    let w = match width(&it) { Some(w) => w, None => return None };
    let v = match e_op(m, tb, a, f, x) { Some(v) => v, None => return None };
    let raw = match v { SV::Int(i) => i, _ => return None };
    let ghost a1 = *a;
    let low = tr(a, w, raw);
    proof {
        lemma_ext(a1, *a);
        assert forall|q: Rho| (#[trigger] eval_op(*m, sframe(a0.ns@, q, *f), *x)) is Some implies (eval_op(*m, sframe(a0.ns@, q, *f), *x) matches Some((v, e, k)) ==> (v == Val::Int(val(a.ns@, q, raw) as u128) && e == Seq::<Event>::empty()
                && val(a.ns@, q, low) == val(a.ns@, q, raw) as nat % md(w))) by {
            assert(val(a.ns@, q, raw) == val(a1.ns@, q, raw));
        }
    }
    Some(IntOp { raw, low, it, w })
}

/// Both operands of a binary operator.
fn x_int_ops(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, x: &Operand, y: &Operand) -> (r: Option<(IntOp, IntOp)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some((o, p)) ==> int_op(*m, *b, *x, *old(a), *f, *final(a), o) && int_op(*m, *b, *y, *old(a), *f, *final(a), p),
{
    let ghost a0 = *a;
    let o = match x_int_op(m, tb, b, a, f, x) { Some(o) => o, None => return None };
    let ghost a1 = *a;
    proof { lemma_sframe_ext(a0, a1, *f); }
    let p = match x_int_op(m, tb, b, a, f, y) { Some(p) => p, None => return None };
    proof {
        lemma_ext(a1, *a);
        assert forall|q: Rho| (#[trigger] eval_op(*m, sframe(a0.ns@, q, *f), *x)) is Some implies (eval_op(*m, sframe(a0.ns@, q, *f), *x) matches Some((v, e, k)) ==> (v == Val::Int(val(a.ns@, q, o.raw) as u128) && e == Seq::<Event>::empty()
                && val(a.ns@, q, o.low) == val(a.ns@, q, o.raw) as nat % md(o.w))) by {
            assert(val(a.ns@, q, o.raw) == val(a1.ns@, q, o.raw));
            assert(val(a.ns@, q, o.low) == val(a1.ns@, q, o.low));
        }
        assert forall|q: Rho| (#[trigger] eval_op(*m, sframe(a0.ns@, q, *f), *y)) is Some implies (eval_op(*m, sframe(a0.ns@, q, *f), *y) matches Some((v, e, k)) ==> (v == Val::Int(val(a.ns@, q, p.raw) as u128) && e == Seq::<Event>::empty()
                && val(a.ns@, q, p.low) == val(a.ns@, q, p.raw) as nat % md(p.w))) by {
            assert(sframe(a1.ns@, q, *f) == sframe(a0.ns@, q, *f));
        }
    }
    Some((o, p))
}

/// What `rv_bin` gave, in terms of the operands' values.
pub proof fn lemma_rv_bin(m: MirCrate, b: Body, fr: Frame, op: mir::BinOp, x: Operand, y: Operand, cop: BinOp, it: IntTy)
    requires core_bin(op) == Some(cop), op_ty(m, b, x) matches Some(t) && int_ty(m, t) == Some(it),
    ensures
        eval_rv(m, b, fr, Rvalue::BinaryOp(op, x, y)) matches Some((w, ev, k)) ==>
            (eval_op(m, fr, x) matches Some((u, ex, kx)) && eval_op(m, fr, y) matches Some((v, ey, ky))
                && u matches Val::Int(n) && v matches Val::Int(c)
                && w == Val::Int(binop(cop, it, n, c)) && ev == ex + ey + bin_ev(op, n, c)),
{
    hide(eval_op);
}

proof fn lemma_bin_case(m: MirCrate, b: Body, fr: Frame, op: mir::BinOp, x: Operand, y: Operand, cop: BinOp, it: IntTy, u: u64, v: u64, r: u64)
    requires
        core_bin(op) == Some(cop), op_ty(m, b, x) matches Some(t) && int_ty(m, t) == Some(it),
        eval_op(m, fr, x) matches Some((w, e, k)) ==> w == Val::Int(u as u128) && e == Seq::<Event>::empty(),
        eval_op(m, fr, y) matches Some((w, e, k)) ==> w == Val::Int(v as u128) && e == Seq::<Event>::empty(),
        binop(cop, it, u as u128, v as u128) == r,
    ensures
        eval_rv(m, b, fr, Rvalue::BinaryOp(op, x, y)) matches Some((w, ev, k)) ==>
            w == Val::Int(r as u128) && ev == bin_ev(op, u as u128, v as u128),
{
    hide(eval_op);
    lemma_rv_bin(m, b, fr, op, x, y, cop, it);
    let ex = Seq::<Event>::empty();
    assert(ex + ex + bin_ev(op, u as u128, v as u128) =~= bin_ev(op, u as u128, v as u128));
}

fn e_bin(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, op: &mir::BinOp, x: &Operand, y: &Operand)
    -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv == Rvalue::BinaryOp(*op, *x, *y),
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    hide(val);
    hide(eval_op);
    hide(eval_rv);
    let ghost a0 = *a;
    let cop = match x_core_bin(op) { Some(c) => c, None => return None };
    let (o, p) = match x_int_ops(m, tb, b, a, f, x, y) { Some(v) => v, None => return None };
    let div = matches!(cop, BinOp::Div | BinOp::Rem);
    let shift = matches!(cop, BinOp::Shl | BinOp::Shr);
    let ghost a1 = *a;
    let y1 = tr(a, o.w, p.raw);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); }
    let t = match crate::tv_mir_div::t_bin_nz(a, &cop, &o.it, o.w, o.low, y1) { Some(t) => t, None => return None };
    let ev = if shift { Some(SE { k: EK::Shamt, a: p.raw, b: p.raw }) } else if div { Some(SE { k: EK::Div, a: o.raw, b: p.raw }) } else { None };
    proof {
        lemma_ext(a1, *a);
        lemma_ext(a2, *a);
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies
            (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((v, evs, k))
                ==> (v == sval(a.ns@, q, SV::Int(t)) && evs == opt_ev(a.ns@, q, ev))) by {
            let (u, v) = (val(a1.ns@, q, o.raw), val(a1.ns@, q, p.raw));
            assert(val(a.ns@, q, p.raw) == v && val(a.ns@, q, o.raw) == u);
            let fr = sframe(a0.ns@, q, *f);
            lemma_rv_bin(*m, *b, fr, *op, *x, *y, cop, o.it);
            assert(eval_op(*m, fr, *x) is Some && eval_op(*m, fr, *y) is Some);
            assert(val(a2.ns@, q, o.low) == u as nat % md(o.w) && val(a2.ns@, q, y1) == v as nat % md(o.w));
            if div { crate::tv_mir_div::lemma_rv_nz(*m, *b, fr, *op, *x, *y, o.it, o.w, v); }
            lemma_bin_case(*m, *b, sframe(a0.ns@, q, *f), *op, *x, *y, cop, o.it, u, v, val(a.ns@, q, t));
            assert(bin_ev(*op, u as u128, v as u128) =~= opt_ev(a.ns@, q, ev));
        }
    }
    Some((SV::Int(t), ev))
}

pub proof fn lemma_rv_checked(m: MirCrate, b: Body, fr: Frame, op: mir::BinOp, x: Operand, y: Operand, cop: BinOp, it: IntTy)
    requires
        (op is Add && cop is Add) || (op is Sub && cop is Sub) || (op is Mul && cop is Mul),
        op_ty(m, b, x) matches Some(t) && int_ty(m, t) == Some(it),
    ensures
        eval_rv(m, b, fr, Rvalue::CheckedBinaryOp(op, x, y)) matches Some((w, ev, k)) ==>
            (eval_op(m, fr, x) matches Some((u, ex, kx)) && eval_op(m, fr, y) matches Some((v, ey, ky))
                && u matches Val::Int(n) && v matches Val::Int(c) && ({
                    let (i, j) = (ctcore::sem::ival(it, n), ctcore::sem::ival(it, c));
                    let e: int = if cop is Add { i + j } else if cop is Sub { i - j } else { i * j };
                    w == Val::Tup(seq![Val::Int(binop(cop, it, n, c)), Val::Int(if in_range(it, e) { 0u128 } else { 1u128 })])
                        && ev == ex + ey
                })),
{
    hide(eval_op);
}

proof fn lemma_checked_case(m: MirCrate, b: Body, fr: Frame, op: mir::BinOp, x: Operand, y: Operand, cop: BinOp, it: IntTy, w: u8,
    u: u64, v: u64, r: u64, f: u64)
    requires
        (op is Add && cop is Add) || (op is Sub && cop is Sub) || (op is Mul && cop is Mul),
        op_ty(m, b, x) matches Some(t) && int_ty(m, t) == Some(it), ctcore::sem::bits(it) == w,
        eval_op(m, fr, x) matches Some((z, e, k)) ==> z == Val::Int(u as u128) && e == Seq::<Event>::empty(),
        eval_op(m, fr, y) matches Some((z, e, k)) ==> z == Val::Int(v as u128) && e == Seq::<Event>::empty(),
        binop(cop, it, u as u128, v as u128) == r, f == b2u(!in_range(it, exact(cop, it, u, v))),
    ensures
        eval_rv(m, b, fr, Rvalue::CheckedBinaryOp(op, x, y)) matches Some((z, ev, k)) ==>
            z == Val::Tup(seq![Val::Int(r as u128), Val::Int(f as u128)]) && ev == Seq::<Event>::empty(),
{
    hide(eval_op);
    lemma_rv_checked(m, b, fr, op, x, y, cop, it);
    assert(Seq::<Event>::empty() + Seq::<Event>::empty() =~= Seq::<Event>::empty());
}

#[verifier::spinoff_prover]
fn e_checked(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, op: &mir::BinOp, x: &Operand, y: &Operand)
    -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv == Rvalue::CheckedBinaryOp(*op, *x, *y),
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    hide(val);
    hide(eval_op);
    hide(eval_rv);
    hide(sflag_val);
    hide(in_w);
    hide(in_range);
    hide(exact);
    let ghost a0 = *a;
    let cop = match op { mir::BinOp::Add => BinOp::Add, mir::BinOp::Sub => BinOp::Sub, mir::BinOp::Mul => BinOp::Mul, _ => return None };
    let (o, p) = match x_int_ops(m, tb, b, a, f, x, y) { Some(v) => v, None => return None };
    let sg = is_signed(&o.it);
    let ghost a1 = *a;
    let y1 = tr(a, o.w, p.raw);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); }
    let t = match t_binop(a, &cop, &o.it, o.w, o.low, y1) { Some(t) => t, None => return None };
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); }
    let r = if sg { t_soverflow(a, &cop, &o.it, o.w, o.low, y1, t) } else { t_overflow(a, &cop, &o.it, o.w, o.low, y1, t) };
    let fl = match r { Some(t) => t, None => return None };
    let vs = vec![SV::Int(t), SV::Int(fl)];
    let v = SV::Tup(vs);
    proof {
        lemma_ext(a1, *a);
        lemma_ext(a2, *a);
        lemma_ext(a3, *a);
        assert(sv_in(a.ns@, v)) by {
            assert forall|i: int| 0 <= i < vs@.len() implies sv_in(a.ns@, #[trigger] vs@[i]) by {}
        }
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies
            (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((w, evs, k))
                ==> (w == sval(a.ns@, q, v) && evs == opt_ev(a.ns@, q, None))) by {
            let (u, c) = (val(a1.ns@, q, o.raw), val(a1.ns@, q, p.raw));
            let fr = sframe(a0.ns@, q, *f);
            lemma_rv_checked(*m, *b, fr, *op, *x, *y, cop, o.it);
            assert(eval_op(*m, fr, *x) is Some && eval_op(*m, fr, *y) is Some);
            assert(val(a2.ns@, q, o.low) == u as nat % md(o.w) && val(a2.ns@, q, y1) == c as nat % md(o.w));
            assert(val(a3.ns@, q, o.low) == u as nat % md(o.w) && val(a3.ns@, q, y1) == c as nat % md(o.w));
            assert(val(a.ns@, q, t) == val(a3.ns@, q, t));
            let (rt, rf) = (val(a.ns@, q, t), val(a.ns@, q, fl));
            assert(binop(cop, o.it, u as u128, c as u128) == rt);
            let (lu, lc) = (val(a3.ns@, q, o.low), val(a3.ns@, q, y1));
            assert(rf == if sg { sflag_val(cop, o.w, lu, lc, rt) } else { b2u(!in_w(cop, o.it, o.w, u, c)) });
            lemma_over(cop, o.it, o.w, u, c, lu, lc, rt);
            lemma_checked_case(*m, *b, sframe(a0.ns@, q, *f), *op, *x, *y, cop, o.it, o.w, u, c, rt, rf);
            lemma_sval_agg(a.ns@, q, v);
            assert(svals(a.ns@, q, vs@) =~= seq![Val::Int(rt as u128), Val::Int(rf as u128)]);
        }
    }
    Some((v, None))
}

/// Either flag is "the exact result is out of range".
#[verifier::spinoff_prover]
pub proof fn lemma_over(op: BinOp, it: IntTy, w: u8, u: u64, v: u64, p: u64, s: u64, r: u64)
    requires
        w_ok(w), ctcore::sem::bits(it) == w, binop(op, it, u as u128, v as u128) == r,
        ctcore::sem::signed(it) ==> w != 1 && (op is Add || op is Sub) && p == u as nat % md(w) && s == v as nat % md(w),
    ensures
        (if ctcore::sem::signed(it) { sflag_val(op, w, p, s, r) } else { b2u(!in_w(op, it, w, u, v)) }) == b2u(!in_range(it, exact(op, it, u, v))),
{
    hide(sflag_val);
    hide(ctcore::sem::ival);
    if ctcore::sem::signed(it) {
        lemma_sflag(op, it, w, u, v, p, s, r);
        lemma_half(w);
    } else {
        lemma_in_range(op, it, w, u, v);
    }
}

proof fn lemma_half(w: u8)
    requires w_ok(w), w != 1,
    ensures vstd::arithmetic::power2::pow2((w - 1) as nat) == md(w) / 2,
{
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::power2::lemma_pow2_unfold(w as nat);
}

/// The exact result of a checked operator.
pub open spec fn exact(op: BinOp, it: IntTy, u: u64, v: u64) -> int {
    let (i, j) = (ctcore::sem::ival(it, u as u128), ctcore::sem::ival(it, v as u128));
    if op is Add { i + j } else if op is Sub { i - j } else { i * j }
}

/// `in_w` is `in_range` of the exact result.
proof fn lemma_in_range(op: BinOp, it: IntTy, w: u8, u: u64, v: u64)
    requires ctcore::sem::bits(it) == w, !ctcore::sem::signed(it),
    ensures in_w(op, it, w, u, v) == in_range(it, exact(op, it, u, v)),
{
}

proof fn lemma_meta(m: MirCrate, b: Body, fr: Frame, x: Operand, vs: Seq<Val>)
    requires eval_op(m, fr, x) matches Some((w, e, k)) ==> e == Seq::<Event>::empty() && w == Val::Shr(Box::new(Val::Arr(vs))),
    ensures
        eval_rv(m, b, fr, Rvalue::UnaryOp(mir::UnOp::PtrMetadata, x)) matches Some((w, evs, k))
            ==> w == Val::Int(vs.len() as u128) && evs == Seq::<Event>::empty(),
{
}

/// `PtrMetadata` of a slice reference: the length.
fn e_meta(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, x: &Operand)
    -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv == Rvalue::UnaryOp(mir::UnOp::PtrMetadata, *x),
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    let ghost a0 = *a;
    let v = match e_op(m, tb, a, f, x) { Some(v) => v, None => return None };
    let ghost a1 = *a;
    let n = match crate::tv_mir_agg::shr_n(a, &v) { Some(n) => n, None => return None };
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies
            (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((w, evs, k))
                ==> (w == sval(a.ns@, q, SV::Int(n)) && evs == opt_ev(a.ns@, q, None))) by {
            let fr = sframe(a0.ns@, q, *f);
            let cur = sval(a.ns@, q, v);
            lemma_sval_ext(a1, *a, q, v);
            assert(cur is Shr);
            assert(cur == Val::Shr(Box::new(Val::Arr(cur->Shr_0->Arr_0))));
            lemma_meta(*m, *b, fr, *x, cur->Shr_0->Arr_0);
        }
    }
    Some((SV::Int(n), None))
}

fn e_un(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, op: &mir::UnOp, x: &Operand)
    -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv == Rvalue::UnaryOp(*op, *x),
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    let ghost a0 = *a;
    if let mir::UnOp::PtrMetadata = op {
        return e_meta(m, tb, b, a, f, Ghost(rv), x);
    }
    let neg = match op { mir::UnOp::Not => false, mir::UnOp::Neg => true, _ => return None };
    let o = match x_int_op(m, tb, b, a, f, x) { Some(v) => v, None => return None };
    let ghost a1 = *a;
    let t = t_unop(a, neg, &o.it, o.w, o.low);
    proof {
        lemma_ext(a1, *a);
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies
            (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((v, evs, k))
                ==> (v == sval(a.ns@, q, SV::Int(t)) && evs == opt_ev(a.ns@, q, None))) by {
            let fr = sframe(a0.ns@, q, *f);
            assert(eval_op(*m, fr, *x) is Some);
            let u = val(a1.ns@, q, o.raw);
            assert(val(a1.ns@, q, o.low) == u as nat % md(o.w));
            assert(unop(un_op(neg), o.it, u as u128) == val(a.ns@, q, t));
        }
    }
    Some((SV::Int(t), None))
}

fn e_cast(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, x: &Operand, to: Ty)
    -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv == Rvalue::Cast(CastKind::IntToInt, *x, to),
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    let ghost a0 = *a;
    let tt = match t_int_ty(m, tb, to) { Some(t) => t, None => return None };
    let wt = match width(&tt) { Some(w) => w, None => return None };
    let o = match x_int_op(m, tb, b, a, f, x) { Some(v) => v, None => return None };
    let ghost a1 = *a;
    let t = t_cast(a, &o.it, o.w, &tt, wt, o.low);
    proof {
        lemma_ext(a1, *a);
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies
            (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((v, evs, k))
                ==> (v == sval(a.ns@, q, SV::Int(t)) && evs == opt_ev(a.ns@, q, None))) by {
            let fr = sframe(a0.ns@, q, *f);
            assert(eval_op(*m, fr, *x) is Some);
            let u = val(a1.ns@, q, o.raw);
            assert(val(a1.ns@, q, o.low) == u as nat % md(o.w));
            assert(cast(o.it, tt, u as u128) == val(a.ns@, q, t));
        }
    }
    Some((SV::Int(t), None))
}

/// The first operands' values.
pub fn e_ops(m: &MirCrate, tb: &Tabs, a: &mut Arena, f: &SF, ops: &Vec<Operand>) -> (r: Option<Vec<SV>>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some(vs) ==> vs@.len() == ops@.len() && svs_in(final(a).ns@, vs@) && forall|q: Rho|
            (#[trigger] eval_ops(*m, sframe(old(a).ns@, q, *f), ops@, ops@.len())) matches Some((ws, e, k))
                ==> e == Seq::<Event>::empty() && ws == svals(final(a).ns@, q, vs@),
{
    let ghost a0 = *a;
    let mut r: Vec<SV> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert forall|q: Rho| #[trigger] svals(a.ns@, q, r@) == Seq::<Val>::empty() by { assert(svals(a.ns@, q, r@) =~= Seq::<Val>::empty()); }
    }
    while i < ops.len()
        invariant
            a0 == *old(a), tabs_ok(*m, *tb), a.wf(), ext(a0, *a), a0.wf(), sf_in(a0.ns@, *f), i <= ops@.len(), r@.len() == i, svs_in(a.ns@, r@),
            forall|q: Rho| (#[trigger] eval_ops(*m, sframe(a0.ns@, q, *f), ops@, i as nat)) matches Some((ws, e, k))
                ==> e == Seq::<Event>::empty() && ws == svals(a.ns@, q, r@),
        decreases ops.len() - i,
    {
        let ghost a1 = *a;
        let ghost r1 = r@;
        proof { lemma_sframe_ext(a0, a1, *f); }
        let x = e_op(m, tb, a, f, &ops[i]);
        proof {
            assert forall|k: int| 0 <= k < a0.ns@.len() implies a0.ns@[k] == #[trigger] a.ns@[k] by { assert(a0.ns@[k] == a1.ns@[k]); }
        }
        let v = match x { Some(v) => v, None => return None };
        r.push(v);
        proof {
            assert forall|k: int| 0 <= k < r@.len() implies sv_in(a.ns@, #[trigger] r@[k]) by {
                if k < i { assert(sv_in(a1.ns@, r1[k])); lemma_sval_ext(a1, *a, arbitrary(), r1[k]); }
            }
            assert forall|q: Rho| true implies ((#[trigger] eval_ops(*m, sframe(a0.ns@, q, *f), ops@, (i + 1) as nat)) matches Some((ws, e, k))
                ==> e == Seq::<Event>::empty() && ws == svals(a.ns@, q, r@)) by {
                assert(sframe(a1.ns@, q, *f) == sframe(a0.ns@, q, *f));
                assert forall|k: int| 0 <= k < r1.len() implies sval(a.ns@, q, r1[k]) == sval(a1.ns@, q, #[trigger] r1[k]) by {
                    assert(sv_in(a1.ns@, r1[k]));
                    lemma_sval_ext(a1, *a, q, r1[k]);
                }
                assert(svals(a.ns@, q, r@) =~= svals(a1.ns@, q, r1).push(sval(a.ns@, q, v)));
                match eval_ops(*m, sframe(a0.ns@, q, *f), ops@, i as nat) {
                    Some((ws, e, k)) => match eval_op(*m, sframe(a1.ns@, q, *f), ops@[i as int]) {
                        Some((w, e2, k2)) => {
                            assert(e2 == Seq::<Event>::empty() && w == sval(a.ns@, q, v));
                        },
                        None => {},
                    },
                    None => {},
                }
                assert(Seq::<Event>::empty() + Seq::<Event>::empty() =~= Seq::<Event>::empty());
            }
        }
        i += 1;
    }
    Some(r)
}

fn e_agg(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, ak: &AggregateKind, ops: &Vec<Operand>)
    -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv matches Rvalue::Aggregate(k, o) && k == *ak && o@ == ops@,
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    let ghost a0 = *a;
    let var: Option<usize> = match ak {
        AggregateKind::Tuple => None,
        AggregateKind::Adt(_, var, _, _, None) => Some(*var),
        _ => return None,
    };
    let vs = match e_ops(m, tb, a, f, ops) { Some(v) => v, None => return None };
    let ghost s = vs@;
    let v = match var { None => SV::Tup(vs), Some(k) => SV::Adt(k, vs) };
    proof {
        assert(sv_in(a.ns@, v)) by { assert forall|i: int| 0 <= i < s.len() implies sv_in(a.ns@, #[trigger] s[i]) by {} }
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((w, evs, k)) ==> (w == sval(a.ns@, q, v) && evs == opt_ev(a.ns@, q, None))) by {
            lemma_sval_agg(a.ns@, q, v);
            assert(eval_ops(*m, sframe(a0.ns@, q, *f), ops@, ops@.len()) is Some);
        }
    }
    Some((v, None))
}

fn e_discr(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, p: &Place)
    -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv == Rvalue::Discriminant(*p),
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    let ghost a0 = *a;
    let t = match t_place_ty(m, tb, b, p) { Some(t) => t, None => return None };
    let row = match t_adt_row(m, tb, t) { Some(r) => r, None => return None };
    let v = match e_read(Ghost(a.ns@), f, p) { Some(v) => v, None => return None };
    let ghost v0 = v;
    let (d, k): (u128, Ghost<Option<nat>>) = match row.kind {
        AdtKind::Struct => (0, Ghost(None)),
        AdtKind::Enum => {
            let k: usize = match &v {
                SV::Adt(k, _) => *k,
                SV::C(CVal::Adt(k, _)) => *k,
                _ => return None,
            };
            if k >= row.variants.len() { return None; }
            match row.variants[k].discr { Some(d) => (d, Ghost(Some(k as nat))), None => return None }
        },
        _ => return None,
    };
    let r = if d <= u64::MAX as u128 { SV::Int(konst(a, d as u64)) } else { SV::C(CVal::Int(d)) };
    proof {
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((w, evs, n)) ==> (w == sval(a.ns@, q, r) && evs == opt_ev(a.ns@, q, None))) by {
            let fr = sframe(a0.ns@, q, *f);
            assert(read_place(fr, *p) == Some((sval(a0.ns@, q, v0), Seq::<Event>::empty())));
            match v0 {
                SV::C(c) => lemma_cv(c),
                _ => lemma_sval_agg(a0.ns@, q, v0),
            }
            assert(sval(a.ns@, q, r) == Val::Int(d));
        }
    }
    Some((r, None))
}

/// `Use` of an element of a slice or array: the only read with an event.
fn e_use_index(m: &MirCrate, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, x: &Operand, p: &Place)
    -> (r: Option<(SV, Option<SE>)>)
    requires old(a).wf(), sf_in(old(a).ns@, *f), indexed(*p), *x == Operand::Copy(*p) || *x == Operand::Move(*p),
        rv matches Rvalue::Use(y, _) && y == *x,
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    let ghost a0 = *a;
    let (v, e) = match e_index(a, f, p) { Some(x) => x, None => return None };
    proof {
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies
            (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((w, evs, n)) ==> (w == sval(a.ns@, q, v) && evs == opt_ev(a.ns@, q, e))) by {
            let fr = sframe(a0.ns@, q, *f);
            assert(eval_op(*m, fr, *x) is Some);
            assert(read_place(fr, *p) is Some);
            assert(eval_place(fr, *p) is Some);
        }
    }
    Some((v, e))
}

/// `Use`, `Ref`, `Len` and `CopyForDeref`: the value read.
fn e_copy(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, rv: &Rvalue) -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f),
    ensures rv_done(*m, *b, *rv, *old(a), *f, *final(a), r),
{
    let ghost a0 = *a;
    match rv {
        Rvalue::Use(x, _) => {
            if let Operand::Copy(p) | Operand::Move(p) = x {
                if x_indexed(p) { return e_use_index(m, b, a, f, Ghost(*rv), x, p); }
            }
            let v = match e_op(m, tb, a, f, x) { Some(v) => v, None => return None };
            proof {
                assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv)) is Some implies (eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv) matches Some((w, evs, n)) ==> (w == sval(a.ns@, q, v) && evs == opt_ev(a.ns@, q, None))) by {
                    assert(eval_op(*m, sframe(a0.ns@, q, *f), *x) is Some);
                }
            }
            Some((v, None))
        },
        Rvalue::Ref(_, BorrowKind::Shared, p) => {
            let v = match e_read(Ghost(a.ns@), f, p) { Some(v) => v, None => return None };
            let r = SV::Shr(Box::new(v));
            proof {
                assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv)) is Some implies (eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv) matches Some((w, evs, n)) ==> (w == sval(a.ns@, q, r) && evs == opt_ev(a.ns@, q, None))) by {
                    assert(eval_place(sframe(a0.ns@, q, *f), *p) is Some);
                }
            }
            Some((r, None))
        },
        Rvalue::Ref(_, BorrowKind::Mut { .. }, p) => {
            let v = match crate::tv_mir_loc::e_mut_ref(Ghost(a.ns@), f, p) { Some(v) => v, None => return None };
            proof {
                assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv)) is Some implies (eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv) matches Some((w, evs, n)) ==> (w == sval(a.ns@, q, v) && evs == opt_ev(a.ns@, q, None))) by {
                    assert(eval_place(sframe(a0.ns@, q, *f), *p) is Some);
                }
            }
            Some((v, None))
        },
        Rvalue::Len(p) => {
            let v = match e_read(Ghost(a.ns@), f, p) { Some(v) => v, None => return None };
            let n = match crate::tv_mir_agg::arr_n(a, &v) { Some(n) => n, None => return None };
            proof {
                assert forall|q: Rho| #[trigger] sval(a.ns@, q, v) == sval(a0.ns@, q, v) by { lemma_sval_ext(a0, *a, q, v); }
                assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv)) is Some implies (eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv) matches Some((w, evs, k)) ==> (w == sval(a.ns@, q, SV::Int(n)) && evs == opt_ev(a.ns@, q, None))) by {
                    assert(eval_place(sframe(a0.ns@, q, *f), *p) is Some);
                    assert(sval(a.ns@, q, v) is Arr);
                }
            }
            Some((SV::Int(n), None))
        },
        Rvalue::CopyForDeref(p) => {
            let v = match e_read(Ghost(a.ns@), f, p) { Some(v) => v, None => return None };
            proof {
                assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv)) is Some implies (eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv) matches Some((w, evs, n)) ==> (w == sval(a.ns@, q, v) && evs == opt_ev(a.ns@, q, None))) by {
                    assert(eval_place(sframe(a0.ns@, q, *f), *p) is Some);
                }
            }
            Some((v, None))
        },
        _ => None,
    }
}

pub fn e_rv(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, rv: &Rvalue) -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f),
    ensures rv_done(*m, *b, *rv, *old(a), *f, *final(a), r),
{
    if crate::tv_mir_wide::is_wide(m, tb, b, rv) { return crate::tv_mir_wide::w_rv(m, tb, b, a, f, rv); }
    match rv {
        Rvalue::BinaryOp(op, x, y) => e_bin(m, tb, b, a, f, Ghost(*rv), op, x, y),
        Rvalue::CheckedBinaryOp(op, x, y) => e_checked(m, tb, b, a, f, Ghost(*rv), op, x, y),
        Rvalue::UnaryOp(op, x) => e_un(m, tb, b, a, f, Ghost(*rv), op, x),
        Rvalue::Cast(CastKind::IntToInt, x, to) => e_cast(m, tb, b, a, f, Ghost(*rv), x, *to),
        Rvalue::Aggregate(AggregateKind::Array(_), ops) => crate::tv_mir_agg::e_arr(m, tb, b, a, f, Ghost(*rv), ops),
        Rvalue::Repeat(x, c) => crate::tv_mir_agg::e_repeat(m, tb, b, a, f, Ghost(*rv), x, c),
        Rvalue::Cast(ck, x, _) => crate::tv_mir_agg::e_keep(m, tb, b, a, f, Ghost(*rv), ck, x),
        Rvalue::Aggregate(ak, ops) => e_agg(m, tb, b, a, f, Ghost(*rv), ak, ops),
        Rvalue::Discriminant(p) => e_discr(m, tb, b, a, f, Ghost(*rv), p),
        _ => e_copy(m, tb, b, a, f, rv),
    }
}

// ---- statements ----

/// What `exec_stmt` gave, over the symbolic frames: `f1` and the one event `e`.
pub open spec fn stmt_sim(m: MirCrate, b: Body, s: Statement, a0: Arena, f0: SF, a1: Arena, f1: SF, e: Option<SE>) -> bool {
    forall|q: Rho| (#[trigger] exec_stmt(m, b, sframe(a0.ns@, q, f0), s)) matches Some((f2, ev, k))
        ==> f2 == sframe(a1.ns@, q, f1) && ev == opt_ev(a1.ns@, q, e)
}

pub open spec fn stmt_done(m: MirCrate, b: Body, s: Statement, a0: Arena, f0: SF, a1: Arena, f1: SF, r: Option<Option<SE>>) -> bool {
    &&& a1.wf() && ext(a0, a1)
    &&& r matches Some(e) ==> sf_in(a1.ns@, f1) && opt_in(a1.ns@, e) && stmt_sim(m, b, s, a0, f0, a1, f1, e)
}

fn e_assign(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &mut SF, Ghost(s): Ghost<Statement>, p: &Place, rv: &Rvalue)
    -> (r: Option<Option<SE>>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *old(f)), s.kind == StatementKind::Assign(*p, *rv),
    ensures stmt_done(*m, *b, s, *old(a), *old(f), *final(a), *final(f), r),
{
    let ghost a0 = *a;
    let ghost f0 = *f;
    let (v, e) = match e_rv(m, tb, b, a, f, rv) { Some(x) => x, None => return None };
    let ghost a1 = *a;
    proof { lemma_sframe_ext(a0, a1, f0); }
    if x_indexed(p) {
        // one event a statement: the rvalue's or the index's
        if e.is_some() { return None; }
        let ev = match crate::tv_mir_agg::e_write_index(a, f, p, v) { Some(ev) => ev, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|q: Rho| (#[trigger] exec_stmt(*m, *b, sframe(a0.ns@, q, f0), s)) is Some implies (exec_stmt(*m, *b, sframe(a0.ns@, q, f0), s) matches Some((f2, es, k)) ==> (f2 == sframe(a.ns@, q, *f) && es == opt_ev(a.ns@, q, ev))) by {
                reveal(exec_stmt);
                let fr = sframe(a0.ns@, q, f0);
                assert(sframe(a1.ns@, q, f0) == fr);
                assert(eval_rv(*m, *b, fr, *rv) is Some);
                assert(eval_place(fr, *p) is Some);
                assert(Seq::<Event>::empty() + opt_ev(a.ns@, q, ev) =~= opt_ev(a.ns@, q, ev));
            }
        }
        return Some(ev);
    }
    if !e_write(Ghost(a.ns@), f, p, v) { return None; }
    proof {
        assert forall|q: Rho| (#[trigger] exec_stmt(*m, *b, sframe(a0.ns@, q, f0), s)) is Some implies (exec_stmt(*m, *b, sframe(a0.ns@, q, f0), s) matches Some((f2, ev, k)) ==> (f2 == sframe(a.ns@, q, *f) && ev == opt_ev(a.ns@, q, e))) by {
            reveal(exec_stmt);
            let fr = sframe(a0.ns@, q, f0);
            assert(sframe(a1.ns@, q, f0) == fr);
            assert(eval_rv(*m, *b, fr, *rv) is Some);
            assert(eval_place(fr, *p) is Some);
            assert(opt_ev(a.ns@, q, e) + Seq::<Event>::empty() =~= opt_ev(a.ns@, q, e));
        }
    }
    Some(e)
}

fn e_set_discr(m: &MirCrate, b: &Body, a: &Arena, f: &mut SF, Ghost(s): Ghost<Statement>, p: &Place, k: usize) -> (r: Option<Option<SE>>)
    requires a.wf(), sf_in(a.ns@, *old(f)), s.kind == (StatementKind::SetDiscriminant { place: *p, variant_index: k }),
    ensures stmt_done(*m, *b, s, *a, *old(f), *a, *final(f), r),
{
    let ghost f0 = *f;
    let v = match e_read(Ghost(a.ns@), f, p) { Some(v) => v, None => return None };
    let w = match &v {
        SV::Adt(_, vs) => SV::Adt(k, sv_clone_vec(vs)),
        _ => return None,
    };
    proof {
        let (vs, ws) = (v->Adt_1, w->Adt_1);
        assert(sv_in(a.ns@, w)) by {
            assert forall|i: int| 0 <= i < ws@.len() implies sv_in(a.ns@, #[trigger] ws@[i]) by {
                assert(sv_in(a.ns@, vs@[i]));
                assert(sv_same(vs@[i], ws@[i]));
            }
        }
    }
    if !e_write(Ghost(a.ns@), f, p, w) { return None; }
    proof {
        let (vs, ws) = (v->Adt_1, w->Adt_1);
        assert forall|q: Rho| (#[trigger] exec_stmt(*m, *b, sframe(a.ns@, q, f0), s)) is Some implies (exec_stmt(*m, *b, sframe(a.ns@, q, f0), s) matches Some((f2, ev, n)) ==> (f2 == sframe(a.ns@, q, *f) && ev == opt_ev(a.ns@, q, None))) by {
            reveal(exec_stmt);
            let fr = sframe(a.ns@, q, f0);
            lemma_sval_agg(a.ns@, q, v);
            lemma_sval_agg(a.ns@, q, w);
            assert forall|i: int| 0 <= i < vs@.len() implies sval(a.ns@, q, #[trigger] ws@[i]) == sval(a.ns@, q, vs@[i]) by {
                assert(sv_same(vs@[i], ws@[i]));
            }
            assert(svals(a.ns@, q, ws@) =~= svals(a.ns@, q, vs@));
            assert(eval_place(fr, *p) is Some);
        }
    }
    Some(None)
}

pub fn e_stmt(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &mut SF, s: &Statement) -> (r: Option<Option<SE>>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *old(f)),
    ensures stmt_done(*m, *b, *s, *old(a), *old(f), *final(a), *final(f), r),
{
    match &s.kind {
        StatementKind::Assign(p, rv) => e_assign(m, tb, b, a, f, Ghost(*s), p, rv),
        StatementKind::SetDiscriminant { place, variant_index } => e_set_discr(m, b, a, f, Ghost(*s), place, *variant_index),
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop | StatementKind::FakeRead(_, _)
        | StatementKind::PlaceMention(_) | StatementKind::AscribeUserType { .. } | StatementKind::Coverage(_)
        | StatementKind::ConstEvalCounter => {
            proof {
                assert forall|q: Rho| (#[trigger] exec_stmt(*m, *b, sframe(a.ns@, q, *f), *s)) is Some implies (exec_stmt(*m, *b, sframe(a.ns@, q, *f), *s) matches Some((f2, ev, n)) ==> (f2 == sframe(a.ns@, q, *f) && ev == opt_ev(a.ns@, q, None))) by {
                    reveal(exec_stmt);
                }
            }
            Some(None)
        },
        _ => None,
    }
}

} // verus!
