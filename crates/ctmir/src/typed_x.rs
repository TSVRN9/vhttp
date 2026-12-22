//! The checker of `typed::typed_in`: exec mirrors of its rules, each one-way (`true`, or the type it returns, is the
//! spec's; it may refuse more). `typed_root` runs them on every body of a translated root and gives `stuck_ub`: a run
//! from well-typed arguments ends in `Out::Stuck` only if it met UB (`theorem_typed`). The initialized sets come from an
//! unverified forward pass (`flow`), and are checked, not trusted. Nothing here is trusted: what `stuck_ub` means rests on
//! `sem`'s and `ub`'s definitions and on the dump.
use crate::eval::{int_fits, x_wt_rec, Halt};
use crate::eval_const::{e_const_val, e_unit_like, t_has_arr};
use crate::eval_run::x_mut_free;
use crate::eval_tab::*;
use crate::look::{x_std_model, x_tfuel};
use crate::lower::FnInfo;
#[cfg(verus_keep_ghost)]
use crate::lower_fn::*;
#[cfg(verus_keep_ghost)]
use crate::rel::{lowers, marks};
use crate::mir::*;
use crate::policy::{has_exec, Policy};
#[cfg(verus_keep_ghost)]
use crate::policy::{cpol, lemma_set_of};
#[cfg(verus_keep_ghost)]
use crate::sem::*;
use crate::sem::StdFn;
#[cfg(verus_keep_ghost)]
use crate::sim_entry::wt_args;
#[cfg(verus_keep_ghost)]
use crate::typed::*;
#[cfg(verus_keep_ghost)]
use crate::ub::*;
use ctcore::syntax::{BinOp as COp, IntTy as CTy};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{bits, Val};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ types

pub fn ity_eq(a: &CTy, b: &CTy) -> (r: bool)
    ensures r == (*a == *b),
{
    match (a, b) {
        (CTy::U8, CTy::U8) | (CTy::U16, CTy::U16) | (CTy::U32, CTy::U32) | (CTy::U64, CTy::U64) | (CTy::U128, CTy::U128)
        | (CTy::Usize, CTy::Usize) | (CTy::I8, CTy::I8) | (CTy::I16, CTy::I16) | (CTy::I32, CTy::I32) | (CTy::I64, CTy::I64)
        | (CTy::I128, CTy::I128) | (CTy::Isize, CTy::Isize) | (CTy::Bool, CTy::Bool) => true,
        _ => false,
    }
}

/// `t`'s integer type is `it`.
fn x_is_int(m: &MirCrate, tb: &Tabs, t: Ty, it: &CTy) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r == (int_ty(*m, t) == Some(*it)),
{
    match t_int_ty(m, tb, t) { Some(x) => ity_eq(&x, it), None => false }
}

fn x_structural(m: &MirCrate, tb: &Tabs, t: Ty) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> structural(*m, t),
{
    let tf = match x_tfuel(m) { Some(f) => f, None => return false };
    match e_unit_like(m, tb, t, tf, true) { Ok(_) => t_has_arr(m, tb, t, tf), Err(Halt::Panic) => true, Err(_) => false }
}

fn x_unit_ok(m: &MirCrate, tb: &Tabs, t: Ty) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> unit_ok(*m, t),
{
    let tf = match x_tfuel(m) { Some(f) => f, None => return false };
    match e_unit_like(m, tb, t, tf, true) { Ok(_) => !t_has_arr(m, tb, t, tf), Err(_) => false }
}

fn x_field_ty(m: &MirCrate, tb: &Tabs, t: Ty, var: Option<usize>, i: usize) -> (r: Option<Ty>)
    requires tabs_ok(*m, *tb),
    ensures r == field_ty(*m, t, onat(var), i as nat),
{
    match t_rigid(m, tb, t) {
        Some(RigidTy::Tuple(ts)) => if var.is_none() && i < ts.len() { Some(ts[i]) } else { None },
        Some(RigidTy::Adt(_, _)) => match t_adt_row(m, tb, t) {
            Some(a) => {
                let k = match var { Some(k) => k, None => 0 };
                if a.is_box { None }
                else if t_vec_elem(m, tb, t).is_none() && (var.is_some() || a.variants.len() == 1) && k < a.variants.len() && i < a.variants[k].fields.len() {
                    Some(a.variants[k].fields[i])
                } else { None }
            },
            None => None,
        },
        _ => None,
    }
}

fn x_elem_ty(m: &MirCrate, tb: &Tabs, t: Ty) -> (r: Option<Ty>)
    requires tabs_ok(*m, *tb),
    ensures r == elem_ty(*m, t),
{
    match t_rigid(m, tb, t) { Some(RigidTy::Array(e, _)) => Some(*e), Some(RigidTy::Slice(e)) => Some(*e), _ => None }
}

fn x_slice_ref(m: &MirCrate, tb: &Tabs, t: Ty) -> (r: Option<Ty>)
    requires tabs_ok(*m, *tb),
    ensures r == slice_ref(*m, t),
{
    match t_rigid(m, tb, t) {
        Some(RigidTy::Ref(_, p, Mutability::Not)) => match t_rigid(m, tb, *p) { Some(RigidTy::Slice(e)) => Some(*e), _ => None },
        _ => None,
    }
}

fn x_seq_ref(m: &MirCrate, tb: &Tabs, t: Ty) -> (r: Option<Ty>)
    requires tabs_ok(*m, *tb),
    ensures r is Some ==> r == seq_ref(*m, t),
{
    match t_rigid(m, tb, t) {
        Some(RigidTy::Ref(_, p, Mutability::Not)) => match x_elem_ty(m, tb, *p) {
            Some(e) => Some(e),
            None => if x_structural(m, tb, *p) { t_vec_elem(m, tb, *p) } else { None },
        },
        _ => None,
    }
}

fn x_discr_t(m: &MirCrate, tb: &Tabs, q: Ty, it: &CTy) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> discr_t(*m, q, *it),
{
    if !matches!(t_rigid(m, tb, q), Some(RigidTy::Adt(_, _))) || t_vec_elem(m, tb, q).is_some() { return false; }
    let a = match t_adt_row(m, tb, q) { Some(a) => a, None => return false };
    if a.is_box || !matches!(a.kind, AdtKind::Enum) { return false; }
    let mut k: usize = 0;
    while k < a.variants.len()
        invariant
            k <= a.variants@.len(),
            forall|j: int| 0 <= j < k ==> ((#[trigger] a.variants@[j]).discr matches Some(d) && (d as nat) < pow2(bits(*it))),
        decreases a.variants.len() - k,
    {
        match a.variants[k].discr { Some(d) => if !int_fits(it, d) { return false; }, None => return false }
        k += 1;
    }
    true
}

// ------------------------------------------------------------------ places and operands

/// Local `k` is marked in `ini`.
fn x_ini(ini: &Vec<bool>, k: usize) -> (r: bool)
    ensures r == marks(ini@).contains(k as nat),
{
    proof { lemma_marks(ini@, k as nat); }
    k < ini.len() && ini[k]
}

pub open spec fn stn(st: (Ty, Option<usize>)) -> (Ty, Option<nat>) { (st.0, onat(st.1)) }

fn x_pstep(m: &MirCrate, tb: &Tabs, b: &Body, ini: &Vec<bool>, st: (Ty, Option<usize>), e: &ProjectionElem) -> (r: Option<(Ty, Option<usize>)>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(s2) ==> pstep(*m, *b, marks(ini@), stn(st), *e) == Some(stn(s2)),
{
    let (t, var) = st;
    match e {
        ProjectionElem::Deref => match t_rigid(m, tb, t) {
            Some(RigidTy::Ref(_, p, _)) => if var.is_some() || matches!(t_rigid(m, tb, *p), Some(RigidTy::Str)) { None } else { Some((*p, None)) },
            _ => None,
        },
        ProjectionElem::Field(i, ft) => match x_field_ty(m, tb, t, var, *i) {
            Some(f) => if f == *ft && x_structural(m, tb, t) { Some((f, None)) } else { None },
            None => None,
        },
        ProjectionElem::Index(x) => {
            if var.is_some() || *x >= b.locals.len() || !x_ini(ini, *x) { return None; }
            let xt = b.locals[*x].ty;
            if t_is_mut_ref(m, tb, xt) || t_int_ty(m, tb, xt).is_none() { return None; }
            match x_elem_ty(m, tb, t) { Some(el) => Some((el, None)), None => None }
        },
        ProjectionElem::ConstantIndex { .. } => if var.is_some() { None } else { match x_elem_ty(m, tb, t) { Some(el) => Some((el, None)), None => None } },
        ProjectionElem::Downcast(k) => if var.is_none() && matches!(t_rigid(m, tb, t), Some(RigidTy::Adt(_, _)))
            && t_vec_elem(m, tb, t).is_none() && x_structural(m, tb, t) { Some((t, Some(*k))) } else { None },
        _ => None,
    }
}

fn x_mut_par(m: &MirCrate, tb: &Tabs, b: &Body, k: usize) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r == mut_par(*m, *b, k as nat),
{
    1 <= k && k <= b.arg_count && k < b.locals.len() && t_is_mut_ref(m, tb, b.locals[k].ty)
}

fn x_place_t(m: &MirCrate, tb: &Tabs, b: &Body, ini: &Vec<bool>, p: &Place) -> (r: Option<Ty>)
    requires tabs_ok(*m, *tb),
    ensures r is Some ==> r == place_t(*m, *b, marks(ini@), *p),
{
    if p.local >= b.locals.len() { return None; }
    let t0 = b.locals[p.local].ty;
    let ok = if t_is_mut_ref(m, tb, t0) { x_mut_par(m, tb, b, p.local) && p.projection.len() > 0 } else { x_ini(ini, p.local) };
    if !ok { return None; }
    let mut st: (Ty, Option<usize>) = (t0, None);
    let mut n: usize = 0;
    while n < p.projection.len()
        invariant n <= p.projection@.len(), tabs_ok(*m, *tb), psteps(*m, *b, marks(ini@), t0, p.projection@, n as nat) == Some(stn(st)),
        decreases p.projection.len() - n,
    {
        st = x_pstep(m, tb, b, ini, st, &p.projection[n])?;
        n += 1;
    }
    if st.1.is_none() { Some(st.0) } else { None }
}

fn x_dest_t(m: &MirCrate, tb: &Tabs, b: &Body, p: &Place) -> (r: Option<Ty>)
    requires tabs_ok(*m, *tb),
    ensures r is Some ==> r == dest_t(*m, *b, *p),
{
    if p.local >= b.locals.len() { return None; }
    let t = b.locals[p.local].ty;
    if p.projection.len() == 0 { if t_is_mut_ref(m, tb, t) { None } else { Some(t) } }
    else if p.projection.len() == 1 && matches!(p.projection[0], ProjectionElem::Deref) && x_mut_par(m, tb, b, p.local) {
        t_proj_ty(m, tb, t, &ProjectionElem::Deref)
    } else { None }
}

fn x_const_t(m: &MirCrate, tb: &Tabs, c: &ConstOperand) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> const_t(*m, *c),
{
    match e_const_val(m, tb, c) { Ok((v, _)) => x_wt_rec(m, tb, c.const_.ty, &v) && x_mut_free(&v), Err(_) => false }
}

fn x_op_t(m: &MirCrate, tb: &Tabs, b: &Body, ini: &Vec<bool>, x: &Operand) -> (r: Option<Ty>)
    requires tabs_ok(*m, *tb),
    ensures r is Some ==> r == op_t(*m, *b, marks(ini@), *x),
{
    match x {
        Operand::Copy(p) => x_place_t(m, tb, b, ini, p),
        Operand::Move(p) => x_place_t(m, tb, b, ini, p),
        Operand::Constant(c) => if x_const_t(m, tb, c) { Some(c.const_.ty) } else { None },
        _ => None,
    }
}

/// The operands' types.
fn x_op_tys(m: &MirCrate, tb: &Tabs, b: &Body, ini: &Vec<bool>, xs: &Vec<Operand>) -> (r: Option<Vec<Ty>>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(ts) ==> ts@ == op_tys(*m, *b, marks(ini@), xs@)
        && forall|k: int| 0 <= k < xs@.len() ==> op_t(*m, *b, marks(ini@), #[trigger] xs@[k]) == Some(ts@[k]),
{
    let mut ts: Vec<Ty> = Vec::new();
    let mut k: usize = 0;
    while k < xs.len()
        invariant k <= xs@.len(), ts@.len() == k, tabs_ok(*m, *tb),
            forall|j: int| 0 <= j < k ==> op_t(*m, *b, marks(ini@), #[trigger] xs@[j]) == Some(ts@[j]),
        decreases xs.len() - k,
    {
        let t = x_op_t(m, tb, b, ini, &xs[k])?;
        ts.push(t);
        k += 1;
    }
    proof { assert(ts@ =~= op_tys(*m, *b, marks(ini@), xs@)); }
    Some(ts)
}

fn x_ops_t(m: &MirCrate, tb: &Tabs, b: &Body, ini: &Vec<bool>, xs: &Vec<Operand>, ts: &Vec<Ty>) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> ops_t(*m, *b, marks(ini@), xs@, ts@),
{
    let us = match x_op_tys(m, tb, b, ini, xs) { Some(us) => us, None => return false };
    if us.len() != ts.len() { return false; }
    let mut k: usize = 0;
    while k < ts.len()
        invariant k <= ts@.len(), us@.len() == ts@.len(), forall|j: int| 0 <= j < k ==> us@[j] == ts@[j],
        decreases ts.len() - k,
    {
        if us[k] != ts[k] { return false; }
        k += 1;
    }
    true
}

/// Each operand's type is `e`.
fn x_ops_all(m: &MirCrate, tb: &Tabs, b: &Body, ini: &Vec<bool>, xs: &Vec<Operand>, e: Ty) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> ops_t(*m, *b, marks(ini@), xs@, Seq::new(xs@.len(), |_i: int| e)),
{
    let us = match x_op_tys(m, tb, b, ini, xs) { Some(us) => us, None => return false };
    let mut k: usize = 0;
    while k < us.len()
        invariant k <= us@.len(), forall|j: int| 0 <= j < k ==> us@[j] == e,
        decreases us.len() - k,
    {
        if us[k] != e { return false; }
        k += 1;
    }
    true
}

// ------------------------------------------------------------------ rvalues

fn x_is_cmp(op: &BinOp) -> (r: bool)
    ensures r == is_cmp(*op),
{
    matches!(op, BinOp::Eq) || matches!(op, BinOp::Lt) || matches!(op, BinOp::Le) || matches!(op, BinOp::Ne) || matches!(op, BinOp::Ge) || matches!(op, BinOp::Gt)
}

fn x_cast_t(m: &MirCrate, tb: &Tabs, ck: &CastKind, tx: Ty, t: Ty) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> match *ck {
        CastKind::IntToInt => true,
        CastKind::PointerCoercion(PointerCoercion::Unsize) => seq_ref(*m, tx) is Some && slice_ref(*m, t) == seq_ref(*m, tx),
        CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_)) | CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_)) =>
            rigid(*m, t) matches Some(RigidTy::FnPtr(_)),
        _ => false,
    },
{
    match ck {
        CastKind::IntToInt => true,
        CastKind::PointerCoercion(PointerCoercion::Unsize) => x_same_elem(x_seq_ref(m, tb, tx), x_slice_ref(m, tb, t)),
        CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_)) | CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_)) =>
            matches!(t_rigid(m, tb, t), Some(RigidTy::FnPtr(_))),
        _ => false,
    }
}

fn x_same_elem(a: Option<Ty>, b: Option<Ty>) -> (r: bool)
    ensures r == (a is Some && a == b),
{
    match (a, b) { (Some(x), Some(y)) => x == y, _ => false }
}

fn x_agg_t(m: &MirCrate, tb: &Tabs, b: &Body, ini: &Vec<bool>, ak: &AggregateKind, xs: &Vec<Operand>, t: Ty) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> match *ak {
        AggregateKind::Array(_) => rigid(*m, t) matches Some(RigidTy::Array(e, c)) && const_usize(*m, c.id) == Some(xs@.len() as u64)
            && xs@.len() <= USZ && ops_t(*m, *b, marks(ini@), xs@, Seq::new(xs@.len(), |_i: int| e)),
        AggregateKind::Tuple => rigid(*m, t) matches Some(RigidTy::Tuple(ts)) && ops_t(*m, *b, marks(ini@), xs@, ts@),
        AggregateKind::Adt(_, k, _, _, _) => (rigid(*m, t) matches Some(RigidTy::Adt(_, _))) && vec_elem(*m, t) is None
            && (adt_row(*m, t) matches Some(a) && !a.is_box && !(a.kind is Union) && (k as nat) < a.variants@.len()
                && ops_t(*m, *b, marks(ini@), xs@, a.variants@[k as int].fields@)),
        _ => false,
    },
{
    match ak {
        AggregateKind::Array(_) => match t_rigid(m, tb, t) {
            Some(RigidTy::Array(e, c)) => match t_const_usize(m, tb, c.id) {
                Some(n) => n == xs.len() as u64 && x_ops_all(m, tb, b, ini, xs, *e),
                None => false,
            },
            _ => false,
        },
        AggregateKind::Tuple => match t_rigid(m, tb, t) { Some(RigidTy::Tuple(ts)) => x_ops_t(m, tb, b, ini, xs, ts), _ => false },
        AggregateKind::Adt(_, k, _, _, _) => matches!(t_rigid(m, tb, t), Some(RigidTy::Adt(_, _))) && t_vec_elem(m, tb, t).is_none()
            && match t_adt_row(m, tb, t) {
                Some(a) => !a.is_box && !matches!(a.kind, AdtKind::Union) && *k < a.variants.len() && x_ops_t(m, tb, b, ini, xs, &a.variants[*k].fields),
                None => false,
            },
        _ => false,
    }
}

fn x_bin_t(m: &MirCrate, tb: &Tabs, op: &BinOp, tx: Ty, t: Ty) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> int_ty(*m, t) == (if is_cmp(*op) { Some(CTy::Bool) } else { int_ty(*m, tx) }),
{
    if x_is_cmp(op) { x_is_int(m, tb, t, &CTy::Bool) } else { match t_int_ty(m, tb, tx) { Some(it) => x_is_int(m, tb, t, &it), None => false } }
}

fn x_rv_t(m: &MirCrate, tb: &Tabs, b: &Body, ini: &Vec<bool>, rv: &Rvalue, t: Ty) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> rv_t(*m, *b, marks(ini@), *rv, t),
{
    hide(op_t);
    hide(place_t);
    hide(discr_t);
    hide(seq_ref);
    hide(slice_ref);
    hide(ops_t);
    match rv {
        Rvalue::Use(x, _) => match x_op_t(m, tb, b, ini, x) { Some(u) => u == t, None => false },
        Rvalue::CopyForDeref(p) => match x_place_t(m, tb, b, ini, p) { Some(u) => u == t, None => false },
        Rvalue::BinaryOp(op, x, y) => match (x_op_t(m, tb, b, ini, x), x_op_t(m, tb, b, ini, y)) {
            (Some(tx), Some(_)) => x_bin_t(m, tb, op, tx, t),
            _ => false,
        },
        Rvalue::UnaryOp(op, x) => match x_op_t(m, tb, b, ini, x) {
            Some(tx) => if matches!(op, UnOp::PtrMetadata) { x_slice_ref(m, tb, tx).is_some() && x_is_int(m, tb, t, &CTy::Usize) }
                else { match t_int_ty(m, tb, tx) { Some(it) => x_is_int(m, tb, t, &it), None => false } },
            None => false,
        },
        Rvalue::Cast(ck, x, to) => *to == t && match x_op_t(m, tb, b, ini, x) { Some(tx) => x_cast_t(m, tb, ck, tx, t), None => false },
        Rvalue::Aggregate(ak, xs) => x_agg_t(m, tb, b, ini, ak, xs, t),
        Rvalue::Repeat(x, c) => match t_rigid(m, tb, t) {
            Some(RigidTy::Array(e, d)) => match (t_const_usize(m, tb, c.id), t_const_usize(m, tb, d.id), x_op_t(m, tb, b, ini, x)) {
                (Some(n), Some(k), Some(u)) => n == k && u == *e,
                _ => false,
            },
            _ => false,
        },
        Rvalue::Ref(_, BorrowKind::Shared, p) => match t_rigid(m, tb, t) {
            Some(RigidTy::Ref(_, q, Mutability::Not)) => match x_place_t(m, tb, b, ini, p) { Some(u) => u == *q, None => false },
            _ => false,
        },
        Rvalue::Discriminant(p) => match (x_place_t(m, tb, b, ini, p), t_int_ty(m, tb, t)) {
            (Some(q), Some(it)) => x_discr_t(m, tb, q, &it),
            _ => false,
        },
        _ => false,
    }
}

// ------------------------------------------------------------------ calls

fn x_std_t(m: &MirCrate, tb: &Tabs, f: &StdFn, ts: &Vec<Ty>, t: Ty) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> std_t(*m, *f, ts@, t),
{
    match f {
        StdFn::VecNew => ts.len() == 0 && t_vec_elem(m, tb, t).is_some(),
        StdFn::VecWithCapacity => ts.len() == 1 && t_int_ty(m, tb, ts[0]).is_some() && t_vec_elem(m, tb, t).is_some(),
        StdFn::VecFromElem => ts.len() == 2 && t_int_ty(m, tb, ts[0]).is_some() && t_int_ty(m, tb, ts[1]).is_some()
            && x_same_elem(Some(ts[0]), t_vec_elem(m, tb, t)),
        StdFn::VecAsSlice | StdFn::ArrayAsSlice => ts.len() == 1 && x_same_elem(x_seq_ref(m, tb, ts[0]), x_slice_ref(m, tb, t)),
        StdFn::VecLen => ts.len() == 1 && x_seq_ref(m, tb, ts[0]).is_some() && x_is_int(m, tb, t, &CTy::Usize),
        StdFn::VecIndex => ts.len() == 2 && t_int_ty(m, tb, ts[1]).is_some() && match t_rigid(m, tb, t) {
            Some(RigidTy::Ref(_, q, Mutability::Not)) => x_same_elem(x_seq_ref(m, tb, ts[0]), Some(*q)),
            _ => false,
        },
        StdFn::SliceSubrange => ts.len() == 3 && t_int_ty(m, tb, ts[1]).is_some() && t_int_ty(m, tb, ts[2]).is_some()
            && x_same_elem(x_seq_ref(m, tb, ts[0]), x_slice_ref(m, tb, t)),
        StdFn::SliceToVec => ts.len() == 1 && x_same_elem(x_seq_ref(m, tb, ts[0]), t_vec_elem(m, tb, t)),
        StdFn::Wrapping(op, it) => ts.len() == 2 && t_int_ty(m, tb, ts[0]).is_some() && t_int_ty(m, tb, ts[1]).is_some() && x_is_int(m, tb, t, it)
            && (matches!(op, COp::Add) || matches!(op, COp::Sub)),
        _ => false,
    }
}

/// `call_t`.
fn x_call_t(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, ini: &Vec<bool>, func: &Operand, args: &Vec<Operand>, dest: &Place) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> call_t(*m, cpol(*pol), *b, marks(ini@), *func, args@, *dest),
{
    hide(op_t);
    hide(std_t);
    hide(dest_t);
    hide(callee_of);
    hide(unit_ok);
    if dest.projection.len() != 0 { return false; }
    let ts = match x_op_tys(m, tb, b, ini, args) { Some(ts) => ts, None => return false };
    let t = match x_dest_t(m, tb, b, dest) { Some(t) => t, None => return false };
    let (j, g) = match t_callee_of(m, tb, func) { Some(x) => x, None => return false };
    let key = m.insts[j].key.as_slice();
    proof { lemma_set_of(pol.declassify@, key@); lemma_set_of(pol.ghost_unit@, key@); }
    if has_exec(&pol.declassify, key) { ts.len() == 1 && ts[0] == t }
    else if has_exec(&pol.ghost_unit, key) { x_unit_ok(m, tb, t) }
    else { match x_std_model(m, key, g) {
        Some(f) => x_std_t(m, tb, &f, &ts, t),
        None => match t_inst_body(m, tb, j) { Some(cb) => cb.locals.len() > 0 && cb.locals[0].ty == t, None => false },
    } }
}

fn x_drop_t(m: &MirCrate, tb: &Tabs, b: &Body, p: &Place) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> p.projection@.len() == 0 && (place_ty(*m, *b, *p) matches Some(ty) && drop_row(*m, ty) matches Some(d) && (d.empty || vec_flat(*m, ty))),
{
    if p.projection.len() != 0 { return false; }
    let ty = match t_place_ty(m, tb, b, p) { Some(t) => t, None => return false };
    match t_drop_row(m, tb, ty) {
        Some(d) => d.empty || match t_vec_elem(m, tb, ty) { Some(e) => match t_int_ty(m, tb, e) { Some(it) => !matches!(it, CTy::Bool), None => false }, None => false },
        None => false,
    }
}

/// A call with no return target is refused: no body `lower` takes has one in a reached block.
fn x_term_t(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, ini: &Vec<bool>, t: &TerminatorKind) -> (r: bool)
    requires tabs_ok(*m, *tb), b.locals@.len() > 0,
    ensures r ==> term_t(*m, cpol(*pol), *b, marks(ini@), *t),
{
    hide(op_t);
    hide(call_t);
    match t {
        TerminatorKind::Return => x_ini(ini, 0) && !t_is_mut_ref(m, tb, b.locals[0].ty),
        TerminatorKind::SwitchInt { discr, .. } => x_op_t(m, tb, b, ini, discr).is_some(),
        TerminatorKind::Assert { cond, .. } => match x_op_t(m, tb, b, ini, cond) { Some(u) => x_is_int(m, tb, u, &CTy::Bool), None => false },
        TerminatorKind::Drop { place, .. } => x_drop_t(m, tb, b, place),
        TerminatorKind::Call { func, args, destination, target, .. } => target.is_some() && x_call_t(m, tb, pol, b, ini, func, args, destination),
        _ => true,
    }
}

// ------------------------------------------------------------------ blocks and bodies

/// Mark `p`'s local when `p` is a whole local.
fn x_put(ini: &mut Vec<bool>, p: &Place)
    ensures final(ini)@.len() == old(ini)@.len(), (p.projection@.len() == 0 ==> p.local < old(ini)@.len()) ==> marks(final(ini)@) == ini_put(marks(old(ini)@), *p),
{
    let ghost o = ini@;
    if p.projection.len() == 0 && p.local < ini.len() { ini.set(p.local, true); }
    proof {
        if p.projection@.len() == 0 && p.local < o.len() {
            assert forall|k: nat| marks(ini@).contains(k) == marks(o).insert(p.local as nat).contains(k) by { lemma_marks(ini@, k); lemma_marks(o, k); }
            assert(marks(ini@) =~= marks(o).insert(p.local as nat));
        }
    }
}

/// The initialized set of block `bb` (none past the end).
pub open spec fn at_of(ats: Seq<Vec<bool>>) -> spec_fn(nat) -> Set<nat> { |bb: nat| if bb < ats.len() { marks(ats[bb as int]@) } else { Set::empty() } }

/// `x` is a checked block (`r`), and needs only what `out` marks.
fn x_succ(r: &Vec<bool>, ats: &Vec<Vec<bool>>, out: &Vec<bool>, x: usize) -> (ok: bool)
    ensures ok ==> marks(r@).contains(x as nat) && at_of(ats@)(x as nat).subset_of(marks(out@)),
{
    if !x_ini(r, x) || x >= ats.len() { return false; }
    let a = &ats[x];
    let mut k: usize = 0;
    while k < a.len()
        invariant k <= a@.len(), forall|j: int| 0 <= j < k && #[trigger] a@[j] ==> j < out@.len() && out@[j],
        decreases a.len() - k,
    {
        if a[k] && !(k < out.len() && out[k]) { return false; }
        k += 1;
    }
    proof { assert forall|j: nat| marks(a@).contains(j) implies marks(out@).contains(j) by { lemma_marks(a@, j); lemma_marks(out@, j); assert(a@[j as int]); } }
    true
}

fn x_succs(t: &TerminatorKind, r: &Vec<bool>, ats: &Vec<Vec<bool>>, out: &Vec<bool>) -> (ok: bool)
    ensures ok ==> succs_in(*t, marks(r@)) && succs_ini(*t, marks(out@), at_of(ats@)),
{
    match t {
        TerminatorKind::Goto { target } => x_succ(r, ats, out, *target),
        TerminatorKind::SwitchInt { discr: _, targets } => {
            if !x_succ(r, ats, out, targets.otherwise) { return false; }
            let mut k: usize = 0;
            while k < targets.branches.len()
                invariant k <= targets.branches@.len(),
                    forall|j: int| 0 <= j < k ==> marks(r@).contains((#[trigger] targets.branches@[j]).1 as nat)
                        && at_of(ats@)(targets.branches@[j].1 as nat).subset_of(marks(out@)),
                decreases targets.branches.len() - k,
            {
                if !x_succ(r, ats, out, targets.branches[k].1) { return false; }
                k += 1;
            }
            true
        },
        TerminatorKind::Assert { target, .. } => x_succ(r, ats, out, *target),
        TerminatorKind::Drop { target, .. } => x_succ(r, ats, out, *target),
        TerminatorKind::Call { target, .. } => match target { Some(x) => x_succ(r, ats, out, *x), None => true },
        _ => true,
    }
}

/// Statement `s` meets the rules from `out`, which then marks what it leaves initialized.
fn x_stmt_t(m: &MirCrate, tb: &Tabs, b: &Body, s: &Statement, out: &mut Vec<bool>) -> (ok: bool)
    requires tabs_ok(*m, *tb), old(out)@.len() == b.locals@.len(),
    ensures final(out)@.len() == b.locals@.len(), ok ==> stmt_t(*m, *b, marks(old(out)@), *s)
        && marks(final(out)@) == match s.kind { StatementKind::Assign(p, _) => ini_put(marks(old(out)@), p), _ => marks(old(out)@) },
{
    hide(rv_t);
    hide(marks);
    hide(tabs_ok);
    if let StatementKind::Assign(p, rv) = &s.kind {
        let t = match x_dest_t(m, tb, b, p) { Some(t) => t, None => return false };
        if !x_rv_t(m, tb, b, out, rv, t) { return false; }
        x_put(out, p);
    }
    !matches!(s.kind, StatementKind::Intrinsic(_))
}

/// A block's statements meet the rules from `ini`; the locals initialized after them.
fn x_stmts_t(m: &MirCrate, tb: &Tabs, b: &Body, ss: &Vec<Statement>, ini: &Vec<bool>) -> (r: Option<Vec<bool>>)
    requires tabs_ok(*m, *tb), ini@.len() == b.locals@.len(),
    ensures r matches Some(out) ==> out@.len() == b.locals@.len() && marks(out@) == ini_after(marks(ini@), ss@, ss@.len())
        && forall|i: int| 0 <= i < ss@.len() ==> stmt_t(*m, *b, ini_after(marks(ini@), ss@, i as nat), #[trigger] ss@[i]),
{
    hide(stmt_t);
    hide(marks);
    hide(tabs_ok);
    let mut out = ini.clone();
    proof { assert(out@ =~= ini@); }
    let mut n: usize = 0;
    while n < ss.len()
        invariant
            n <= ss@.len(), tabs_ok(*m, *tb), out@.len() == b.locals@.len(), marks(out@) == ini_after(marks(ini@), ss@, n as nat),
            forall|i: int| 0 <= i < n ==> stmt_t(*m, *b, ini_after(marks(ini@), ss@, i as nat), #[trigger] ss@[i]),
        decreases ss.len() - n,
    {
        if !x_stmt_t(m, tb, b, &ss[n], &mut out) { return None; }
        n += 1;
    }
    Some(out)
}

fn x_block_t(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, blk: &BasicBlock, r: &Vec<bool>, ats: &Vec<Vec<bool>>, ini: &Vec<bool>) -> (ok: bool)
    requires tabs_ok(*m, *tb), ini@.len() == b.locals@.len(), b.locals@.len() > 0,
    ensures ok ==> block_t(*m, cpol(*pol), *b, *blk, marks(ini@), at_of(ats@)) && succs_in(blk.terminator.kind, marks(r@)),
{
    hide(stmt_t);
    hide(term_t);
    hide(succs_ini);
    hide(succs_in);
    hide(at_of);
    hide(marks);
    hide(tabs_ok);
    hide(ini_after);
    let mut out = match x_stmts_t(m, tb, b, &blk.statements, ini) { Some(o) => o, None => return false };
    let t = &blk.terminator.kind;
    if !x_term_t(m, tb, pol, b, &out, t) { return false; }
    if let TerminatorKind::Call { destination, .. } = t {
        if destination.local >= out.len() { return false; }
        x_put(&mut out, destination);
    }
    x_succs(t, r, ats, &out)
}

/// The entry's initialized locals: the parameters and the unit-like ones.
fn x_entry(m: &MirCrate, tb: &Tabs, b: &Body) -> (r: Vec<bool>)
    requires tabs_ok(*m, *tb),
    ensures r@.len() == b.locals@.len(), forall|k: nat| #[trigger] marks(r@).contains(k) ==> ini_entry(*m, *b, k),
{
    let mut r: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < b.locals.len()
        invariant k <= b.locals@.len(), r@.len() == k, tabs_ok(*m, *tb), forall|j: int| 0 <= j < k && #[trigger] r@[j] ==> ini_entry(*m, *b, j as nat),
        decreases b.locals.len() - k,
    {
        r.push((1 <= k && k <= b.arg_count) || x_unit_ok(m, tb, b.locals[k].ty));
        k += 1;
    }
    proof { assert forall|k: nat| #[trigger] marks(r@).contains(k) implies ini_entry(*m, *b, k) by { lemma_marks(r@, k); } }
    r
}

/// What `x_body` checks: `r` marks the blocks it checked, `ats` the locals initialized at each one's entry.
pub open spec fn body_x(m: MirCrate, pol: CallPolicy, b: Body, r: Seq<bool>, ats: Seq<Vec<bool>>) -> bool {
    &&& marks(r).contains(0)
    &&& forall|k: nat| #[trigger] at_of(ats)(0).contains(k) ==> ini_entry(m, b, k)
    &&& forall|bb: nat| #[trigger] marks(r).contains(bb) ==> block_x(m, pol, b, r, ats, bb)
}

/// Meet `out` into successor `x`'s set and reach it; whether anything changed.
fn flow_to(r: &mut Vec<bool>, ats: &mut Vec<Vec<bool>>, out: &Vec<bool>, x: usize) -> (ch: bool)
    ensures final(r)@.len() == old(r)@.len(), final(ats)@.len() == old(ats)@.len(),
{
    if x >= r.len() || x >= ats.len() { return false; }
    if !r[x] {
        r.set(x, true);
        ats.set(x, out.clone());
        return true;
    }
    let mut a = ats[x].clone();
    let mut ch = false;
    let mut k: usize = 0;
    while k < a.len()
        invariant k <= a@.len(), x < ats@.len(), ats@.len() == old(ats)@.len(), r@.len() == old(r)@.len(),
        decreases a.len() - k,
    {
        if a[k] && !(k < out.len() && out[k]) { a.set(k, false); ch = true; }
        k += 1;
    }
    if ch { ats.set(x, a); }
    ch
}

/// One pass of the forward analysis over the reached blocks.
fn flow_pass(b: &Body, r: &mut Vec<bool>, ats: &mut Vec<Vec<bool>>) -> (ch: bool)
    requires old(r)@.len() == b.blocks@.len(), old(ats)@.len() == b.blocks@.len(),
    ensures final(r)@.len() == b.blocks@.len(), final(ats)@.len() == b.blocks@.len(),
{
    let mut ch = false;
    let mut i: usize = 0;
    while i < b.blocks.len()
        invariant i <= b.blocks@.len(), r@.len() == b.blocks@.len(), ats@.len() == b.blocks@.len(),
        decreases b.blocks.len() - i,
    {
        if r[i] {
            let mut out = ats[i].clone();
            let ss = &b.blocks[i].statements;
            let mut n: usize = 0;
            while n < ss.len()
                invariant n <= ss@.len(),
                decreases ss.len() - n,
            {
                if let StatementKind::Assign(p, _) = &ss[n].kind { x_put(&mut out, p); }
                n += 1;
            }
            let t = &b.blocks[i].terminator.kind;
            match t {
                TerminatorKind::Goto { target } => { if flow_to(r, ats, &out, *target) { ch = true; } },
                TerminatorKind::SwitchInt { discr: _, targets } => {
                    if flow_to(r, ats, &out, targets.otherwise) { ch = true; }
                    let mut k: usize = 0;
                    while k < targets.branches.len()
                        invariant k <= targets.branches@.len(), r@.len() == b.blocks@.len(), ats@.len() == b.blocks@.len(),
                        decreases targets.branches.len() - k,
                    {
                        if flow_to(r, ats, &out, targets.branches[k].1) { ch = true; }
                        k += 1;
                    }
                },
                TerminatorKind::Assert { target, .. } => { if flow_to(r, ats, &out, *target) { ch = true; } },
                TerminatorKind::Drop { target, .. } => { if flow_to(r, ats, &out, *target) { ch = true; } },
                TerminatorKind::Call { destination, target: Some(x), .. } => { x_put(&mut out, destination); if flow_to(r, ats, &out, *x) { ch = true; } },
                _ => {},
            }
        }
        i += 1;
    }
    ch
}

/// The locals surely initialized at each reached block's entry: the greatest solution, from below in the reached blocks. A
/// pass a block's facts have not settled in leaves sets `x_body` refuses.
fn flow(b: &Body, entry: Vec<bool>) -> (o: (Vec<bool>, Vec<Vec<bool>>))
    requires b.blocks@.len() > 0,
    ensures o.0@.len() == b.blocks@.len(), o.1@.len() == b.blocks@.len(),
{
    let mut r: Vec<bool> = Vec::new();
    let mut ats: Vec<Vec<bool>> = Vec::new();
    while r.len() < b.blocks.len()
        invariant r@.len() == ats@.len(), r@.len() <= b.blocks@.len(),
        decreases b.blocks.len() - r.len(),
    {
        r.push(false);
        ats.push(Vec::new());
    }
    r.set(0, true);
    ats.set(0, entry);
    let mut n: usize = 0;
    // each pass but the last reaches a block or settles the sets one block further along every path
    while n < b.blocks.len()
        invariant r@.len() == b.blocks@.len(), ats@.len() == b.blocks@.len(), n <= b.blocks@.len(),
        decreases b.blocks.len() - n,
    {
        if !flow_pass(b, &mut r, &mut ats) { break; }
        n += 1;
    }
    (r, ats)
}

/// Block 0 needs only locals initialized at entry.
fn x_at0(m: &MirCrate, tb: &Tabs, b: &Body, ats: &Vec<Vec<bool>>) -> (ok: bool)
    requires tabs_ok(*m, *tb), ats@.len() > 0,
    ensures ok ==> forall|k: nat| #[trigger] at_of(ats@)(0).contains(k) ==> ini_entry(*m, *b, k),
{
    let entry = x_entry(m, tb, b);
    let a0 = &ats[0];
    let mut k: usize = 0;
    while k < a0.len()
        invariant k <= a0@.len(), forall|j: int| 0 <= j < k && #[trigger] a0@[j] ==> j < entry@.len() && entry@[j],
        decreases a0.len() - k,
    {
        if a0[k] && !(k < entry.len() && entry[k]) { return false; }
        k += 1;
    }
    proof {
        assert forall|k: nat| #[trigger] at_of(ats@)(0).contains(k) implies ini_entry(*m, *b, k) by {
            lemma_marks(a0@, k);
            lemma_marks(entry@, k);
            assert(a0@[k as int]);
        }
    }
    true
}

/// Block `i` meets the rules.
pub open spec fn block_x(m: MirCrate, pol: CallPolicy, b: Body, r: Seq<bool>, ats: Seq<Vec<bool>>, i: nat) -> bool {
    i < b.blocks@.len() && succs_in(b.blocks@[i as int].terminator.kind, marks(r)) && block_t(m, pol, b, b.blocks@[i as int], at_of(ats)(i), at_of(ats))
}

/// `x_block_t` at block `i`.
fn x_block_x(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, r: &Vec<bool>, ats: &Vec<Vec<bool>>, i: usize) -> (ok: bool)
    requires tabs_ok(*m, *tb), i < b.blocks@.len(), i < ats@.len(), b.locals@.len() > 0,
    ensures ok ==> block_x(*m, cpol(*pol), *b, r@, ats@, i as nat),
{
    hide(block_t);
    hide(succs_in);
    ats[i].len() == b.locals.len() && x_block_t(m, tb, pol, b, &b.blocks[i], r, ats, &ats[i])
}

#[verifier::spinoff_prover]
fn x_body(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body) -> (o: Option<(Ghost<Seq<bool>>, Ghost<Seq<Vec<bool>>>)>)
    requires tabs_ok(*m, *tb),
    ensures o matches Some((r, ats)) ==> body_x(*m, cpol(*pol), *b, r@, ats@),
{
    hide(block_x);
    hide(at_of);
    hide(tabs_ok);
    if b.blocks.len() == 0 || b.locals.len() == 0 { return None; }
    let (r, ats) = flow(b, x_entry(m, tb, b));
    if !x_ini(&r, 0) || !x_at0(m, tb, b, &ats) { return None; }
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant
            bb <= b.blocks@.len(), tabs_ok(*m, *tb), r@.len() == b.blocks@.len(), ats@.len() == b.blocks@.len(), b.locals@.len() > 0,
            forall|i: nat| i < bb && #[trigger] marks(r@).contains(i) ==> block_x(*m, cpol(*pol), *b, r@, ats@, i),
        decreases b.blocks.len() - bb,
    {
        if x_ini(&r, bb) && !x_block_x(m, tb, pol, b, &r, &ats, bb) { return None; }
        bb += 1;
    }
    proof { assert forall|i: nat| #[trigger] marks(r@).contains(i) implies i < bb by { lemma_marks(r@, i); } }
    Some((Ghost(r@), Ghost(ats@)))
}

// ------------------------------------------------------------------ the root

/// Each fn's body was checked.
pub open spec fn all_x(m: MirCrate, pol: CallPolicy, infos: Seq<FnInfo>, w: Seq<(Seq<bool>, Seq<Vec<bool>>)>, n: int) -> bool {
    w.len() == n && forall|g: int| 0 <= g < n ==> (inst_body(m, (#[trigger] infos[g]).inst as nat) matches Some(b) && body_x(m, pol, b, w[g].0, w[g].1))
}

/// The checked blocks among those `lower` reached, and the checked sets, type instance `j`.
proof fn lemma_typed_body(m: MirCrate, pol: CallPolicy, s: Set<nat>, rf: spec_fn(nat) -> Set<nat>, rs: spec_fn(nat) -> Set<nat>,
    at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>, j: nat, r: Seq<bool>, ats: Seq<Vec<bool>>)
    requires body_in(m, pol, s, rf, j), body_x(m, pol, inst_body(m, j)->Some_0, r, ats), rs(j) == rf(j).intersect(marks(r)), at(j) == at_of(ats),
    ensures body_in(m, pol, s, rs, j), body_t(m, pol, rs, at, j),
{
    hide(block_t);
    hide(callees_in);
    hide(sig_ok);
    hide(locals_ok);
    let b = inst_body(m, j)->Some_0;
    assert forall|bb: nat| #[trigger] rs(j).contains(bb) implies bb < b.blocks@.len() && block_ok(m, pol, b, b.blocks@[bb as int])
        && succs_in(b.blocks@[bb as int].terminator.kind, rs(j)) && callees_in(m, pol, b, b.blocks@[bb as int].terminator.kind, s)
        && block_t(m, pol, b, b.blocks@[bb as int], at(j)(bb), at(j)) by {
        assert(rf(j).contains(bb) && marks(r).contains(bb));
    }
}

/// Every instance of `s` is one of `infos`, and the root is in it.
pub open spec fn over(s: Set<nat>, infos: Seq<FnInfo>) -> bool {
    infos.len() > 0 && s.contains(infos[0].inst as nat) && forall|j: nat| #[trigger] s.contains(j) ==> 0 <= idx_of(infos, j) < infos.len() && infos[idx_of(infos, j)].inst as nat == j
}

/// `typed_in` of the root, on a set of the translated instances.
pub open spec fn typed_over(m: MirCrate, pol: CallPolicy, infos: Seq<FnInfo>) -> bool {
    exists|s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>| #[trigger] typed(m, pol, s, rs, at) && over(s, infos)
}

proof fn lemma_typed_root(m: MirCrate, pol: Policy, root: Seq<u8>, p: ctcore::syntax::Program, infos: Seq<FnInfo>, w: Seq<(Seq<bool>, Seq<Vec<bool>>)>)
    requires lowers(m, pol, root, p, infos), infos.len() > 0, all_x(m, cpol(pol), infos, w, infos.len() as int),
    ensures typed_in(m, cpol(pol), infos[0].inst as nat), typed_over(m, cpol(pol), infos),
{
    hide(body_in);
    hide(body_t);
    hide(body_x);
    let (s, rf) = lemma_lowers_closed(m, pol, root, p, infos);
    let rs = |j: nat| rf(j).intersect(marks(w[idx_of(infos, j)].0));
    let at = |j: nat| at_of(w[idx_of(infos, j)].1);
    assert forall|j: nat| #[trigger] s.contains(j) implies body_in(m, cpol(pol), s, rs, j) && body_t(m, cpol(pol), rs, at, j) by {
        let h = idx_of(infos, j);
        assert(0 <= h < infos.len() && infos[h].inst as nat == j);
        lemma_typed_body(m, cpol(pol), s, rf, rs, at, j, w[h].0, w[h].1);
    }
    assert(typed(m, cpol(pol), s, rs, at));
}

/// **Stuck only by UB**: a run of `insts[i]` on well-typed arguments ends in `Out::Stuck` only if it met UB (`run_ub`).
pub open spec fn stuck_ub(m: MirCrate, cp: CallPolicy, i: nat) -> bool {
    forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(m, i, args, slots) ==> #[trigger] stuck_ub_at(m, cp, i, args, slots, fuel)
}

/// The run of `insts[i]` from its entry frame at `fuel` met UB if it got stuck.
pub open spec fn stuck_ub_at(m: MirCrate, cp: CallPolicy, i: nat, args: Seq<Val>, slots: Seq<Val>, fuel: nat) -> bool {
    mir_run(m, cp, i, mir_entry(m, i, args, slots), fuel) is Stuck ==> run_ub(m, cp, i, mir_entry(m, i, args, slots), fuel)
}

/// The rules hold of every body of the translated root `infos[0]`.
pub fn typed_root(m: &MirCrate, tb: &Tabs, pol: &Policy, infos: &Vec<FnInfo>, Ghost(root): Ghost<Seq<u8>>, Ghost(p): Ghost<ctcore::syntax::Program>) -> (r: bool)
    requires tabs_ok(*m, *tb), lowers(*m, *pol, root, p, infos@),
    ensures r ==> infos@.len() > 0 && stuck_ub(*m, cpol(*pol), infos@[0].inst as nat), r ==> typed_over(*m, cpol(*pol), infos@),
{
    let ghost mut w: Seq<(Seq<bool>, Seq<Vec<bool>>)> = Seq::empty();
    let mut g: usize = 0;
    while g < infos.len()
        invariant g <= infos@.len(), tabs_ok(*m, *tb), all_x(*m, cpol(*pol), infos@, w, g as int),
        decreases infos.len() - g,
    {
        let b = match t_inst_body(m, tb, infos[g].inst) { Some(b) => b, None => return false };
        match x_body(m, tb, pol, b) {
            Some((_r, _ats)) => {
                proof {
                    let w0 = w;
                    w = w.push((_r@, _ats@));
                    assert forall|h: int| 0 <= h < g + 1 implies (inst_body(*m, (#[trigger] infos@[h]).inst as nat) matches Some(b)
                        && body_x(*m, cpol(*pol), b, w[h].0, w[h].1)) by { if h < g { assert(w[h] == w0[h]); } }
                }
            },
            None => return false,
        }
        g += 1;
    }
    if infos.len() == 0 { return false; }
    proof {
        lemma_typed_root(*m, *pol, root, p, infos@, w);
        let i = infos@[0].inst as nat;
        assert forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(*m, i, args, slots) implies #[trigger] stuck_ub_at(*m, cpol(*pol), i, args, slots, fuel) by {
            theorem_typed(*m, cpol(*pol), i, args, slots, fuel);
        }
    }
    true
}

} // verus!
