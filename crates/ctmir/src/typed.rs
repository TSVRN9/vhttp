//! Never `Stuck` on a typed body: static type and initialization rules over MIR (`typed_in`), and the proof that a run of
//! a body that meets them, from well-typed arguments, ends in `Out::Stuck` only if it met UB (`ub::run_ub`).
//!
//! The rules are the ones rustc's output meets on every shipped constant-time and `bounded` root: a value's type equals its destination's, by type
//! id; a local is assigned before it is read, on every path (`ini`, the locals surely initialized at each block's entry);
//! a location is held by a `&mut` local alone, whole, and leads by a stable path (`typed_loc::sty`) to a local the body lends or to
//! what a `&mut` parameter points to. So any other value a run holds is free of locations, and the invariant is one line per
//! local (`fr_ok`). A body outside the rules is not typed, whatever its runs do.
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::typed_loc::*;
#[cfg(verus_keep_ghost)]
use crate::ub::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{write_at, binop, bits, cast, get, read_at, signed, unop, Event, Frame, Loc, Root, Val, PE};
#[cfg(verus_keep_ghost)]
use ctcore::syntax::{BinOp as COp, IntTy as CTy, UnOp as CUn};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the static rules

/// `v` is a `t` and holds no location.
pub open spec fn vt(m: MirCrate, t: Ty, v: Val) -> bool { wt_rec(m, t, v) && mut_free(v) }

/// `t`'s values are never the canonical `Unit`.
pub open spec fn structural(m: MirCrate, t: Ty) -> bool { unit_like(m, t, tfuel(m), true) is None || ul_arr(m, t) }

/// A type whose entry value is `Unit`, its one value: such a local needs no assignment.
pub open spec fn unit_ok(m: MirCrate, t: Ty) -> bool { unit_like(m, t, tfuel(m), true) is Some && !ul_arr(m, t) }

/// The type of field `i` of a tuple, or of variant `var` (the only one, when no `Downcast` named one) of an ADT.
pub open spec fn field_ty(m: MirCrate, t: Ty, var: Option<nat>, i: nat) -> Option<Ty> {
    match rigid(m, t) {
        Some(RigidTy::Tuple(ts)) => if var is None && i < ts@.len() { Some(ts@[i as int]) } else { None },
        Some(RigidTy::Adt(_, _)) => match adt_row(m, t) {
            Some(a) => {
                let k = match var { Some(k) => k, None => 0 };
                if a.is_box { None }
                else if vec_elem(m, t) is None && (var is Some || a.variants@.len() == 1) && k < a.variants@.len() && i < a.variants@[k as int].fields@.len() {
                    Some(a.variants@[k as int].fields@[i as int])
                } else { None }
            },
            None => None,
        },
        _ => None,
    }
}

/// The element type of an array or slice.
pub open spec fn elem_ty(m: MirCrate, t: Ty) -> Option<Ty> {
    match rigid(m, t) { Some(RigidTy::Array(e, _)) => Some(e), Some(RigidTy::Slice(e)) => Some(e), _ => None }
}

/// The type, and the variant a `Downcast` named, after projection `e` from `(t, var)`.
pub open spec fn pstep(m: MirCrate, b: Body, ini: Set<nat>, st: (Ty, Option<nat>), e: ProjectionElem) -> Option<(Ty, Option<nat>)> {
    match e {
        ProjectionElem::Deref => match (st.1, rigid(m, st.0)) {
            (None, Some(RigidTy::Ref(_, p, _))) => if rigid(m, p) matches Some(RigidTy::Str) { None } else { Some((p, None)) },
            _ => None,
        },
        ProjectionElem::Field(i, ft) => if structural(m, st.0) && field_ty(m, st.0, st.1, i as nat) == Some(ft) { Some((ft, None)) } else { None },
        ProjectionElem::Index(x) => if st.1 is None && x < b.locals@.len() && ini.contains(x as nat) && !is_mut_ref(m, b.locals@[x as int].ty)
            && int_ty(m, b.locals@[x as int].ty) is Some { match elem_ty(m, st.0) { Some(el) => Some((el, None)), None => None } } else { None },
        ProjectionElem::ConstantIndex { .. } => if st.1 is None { match elem_ty(m, st.0) { Some(el) => Some((el, None)), None => None } } else { None },
        ProjectionElem::Downcast(k) => if st.1 is None && structural(m, st.0) && (rigid(m, st.0) matches Some(RigidTy::Adt(_, _)))
            && vec_elem(m, st.0) is None { Some((st.0, Some(k as nat))) } else { None },
        _ => None,
    }
}

pub open spec fn psteps(m: MirCrate, b: Body, ini: Set<nat>, t: Ty, ps: Seq<ProjectionElem>, n: nat) -> Option<(Ty, Option<nat>)>
    decreases n,
{
    if n == 0 { Some((t, None)) } else if n > ps.len() { None } else {
        match psteps(m, b, ini, t, ps, (n - 1) as nat) { Some(st) => pstep(m, b, ini, st, ps[n - 1]), None => None }
    }
}

/// Local `k` is a `&mut` parameter: it holds slot `k - 1`'s location throughout.
pub open spec fn mut_par(m: MirCrate, b: Body, k: nat) -> bool { 1 <= k <= b.arg_count && k < b.locals@.len() && is_mut_ref(m, b.locals@[k as int].ty) }

/// A place that can be read: its local is initialized, a `&mut` one only as `*l` and on. Its type.
pub open spec fn place_t(m: MirCrate, b: Body, ini: Set<nat>, p: Place) -> Option<Ty> {
    let k = p.local as nat;
    if k < b.locals@.len() && (if is_mut_ref(m, b.locals@[k as int].ty) { (mut_par(m, b, k) || ini.contains(k)) && p.projection@.len() > 0 } else { ini.contains(k) }) {
        match psteps(m, b, ini, b.locals@[k as int].ty, p.projection@, p.projection@.len()) { Some((t, None)) => Some(t), _ => None }
    } else { None }
}

/// `p` goes through no `&`: a deref is its first step, of a `&mut` local.
pub open spec fn direct(m: MirCrate, b: Body, p: Place) -> bool {
    forall|j: int| 0 <= j < p.projection@.len() && (#[trigger] p.projection@[j]) is Deref ==> j == 0 && is_mut_ref(m, b.locals@[p.local as int].ty)
}

/// Step `j` of `p` leads to a part that stays: no variant, and no slice but all that a `&mut` local points to (its length stays).
pub open spec fn steady_at(m: MirCrate, b: Body, ini: Set<nat>, p: Place, j: nat) -> bool {
    let (t0, ps) = (b.locals@[p.local as int].ty, p.projection@);
    (match ps[j as int] {
        ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. } => psteps(m, b, ini, t0, ps, j) matches Some((u, _))
            && (is_slice(m, u) || rigid(m, u) matches Some(RigidTy::Array(_, _))),
        ProjectionElem::Downcast(_) => false,
        _ => true,
    }) && (ps[j as int] is Deref || (psteps(m, b, ini, t0, ps, j + 1) matches Some((u, _)) && !is_slice(m, u)))
}

/// A place whose location stays good whatever is written in between (`typed_loc::sty`).
pub open spec fn steady(m: MirCrate, b: Body, ini: Set<nat>, p: Place) -> bool {
    direct(m, b, p) && !is_slice(m, b.locals@[p.local as int].ty) && forall|j: nat| j < p.projection@.len() ==> #[trigger] steady_at(m, b, ini, p, j)
}

/// The type of a whole `&mut` local that holds a location.
pub open spec fn mwhole(m: MirCrate, b: Body, ini: Set<nat>, p: Place) -> Option<Ty> {
    let k = p.local as nat;
    if p.projection@.len() == 0 && k < b.locals@.len() && is_mut_ref(m, b.locals@[k as int].ty) && (mut_par(m, b, k) || ini.contains(k)) {
        Some(b.locals@[k as int].ty)
    } else { None }
}

/// `x` is a `&mut` local.
pub open spec fn mop_t(m: MirCrate, b: Body, ini: Set<nat>, x: Operand) -> Option<Ty> {
    match x { Operand::Copy(p) => mwhole(m, b, ini, p), Operand::Move(p) => mwhole(m, b, ini, p), _ => None }
}

/// The type of a place that is written: a whole local (not a `&mut`), or a readable part of one or of what a `&mut` local points to.
pub open spec fn dest_t(m: MirCrate, b: Body, ini: Set<nat>, p: Place) -> Option<Ty> {
    let k = p.local as nat;
    if k >= b.locals@.len() { None }
    else if p.projection@.len() == 0 { if is_mut_ref(m, b.locals@[k as int].ty) { None } else { Some(b.locals@[k as int].ty) } }
    else if direct(m, b, p) { match place_t(m, b, ini, p) { Some(t) => if is_slice(m, t) { None } else { Some(t) }, None => None } }
    else { None }
}

/// `p` is a whole `&mut` local that is no parameter.
pub open spec fn mut_dest(m: MirCrate, b: Body, p: Place) -> bool {
    p.projection@.len() == 0 && p.local < b.locals@.len() && is_mut_ref(m, b.locals@[p.local as int].ty) && !mut_par(m, b, p.local as nat)
}

/// `*t` is a slice, `t` a `&mut`.
pub open spec fn mslice(m: MirCrate, t: Ty) -> bool { is_mut_ref(m, t) && is_slice(m, pte(m, t)) }

/// An rvalue of the `&mut` type `t`.
pub open spec fn mrv_t(m: MirCrate, b: Body, ini: Set<nat>, rv: Rvalue, t: Ty) -> bool {
    is_mut_ref(m, t) && match rv {
        Rvalue::Use(x, _) => mop_t(m, b, ini, x) == Some(t),
        Rvalue::CopyForDeref(p) => mwhole(m, b, ini, p) == Some(t),
        Rvalue::Ref(_, BorrowKind::Mut { .. }, p) => place_t(m, b, ini, p) == Some(pte(m, t)) && steady(m, b, ini, p) && (starts_deref(p) || lent(b, p.local as nat)),
        Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize), x, to) => to == t && (mop_t(m, b, ini, x) matches Some(tx)
            && (rigid(m, pte(m, tx)) matches Some(RigidTy::Array(e, _)) && rigid(m, pte(m, t)) == Some(RigidTy::Slice(e)))),
        _ => false,
    }
}

/// `rv` is typed: a value's (`rv_t`) or a location's (`mrv_t`).
pub open spec fn arv_t(m: MirCrate, b: Body, ini: Set<nat>, rv: Rvalue, t: Ty) -> bool { rv_t(m, b, ini, rv, t) || mrv_t(m, b, ini, rv, t) }

pub open spec fn const_t(m: MirCrate, c: ConstOperand) -> bool { const_val(m, c) matches Some((v, _)) && vt(m, c.const_.ty, v) }

pub open spec fn op_t(m: MirCrate, b: Body, ini: Set<nat>, x: Operand) -> Option<Ty> {
    match x {
        Operand::Copy(p) => place_t(m, b, ini, p),
        Operand::Move(p) => place_t(m, b, ini, p),
        Operand::Constant(c) => if const_t(m, c) { Some(c.const_.ty) } else { None },
        _ => None,
    }
}

/// The operands' types are `ts`.
pub open spec fn ops_t(m: MirCrate, b: Body, ini: Set<nat>, xs: Seq<Operand>, ts: Seq<Ty>) -> bool {
    xs.len() == ts.len() && forall|k: int| 0 <= k < xs.len() ==> op_t(m, b, ini, #[trigger] xs[k]) == Some(ts[k])
}

pub open spec fn is_cmp(op: BinOp) -> bool { op is Eq || op is Lt || op is Le || op is Ne || op is Ge || op is Gt }

/// `t` is `&[e]`.
pub open spec fn slice_ref(m: MirCrate, t: Ty) -> Option<Ty> {
    match rigid(m, t) {
        Some(RigidTy::Ref(_, p, Mutability::Not)) => match rigid(m, p) { Some(RigidTy::Slice(e)) => Some(e), _ => None },
        _ => None,
    }
}

/// `t` is a `&` of a `Vec`, array or slice of `e`.
pub open spec fn seq_ref(m: MirCrate, t: Ty) -> Option<Ty> {
    match rigid(m, t) {
        Some(RigidTy::Ref(_, p, Mutability::Not)) => match elem_ty(m, p) {
            Some(e) => Some(e),
            None => if structural(m, p) { vec_elem(m, p) } else { None },
        },
        _ => None,
    }
}

/// `q` is an enum whose discriminants fit `it`.
pub open spec fn discr_t(m: MirCrate, q: Ty, it: CTy) -> bool {
    (rigid(m, q) matches Some(RigidTy::Adt(_, _))) && vec_elem(m, q) is None && match adt_row(m, q) {
        Some(a) => a.kind is Enum && !a.is_box && forall|k: int| 0 <= k < a.variants@.len()
            ==> ((#[trigger] a.variants@[k]).discr matches Some(d) && (d as nat) < pow2(bits(it))),
        None => false,
    }
}

/// An rvalue of type `t`.
pub open spec fn rv_t(m: MirCrate, b: Body, ini: Set<nat>, rv: Rvalue, t: Ty) -> bool {
    match rv {
        Rvalue::Use(x, _) => op_t(m, b, ini, x) == Some(t),
        Rvalue::CopyForDeref(p) => place_t(m, b, ini, p) == Some(t),
        Rvalue::BinaryOp(op, x, y) => op_t(m, b, ini, x) is Some && op_t(m, b, ini, y) is Some
            && int_ty(m, t) == (if is_cmp(op) { Some(CTy::Bool) } else { int_ty(m, op_t(m, b, ini, x)->Some_0) }),
        Rvalue::UnaryOp(op, x) => if op is PtrMetadata && (mop_t(m, b, ini, x) matches Some(tm) && mslice(m, tm)) { int_ty(m, t) == Some(CTy::Usize) } else { match op_t(m, b, ini, x) {
            Some(tx) => if op is PtrMetadata { slice_ref(m, tx) is Some && int_ty(m, t) == Some(CTy::Usize) }
                else { int_ty(m, tx) is Some && int_ty(m, t) == int_ty(m, tx) },
            None => false,
        } },
        Rvalue::Cast(ck, x, to) => to == t && match op_t(m, b, ini, x) {
            Some(tx) => match ck {
                CastKind::IntToInt => true,
                CastKind::PointerCoercion(PointerCoercion::Unsize) => seq_ref(m, tx) is Some && slice_ref(m, t) == seq_ref(m, tx),
                CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_)) | CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_)) =>
                    rigid(m, t) matches Some(RigidTy::FnPtr(_)),
                _ => false,
            },
            None => false,
        },
        Rvalue::Aggregate(ak, xs) => match ak {
            AggregateKind::Array(_) => rigid(m, t) matches Some(RigidTy::Array(e, c)) && const_usize(m, c.id) == Some(xs@.len() as u64)
                && xs@.len() <= USZ && ops_t(m, b, ini, xs@, Seq::new(xs@.len(), |_i: int| e)),
            AggregateKind::Tuple => rigid(m, t) matches Some(RigidTy::Tuple(ts)) && ops_t(m, b, ini, xs@, ts@),
            AggregateKind::Adt(_, k, _, _, _) => (rigid(m, t) matches Some(RigidTy::Adt(_, _))) && vec_elem(m, t) is None
                && (adt_row(m, t) matches Some(a) && !a.is_box && !(a.kind is Union) && (k as nat) < a.variants@.len()
                    && ops_t(m, b, ini, xs@, a.variants@[k as int].fields@)),
            _ => false,
        },
        Rvalue::Repeat(x, c) => rigid(m, t) matches Some(RigidTy::Array(e, d)) && const_usize(m, c.id) is Some
            && const_usize(m, d.id) == const_usize(m, c.id) && op_t(m, b, ini, x) == Some(e),
        Rvalue::Ref(_, BorrowKind::Shared, p) => rigid(m, t) matches Some(RigidTy::Ref(_, q, Mutability::Not)) && place_t(m, b, ini, p) == Some(q),
        Rvalue::Discriminant(p) => match (place_t(m, b, ini, p), int_ty(m, t)) {
            (Some(q), Some(it)) => discr_t(m, q, it),
            _ => false,
        },
        _ => false,
    }
}

/// `t` is a `&mut Vec<e>`.
pub open spec fn vec_mut(m: MirCrate, t: Ty) -> Option<Ty> {
    if is_mut_ref(m, t) && structural(m, pte(m, t)) && elem_ty(m, pte(m, t)) is None {
        match vec_elem(m, pte(m, t)) { Some(e) => if is_mut_ref(m, e) { None } else { Some(e) }, None => None }
    } else { None }
}

/// A leaf's result type, from its arguments'.
pub open spec fn std_t(m: MirCrate, f: StdFn, ts: Seq<Ty>, t: Ty) -> bool {
    match f {
        StdFn::VecNew => ts.len() == 0 && vec_elem(m, t) is Some,
        StdFn::VecWithCapacity => ts.len() == 1 && int_ty(m, ts[0]) is Some && vec_elem(m, t) is Some,
        StdFn::VecFromElem => ts.len() == 2 && int_ty(m, ts[0]) is Some && int_ty(m, ts[1]) is Some && vec_elem(m, t) == Some(ts[0]),
        StdFn::VecAsSlice | StdFn::ArrayAsSlice => ts.len() == 1 && seq_ref(m, ts[0]) is Some && slice_ref(m, t) == seq_ref(m, ts[0]),
        StdFn::VecLen => ts.len() == 1 && seq_ref(m, ts[0]) is Some && int_ty(m, t) == Some(CTy::Usize),
        StdFn::VecIndex => ts.len() == 2 && seq_ref(m, ts[0]) is Some && int_ty(m, ts[1]) is Some
            && (rigid(m, t) matches Some(RigidTy::Ref(_, q, Mutability::Not)) && seq_ref(m, ts[0]) == Some(q)),
        StdFn::SliceSubrange => ts.len() == 3 && seq_ref(m, ts[0]) is Some && int_ty(m, ts[1]) is Some && int_ty(m, ts[2]) is Some
            && slice_ref(m, t) == seq_ref(m, ts[0]),
        StdFn::SliceToVec => ts.len() == 1 && seq_ref(m, ts[0]) is Some && vec_elem(m, t) == seq_ref(m, ts[0]),
        StdFn::Wrapping(op, it) => ts.len() == 2 && int_ty(m, ts[0]) is Some && int_ty(m, ts[1]) is Some && int_ty(m, t) == Some(it)
            && (op is Add || op is Sub),
        StdFn::VecPush => ts.len() == 2 && vec_mut(m, ts[0]) == Some(ts[1]) && unit_ok(m, t),
        StdFn::VecExtendFromSlice => ts.len() == 2 && vec_mut(m, ts[0]) is Some && seq_ref(m, ts[1]) == vec_mut(m, ts[0]) && unit_ok(m, t),
        StdFn::VecTruncate => ts.len() == 2 && vec_mut(m, ts[0]) is Some && int_ty(m, ts[1]) is Some && unit_ok(m, t),
        StdFn::VecSet => ts.len() == 3 && int_ty(m, ts[1]) is Some && vec_mut(m, ts[0]) == Some(ts[2]) && unit_ok(m, t),
        _ => false,
    }
}

pub open spec fn leaf_t(m: MirCrate, pol: CallPolicy, key: Seq<u8>, g: GenericArgs, ts: Seq<Ty>, t: Ty) -> bool {
    if pol.declassify.contains(key) { ts.len() == 1 && ts[0] == t && !is_mut_ref(m, t) }
    else if pol.ghost_unit.contains(key) { unit_ok(m, t) }
    else { std_model(m, key, g) matches Some(f) && std_t(m, f, ts, t) }
}

pub open spec fn stmt_t(m: MirCrate, b: Body, ini: Set<nat>, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => if mut_dest(m, b, p) { mrv_t(m, b, ini, rv, b.locals@[p.local as int].ty) }
            else { dest_t(m, b, ini, p) matches Some(t) && rv_t(m, b, ini, rv, t) },
        // no rule shows that what an `Assume` promises holds, so a root with one gets no `ok` and no `bounded` line
        StatementKind::Intrinsic(_) => false,
        _ => true,
    }
}

/// The locals initialized after a write to `p`.
pub open spec fn ini_put(ini: Set<nat>, p: Place) -> Set<nat> { if p.projection@.len() == 0 { ini.insert(p.local as nat) } else { ini } }

/// The locals initialized after the first `n` statements.
pub open spec fn ini_after(ini: Set<nat>, ss: Seq<Statement>, n: nat) -> Set<nat>
    decreases n,
{
    if n == 0 || n > ss.len() { ini } else {
        let i = ini_after(ini, ss, (n - 1) as nat);
        match ss[n - 1].kind { StatementKind::Assign(p, _) => ini_put(i, p), _ => i }
    }
}

/// An argument's type: `op_t`, or `mop_t` of a `&mut`.
pub open spec fn aop_t(m: MirCrate, b: Body, ini: Set<nat>, x: Operand) -> Option<Ty> {
    match mop_t(m, b, ini, x) { Some(t) => Some(t), None => op_t(m, b, ini, x) }
}

pub open spec fn op_tys(m: MirCrate, b: Body, ini: Set<nat>, xs: Seq<Operand>) -> Seq<Ty> {
    Seq::new(xs.len(), |k: int| aop_t(m, b, ini, xs[k])->Some_0)
}

/// A call's destination: a whole local, or a steady part (it is found before the call and written after it).
pub open spec fn cdest_t(m: MirCrate, b: Body, ini: Set<nat>, p: Place) -> Option<Ty> {
    if p.projection@.len() == 0 || steady(m, b, ini, p) { dest_t(m, b, ini, p) } else { None }
}

/// A call: its operands' types are its callee's parameters' (`args_typed` in `call_ok`) or fit the leaf, and its
/// destination has the result's type.
pub open spec fn call_t(m: MirCrate, pol: CallPolicy, b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place) -> bool {
    &&& forall|k: int| 0 <= k < args.len() ==> aop_t(m, b, ini, #[trigger] args[k]) is Some
    &&& match (cdest_t(m, b, ini, dest), callee_of(m, func)) {
        (Some(t), Some((j, g))) => if is_leaf(m, pol, m.insts@[j as int].key@, g) {
            leaf_t(m, pol, m.insts@[j as int].key@, g, op_tys(m, b, ini, args), t)
        } else { inst_body(m, j) matches Some(cb) && cb.locals@.len() > 0 && cb.locals@[0].ty == t },
        _ => false,
    }
}

/// A call with no return target: its operands have types, and a callee that runs has a result of type `!`, which has no
/// value to return.
pub open spec fn diverge_t(m: MirCrate, pol: CallPolicy, b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place) -> bool {
    if callee_of(m, func) matches Some((j, g)) && bodyless(m, pol, j, g) { forall|k: int| 0 <= k < args.len() ==> aop_t(m, b, ini, #[trigger] args[k]) is Some }
    else { dest.projection@.len() == 0 && call_t(m, pol, b, ini, func, args, dest) && (dest_t(m, b, ini, dest) matches Some(t) && rigid(m, t) matches Some(RigidTy::Never)) }
}

/// A drop of `p` runs a glue body.
pub open spec fn runs_glue(m: MirCrate, b: Body, p: Place) -> bool {
    place_ty(m, b, p) matches Some(ty) && drop_row(m, ty) matches Some(d) && !(d.empty || vec_flat(m, ty))
}

/// A drop that runs no glue; the place may be uninitialized (a drop flag guards it).
pub open spec fn free_t(m: MirCrate, b: Body, ini: Set<nat>, p: Place) -> bool {
    (p.projection@.len() == 0 || (direct(m, b, p) && place_t(m, b, ini, p) is Some)) && (place_ty(m, b, p) matches Some(ty) && drop_row(m, ty) is Some) && !runs_glue(m, b, p)
}

/// A drop that runs glue, as a call of the glue body with the `&mut` of an initialized place.
pub open spec fn glue_t(m: MirCrate, b: Body, ini: Set<nat>, p: Place) -> bool {
    place_ty(m, b, p) matches Some(ty) && drop_row(m, ty) matches Some(d) && glue_of(m, d.glue) matches Some((_, gb)) && gb.arg_count == 1
        && gb.locals@.len() > 1 && (starts_deref(p) || lent(b, p.local as nat)) && borrow_t(m, b, ini, p, gb.locals@[1].ty)
}

/// `&mut p` is a `t`, and leads to `p` whatever is written in between.
pub open spec fn borrow_t(m: MirCrate, b: Body, ini: Set<nat>, p: Place, t: Ty) -> bool { is_mut_ref(m, t) && place_t(m, b, ini, p) == Some(pte(m, t)) && steady(m, b, ini, p) }

pub open spec fn drop_t(m: MirCrate, b: Body, ini: Set<nat>, p: Place) -> bool { if runs_glue(m, b, p) { glue_t(m, b, ini, p) } else { free_t(m, b, ini, p) } }

pub open spec fn term_t(m: MirCrate, pol: CallPolicy, b: Body, ini: Set<nat>, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Return => ini.contains(0) && !is_mut_ref(m, b.locals@[0].ty),
        TerminatorKind::SwitchInt { discr, .. } => op_t(m, b, ini, discr) is Some,
        TerminatorKind::Assert { cond, .. } => op_t(m, b, ini, cond) matches Some(t) && int_ty(m, t) == Some(CTy::Bool),
        TerminatorKind::Drop { place, .. } => drop_t(m, b, ini, place),
        TerminatorKind::Call { func, args, destination, target, .. } =>
            if target is None { diverge_t(m, pol, b, ini, func, args@, destination) } else { call_t(m, pol, b, ini, func, args@, destination) },
        _ => true,
    }
}

/// The locals initialized after terminator `t`.
pub open spec fn ini_term(ini: Set<nat>, t: TerminatorKind) -> Set<nat> {
    match t { TerminatorKind::Call { destination, .. } => ini_put(ini, destination), _ => ini }
}

/// Each normal successor `x` of `t` needs (`at(x)`) only locals of `out`.
pub open spec fn succs_ini(t: TerminatorKind, out: Set<nat>, at: spec_fn(nat) -> Set<nat>) -> bool {
    match t {
        TerminatorKind::Goto { target } => at(target as nat).subset_of(out),
        TerminatorKind::SwitchInt { discr: _, targets } => at(targets.otherwise as nat).subset_of(out)
            && forall|k: int| 0 <= k < targets.branches@.len() ==> at((#[trigger] targets.branches@[k]).1 as nat).subset_of(out),
        TerminatorKind::Assert { target, .. } => at(target as nat).subset_of(out),
        TerminatorKind::Drop { target, .. } => at(target as nat).subset_of(out),
        TerminatorKind::Call { target, .. } => match target { Some(x) => at(x as nat).subset_of(out), None => true },
        _ => true,
    }
}

/// Block `blk`, entered with `ini` initialized; each normal successor needs at most what it leaves.
pub open spec fn block_t(m: MirCrate, pol: CallPolicy, b: Body, blk: BasicBlock, ini: Set<nat>, at: spec_fn(nat) -> Set<nat>) -> bool {
    let ss = blk.statements@;
    let out = ini_after(ini, ss, ss.len());
    &&& forall|n: int| 0 <= n < ss.len() ==> stmt_t(m, b, ini_after(ini, ss, n as nat), #[trigger] ss[n])
    &&& term_t(m, pol, b, out, blk.terminator.kind)
    &&& succs_ini(blk.terminator.kind, ini_term(out, blk.terminator.kind), at)
}

/// Local `k` is initialized at entry: a parameter, or a unit-like local.
pub open spec fn ini_entry(m: MirCrate, b: Body, k: nat) -> bool {
    1 <= k <= b.arg_count || (k < b.locals@.len() && unit_ok(m, b.locals@[k as int].ty))
}

/// Every block of `rs(j)` of `insts[j]` meets the rules, with `at(j)(bb)` initialized at block `bb`'s entry.
pub open spec fn body_t(m: MirCrate, pol: CallPolicy, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>, j: nat) -> bool {
    inst_body(m, j) matches Some(b)
    && (forall|k: nat| #[trigger] at(j)(0).contains(k) ==> ini_entry(m, b, k))
    && forall|bb: nat| #[trigger] rs(j).contains(bb) ==> block_t(m, pol, b, b.blocks@[bb as int], at(j)(bb), at(j))
}

pub open spec fn typed(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>) -> bool {
    closed(m, pol, s, rs) && forall|j: nat| #[trigger] s.contains(j) ==> body_t(m, pol, rs, at, j)
}

/// `insts[i]` is typed: a closed set of in-subset instances holding it (`in_subset`) meets the rules.
pub open spec fn typed_in(m: MirCrate, pol: CallPolicy, i: nat) -> bool {
    exists|s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>| #[trigger] typed(m, pol, s, rs, at) && s.contains(i)
}

// ------------------------------------------------------------------ the invariant

/// Every local of `ini` holds a value of its type, a `&mut` one a location (`mut_ok`); a `&mut` parameter holds its slot's
/// location, the slot its pointee's.
pub open spec fn fr_ok(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>) -> bool {
    &&& fr.locals.len() == b.locals@.len() && b.arg_count < b.locals@.len()
    &&& forall|k: nat| #[trigger] ini.contains(k) ==> k < b.locals@.len() && if is_mut_ref(m, b.locals@[k as int].ty) { mut_par(m, b, k) || mut_ok(m, b, fr, b.locals@[k as int].ty, fr.locals[k as int]) }
        else { vt(m, b.locals@[k as int].ty, fr.locals[k as int]) }
    &&& forall|k: nat| #[trigger] mut_par(m, b, k) ==> fr.locals[k as int] == Val::Mut(slot_loc(k)) && k - 1 < fr.slots.len()
            && vt(m, rigid(m, b.locals@[k as int].ty)->Some_0->Ref_1, fr.slots[k - 1])
}

/// A `&mut` local that is set holds a location.
pub proof fn lemma_mut_local(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, k: nat)
    requires fr_ok(m, b, fr, ini), k < b.locals@.len(), is_mut_ref(m, b.locals@[k as int].ty), mut_par(m, b, k) || ini.contains(k),
    ensures mut_ok(m, b, fr, b.locals@[k as int].ty, fr.locals[k as int]),
{
    if mut_par(m, b, k) {
        let n = (k - 1) as nat;
        assert(mut_par(m, b, n + 1));
        assert(root_ok(m, b, fr, Root::Slot(n)));
        lemma_stab_root(m, b, fr, Root::Slot(n));
    }
}

pub open spec fn slot_loc(k: nat) -> Loc { Loc { root: Root::Slot((k - 1) as nat), path: seq![] } }

/// A value at projection state `(t, var)`.
pub open spec fn st_ok(m: MirCrate, st: (Ty, Option<nat>), v: Val) -> bool {
    vt(m, st.0, v) && (st.1 matches Some(k) ==> (v matches Val::Adt(j, _) && j == k) && structural(m, st.0)
        && (rigid(m, st.0) matches Some(RigidTy::Adt(_, _))) && vec_elem(m, st.0) is None)
}

pub proof fn lemma_extend(fr: Frame, p: PRes, e: PE)
    requires pres_val(fr, p) is Some,
    ensures pres_val(fr, extend(p, e)) == Some(get(pres_val(fr, p)->Some_0, e)),
{
    if let PRes::At(l) = p { lemma_read_snoc(root_val(fr, l.root)->Some_0, l.path, e); }
}

/// A slice, array or `Vec` value is an `Arr` of its elements.
pub proof fn lemma_seq_val(m: MirCrate, p: Ty, v: Val)
    requires vt(m, p, v), elem_ty(m, p) is Some || (vec_elem(m, p) is Some && structural(m, p)),
    ensures v matches Val::Arr(vs) && vs.len() <= USZ && forall|i: int| 0 <= i < vs.len()
        ==> vt(m, if elem_ty(m, p) is Some { elem_ty(m, p)->Some_0 } else { vec_elem(m, p)->Some_0 }, #[trigger] vs[i]),
{
    assert(strip_pat(m, p) == p);
    if v is Unit && elem_ty(m, p) is Some {
        assert(has_arr(m, p, tfuel(m)) || unit_like(m, p, tfuel(m), true) is None);
    }
}

pub proof fn lemma_int_val(m: MirCrate, t: Ty, v: Val)
    requires vt(m, t, v), int_ty(m, t) is Some,
    ensures v matches Val::Int(n) && (n as nat) < pow2(bits(int_ty(m, t)->Some_0)),
{
}

proof fn lemma_ref_val(m: MirCrate, t: Ty, v: Val)
    requires vt(m, t, v), rigid(m, t) matches Some(RigidTy::Ref(_, p, _)) && !(rigid(m, p) matches Some(RigidTy::Str)),
    ensures v matches Val::Shr(x) && vt(m, rigid(m, t)->Some_0->Ref_1, *x), !is_mut_ref(m, t),
{
    assert(unit_like(m, t, tfuel(m), true) is None);
}

/// One projection keeps the invariant, unless it is UB.
proof fn lemma_pstep(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: PRes, st: (Ty, Option<nat>), e: ProjectionElem)
    requires fr_ok(m, b, fr, ini), q_ok(m, b, fr, p, st), pstep(m, b, ini, st, e) is Some, !proj_ub(fr, p, e),
    ensures proj_step(fr, p, e) matches Some((q, _)) && q_ok(m, b, fr, q, pstep(m, b, ini, st, e)->Some_0) && q == match e {
        ProjectionElem::Deref => q, _ => extend(p, pe_of(fr, p, e)) }, !(e is Deref) ==> there(pres_val(fr, p)->Some_0, pe_of(fr, p, e)),
{
    hide(loc_at);
    hide(fr_ok);
    lemma_q_val(m, b, fr, p, st);
    let v = pres_val(fr, p)->Some_0;
    let (t, var) = st;
    match e {
        ProjectionElem::Deref => lemma_ref_val(m, t, v),
        ProjectionElem::Field(i, ft) => lemma_q_step(m, b, fr, p, st, PE::Field(i as nat)),
        ProjectionElem::Index(x) => {
            lemma_seq_val(m, t, v);
            assert(ini.contains(x as nat));
            assert(vt(m, b.locals@[x as int].ty, fr.locals[x as int])) by { reveal(fr_ok); }
            assert(x < fr.locals.len()) by { reveal(fr_ok); }
            lemma_int_val(m, b.locals@[x as int].ty, fr.locals[x as int]);
            let i = fr.locals[x as int]->Int_0;
            lemma_q_step(m, b, fr, p, st, PE::Index(i as nat));
        },
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
            lemma_seq_val(m, t, v);
            let n = v->Arr_0.len();
            lemma_q_step(m, b, fr, p, st, PE::Index(if from_end { (n - offset) as nat } else { offset as nat }));
        },
        ProjectionElem::Downcast(k) => {
            assert(strip_pat(m, t) == t);
            lemma_q_step(m, b, fr, p, st, PE::Variant(k as nat));
        },
        _ => {},
    }
}

/// The step of a location's path that projection `e` of `p` is, a deref aside.
pub open spec fn pe_of(fr: Frame, p: PRes, e: ProjectionElem) -> PE {
    match e {
        ProjectionElem::Field(i, _) => PE::Field(i as nat),
        ProjectionElem::Index(x) => PE::Index(fr.locals[x as int]->Int_0 as nat),
        ProjectionElem::ConstantIndex { offset, min_length: _, from_end } => PE::Index(if from_end { (pres_val(fr, p)->Some_0->Arr_0.len() - offset) as nat } else { offset as nat }),
        ProjectionElem::Downcast(k) => PE::Variant(k as nat),
        _ => PE::Field(0),
    }
}

/// None of the first `n` projections of `p` is UB.
pub open spec fn no_ub_to(fr: Frame, p: Place, n: nat) -> bool {
    forall|k: nat| k < n && #[trigger] places(fr, place_base(p), p.projection@, k) is Some
        ==> !proj_ub(fr, places(fr, place_base(p), p.projection@, k)->Some_0.0, p.projection@[k as int])
}

/// The first `n` projections of a readable place.
pub proof fn lemma_places(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place, n: nat)
    requires fr_ok(m, b, fr, ini), place_t(m, b, ini, p) is Some, no_ub_to(fr, p, n), n <= p.projection@.len(),
    ensures ({
        let t0 = b.locals@[p.local as int].ty;
        &&& places(fr, place_base(p), p.projection@, n) matches Some((q, _)) && pres_val(fr, q) matches Some(v)
            && if n == 0 { q == place_base(p) && v == fr.locals[p.local as int] }
               else { psteps(m, b, ini, t0, p.projection@, n) matches Some(st) && st_ok(m, st, v) }
        &&& psteps(m, b, ini, t0, p.projection@, n) matches Some(st) && tys_along(m, t0, p.projection@, n) == Some(st.0)
            && (n > 0 || !is_mut_ref(m, t0) ==> q_ok(m, b, fr, places(fr, place_base(p), p.projection@, n)->Some_0.0, st))
    }),
    decreases n,
{
    hide(fr_ok);
    hide(loc_at);
    hide(st_ok);
    hide(root_val);
    let ps = p.projection@;
    let k = p.local as nat;
    let t0 = b.locals@[k as int].ty;
    if n > 0 {
        let k1 = (n - 1) as nat;
        lemma_psteps_prefix(m, b, ini, t0, ps, n, ps.len());
        lemma_places(m, b, fr, ini, p, k1);
        let q = places(fr, place_base(p), ps, k1)->Some_0.0;
        let st = psteps(m, b, ini, t0, ps, k1)->Some_0;
        assert(!proj_ub(fr, q, ps[k1 as int]));
        if k1 == 0 && is_mut_ref(m, t0) {
            lemma_mut_local(m, b, fr, ini, k);
            lemma_mut_step(m, b, ini, t0, ps[0]);
            lemma_loc_at(m, b, fr, fr.locals[k as int]->Mut_0, pte(m, t0));
        } else {
            lemma_pstep(m, b, fr, ini, q, st, ps[k1 as int]);
        }
        lemma_q_val(m, b, fr, places(fr, place_base(p), ps, n)->Some_0.0, psteps(m, b, ini, t0, ps, n)->Some_0);
    } else {
        lemma_base(m, b, fr, ini, p);
    }
}

/// The only projection of a `&mut` is a deref.
proof fn lemma_mut_step(m: MirCrate, b: Body, ini: Set<nat>, t: Ty, e: ProjectionElem)
    requires is_mut_ref(m, t), pstep(m, b, ini, (t, None), e) is Some,
    ensures e is Deref, pstep(m, b, ini, (t, None), e) == Some((pte(m, t), None::<nat>)),
{
}

/// A place's local, before any projection.
proof fn lemma_base(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place)
    requires fr_ok(m, b, fr, ini), p.local < b.locals@.len(),
    ensures pres_val(fr, place_base(p)) == Some(fr.locals[p.local as int]),
        !is_mut_ref(m, b.locals@[p.local as int].ty) && ini.contains(p.local as nat) ==> q_ok(m, b, fr, place_base(p), (b.locals@[p.local as int].ty, None)),
{
    let k = p.local as nat;
    assert(read_at(fr.locals[k as int], Seq::<PE>::empty()) == fr.locals[k as int]);
    if !is_mut_ref(m, b.locals@[k as int].ty) && ini.contains(k) { assert(root_ok(m, b, fr, Root::Local(k))); }
}

/// The root a direct place's location has, after its first `n` projections.
pub open spec fn from_root(fr: Frame, p: Place, n: nat, r: Root) -> bool {
    if n > 0 && starts_deref(p) { fr.locals[p.local as int] matches Val::Mut(l) && r == l.root } else { r == Root::Local(p.local as nat) }
}

/// A direct place is a location.
proof fn lemma_direct(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place, n: nat)
    requires fr_ok(m, b, fr, ini), place_t(m, b, ini, p) is Some, no_ub_to(fr, p, n), n <= p.projection@.len(), direct(m, b, p),
    ensures places(fr, place_base(p), p.projection@, n) matches Some((PRes::At(l), _)) && from_root(fr, p, n, l.root),
    decreases n,
{
    hide(fr_ok);
    hide(loc_at);
    hide(st_ok);
    hide(root_val);
    hide(place_t);
    let ps = p.projection@;
    let t0 = b.locals@[p.local as int].ty;
    if n > 0 {
        let k1 = (n - 1) as nat;
        lemma_direct(m, b, fr, ini, p, k1);
        lemma_places(m, b, fr, ini, p, k1);
        lemma_places(m, b, fr, ini, p, n);
        let q = places(fr, place_base(p), ps, k1)->Some_0.0;
        assert(proj_step(fr, q, ps[k1 as int]) is Some);
        if ps[k1 as int] is Deref {
            assert(k1 == 0);
            assert(p.local < b.locals@.len() && (mut_par(m, b, p.local as nat) || ini.contains(p.local as nat))) by { reveal(place_t); }
            lemma_mut_local(m, b, fr, ini, p.local as nat);
        }
    }
}

/// A steady place's path is stable.
proof fn lemma_steady(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place, n: nat)
    requires fr_ok(m, b, fr, ini), place_t(m, b, ini, p) is Some, no_ub_to(fr, p, n), n <= p.projection@.len(), steady(m, b, ini, p),
        n > 0 || !is_mut_ref(m, b.locals@[p.local as int].ty),
    ensures places(fr, place_base(p), p.projection@, n) matches Some((PRes::At(l), _)) && from_root(fr, p, n, l.root) && root_ok(m, b, fr, l.root)
        && stab(m, b, fr, l, loc_t(m, b, fr, l)) && (psteps(m, b, ini, b.locals@[p.local as int].ty, p.projection@, n) matches Some((u, None)) && near(m, loc_t(m, b, fr, l), u)),
    decreases n,
{
    hide(fr_ok);
    hide(st_ok);
    hide(root_val);
    hide(place_t);
    let ps = p.projection@;
    let k = p.local as nat;
    let t0 = b.locals@[k as int].ty;
    assert(k < b.locals@.len() && if is_mut_ref(m, t0) { mut_par(m, b, k) || ini.contains(k) } else { ini.contains(k) }) by { reveal(place_t); }
    lemma_direct(m, b, fr, ini, p, n);
    lemma_places(m, b, fr, ini, p, n);
    if n == 0 {
        lemma_base(m, b, fr, ini, p);
        lemma_stab_root(m, b, fr, Root::Local(k));
    } else {
        let k1 = (n - 1) as nat;
        let q = places(fr, place_base(p), ps, k1)->Some_0.0;
        let e = ps[k1 as int];
        lemma_places(m, b, fr, ini, p, k1);
        if k1 == 0 && is_mut_ref(m, t0) {
            lemma_mut_local(m, b, fr, ini, k);
            lemma_mut_step(m, b, ini, t0, e);
        } else {
            lemma_steady(m, b, fr, ini, p, k1);
            let st = psteps(m, b, ini, t0, ps, k1)->Some_0;
            assert(steady_at(m, b, ini, p, k1));
            assert(!proj_ub(fr, q, e));
            lemma_pstep(m, b, fr, ini, q, st, e);
            let l = q->At_0;
            let pe = pe_of(fr, q, e);
            let u0 = loc_t(m, b, fr, l);
            lemma_stab(m, b, fr, l, u0);
            if e is Index || e is ConstantIndex {
                let x = pres_val(fr, q)->Some_0;
                lemma_q_val(m, b, fr, q, st);
                assert(vt(m, st.0, x)) by { reveal(st_ok); }
                if is_slice(m, u0) { lemma_slice_arr(m, u0, x); } else { lemma_arr_len(m, u0, x); }
            }
            let u1 = psteps(m, b, ini, t0, ps, n)->Some_0.0;
            assert(sstep(m, u0, pe, rlen(fr, l.root)) == Some(u1));
            lemma_stab_step(m, b, fr, l, u0, pe, u1);
            lemma_stab(m, b, fr, Loc { root: l.root, path: l.path.push(pe) }, u1);
        }
    }
}

proof fn lemma_psteps_prefix(m: MirCrate, b: Body, ini: Set<nat>, t: Ty, ps: Seq<ProjectionElem>, n: nat, k: nat)
    requires n <= k <= ps.len(), psteps(m, b, ini, t, ps, k) is Some,
    ensures psteps(m, b, ini, t, ps, n) is Some,
    decreases k - n,
{
    if n < k { lemma_psteps_prefix(m, b, ini, t, ps, n, (k - 1) as nat); }
}

/// Reading a readable place gives a value of its type, unless it is UB.
pub proof fn lemma_place(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place)
    requires fr_ok(m, b, fr, ini), place_t(m, b, ini, p) is Some, !place_ub(fr, p),
    ensures read_place(fr, p) matches Some((v, _)) && vt(m, place_t(m, b, ini, p)->Some_0, v), place_ty(m, b, p) == place_t(m, b, ini, p),
{
    lemma_places(m, b, fr, ini, p, p.projection@.len());
    if p.projection@.len() == 0 { assert(ini.contains(p.local as nat)); }
}

pub proof fn lemma_op(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, x: Operand)
    requires fr_ok(m, b, fr, ini), op_t(m, b, ini, x) is Some, !op_ub(fr, x),
    ensures eval_op(m, fr, x) matches Some((v, _, _)) && vt(m, op_t(m, b, ini, x)->Some_0, v), op_ty(m, b, x) == op_t(m, b, ini, x),
{
    match x {
        Operand::Copy(p) => lemma_place(m, b, fr, ini, p),
        Operand::Move(p) => lemma_place(m, b, fr, ini, p),
        _ => {},
    }
}

proof fn lemma_ops(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, xs: Seq<Operand>, n: nat)
    requires fr_ok(m, b, fr, ini), forall|k: int| 0 <= k < xs.len() ==> op_t(m, b, ini, #[trigger] xs[k]) is Some, !ops_ub(fr, xs), n <= xs.len(),
    ensures eval_ops(m, fr, xs, n) matches Some((vs, _, _)) && vs.len() == n && forall|k: int| 0 <= k < n ==> vt(m, op_t(m, b, ini, xs[k])->Some_0, #[trigger] vs[k]),
    decreases n,
{
    if n > 0 {
        lemma_ops(m, b, fr, ini, xs, (n - 1) as nat);
        assert(!op_ub(fr, xs[n - 1]));
        lemma_op(m, b, fr, ini, xs[n - 1]);
    }
}

/// A value of an argument of type `t`: a location for a `&mut`.
pub open spec fn varg(m: MirCrate, b: Body, fr: Frame, t: Ty, v: Val) -> bool { if is_mut_ref(m, t) { mut_ok(m, b, fr, t, v) } else { vt(m, t, v) } }

/// A whole `&mut` local, read.
proof fn lemma_mwhole(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place)
    requires fr_ok(m, b, fr, ini), mwhole(m, b, ini, p) is Some,
    ensures !place_ub(fr, p), read_place(fr, p) matches Some((v, _)) && mut_ok(m, b, fr, mwhole(m, b, ini, p)->Some_0, v), place_ty(m, b, p) == mwhole(m, b, ini, p),
{
    lemma_mut_local(m, b, fr, ini, p.local as nat);
    lemma_base(m, b, fr, ini, p);
}

pub proof fn lemma_mop(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, x: Operand)
    requires fr_ok(m, b, fr, ini), mop_t(m, b, ini, x) is Some,
    ensures !op_ub(fr, x), eval_op(m, fr, x) matches Some((v, _, _)) && mut_ok(m, b, fr, mop_t(m, b, ini, x)->Some_0, v), op_ty(m, b, x) == mop_t(m, b, ini, x),
{
    hide(fr_ok);
    hide(mut_ok);
    match x {
        Operand::Copy(p) => lemma_mwhole(m, b, fr, ini, p),
        Operand::Move(p) => lemma_mwhole(m, b, fr, ini, p),
        _ => {},
    }
}

pub proof fn lemma_aop(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, x: Operand)
    requires fr_ok(m, b, fr, ini), aop_t(m, b, ini, x) is Some, !op_ub(fr, x),
    ensures eval_op(m, fr, x) matches Some((v, _, _)) && varg(m, b, fr, aop_t(m, b, ini, x)->Some_0, v), op_ty(m, b, x) == aop_t(m, b, ini, x),
{
    hide(fr_ok);
    hide(mut_ok);
    hide(wt_rec);
    if mop_t(m, b, ini, x) is Some { lemma_mop(m, b, fr, ini, x); } else {
        lemma_op(m, b, fr, ini, x);
        lemma_no_mut(m, op_t(m, b, ini, x)->Some_0, eval_op(m, fr, x)->Some_0.0);
    }
}

proof fn lemma_aops(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, xs: Seq<Operand>, n: nat)
    requires fr_ok(m, b, fr, ini), forall|k: int| 0 <= k < xs.len() ==> aop_t(m, b, ini, #[trigger] xs[k]) is Some, !ops_ub(fr, xs), n <= xs.len(),
    ensures eval_ops(m, fr, xs, n) matches Some((vs, _, _)) && vs.len() == n && forall|k: int| 0 <= k < n ==> varg(m, b, fr, aop_t(m, b, ini, xs[k])->Some_0, #[trigger] vs[k]),
    decreases n,
{
    hide(fr_ok);
    hide(varg);
    hide(aop_t);
    if n > 0 {
        lemma_aops(m, b, fr, ini, xs, (n - 1) as nat);
        assert(!op_ub(fr, xs[n - 1]));
        lemma_aop(m, b, fr, ini, xs[n - 1]);
    }
}

// ------------------------------------------------------------------ rvalues

proof fn lemma_width(it: CTy)
    ensures 1 < pow2(bits(it)), pow2(bits(it)) - 1 <= u128::MAX,
{
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::power2::lemma2_to64_rest();
    vstd::arithmetic::power2::lemma_pow2_adds(64, 64);
    assert(0x1_0000_0000_0000_0000int * 0x1_0000_0000_0000_0000int == u128::MAX + 1) by (compute);
}

proof fn lemma_trunc(it: CTy, x: int)
    ensures (ctcore::sem::trunc(it, x) as nat) < pow2(bits(it)),
{
    lemma_width(it);
    let p = pow2(bits(it)) as int;
    assert(0 <= x % p < p) by (nonlinear_arith) requires p > 0;
}

proof fn lemma_binop(op: COp, it: CTy, a: u128, c: u128)
    ensures ({
        let cmp = op is Eq || op is Lt || op is Le || op is Ne || op is Ge || op is Gt;
        (binop(op, it, a, c) as nat) < pow2(bits(if cmp { CTy::Bool } else { it }))
    }),
{
    reveal(binop);
    lemma_width(it);
    lemma_width(CTy::Bool);
    let (x, y) = (ctcore::sem::ival(it, a), ctcore::sem::ival(it, c));
    let sh = (ctcore::sem::uval(it, c) % (bits(it) as int)) as nat;
    match op {
        COp::Add => lemma_trunc(it, x + y),
        COp::Sub => lemma_trunc(it, x - y),
        COp::Mul => lemma_trunc(it, x * y),
        COp::Div => lemma_trunc(it, ctcore::sem::tdiv(x, y)),
        COp::Rem => lemma_trunc(it, ctcore::sem::trem(x, y)),
        COp::BitXor => lemma_trunc(it, (a ^ c) as int),
        COp::BitAnd => lemma_trunc(it, (a & c) as int),
        COp::BitOr => lemma_trunc(it, (a | c) as int),
        COp::Shl => lemma_trunc(it, x * pow2(sh)),
        COp::Shr => lemma_trunc(it, x / (pow2(sh) as int)),
        _ => {},
    }
}

/// An `Arr` at a type whose elements are `e`.
proof fn lemma_arr_vt(m: MirCrate, t: Ty, vs: Seq<Val>, e: Ty)
    requires vs.len() <= USZ, forall|i: int| 0 <= i < vs.len() ==> vt(m, e, #[trigger] vs[i]),
        (rigid(m, t) matches Some(RigidTy::Array(e2, c)) && e2 == e && const_usize(m, c.id) == Some(vs.len() as u64))
            || rigid(m, t) == Some(RigidTy::Slice(e)) || vec_elem(m, t) == Some(e),
    ensures vt(m, t, Val::Arr(vs)),
{
    assert(strip_pat(m, t) == t);
}

/// A `&` of a sequence: its elements, and the same value at `&[e]`.
pub proof fn lemma_seq_ref(m: MirCrate, t: Ty, v: Val)
    requires seq_ref(m, t) is Some, vt(m, t, v),
    ensures shr_arr(v) matches Some(vs) && vs.len() <= USZ && forall|i: int| 0 <= i < vs.len() ==> vt(m, seq_ref(m, t)->Some_0, #[trigger] vs[i]),
        forall|t2: Ty| #[trigger] slice_ref(m, t2) == seq_ref(m, t) ==> vt(m, t2, v),
{
    let p = rigid(m, t)->Some_0->Ref_1;
    lemma_ref_val(m, t, v);
    lemma_seq_val(m, p, *v->Shr_0);
    let vs = v->Shr_0->Arr_0;
    let e = seq_ref(m, t)->Some_0;
    assert forall|t2: Ty| #[trigger] slice_ref(m, t2) == seq_ref(m, t) implies vt(m, t2, v) by {
        lemma_arr_vt(m, rigid(m, t2)->Some_0->Ref_1, vs, e);
        assert(strip_pat(m, t2) == t2);
    }
}

proof fn lemma_shr_vt(m: MirCrate, t: Ty, v: Val)
    requires rigid(m, t) matches Some(RigidTy::Ref(_, q, Mutability::Not)) && vt(m, q, v),
    ensures vt(m, t, Val::Shr(Box::new(v))),
{
    assert(strip_pat(m, t) == t);
}

proof fn lemma_int_vt(m: MirCrate, t: Ty, n: u128)
    requires int_ty(m, t) matches Some(it) && (n as nat) < pow2(bits(it)),
    ensures vt(m, t, Val::Int(n)),
{
    assert(strip_pat(m, t) == t);
}

/// A length is a `usize`.
proof fn lemma_len_vt(m: MirCrate, t: Ty, n: nat)
    requires int_ty(m, t) == Some(CTy::Usize), n <= USZ,
    ensures vt(m, t, Val::Int(n as u128)),
{
    vstd::arithmetic::power2::lemma2_to64_rest();
    lemma_int_vt(m, t, n as u128);
}

proof fn lemma_agg(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, ak: AggregateKind, xs: Vec<Operand>, t: Ty)
    requires fr_ok(m, b, fr, ini), rv_t(m, b, ini, Rvalue::Aggregate(ak, xs), t), rv_ok(m, b, Rvalue::Aggregate(ak, xs)), !ops_ub(fr, xs@),
    ensures rv_agg(m, fr, ak, xs@) matches Some((v, _, _)) && vt(m, t, v),
{
    lemma_ops(m, b, fr, ini, xs@, xs@.len());
    let vs = eval_ops(m, fr, xs@, xs@.len())->Some_0.0;
    assert(strip_pat(m, t) == t);
    assert forall|i: int| 0 <= i < vs.len() implies vt(m, op_t(m, b, ini, xs@[i])->Some_0, #[trigger] vs[i]) by {}
    match ak {
        AggregateKind::Array(_) => {
            let e = rigid(m, t)->Some_0->Array_0;
            assert forall|i: int| 0 <= i < vs.len() implies vt(m, e, #[trigger] vs[i]) by { assert(op_t(m, b, ini, xs@[i]) == Some(e)); }
            lemma_arr_vt(m, t, vs, e);
        },
        AggregateKind::Tuple => {
            let ts = rigid(m, t)->Some_0->Tuple_0;
            assert forall|i: int| 0 <= i < vs.len() implies vt(m, ts@[i], #[trigger] vs[i]) by { assert(op_t(m, b, ini, xs@[i]) == Some(ts@[i])); }
        },
        AggregateKind::Adt(_, k, _, _, _) => {
            let fs = adt_row(m, t)->Some_0.variants@[k as int].fields@;
            assert forall|i: int| 0 <= i < vs.len() implies vt(m, fs[i], #[trigger] vs[i]) by { assert(op_t(m, b, ini, xs@[i]) == Some(fs[i])); }
        },
        _ => {},
    }
}

proof fn lemma_rv_bin(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, op: BinOp, x: Operand, y: Operand, t: Ty)
    requires fr_ok(m, b, fr, ini), rv_t(m, b, ini, Rvalue::BinaryOp(op, x, y), t), rv_ok(m, b, Rvalue::BinaryOp(op, x, y)), !rv_ub(m, b, fr, Rvalue::BinaryOp(op, x, y)),
    ensures eval_rv(m, b, fr, Rvalue::BinaryOp(op, x, y)) matches Some((v, _, _)) && vt(m, t, v),
{
    hide(fr_ok);
    hide(vt);
    hide(op_ub);
    hide(op_t);
    hide(eval_op);
    hide(op_ty);
    hide(int_ty);
    hide(bin_ok);
    lemma_op(m, b, fr, ini, x);
    lemma_op(m, b, fr, ini, y);
    let (tx, ty) = (op_t(m, b, ini, x)->Some_0, op_t(m, b, ini, y)->Some_0);
    lemma_int_val(m, tx, eval_op(m, fr, x)->Some_0.0);
    lemma_int_val(m, ty, eval_op(m, fr, y)->Some_0.0);
    let (a, c) = (eval_op(m, fr, x)->Some_0.0->Int_0, eval_op(m, fr, y)->Some_0.0->Int_0);
    lemma_binop(core_bin(op)->Some_0, int_ty(m, tx)->Some_0, a, c);
    lemma_int_vt(m, t, binop(core_bin(op)->Some_0, int_ty(m, tx)->Some_0, a, c));
}

proof fn lemma_rv_un(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, op: UnOp, x: Operand, t: Ty)
    requires fr_ok(m, b, fr, ini), rv_t(m, b, ini, Rvalue::UnaryOp(op, x), t), rv_ok(m, b, Rvalue::UnaryOp(op, x)), !rv_ub(m, b, fr, Rvalue::UnaryOp(op, x)),
    ensures eval_rv(m, b, fr, Rvalue::UnaryOp(op, x)) matches Some((v, _, _)) && vt(m, t, v),
{
    hide(fr_ok);
    hide(op_ub);
    hide(op_t);
    hide(eval_op);
    hide(op_ty);
    if op is PtrMetadata && (mop_t(m, b, ini, x) matches Some(tm) && mslice(m, tm)) {
        lemma_mlen(m, b, fr, ini, x, t);
        return;
    }
    lemma_op(m, b, fr, ini, x);
    let tx = op_t(m, b, ini, x)->Some_0;
    let v = eval_op(m, fr, x)->Some_0.0;
    if op is PtrMetadata {
        lemma_seq_ref(m, tx, v);
        lemma_len_vt(m, t, shr_arr(v)->Some_0.len());
    } else {
        lemma_int_val(m, tx, v);
        let it = int_ty(m, tx)->Some_0;
        lemma_unop(if op is Not { CUn::Not } else { CUn::Neg }, it, v->Int_0);
        lemma_int_vt(m, t, unop(if op is Not { CUn::Not } else { CUn::Neg }, it, v->Int_0));
    }
}

/// The length of a slice behind a `&mut` local.
proof fn lemma_mlen(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, x: Operand, t: Ty)
    requires fr_ok(m, b, fr, ini), mop_t(m, b, ini, x) matches Some(tm) && mslice(m, tm), int_ty(m, t) == Some(CTy::Usize),
    ensures eval_rv(m, b, fr, Rvalue::UnaryOp(UnOp::PtrMetadata, x)) matches Some((v, _, _)) && vt(m, t, v),
{
    hide(fr_ok);
    hide(wt_rec);
    hide(loc_ok);
    hide(eval_op);
    hide(op_ty);
    hide(mop_t);
    lemma_mop(m, b, fr, ini, x);
    let tm = mop_t(m, b, ini, x)->Some_0;
    let l = eval_op(m, fr, x)->Some_0.0->Mut_0;
    lemma_loc_at(m, b, fr, l, pte(m, tm));
    let v = load(fr, l)->Some_0;
    lemma_seq_val(m, pte(m, tm), v);
    lemma_len_vt(m, t, v->Arr_0.len());
}

/// A typed rvalue of a `&mut` type has a location for its value, unless it is UB.
pub proof fn lemma_mrv(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, rv: Rvalue, t: Ty)
    requires fr_ok(m, b, fr, ini), mrv_t(m, b, ini, rv, t), !rv_ub(m, b, fr, rv),
    ensures eval_rv(m, b, fr, rv) matches Some((v, _, _)) && mut_ok(m, b, fr, t, v),
{
    hide(fr_ok);
    match rv {
        Rvalue::Use(x, _) => lemma_mop(m, b, fr, ini, x),
        Rvalue::CopyForDeref(p) => lemma_mwhole(m, b, fr, ini, p),
        Rvalue::Cast(_, x, _) => lemma_mop(m, b, fr, ini, x),
        Rvalue::Ref(_, _, p) => lemma_borrow(m, b, fr, ini, p, t),
        _ => {},
    }
}

proof fn lemma_borrow(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place, t: Ty)
    requires fr_ok(m, b, fr, ini), !place_ub(fr, p), is_mut_ref(m, t),
        place_t(m, b, ini, p) == Some(pte(m, t)) && steady(m, b, ini, p) && (starts_deref(p) || lent(b, p.local as nat)),
    ensures eval_place(fr, p) matches Some((PRes::At(l), _)) && mut_ok(m, b, fr, t, Val::Mut(l)),
{
    lemma_steady(m, b, fr, ini, p, p.projection@.len());
    if starts_deref(p) { lemma_mut_local(m, b, fr, ini, p.local as nat); }
}

proof fn lemma_unop(op: CUn, it: CTy, a: u128)
    ensures (unop(op, it, a) as nat) < pow2(bits(it)),
{
    reveal(unop);
    lemma_width(it);
    lemma_trunc(it, pow2(bits(it)) - 1 - ctcore::sem::uval(it, a));
    lemma_trunc(it, -ctcore::sem::ival(it, a));
}

proof fn lemma_cast(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, ck: CastKind, x: Operand, t: Ty)
    requires fr_ok(m, b, fr, ini), rv_t(m, b, ini, Rvalue::Cast(ck, x, t), t), rv_ok(m, b, Rvalue::Cast(ck, x, t)), !op_ub(fr, x),
    ensures rv_cast(m, b, fr, ck, x, t) matches Some((v, _, _)) && vt(m, t, v),
{
    lemma_op(m, b, fr, ini, x);
    let tx = op_t(m, b, ini, x)->Some_0;
    let v = eval_op(m, fr, x)->Some_0.0;
    match ck {
        CastKind::IntToInt => {
            lemma_int_val(m, tx, v);
            reveal(cast);
            let (f, g) = (int_ty(m, tx)->Some_0, int_ty(m, t)->Some_0);
            lemma_trunc(g, ctcore::sem::ival(f, v->Int_0));
            lemma_int_vt(m, t, cast(f, g, v->Int_0));
        },
        CastKind::PointerCoercion(PointerCoercion::Unsize) => lemma_seq_ref(m, tx, v),
        _ => {
            assert(strip_pat(m, tx) == tx && strip_pat(m, t) == t);
            assert(v is Unit);
        },
    }
}

/// A typed rvalue has a value of its type, unless it is UB.
pub proof fn lemma_rv(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, rv: Rvalue, t: Ty)
    requires fr_ok(m, b, fr, ini), rv_t(m, b, ini, rv, t), rv_ok(m, b, rv), !rv_ub(m, b, fr, rv),
    ensures eval_rv(m, b, fr, rv) matches Some((v, _, _)) && vt(m, t, v),
{
    match rv {
        Rvalue::Repeat(..) | Rvalue::Ref(..) | Rvalue::Discriminant(_) => lemma_rv_rest(m, b, fr, ini, rv, t),
        _ => lemma_rv_ops(m, b, fr, ini, rv, t),
    }
}

proof fn lemma_rv_ops(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, rv: Rvalue, t: Ty)
    requires fr_ok(m, b, fr, ini), rv_t(m, b, ini, rv, t), rv_ok(m, b, rv), !rv_ub(m, b, fr, rv),
        !(rv is Repeat || rv is Ref || rv is Discriminant),
    ensures eval_rv(m, b, fr, rv) matches Some((v, _, _)) && vt(m, t, v),
{
    match rv {
        Rvalue::Use(x, _) => lemma_op(m, b, fr, ini, x),
        Rvalue::CopyForDeref(p) => lemma_place(m, b, fr, ini, p),
        Rvalue::BinaryOp(op, x, y) => lemma_rv_bin(m, b, fr, ini, op, x, y, t),
        Rvalue::UnaryOp(op, x) => lemma_rv_un(m, b, fr, ini, op, x, t),
        Rvalue::Cast(ck, x, _) => lemma_cast(m, b, fr, ini, ck, x, t),
        Rvalue::Aggregate(ak, xs) => lemma_agg(m, b, fr, ini, ak, xs, t),
        _ => {},
    }
}

proof fn lemma_rv_rest(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, rv: Rvalue, t: Ty)
    requires fr_ok(m, b, fr, ini), rv_t(m, b, ini, rv, t), rv_ok(m, b, rv), !rv_ub(m, b, fr, rv),
        rv is Repeat || rv is Ref || rv is Discriminant,
    ensures eval_rv(m, b, fr, rv) matches Some((v, _, _)) && vt(m, t, v),
{
    hide(fr_ok);
    hide(vt);
    match rv {
        Rvalue::Repeat(x, c) => lemma_rv_repeat(m, b, fr, ini, x, c, t),
        Rvalue::Ref(r, k, p) => {
            lemma_place(m, b, fr, ini, p);
            lemma_shr_vt(m, t, read_place(fr, p)->Some_0.0);
        },
        Rvalue::Discriminant(p) => lemma_rv_discr(m, b, fr, ini, p, t),
        _ => {},
    }
}

proof fn lemma_rv_repeat(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, x: Operand, c: TyConst, t: Ty)
    requires fr_ok(m, b, fr, ini), rv_t(m, b, ini, Rvalue::Repeat(x, c), t), rv_ok(m, b, Rvalue::Repeat(x, c)), !rv_ub(m, b, fr, Rvalue::Repeat(x, c)),
    ensures eval_rv(m, b, fr, Rvalue::Repeat(x, c)) matches Some((v, _, _)) && vt(m, t, v),
{
    hide(fr_ok);
    hide(vt);
    lemma_op(m, b, fr, ini, x);
    let v = eval_op(m, fr, x)->Some_0.0;
    let n = const_usize(m, c.id)->Some_0;
    lemma_arr_vt(m, t, Seq::new(n as nat, |_i: int| v), rigid(m, t)->Some_0->Array_0);
}

/// A value of an enum type is a variant of it, or the `Unit` of a unit-like one (which has a single variant).
proof fn lemma_enum_val(m: MirCrate, q: Ty, it: CTy, v: Val)
    requires vt(m, q, v), discr_t(m, q, it),
    ensures v is Adt ==> v->Adt_0 < adt_row(m, q)->Some_0.variants@.len(), v is Adt || v is Unit,
        v is Unit ==> adt_row(m, q)->Some_0.variants@.len() == 1 && unit_like(m, q, tfuel(m), true) is Some,
{
    assert(strip_pat(m, q) == q);
}

proof fn lemma_rv_discr(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place, t: Ty)
    requires fr_ok(m, b, fr, ini), rv_t(m, b, ini, Rvalue::Discriminant(p), t), rv_ok(m, b, Rvalue::Discriminant(p)),
        !rv_ub(m, b, fr, Rvalue::Discriminant(p)),
    ensures eval_rv(m, b, fr, Rvalue::Discriminant(p)) matches Some((v, _, _)) && vt(m, t, v),
{
    hide(fr_ok);
    hide(vt);
    lemma_place(m, b, fr, ini, p);
    let q = place_t(m, b, ini, p)->Some_0;
    let a = adt_row(m, q)->Some_0;
    let v = read_place(fr, p)->Some_0.0;
    lemma_enum_val(m, q, int_ty(m, t)->Some_0, v);
    let k = match v { Val::Adt(k, _) => k as int, _ => 0 };
    assert(a.variants@[k].discr is Some);
    lemma_int_vt(m, t, a.variants@[k].discr->Some_0);
}

// ------------------------------------------------------------------ statements

/// The frames differ at most in local `l`.
pub open spec fn same_but(f1: Frame, f2: Frame, l: nat) -> bool {
    f1.locals.len() == f2.locals.len() && forall|k: int| 0 <= k < f1.locals.len() && k != l ==> #[trigger] f2.locals[k] == f1.locals[k]
}

/// Of the locals, only those lent `&mut` may differ, and none unless `mu`.
pub open spec fn stays(b: Body, f1: Frame, f2: Frame, mu: bool) -> bool {
    f1.locals.len() == f2.locals.len() && forall|k: int| 0 <= k < f1.locals.len() && !(mu && lent(b, k as nat)) ==> #[trigger] f2.locals[k] == f1.locals[k]
}

/// What writing `v` to `p` does to the locals: a whole local takes it; a write to a part changes no other local; one behind a
/// `&mut` changes only lent ones.
pub open spec fn wrote(b: Body, f1: Frame, f2: Frame, p: Place, v: Val) -> bool {
    if starts_deref(p) { stays(b, f1, f2, true) }
    else { same_but(f1, f2, p.local as nat) && (p.projection@.len() == 0 ==> p.local < f2.locals.len() && f2.locals[p.local as int] == v) }
}

/// A step of a run keeps the types: `ini` still holds, no slice behind a parameter changed its length, and what held a value
/// of its type still does.
pub open spec fn steps_to(m: MirCrate, b: Body, f1: Frame, f2: Frame, ini: Set<nat>) -> bool { fr_ok(m, b, f2, ini) && keeps(m, b, f1, f2) && slens(m, b, f1, f2) }

/// `l` is where `p`, a `t`, is written.
pub open spec fn dest_ok(m: MirCrate, b: Body, fr: Frame, p: Place, l: Loc, t: Ty) -> bool {
    if p.projection@.len() == 0 { l == (Loc { root: Root::Local(p.local as nat), path: seq![] }) && p.local < b.locals@.len() && t == b.locals@[p.local as int].ty && !is_mut_ref(m, t) }
    else {
        root_ok(m, b, fr, l.root) && exact(m, b, l, t) && has(root_val(fr, l.root)->Some_0, l.path) && !is_slice(m, t)
            && if starts_deref(p) { l.root matches Root::Local(n) ==> lent(b, n) } else { l.root == Root::Local(p.local as nat) }
    }
}

/// After a write to root `r` that keeps the types, the frame is good.
proof fn lemma_fr_put(m: MirCrate, b: Body, f1: Frame, f2: Frame, ini: Set<nat>, i2: Set<nat>, r: Root)
    requires fr_ok(m, b, f1, ini), only(f1, f2, r), keeps(m, b, f1, f2), root_ok(m, b, f2, r),
        forall|k: nat| #[trigger] i2.contains(k) ==> ini.contains(k) || r == Root::Local(k),
    ensures fr_ok(m, b, f2, i2),
{
    hide(wt_rec);
    hide(loc_ok);
    assert forall|k: nat| #[trigger] i2.contains(k) implies k < b.locals@.len() && if is_mut_ref(m, b.locals@[k as int].ty) { mut_par(m, b, k) || mut_ok(m, b, f2, b.locals@[k as int].ty, f2.locals[k as int]) }
        else { vt(m, b.locals@[k as int].ty, f2.locals[k as int]) } by {
        if r != Root::Local(k) {
            assert(ini.contains(k));
            assert(f2.locals[k as int] == f1.locals[k as int]);
            if is_mut_ref(m, b.locals@[k as int].ty) && !mut_par(m, b, k) { lemma_loc_keep(m, b, f1, f2, f1.locals[k as int]->Mut_0, pte(m, b.locals@[k as int].ty)); }
        }
    }
    assert forall|k: nat| #[trigger] mut_par(m, b, k) implies f2.locals[k as int] == Val::Mut(slot_loc(k)) && k - 1 < f2.slots.len()
            && vt(m, rigid(m, b.locals@[k as int].ty)->Some_0->Ref_1, f2.slots[k - 1]) by {
        assert(f2.locals[k as int] == f1.locals[k as int]);
        if r != Root::Slot((k - 1) as nat) { assert(f2.slots[k - 1] == f1.slots[k - 1]); }
    }
}

/// A write of a well-typed value where a destination is.
pub proof fn lemma_store_at(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place, l: Loc, t: Ty, v: Val)
    requires fr_ok(m, b, fr, ini), dest_ok(m, b, fr, p, l, t), vt(m, t, v),
    ensures store(fr, l, v) matches Some(f2) && steps_to(m, b, fr, f2, ini_put(ini, p)) && wrote(b, fr, f2, p, v),
{
    hide(wt_rec);
    if p.projection@.len() == 0 {
        let k = p.local as nat;
        let f2 = store(fr, l, v)->Some_0;
        assert(write_at(fr.locals[k as int], l.path, v) == v);
        assert(f2.locals == fr.locals.update(k as int, v) && f2.slots == fr.slots);
        assert(root_ok(m, b, f2, l.root));
        lemma_keeps_local(m, b, fr, f2, k);
        lemma_fr_put(m, b, fr, f2, ini, ini_put(ini, p), l.root);
    } else {
        lemma_put(m, b, fr, l, t, v);
        lemma_fr_put(m, b, fr, store(fr, l, v)->Some_0, ini, ini_put(ini, p), l.root);
    }
}

/// Where a typed destination is.
pub proof fn lemma_dest(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place)
    requires fr_ok(m, b, fr, ini), dest_t(m, b, ini, p) is Some, !place_ub(fr, p),
    ensures eval_place(fr, p) matches Some((PRes::At(l), _)) && dest_ok(m, b, fr, p, l, dest_t(m, b, ini, p)->Some_0), place_ty(m, b, p) == dest_t(m, b, ini, p),
{
    let n = p.projection@.len();
    if n > 0 {
        lemma_direct(m, b, fr, ini, p, n);
        lemma_places(m, b, fr, ini, p, n);
        if starts_deref(p) { lemma_mut_local(m, b, fr, ini, p.local as nat); }
    }
}

/// A call's destination is found before the call and still there after it.
pub proof fn lemma_dest_keep(m: MirCrate, b: Body, fr: Frame, f2: Frame, ini: Set<nat>, p: Place)
    requires fr_ok(m, b, fr, ini), cdest_t(m, b, ini, p) is Some, !place_ub(fr, p), keeps(m, b, fr, f2),
    ensures eval_place(fr, p) matches Some((PRes::At(l), _)) && dest_ok(m, b, f2, p, l, cdest_t(m, b, ini, p)->Some_0),
{
    hide(fr_ok);
    hide(steady);
    lemma_dest(m, b, fr, ini, p);
    let n = p.projection@.len();
    if n > 0 {
        lemma_steady(m, b, fr, ini, p, n);
        let l = eval_place(fr, p)->Some_0.0->At_0;
        lemma_stab_keep(m, b, fr, f2, l, loc_t(m, b, fr, l));
        lemma_stab(m, b, f2, l, loc_t(m, b, fr, l));
    }
}

/// A `&mut` local set to a location.
pub proof fn lemma_store_mut(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place, v: Val)
    requires fr_ok(m, b, fr, ini), mut_dest(m, b, p), mut_ok(m, b, fr, b.locals@[p.local as int].ty, v),
    ensures !place_ub(fr, p), eval_place(fr, p) matches Some((PRes::At(l), _)) && store(fr, l, v) matches Some(f2) && steps_to(m, b, fr, f2, ini_put(ini, p)) && wrote(b, fr, f2, p, v),
{
    hide(wt_rec);
    hide(loc_ok);
    let k = p.local as nat;
    let l = Loc { root: Root::Local(k), path: Seq::<PE>::empty() };
    let f2 = store(fr, l, v)->Some_0;
    assert(write_at(fr.locals[k as int], l.path, v) == v);
    assert(f2.locals == fr.locals.update(k as int, v) && f2.slots == fr.slots);
    lemma_keeps_local(m, b, fr, f2, k);
    lemma_loc_keep(m, b, fr, f2, v->Mut_0, pte(m, b.locals@[k as int].ty));
    assert forall|j: nat| #[trigger] ini_put(ini, p).contains(j) implies j < b.locals@.len() && if is_mut_ref(m, b.locals@[j as int].ty) { mut_par(m, b, j) || mut_ok(m, b, f2, b.locals@[j as int].ty, f2.locals[j as int]) }
        else { vt(m, b.locals@[j as int].ty, f2.locals[j as int]) } by {
        if j != k {
            assert(ini.contains(j));
            if is_mut_ref(m, b.locals@[j as int].ty) && !mut_par(m, b, j) { lemma_loc_keep(m, b, fr, f2, fr.locals[j as int]->Mut_0, pte(m, b.locals@[j as int].ty)); }
        }
    }
}

pub proof fn lemma_stmt(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, s: Statement)
    requires fr_ok(m, b, fr, ini), stmt_t(m, b, ini, s), stmt_ok(m, b, s), !stmt_ub(m, b, fr, s),
    ensures exec_stmt(m, b, fr, s) matches Some((f2, _, _)) && steps_to(m, b, fr, f2, match s.kind { StatementKind::Assign(p, _) => ini_put(ini, p), _ => ini })
        && (s.kind matches StatementKind::Assign(p, rv) ==> eval_rv(m, b, fr, rv) matches Some((v, _, _)) && wrote(b, fr, f2, p, v)),
{
    hide(fr_ok);
    hide(rv_ub);
    hide(place_ub);
    hide(rv_t);
    hide(mrv_t);
    hide(dest_t);
    hide(eval_rv);
    hide(eval_place);
    hide(store);
    hide(wrote);
    hide(mut_ok);
    hide(rv_ok);
    hide(dest_ok);
    hide(place_ok);
    reveal(exec_stmt);
    lemma_keeps_refl(m, b, fr);
    if let StatementKind::Assign(p, rv) = s.kind {
        if mut_dest(m, b, p) {
            lemma_mrv(m, b, fr, ini, rv, b.locals@[p.local as int].ty);
            lemma_store_mut(m, b, fr, ini, p, eval_rv(m, b, fr, rv)->Some_0.0);
        } else {
            let t = dest_t(m, b, ini, p)->Some_0;
            lemma_rv(m, b, fr, ini, rv, t);
            lemma_dest(m, b, fr, ini, p);
            lemma_store_at(m, b, fr, ini, p, eval_place(fr, p)->Some_0.0->At_0, t, eval_rv(m, b, fr, rv)->Some_0.0);
        }
    }
}

pub proof fn lemma_stmts(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, ss: Seq<Statement>, n: nat)
    requires fr_ok(m, b, fr, ini), n <= ss.len(), forall|k: int| 0 <= k < ss.len() ==> stmt_t(m, b, ini_after(ini, ss, k as nat), #[trigger] ss[k]),
        forall|k: int| 0 <= k < ss.len() ==> stmt_ok(m, b, #[trigger] ss[k]), !stmts_ub(m, b, fr, ss, n),
    ensures exec_stmts(m, b, fr, ss, n) matches Some((f2, _, _)) && fr_ok(m, b, f2, ini_after(ini, ss, n)) && slens(m, b, fr, f2),
    decreases n,
{
    hide(fr_ok);
    hide(stmt_t);
    hide(stmt_ok);
    hide(stmt_ub);
    hide(wrote);
    if n > 0 {
        lemma_stmts(m, b, fr, ini, ss, (n - 1) as nat);
        lemma_stmt(m, b, exec_stmts(m, b, fr, ss, (n - 1) as nat)->Some_0.0, ini_after(ini, ss, (n - 1) as nat), ss[n - 1]);
    }
}

// ------------------------------------------------------------------ calls

/// A std row on well-typed arguments gives a value of its result type and leaves the frame, or panics.
proof fn lemma_std_plain(m: MirCrate, f: StdFn, dty: Option<Ty>, ts: Seq<Ty>, vs: Seq<Val>, fr: Frame, t: Ty)
    requires std_t(m, f, ts, t), vs.len() == ts.len(), forall|k: int| 0 <= k < vs.len() ==> vt(m, ts[k], #[trigger] vs[k]),
        !(ts.len() > 0 && is_mut_ref(m, ts[0])),
    ensures match std_apply(m, f, dty, vs, fr) { Some((v, f2, _, _)) => f2 == fr && vt(m, t, v), None => std_panics(f, vs, fr) },
{
    if ts.len() > 0 { assert(vt(m, ts[0], vs[0])); if int_ty(m, ts[0]) is Some { lemma_int_val(m, ts[0], vs[0]); } if seq_ref(m, ts[0]) is Some { lemma_seq_ref(m, ts[0], vs[0]); } }
    if ts.len() > 1 { assert(vt(m, ts[1], vs[1])); if int_ty(m, ts[1]) is Some { lemma_int_val(m, ts[1], vs[1]); } }
    if ts.len() > 2 { assert(vt(m, ts[2], vs[2])); if int_ty(m, ts[2]) is Some { lemma_int_val(m, ts[2], vs[2]); } }
    match f {
        StdFn::VecNew | StdFn::VecWithCapacity => lemma_arr_vt(m, t, seq![], vec_elem(m, t)->Some_0),
        StdFn::VecFromElem => if vs[1]->Int_0 as nat <= USZ { lemma_arr_vt(m, t, Seq::new(vs[1]->Int_0 as nat, |_i: int| vs[0]), ts[0]); },
        StdFn::VecLen => lemma_len_vt(m, t, shr_arr(vs[0])->Some_0.len()),
        StdFn::VecIndex => {
            let (xs, i) = (shr_arr(vs[0])->Some_0, vs[1]->Int_0);
            if (i as nat) < xs.len() { assert(vt(m, seq_ref(m, ts[0])->Some_0, xs[i as int])); lemma_shr_vt(m, t, xs[i as int]); }
        },
        StdFn::SliceSubrange => {
            let (xs, lo, hi) = (shr_arr(vs[0])->Some_0, vs[1]->Int_0, vs[2]->Int_0);
            if lo <= hi && (hi as nat) <= xs.len() {
                let ys = xs.subrange(lo as int, hi as int);
                let e = seq_ref(m, ts[0])->Some_0;
                assert forall|i: int| 0 <= i < ys.len() implies vt(m, e, #[trigger] ys[i]) by { assert(vt(m, e, xs[lo + i])); }
                lemma_arr_vt(m, rigid(m, t)->Some_0->Ref_1, ys, e);
                lemma_shr_vt(m, t, Val::Arr(ys));
            }
        },
        StdFn::SliceToVec => lemma_arr_vt(m, t, shr_arr(vs[0])->Some_0, vec_elem(m, t)->Some_0),
        StdFn::Wrapping(op, it) => {
            lemma_binop(op, it, vs[0]->Int_0, vs[1]->Int_0);
            lemma_int_vt(m, t, binop(op, it, vs[0]->Int_0, vs[1]->Int_0));
        },
        _ => {},
    }
}

proof fn lemma_unit_ok(m: MirCrate, t: Ty)
    requires unit_ok(m, t),
    ensures vt(m, t, ul_val(m, t)),
{
    assert(strip_pat(m, t) == t);
}

/// Some type of `ts` is a `&mut`.
pub open spec fn has_mut(m: MirCrate, ts: Seq<Ty>) -> bool { exists|k: int| 0 <= k < ts.len() && is_mut_ref(m, #[trigger] ts[k]) }

pub open spec fn vargs(m: MirCrate, b: Body, fr: Frame, ts: Seq<Ty>, vs: Seq<Val>) -> bool {
    vs.len() == ts.len() && forall|k: int| 0 <= k < vs.len() ==> varg(m, b, fr, ts[k], #[trigger] vs[k])
}

/// The `Vec` behind a `&mut` argument, and a write of new elements to it.
proof fn lemma_vec_put(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, t: Ty, v: Val)
    requires fr_ok(m, b, fr, ini), vec_mut(m, t) is Some, mut_ok(m, b, fr, t, v),
    ensures mut_arr(fr, v) matches Some((l, xs)) && xs.len() <= USZ && (forall|i: int| 0 <= i < xs.len() ==> vt(m, vec_mut(m, t)->Some_0, #[trigger] xs[i]))
        && forall|ys: Seq<Val>| ys.len() <= USZ && (forall|i: int| 0 <= i < ys.len() ==> vt(m, vec_mut(m, t)->Some_0, #[trigger] ys[i])) ==>
            (#[trigger] store(fr, l, Val::Arr(ys)) matches Some(f2) && steps_to(m, b, fr, f2, ini) && stays(b, fr, f2, true)),
{
    hide(fr_ok);
    let p = pte(m, t);
    let e = vec_mut(m, t)->Some_0;
    let l = v->Mut_0;
    lemma_loc_at(m, b, fr, l, p);
    let x = load(fr, l)->Some_0;
    lemma_seq_val(m, p, x);
    assert forall|ys: Seq<Val>| ys.len() <= USZ && (forall|i: int| 0 <= i < ys.len() ==> vt(m, e, #[trigger] ys[i])) implies
            (#[trigger] store(fr, l, Val::Arr(ys)) matches Some(f2) && steps_to(m, b, fr, f2, ini) && stays(b, fr, f2, true)) by {
        lemma_arr_vt(m, p, ys, e);
        lemma_put(m, b, fr, l, p, Val::Arr(ys));
        lemma_fr_put(m, b, fr, store(fr, l, Val::Arr(ys))->Some_0, ini, ini, l.root);
    }
}

/// A std row that writes through a `&mut Vec`.
proof fn lemma_std_mut(m: MirCrate, b: Body, ini: Set<nat>, f: StdFn, dty: Option<Ty>, ts: Seq<Ty>, vs: Seq<Val>, fr: Frame, t: Ty)
    requires std_t(m, f, ts, t), fr_ok(m, b, fr, ini), vargs(m, b, fr, ts, vs), ts.len() > 0 && is_mut_ref(m, ts[0]),
    ensures match std_apply(m, f, dty, vs, fr) { Some((v, f2, _, _)) => steps_to(m, b, fr, f2, ini) && stays(b, fr, f2, true) && vt(m, t, v), None => std_panics(f, vs, fr) },
{
    hide(fr_ok);
    hide(mut_ok);
    hide(wt_rec);
    hide(store);
    assert(varg(m, b, fr, ts[0], vs[0]));
    if vec_mut(m, ts[0]) is Some {
        let e = vec_mut(m, ts[0])->Some_0;
        lemma_vec_put(m, b, fr, ini, ts[0], vs[0]);
        lemma_keeps_refl(m, b, fr);
        lemma_unit_ok(m, t);
        let (l, xs) = mut_arr(fr, vs[0])->Some_0;
        assert(varg(m, b, fr, ts[1], vs[1]));
        match f {
            StdFn::VecPush => { let ys = xs.push(vs[1]); assert forall|i: int| 0 <= i < ys.len() implies vt(m, e, #[trigger] ys[i]) by { if i < xs.len() { assert(ys[i] == xs[i]); } } },
            StdFn::VecExtendFromSlice => {
                lemma_seq_ref(m, ts[1], vs[1]);
                let zs = shr_arr(vs[1])->Some_0;
                let ys = xs + zs;
                assert forall|i: int| 0 <= i < ys.len() implies vt(m, e, #[trigger] ys[i]) by { if i < xs.len() { assert(ys[i] == xs[i]); } else { assert(ys[i] == zs[i - xs.len()]); } }
            },
            StdFn::VecTruncate => {
                lemma_int_val(m, ts[1], vs[1]);
                let n = vs[1]->Int_0 as int;
                if n <= xs.len() { let ys = xs.take(n); assert forall|i: int| 0 <= i < ys.len() implies vt(m, e, #[trigger] ys[i]) by { assert(ys[i] == xs[i]); } }
            },
            StdFn::VecSet => {
                lemma_int_val(m, ts[1], vs[1]);
                assert(varg(m, b, fr, ts[2], vs[2]));
                let n = vs[1]->Int_0 as int;
                if n < xs.len() { let ys = xs.update(n, vs[2]); assert forall|i: int| 0 <= i < ys.len() implies vt(m, e, #[trigger] ys[i]) by { if i != n { assert(ys[i] == xs[i]); } } }
            },
            _ => {},
        }
    }
}

/// A std row on well-typed arguments gives a value of its result type and keeps the frame's types, or panics.
proof fn lemma_std(m: MirCrate, b: Body, ini: Set<nat>, f: StdFn, dty: Option<Ty>, ts: Seq<Ty>, vs: Seq<Val>, fr: Frame, t: Ty)
    requires std_t(m, f, ts, t), fr_ok(m, b, fr, ini), vargs(m, b, fr, ts, vs),
    ensures match std_apply(m, f, dty, vs, fr) { Some((v, f2, _, _)) => steps_to(m, b, fr, f2, ini) && stays(b, fr, f2, has_mut(m, ts)) && vt(m, t, v), None => std_panics(f, vs, fr) },
{
    hide(fr_ok);
    hide(mut_ok);
    hide(wt_rec);
    if ts.len() > 0 && is_mut_ref(m, ts[0]) {
        lemma_std_mut(m, b, ini, f, dty, ts, vs, fr, t);
    } else {
        assert forall|k: int| 0 <= k < vs.len() implies vt(m, ts[k], #[trigger] vs[k]) by { assert(varg(m, b, fr, ts[k], vs[k])); lemma_std_tys(m, f, ts, t, k); }
        lemma_std_plain(m, f, dty, ts, vs, fr, t);
        lemma_keeps_refl(m, b, fr);
    }
}

/// Only a std row's first argument is a `&mut`.
proof fn lemma_std_tys(m: MirCrate, f: StdFn, ts: Seq<Ty>, t: Ty, k: int)
    requires std_t(m, f, ts, t), 0 <= k < ts.len(), k == 0 ==> !is_mut_ref(m, ts[0]),
    ensures !is_mut_ref(m, ts[k]),
{
    assert(ts.len() <= 3);
    if k == 1 { assert(!is_mut_ref(m, ts[1])); } else if k == 2 { assert(!is_mut_ref(m, ts[2])); }
}

proof fn lemma_leaf(m: MirCrate, b: Body, ini: Set<nat>, pol: CallPolicy, key: Seq<u8>, g: GenericArgs, ts: Seq<Ty>, vs: Seq<Val>, fr: Frame, t: Ty)
    requires leaf_t(m, pol, key, g, ts, t), leaf_ok(m, pol, key, g, vs.len(), Some(t)), fr_ok(m, b, fr, ini), vargs(m, b, fr, ts, vs),
    ensures match leaf_call(m, pol, key, g, Some(t), vs, fr) {
        Some((v, f2, _, _)) => steps_to(m, b, fr, f2, ini) && stays(b, fr, f2, has_mut(m, ts)) && vt(m, t, v), None => leaf_panics(m, pol, key, g, vs, fr) },
{
    hide(fr_ok);
    hide(mut_ok);
    hide(wt_rec);
    hide(std_apply);
    hide(std_t);
    hide(std_panics);
    lemma_keeps_refl(m, b, fr);
    if pol.declassify.contains(key) { assert(varg(m, b, fr, ts[0], vs[0])); }
    else if pol.ghost_unit.contains(key) { lemma_unit_ok(m, t); }
    else { lemma_std(m, b, ini, std_model(m, key, g)->Some_0, Some(t), ts, vs, fr, t); }
}

/// The induction hypothesis at fuel `f`: a run of a typed body that meets no UB does not get stuck, and returns a value
/// of its return type.
pub open spec fn tih(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>, f: nat) -> bool {
    forall|j: nat, bb: nat, fr: Frame| #![trigger rs(j).contains(bb), run_block(m, pol, inst_body(m, j)->Some_0, bb, fr, f)]
        s.contains(j) && rs(j).contains(bb) && fr_ok(m, inst_body(m, j)->Some_0, fr, at(j)(bb)) && !block_ub(m, pol, inst_body(m, j)->Some_0, bb, fr, f)
            ==> out_ok(m, inst_body(m, j)->Some_0, fr, run_block(m, pol, inst_body(m, j)->Some_0, bb, fr, f))
}

/// Not stuck; a completed run's return value is well typed, and so is what its `&mut` parameters point to, a slice there as long
/// as it was in `fr`.
pub open spec fn out_ok(m: MirCrate, b: Body, fr: Frame, o: Out) -> bool {
    !(o is Stuck) && (o matches Out::Done(f, _, _) ==> f.locals.len() > 0 && vt(m, b.locals@[0].ty, f.locals[0]) && slens(m, b, fr, f)
        && forall|k: nat| #[trigger] mut_par(m, b, k) ==> k - 1 < f.slots.len() && vt(m, pte(m, b.locals@[k as int].ty), f.slots[k - 1]))
}

/// Argument `j` is its parameter's type, or for a `&mut` its slot is the pointee's.
pub open spec fn arg_fit(m: MirCrate, b: Body, vs: Seq<Val>, sl: Seq<Val>, j: int) -> bool {
    let t = b.locals@[j + 1].ty;
    if is_mut_ref(m, t) { vt(m, rigid(m, t)->Some_0->Ref_1, sl[j]) } else { vt(m, t, vs[j]) }
}

/// The entry frame of a body whose parameters are `vs`, each well typed; a `&mut` parameter's slot is its pointee's.
pub proof fn lemma_entry_ok(m: MirCrate, b: Body, i: nat, vs: Seq<Val>, sl: Seq<Val>, ini: Set<nat>)
    requires inst_body(m, i) == Some(b), b.arg_count < b.locals@.len(), vs.len() == b.arg_count, sl.len() == vs.len(),
        forall|k: nat| #[trigger] ini.contains(k) ==> ini_entry(m, b, k),
        forall|j: int| 0 <= j < vs.len() ==> #[trigger] arg_fit(m, b, vs, sl, j),
    ensures fr_ok(m, b, mir_entry(m, i, vs, sl), ini),
{
    let fr = mir_entry(m, i, vs, sl);
    assert forall|k: nat| #[trigger] ini.contains(k) implies k < b.locals@.len()
        && if is_mut_ref(m, b.locals@[k as int].ty) { mut_par(m, b, k) || mut_ok(m, b, fr, b.locals@[k as int].ty, fr.locals[k as int]) }
            else { vt(m, b.locals@[k as int].ty, fr.locals[k as int]) } by {
        assert(ini_entry(m, b, k));
        if 1 <= k <= b.arg_count {
            let j = k - 1;
            assert(b.locals@[j + 1] == b.locals@[k as int]);
            assert(arg_fit(m, b, vs, sl, j));
        } else { lemma_unit_ok(m, b.locals@[k as int].ty); lemma_no_mut(m, b.locals@[k as int].ty, ul_val(m, b.locals@[k as int].ty)); }
    }
    assert forall|k: nat| #[trigger] mut_par(m, b, k) implies fr.locals[k as int] == Val::Mut(slot_loc(k)) && k - 1 < fr.slots.len()
            && vt(m, rigid(m, b.locals@[k as int].ty)->Some_0->Ref_1, fr.slots[k - 1]) by {
        let j = k - 1;
        assert(b.locals@[j + 1] == b.locals@[k as int]);
        assert(arg_fit(m, b, vs, sl, j));
    }
}

/// The write-back of slots that are their pointees' values, a slice as long as the one lent, keeps the types.
proof fn lemma_wb(m: MirCrate, b: Body, ini: Set<nat>, cb: Body, fr: Frame, vs: Seq<Val>, cs: Seq<Val>, n: nat)
    requires n <= vs.len(), cs.len() == vs.len(), fr_ok(m, b, fr, ini), forall|j: int| 0 <= j < vs.len() ==> #[trigger] back_ok(m, b, cb, fr, vs, cs, j),
    ensures write_back(m, cb, fr, vs, cs, n) matches Some(f2) && steps_to(m, b, fr, f2, ini)
        && stays(b, fr, f2, exists|j: int| 0 <= j < vs.len() && is_mut_ref(m, #[trigger] cb.locals@[j + 1].ty)),
    decreases n,
{
    hide(fr_ok);
    hide(loc_ok);
    hide(wt_rec);
    if n > 0 {
        lemma_wb(m, b, ini, cb, fr, vs, cs, (n - 1) as nat);
        let f = write_back(m, cb, fr, vs, cs, (n - 1) as nat)->Some_0;
        let j = n - 1;
        assert(back_ok(m, b, cb, fr, vs, cs, j));
        let t = cb.locals@[j + 1].ty;
        if is_mut_ref(m, t) {
            lemma_wb_one(m, b, ini, fr, f, vs[j]->Mut_0, pte(m, t), cs[j]);
            lemma_keeps_trans(m, b, fr, f, store(f, vs[j]->Mut_0, cs[j])->Some_0);
        }
    } else { lemma_keeps_refl(m, b, fr); }
}

/// Slot `j` can go back where argument `j` points.
pub open spec fn back_ok(m: MirCrate, b: Body, cb: Body, fr: Frame, vs: Seq<Val>, cs: Seq<Val>, j: int) -> bool {
    let t = cb.locals@[j + 1].ty;
    is_mut_ref(m, t) ==> mut_ok(m, b, fr, t, vs[j]) && vt(m, pte(m, t), cs[j]) && (is_slice(m, pte(m, t)) ==> alen(cs[j]) == alen(load(fr, vs[j]->Mut_0)->Some_0))
}

proof fn lemma_wb_one(m: MirCrate, b: Body, ini: Set<nat>, fr: Frame, f: Frame, l: Loc, p: Ty, w: Val)
    requires fr_ok(m, b, f, ini), keeps(m, b, fr, f), slens(m, b, fr, f), loc_ok(m, b, fr, l, p), vt(m, p, w),
        is_slice(m, p) ==> alen(w) == alen(load(fr, l)->Some_0),
    ensures store(f, l, w) matches Some(f2) && steps_to(m, b, f, f2, ini) && stays(b, f, f2, true),
{
    hide(fr_ok);
    hide(wt_rec);
    lemma_loc_keep(m, b, fr, f, l, p);
    let rt = root_t(m, b, l.root)->Some_0;
    let (v0, v) = (root_val(fr, l.root)->Some_0, root_val(f, l.root)->Some_0);
    let t0 = loc_t(m, b, fr, l);
    lemma_stab(m, b, fr, l, t0);
    lemma_stab(m, b, f, l, loc_t(m, b, f, l));
    lemma_stab_keep(m, b, fr, f, l, t0);
    lemma_leads(m, rt, v0, l.path, (t0, None));
    lemma_near_back(m, t0, p, read_at(v0, l.path), w);
    if is_slice(m, t0) && l.path.len() == 0 {
        assert(read_at(v0, l.path) == v0);
        if let Root::Slot(n) = l.root { assert(mut_par(m, b, n + 1)); }
    }
    lemma_put(m, b, f, l, t0, w);
    lemma_fr_put(m, b, f, store(f, l, w)->Some_0, ini, ini, l.root);
}

/// A `&mut` type has no location-free value.
proof fn lemma_no_mut(m: MirCrate, t: Ty, v: Val)
    requires vt(m, t, v),
    ensures !is_mut_ref(m, t),
{
    if is_mut_ref(m, t) { assert(strip_pat(m, t) == t); assert(unit_like(m, t, tfuel(m), true) is None); }
}

/// Local `k` of the entry set is one `ini_entry` allows.
pub open spec fn entry_set(m: MirCrate, b: Body, ini: Set<nat>) -> bool { forall|k: nat| #[trigger] ini.contains(k) ==> ini_entry(m, b, k) }

/// What `typed` says of an instance.
pub proof fn lemma_typed_at(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>, j: nat)
    requires typed(m, pol, s, rs, at), s.contains(j),
    ensures inst_body(m, j) is Some, sig_ok(m, inst_body(m, j)->Some_0), rs(j).contains(0), entry_set(m, inst_body(m, j)->Some_0, at(j)(0)),
{
    hide(block_t);
    hide(succs_in);
    hide(callees_in);
    hide(sig_ok);
    hide(locals_ok);
    hide(ini_entry);
    assert(body_in(m, pol, s, rs, j));
    assert(body_t(m, pol, rs, at, j));
}

/// What `typed` says of a block.
pub proof fn lemma_typed_block(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>, j: nat, bb: nat)
    requires typed(m, pol, s, rs, at), s.contains(j), rs(j).contains(bb),
    ensures ({
        let b = inst_body(m, j)->Some_0;
        let blk = b.blocks@[bb as int];
        &&& bb < b.blocks@.len() && block_ok(m, pol, b, blk) && block_t(m, pol, b, blk, at(j)(bb), at(j))
        &&& succs_in(blk.terminator.kind, rs(j)) && callees_in(m, pol, b, blk.terminator.kind, s)
    }),
{
    hide(block_t);
    hide(succs_in);
    hide(callees_in);
    hide(sig_ok);
    hide(locals_ok);
    hide(ini_entry);
    assert(body_in(m, pol, s, rs, j));
    assert(body_t(m, pol, rs, at, j));
}

/// An argument of its parameter's type can be passed and fits.
proof fn lemma_arg_ok(m: MirCrate, b: Body, cb: Body, fr: Frame, vs: Seq<Val>, k: int)
    requires 0 <= k < vs.len(), varg(m, b, fr, cb.locals@[k + 1].ty, vs[k]),
    ensures arg_ok(m, cb, fr, vs, k), arg_fit(m, cb, vs, call_slots(m, cb, fr, vs), k),
{
    hide(wt_rec);
    hide(loc_ok);
    let t = cb.locals@[k + 1].ty;
    if is_mut_ref(m, t) { lemma_loc_at(m, b, fr, vs[k]->Mut_0, pte(m, t)); }
}

/// Arguments of their parameters' types can be passed, and each fits.
pub proof fn lemma_args_ok(m: MirCrate, b: Body, cb: Body, fr: Frame, vs: Seq<Val>)
    requires cb.arg_count < cb.locals@.len(), vs.len() == cb.arg_count, forall|k: int| 0 <= k < vs.len() ==> varg(m, b, fr, cb.locals@[k + 1].ty, #[trigger] vs[k]),
    ensures args_ok(m, cb, fr, vs), forall|k: int| 0 <= k < vs.len() ==> #[trigger] arg_fit(m, cb, vs, call_slots(m, cb, fr, vs), k),
{
    hide(varg);
    hide(arg_ok);
    hide(arg_fit);
    hide(call_slots);
    assert forall|k: int| 0 <= k < vs.len() implies #[trigger] arg_fit(m, cb, vs, call_slots(m, cb, fr, vs), k) by { let v = vs[k]; lemma_arg_ok(m, b, cb, fr, vs, k); }
    assert forall|k: int| 0 <= k < vs.len() implies #[trigger] arg_ok(m, cb, fr, vs, k) by { let v = vs[k]; lemma_arg_ok(m, b, cb, fr, vs, k); }
}

pub proof fn lemma_run_entry(m: MirCrate, pol: CallPolicy, j: nat, b: Body, fr: Frame, f: nat)
    requires inst_body(m, j) == Some(b),
    ensures mir_run(m, pol, j, fr, f) == run_block(m, pol, b, 0, fr, f), run_ub(m, pol, j, fr, f) == block_ub(m, pol, b, 0, fr, f),
{
    hide(inst_body);
}

/// The callee's own run, from its entry frame.
proof fn lemma_callee_run(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    j: nat, cb: Body, vs: Seq<Val>, sl: Seq<Val>, f: nat)
    requires tih(m, pol, s, rs, at, f), typed(m, pol, s, rs, at), s.contains(j), inst_body(m, j) == Some(cb), vs.len() == cb.arg_count, sl.len() == vs.len(),
        forall|k: int| 0 <= k < vs.len() ==> #[trigger] arg_fit(m, cb, vs, sl, k),
        !run_ub(m, pol, j, mir_entry(m, j, vs, sl), f),
    ensures out_ok(m, cb, mir_entry(m, j, vs, sl), mir_run(m, pol, j, mir_entry(m, j, vs, sl), f)),
{
    hide(typed);
    hide(vt);
    hide(arg_fit);
    hide(tih);
    hide(fr_ok);
    hide(out_ok);
    hide(mir_entry);
    hide(inst_body);
    hide(sig_ok);
    hide(run_ub);
    hide(mir_run);
    hide(run_block);
    hide(block_ub);
    lemma_typed_at(m, pol, s, rs, at, j);
    assert(cb.arg_count < cb.locals@.len()) by { reveal(sig_ok); }
    lemma_entry_ok(m, cb, j, vs, sl, at(j)(0));
    let ef = mir_entry(m, j, vs, sl);
    lemma_run_entry(m, pol, j, cb, ef, f);
    lemma_tih_at(m, pol, s, rs, at, j, 0, ef, f);
}

/// Some parameter of `cb` is a `&mut`.
pub open spec fn mut_sig(m: MirCrate, cb: Body, n: int) -> bool { exists|j: int| 0 <= j < n && is_mut_ref(m, #[trigger] cb.locals@[j + 1].ty) }

/// What a callee's finished run gives its caller.
#[verifier::spinoff_prover]
proof fn lemma_ret(m: MirCrate, b: Body, ini: Set<nat>, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, cf: Frame, e: Seq<ctcore::sem::Event>, x: nat)
    requires inst_body(m, j) == Some(cb), fr_ok(m, b, fr, ini), vs.len() == cb.arg_count, cb.arg_count < cb.locals@.len(),
        forall|k: int| 0 <= k < vs.len() ==> varg(m, b, fr, cb.locals@[k + 1].ty, #[trigger] vs[k]),
        out_ok(m, cb, mir_entry(m, j, vs, call_slots(m, cb, fr, vs)), Out::Done(cf, e, x)),
    ensures return_to(m, cb, fr, vs, cf) matches Some((v, f2)) && steps_to(m, b, fr, f2, ini) && stays(b, fr, f2, mut_sig(m, cb, vs.len() as int)) && vt(m, cb.locals@[0].ty, v),
{
    hide(wt_rec);
    hide(mir_entry);
    hide(inst_body);
    hide(write_back);
    hide(fr_ok);
    hide(varg);
    hide(steps_to);
    hide(stays);
    hide(out_ok);
    hide(call_slots);
    hide(is_mut_ref);
    hide(back_ok);
    lemma_out_ev(m, cb, mir_entry(m, j, vs, call_slots(m, cb, fr, vs)), Out::Done(cf, e, x), Out::Done(cf, seq![], 0));
    lemma_back(m, b, cb, j, fr, vs, cf);
    lemma_wb(m, b, ini, cb, fr, vs, cf.slots, vs.len());
    assert(cf.locals.len() > 0 && vt(m, cb.locals@[0].ty, cf.locals[0])) by { reveal(out_ok); }
}

/// `body_call`, unfolded.
#[verifier::spinoff_prover]
proof fn lemma_bc_open(m: MirCrate, pol: CallPolicy, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat)
    requires fuel > 0, args_ok(m, cb, fr, vs),
    ensures ({
        let o = mir_run(m, pol, j, mir_entry(m, j, vs, call_slots(m, cb, fr, vs)), (fuel - 1) as nat);
        match body_call(m, pol, j, cb, vs, fr, fuel) {
            Ok((v, f2, _, _)) => o matches Out::Done(cf, _, _) && return_to(m, cb, fr, vs, cf) == Some((v, f2)),
            Err(x) => x == o || (x is Stuck && (o matches Out::Done(cf, _, _) && return_to(m, cb, fr, vs, cf) is None)),
        }
    }),
{
    hide(run_block);
    hide(args_ok);
    hide(mir_entry);
    hide(call_slots);
    hide(return_to);
    hide(inst_body);
}

#[verifier::spinoff_prover]
proof fn lemma_body(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    b: Body, ini: Set<nat>, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), s.contains(j), inst_body(m, j) == Some(cb), fr_ok(m, b, fr, ini),
        vs.len() == cb.arg_count, forall|k: int| 0 <= k < vs.len() ==> varg(m, b, fr, cb.locals@[k + 1].ty, #[trigger] vs[k]), !call_ub(m, pol, j, cb, vs, fr, fuel),
    ensures match body_call(m, pol, j, cb, vs, fr, fuel) {
        Ok((v, f2, _, _)) => steps_to(m, b, fr, f2, ini) && stays(b, fr, f2, mut_sig(m, cb, vs.len() as int)) && vt(m, cb.locals@[0].ty, v), Err(o) => !(o is Stuck) },
{
    hide(typed);
    hide(tih);
    hide(wt_rec);
    hide(args_ok);
    hide(mir_entry);
    hide(inst_body);
    hide(return_to);
    hide(fr_ok);
    hide(varg);
    hide(arg_fit);
    hide(steps_to);
    hide(stays);
    hide(out_ok);
    hide(mir_run);
    hide(body_call);
    hide(run_ub);
    hide(sig_ok);
    hide(call_slots);
    hide(is_mut_ref);
    hide(mut_sig);
    lemma_typed_at(m, pol, s, rs, at, j);
    assert(cb.arg_count < cb.locals@.len()) by { reveal(sig_ok); }
    lemma_args_ok(m, b, cb, fr, vs);
    let sl = call_slots(m, cb, fr, vs);
    assert(sl.len() == vs.len()) by { reveal(call_slots); }
    let f = (fuel - 1) as nat;
    lemma_bc_open(m, pol, j, cb, vs, fr, fuel);
    assert(!run_ub(m, pol, j, mir_entry(m, j, vs, sl), f)) by { lemma_cu_open(m, pol, j, cb, vs, fr, fuel); }
    lemma_callee_run(m, pol, s, rs, at, j, cb, vs, sl, f);
    let o = mir_run(m, pol, j, mir_entry(m, j, vs, sl), f);
    if let Out::Done(cf, e, x) = o { lemma_ret(m, b, ini, j, cb, vs, fr, cf, e, x); }
    assert(!(o is Stuck)) by { reveal(out_ok); }
}

/// `call_ub`, unfolded.
#[verifier::spinoff_prover]
proof fn lemma_cu_open(m: MirCrate, pol: CallPolicy, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat)
    requires fuel > 0, args_ok(m, cb, fr, vs),
    ensures call_ub(m, pol, j, cb, vs, fr, fuel) == run_ub(m, pol, j, mir_entry(m, j, vs, call_slots(m, cb, fr, vs)), (fuel - 1) as nat),
{
    hide(args_ok);
    hide(mir_entry);
    hide(call_slots);
    hide(inst_body);
}

/// A callee's final slots can go back.
proof fn lemma_back(m: MirCrate, b: Body, cb: Body, j: nat, fr: Frame, vs: Seq<Val>, cf: Frame)
    requires inst_body(m, j) == Some(cb), vs.len() == cb.arg_count, cb.arg_count < cb.locals@.len(), forall|k: int| 0 <= k < vs.len() ==> varg(m, b, fr, cb.locals@[k + 1].ty, #[trigger] vs[k]),
        out_ok(m, cb, mir_entry(m, j, vs, call_slots(m, cb, fr, vs)), Out::Done(cf, seq![], 0)),
    ensures cf.slots.len() == vs.len(), forall|k: int| 0 <= k < vs.len() ==> #[trigger] back_ok(m, b, cb, fr, vs, cf.slots, k),
{
    hide(wt_rec);
    hide(loc_ok);
    let sl = call_slots(m, cb, fr, vs);
    assert(mir_entry(m, j, vs, sl).slots == sl);
    assert forall|k: int| 0 <= k < vs.len() implies #[trigger] back_ok(m, b, cb, fr, vs, cf.slots, k) by {
        let v = vs[k];
        let n = (k + 1) as nat;
        assert(cb.locals@[n as int] == cb.locals@[k + 1]);
        if is_mut_ref(m, cb.locals@[k + 1].ty) { assert(mut_par(m, cb, n)); assert(sl[n - 1] == load(fr, v->Mut_0)->Some_0); }
    }
}

/// The arguments, the destination and the callee of a typed call, evaluated.
#[verifier::spinoff_prover]
pub proof fn lemma_call_parts(m: MirCrate, pol: CallPolicy, b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place, fr: Frame)
    requires call_ok(m, pol, b, func, args, dest), call_t(m, pol, b, ini, func, args, dest), fr_ok(m, b, fr, ini), !ops_ub(fr, args), !place_ub(fr, dest),
    ensures ({
        let (j, g) = callee_of(m, func)->Some_0;
        let key = m.insts@[j as int].key@;
        let ts = op_tys(m, b, ini, args);
        let dt = cdest_t(m, b, ini, dest);
        &&& callee_of(m, func) is Some && j < m.insts@.len() && dt is Some && place_ty(m, b, dest) == dt && ts.len() == args.len()
        &&& eval_ops(m, fr, args, args.len()) matches Some((vs, _, _)) && vargs(m, b, fr, ts, vs)
        &&& forall|k: int| 0 <= k < args.len() ==> op_ty(m, b, #[trigger] args[k]) == Some(ts[k])
        &&& if is_leaf(m, pol, key, g) { leaf_ok(m, pol, key, g, args.len(), dt) && leaf_t(m, pol, key, g, ts, dt->Some_0) }
            else { inst_body(m, j) matches Some(cb) && args.len() == cb.arg_count && cb.arg_count < cb.locals@.len() && cb.locals@[0].ty == dt->Some_0
                && forall|k: int| 0 <= k < args.len() ==> #[trigger] ts[k] == cb.locals@[k + 1].ty }
    }),
{
    hide(leaf_ok);
    hide(leaf_t);
    hide(varg);
    hide(is_leaf);
    hide(fr_ok);
    hide(aop_t);
    hide(steady);
    hide(dest_t);
    hide(dest_ok);
    lemma_aops(m, b, fr, ini, args, args.len());
    lemma_dest(m, b, fr, ini, dest);
    let ts = op_tys(m, b, ini, args);
    assert forall|k: int| 0 <= k < args.len() implies op_ty(m, b, #[trigger] args[k]) == Some(ts[k]) by {
        assert(!op_ub(fr, args[k]));
        lemma_aop(m, b, fr, ini, args[k]);
    }
}

/// Some argument is a `&mut`.
pub open spec fn mut_args(m: MirCrate, b: Body, args: Seq<Operand>) -> bool { exists|k: int| 0 <= k < args.len() && (op_ty(m, b, #[trigger] args[k]) matches Some(t) && is_mut_ref(m, t)) }

/// What a call that writes to `dest` does to the locals: only `dest`'s changes, and lent ones if it is given a `&mut` or writes
/// through one.
pub open spec fn call_moves(m: MirCrate, b: Body, args: Seq<Operand>, dest: Place, f1: Frame, f2: Frame) -> bool {
    f1.locals.len() == f2.locals.len() && forall|k: int| 0 <= k < f1.locals.len() && !(k == dest.local && !starts_deref(dest))
        && !(lent(b, k as nat) && (mut_args(m, b, args) || starts_deref(dest))) ==> #[trigger] f2.locals[k] == f1.locals[k]
}

proof fn lemma_call_moves(m: MirCrate, b: Body, args: Seq<Operand>, dest: Place, fr: Frame, f2: Frame, f3: Frame, v: Val, mu: bool)
    requires stays(b, fr, f2, mu), mu ==> mut_args(m, b, args), wrote(b, f2, f3, dest, v),
    ensures call_moves(m, b, args, dest, fr, f3),
{
    assert forall|k: int| 0 <= k < fr.locals.len() && !(k == dest.local && !starts_deref(dest)) && !(lent(b, k as nat) && (mut_args(m, b, args) || starts_deref(dest)))
        implies #[trigger] f3.locals[k] == fr.locals[k] by { assert(f2.locals[k] == fr.locals[k]); }
}

/// A call's result, written where its destination was before the call.
proof fn lemma_call_end(m: MirCrate, b: Body, ini: Set<nat>, args: Seq<Operand>, dest: Place, fr: Frame, f2: Frame, v: Val, mu: bool)
    requires fr_ok(m, b, fr, ini), cdest_t(m, b, ini, dest) matches Some(t) && vt(m, t, v), !place_ub(fr, dest), steps_to(m, b, fr, f2, ini), stays(b, fr, f2, mu), mu ==> mut_args(m, b, args),
    ensures eval_place(fr, dest) matches Some((PRes::At(l), _)) && (store(f2, l, v) matches Some(f3) && fr_ok(m, b, f3, ini_put(ini, dest)) && slens(m, b, fr, f3)
        && call_moves(m, b, args, dest, fr, f3)),
{
    hide(vt);
    hide(fr_ok);
    hide(place_ub);
    hide(eval_place);
    hide(store);
    hide(cdest_t);
    hide(dest_ok);
    hide(stays);
    hide(wrote);
    hide(call_moves);
    hide(mut_args);
    let t = cdest_t(m, b, ini, dest)->Some_0;
    lemma_dest_keep(m, b, fr, f2, ini, dest);
    let l = eval_place(fr, dest)->Some_0.0->At_0;
    lemma_store_at(m, b, f2, ini, dest, l, t, v);
    lemma_call_moves(m, b, args, dest, fr, f2, store(f2, l, v)->Some_0, v, mu);
}

/// Where a typed destination is, before the call.
proof fn lemma_cdest(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place)
    requires fr_ok(m, b, fr, ini), cdest_t(m, b, ini, p) is Some, !place_ub(fr, p),
    ensures eval_place(fr, p) matches Some((PRes::At(_), _)),
{
    lemma_keeps_refl(m, b, fr);
    lemma_dest_keep(m, b, fr, fr, ini, p);
}

/// A callee's `&mut` parameters are given `&mut` arguments.
proof fn lemma_sig_args(m: MirCrate, b: Body, args: Seq<Operand>, ts: Seq<Ty>, cb: Body)
    requires ts.len() == args.len(), forall|k: int| 0 <= k < args.len() ==> op_ty(m, b, #[trigger] args[k]) == Some(ts[k]),
        forall|k: int| 0 <= k < args.len() ==> #[trigger] ts[k] == cb.locals@[k + 1].ty,
    ensures mut_sig(m, cb, args.len() as int) ==> mut_args(m, b, args),
{
    hide(op_ty);
    hide(is_mut_ref);
    if mut_sig(m, cb, args.len() as int) {
        let k = choose|k: int| 0 <= k < args.len() && is_mut_ref(m, #[trigger] cb.locals@[k + 1].ty);
        assert(ts[k] == cb.locals@[k + 1].ty);
        assert(op_ty(m, b, args[k]) == Some(ts[k]));
    }
}

/// The run of a typed call's body, and its result written.
#[verifier::spinoff_prover]
proof fn lemma_call_run(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    b: Body, ini: Set<nat>, args: Seq<Operand>, dest: Place, ts: Seq<Ty>, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), s.contains(j), inst_body(m, j) == Some(cb), fr_ok(m, b, fr, ini),
        !place_ub(fr, dest), cdest_t(m, b, ini, dest) == Some(cb.locals@[0].ty), vs.len() == args.len(), args.len() == cb.arg_count, vargs(m, b, fr, ts, vs), ts.len() == args.len(),
        forall|k: int| 0 <= k < args.len() ==> op_ty(m, b, #[trigger] args[k]) == Some(ts[k]), forall|k: int| 0 <= k < args.len() ==> #[trigger] ts[k] == cb.locals@[k + 1].ty,
        !call_ub(m, pol, j, cb, vs, fr, fuel),
    ensures match body_call(m, pol, j, cb, vs, fr, fuel) {
        Ok((v, f2, _, _)) => eval_place(fr, dest) matches Some((PRes::At(l), _)) && (store(f2, l, v) matches Some(f3) && fr_ok(m, b, f3, ini_put(ini, dest)) && slens(m, b, fr, f3)
            && call_moves(m, b, args, dest, fr, f3)),
        Err(o) => !(o is Stuck) && !(o is Done),
    },
{
    hide(typed);
    hide(tih);
    hide(call_ub);
    hide(vt);
    hide(varg);
    hide(fr_ok);
    hide(place_ub);
    hide(op_ty);
    hide(eval_place);
    hide(store);
    hide(cdest_t);
    hide(steps_to);
    hide(stays);
    hide(slens);
    hide(call_moves);
    hide(mut_args);
    hide(mut_sig);
    hide(inst_body);
    hide(body_call);
    assert forall|k: int| 0 <= k < vs.len() implies varg(m, b, fr, cb.locals@[k + 1].ty, #[trigger] vs[k]) by { assert(ts[k] == cb.locals@[k + 1].ty); }
    lemma_body(m, pol, s, rs, at, b, ini, j, cb, vs, fr, fuel);
    lemma_bc_done(m, pol, j, cb, vs, fr, fuel);
    if let Ok((v, f2, _, _)) = body_call(m, pol, j, cb, vs, fr, fuel) {
        lemma_sig_args(m, b, args, ts, cb);
        lemma_call_end(m, b, ini, args, dest, fr, f2, v, mut_sig(m, cb, vs.len() as int));
    }
}

/// A typed call's leaf, and its result written.
#[verifier::spinoff_prover]
proof fn lemma_call_leaf(m: MirCrate, pol: CallPolicy, b: Body, ini: Set<nat>, args: Seq<Operand>, dest: Place, ts: Seq<Ty>, key: Seq<u8>, g: GenericArgs, vs: Seq<Val>, fr: Frame, dt: Ty)
    requires fr_ok(m, b, fr, ini), !place_ub(fr, dest), cdest_t(m, b, ini, dest) == Some(dt), is_leaf(m, pol, key, g), leaf_ok(m, pol, key, g, args.len(), Some(dt)),
        leaf_t(m, pol, key, g, ts, dt), vargs(m, b, fr, ts, vs), ts.len() == args.len(), forall|k: int| 0 <= k < args.len() ==> op_ty(m, b, #[trigger] args[k]) == Some(ts[k]),
    ensures match leaf_call(m, pol, key, g, Some(dt), vs, fr) {
        Some((v, f2, _, _)) => eval_place(fr, dest) matches Some((PRes::At(l), _)) && (store(f2, l, v) matches Some(f3) && fr_ok(m, b, f3, ini_put(ini, dest)) && slens(m, b, fr, f3)
            && call_moves(m, b, args, dest, fr, f3)),
        None => leaf_panics(m, pol, key, g, vs, fr),
    },
{
    hide(leaf_call);
    hide(leaf_ok);
    hide(leaf_t);
    hide(leaf_panics);
    hide(is_leaf);
    hide(vt);
    hide(varg);
    hide(fr_ok);
    hide(place_ub);
    hide(op_ty);
    hide(eval_place);
    hide(store);
    hide(cdest_t);
    hide(steps_to);
    hide(stays);
    hide(slens);
    hide(call_moves);
    hide(mut_args);
    hide(has_mut);
    lemma_leaf(m, b, ini, pol, key, g, ts, vs, fr, dt);
    if let Some((v, f2, _, _)) = leaf_call(m, pol, key, g, Some(dt), vs, fr) {
        lemma_has_mut(m, b, args, ts);
        lemma_call_end(m, b, ini, args, dest, fr, f2, v, has_mut(m, ts));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_call_step(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), call_ok(m, pol, b, func, args, dest),
        call_t(m, pol, b, ini, func, args, dest), fr_ok(m, b, fr, ini), !ops_ub(fr, args), !place_ub(fr, dest),
        callee_of(m, func) matches Some((j, g)) ==> is_leaf(m, pol, m.insts@[j as int].key@, g) || (s.contains(j)
            && (inst_body(m, j) matches Some(cb) ==> (eval_ops(m, fr, args, args.len()) matches Some((vs, _, _)) ==> !call_ub(m, pol, j, cb, vs, fr, fuel)))),
    ensures match call_step(m, pol, b, func, args, dest, tb, fr, fuel) {
        Step::Jump(_, f2, _, _) => fr_ok(m, b, f2, ini_put(ini, dest)) && slens(m, b, fr, f2) && call_moves(m, b, args, dest, fr, f2), Step::Stop(o) => !(o is Stuck) && !(o is Done) },
{
    hide(leaf_call);
    hide(leaf_ok);
    hide(leaf_t);
    hide(leaf_panics);
    hide(is_leaf);
    hide(typed);
    hide(tih);
    hide(call_ub);
    hide(call_ok);
    hide(call_t);
    hide(vt);
    hide(varg);
    hide(fr_ok);
    hide(ops_ub);
    hide(place_ub);
    hide(eval_ops);
    hide(op_tys);
    hide(op_ty);
    hide(eval_place);
    hide(store);
    hide(callee_of);
    hide(cdest_t);
    hide(slens);
    hide(call_moves);
    hide(inst_body);
    hide(mir_entry);
    hide(args_ok);
    hide(call_slots);
    hide(return_to);
    hide(mir_run);
    lemma_call_parts(m, pol, b, ini, func, args, dest, fr);
    let (j, g) = callee_of(m, func)->Some_0;
    let key = m.insts@[j as int].key@;
    let dt = cdest_t(m, b, ini, dest)->Some_0;
    let ts = op_tys(m, b, ini, args);
    let vs = eval_ops(m, fr, args, args.len())->Some_0.0;
    lemma_cdest(m, b, fr, ini, dest);
    if is_leaf(m, pol, key, g) {
        lemma_call_leaf(m, pol, b, ini, args, dest, ts, key, g, vs, fr, dt);
    } else {
        let cb = inst_body(m, j)->Some_0;
        lemma_call_run(m, pol, s, rs, at, b, ini, args, dest, ts, j, cb, vs, fr, fuel);
    }
}

proof fn lemma_has_mut(m: MirCrate, b: Body, args: Seq<Operand>, ts: Seq<Ty>)
    requires ts.len() == args.len(), forall|k: int| 0 <= k < args.len() ==> op_ty(m, b, #[trigger] args[k]) == Some(ts[k]),
    ensures has_mut(m, ts) ==> mut_args(m, b, args),
{
    hide(op_ty);
    hide(is_mut_ref);
    if has_mut(m, ts) {
        let k = choose|k: int| 0 <= k < ts.len() && is_mut_ref(m, #[trigger] ts[k]);
        assert(op_ty(m, b, args[k]) == Some(ts[k]));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_diverge_at(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Seq<Operand>, dest: Place, fr: Frame, fuel: nat)
    requires callee_of(m, func) matches Some((j, g)) && !bodyless(m, pol, j, g),
    ensures call_step(m, pol, b, func, args, dest, 0, fr, fuel) is Stop
        ==> diverge_step(m, pol, b, func, args, dest, fr, fuel) == call_step(m, pol, b, func, args, dest, 0, fr, fuel),
{
    hide(bodyless);
    hide(callee_of);
    hide(eval_ops);
    hide(is_leaf);
    hide(leaf_call);
    hide(leaf_panics);
    hide(leaf_stop);
    hide(body_call);
    hide(eval_place);
    hide(store);
    hide(place_ty);
    hide(inst_body);
}

/// `lemma_call_step` for a call with no return target: `!` has no value, so the callee does not return.
#[verifier::spinoff_prover]
proof fn lemma_diverge(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), diverge_ok(m, pol, b, func, args, dest),
        diverge_t(m, pol, b, ini, func, args, dest), fr_ok(m, b, fr, ini), !ops_ub(fr, args), !place_ub(fr, dest),
        callee_of(m, func) matches Some((j, g)) ==> bodyless(m, pol, j, g) || is_leaf(m, pol, m.insts@[j as int].key@, g) || (s.contains(j)
            && (inst_body(m, j) matches Some(cb) ==> (eval_ops(m, fr, args, args.len()) matches Some((vs, _, _)) ==> !call_ub(m, pol, j, cb, vs, fr, fuel)))),
    ensures diverge_step(m, pol, b, func, args, dest, fr, fuel) matches Step::Stop(o) && !(o is Stuck) && !(o is Done),
{
    hide(tih);
    hide(typed);
    hide(is_leaf);
    hide(call_step);
    hide(call_ub);
    hide(call_ok);
    hide(ops_ub);
    hide(callee_of);
    hide(call_t);
    hide(fr_ok);
    hide(eval_ops);
    hide(aop_t);
    hide(place_ub);
    hide(diverge_step);
    hide(diverge_ok);
    hide(slens);
    hide(call_moves);
    hide(varg);
    hide(bodyless);
    hide(inst_body);
    hide(dest_t);
    hide(ini_put);
    let (j, g) = callee_of(m, func)->Some_0;
    if callee_of(m, func) is Some && bodyless(m, pol, j, g) {
        lemma_aops(m, b, fr, ini, args, args.len());
        reveal(diverge_step);
    } else {
        assert(call_ok(m, pol, b, func, args, dest)) by { reveal(diverge_ok); }
        assert(callee_of(m, func) is Some) by { reveal(call_t); }
        lemma_call_step(m, pol, s, rs, at, b, ini, func, args, dest, 0, fr, fuel);
        if let Step::Jump(_, f2, _, _) = call_step(m, pol, b, func, args, dest, 0, fr, fuel) {
            lemma_never(m, b, f2, ini, dest);
        }
        lemma_diverge_at(m, pol, b, func, args, dest, fr, fuel);
    }
}

/// No frame holds an initialized local of type `!`.
proof fn lemma_never(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place)
    requires p.projection@.len() == 0, dest_t(m, b, ini, p) matches Some(t) && rigid(m, t) matches Some(RigidTy::Never), fr_ok(m, b, fr, ini_put(ini, p)),
    ensures false,
{
    let k = p.local as nat;
    let t = b.locals@[k as int].ty;
    assert(ini_put(ini, p).contains(k));
    assert(vt(m, t, fr.locals[k as int]));
    assert(strip_pat(m, t) == t);
    assert(unit_like(m, t, tfuel(m), true) is None);
}

proof fn lemma_bc_done(m: MirCrate, pol: CallPolicy, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat)
    ensures !(body_call(m, pol, j, cb, vs, fr, fuel) matches Err(o) && o is Done),
{
}

// ------------------------------------------------------------------ runs

/// What a jump does to a slice behind a parameter (it keeps its length) and to the locals: a call may change its destination and lent
/// locals (`call_moves`), a drop that runs glue lent ones, nothing else any.
pub open spec fn moved(m: MirCrate, b: Body, t: TerminatorKind, f1: Frame, f2: Frame) -> bool {
    slens(m, b, f1, f2) && match t { TerminatorKind::Call { args, destination, .. } => call_moves(m, b, args@, destination, f1, f2),
        TerminatorKind::Drop { place, .. } => if runs_glue(m, b, place) { stays(b, f1, f2, true) } else { f2 == f1 }, _ => f2 == f1 }
}

/// The place a typed drop names is a location.
proof fn lemma_drop_at(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place)
    requires fr_ok(m, b, fr, ini), p.projection@.len() == 0 || (direct(m, b, p) && place_t(m, b, ini, p) is Some), !place_ub(fr, p),
    ensures eval_place(fr, p) matches Some((PRes::At(_), _)),
{
    hide(fr_ok);
    if p.projection@.len() > 0 { lemma_direct(m, b, fr, ini, p, p.projection@.len()); }
}

/// A call's step, unfolded.
#[verifier::spinoff_prover]
proof fn lemma_step_call(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, fr: Frame, fuel: nat)
    requires t is Call,
    ensures t matches TerminatorKind::Call { func, args, destination, target, .. } ==> step_term(m, pol, b, t, fr, fuel) == match target {
        Some(tb) => call_step(m, pol, b, func, args@, destination, tb as nat, fr, fuel),
        None => diverge_step(m, pol, b, func, args@, destination, fr, fuel),
    },
{
    hide(eval_ops);
    hide(eval_place);
    hide(callee_of);
    hide(is_leaf);
    hide(leaf_call);
    hide(leaf_stop);
    hide(store);
    hide(inst_body);
    hide(bodyless);
    hide(place_ty);
    hide(mir_run);
    hide(mir_entry);
    hide(args_ok);
    hide(call_slots);
    hide(return_to);
}

/// `lemma_term` of a drop that runs no glue.
#[verifier::spinoff_prover]
proof fn lemma_term_free(m: MirCrate, pol: CallPolicy, b: Body, ini: Set<nat>, t: TerminatorKind, fr: Frame, fuel: nat)
    requires t matches TerminatorKind::Drop { place, .. } && free_t(m, b, ini, place), fr_ok(m, b, fr, ini), !term_ub(m, pol, b, t, fr, fuel),
    ensures step_term(m, pol, b, t, fr, fuel) matches Step::Jump(_, f2, _, _) && f2 == fr,
{
    hide(fr_ok);
    hide(place_ub);
    hide(eval_place);
    hide(place_t);
    hide(direct);
    hide(place_ty);
    hide(drop_row);
    hide(vec_flat);
    hide(mir_run);
    hide(glue_of);
    if let TerminatorKind::Drop { place, .. } = t {
        assert(!place_ub(fr, place));
        lemma_drop_at(m, b, fr, ini, place);
    }
}

/// A drop that runs glue, unfolded.
#[verifier::spinoff_prover]
pub proof fn lemma_glue_open(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, place: Place, l: Loc, fr: Frame, fuel: nat)
    requires t matches TerminatorKind::Drop { place: p, .. } && p == place, runs_glue(m, b, place), eval_place(fr, place) matches Some((PRes::At(q), _)) && q == l,
        glue_of(m, drop_row(m, place_ty(m, b, place)->Some_0)->Some_0.glue) is Some,
    ensures ({
        let (j, gb) = glue_of(m, drop_row(m, place_ty(m, b, place)->Some_0)->Some_0.glue)->Some_0;
        &&& match body_call(m, pol, j, gb, seq![Val::Mut(l)], fr, fuel) {
            Ok((_, g, _, _)) => step_term(m, pol, b, t, fr, fuel) matches Step::Jump(_, f2, _, _) && f2 == g,
            Err(o) => step_term(m, pol, b, t, fr, fuel) == Step::Stop(o),
        }
        &&& term_ub(m, pol, b, t, fr, fuel) == (place_ub(fr, place) || call_ub(m, pol, j, gb, seq![Val::Mut(l)], fr, fuel))
    }),
{
    hide(place_ub);
    hide(eval_place);
    hide(place_ty);
    hide(drop_row);
    hide(vec_flat);
    hide(glue_of);
    hide(mir_entry);
    hide(args_ok);
    hide(call_slots);
    hide(return_to);
    hide(inst_body);
    hide(eval_op);
    hide(op_ub);
    hide(ops_ub);
    hide(eval_ops);
    hide(callee_of);
    hide(is_leaf);
    if let TerminatorKind::Drop { place: p, target, .. } = t {
        let r = drop_step(m, pol, b, p, target as nat, fr, fuel);
        assert(step_term(m, pol, b, t, fr, fuel) == r);
        let (j, gb) = glue_of(m, drop_row(m, place_ty(m, b, place)->Some_0)->Some_0.glue)->Some_0;
        let c = body_call(m, pol, j, gb, seq![Val::Mut(l)], fr, fuel);
        assert(drop_row(m, place_ty(m, b, place)->Some_0) is Some && !drop_row(m, place_ty(m, b, place)->Some_0)->Some_0.empty && !vec_flat(m, place_ty(m, b, place)->Some_0));
        match c { Ok((_, g, _, _)) => assert(r matches Step::Jump(_, f2, _, _) && f2 == g), Err(o) => assert(r == Step::Stop(o)) }
        assert(term_ub(m, pol, b, t, fr, fuel) == (place_ub(fr, place) || call_ub(m, pol, j, gb, seq![Val::Mut(l)], fr, fuel)));
    }
}

/// The glue a typed drop runs is a body whose one parameter is the `&mut` of the place, which is a location.
pub proof fn lemma_glue_arg(m: MirCrate, b: Body, ini: Set<nat>, p: Place, fr: Frame)
    requires runs_glue(m, b, p), glue_t(m, b, ini, p), fr_ok(m, b, fr, ini), !place_ub(fr, p),
    ensures eval_place(fr, p) matches Some((PRes::At(l), _)) && glue_of(m, drop_row(m, place_ty(m, b, p)->Some_0)->Some_0.glue) matches Some((j, gb))
        && inst_body(m, j) == Some(gb) && gb.arg_count == 1 && gb.locals@.len() > 1 && varg(m, b, fr, gb.locals@[1].ty, Val::Mut(l)),
{
    hide(fr_ok);
    hide(place_ub);
    hide(eval_place);
    hide(place_ty);
    hide(drop_row);
    hide(vec_flat);
    hide(place_t);
    hide(steady);
    hide(lent);
    hide(mut_ok);
    hide(inst_body);
    let gb = glue_of(m, drop_row(m, place_ty(m, b, p)->Some_0)->Some_0.glue)->Some_0.1;
    lemma_borrow(m, b, fr, ini, p, gb.locals@[1].ty);
}

/// `lemma_term` of a drop that runs glue.
#[verifier::spinoff_prover]
proof fn lemma_term_glue(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    b: Body, ini: Set<nat>, t: TerminatorKind, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), callees_in(m, pol, b, t, s),
        t matches TerminatorKind::Drop { place, .. } && runs_glue(m, b, place) && glue_t(m, b, ini, place), fr_ok(m, b, fr, ini), !term_ub(m, pol, b, t, fr, fuel),
    ensures match step_term(m, pol, b, t, fr, fuel) { Step::Jump(_, f2, _, _) => steps_to(m, b, fr, f2, ini) && stays(b, fr, f2, true), Step::Stop(o) => !(o is Stuck) && !(o is Done) },
{
    hide(typed);
    hide(tih);
    hide(fr_ok);
    hide(place_ub);
    hide(eval_place);
    hide(place_ty);
    hide(drop_row);
    hide(vec_flat);
    hide(glue_of);
    hide(inst_body);
    hide(varg);
    hide(step_term);
    hide(term_ub);
    hide(body_call);
    hide(call_ub);
    hide(steps_to);
    hide(borrow_t);
    hide(mut_sig);
    if let TerminatorKind::Drop { place, .. } = t {
        assert(!place_ub(fr, place)) by { reveal(term_ub); }
        lemma_glue_arg(m, b, ini, place, fr);
        let l = eval_place(fr, place)->Some_0.0->At_0;
        let (j, gb) = glue_of(m, drop_row(m, place_ty(m, b, place)->Some_0)->Some_0.glue)->Some_0;
        let vs = seq![Val::Mut(l)];
        lemma_glue_open(m, pol, b, t, place, l, fr, fuel);
        assert(gb.locals@[0int + 1].ty == gb.locals@[1].ty);
        lemma_body(m, pol, s, rs, at, b, ini, j, gb, vs, fr, fuel);
        lemma_bc_done(m, pol, j, gb, vs, fr, fuel);
    }
}

/// `lemma_term` of a drop.
proof fn lemma_term_drop(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    b: Body, ini: Set<nat>, t: TerminatorKind, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), callees_in(m, pol, b, t, s),
        t is Drop, term_t(m, pol, b, ini, t), fr_ok(m, b, fr, ini), !term_ub(m, pol, b, t, fr, fuel),
    ensures match step_term(m, pol, b, t, fr, fuel) { Step::Jump(_, f2, _, _) => fr_ok(m, b, f2, ini) && slens(m, b, fr, f2) && moved(m, b, t, fr, f2), Step::Stop(o) => out_ok(m, b, fr, o) },
{
    hide(typed);
    hide(tih);
    hide(fr_ok);
    hide(callees_in);
    hide(step_term);
    hide(term_ub);
    hide(runs_glue);
    hide(glue_t);
    hide(free_t);
    hide(stays);
    hide(slens);
    assert(slens(m, b, fr, fr)) by { reveal(slens); }
    if let TerminatorKind::Drop { place, .. } = t {
        if runs_glue(m, b, place) { lemma_term_glue(m, pol, s, rs, at, b, ini, t, fr, fuel); } else { lemma_term_free(m, pol, b, ini, t, fr, fuel); }
    }
}

/// A typed terminator steps to a frame that fits what it leaves initialized, or stops, not `Stuck`.
/// `lemma_term` of a call.
#[verifier::spinoff_prover]
proof fn lemma_term_call(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    b: Body, ini: Set<nat>, t: TerminatorKind, fr: Frame, fuel: nat)
    requires fuel > 0, t is Call, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), term_ok(m, pol, b, t),
        callees_in(m, pol, b, t, s), term_t(m, pol, b, ini, t), fr_ok(m, b, fr, ini), !term_ub(m, pol, b, t, fr, fuel),
    ensures match step_term(m, pol, b, t, fr, fuel) { Step::Jump(_, f2, _, _) => fr_ok(m, b, f2, ini_term(ini, t)) && slens(m, b, fr, f2) && moved(m, b, t, fr, f2), Step::Stop(o) => out_ok(m, b, fr, o) },
{
    hide(tih);
    hide(step_term);
    hide(call_step);
    hide(diverge_step);
    hide(ini_put);
    hide(typed);
    hide(call_moves);
    hide(place_ub);
    hide(call_t);
    hide(call_ok);
    hide(diverge_t);
    hide(diverge_ok);
    hide(ops_ub);
    hide(fr_ok);
    hide(slens);
    hide(run_ub);
    hide(mir_entry);
    hide(args_ok);
    hide(call_slots);
    hide(ops_ub);
    hide(op_ub);
    hide(eval_ops);
    hide(callee_of);
    hide(is_leaf);
    hide(inst_body);
    hide(bodyless);
    lemma_step_call(m, pol, b, t, fr, fuel);
    match t {
        TerminatorKind::Call { func, args, destination, target: Some(tb), .. } => {
            assert(!ops_ub(fr, args@) && !place_ub(fr, destination));
            lemma_call_step(m, pol, s, rs, at, b, ini, func, args@, destination, tb as nat, fr, fuel);
        },
        TerminatorKind::Call { func, args, destination, target: None, .. } => {
            assert(!ops_ub(fr, args@) && !place_ub(fr, destination));
            lemma_diverge(m, pol, s, rs, at, b, ini, func, args@, destination, fr, fuel);
        },
        _ => {},
    }
}

/// `lemma_term` of a return: the frame's own slots and return local are the result's.
proof fn lemma_term_ret(m: MirCrate, b: Body, ini: Set<nat>, fr: Frame, e: Seq<ctcore::sem::Event>, k: nat)
    requires fr_ok(m, b, fr, ini), ini.contains(0), !is_mut_ref(m, b.locals@[0].ty),
    ensures out_ok(m, b, fr, Out::Done(fr, e, k)),
{
    hide(vt);
}

/// A typed terminator steps to a frame that fits what it leaves initialized, or stops, not `Stuck`.
#[verifier::spinoff_prover]
pub proof fn lemma_term(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    b: Body, ini: Set<nat>, t: TerminatorKind, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), term_ok(m, pol, b, t),
        callees_in(m, pol, b, t, s), term_t(m, pol, b, ini, t), fr_ok(m, b, fr, ini), !term_ub(m, pol, b, t, fr, fuel),
    ensures match step_term(m, pol, b, t, fr, fuel) { Step::Jump(_, f2, _, _) => fr_ok(m, b, f2, ini_term(ini, t)) && slens(m, b, fr, f2) && moved(m, b, t, fr, f2), Step::Stop(o) => out_ok(m, b, fr, o) },
{
    hide(tih);
    hide(typed);
    hide(run_block);
    hide(call_step);
    hide(diverge_step);
    hide(place_ub);
    hide(op_ub);
    hide(op_t);
    hide(eval_op);
    hide(op_ty);
    hide(fr_ok);
    hide(body_call);
    hide(drop_step);
    hide(slens);
    hide(out_ok);
    hide(succs_ini);
    hide(place_t);
    hide(direct);
    hide(drop_t);
    hide(runs_glue);
    assert(slens(m, b, fr, fr)) by { reveal(slens); }
    if t is Call { lemma_term_call(m, pol, s, rs, at, b, ini, t, fr, fuel); return; }
    if t is Drop { lemma_term_drop(m, pol, s, rs, at, b, ini, t, fr, fuel); return; }
    match t {
        TerminatorKind::SwitchInt { discr, .. } => { lemma_op(m, b, fr, ini, discr); lemma_int_val(m, op_t(m, b, ini, discr)->Some_0, eval_op(m, fr, discr)->Some_0.0); },
        TerminatorKind::Assert { cond, .. } => {
            lemma_op(m, b, fr, ini, cond);
            lemma_int_val(m, op_t(m, b, ini, cond)->Some_0, eval_op(m, fr, cond)->Some_0.0);
            vstd::arithmetic::power2::lemma2_to64();
            reveal(out_ok);
        },
        TerminatorKind::Return => lemma_term_ret(m, b, ini, fr, seq![], 1),
        TerminatorKind::Abort => { reveal(out_ok); },
        _ => {},
    }
}

/// `succs_ini` and `succs_in` at the successor a step takes.
pub proof fn lemma_succ(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, fr: Frame, fuel: nat, out: Set<nat>, at: spec_fn(nat) -> Set<nat>, r: Set<nat>)
    requires succs_ini(t, out, at), succs_in(t, r),
    ensures step_term(m, pol, b, t, fr, fuel) matches Step::Jump(x, _, _, _) ==> at(x).subset_of(out) && r.contains(x),
{
    hide(run_block);
    hide(body_call);
    if let TerminatorKind::SwitchInt { discr, targets } = t {
        if let Some((Val::Int(d), _, _)) = eval_op(m, fr, discr) {
            let p = |br: (u128, BasicBlockIdx)| br.0 == d;
            crate::sem_subset::lemma_find(targets.branches@, p, 0);
            if let Some(k) = find(targets.branches@, p) { let q = targets.branches@[k as int]; }
        }
    }
}

pub proof fn lemma_fr_sub(m: MirCrate, b: Body, fr: Frame, i1: Set<nat>, i2: Set<nat>)
    requires fr_ok(m, b, fr, i1), i2.subset_of(i1),
    ensures fr_ok(m, b, fr, i2),
{
    hide(vt);
    hide(mut_ok);
    assert forall|k: nat| #[trigger] i2.contains(k) implies i1.contains(k) by {}
}

/// `tih` at one block.
proof fn lemma_tih_at(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    j: nat, bb: nat, fr: Frame, f: nat)
    requires tih(m, pol, s, rs, at, f), s.contains(j), rs(j).contains(bb), fr_ok(m, inst_body(m, j)->Some_0, fr, at(j)(bb)),
        !block_ub(m, pol, inst_body(m, j)->Some_0, bb, fr, f),
    ensures out_ok(m, inst_body(m, j)->Some_0, fr, run_block(m, pol, inst_body(m, j)->Some_0, bb, fr, f)),
{
    hide(run_block);
    hide(block_ub);
    hide(fr_ok);
    hide(out_ok);
}

/// The parts of a block's run that meet no UB when it does not.
proof fn lemma_ub_parts(m: MirCrate, pol: CallPolicy, b: Body, bb: nat, fr: Frame, fuel: nat)
    requires fuel > 0, bb < b.blocks@.len(), !block_ub(m, pol, b, bb, fr, fuel),
    ensures ({
        let blk = b.blocks@[bb as int];
        &&& !stmts_ub(m, b, fr, blk.statements@, blk.statements@.len())
        &&& exec_stmts(m, b, fr, blk.statements@, blk.statements@.len()) matches Some((f1, _, _)) ==> !term_ub(m, pol, b, blk.terminator.kind, f1, fuel)
            && (step_term(m, pol, b, blk.terminator.kind, f1, fuel) matches Step::Jump(t, f2, _, _) ==> !block_ub(m, pol, b, t, f2, (fuel - 1) as nat))
    }),
{
    hide(step_term);
    hide(exec_stmts);
    hide(stmts_ub);
}

/// `out_ok` from an earlier frame of the run.
proof fn lemma_out_from(m: MirCrate, b: Body, f0: Frame, f1: Frame, o: Out)
    requires slens(m, b, f0, f1), out_ok(m, b, f1, o),
    ensures out_ok(m, b, f0, o),
{
    hide(vt);
}

/// `out_ok` does not look at a run's events or cost.
proof fn lemma_out_ev(m: MirCrate, b: Body, f0: Frame, o: Out, o2: Out)
    requires out_ok(m, b, f0, o), !(o2 is Stuck), o2 matches Out::Done(f2, _, _) ==> (o matches Out::Done(f1, _, _) && f1 == f2),
    ensures out_ok(m, b, f0, o2),
{
    hide(vt);
    hide(slens);
}

proof fn lemma_run_parts(m: MirCrate, pol: CallPolicy, b: Body, bb: nat, fr: Frame, fuel: nat)
    requires fuel > 0, bb < b.blocks@.len(), block_ok(m, pol, b, b.blocks@[bb as int]),
        exec_stmts(m, b, fr, b.blocks@[bb as int].statements@, b.blocks@[bb as int].statements@.len()) matches Some((f1, _, _))
            && slens(m, b, fr, f1) && match step_term(m, pol, b, b.blocks@[bb as int].terminator.kind, f1, fuel) {
                Step::Stop(o) => out_ok(m, b, f1, o),
                Step::Jump(t, f2, _, _) => slens(m, b, f1, f2) && out_ok(m, b, f2, run_block(m, pol, b, t, f2, (fuel - 1) as nat)),
            },
    ensures out_ok(m, b, fr, run_block(m, pol, b, bb, fr, fuel)),
{
    hide(exec_stmts);
    hide(call_step);
    hide(diverge_step);
    hide(drop_step);
    hide(body_call);
    hide(out_ok);
    hide(slens);
    let blk = b.blocks@[bb as int];
    let f1 = exec_stmts(m, b, fr, blk.statements@, blk.statements@.len())->Some_0.0;
    let r = run_block(m, pol, b, bb, fr, fuel);
    match step_term(m, pol, b, blk.terminator.kind, f1, fuel) {
        Step::Stop(o) => { lemma_out_from(m, b, fr, f1, o); assert(!(o is Stuck)) by { reveal(out_ok); } lemma_out_ev(m, b, fr, o, r); },
        Step::Jump(t, f2, _, _) => {
            let o = run_block(m, pol, b, t, f2, (fuel - 1) as nat);
            lemma_out_from(m, b, f1, f2, o);
            lemma_out_from(m, b, fr, f1, o);
            assert(!(o is Stuck)) by { reveal(out_ok); }
            lemma_out_ev(m, b, fr, o, r);
        },
    }
}

/// A typed block's statements run, and its terminator is typed at what they leave.
#[verifier::spinoff_prover]
pub proof fn lemma_block_stmts(m: MirCrate, pol: CallPolicy, b: Body, blk: BasicBlock, fr: Frame, ini: Set<nat>, at: spec_fn(nat) -> Set<nat>)
    requires fr_ok(m, b, fr, ini), block_ok(m, pol, b, blk), block_t(m, pol, b, blk, ini, at), !stmts_ub(m, b, fr, blk.statements@, blk.statements@.len()),
    ensures ({
        let ss = blk.statements@;
        let out = ini_after(ini, ss, ss.len());
        &&& exec_stmts(m, b, fr, ss, ss.len()) matches Some((f1, _, _)) && fr_ok(m, b, f1, out) && slens(m, b, fr, f1)
        &&& term_ok(m, pol, b, blk.terminator.kind) && term_t(m, pol, b, out, blk.terminator.kind)
        &&& succs_ini(blk.terminator.kind, ini_term(out, blk.terminator.kind), at)
    }),
{
    hide(fr_ok);
    hide(stmt_ok);
    hide(stmt_t);
    hide(term_ok);
    hide(term_t);
    hide(succs_ini);
    hide(exec_stmts);
    hide(stmts_ub);
    reveal(block_ok);
    lemma_stmts(m, b, fr, ini, blk.statements@, blk.statements@.len());
}

#[verifier::spinoff_prover]
proof fn lemma_block(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    j: nat, bb: nat, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), s.contains(j), rs(j).contains(bb),
        fr_ok(m, inst_body(m, j)->Some_0, fr, at(j)(bb)), !block_ub(m, pol, inst_body(m, j)->Some_0, bb, fr, fuel),
    ensures out_ok(m, inst_body(m, j)->Some_0, fr, run_block(m, pol, inst_body(m, j)->Some_0, bb, fr, fuel)),
{
    hide(typed);
    hide(tih);
    hide(fr_ok);
    hide(out_ok);
    hide(run_block);
    hide(block_ub);
    hide(step_term);
    hide(term_ub);
    hide(inst_body);
    hide(slens);
    hide(moved);
    hide(stmts_ub);
    hide(exec_stmts);
    hide(block_t);
    hide(ini_after);
    hide(ini_term);
    hide(callees_in);
    hide(succs_in);
    hide(succs_ini);
    hide(term_t);
    hide(term_ok);
    let b = inst_body(m, j)->Some_0;
    lemma_typed_block(m, pol, s, rs, at, j, bb);
    lemma_ub_parts(m, pol, b, bb, fr, fuel);
    let blk = b.blocks@[bb as int];
    let ini = at(j)(bb);
    let ss = blk.statements@;
    let out = ini_after(ini, ss, ss.len());
    lemma_block_stmts(m, pol, b, blk, fr, ini, at(j));
    let f1 = exec_stmts(m, b, fr, ss, ss.len())->Some_0.0;
    let t = blk.terminator.kind;
    lemma_term(m, pol, s, rs, at, b, out, t, f1, fuel);
    lemma_succ(m, pol, b, t, f1, fuel, ini_term(out, t), at(j), rs(j));
    if let Step::Jump(x, f2, _, _) = step_term(m, pol, b, t, f1, fuel) {
        lemma_fr_sub(m, b, f2, ini_term(out, t), at(j)(x));
        lemma_tih_at(m, pol, s, rs, at, j, x, f2, (fuel - 1) as nat);
    }
    lemma_run_parts(m, pol, b, bb, fr, fuel);
}

pub proof fn lemma_tih(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>, fuel: nat)
    requires typed(m, pol, s, rs, at),
    ensures tih(m, pol, s, rs, at, fuel),
    decreases fuel,
{
    hide(typed);
    hide(fr_ok);
    if fuel > 0 {
        lemma_tih(m, pol, s, rs, at, (fuel - 1) as nat);
        assert forall|j: nat, bb: nat, fr: Frame| #![trigger rs(j).contains(bb), run_block(m, pol, inst_body(m, j)->Some_0, bb, fr, fuel)]
            s.contains(j) && rs(j).contains(bb) && fr_ok(m, inst_body(m, j)->Some_0, fr, at(j)(bb)) && !block_ub(m, pol, inst_body(m, j)->Some_0, bb, fr, fuel)
            implies out_ok(m, inst_body(m, j)->Some_0, fr, run_block(m, pol, inst_body(m, j)->Some_0, bb, fr, fuel)) by {
            lemma_block(m, pol, s, rs, at, j, bb, fr, fuel);
        }
    }
}

pub proof fn lemma_args_at(m: MirCrate, i: nat, args: Seq<Val>, slots: Seq<Val>, j: int)
    requires crate::sim_entry::wt_args(m, i, args, slots), 0 <= j < args.len(),
    ensures crate::sim_entry::wt_args_at(m, inst_body(m, i)->Some_0, args, slots, j),
{
    hide(wt_val);
    hide(is_mut_ref);
    let a = args[j];
}

/// **Never stuck.** A run of a typed instance on well-typed arguments ends in `Out::Stuck` only if it met UB (`run_ub`).
pub proof fn theorem_typed(m: MirCrate, pol: CallPolicy, i: nat, args: Seq<Val>, slots: Seq<Val>, fuel: nat)
    requires typed_in(m, pol, i), crate::sim_entry::wt_args(m, i, args, slots),
    ensures mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) is Stuck ==> run_ub(m, pol, i, mir_entry(m, i, args, slots), fuel),
{
    hide(mir_run);
    hide(run_ub);
    hide(typed);
    hide(tih);
    hide(mir_entry);
    let (s, rs, at) = choose|s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>|
        #[trigger] typed(m, pol, s, rs, at) && s.contains(i);
    lemma_typed_at(m, pol, s, rs, at, i);
    let b = inst_body(m, i)->Some_0;
    assert forall|j: int| 0 <= j < args.len() implies #[trigger] arg_fit(m, b, args, slots, j) by {
        lemma_args_at(m, i, args, slots, j);
        crate::sim_entry::lemma_param(m, b, args, slots, j);
    }
    lemma_tih(m, pol, s, rs, at, fuel);
    if !run_ub(m, pol, i, mir_entry(m, i, args, slots), fuel) { lemma_callee_run(m, pol, s, rs, at, i, b, args, slots, fuel); }
}

} // verus!
