//! Never `Stuck` on a typed body: static type and initialization rules over MIR (`typed_in`), and the proof that a run of
//! a body that meets them, from well-typed arguments, ends in `Out::Stuck` only if it met UB (`ub::run_ub`).
//!
//! The rules are the ones rustc's output meets on every `bounded` root: a value's type equals its destination's, by type
//! id; a local is assigned before it is read, on every path (`ini`, the locals surely initialized at each block's entry);
//! a `&mut` local is a parameter, reached only as `*param`. So every value a run holds is free of locations, and the
//! invariant is one line per local (`fr_ok`). A body outside the rules is not typed, whatever its runs do.
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::ub::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, bits, cast, get, read_at, signed, unop, Event, Frame, Loc, Root, Val, PE};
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

/// A place that can be read: its local is initialized, or it goes through a `&mut` parameter. Its type.
pub open spec fn place_t(m: MirCrate, b: Body, ini: Set<nat>, p: Place) -> Option<Ty> {
    let k = p.local as nat;
    if k < b.locals@.len() && (if is_mut_ref(m, b.locals@[k as int].ty) { mut_par(m, b, k) && p.projection@.len() > 0 } else { ini.contains(k) }) {
        match psteps(m, b, ini, b.locals@[k as int].ty, p.projection@, p.projection@.len()) { Some((t, None)) => Some(t), _ => None }
    } else { None }
}

/// The type of a place that is written: a whole local (not a `&mut`), or `*param`.
pub open spec fn dest_t(m: MirCrate, b: Body, p: Place) -> Option<Ty> {
    let k = p.local as nat;
    if k >= b.locals@.len() { None }
    else if p.projection@.len() == 0 { if is_mut_ref(m, b.locals@[k as int].ty) { None } else { Some(b.locals@[k as int].ty) } }
    else if p.projection@.len() == 1 && p.projection@[0] is Deref && mut_par(m, b, k) { proj_ty(m, b.locals@[k as int].ty, ProjectionElem::Deref) }
    else { None }
}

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
        Rvalue::UnaryOp(op, x) => match op_t(m, b, ini, x) {
            Some(tx) => if op is PtrMetadata { slice_ref(m, tx) is Some && int_ty(m, t) == Some(CTy::Usize) }
                else { int_ty(m, tx) is Some && int_ty(m, t) == int_ty(m, tx) },
            None => false,
        },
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
        _ => false,
    }
}

pub open spec fn leaf_t(m: MirCrate, pol: CallPolicy, key: Seq<u8>, g: GenericArgs, ts: Seq<Ty>, t: Ty) -> bool {
    if pol.declassify.contains(key) { ts.len() == 1 && ts[0] == t }
    else if pol.ghost_unit.contains(key) { unit_ok(m, t) }
    else { std_model(m, key, g) matches Some(f) && std_t(m, f, ts, t) }
}

pub open spec fn stmt_t(m: MirCrate, b: Body, ini: Set<nat>, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => dest_t(m, b, p) matches Some(t) && rv_t(m, b, ini, rv, t),
        // no rule shows that what an `Assume` promises holds, so a root with one is not `bounded`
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

pub open spec fn op_tys(m: MirCrate, b: Body, ini: Set<nat>, xs: Seq<Operand>) -> Seq<Ty> {
    Seq::new(xs.len(), |k: int| op_t(m, b, ini, xs[k])->Some_0)
}

/// A call: its operands' types are its callee's parameters' (`args_typed` in `call_ok`) or fit the leaf, and its
/// destination is a whole local of the result's type.
pub open spec fn call_t(m: MirCrate, pol: CallPolicy, b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place) -> bool {
    &&& dest.projection@.len() == 0
    &&& forall|k: int| 0 <= k < args.len() ==> op_t(m, b, ini, #[trigger] args[k]) is Some
    &&& match (dest_t(m, b, dest), callee_of(m, func)) {
        (Some(t), Some((j, g))) => if is_leaf(m, pol, m.insts@[j as int].key@, g) {
            leaf_t(m, pol, m.insts@[j as int].key@, g, op_tys(m, b, ini, args), t)
        } else { inst_body(m, j) matches Some(cb) && cb.locals@.len() > 0 && cb.locals@[0].ty == t },
        _ => false,
    }
}

/// A call with no return target: its operands have types, and a callee that runs has a result of type `!`, which has no
/// value to return.
pub open spec fn diverge_t(m: MirCrate, pol: CallPolicy, b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place) -> bool {
    if callee_of(m, func) matches Some((j, g)) && bodyless(m, pol, j, g) { forall|k: int| 0 <= k < args.len() ==> op_t(m, b, ini, #[trigger] args[k]) is Some }
    else { call_t(m, pol, b, ini, func, args, dest) && (dest_t(m, b, dest) matches Some(t) && rigid(m, t) matches Some(RigidTy::Never)) }
}

pub open spec fn term_t(m: MirCrate, pol: CallPolicy, b: Body, ini: Set<nat>, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Return => ini.contains(0) && !is_mut_ref(m, b.locals@[0].ty),
        TerminatorKind::SwitchInt { discr, .. } => op_t(m, b, ini, discr) is Some,
        TerminatorKind::Assert { cond, .. } => op_t(m, b, ini, cond) matches Some(t) && int_ty(m, t) == Some(CTy::Bool),
        // a drop that runs no glue; the place may be uninitialized (a drop flag guards it)
        TerminatorKind::Drop { place, .. } => place.projection@.len() == 0 && (place_ty(m, b, place) matches Some(ty)
            && drop_row(m, ty) matches Some(d) && (d.empty || vec_flat(m, ty))),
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

/// Every local of `ini` holds a value of its type; a `&mut` parameter holds its slot's location, the slot its pointee's.
pub open spec fn fr_ok(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>) -> bool {
    &&& fr.locals.len() == b.locals@.len() && b.arg_count < b.locals@.len()
    &&& forall|k: nat| #[trigger] ini.contains(k) ==> k < b.locals@.len() && (!is_mut_ref(m, b.locals@[k as int].ty) ==> vt(m, b.locals@[k as int].ty, fr.locals[k as int]))
    &&& forall|k: nat| #[trigger] mut_par(m, b, k) ==> fr.locals[k as int] == Val::Mut(slot_loc(k)) && k - 1 < fr.slots.len()
            && vt(m, rigid(m, b.locals@[k as int].ty)->Some_0->Ref_1, fr.slots[k - 1])
}

pub open spec fn slot_loc(k: nat) -> Loc { Loc { root: Root::Slot((k - 1) as nat), path: seq![] } }

/// A value at projection state `(t, var)`.
pub open spec fn st_ok(m: MirCrate, st: (Ty, Option<nat>), v: Val) -> bool {
    vt(m, st.0, v) && (st.1 matches Some(k) ==> (v matches Val::Adt(j, _) && j == k) && structural(m, st.0)
        && (rigid(m, st.0) matches Some(RigidTy::Adt(_, _))) && vec_elem(m, st.0) is None)
}

proof fn lemma_read_push(v: Val, path: Seq<PE>, e: PE)
    ensures read_at(v, path.push(e)) == get(read_at(v, path), e),
    decreases path.len(),
{
    let q = path.push(e);
    if path.len() == 0 {
        assert(q.drop_first() =~= Seq::<PE>::empty());
        assert(read_at(get(v, e), q.drop_first()) == get(v, e));
    } else {
        assert(q.drop_first() =~= path.drop_first().push(e));
        lemma_read_push(get(v, path[0]), path.drop_first(), e);
    }
}

pub proof fn lemma_extend(fr: Frame, p: PRes, e: PE)
    requires pres_val(fr, p) is Some,
    ensures pres_val(fr, extend(p, e)) == Some(get(pres_val(fr, p)->Some_0, e)),
{
    if let PRes::At(l) = p { lemma_read_push(root_val(fr, l.root)->Some_0, l.path, e); }
}

/// A slice, array or `Vec` value is an `Arr` of its elements.
proof fn lemma_seq_val(m: MirCrate, p: Ty, v: Val)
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
    requires fr_ok(m, b, fr, ini), pres_val(fr, p) matches Some(v) && st_ok(m, st, v), pstep(m, b, ini, st, e) is Some, !proj_ub(fr, p, e),
    ensures proj_step(fr, p, e) matches Some((q, _)) && pres_val(fr, q) matches Some(w) && st_ok(m, pstep(m, b, ini, st, e)->Some_0, w),
{
    let v = pres_val(fr, p)->Some_0;
    let (t, var) = st;
    match e {
        ProjectionElem::Deref => lemma_ref_val(m, t, v),
        ProjectionElem::Field(i, ft) => {
            lemma_extend(fr, p, PE::Field(i as nat));
            assert(strip_pat(m, t) == t);
        },
        ProjectionElem::Index(x) => {
            lemma_seq_val(m, t, v);
            assert(ini.contains(x as nat));
            lemma_int_val(m, b.locals@[x as int].ty, fr.locals[x as int]);
            let i = fr.locals[x as int]->Int_0;
            lemma_extend(fr, p, PE::Index(i as nat));
        },
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
            lemma_seq_val(m, t, v);
            let n = v->Arr_0.len();
            lemma_extend(fr, p, PE::Index(if from_end { (n - offset) as nat } else { offset as nat }));
        },
        ProjectionElem::Downcast(k) => {
            lemma_extend(fr, p, PE::Variant(k as nat));
            assert(strip_pat(m, t) == t);
        },
        _ => {},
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
    }),
    decreases n,
{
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
            assert(mut_par(m, b, k));
            assert(ps[0] is Deref);
            assert(load(fr, slot_loc(k)) == Some(fr.slots[k - 1]));
        } else {
            if k1 == 0 { assert(ini.contains(k)); }
            lemma_pstep(m, b, fr, ini, q, st, ps[k1 as int]);
        }
    } else {
        assert(read_at(fr.locals[k as int], Seq::<PE>::empty()) == fr.locals[k as int]);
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

/// What writing `v` to `p` does to the locals: a whole local takes it; a write through a `&mut` parameter changes none.
pub open spec fn wrote(f1: Frame, f2: Frame, p: Place, v: Val) -> bool {
    if p.projection@.len() == 0 { same_but(f1, f2, p.local as nat) && p.local < f2.locals.len() && f2.locals[p.local as int] == v } else { f2.locals == f1.locals }
}

/// A write of a well-typed value to a destination.
pub proof fn lemma_store(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place, v: Val)
    requires fr_ok(m, b, fr, ini), dest_t(m, b, p) matches Some(t) && vt(m, t, v),
    ensures !place_ub(fr, p), eval_place(fr, p) matches Some((PRes::At(l), _)) && store(fr, l, v) matches Some(f2) && fr_ok(m, b, f2, ini_put(ini, p)) && wrote(fr, f2, p, v),
{
    let k = p.local as nat;
    let ps = p.projection@;
    let base = place_base(p);
    assert(read_at(fr.locals[k as int], Seq::<PE>::empty()) == fr.locals[k as int]);
    assert(places(fr, base, ps, 0) == Some((base, Seq::<Event>::empty())));
    if ps.len() == 0 {
        let l = base->At_0;
        let f2 = store(fr, l, v)->Some_0;
        assert(f2.locals == fr.locals.update(k as int, v) && f2.slots == fr.slots);
        assert forall|j: nat| #[trigger] mut_par(m, b, j) implies f2.locals[j as int] == fr.locals[j as int] by { assert(j != k); }
        assert forall|j: nat| #[trigger] ini_put(ini, p).contains(j) implies j < b.locals@.len()
            && (!is_mut_ref(m, b.locals@[j as int].ty) ==> vt(m, b.locals@[j as int].ty, f2.locals[j as int])) by {
            if j != k { assert(ini.contains(j)); }
        }
    } else {
        assert(mut_par(m, b, k));
        assert(places(fr, base, ps, 1) == proj_step_ev(fr, base, ps[0]));
        assert forall|n: nat| n < ps.len() implies !proj_ub(fr, (#[trigger] places(fr, base, ps, n))->Some_0.0, ps[n as int]) by { assert(n == 0); }
        let f2 = store(fr, slot_loc(k), v)->Some_0;
        assert(f2.locals == fr.locals && f2.slots == fr.slots.update(k - 1, v));
        assert forall|j: nat| #[trigger] mut_par(m, b, j) implies vt(m, rigid(m, b.locals@[j as int].ty)->Some_0->Ref_1, f2.slots[j - 1]) by {
            if j != k { assert(f2.slots[j - 1] == fr.slots[j - 1]); }
        }
    }
}

/// `places` of one projection.
pub open spec fn proj_step_ev(fr: Frame, p: PRes, e: ProjectionElem) -> Option<(PRes, Seq<Event>)> {
    match proj_step(fr, p, e) { Some((q, e2)) => Some((q, Seq::<Event>::empty() + e2)), None => None }
}

pub proof fn lemma_stmt(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, s: Statement)
    requires fr_ok(m, b, fr, ini), stmt_t(m, b, ini, s), stmt_ok(m, b, s), !stmt_ub(m, b, fr, s),
    ensures exec_stmt(m, b, fr, s) matches Some((f2, _, _)) && fr_ok(m, b, f2, match s.kind { StatementKind::Assign(p, _) => ini_put(ini, p), _ => ini }),
{
    reveal(exec_stmt);
    if let StatementKind::Assign(p, rv) = s.kind {
        let t = dest_t(m, b, p)->Some_0;
        lemma_rv(m, b, fr, ini, rv, t);
        lemma_store(m, b, fr, ini, p, eval_rv(m, b, fr, rv)->Some_0.0);
    }
}

pub proof fn lemma_stmts(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, ss: Seq<Statement>, n: nat)
    requires fr_ok(m, b, fr, ini), n <= ss.len(), forall|k: int| 0 <= k < ss.len() ==> stmt_t(m, b, ini_after(ini, ss, k as nat), #[trigger] ss[k]),
        forall|k: int| 0 <= k < ss.len() ==> stmt_ok(m, b, #[trigger] ss[k]), !stmts_ub(m, b, fr, ss, n),
    ensures exec_stmts(m, b, fr, ss, n) matches Some((f2, _, _)) && fr_ok(m, b, f2, ini_after(ini, ss, n)),
    decreases n,
{
    if n > 0 {
        lemma_stmts(m, b, fr, ini, ss, (n - 1) as nat);
        lemma_stmt(m, b, exec_stmts(m, b, fr, ss, (n - 1) as nat)->Some_0.0, ini_after(ini, ss, (n - 1) as nat), ss[n - 1]);
    }
}

// ------------------------------------------------------------------ calls

/// A std row on well-typed arguments gives a value of its result type and leaves the frame, or panics.
proof fn lemma_std(m: MirCrate, f: StdFn, dty: Option<Ty>, ts: Seq<Ty>, vs: Seq<Val>, fr: Frame, t: Ty)
    requires std_t(m, f, ts, t), vs.len() == ts.len(), forall|k: int| 0 <= k < vs.len() ==> vt(m, ts[k], #[trigger] vs[k]),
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

proof fn lemma_leaf(m: MirCrate, pol: CallPolicy, key: Seq<u8>, g: GenericArgs, ts: Seq<Ty>, vs: Seq<Val>, fr: Frame, t: Ty)
    requires leaf_t(m, pol, key, g, ts, t), leaf_ok(m, pol, key, g, vs.len(), Some(t)), vs.len() == ts.len(),
        forall|k: int| 0 <= k < vs.len() ==> vt(m, ts[k], #[trigger] vs[k]),
    ensures match leaf_call(m, pol, key, g, Some(t), vs, fr) { Some((v, f2, _, _)) => f2 == fr && vt(m, t, v), None => leaf_panics(m, pol, key, g, vs, fr) },
{
    if pol.declassify.contains(key) { assert(vt(m, ts[0], vs[0])); }
    else if pol.ghost_unit.contains(key) { lemma_unit_ok(m, t); }
    else { lemma_std(m, std_model(m, key, g)->Some_0, Some(t), ts, vs, fr, t); }
}

/// The induction hypothesis at fuel `f`: a run of a typed body that meets no UB does not get stuck, and returns a value
/// of its return type.
pub open spec fn tih(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>, f: nat) -> bool {
    forall|j: nat, bb: nat, fr: Frame| #![trigger rs(j).contains(bb), run_block(m, pol, inst_body(m, j)->Some_0, bb, fr, f)]
        s.contains(j) && rs(j).contains(bb) && fr_ok(m, inst_body(m, j)->Some_0, fr, at(j)(bb)) && !block_ub(m, pol, inst_body(m, j)->Some_0, bb, fr, f)
            ==> out_ok(m, inst_body(m, j)->Some_0, run_block(m, pol, inst_body(m, j)->Some_0, bb, fr, f))
}

/// Not stuck; a completed run's return value is well typed.
pub open spec fn out_ok(m: MirCrate, b: Body, o: Out) -> bool {
    !(o is Stuck) && (o matches Out::Done(f, _, _) ==> f.locals.len() > 0 && vt(m, b.locals@[0].ty, f.locals[0]))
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
        && (!is_mut_ref(m, b.locals@[k as int].ty) ==> vt(m, b.locals@[k as int].ty, fr.locals[k as int])) by {
        assert(ini_entry(m, b, k));
        if 1 <= k <= b.arg_count {
            let j = k - 1;
            assert(b.locals@[j + 1] == b.locals@[k as int]);
            assert(arg_fit(m, b, vs, sl, j));
        } else { lemma_unit_ok(m, b.locals@[k as int].ty); }
    }
    assert forall|k: nat| #[trigger] mut_par(m, b, k) implies fr.locals[k as int] == Val::Mut(slot_loc(k)) && k - 1 < fr.slots.len()
            && vt(m, rigid(m, b.locals@[k as int].ty)->Some_0->Ref_1, fr.slots[k - 1]) by {
        let j = k - 1;
        assert(b.locals@[j + 1] == b.locals@[k as int]);
        assert(arg_fit(m, b, vs, sl, j));
    }
}

/// No `&mut` parameter: the write-back changes nothing.
proof fn lemma_wb(m: MirCrate, cb: Body, fr: Frame, vs: Seq<Val>, cs: Seq<Val>, n: nat)
    requires n <= vs.len(), forall|j: int| 0 <= j < vs.len() ==> !is_mut_ref(m, #[trigger] cb.locals@[j + 1].ty),
    ensures write_back(m, cb, fr, vs, cs, n) == Some(fr),
    decreases n,
{
    if n > 0 {
        lemma_wb(m, cb, fr, vs, cs, (n - 1) as nat);
        assert(!is_mut_ref(m, cb.locals@[(n - 1) + 1].ty));
    }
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

/// Location-free arguments at types without `&mut` can be passed.
pub proof fn lemma_args_ok(m: MirCrate, cb: Body, fr: Frame, vs: Seq<Val>)
    requires cb.arg_count < cb.locals@.len(), vs.len() == cb.arg_count, forall|k: int| 0 <= k < vs.len() ==> vt(m, cb.locals@[k + 1].ty, #[trigger] vs[k]),
    ensures args_ok(m, cb, fr, vs), forall|j: int| 0 <= j < vs.len() ==> !is_mut_ref(m, #[trigger] cb.locals@[j + 1].ty),
{
    hide(wt_rec);
    assert forall|k: int| 0 <= k < vs.len() implies !is_mut_ref(m, #[trigger] cb.locals@[k + 1].ty) && mut_free(vs[k]) by { let v = vs[k]; lemma_no_mut(m, cb.locals@[k + 1].ty, v); }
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
    ensures out_ok(m, cb, mir_run(m, pol, j, mir_entry(m, j, vs, sl), f)),
{
    hide(typed);
    hide(vt);
    hide(arg_fit);
    hide(tih);
    hide(fr_ok);
    hide(out_ok);
    hide(mir_entry);
    hide(inst_body);
    lemma_typed_at(m, pol, s, rs, at, j);
    lemma_entry_ok(m, cb, j, vs, sl, at(j)(0));
    let ef = mir_entry(m, j, vs, sl);
    lemma_run_entry(m, pol, j, cb, ef, f);
    lemma_tih_at(m, pol, s, rs, at, j, 0, ef, f);
}

proof fn lemma_body(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), s.contains(j), inst_body(m, j) == Some(cb),
        vs.len() == cb.arg_count, forall|k: int| 0 <= k < vs.len() ==> vt(m, cb.locals@[k + 1].ty, #[trigger] vs[k]), !call_ub(m, pol, j, cb, vs, fr, fuel),
    ensures match body_call(m, pol, j, cb, vs, fr, fuel) { Ok((v, f2, _, _)) => f2 == fr && vt(m, cb.locals@[0].ty, v), Err(o) => !(o is Stuck) },
{
    hide(typed);
    hide(tih);
    hide(wt_rec);
    hide(args_ok);
    hide(mir_entry);
    hide(inst_body);
    hide(write_back);
    lemma_typed_at(m, pol, s, rs, at, j);
    lemma_args_ok(m, cb, fr, vs);
    let sl = call_slots(m, cb, fr, vs);
    let ef = mir_entry(m, j, vs, sl);
    assert forall|k: int| 0 <= k < vs.len() implies #[trigger] arg_fit(m, cb, vs, sl, k) by { let v = vs[k]; let t = cb.locals@[k + 1].ty; }
    lemma_callee_run(m, pol, s, rs, at, j, cb, vs, sl, (fuel - 1) as nat);
    let o = mir_run(m, pol, j, ef, (fuel - 1) as nat);
    if let Out::Done(cf, _, _) = o { lemma_wb(m, cb, fr, vs, cf.slots, vs.len()); }
}

/// The arguments, the destination and the callee of a typed call, evaluated.
pub proof fn lemma_call_parts(m: MirCrate, pol: CallPolicy, b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place, fr: Frame)
    requires call_ok(m, pol, b, func, args, dest), call_t(m, pol, b, ini, func, args, dest), fr_ok(m, b, fr, ini), !ops_ub(fr, args),
    ensures ({
        let (j, g) = callee_of(m, func)->Some_0;
        let key = m.insts@[j as int].key@;
        let ts = op_tys(m, b, ini, args);
        let dt = dest_t(m, b, dest);
        &&& callee_of(m, func) is Some && j < m.insts@.len() && dt is Some && place_ty(m, b, dest) == dt && ts.len() == args.len()
        &&& eval_ops(m, fr, args, args.len()) matches Some((vs, _, _)) && vs.len() == ts.len() && forall|k: int| 0 <= k < vs.len() ==> vt(m, ts[k], #[trigger] vs[k])
        &&& eval_place(fr, dest) == Some((PRes::At(Loc { root: Root::Local(dest.local as nat), path: Seq::<PE>::empty() }), Seq::<Event>::empty()))
        &&& if is_leaf(m, pol, key, g) { leaf_ok(m, pol, key, g, args.len(), dt) && leaf_t(m, pol, key, g, ts, dt->Some_0) }
            else { inst_body(m, j) matches Some(cb) && args.len() == cb.arg_count && cb.arg_count < cb.locals@.len() && cb.locals@[0].ty == dt->Some_0
                && forall|k: int| 0 <= k < args.len() ==> #[trigger] ts[k] == cb.locals@[k + 1].ty }
    }),
{
    hide(leaf_ok);
    hide(leaf_t);
    hide(vt);
    hide(is_leaf);
    lemma_ops(m, b, fr, ini, args, args.len());
    let ts = op_tys(m, b, ini, args);
    assert forall|k: int| 0 <= k < args.len() implies op_ty(m, b, #[trigger] args[k]) == Some(ts[k]) by {
        assert(!op_ub(fr, args[k]));
        lemma_op(m, b, fr, ini, args[k]);
    }
}

proof fn lemma_call_step(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), call_ok(m, pol, b, func, args, dest),
        call_t(m, pol, b, ini, func, args, dest), fr_ok(m, b, fr, ini), !ops_ub(fr, args),
        callee_of(m, func) matches Some((j, g)) ==> is_leaf(m, pol, m.insts@[j as int].key@, g) || (s.contains(j)
            && (inst_body(m, j) matches Some(cb) ==> (eval_ops(m, fr, args, args.len()) matches Some((vs, _, _)) ==> !call_ub(m, pol, j, cb, vs, fr, fuel)))),
    ensures match call_step(m, pol, b, func, args, dest, tb, fr, fuel) {
        Step::Jump(_, f2, _, _) => fr_ok(m, b, f2, ini_put(ini, dest)) && same_but(fr, f2, dest.local as nat), Step::Stop(o) => !(o is Stuck) && !(o is Done) },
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
    hide(vt);
    hide(fr_ok);
    hide(ops_ub);
    hide(eval_ops);
    hide(op_tys);
    hide(eval_place);
    hide(store);
    hide(callee_of);
    hide(dest_t);
    lemma_call_parts(m, pol, b, ini, func, args, dest, fr);
    let (j, g) = callee_of(m, func)->Some_0;
    let key = m.insts@[j as int].key@;
    let dt = dest_t(m, b, dest)->Some_0;
    let ts = op_tys(m, b, ini, args);
    let vs = eval_ops(m, fr, args, args.len())->Some_0.0;
    if is_leaf(m, pol, key, g) {
        lemma_leaf(m, pol, key, g, ts, vs, fr, dt);
        if let Some((v, f2, _, _)) = leaf_call(m, pol, key, g, Some(dt), vs, fr) { lemma_store(m, b, fr, ini, dest, v); }
    } else {
        let cb = inst_body(m, j)->Some_0;
        assert forall|k: int| 0 <= k < vs.len() implies vt(m, cb.locals@[k + 1].ty, #[trigger] vs[k]) by { assert(ts[k] == cb.locals@[k + 1].ty); }
        lemma_body(m, pol, s, rs, at, j, cb, vs, fr, fuel);
        lemma_bc_done(m, pol, j, cb, vs, fr, fuel);
        if let Ok((v, f2, _, _)) = body_call(m, pol, j, cb, vs, fr, fuel) { lemma_store(m, b, fr, ini, dest, v); }
    }
}

/// `diverge_step` of a callee that runs.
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
    hide(body_call);
}

/// `lemma_call_step` for a call with no return target: `!` has no value, so the callee does not return.
proof fn lemma_diverge(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), diverge_ok(m, pol, b, func, args, dest),
        diverge_t(m, pol, b, ini, func, args, dest), fr_ok(m, b, fr, ini), !ops_ub(fr, args),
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
    hide(op_t);
    hide(diverge_step);
    let (j, g) = callee_of(m, func)->Some_0;
    if callee_of(m, func) is Some && bodyless(m, pol, j, g) {
        lemma_ops(m, b, fr, ini, args, args.len());
        reveal(diverge_step);
    } else {
        assert(callee_of(m, func) is Some) by { reveal(call_t); }
        lemma_call_step(m, pol, s, rs, at, b, ini, func, args, dest, 0, fr, fuel);
        if let Step::Jump(_, f2, _, _) = call_step(m, pol, b, func, args, dest, 0, fr, fuel) {
            assert(dest.projection@.len() == 0) by { reveal(call_t); }
            lemma_never(m, b, f2, ini, dest);
        }
        lemma_diverge_at(m, pol, b, func, args, dest, fr, fuel);
    }
}

/// No frame holds an initialized local of type `!`.
proof fn lemma_never(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place)
    requires p.projection@.len() == 0, dest_t(m, b, p) matches Some(t) && rigid(m, t) matches Some(RigidTy::Never), fr_ok(m, b, fr, ini_put(ini, p)),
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

/// A jump changes no local but a call's destination.
pub open spec fn moved(t: TerminatorKind, f1: Frame, f2: Frame) -> bool {
    match t { TerminatorKind::Call { destination, .. } => same_but(f1, f2, destination.local as nat), _ => f2 == f1 }
}

/// A typed terminator steps to a frame that fits what it leaves initialized, or stops, not `Stuck`.
pub proof fn lemma_term(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    b: Body, ini: Set<nat>, t: TerminatorKind, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), term_ok(m, pol, b, t),
        callees_in(m, pol, b, t, s), term_t(m, pol, b, ini, t), fr_ok(m, b, fr, ini), !term_ub(m, pol, b, t, fr, fuel),
    ensures match step_term(m, pol, b, t, fr, fuel) { Step::Jump(_, f2, _, _) => fr_ok(m, b, f2, ini_term(ini, t)) && moved(t, fr, f2), Step::Stop(o) => out_ok(m, b, o) },
{
    hide(tih);
    hide(typed);
    hide(run_block);
    match t {
        TerminatorKind::Call { func, args, destination, target: Some(tb), .. } => {
            assert(!ops_ub(fr, args@));
            lemma_call_step(m, pol, s, rs, at, b, ini, func, args@, destination, tb as nat, fr, fuel);
        },
        TerminatorKind::Call { func, args, destination, target: None, .. } => {
            assert(!ops_ub(fr, args@));
            lemma_diverge(m, pol, s, rs, at, b, ini, func, args@, destination, fr, fuel);
        },
        TerminatorKind::SwitchInt { discr, .. } => { lemma_op(m, b, fr, ini, discr); lemma_int_val(m, op_t(m, b, ini, discr)->Some_0, eval_op(m, fr, discr)->Some_0.0); },
        TerminatorKind::Assert { cond, .. } => {
            lemma_op(m, b, fr, ini, cond);
            lemma_int_val(m, op_t(m, b, ini, cond)->Some_0, eval_op(m, fr, cond)->Some_0.0);
            vstd::arithmetic::power2::lemma2_to64();
        },
        TerminatorKind::Return => { assert(ini.contains(0)); },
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
    assert forall|k: nat| #[trigger] i2.contains(k) implies k < b.locals@.len()
        && (!is_mut_ref(m, b.locals@[k as int].ty) ==> vt(m, b.locals@[k as int].ty, fr.locals[k as int])) by { assert(i1.contains(k)); }
}

/// `tih` at one block.
proof fn lemma_tih_at(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    j: nat, bb: nat, fr: Frame, f: nat)
    requires tih(m, pol, s, rs, at, f), s.contains(j), rs(j).contains(bb), fr_ok(m, inst_body(m, j)->Some_0, fr, at(j)(bb)),
        !block_ub(m, pol, inst_body(m, j)->Some_0, bb, fr, f),
    ensures out_ok(m, inst_body(m, j)->Some_0, run_block(m, pol, inst_body(m, j)->Some_0, bb, fr, f)),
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

/// A block's run ends as its terminator's step or the rest of the run does.
proof fn lemma_run_parts(m: MirCrate, pol: CallPolicy, b: Body, bb: nat, fr: Frame, fuel: nat)
    requires fuel > 0, bb < b.blocks@.len(), block_ok(m, pol, b, b.blocks@[bb as int]),
        exec_stmts(m, b, fr, b.blocks@[bb as int].statements@, b.blocks@[bb as int].statements@.len()) matches Some((f1, _, _))
            && match step_term(m, pol, b, b.blocks@[bb as int].terminator.kind, f1, fuel) {
                Step::Stop(o) => out_ok(m, b, o),
                Step::Jump(t, f2, _, _) => out_ok(m, b, run_block(m, pol, b, t, f2, (fuel - 1) as nat)),
            },
    ensures out_ok(m, b, run_block(m, pol, b, bb, fr, fuel)),
{
    hide(exec_stmts);
    hide(vt);
}

/// A typed block's statements run, and its terminator is typed at what they leave.
pub proof fn lemma_block_stmts(m: MirCrate, pol: CallPolicy, b: Body, blk: BasicBlock, fr: Frame, ini: Set<nat>, at: spec_fn(nat) -> Set<nat>)
    requires fr_ok(m, b, fr, ini), block_ok(m, pol, b, blk), block_t(m, pol, b, blk, ini, at), !stmts_ub(m, b, fr, blk.statements@, blk.statements@.len()),
    ensures ({
        let ss = blk.statements@;
        let out = ini_after(ini, ss, ss.len());
        &&& exec_stmts(m, b, fr, ss, ss.len()) matches Some((f1, _, _)) && fr_ok(m, b, f1, out)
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

proof fn lemma_block(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    j: nat, bb: nat, fr: Frame, fuel: nat)
    requires fuel > 0, tih(m, pol, s, rs, at, (fuel - 1) as nat), typed(m, pol, s, rs, at), s.contains(j), rs(j).contains(bb),
        fr_ok(m, inst_body(m, j)->Some_0, fr, at(j)(bb)), !block_ub(m, pol, inst_body(m, j)->Some_0, bb, fr, fuel),
    ensures out_ok(m, inst_body(m, j)->Some_0, run_block(m, pol, inst_body(m, j)->Some_0, bb, fr, fuel)),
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
            implies out_ok(m, inst_body(m, j)->Some_0, run_block(m, pol, inst_body(m, j)->Some_0, bb, fr, fuel)) by {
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
