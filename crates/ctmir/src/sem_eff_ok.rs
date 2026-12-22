//! **The subset of `sem_eff`** (static): a set of functions whose every reachable construct has a meaning, so that no run
//! inside it stops at `Er::Unsup` (`sem_eff_okp`). `sem_eff_okx` checks it.
//!
//! The set comes with a witness (`Wit`): the functions, the blocks of each that normal edges reach, the global memory and
//! the functions a pointer may name, and a rank for each type whose values can be read. `closed` says it is closed: what a
//! block of it calls, borrows, reads or turns into a pointer is in it. A call through a fn pointer or a vtable may reach
//! any function a pointer names, so all of these are in the set; none is assumed to fit the call, as a call at another
//! signature is `Ub(Abi)`.
#[allow(unused_imports)]
use crate::json::Json;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, const_usize, core_bin, drop_row, find, inst_idx, layout, le, offs_of, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use ctcore::syntax::{BinOp as COp, IntTy as CTy};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the witness

/// `s`: by index in `insts`, the functions; `rs`: by the same index, their reachable blocks; `ga`: by index in `allocs`, the
/// memory a pointer may name; `fp`: by instance id, the functions a pointer may name; `nd`: by type id, a rank above
/// that of every type held inline, 0 for a type whose values cannot be read.
pub struct Wit { pub s: Vec<bool>, pub rs: Vec<Vec<bool>>, pub ga: Vec<bool>, pub fp: Vec<bool>, pub nd: Vec<usize> }

pub open spec fn on(v: Seq<bool>, k: nat) -> bool { k < v.len() && v[k as int] }

pub open spec fn rank(w: Wit, t: Ty) -> nat { if t < w.nd@.len() { w.nd@[t as int] as nat } else { 0 } }

/// Block `k` of `insts[j]` is reachable.
pub open spec fn rb(w: Wit, j: nat, k: nat) -> bool { j < w.rs@.len() && on(w.rs@[j as int]@, k) }

// ------------------------------------------------------------------ types

pub open spec fn sz(m: MirCrate, t: Ty) -> Option<nat> { match szal(m, t) { Some((n, _)) => Some(n), None => None } }

/// `t` is the integer type `it`, at its size.
pub open spec fn isp(m: MirCrate, t: Ty, it: CTy) -> bool { prim(m, t) == Some(it) && sz(m, t) == Some(pbytes(it)) }

/// A pointer's size: one word or two.
pub open spec fn psz(m: MirCrate, t: Ty) -> bool { sz(m, t) == Some(8nat) || sz(m, t) == Some(16nat) }

/// A field of type `t` at offset `os[i]` lies in `n` bytes.
pub open spec fn fit(m: MirCrate, t: Ty, os: Seq<MachineSize>, i: nat, n: nat) -> bool {
    off_at(os, i) matches Some(o) && (sz(m, t) matches Some(z) && o + z <= n)
}

pub open spec fn fits(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, n: nat) -> bool {
    os.len() == ts.len() && forall|i: int| 0 <= i < ts.len() ==> fit(m, #[trigger] ts[i], os, i as nat, n)
}

/// The types have ranks below `r`.
pub open spec fn below(w: Wit, ts: Seq<Ty>, r: nat) -> bool { forall|i: int| 0 <= i < ts.len() ==> 0 < rank(w, #[trigger] ts[i]) < r }

/// Every variant can be read and written: the tag has a place, and each variant a value for it.
pub open spec fn act_st(m: MirCrate, t: Ty) -> bool {
    match (adt_row(m, t), layout(m, t)) {
        (Some(row), Some(l)) => match l.variants {
            VariantsShape::Multiple { .. } => match tag_at(l) {
                Some((_, _, TagEncoding::Direct)) => forall|k: int| 0 <= k < row.variants@.len() ==> (#[trigger] row.variants@[k]).discr is Some,
                Some((_, _, TagEncoding::Niche { .. })) => true,
                _ => false,
            },
            VariantsShape::Unknown(_) => false,
            _ => true,
        },
        _ => false,
    }
}

/// Variant `k` of `t` can be read, unless no value holds it.
pub open spec fn var_st(m: MirCrate, w: Wit, t: Ty, l: LayoutShape, k: nat, n: nat, r: nat) -> bool {
    absent(l, k) || match (fld_tys(m, t, k), var_offs(l, k)) { (Some(ts), Some(os)) => fits(m, ts, os, n) && below(w, ts, r), _ => false }
}

/// `norm` has a meaning on every string of `t`'s size, given that it has one at the types of lower rank.
pub open spec fn norm_st(m: MirCrate, w: Wit, t: Ty) -> bool {
    match (szal(m, t), rigid(m, t), layout(m, t)) {
        (Some((n, _)), Some(r), Some(l)) => match prim(m, t) {
            Some(it) => n == pbytes(it),
            None => match r {
                RigidTy::Ref(_, p, _) => wide(m, t) is Some && (al_of(m, p) is Some || rigid(m, p) matches Some(RigidTy::Dynamic(_, _))),
                RigidTy::RawPtr(_, _) => wide(m, t) is Some,
                RigidTy::FnPtr(_) => n == 8,
                RigidTy::FnDef(_, _) => n == 0,
                RigidTy::Never => true,
                RigidTy::Pat(base, _) => sz(m, base) == Some(n) && 0 < rank(w, base) < rank(w, t) && scalar_range(l) is Ok,
                RigidTy::Array(_, _) => match (elem(m, t), arr_len(m, t)) {
                    (Some((e, z)), Some(c)) => c == 0 || (sz(m, e) == Some(z) && 0 < rank(w, e) < rank(w, t) && c * z <= n),
                    _ => false,
                },
                RigidTy::Tuple(_) | RigidTy::Closure(_, _) => match (fld_tys(m, t, 0), offs_of(l.fields)) {
                    (Some(ts), Some(os)) => fits(m, ts, os, n) && below(w, ts, rank(w, t)),
                    _ => false,
                },
                RigidTy::Adt(_, _) => match adt_row(m, t) {
                    Some(row) => row.kind is Union || (act_st(m, t) && forall|k: nat| k < row.variants@.len() ==> #[trigger] var_st(m, w, t, l, k, n, rank(w, t))),
                    None => false,
                },
                _ => false,
            },
        },
        _ => false,
    }
}

/// `dsz` has a meaning, of a place with metadata (`meta`) or without.
pub open spec fn dsz_st(m: MirCrate, t: Ty, meta: bool, fuel: nat) -> bool
    decreases fuel,
{
    if !meta { szal(m, t) is Some } else {
        fuel > 0 && match (rigid(m, t), layout(m, t)) {
            (Some(r), Some(l)) => l.abi_align != 0 && match r {
                RigidTy::Dynamic(_, _) => true,
                RigidTy::Slice(_) | RigidTy::Str => stride(m, t) is Some,
                RigidTy::Tuple(_) | RigidTy::Adt(_, _) => match (fld_tys(m, t, 0), offs_of(l.fields)) {
                    (Some(ts), Some(os)) => ts.len() > 0 && os.len() == ts.len() && off_at(os, (os.len() - 1) as nat) is Some && dsz_st(m, ts.last(), true, (fuel - 1) as nat),
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        }
    }
}

// ------------------------------------------------------------------ global memory

/// A pointer to allocation `id` can be made, and names what the witness has.
pub open spec fn row_st(m: MirCrate, w: Wit, id: AllocId) -> bool {
    match alloc_row(m, id) {
        Some(k) => match m.allocs@[k as int].alloc {
            GlobalAlloc::Memory(_) => on(w.ga@, k),
            GlobalAlloc::Function(j) => fn_alloc(j) matches Some(i) && on(w.fp@, i as nat),
            GlobalAlloc::VTable(_, _) => k + 1 < m.allocs@.len() && m.allocs@[k as int + 1].alloc is Memory && on(w.ga@, k + 1),
            _ => false,
        },
        None => false,
    }
}

/// `alloc_bytes` has a meaning.
pub open spec fn alloc_st(m: MirCrate, w: Wit, a: Allocation) -> bool {
    prov_ok(a) && forall|k: int| 0 <= k < a.provenance.ptrs@.len() ==> prov_st(m, w, a, #[trigger] a.provenance.ptrs@[k])
}

pub open spec fn prov_st(m: MirCrate, w: Wit, a: Allocation, p: (usize, AllocId)) -> bool { row_st(m, w, p.1) && le(a, p.0 as nat, 8) is Some }

// ------------------------------------------------------------------ places

/// What is known of an evaluated place (`Pl`): its type, whether it has metadata, the variant chosen.
pub struct SP { pub ty: Ty, pub meta: bool, pub var: Option<nat> }

/// Without metadata, a place is of a sized type (`thin_ok`).
pub open spec fn thin_st(m: MirCrate, q: SP) -> bool { q.meta || szal(m, q.ty) is Some }

pub open spec fn len_st(m: MirCrate, q: SP) -> bool { thin_st(m, q) && elem(m, q.ty) is Some && (q.meta || arr_len(m, q.ty) is Some) }

/// The offset `fld_pl` reads for field `i`.
pub open spec fn fld_off(m: MirCrate, l: LayoutShape, q: SP, i: nat) -> Option<nat> {
    match q.var {
        Some(k) => match var_offs(l, k) { Some(os) => off_at(os, i), None => None },
        None => match l.fields {
            FieldsShape::Union(_) => if is_union(m, q.ty) { Some(0nat) } else { None },
            FieldsShape::Arbitrary { .. } => if !one_var(m, q.ty) || !(l.variants is Single) { None } else { match var_offs(l, 0) { Some(os) => off_at(os, i), None => None } },
            _ => None,
        },
    }
}

/// Field `i`, of type `ft`, of a place.
pub open spec fn fld_st(m: MirCrate, q: SP, i: nat, ft: Ty) -> Option<SP> {
    match (layout(m, q.ty), layout(m, ft)) {
        (Some(l), Some(fl)) => {
            let out = SP { ty: ft, meta: q.meta && unsz_lay(fl), var: None };
            if q.var matches Some(k) && absent(l, k) { Some(out) }
            else if fld_off(m, l, q, i) is None || !thin_st(m, q) || packed(l, fl) { None }
            else if !(fld_tys(m, q.ty, match q.var { Some(k) => k, None => 0 }) matches Some(ts) && i < ts.len() && ts[i as int] == ft) { None }
            else if unsz_lay(fl) && !(q.meta && dsz_st(m, ft, true, tfuel(m))) { None }
            else { Some(out) }
        },
        _ => None,
    }
}

pub open spec fn proj_st(m: MirCrate, w: Wit, b: Body, q: SP, pe: ProjectionElem) -> Option<SP> {
    match pe {
        ProjectionElem::Deref => match (pointee(m, q.ty), wide(m, q.ty)) {
            (Some(p), Some(d)) => if rank(w, q.ty) > 0 { Some(SP { ty: p, meta: d, var: None }) } else { None },
            _ => None,
        },
        ProjectionElem::Field(i, ft) => fld_st(m, q, i as nat, ft),
        ProjectionElem::Index(x) => if x < b.locals@.len() && prim(m, b.locals@[x as int].ty) == Some(CTy::Usize) && rank(w, b.locals@[x as int].ty) > 0 && len_st(m, q) {
            Some(SP { ty: elem(m, q.ty)->Some_0.0, meta: false, var: None })
        } else { None },
        ProjectionElem::ConstantIndex { .. } => if len_st(m, q) { Some(SP { ty: elem(m, q.ty)->Some_0.0, meta: false, var: None }) } else { None },
        ProjectionElem::Subslice { .. } => if q.meta && elem(m, q.ty) is Some { Some(q) } else { None },
        ProjectionElem::Downcast(k) => if q.var is None && is_enum(m, q.ty) && act_st(m, q.ty) && szal(m, q.ty) is Some { Some(SP { ty: q.ty, meta: q.meta, var: Some(k as nat) }) } else { None },
        _ => None,
    }
}

pub open spec fn projs_st(m: MirCrate, w: Wit, b: Body, q: SP, ps: Seq<ProjectionElem>, n: nat) -> Option<SP>
    decreases n,
{
    if n == 0 { Some(q) } else if n > ps.len() { None } else {
        match projs_st(m, w, b, q, ps, (n - 1) as nat) { Some(r) => proj_st(m, w, b, r, ps[n - 1]), None => None }
    }
}

pub open spec fn place_st(m: MirCrate, w: Wit, b: Body, p: Place) -> Option<SP> {
    if p.local < b.locals@.len() {
        match projs_st(m, w, b, SP { ty: b.locals@[p.local as int].ty, meta: false, var: None }, p.projection@, p.projection@.len()) {
            Some(q) => if q.var is None { Some(q) } else { None },
            None => None,
        }
    } else { None }
}

// ------------------------------------------------------------------ operands

pub open spec fn const_st(m: MirCrate, w: Wit, c: ConstOperand) -> bool {
    match c.const_.kind {
        ConstantKind::Allocated(a) => alloc_st(m, w, a) && rank(w, c.const_.ty) > 0 && sz(m, c.const_.ty) == Some(a.bytes@.len()),
        ConstantKind::ZeroSized => sz(m, c.const_.ty) == Some(0nat),
        _ => false,
    }
}

/// The type of an operand that has a meaning.
pub open spec fn oper_st(m: MirCrate, w: Wit, b: Body, x: Operand) -> Option<Ty> {
    match x {
        Operand::Copy(p) | Operand::Move(p) => match place_st(m, w, b, p) { Some(q) => if rank(w, q.ty) > 0 { Some(q.ty) } else { None }, None => None },
        Operand::Constant(c) => if const_st(m, w, c) { Some(c.const_.ty) } else { None },
        Operand::RuntimeChecks(j) => match bool_ty(m) { Some(t) => if ub_checks(j) && sz(m, t) == Some(1nat) { Some(t) } else { None }, None => None },
        _ => None,
    }
}

pub open spec fn opers_st(m: MirCrate, w: Wit, b: Body, xs: Seq<Operand>, n: nat) -> Option<Seq<Ty>>
    decreases n,
{
    if n == 0 { Some(seq![]) } else if n > xs.len() { None } else {
        match (opers_st(m, w, b, xs, (n - 1) as nat), oper_st(m, w, b, xs[n - 1])) { (Some(ts), Some(t)) => Some(ts.push(t)), _ => None }
    }
}

// ------------------------------------------------------------------ rvalues

pub open spec fn rel(op: COp) -> bool { op is Eq || op is Lt || op is Le || op is Ne || op is Ge || op is Gt }

/// `op` on operands of types `x` and `y`, for a place of type `dt`.
pub open spec fn bin_st(m: MirCrate, op: BinOp, x: Ty, y: Ty, dt: Ty) -> bool {
    if op is Offset {
        x == dt && (rigid(m, x) matches Some(RigidTy::RawPtr(q, _)) && wide(m, x) == Some(false) && szal(m, q) is Some && (prim(m, y) == Some(CTy::Usize) || prim(m, y) == Some(CTy::Isize)))
    } else {
        cmp_prim(m, x) is Some && cmp_prim(m, y) is Some && match core_bin(op) {
            Some(c) => if rel(c) { isp(m, dt, CTy::Bool) } else { prim(m, y) is Some && (prim(m, x) matches Some(it) && isp(m, dt, it)) },
            None => op is Cmp && sz(m, dt) == Some(1nat),
        }
    }
}

pub open spec fn checked_st(m: MirCrate, op: BinOp, x: Ty, y: Ty, dt: Ty) -> bool {
    match (prim(m, x), sz(m, dt), layout(m, dt)) {
        (Some(it), Some(n), Some(l)) => cmp_prim(m, y) is Some && (op is Add || op is Sub || op is Mul) && pair_of(m, dt, x) && (offs_of(l.fields) matches Some(os)
            && os.len() == 2 && (off_at(os, 0) matches Some(o) && o + pbytes(it) <= n) && (off_at(os, 1) matches Some(o) && o + 1 <= n)),
        _ => false,
    }
}

pub open spec fn un_st(m: MirCrate, op: UnOp, x: Ty, dt: Ty) -> bool {
    match op {
        UnOp::Not => prim(m, x) matches Some(it) && isp(m, dt, it),
        UnOp::Neg => prim(m, x) matches Some(it) && isp(m, dt, it) && ctcore::sem::signed(it),
        UnOp::PtrMetadata => (pointee(m, x) matches Some(p) && (has_len(m, p) ==> sz(m, x) == Some(16nat) && prim(m, dt) == Some(CTy::Usize))) && ((sz(m, x) == Some(16nat) && sz(m, dt) == Some(8nat)) || (sz(m, x) == Some(8nat) && sz(m, dt) == Some(0nat))),
        UnOp::Unknown(_) => false,
    }
}

/// The unsizing of a pointee `p` to `q` has its metadata.
pub open spec fn unsize_st(m: MirCrate, w: Wit, p: Ty, q: Ty) -> bool {
    match rigid(m, q) {
        Some(RigidTy::Slice(_)) => arr_len(m, p) is Some && elem(m, p) == elem(m, q),
        Some(RigidTy::Dynamic(_, _)) => vtable_for(m, p, q) matches Some(k) && row_st(m, w, m.allocs@[k as int].id),
        _ => false,
    }
}

pub open spec fn cast_st(m: MirCrate, w: Wit, ck: CastKind, x: Ty, to: Ty) -> bool {
    match ck {
        CastKind::IntToInt => prim(m, x) is Some && (prim(m, to) matches Some(it) && isp(m, to, it)),
        CastKind::PtrToPtr => pointee(m, x) is Some && pointee(m, to) is Some && psz(m, to) && (sz(m, x) == sz(m, to) || sz(m, x) == Some(16nat)),
        CastKind::FnPtrToPtr => sz(m, x) == Some(8nat) && sz(m, to) == Some(8nat),
        CastKind::PointerExposeAddress => sz(m, x) == Some(8nat) && (pointee(m, x) is Some || rigid(m, x) matches Some(RigidTy::FnPtr(_))) && (prim(m, to) matches Some(it) && isp(m, to, it)),
        CastKind::PointerWithExposedProvenance => prim(m, x) == Some(CTy::Usize) && sz(m, to) == Some(8nat),
        CastKind::Transmute => sz(m, x) is Some && sz(m, x) == sz(m, to) && rank(w, to) > 0,
        CastKind::Subtype => sz(m, x) is Some && sz(m, x) == sz(m, to),
        CastKind::PointerCoercion(pc) => match pc {
            PointerCoercion::MutToConstPointer | PointerCoercion::ArrayToPointer | PointerCoercion::UnsafeFnPointer => sz(m, x) is Some && sz(m, x) == sz(m, to),
            PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_) => sz(m, to) == Some(8nat) && (reified(m, x) matches Some(i) && on(w.fp@, i as nat)),
            PointerCoercion::Unsize => sz(m, x) == Some(8nat) && sz(m, to) == Some(16nat) && match (inner_ptr(m, x, tfuel(m)), inner_ptr(m, to, tfuel(m))) {
                (Some(p), Some(q)) => unsize_st(m, w, p, q),
                _ => false,
            },
            PointerCoercion::Unknown(_) => false,
        },
        _ => false,
    }
}

/// An aggregate of values of types `ts` at type `dt`.
pub open spec fn agg_st(m: MirCrate, ak: AggregateKind, ts: Seq<Ty>, dt: Ty) -> bool {
    match (sz(m, dt), layout(m, dt)) {
        (Some(n), Some(l)) => match ak {
            AggregateKind::Array(_) => elem(m, dt) matches Some((x, z)) && arr_len(m, dt) == Some(ts.len()) && (forall|i: int| 0 <= i < ts.len() ==> #[trigger] ts[i] == x)
                && (ts.len() == 0 || (sz(m, x) == Some(z) && ts.len() * z <= n)),
            AggregateKind::Tuple | AggregateKind::Closure(_, _) => offs_of(l.fields) matches Some(os) && fits(m, ts, os, n) && fld_tys(m, dt, 0) == Some(ts) && agg_of(m, ak, dt),
            AggregateKind::Adt(_, k, _, _, act) => match act {
                Some(i) => ts.len() == 1 && (sz(m, ts[0]) matches Some(z) && z <= n) && (fld_tys(m, dt, 0) matches Some(fs) && i < fs.len() && fs[i as int] == ts[0]),
                None => absent(l, k as nat) || (var_offs(l, k as nat) matches Some(os) && fits(m, ts, os, n) && fld_tys(m, dt, k as nat) == Some(ts) && agg_of(m, ak, dt) && act_st(m, dt)),
            },
            AggregateKind::RawPtr(_, _) => ts.len() == 2 && sz(m, ts[0]) == Some(8nat) && (sz(m, ts[1]) matches Some(z) && 8 + z == n),
            _ => false,
        },
        _ => false,
    }
}

/// A pointer to a place `q` at type `dt`: two words if the place has metadata.
pub open spec fn addr_st(m: MirCrate, q: SP, dt: Ty) -> bool { pointee(m, dt) == Some(q.ty) && sz(m, dt) == Some(if q.meta { 16nat } else { 8 }) }

pub open spec fn ref_st(m: MirCrate, q: SP, shared: bool, dt: Ty) -> bool {
    addr_st(m, q, dt) && dsz_st(m, q.ty, q.meta, tfuel(m)) && (rigid(m, dt) matches Some(RigidTy::Ref(_, _, mu)) && if shared { mu is Not } else { mu is Mut })
}

pub open spec fn discr_st(m: MirCrate, t: Ty, dt: Ty) -> bool {
    match (prim(m, dt), adt_row(m, t)) {
        (Some(it), Some(row)) => isp(m, dt, it) && rigid(m, t) is Some && rigid(m, t)->Some_0 is Adt && (row.kind is Enum ==> szal(m, t) is Some && act_st(m, t) && forall|k: int| 0 <= k < row.variants@.len() ==> discr_fit(it, #[trigger] row.variants@[k])),
        _ => false,
    }
}

/// The discriminant is a value of `it`.
pub open spec fn discr_fit(it: CTy, v: AdtVariant) -> bool { v.discr matches Some(d) && crate::sem_eff::dec(enc_int(it, d)) == Some(d as nat) }

pub open spec fn repeat_st(m: MirCrate, x: Ty, k: TyConst, dt: Ty) -> bool {
    match (arr_len(m, dt), elem(m, dt)) {
        (Some(c), Some((e, z))) => x == e && sz(m, x) == Some(z) && sz(m, dt) == Some(c * z) && const_usize(m, k.id) == Some(c as u64) && c <= crate::sem::USZ,
        _ => false,
    }
}

pub open spec fn rval_st(m: MirCrate, w: Wit, b: Body, rv: Rvalue, dt: Ty) -> bool {
    match rv {
        Rvalue::Use(Operand::RuntimeChecks(j), _) => ub_checks(j) && sz(m, dt) == Some(1nat),
        Rvalue::Use(x, _) => oper_st(m, w, b, x) == Some(dt),
        Rvalue::BinaryOp(op, x, y) => match (oper_st(m, w, b, x), oper_st(m, w, b, y)) { (Some(t), Some(u)) => bin_st(m, op, t, u, dt), _ => false },
        Rvalue::CheckedBinaryOp(op, x, y) => match (oper_st(m, w, b, x), oper_st(m, w, b, y)) { (Some(t), Some(u)) => checked_st(m, op, t, u, dt), _ => false },
        Rvalue::UnaryOp(op, x) => oper_st(m, w, b, x) matches Some(t) && un_st(m, op, t, dt),
        Rvalue::Cast(ck, x, to) => to == dt && (oper_st(m, w, b, x) matches Some(t) && cast_st(m, w, ck, t, to)),
        Rvalue::Aggregate(ak, ops) => opers_st(m, w, b, ops@, ops@.len()) matches Some(ts) && agg_st(m, ak, ts, dt),
        Rvalue::Repeat(x, k) => oper_st(m, w, b, x) matches Some(t) && repeat_st(m, t, k, dt),
        Rvalue::Ref(_, bk, p) => (bk is Shared || bk is Mut) && (place_st(m, w, b, p) matches Some(q) && ref_st(m, q, bk is Shared, dt)),
        Rvalue::Reborrow(_, _, p) => place_st(m, w, b, p) matches Some(q) && ref_st(m, q, false, dt),
        Rvalue::AddressOf(_, p) => place_st(m, w, b, p) matches Some(q) && addr_st(m, q, dt),
        Rvalue::Len(p) => place_st(m, w, b, p) matches Some(q) && len_st(m, q) && isp(m, dt, CTy::Usize),
        Rvalue::Discriminant(p) => place_st(m, w, b, p) matches Some(q) && discr_st(m, q.ty, dt),
        Rvalue::CopyForDeref(p) => place_st(m, w, b, p) matches Some(q) && rank(w, q.ty) > 0 && q.ty == dt,
        Rvalue::ThreadLocalRef(_) | Rvalue::Unknown(_) => false,
    }
}

// ------------------------------------------------------------------ statements

pub open spec fn stmt_st(m: MirCrate, w: Wit, b: Body, s: StatementKind) -> bool {
    match s {
        StatementKind::Assign(p, rv) => place_st(m, w, b, p) matches Some(q) && !q.meta && szal(m, q.ty) is Some && rval_st(m, w, b, rv, q.ty),
        StatementKind::SetDiscriminant { place, variant_index } => place_st(m, w, b, place) matches Some(q) && !q.meta && szal(m, q.ty) is Some && act_st(m, q.ty)
            && variant_index < adt_row(m, q.ty)->Some_0.variants@.len(),
        StatementKind::StorageLive(x) | StatementKind::StorageDead(x) => x < b.locals@.len(),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => oper_st(m, w, b, x) is Some,
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => match (oper_st(m, w, b, c.src), oper_st(m, w, b, c.dst), oper_st(m, w, b, c.count)) {
            (Some(s), Some(d), Some(_)) => psz(m, s) && psz(m, d) && (pointee(m, s) matches Some(t) && szal(m, t) is Some),
            _ => false,
        },
        StatementKind::FakeRead(_, _) | StatementKind::PlaceMention(_) | StatementKind::AscribeUserType { .. } | StatementKind::Coverage(_)
        | StatementKind::ConstEvalCounter | StatementKind::Nop => true,
        _ => false,
    }
}

// ------------------------------------------------------------------ calls

/// A leaf call with type argument `g` on arguments of types `ts`, for a place of type `dt`.
pub open spec fn leaf_st(m: MirCrate, w: Wit, l: Leaf, g: Option<Ty>, ts: Seq<Ty>, dt: Ty) -> bool {
    match sz(m, dt) {
        None => false,
        Some(n) => if l is Nop { n == 0 } else { ts.len() == nargs_of(l) && match l {
            Leaf::Syscall | Leaf::Alloc | Leaf::AllocZ => n == 8,
            Leaf::Realloc => psz(m, ts[0]) && n == 8,
            Leaf::Dealloc => psz(m, ts[0]) && n == 0,
            Leaf::SatAdd | Leaf::SatSub | Leaf::ExactDiv => prim(m, ts[1]) is Some && (prim(m, ts[0]) matches Some(it) && n == pbytes(it)),
            Leaf::Ctpop | Leaf::Cttz | Leaf::Ctlz => prim(m, ts[0]) is Some && n == 4,
            Leaf::Bswap => prim(m, ts[0]) is Some && sz(m, ts[0]) == Some(n),
            Leaf::Select => prim(m, ts[0]) is Some && sz(m, ts[1]) == Some(n) && sz(m, ts[2]) == Some(n),
            Leaf::Known => n == 1,
            Leaf::Cmp => psz(m, ts[0]) && psz(m, ts[1]) && n == 4,
            Leaf::Exit => true,
            _ => g matches Some(t) && match l {
                Leaf::Inhabited => n == 0,
                Leaf::ZeroValid => rank(w, t) > 0 && n == 0,
                Leaf::SizeOf | Leaf::AlignOf => psz(m, ts[0]) && dsz_st(m, t, sz(m, ts[0]) == Some(16nat), tfuel(m)) && n == 8,
                _ => psz(m, ts[0]) && szal(m, t) is Some && match l {
                    Leaf::Swap => rank(w, t) > 0 && psz(m, ts[1]) && n == 0,
                    Leaf::WriteBytes => prim(m, ts[1]) is Some && n == 0,
                    Leaf::Copy => psz(m, ts[1]) && n == 0,
                    Leaf::PtrDist => psz(m, ts[1]) && n == 8,
                    Leaf::ArithOffset => prim(m, ts[1]) is Some && n == 8,
                    Leaf::RawEq => psz(m, ts[1]) && n == 1,
                    Leaf::Load => rank(w, t) > 0 && sz(m, t) == Some(n),
                    Leaf::Store => sz(m, ts[1]) == sz(m, t) && n == 0,
                    Leaf::Xchg => rank(w, t) > 0 && sz(m, ts[1]) == sz(m, t) && sz(m, t) == Some(n),
                    Leaf::Cxchg => rank(w, t) > 0 && sz(m, ts[2]) == sz(m, t) && (layout(m, dt) matches Some(y) && (offs_of(y.fields) matches Some(os) && os.len() == 2
                        && fit(m, t, os, 0, n) && (off_at(os, 1) matches Some(o) && o + 1 <= n))),
                    Leaf::Xsub => rank(w, t) > 0 && prim(m, t) is Some && prim(m, ts[1]) is Some && sz(m, t) == Some(n),
                    _ => false,
                },
            },
        } },
    }
}

/// The argument types as the callee takes them (`untuple`).
pub open spec fn flat_st(m: MirCrate, x: Inst, ts: Seq<Ty>) -> Option<Seq<Ty>> {
    if !rust_call(x) { Some(ts) } else if ts.len() == 0 { None } else {
        match (rigid(m, ts.last()), layout(m, ts.last())) {
            (Some(RigidTy::Tuple(us)), Some(l)) => match offs_of(l.fields) {
                Some(os) => if os.len() == us@.len() && forall|k: int| 0 <= k < us@.len() ==> szal(m, #[trigger] us@[k]) is Some && off_at(os, k as nat) is Some { Some(ts.drop_last() + us@) } else { None },
                None => None,
            },
            _ => None,
        }
    }
}

/// A call of `insts[g]`, named by row `r` of `calls`, on arguments of types `ts`; `back`: it has a block to return to.
pub open spec fn callee_st(m: MirCrate, w: Wit, g: nat, r: Call, ts: Seq<Ty>, dt: Ty, back: bool) -> bool {
    let x = m.insts@[g as int];
    x.kind is Virtual && ts.len() > 0 && sz(m, ts[0]) == Some(16nat) || !(x.kind is Virtual) && ((panics(x) && !back) || match leaf_of(x) {
        Some(l) => !rust_call(x) && leaf_st(m, w, l, ty_arg_in(r.args), ts, dt),
        None => on(w.s@, g),
    })
}

pub open spec fn call_st(m: MirCrate, w: Wit, f: Ty, ts: Seq<Ty>, dt: Ty, back: bool) -> bool {
    match rigid(m, f) {
        Some(RigidTy::FnDef(_, _)) => find(m.calls@, |r: Call| r.fn_ty == f) matches Some(k) && (m.calls@[k as int].resolved matches Some(id)
            && (inst_idx(m, id) matches Some(g) && (flat_st(m, m.insts@[g as int], ts) matches Some(us) && callee_st(m, w, g, m.calls@[k as int], us, dt, back)))),
        Some(RigidTy::FnPtr(_)) => find(m.calls@, |r: Call| r.fn_ty == f) is None,
        _ => false,
    }
}

pub open spec fn drop_st(m: MirCrate, w: Wit, q: SP) -> bool {
    if rigid(m, q.ty) matches Some(RigidTy::Dynamic(_, _)) { q.meta } else {
        drop_row(m, q.ty) matches Some(d) && (d.empty || (inst_idx(m, d.glue) matches Some(g) && on(w.s@, g)))
    }
}

// ------------------------------------------------------------------ terminators, bodies

/// The terminator of a block of `insts[j]`, whose successors are reachable blocks.
pub open spec fn term_st(m: MirCrate, w: Wit, b: Body, j: nat, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Goto { target } => rb(w, j, target as nat),
        TerminatorKind::SwitchInt { discr, targets } => rb(w, j, targets.otherwise as nat) && (oper_st(m, w, b, discr) matches Some(t) && (sz(m, t) matches Some(n) && n <= 16))
            && forall|k: int| 0 <= k < targets.branches@.len() ==> rb(w, j, (#[trigger] targets.branches@[k]).1 as nat),
        TerminatorKind::Return | TerminatorKind::Unreachable | TerminatorKind::Abort => true,
        TerminatorKind::Drop { place, target, .. } => rb(w, j, target as nat) && (place_st(m, w, b, place) matches Some(q) && drop_st(m, w, q)),
        TerminatorKind::Call { func, args, destination, target, .. } => (target matches Some(k) ==> rb(w, j, k as nat))
            && match (oper_st(m, w, b, func), opers_st(m, w, b, args@, args@.len()), place_st(m, w, b, destination)) {
                (Some(f), Some(ts), Some(q)) => !q.meta && call_st(m, w, f, ts, q.ty, target is Some),
                _ => false,
            },
        TerminatorKind::Assert { cond, target, .. } => rb(w, j, target as nat) && (oper_st(m, w, b, cond) matches Some(t) && (sz(m, t) matches Some(n) && n <= 16)),
        _ => false,
    }
}

pub open spec fn block_st(m: MirCrate, w: Wit, b: Body, j: nat, k: BasicBlock) -> bool {
    (forall|i: int| 0 <= i < k.statements@.len() ==> stmt_st(m, w, b, (#[trigger] k.statements@[i]).kind)) && term_st(m, w, b, j, k.terminator.kind)
}

/// The locals have sizes, the parameters and the result can be copied, and a `spread_arg` is a tuple's.
pub open spec fn sig_st(m: MirCrate, w: Wit, b: Body) -> bool {
    &&& b.arg_count < b.locals@.len()
    &&& forall|i: int| 0 <= i < b.locals@.len() ==> szal(m, (#[trigger] b.locals@[i]).ty) is Some && (i <= b.arg_count ==> rank(w, b.locals@[i].ty) > 0)
    &&& b.spread_arg matches Some(l) ==> l == b.arg_count && l > 0 && (layout(m, b.locals@[l as int].ty) matches Some(y) && (offs_of(y.fields) matches Some(os)
        && forall|k: nat| k < os.len() ==> (#[trigger] off_at(os, k)) is Some))
}

/// **Every construct of `insts[j]`** that a run can reach has a meaning, given the witness.
pub open spec fn fn_ok(m: MirCrate, w: Wit, j: nat) -> bool {
    j < m.insts@.len() && (m.insts@[j as int].kind is Item || m.insts@[j as int].kind is Shim) && leaf_of(m.insts@[j as int]) is None && match m.insts@[j as int].body {
        Some(b) => sig_st(m, w, b) && rb(w, j, 0) && forall|k: nat| #[trigger] rb(w, j, k) ==> k < b.blocks@.len() && block_st(m, w, b, j, b.blocks@[k as int]),
        None => false,
    }
}

// ------------------------------------------------------------------ the set

pub open spec fn nd_ok(m: MirCrate, w: Wit) -> bool { forall|t: Ty| #[trigger] rank(w, t) > 0 ==> rank(w, t) <= tfuel(m) && norm_st(m, w, t) }

pub open spec fn ga_ok(m: MirCrate, w: Wit) -> bool {
    forall|k: nat| #[trigger] on(w.ga@, k) ==> k < m.allocs@.len() && (m.allocs@[k as int].alloc matches GlobalAlloc::Memory(a) && alloc_st(m, w, a))
}

pub open spec fn fp_ok(m: MirCrate, w: Wit) -> bool { forall|i: usize| #[trigger] on(w.fp@, i as nat) ==> (inst_idx(m, i) matches Some(j) && on(w.s@, j)) }

/// **The witness is closed.**
pub open spec fn closed(m: MirCrate, w: Wit) -> bool { nd_ok(m, w) && ga_ok(m, w) && fp_ok(m, w) && forall|j: nat| #[trigger] on(w.s@, j) ==> fn_ok(m, w, j) }

} // verus!
