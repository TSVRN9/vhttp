//! **`sem` and `sem_eff` agree** where `sem` is defined (docs/x86/mir.md §5): the relation between the value trees of one
//! and the bytes of the other, and the statement.
//!
//! `sem` copies a shared reference's pointee when the reference is made (`Val::Shr`), and a `&mut` argument's in and out
//! of a call. On memory that is right only if nobody writes what a shared reference freezes, no two `&mut` arguments
//! meet, and no enum changes variant under a `&mut` into its payload. Safe Rust ensures it and MIR's types do not, so
//! `EEnv::strict` makes a breach undefined, and the claim is: a run `sem` completes, `sem_eff` completes with the same
//! result, or stops as undefined.
//!
//! The relation claims nothing of what one side does not know: a `Val::Unit` (which `sem` also uses for uninitialised
//! locals, closures, fn pointers and `&str`), and bytes that are uninitialised, freed, or written since a shared
//! reference was made.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{mut_free, 
    adt_row, callee_of, closed, const_usize, drop_row, glue_of, inst_body, is_leaf, is_mut_ref, layout, mir_entry, mir_run, op_ty, place_ty, rigid,
    strip_pat, tfuel, unit_like, vec_elem, vec_int,
};
#[allow(unused_imports)]
use crate::sem::{CallPolicy, Out};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use ctcore::sem::{Frame, Loc, Root, Val, PE};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ where a location is

/// A region: `ty` at `off` in object `id`, with a slice's length, the variant chosen in it, and the enums it is in.
pub struct Rg { pub id: nat, pub off: nat, pub ty: Ty, pub len: Option<nat>, pub var: Option<nat>, pub gd: Seq<Gd> }

/// Where a frame's roots are: each local, and the pointee of each `&mut` parameter.
pub struct AMap { pub locals: Seq<Rg>, pub slots: Seq<Option<Rg>> }

pub open spec fn root_at(am: AMap, r: Root) -> Option<Rg> {
    match r {
        Root::Local(x) => if x < am.locals.len() { Some(am.locals[x as int]) } else { None },
        Root::Slot(j) => if j < am.slots.len() { am.slots[j as int] } else { None },
    }
}

/// The offsets of the fields reached from `r`: those of the variant chosen, or of a type that is no enum.
pub open spec fn rg_offs(m: MirCrate, t: Ty, var: Option<nat>) -> Option<Seq<MachineSize>> {
    match (layout(m, t), var) {
        (Some(l), Some(k)) => var_offs(l, k),
        (Some(l), None) => if l.fields is Union {
            if is_union(m, t) && fld_tys(m, t, 0) is Some { Some(Seq::new(fld_tys(m, t, 0)->Some_0.len(), |_i: int| MachineSize { num_bits: 0 })) } else { None }
        } else if l.fields is Arbitrary && one_var(m, t) && l.variants is Single { var_offs(l, 0) } else { None },
        _ => None,
    }
}

/// The length of the array or slice at `r`.
pub open spec fn rg_len(m: MirCrate, r: Rg) -> Option<nat> { match r.len { Some(c) => Some(c), None => arr_len(m, r.ty) } }

/// One path step, as `sem_eff_ev::proj` moves a place.
pub open spec fn rg_step(m: MirCrate, r: Rg, p: PE) -> Option<Rg> {
    if rg_size(m, r.ty, r.len) is None { None } else { match p {
        PE::Variant(k) => if is_enum(m, r.ty) && r.var is None { Some(Rg { var: Some(k), ..r }) } else { None },
        PE::Field(i) => {
            let k = match r.var { Some(k) => k, None => 0 };
            match (fld_tys(m, r.ty, k), rg_offs(m, r.ty, r.var)) {
                (Some(ts), Some(os)) => match off_at(os, i) {
                    Some(o) => if i < ts.len() {
                        Some(Rg { id: r.id, off: r.off + o, ty: ts[i as int], len: None, var: None,
                            gd: if r.var is Some { r.gd.push(Gd { off: r.off, ty: r.ty, k }) } else { r.gd } })
                    } else { None },
                    None => None,
                },
                _ => None,
            }
        },
        PE::Index(i) => match (elem(m, r.ty), rg_len(m, r)) {
            (Some((x, z)), Some(n)) => if i < n { Some(Rg { id: r.id, off: r.off + i * z, ty: x, len: None, var: None, gd: r.gd }) } else { None },
            _ => None,
        },
    } }
}

/// The region `n` steps of `path` from `r`.
pub open spec fn rg_path(m: MirCrate, r: Rg, path: Seq<PE>, n: nat) -> Option<Rg>
    decreases n,
{
    if n == 0 { Some(r) } else if n > path.len() { None } else {
        match rg_path(m, r, path, (n - 1) as nat) { Some(q) => rg_step(m, q, path[n - 1]), None => None }
    }
}

pub open spec fn loc_at(m: MirCrate, am: AMap, l: Loc) -> Option<Rg> {
    match root_at(am, l.root) { Some(r) => rg_path(m, r, l.path, l.path.len()), None => None }
}

/// The pointer to `r`.
pub open spec fn rg_pv(mem: Mem, r: Rg) -> PV {
    PV { addr: mem.objs[r.id as int].addr + r.off, prov: Some(Prov::Obj { id: r.id, since: None, gd: r.gd }) }
}

/// The number of bytes of a `t`, of `len` elements if it is a slice.
pub open spec fn rg_size(m: MirCrate, t: Ty, len: Option<nat>) -> Option<nat> {
    match len { None => match szal(m, t) { Some((n, _)) => Some(n), None => None }, Some(c) => match elem(m, t) { Some((_, z)) => Some(c * z), None => None } }
}

// ------------------------------------------------------------------ values and bytes

/// Which of the `n` bytes at `off` of object `id` a reference made at time `t` may still read.
pub open spec fn mask(mem: Mem, id: nat, off: nat, n: nat, t: nat) -> Seq<bool> {
    Seq::new(n, |i: int| mem.objs[id as int].live && unwritten(mem.log, t, id, (off + i) as nat, 1))
}

pub open spec fn all(w: Seq<bool>) -> bool { forall|i: int| 0 <= i < w.len() ==> #[trigger] w[i] }

pub open spec fn yes(n: nat) -> Seq<bool> { Seq::new(n, |_i: int| true) }

/// The bytes at `off` of `w`, and `false` past its end.
pub open spec fn wpart(w: Seq<bool>, off: nat, n: nat) -> Seq<bool> { Seq::new(n, |i: int| off + i < w.len() && w[off + i]) }

/// `r` is what `l` is, seen at type `q` with metadata `d`: the type itself, or a slice of an array's elements.
pub open spec fn seen_at(m: MirCrate, r: Rg, q: Ty, d: Option<PV>) -> bool {
    match d {
        None => r.ty == q && r.len is None && r.var is None,
        Some(c) => (r.ty == q && r.len == Some(c.addr) && r.var is None && rigid(m, q) is Some && rigid(m, q)->Some_0 is Slice) || (r.len is None && r.var is None && rigid(m, r.ty) is Some && rigid(m, r.ty)->Some_0 is Array
            && rigid(m, q) is Some && rigid(m, q)->Some_0 is Slice && elem(m, r.ty) == elem(m, q) && arr_len(m, r.ty) == Some(c.addr)),
    }
}

/// **The bytes `bs` at type `t` hold no other value than `v`.** Nothing is claimed of bytes whose flag in `w` is false,
/// of uninitialised ones, nor where the dump has no layout (there `sem_eff` has no meaning).
pub open spec fn rep(m: MirCrate, mem: Mem, am: AMap, v: Val, t: Ty, bs: Seq<AB>, w: Seq<bool>) -> bool
    decreases v, 0nat,
{
    match v {
        Val::Unit => true,
        Val::Int(x) => prim(m, strip_pat(m, t)) is Some && (all(w) ==> (dec(bs) matches Some(y) ==> y == x)),
        Val::Tup(vs) => rigid(m, t) is Some && rigid(m, t)->Some_0 is Tuple && match (fld_tys(m, t, 0), rg_offs(m, t, None)) {
            (Some(ts), Some(os)) => forall|i: int| 0 <= i < vs.len() && i < ts.len() ==> rep_at(m, mem, am, #[trigger] vs[i], ts[i], off_at(os, i as nat), bs, w),
            _ => true,
        },
        Val::Adt(k, vs) => rigid(m, t) is Some && rigid(m, t)->Some_0 is Adt && (adt_row(m, t) matches Some(a) && !(a.kind is Union)) && match layout(m, t) {
            Some(l) => tag_rep(m, t, l, k, bs, w) && match (fld_tys(m, t, k), var_offs(l, k)) {
                (Some(ts), Some(os)) => forall|i: int| 0 <= i < vs.len() && i < ts.len() ==> rep_at(m, mem, am, #[trigger] vs[i], ts[i], off_at(os, i as nat), bs, w),
                _ => true,
            },
            None => true,
        },
        // the elements of a `Vec` are not claimed: `sem` has them in the value, memory behind a raw pointer
        Val::Arr(vs) => vec_elem(m, t) is Some || (rigid(m, t) is Some && (rigid(m, t)->Some_0 is Array || rigid(m, t)->Some_0 is Slice) && match elem(m, t) {
            Some((x, z)) => (rigid(m, t)->Some_0 is Array ==> arr_len(m, t) == Some(vs.len()))
                && forall|i: int| 0 <= i < vs.len() ==> rep_at(m, mem, am, #[trigger] vs[i], x, Some((i * z) as nat), bs, w),
            None => true,
        }),
        Val::Shr(b) => match rigid(m, t) {
            Some(RigidTy::Ref(_, q, Mutability::Not)) => all(w) ==> match split_ptr(bs) {
                Ok((p, d)) => meta_ok(m, q, *b, d) && match rg_size(m, q, match d { Some(c) => Some(c.addr), None => None }) {
                    Some(n) => if n == 0 { rep(m, mem, am, *b, q, seq![], seq![]) } else {
                        p.prov matches Some(Prov::Obj { id, since: Some(t0), .. }) && id < mem.objs.len() && t0 <= mem.log.len() && (mem.objs[id as int].addr <= p.addr ==> {
                            let off = (p.addr - mem.objs[id as int].addr) as nat;
                            off + n <= mem.objs[id as int].size ==> rep(m, mem, am, *b, q, part(mem.objs[id as int].bytes, off, n), mask(mem, id, off, n, t0))
                        })
                    },
                    None => true,
                },
                Err(_) => true,
            },
            _ => false,
        },
        Val::Mut(l) => match rigid(m, t) {
            Some(RigidTy::Ref(_, q, Mutability::Mut)) => all(w) ==> match split_ptr(bs) {
                Ok((p, d)) => loc_at(m, am, l) matches Some(r) && seen_at(m, r, q, d)
                    && (p.prov matches Some(Prov::Obj { id, since: None, .. }) && id < mem.objs.len() && (mem.objs[id as int].live ==> p == rg_pv(mem, r))),
                Err(_) => true,
            },
            _ => false,
        },
    }
}

/// Metadata `d` of a pointer to a `q` that holds `v`: none, or the length of a slice. An array has its type's length.
pub open spec fn meta_ok(m: MirCrate, q: Ty, v: Val, d: Option<PV>) -> bool {
    match d {
        Some(c) => rigid(m, q) is Some && rigid(m, q)->Some_0 is Slice && (v matches Val::Arr(vs) ==> vs.len() == c.addr),
        None => arr_len(m, q) is Some ==> (v matches Val::Arr(vs) ==> arr_len(m, q) == Some(vs.len())),
    }
}

/// `rep` of a part: a value of type `t` at `off`.
pub open spec fn rep_at(m: MirCrate, mem: Mem, am: AMap, v: Val, t: Ty, off: Option<nat>, bs: Seq<AB>, w: Seq<bool>) -> bool
    decreases v, 1nat,
{
    match (off, szal(m, t)) {
        (Some(o), Some((n, _))) => o + n <= bs.len() ==> rep(m, mem, am, v, t, part(bs, o, n), wpart(w, o, n)),
        _ => true,
    }
}

/// A readable, initialised tag names variant `k`.
pub open spec fn tag_rep(m: MirCrate, t: Ty, l: LayoutShape, k: nat, bs: Seq<AB>, w: Seq<bool>) -> bool {
    (tag_at(l) matches Some((o, n, _)) ==> all(wpart(w, o, n))) ==> (active(m, t, bs) matches Ok(j) ==> j == k)
}

// ------------------------------------------------------------------ the hypotheses on the dump

/// `a` and `c`, `n` and `k` bytes long, do not meet.
pub open spec fn off_range(a: nat, n: nat, c: nat, k: nat) -> bool { n == 0 || k == 0 || a + n <= c || c + k <= a }

/// The fields of types `ts` at `os` lie in `n` bytes and do not meet.
pub open spec fn flds_ok(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, n: nat) -> bool {
    &&& forall|i: int| 0 <= i < ts.len() && (#[trigger] szal(m, ts[i])) is Some && off_at(os, i as nat) is Some
        ==> off_at(os, i as nat)->Some_0 + szal(m, ts[i])->Some_0.0 <= n
    &&& forall|i: int, j: int| 0 <= i < j < ts.len() && (#[trigger] szal(m, ts[i])) is Some && (#[trigger] szal(m, ts[j])) is Some && off_at(os, i as nat) is Some
        && off_at(os, j as nat) is Some
        ==> off_range(off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0, off_at(os, j as nat)->Some_0, szal(m, ts[j])->Some_0.0)
}

/// The tag, when variant `k` writes one, meets none of `k`'s fields.
pub open spec fn tag_ok(m: MirCrate, t: Ty, k: nat, ts: Seq<Ty>, os: Seq<MachineSize>) -> bool {
    tag_of(m, t, k) matches Ok(Some((o, n, _))) ==> forall|i: int| 0 <= i < ts.len() && (#[trigger] szal(m, ts[i])) is Some && off_at(os, i as nat) is Some
        ==> off_range(off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0, o, n)
}

/// The layout of the array type `t` is `count` elements at a stride that is their size.
pub open spec fn arr_ok(m: MirCrate, t: Ty) -> bool {
    match (szal(m, t), elem(m, t), arr_len(m, t)) {
        (Some((n, _)), Some((x, z)), Some(c)) => n == c * z && const_usize(m, rigid(m, t)->Some_0->Array_1.id) == Some(c as u64)
            && c <= crate::sem::USZ && (szal(m, x) matches Some((y, _)) ==> y == z),
        _ => false,
    }
}

/// A scalar has its integer's size, a pattern type is one of a scalar or a raw pointer, and a reference to an array or
/// to a type of one value is one word.
pub open spec fn scalar_ok(m: MirCrate, t: Ty) -> bool {
    &&& prim(m, strip_pat(m, t)) matches Some(it) ==> (szal(m, t) matches Some((n, _)) ==> n == pbytes(it))
    &&& rigid(m, t) matches Some(RigidTy::Pat(b, _)) ==> prim(m, b) is Some || (rigid(m, b) matches Some(RigidTy::RawPtr(_, _)))
    &&& rigid(m, t) matches Some(RigidTy::Ref(_, q, _)) ==> (rigid(m, q) matches Some(RigidTy::Array(_, _))) || unit_like(m, q, tfuel(m), true) is Some
        ==> (szal(m, t) matches Some((n, _)) ==> n == 8)
}

/// **Every layout row places fields apart**, as rustc's do (Reference, "Type layout"): in an array, elements by the
/// stride, which is their size, and as many as the type says; and a type of one value has a size.
pub open spec fn lay_ok(m: MirCrate) -> bool {
    &&& forall|t: Ty, k: nat| (#[trigger] fld_tys(m, t, k)) is Some && szal(m, t) is Some && !(rigid(m, t)->Some_0 is Adt && adt_row(m, t)->Some_0.kind is Union) ==> {
        let ts = fld_tys(m, t, k)->Some_0;
        var_offs(layout(m, t)->Some_0, k) matches Some(os) ==> flds_ok(m, ts, os, szal(m, t)->Some_0.0) && tag_ok(m, t, k, ts, os)
    }
    &&& forall|t: Ty, i: int| is_union(m, t) && szal(m, t) is Some && fld_tys(m, t, 0) is Some && 0 <= i < fld_tys(m, t, 0)->Some_0.len()
        && (#[trigger] szal(m, #[trigger] fld_tys(m, t, 0)->Some_0[i])) is Some ==> szal(m, fld_tys(m, t, 0)->Some_0[i])->Some_0.0 <= szal(m, t)->Some_0.0
    &&& forall|t: Ty| (#[trigger] rigid(m, t)) is Some && rigid(m, t)->Some_0 is Array && layout(m, t) is Some ==> arr_ok(m, t)
    &&& forall|t: Ty| (#[trigger] rigid(m, t)) is Some && rigid(m, t)->Some_0 is Slice && elem(m, t) is Some ==>
        (szal(m, elem(m, t)->Some_0.0) matches Some((y, _)) ==> y == elem(m, t)->Some_0.1)
    &&& forall|t: Ty| (#[trigger] rigid(m, t)) is Some ==> scalar_ok(m, t)
    &&& forall|t: Ty| (#[trigger] unit_like(m, t, tfuel(m), true)) is Some && layout(m, t) is Some ==> szal(m, t) is Some
}

/// No allocation in the dump is writable (a promoted constant is not; `sem` has no `static`s).
pub open spec fn const_mem(m: MirCrate) -> bool { forall|k: int| 0 <= k < m.allocs@.len() ==> ((#[trigger] m.allocs@[k]).alloc matches GlobalAlloc::Memory(a) ==> a.mutability is Not) }

/// What both semantics run as a body: no row of `sem`'s std model or of its policy (which stand for bodies `sem_eff` runs),
/// no `rust-call` function, no leaf of `sem_eff`.
pub open spec fn body_fn(m: MirCrate, pol: CallPolicy, j: nat, g: GenericArgs) -> bool {
    j < m.insts@.len() && !is_leaf(m, pol, m.insts@[j as int].key@, g) && !rust_call(m.insts@[j as int]) && leaf_of(m.insts@[j as int]) is None
}

/// The calls and drops a terminator makes are of such bodies.
pub open spec fn plain_term(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Call { func, target, .. } => target is None || (callee_of(m, func) matches Some((j, g)) ==> body_fn(m, pol, j, g)),
        TerminatorKind::Drop { place, .. } => match place_ty(m, b, place) {
            Some(t) => match drop_row(m, t) {
                Some(d) => d.empty || (!vec_int(m, t) && (glue_of(m, d.glue) matches Some((j, gb)) ==> leaf_of(m.insts@[j as int]) is None
                    && pointee(m, gb.locals@[1].ty) == Some(t))),
                None => true,
            },
            None => true,
        },
        _ => true,
    }
}

/// The two reference types have one mutability.
pub open spec fn same_mut(m: MirCrate, t: Ty, u: Ty) -> bool {
    match (rigid(m, t), rigid(m, u)) { (Some(RigidTy::Ref(_, _, a)), Some(RigidTy::Ref(_, _, c))) => a == c, _ => false }
}

/// A shared reference is made only to memory without `UnsafeCell`, a cast to a subtype keeps the type, and an unsizing
/// the mutability (rustc reborrows a `&mut` first).
pub open spec fn plain_rv(m: MirCrate, b: Body, rv: Rvalue) -> bool {
    match rv {
        Rvalue::Ref(_, BorrowKind::Shared, p) => place_ty(m, b, p) matches Some(t) ==> frozen(m, t, tfuel(m)),
        Rvalue::Cast(CastKind::Subtype, x, to) => op_ty(m, b, x) == Some(to),
        Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize), x, to) => op_ty(m, b, x) matches Some(t) ==> same_mut(m, t, to),
        _ => true,
    }
}

pub open spec fn plain_stmt(m: MirCrate, b: Body, s: Statement) -> bool { match s.kind { StatementKind::Assign(_, rv) => plain_rv(m, b, rv), _ => true } }

/// `sem`'s closed set `s` with reachable blocks `rs`, where every block is plain.
pub open spec fn plain(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>) -> bool {
    &&& closed(m, pol, s, rs)
    &&& forall|j: nat| #[trigger] s.contains(j) ==> inst_body(m, j)->Some_0.spread_arg is None
    &&& forall|j: nat, bb: nat| s.contains(j) && #[trigger] rs(j).contains(bb) ==> {
        let b = inst_body(m, j)->Some_0;
        let k = b.blocks@[bb as int];
        plain_term(m, pol, b, k.terminator.kind) && forall|i: int| 0 <= i < k.statements@.len() ==> plain_stmt(m, b, #[trigger] k.statements@[i])
    }
}

// ------------------------------------------------------------------ the statement

/// The memory a run starts from: the globals first, as `glob_mem` has them, and objects as `new_obj` makes them.
pub open spec fn mem_ok(m: MirCrate, e: EEnv, mem: Mem) -> bool {
    // the numbers of addresses are the addresses: `sem` has no other
    &&& e.num is None
    &&& m.allocs@.len() <= mem.objs.len()
    &&& forall|k: int| 0 <= k < m.allocs@.len() ==> #[trigger] mem.objs[k] == glob_obj(m, e, k as nat)
    &&& forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] mem.objs[k]).bytes.len() == mem.objs[k].size && mem.objs[k].addr + mem.objs[k].size <= crate::sem_heap::HUSZ
    &&& forall|j: int| 0 <= j < mem.log.len() ==> m.allocs@.len() <= (#[trigger] mem.log[j]).id < mem.objs.len()
}

/// No frame: a value that holds under it has no location.
pub open spec fn am0() -> AMap { AMap { locals: seq![], slots: seq![] } }

/// The bytes `bs` of a `&mut` argument point to `r`, which holds the slot `v`; those of any other argument hold `v`.
pub open spec fn arg_in(m: MirCrate, mem: Mem, bs: Seq<AB>, t: Ty, v: Val, slot: Val, r: Option<Rg>) -> bool {
    if is_mut_ref(m, t) {
        match (r, split_ptr(bs), pointee(m, t)) {
            (Some(r), Ok((p, d)), Some(q)) => r.var is None && r.id < mem.objs.len() && p == rg_pv(mem, r) && seen_at(m, r, q, d) && slot_rep(m, mem, am0(), slot, r),
            _ => false,
        }
    } else { r is None && rep(m, mem, am0(), v, t, bs, yes(bs.len())) }
}

pub open spec fn arg_rep(m: MirCrate, mem: Mem, x: EV, t: Ty, v: Val, slot: Val, r: Option<Rg>) -> bool { x.ty == t && arg_in(m, mem, x.bs, t, v, slot, r) }

/// The region `r` holds `v`.
pub open spec fn slot_rep(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg) -> bool {
    rg_size(m, r.ty, r.len) matches Some(n) && r.id < mem.objs.len() && r.off + n <= mem.objs[r.id as int].size
        && (r.len matches Some(c) ==> meta_ok(m, r.ty, v, Some(word(c))))
        && rep(m, mem, am, v, r.ty, part(mem.objs[r.id as int].bytes, r.off, n), yes(n))
}

/// `sem`'s arguments and slots are what `vs` and memory hold, the slots at `rs`.
pub open spec fn args_rep(m: MirCrate, mem: Mem, b: Body, vs: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>) -> bool {
    &&& vs.len() == b.arg_count && args.len() == b.arg_count && slots.len() == b.arg_count && rs.len() == b.arg_count
    &&& forall|j: int| 0 <= j < vs.len() ==> arg_rep(m, mem, #[trigger] vs[j], b.locals@[j + 1].ty, args[j], slots[j], rs[j])
}

/// How a run of `sem_eff` may end when `sem`'s ends in `fr`: it returned the same result and left the same slots, having
/// made no system call; or it is undefined, the environment gave an unusable address, or a construct has no semantics
/// (which `sem_eff_ok` excludes from the bodies alone). Not a panic, and not a run without end.
pub open spec fn ends(m: MirCrate, b: Body, fr: Frame, rs: Seq<Option<Rg>>, io: Io, o: EOut) -> bool {
    let am = am0();
    match o {
        EOut::Ret(bs, m2, io2) => {
            &&& io2 == io
            &&& fr.locals.len() > 0 && rep(m, m2, am, fr.locals[0], b.locals@[0].ty, bs, yes(bs.len()))
            &&& fr.slots.len() == rs.len() && forall|j: int| 0 <= j < rs.len() ==> ((#[trigger] rs[j]) matches Some(r) ==> slot_rep(m, m2, am, fr.slots[j], r))
        },
        EOut::Stop(Er::Ub(_), _) | EOut::Stop(Er::Env, _) | EOut::Stop(Er::Unsup, _) => true,
        _ => false,
    }
}

/// The result and the slots `rs` have no locations of the frame that ends, as `sem`'s own callers require (`return_to`).
pub open spec fn fr_free(fr: Frame, rs: Seq<Option<Rg>>) -> bool {
    fr.locals.len() > 0 && mut_free(fr.locals[0]) && fr.slots.len() == rs.len() && forall|j: int| 0 <= j < rs.len() && (#[trigger] rs[j]) is Some ==> mut_free(fr.slots[j])
}

/// One run of `insts[i]` in both.
pub open spec fn agrees_at(m: MirCrate, pol: CallPolicy, i: nat, e: EEnv, mem: Mem, vs: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>, io: Io, fuel: nat) -> bool {
    e.strict && mem_ok(m, e, mem) && args_rep(m, mem, inst_body(m, i)->Some_0, vs, args, slots, rs) ==> match mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) {
        Out::Done(fr, _, _) => fr_free(fr, rs) ==> exists|n: nat| ends(m, inst_body(m, i)->Some_0, fr, rs, io, #[trigger] eff_run(m, e, i, vs, mem, io, n)),
        _ => true,
    }
}

/// **Agreement** for `insts[i]`: whatever the arguments and the environment, if `sem` completes, `sem_eff` ends in some
/// number of steps as `ends` says.
pub open spec fn agrees(m: MirCrate, pol: CallPolicy, i: nat) -> bool {
    forall|e: EEnv, mem: Mem, vs: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>, io: Io, fuel: nat| #[trigger] agrees_at(m, pol, i, e, mem, vs, args, slots, rs, io, fuel)
}

} // verus!
