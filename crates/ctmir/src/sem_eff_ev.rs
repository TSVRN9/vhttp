//! Places, constants, operands and rvalues of `sem_eff`. Evaluation reads memory and never writes it. Integer operations
//! are `ctcore::sem`'s and their undefined cases `sem::bin_ok`'s, on the integers the bytes hold.
#[allow(unused_imports)]
use crate::json::Json;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, bin_ok, const_usize, core_bin, find, find_from, in_range, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, cast, ival, signed, unop};
#[allow(unused_imports)]
use ctcore::syntax::{BinOp as COp, IntTy as CTy, UnOp as CUn};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ global memory

pub open spec fn alloc_row(m: MirCrate, id: AllocId) -> Option<nat> { find(m.allocs@, |r: AllocRow| r.id == id) }

/// The instance a `GlobalAlloc::Function` names (rustc_public's `Instance`: `{kind, def}`).
pub open spec fn fn_alloc(j: Json) -> Option<InstanceDef> {
    match jget(j, b"def"@) { Some(Json::Num(false, d)) => if d <= usize::MAX { Some(d as usize) } else { None }, _ => None }
}

/// The pointer to the memory in row `k`: what is immutable is frozen from the start.
pub open spec fn glob_pv(m: MirCrate, e: EEnv, k: nat) -> PV {
    let fz = m.allocs@[k as int].alloc matches GlobalAlloc::Memory(a) && !(a.mutability is Mut);
    PV { addr: (e.glob)(k), prov: Some(Prov::Obj { id: k, since: if fz { Some(0) } else { None }, gd: seq![] }) }
}

/// What a pointer to allocation `id` holds before its offset is added. A vtable is the memory in the row after it.
pub open spec fn alloc_pv(m: MirCrate, e: EEnv, id: AllocId) -> Option<PV> {
    match alloc_row(m, id) {
        Some(k) => match m.allocs@[k as int].alloc {
            GlobalAlloc::Memory(_) => Some(glob_pv(m, e, k)),
            GlobalAlloc::Function(j) => match fn_alloc(j) { Some(i) => Some(PV { addr: (e.func)(i), prov: Some(Prov::Fun(i)) }), None => None },
            GlobalAlloc::VTable(_, _) => if k + 1 < m.allocs@.len() && m.allocs@[k as int + 1].alloc is Memory {
                Some(glob_pv(m, e, k + 1))
            } else { None },
            _ => None,
        },
        None => None,
    }
}

/// The provenance entry of `a` that covers byte `i`.
pub open spec fn prov_row(a: Allocation, i: nat) -> Option<nat> { find(a.provenance.ptrs@, |r: (usize, AllocId)| r.0 <= i && i < r.0 + 8) }

/// Byte `i` of allocation `a`: a pointer's 8 bytes hold the offset in the allocation they point into, to which that
/// allocation's address is added.
pub open spec fn abyte(m: MirCrate, e: EEnv, a: Allocation, i: nat) -> Option<AB> {
    if i >= a.bytes@.len() { None } else {
        match prov_row(a, i) {
            Some(k) => {
                let (o, id) = a.provenance.ptrs@[k as int];
                match (alloc_pv(m, e, id), crate::sem::le(a, o as nat, 8)) {
                    (Some(p), Some(off)) => Some(enc_pv(PV { addr: p.addr + off, prov: p.prov })[i - o]),
                    _ => None,
                }
            },
            None => match a.bytes@[i as int] { Some(x) => Some(AB::By(x, None)), None => Some(AB::Un) },
        }
    }
}

/// The pointers in `a` are in order and do not overlap.
pub open spec fn prov_ok(a: Allocation) -> bool { forall|i: int, j: int| 0 <= i < j < a.provenance.ptrs@.len() ==> (#[trigger] a.provenance.ptrs@[i]).0 + 8 <= (#[trigger] a.provenance.ptrs@[j]).0 }

pub open spec fn alloc_ok(m: MirCrate, e: EEnv, a: Allocation) -> bool { prov_ok(a) && forall|i: nat| i < a.bytes@.len() ==> (#[trigger] abyte(m, e, a, i)) is Some }

/// An allocation's bytes; `Unsup` when it points at something without semantics (a `TypeId`, a static whose value is not
/// in the dump).
pub open spec fn alloc_bytes(m: MirCrate, e: EEnv, a: Allocation) -> Result<Seq<AB>, Er> {
    if alloc_ok(m, e, a) { Ok(Seq::new(a.bytes@.len(), |i: int| abyte(m, e, a, i as nat)->Some_0)) } else { Err(Er::Unsup) }
}

/// The object of row `k` of `allocs`. A row that is no memory, or that cannot be read, keeps its index as a dead object.
pub open spec fn glob_obj(m: MirCrate, e: EEnv, k: nat) -> Obj {
    match m.allocs@[k as int].alloc {
        GlobalAlloc::Memory(a) => match alloc_bytes(m, e, a) {
            Ok(bs) => Obj { addr: (e.glob)(k), size: bs.len(), align: a.align as nat, live: true, kind: OKind::Global, wr: a.mutability is Mut, bytes: bs },
            Err(_) => Obj { addr: 0, size: 0, align: 1, live: false, kind: OKind::Global, wr: false, bytes: seq![] },
        },
        _ => Obj { addr: 0, size: 0, align: 1, live: false, kind: OKind::Global, wr: false, bytes: seq![] },
    }
}

/// The globals in memory, before a run.
pub open spec fn glob_mem(m: MirCrate, e: EEnv) -> Mem { Mem { objs: Seq::new(m.allocs@.len(), |k: int| glob_obj(m, e, k as nat)), log: seq![], maps: seq![] } }

// ------------------------------------------------------------------ typed access

pub open spec fn has_prov(b: AB) -> bool { b is By && b->By_1 is Some }

/// A byte of a pointer became a number.
pub open spec fn loses(b: AB, x: AB) -> bool { has_prov(b) && x is By && !has_prov(x) }

/// A byte of `bs` that belongs to a pointer is in `x` a number.
pub open spec fn stripped(bs: Seq<AB>, x: Seq<AB>) -> bool {
    exists|i: int| 0 <= i < bs.len() && i < x.len() && loses(#[trigger] bs[i], x[i])
}

/// `bs` with the numbers `ns` for the bytes that `x` strips.
pub open spec fn as_nums(bs: Seq<AB>, x: Seq<AB>, ns: Seq<u8>) -> Seq<AB> {
    Seq::new(bs.len(), |i: int| if i < x.len() && loses(bs[i], x[i]) { AB::By(ns[i], None) } else { bs[i] })
}

/// A value of type `t` in the bytes `u`, in which the numbers stand. If the read still strips one, it took an enum's tag from the bytes of a pointer and the
/// variant depends on where an object lies: undefined.
pub open spec fn shown(m: MirCrate, t: Ty, u: Seq<AB>) -> Result<EV, Er> {
    match tnorm(m, t, u) { Ok(y) => if stripped(u, y) { Err(Er::Ub(Uk::Invalid)) } else { Ok(EV { ty: t, bs: y }) }, Err(r) => Err(r) }
}

pub open spec fn get(m: MirCrate, e: EEnv, mem: Mem, pl: Pl) -> Result<EV, Er> {
    match szal(m, pl.ty) {
        Some((n, al)) => if pl.bad { Err(Er::Ub(Uk::Align)) } else if e.strict && !gd_ok(m, mem, pl.p) { Err(Er::Ub(Uk::Inactive)) } else { match load(e.strict, mem, pl.p, n, al) {
            Ok(bs) => match tnorm(m, pl.ty, bs) {
                Ok(x) => match e.num {
                    Some(f) => if stripped(bs, x) { shown(m, pl.ty, as_nums(bs, x, f(mem, pl.p))) } else { Ok(EV { ty: pl.ty, bs: x }) },
                    None => Ok(EV { ty: pl.ty, bs: x }),
                },
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        } },
        None => Err(Er::Unsup),
    }
}

/// A store of a sized value; a place with metadata is unsized.
pub open spec fn set(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>) -> Result<Mem, Er> {
    match szal(m, pl.ty) {
        Some((n, al)) => if bs.len() != n || pl.meta is Some { Err(Er::Unsup) } else if e.strict && !gd_ok(m, mem, pl.p) { Err(Er::Ub(Uk::Inactive)) } else {
            match store(e.strict, mem, pl.p, bs, al) {
                Ok(m1) => if e.strict && !gd_ok(m, m1, pl.p) { Err(Er::Ub(Uk::Inactive)) } else { Ok(m1) },
                Err(r) => Err(r),
            }
        },
        None => Err(Er::Unsup),
    }
}

// ------------------------------------------------------------------ places

pub open spec fn loc_pl(b: Body, mem: Mem, fr: EFr, x: nat) -> Result<Pl, Er> {
    if x < b.locals@.len() && x < fr.locs.len() && fr.locs[x as int] < mem.objs.len() {
        let id = fr.locs[x as int];
        Ok(Pl { p: obj_pv(mem.objs[id as int].addr, id), meta: None, ty: b.locals@[x as int].ty, var: None, bad: false })
    } else { Err(Er::Unsup) }
}

/// A pointer value split into address and metadata: 8 or 16 bytes.
pub open spec fn split_ptr(bs: Seq<AB>) -> Result<(PV, Option<PV>), Er> {
    if bs.len() == 8 {
        match dec_pv(bs) { Some(p) => Ok((p, None)), None => Err(Er::Ub(Uk::Invalid)) }
    } else if bs.len() == 16 {
        match (dec_pv(part(bs, 0, 8)), dec_pv(part(bs, 8, 8))) { (Some(p), Some(d)) => Ok((p, Some(d))), _ => Err(Er::Ub(Uk::Invalid)) }
    } else { Err(Er::Unsup) }
}

/// `n` rounded up to a multiple of `al`.
pub open spec fn round(n: nat, al: nat) -> nat { if al == 0 { n } else { ((n + al - 1) / al as int * al) as nat } }

/// Word `i` of the vtable at `vt`: 0 the drop glue (null without one), 1 the size, 2 the alignment, then the methods.
pub open spec fn vt_word(mem: Mem, vt: PV, i: nat) -> Result<PV, Er> {
    match load(false, mem, PV { addr: vt.addr + 8 * i, prov: vt.prov }, 8, 8) {
        Ok(bs) => match dec_pv(bs) { Some(p) => Ok(p), None => Err(Er::Ub(Uk::Invalid)) },
        Err(r) => Err(r),
    }
}

/// Size and alignment of the value of type `t` behind a pointer with metadata `meta`: a slice's from its length, a trait
/// object's from its vtable, a struct's with an unsized tail from the tail's.
pub open spec fn dsz(m: MirCrate, mem: Mem, t: Ty, meta: Option<PV>, fuel: nat) -> Result<(nat, nat), Er>
    decreases fuel,
{
    match (meta, rigid(m, t), layout(m, t)) {
        (None, _, _) => match szal(m, t) { Some(x) => Ok(x), None => Err(Er::Unsup) },
        (Some(d), Some(r), Some(l)) => if fuel == 0 || l.abi_align == 0 { Err(Er::Unsup) } else {
            match r {
                RigidTy::Dynamic(_, _) => match (vt_word(mem, d, 1), vt_word(mem, d, 2)) {
                    (Ok(n), Ok(al)) => Ok((n.addr, al.addr)),
                    (Err(e), _) => Err(e),
                    (_, Err(e)) => Err(e),
                },
                RigidTy::Slice(_) | RigidTy::Str => match stride(m, t) { Some(z) => Ok((d.addr * z, l.abi_align as nat)), None => Err(Er::Unsup) },
                RigidTy::Tuple(_) | RigidTy::Adt(_, _) => match (fld_tys(m, t, 0), offs_of(l.fields)) {
                    (Some(ts), Some(os)) => if ts.len() == 0 || os.len() != ts.len() { Err(Er::Unsup) } else {
                        match (off_at(os, (os.len() - 1) as nat), dsz(m, mem, ts.last(), meta, (fuel - 1) as nat)) {
                            (Some(o), Ok((n, al))) => {
                                let a = if al > l.abi_align { al } else { l.abi_align as nat };
                                Ok((round(round(o, al) + n, a), a))
                            },
                            (_, Err(e)) => Err(e),
                            _ => Err(Er::Unsup),
                        }
                    },
                    _ => Err(Er::Unsup),
                },
                _ => Err(Er::Unsup),
            }
        },
        _ => Err(Er::Unsup),
    }
}

pub open spec fn is_enum(m: MirCrate, t: Ty) -> bool { rigid(m, t) is Some && rigid(m, t)->Some_0 is Adt && (adt_row(m, t) matches Some(a) && a.kind is Enum) }

pub open spec fn is_union(m: MirCrate, t: Ty) -> bool { rigid(m, t) is Some && rigid(m, t)->Some_0 is Adt && adt_row(m, t) is Some && adt_row(m, t)->Some_0.kind is Union }

/// A type whose fields are reached without a variant: a tuple, a closure or a struct.
pub open spec fn one_var(m: MirCrate, t: Ty) -> bool { rigid(m, t) is Some && (rigid(m, t)->Some_0 is Adt ==> adt_row(m, t) is Some && adt_row(m, t)->Some_0.kind is Struct) }

/// A place without metadata is of a sized type.
pub open spec fn thin_ok(m: MirCrate, pl: Pl) -> bool { pl.meta is None ==> szal(m, pl.ty) is Some }

/// The layout has no room for variant `k`: another is its only inhabited one, or none is. No value is of that variant
/// (Reference, "Behavior considered undefined": an invalid value, such as one of an uninhabited type).
pub open spec fn absent(l: LayoutShape, k: nat) -> bool { match l.variants { VariantsShape::Single { index } => index != k, VariantsShape::Empty => true, _ => false } }

/// A field of layout `fl` in a packed struct of layout `l` may be at an address its own type is not aligned to. An access
/// through the field needs only the struct's alignment, which a place does not carry: no meaning, and not a misaligned one.
pub open spec fn packed(l: LayoutShape, fl: LayoutShape) -> bool { fl.abi_align > l.abi_align }

/// Where field `i` of `pl` is. The tail of an unsized struct keeps the metadata; its offset is the layout's, rounded up
/// to the alignment a vtable gives it.
pub open spec fn fld_pl(m: MirCrate, mem: Mem, pl: Pl, i: nat, ft: Ty) -> Result<Pl, Er> {
    match layout(m, pl.ty) {
        Some(l) => {
            let off = match pl.var {
                Some(k) => match var_offs(l, k) { Some(os) => off_at(os, i), None => None },
                None => match l.fields {
                    FieldsShape::Union(_) => if is_union(m, pl.ty) { Some(0nat) } else { None },
                    // an enum's fields are reached through a variant
                    FieldsShape::Arbitrary { .. } => if !one_var(m, pl.ty) || !(l.variants is Single) { None } else { match var_offs(l, 0) { Some(os) => off_at(os, i), None => None } },
                    _ => None,
                },
            };
            match (off, layout(m, ft)) {
                (Some(o), Some(fl)) => if !fld_is(m, pl, i, ft) || !thin_ok(m, pl) || packed(l, fl) { Err(Er::Unsup) } else { match if unsz_lay(fl) { dsz(m, mem, ft, pl.meta, tfuel(m)) } else { Ok((0, 1)) } {
                    Ok((_, al)) => match shift(mem, match pl.var { Some(k) => guard(mem, pl.p, pl.ty, k), None => pl.p }, round(o, al) as int) {
                        Ok(p) => Ok(Pl { p, meta: if unsz_lay(fl) { pl.meta } else { None }, ty: ft, var: None, bad: pl.bad }),
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                } },
                // a field of a variant no value holds
                _ => Err(if pl.var matches Some(k) && absent(l, k) { Er::Ub(Uk::Invalid) } else { Er::Unsup }),
            }
        },
        None => Err(Er::Unsup),
    }
}

/// Field `i` of `pl`'s type, in the variant chosen, has the type the projection names.
pub open spec fn fld_is(m: MirCrate, pl: Pl, i: nat, ft: Ty) -> bool {
    match fld_tys(m, pl.ty, match pl.var { Some(k) => k, None => 0 }) { Some(ts) => i < ts.len() && ts[i as int] == ft, None => false }
}

/// The length of an array or slice place.
pub open spec fn pl_len(m: MirCrate, pl: Pl) -> Result<nat, Er> {
    match pl.meta { Some(d) => Ok(d.addr), None => match arr_len(m, pl.ty) { Some(n) => Ok(n), None => Err(Er::Unsup) } }
}

pub open spec fn elem_pl(m: MirCrate, mem: Mem, pl: Pl, i: nat) -> Result<Pl, Er> {
    match (elem(m, pl.ty), pl_len(m, pl)) {
        (Some((e, z)), Ok(n)) => if !thin_ok(m, pl) { Err(Er::Unsup) } else if i < n {
            match shift(mem, pl.p, (i * z) as int) { Ok(p) => Ok(Pl { p, meta: None, ty: e, var: None, bad: pl.bad }), Err(r) => Err(r) }
        } else { Err(Er::Ub(Uk::Index)) },
        (_, Err(r)) => Err(r),
        _ => Err(Er::Unsup),
    }
}

/// The variant stored at `pl`.
pub open spec fn pl_active(m: MirCrate, e: EEnv, mem: Mem, pl: Pl) -> Result<nat, Er> {
    match szal(m, pl.ty) {
        Some((n, al)) => if e.strict && !gd_ok(m, mem, pl.p) { Err(Er::Ub(Uk::Inactive)) } else {
            match load(e.strict, mem, pl.p, n, al) { Ok(bs) => active(m, pl.ty, bs), Err(r) => Err(r) }
        },
        None => Err(Er::Unsup),
    }
}

/// `p` is aligned for the type `q`, as far as that is known without a vtable.
pub open spec fn ty_level(m: MirCrate, q: Ty, p: PV) -> bool { al_of(m, q) matches Some(al) ==> p.addr % al == 0 }

/// The value of type `q` that `p` points to lies in a live object (checked under `strict` when a pointer is followed).
pub open spec fn covers(m: MirCrate, mem: Mem, q: Ty, p: PV, meta: Option<PV>) -> bool {
    dsz(m, mem, q, meta, tfuel(m)) matches Ok((n, _)) && (n > 0 ==> target(mem, p, n) is Some)
}

/// One projection. Pointer arithmetic is in bounds (`shift`); `Index` past the end is undefined, as rustc's check before
/// it has failed.
pub open spec fn proj(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, pl: Pl, pe: ProjectionElem) -> Result<Pl, Er> {
    match pe {
        ProjectionElem::Deref => match pointee(m, pl.ty) {
            Some(q) => match get(m, e, mem, pl) {
                Ok(v) => match split_ptr(v.bs) {
                    Ok((p, meta)) => if e.strict && !covers(m, mem, q, p, meta) { Err(Er::Ub(Uk::Pointer)) } else { Ok(Pl { p, meta, ty: q, var: None, bad: !ty_level(m, q, p) }) },
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            },
            None => Err(Er::Unsup),
        },
        ProjectionElem::Field(i, ft) => fld_pl(m, mem, pl, i as nat, ft),
        ProjectionElem::Index(x) => match loc_pl(b, mem, fr, x as nat) {
            Ok(ip) => if prim(m, ip.ty) == Some(CTy::Usize) {
                match get(m, e, mem, ip) {
                    Ok(v) => match int_val(v.bs) { Ok(i) => elem_pl(m, mem, pl, i as nat), Err(r) => Err(r) },
                    Err(r) => Err(r),
                }
            } else { Err(Er::Unsup) },
            Err(r) => Err(r),
        },
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => match pl_len(m, pl) {
            Ok(n) => if n < min_length || (from_end && !(1 <= offset <= n)) { Err(Er::Ub(Uk::Index)) } else {
                elem_pl(m, mem, pl, if from_end { (n - offset) as nat } else { offset as nat })
            },
            Err(r) => Err(r),
        },
        // of a slice only: an array's subslice has a type the projection does not name
        ProjectionElem::Subslice { from, to, from_end } => match (pl.meta, elem(m, pl.ty)) {
            (Some(d), Some((_, z))) => {
                let hi = if from_end { d.addr - to } else { to as int };
                if from <= hi <= d.addr {
                    match shift(mem, pl.p, (from as nat * z) as int) { Ok(p) => Ok(Pl { p, meta: Some(word((hi - from) as nat)), ..pl }), Err(r) => Err(r) }
                } else { Err(Er::Ub(Uk::Index)) }
            },
            _ => Err(Er::Unsup),
        },
        ProjectionElem::Downcast(k) => {
            let q = Pl { var: Some(k as nat), ..pl };
            if !is_enum(m, pl.ty) || pl.var is Some { Err(Er::Unsup) } else if e.strict {
                match pl_active(m, e, mem, pl) { Ok(j) => if j == k { Ok(q) } else { Err(Er::Ub(Uk::Inactive)) }, Err(r) => Err(r) }
            } else { Ok(q) }
        },
        ProjectionElem::OpaqueCast(_) | ProjectionElem::Unknown(_) => Err(Er::Unsup),
    }
}

/// The first `n` projections of `ps` from `base`.
pub open spec fn projs(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, base: Pl, ps: Seq<ProjectionElem>, n: nat) -> Result<Pl, Er>
    decreases n,
{
    if n == 0 { Ok(base) } else if n > ps.len() { Err(Er::Unsup) } else {
        match projs(m, e, b, mem, fr, base, ps, (n - 1) as nat) {
            Ok(pl) => match proj(m, e, b, mem, fr, pl, ps[n - 1]) {
                Ok(q) => if e.strict && !gd_ok(m, mem, q.p) { Err(Er::Ub(Uk::Inactive)) } else { Ok(q) },
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        }
    }
}

/// The place `p` names. It does not end in a `Downcast`: a variant has no type of its own.
pub open spec fn place(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, p: Place) -> Result<Pl, Er> {
    match loc_pl(b, mem, fr, p.local as nat) {
        Ok(base) => match projs(m, e, b, mem, fr, base, p.projection@, p.projection@.len()) {
            Ok(pl) => if pl.var is None { Ok(pl) } else { Err(Er::Unsup) },
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

// ------------------------------------------------------------------ operands

pub open spec fn const_ev(m: MirCrate, e: EEnv, c: ConstOperand) -> Result<EV, Er> {
    let t = c.const_.ty;
    match c.const_.kind {
        ConstantKind::Allocated(a) => match alloc_bytes(m, e, a) {
            Ok(bs) => match tnorm(m, t, bs) { Ok(x) => Ok(EV { ty: t, bs: x }), Err(r) => Err(r) },
            Err(r) => Err(r),
        },
        ConstantKind::ZeroSized => if szal(m, t) matches Some((n, _)) && n == 0 { Ok(EV { ty: t, bs: seq![] }) } else { Err(Er::Unsup) },
        _ => Err(Er::Unsup),
    }
}

/// `bool`'s row in `tys`.
pub open spec fn bool_ty(m: MirCrate) -> Option<Ty> { match find(m.tys@, |r: TyRow| r.kind == TyKind::RigidTy(RigidTy::Bool)) { Some(k) => Some(m.tys@[k as int].id), None => None } }

/// `RuntimeChecks::UbChecks`.
pub open spec fn ub_checks(j: Json) -> bool { j matches Json::Str(s) && s@ == b"UbChecks"@ }

/// `Copy` and `Move` both read the place; a moved-from place keeps its bytes. `RuntimeChecks(UbChecks)` is false: the
/// shipped build has no debug assertions.
pub open spec fn oper(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, x: Operand) -> Result<EV, Er> {
    match x {
        Operand::Copy(p) => match place(m, e, b, mem, fr, p) { Ok(pl) => get(m, e, mem, pl), Err(r) => Err(r) },
        Operand::Move(p) => match place(m, e, b, mem, fr, p) { Ok(pl) => get(m, e, mem, pl), Err(r) => Err(r) },
        Operand::Constant(c) => const_ev(m, e, c),
        Operand::RuntimeChecks(j) => match bool_ty(m) { Some(t) => if ub_checks(j) { Ok(EV { ty: t, bs: enc(0, 1, None) }) } else { Err(Er::Unsup) }, None => Err(Er::Unsup) },
        _ => Err(Er::Unsup),
    }
}

/// The first `n` operands, left to right.
pub open spec fn opers(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, xs: Seq<Operand>, n: nat) -> Result<Seq<EV>, Er>
    decreases n,
{
    if n == 0 { Ok(seq![]) } else if n > xs.len() { Err(Er::Unsup) } else {
        match opers(m, e, b, mem, fr, xs, (n - 1) as nat) {
            Ok(vs) => match oper(m, e, b, mem, fr, xs[n - 1]) { Ok(v) => Ok(vs.push(v)), Err(r) => Err(r) },
            Err(r) => Err(r),
        }
    }
}

// ------------------------------------------------------------------ operators

pub open spec fn enc_int(it: CTy, v: u128) -> Seq<AB> { enc(v as nat, pbytes(it), None) }

/// An integer result, for a place of that integer type.
pub open spec fn int_res(m: MirCrate, dt: Ty, it: CTy, v: u128) -> Result<Seq<AB>, Er> { if prim(m, dt) == Some(it) { Ok(enc_int(it, v)) } else { Err(Er::Unsup) } }

/// A value for a place of type `dt`. In a body that rustc typed the two types are one; any other has no semantics.
pub open spec fn same(x: Result<EV, Er>, dt: Ty) -> Result<Seq<AB>, Er> { match x { Ok(v) => if v.ty == dt { Ok(v.bs) } else { Err(Er::Unsup) }, Err(r) => Err(r) } }

/// `BinOp::Offset`: `p + i * size_of::<T>()`, in bounds of `p`'s object.
pub open spec fn bin_offset(m: MirCrate, mem: Mem, x: EV, y: EV) -> Result<Seq<AB>, Er> {
    match (rigid(m, x.ty), pointee(m, x.ty), prim(m, y.ty), dec_pv(x.bs), int_val(y.bs)) {
        (Some(RigidTy::RawPtr(_, _)), Some(q), Some(it), Some(p), Ok(i)) => match szal(m, q) {
            Some((z, _)) => {
                let d = ival(it, i) * z;
                if !(it is Usize || it is Isize) { Err(Er::Unsup) } else if !in_range(CTy::Isize, d) { Err(Er::Ub(Uk::Arith)) } else {
                    match shift(mem, p, d) { Ok(r) => Ok(enc_pv(r)), Err(r) => Err(r) }
                }
            },
            None => Err(Er::Unsup),
        },
        _ => Err(Er::Unsup),
    }
}

/// `BinOp::Cmp`: `Ordering`'s discriminant, one signed byte.
pub open spec fn cmp_byte(x: int, y: int) -> u128 { if x < y { 0xff } else if x == y { 0 } else { 1 } }

pub open spec fn rbin(m: MirCrate, mem: Mem, op: BinOp, x: EV, y: EV, dt: Ty) -> Result<Seq<AB>, Er> {
    if op is Offset { if x.ty == dt { bin_offset(m, mem, x, y) } else { Err(Er::Unsup) } } else {
        match (cmp_prim(m, x.ty), cmp_prim(m, y.ty), int_val(x.bs), int_val(y.bs)) {
            (Some(it), Some(rt), Ok(a), Ok(c)) => match core_bin(op) {
                Some(cop) => {
                    let rel = cop is Eq || cop is Lt || cop is Le || cop is Ne || cop is Ge || cop is Gt;
                    if !rel && (prim(m, x.ty) is None || prim(m, y.ty) is None) { Err(Er::Unsup) }
                    else if !bin_ok(op, it, rt, a, c) { Err(Er::Ub(Uk::Arith)) }
                    else { int_res(m, dt, if rel { CTy::Bool } else { it }, binop(cop, it, a, c)) }
                },
                None => if op is Cmp { Ok(enc(cmp_byte(ival(it, a), ival(it, c)) as nat, 1, None)) } else { Err(Er::Unsup) },
            },
            (Some(_), Some(_), Err(r), _) => Err(r),
            (Some(_), Some(_), _, Err(r)) => Err(r),
            _ => Err(Er::Unsup),
        }
    }
}

/// `CheckedBinaryOp`: the wrapped result and whether the exact one differs, a pair laid out as the destination's type.
pub open spec fn rchecked(m: MirCrate, op: BinOp, x: EV, y: EV, dt: Ty) -> Result<Seq<AB>, Er> {
    match (prim(m, x.ty), int_val(x.bs), int_val(y.bs), szal(m, dt), layout(m, dt)) {
        (Some(it), Ok(a), Ok(c), Some((n, _)), Some(l)) => {
            let (u, w) = (ival(it, a), ival(it, c));
            let r: Option<(COp, int)> = match op {
                BinOp::Add => Some((COp::Add, u + w)),
                BinOp::Sub => Some((COp::Sub, u - w)),
                BinOp::Mul => Some((COp::Mul, u * w)),
                _ => None,
            };
            match (r, offs_of(l.fields)) {
                (Some((cop, exact)), Some(os)) => if os.len() == 2 && pair_of(m, dt, x.ty) {
                    build(os, seq![EV { ty: x.ty, bs: enc_int(it, binop(cop, it, a, c)) },
                        EV { ty: x.ty, bs: enc(if in_range(it, exact) { 0 } else { 1 }, 1, None) }], n, 2)
                } else { Err(Er::Unsup) },
                _ => Err(Er::Unsup),
            }
        },
        (_, Err(r), _, _, _) => Err(r),
        (_, _, Err(r), _, _) => Err(r),
        _ => Err(Er::Unsup),
    }
}

/// `dt` is `(t, bool)`, and the dump has a layout of its `bool`.
pub open spec fn pair_of(m: MirCrate, dt: Ty, t: Ty) -> bool {
    rigid(m, dt) matches Some(RigidTy::Tuple(ts)) && ts@.len() == 2 && ts@[0] == t && prim(m, ts@[1]) == Some(CTy::Bool) && szal(m, ts@[1]) is Some
}

/// A slice or `str`: its metadata is a length.
pub open spec fn has_len(m: MirCrate, t: Ty) -> bool { rigid(m, t) is Some && (rigid(m, t)->Some_0 is Slice || rigid(m, t)->Some_0 is Str) }

pub open spec fn runary(m: MirCrate, op: UnOp, x: EV, dt: Ty) -> Result<Seq<AB>, Er> {
    match op {
        UnOp::Not => match (prim(m, x.ty), int_val(x.bs)) {
            (Some(it), Ok(a)) => int_res(m, dt, it, unop(CUn::Not, it, a)),
            (Some(_), Err(r)) => Err(r),
            _ => Err(Er::Unsup),
        },
        UnOp::Neg => match (prim(m, x.ty), int_val(x.bs)) {
            (Some(it), Ok(a)) => if signed(it) { int_res(m, dt, it, unop(CUn::Neg, it, a)) } else { Err(Er::Unsup) },
            (Some(_), Err(r)) => Err(r),
            _ => Err(Er::Unsup),
        },
        // the metadata: a length, a vtable, or `()` of a thin pointer
        UnOp::PtrMetadata => if pointee(m, x.ty) is None { Err(Er::Unsup) } else if has_len(m, pointee(m, x.ty)->Some_0) && !(x.bs.len() == 16 && prim(m, dt) == Some(CTy::Usize)) { Err(Er::Unsup) }
            else if x.bs.len() == 16 { Ok(part(x.bs, 8, 8)) }
            else if x.bs.len() == 8 { Ok(seq![]) } else { Err(Er::Unsup) },
        UnOp::Unknown(_) => Err(Er::Unsup),
    }
}

// ------------------------------------------------------------------ casts

/// The vtable of `c` for the trait object type `d`: the `VTable` row of the two types (tools/ct-driver writes one for each
/// pair a body unsizes, under `CT_LAYOUTS=all`), followed by its memory.
pub open spec fn vtable_for(m: MirCrate, c: Ty, d: Ty) -> Option<nat> {
    find(m.allocs@, |r: AllocRow| r.alloc matches GlobalAlloc::VTable(t, u) && t == Json::Num(false, c as u128) && u == Json::Num(false, d as u128))
}

/// The metadata an unsizing from pointee `p` to `q` adds.
pub open spec fn unsize_meta(m: MirCrate, e: EEnv, p: Ty, q: Ty) -> Result<PV, Er> {
    match rigid(m, q) {
        Some(RigidTy::Slice(_)) => match arr_len(m, p) { Some(n) => if elem(m, p) == elem(m, q) { Ok(word(n)) } else { Err(Er::Unsup) }, None => Err(Er::Unsup) },
        Some(RigidTy::Dynamic(_, _)) => match vtable_for(m, p, q) {
            Some(k) => match alloc_pv(m, e, m.allocs@[k as int].id) { Some(v) => Ok(v), None => Err(Er::Unsup) },
            None => Err(Er::Unsup),
        },
        _ => Err(Er::Unsup),
    }
}

/// The pointee of the one pointer in a smart pointer type: through structs, the field that is not zero-sized
/// (`CoerceUnsized`).
pub open spec fn inner_ptr(m: MirCrate, t: Ty, fuel: nat) -> Option<Ty>
    decreases fuel,
{
    if fuel == 0 { None } else {
        match rigid(m, t) {
            Some(RigidTy::Pat(b, _)) => inner_ptr(m, b, (fuel - 1) as nat),
            Some(RigidTy::Adt(_, _)) => match adt_row(m, t) {
                Some(a) => if a.kind is Struct && a.variants@.len() == 1 {
                    match find(a.variants@[0].fields@, |f: Ty| !(szal(m, f) matches Some((n, _)) && n == 0)) {
                        Some(k) => inner_ptr(m, a.variants@[0].fields@[k as int], (fuel - 1) as nat),
                        None => None,
                    }
                } else { None },
                None => None,
            },
            _ => pointee(m, t),
        }
    }
}

/// The instance an item or closure becomes as a fn pointer: the `calls` row of its type (tools/ct-driver adds one for
/// each reified type under `CT_LAYOUTS=all`).
pub open spec fn reified(m: MirCrate, t: Ty) -> Option<InstanceDef> {
    match find(m.calls@, |r: Call| r.fn_ty == t) { Some(k) => m.calls@[k as int].resolved, None => None }
}

pub open spec fn rcast(m: MirCrate, e: EEnv, ck: CastKind, x: EV, to: Ty) -> Result<Seq<AB>, Er> {
    match ck {
        CastKind::IntToInt => match (prim(m, x.ty), prim(m, to), int_val(x.bs)) {
            (Some(f), Some(t), Ok(a)) => Ok(enc_int(t, cast(f, t, a))),
            (Some(_), Some(_), Err(r)) => Err(r),
            _ => Err(Er::Unsup),
        },
        // drops the metadata, or keeps the pointer whole
        CastKind::PtrToPtr => match (pointee(m, x.ty), pointee(m, to), wide(m, to)) {
            (Some(_), Some(_), Some(w)) => if x.bs.len() == 16 && !w { Ok(part(x.bs, 0, 8)) }
                else if x.bs.len() == (if w { 16nat } else { 8 }) { Ok(x.bs) } else { Err(Er::Unsup) },
            _ => Err(Er::Unsup),
        },
        CastKind::FnPtrToPtr => if x.bs.len() == 8 { Ok(x.bs) } else { Err(Er::Unsup) },
        // the address; the provenance is lost
        CastKind::PointerExposeAddress => match (dec_pv(x.bs), prim(m, to)) {
            (Some(p), Some(t)) => Ok(enc_int(t, cast(CTy::Usize, t, p.addr as u128))),
            _ => Err(Er::Unsup),
        },
        // what it may access is any object whose address was exposed: not modelled
        CastKind::PointerWithExposedProvenance => Err(Er::Unsup),
        // the bytes at the new type; an int made of a pointer loses its provenance (`norm`)
        CastKind::Transmute => tnorm(m, to, x.bs),
        CastKind::Subtype => Ok(x.bs),
        CastKind::PointerCoercion(pc) => match pc {
            PointerCoercion::MutToConstPointer | PointerCoercion::ArrayToPointer | PointerCoercion::UnsafeFnPointer => Ok(x.bs),
            PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_) => match reified(m, x.ty) {
                Some(i) => Ok(enc_pv(PV { addr: (e.func)(i), prov: Some(Prov::Fun(i)) })),
                None => Err(Er::Unsup),
            },
            PointerCoercion::Unsize => match (inner_ptr(m, x.ty, tfuel(m)), inner_ptr(m, to, tfuel(m)), szal(m, to)) {
                (Some(p), Some(q), Some((n, _))) => if x.bs.len() == 8 && n == 16 {
                    match unsize_meta(m, e, p, q) { Ok(d) => Ok(x.bs + enc_pv(d)), Err(r) => Err(r) }
                } else { Err(Er::Unsup) },
                _ => Err(Er::Unsup),
            },
            PointerCoercion::Unknown(_) => Err(Er::Unsup),
        },
        _ => Err(Er::Unsup),
    }
}

// ------------------------------------------------------------------ rvalues

/// `vs` have the types of the fields of variant `k` of `t`.
pub open spec fn typed(m: MirCrate, t: Ty, k: nat, vs: Seq<EV>) -> bool {
    fld_tys(m, t, k) matches Some(ts) && ts.len() == vs.len() && forall|i: int| 0 <= i < vs.len() ==> (#[trigger] vs[i]).ty == ts[i]
}

/// `dt` is a type of `ak`'s kind; a union's one field is named (`act`).
pub open spec fn agg_of(m: MirCrate, ak: AggregateKind, dt: Ty) -> bool {
    match rigid(m, dt) {
        Some(RigidTy::Tuple(_)) => ak is Tuple,
        Some(RigidTy::Closure(_, _)) => ak is Closure,
        Some(RigidTy::Adt(_, _)) => ak is Adt && !is_union(m, dt),
        _ => false,
    }
}

/// `Aggregate` at the destination's type `dt`.
pub open spec fn ragg(m: MirCrate, ak: AggregateKind, vs: Seq<EV>, dt: Ty) -> Result<Seq<AB>, Er> {
    match (szal(m, dt), layout(m, dt)) {
        (Some((n, _)), Some(l)) => match ak {
            AggregateKind::Array(_) => match elem(m, dt) {
                Some((x, z)) => if arr_len(m, dt) == Some(vs.len()) && (forall|i: int| 0 <= i < vs.len() ==> (#[trigger] vs[i]).ty == x) { build_arr(z, vs, n, vs.len()) } else { Err(Er::Unsup) },
                None => Err(Er::Unsup),
            },
            AggregateKind::Tuple | AggregateKind::Closure(_, _) => match offs_of(l.fields) {
                Some(os) => if os.len() == vs.len() && typed(m, dt, 0, vs) && agg_of(m, ak, dt) { build(os, vs, n, vs.len()) } else { Err(Er::Unsup) },
                None => Err(Er::Unsup),
            },
            AggregateKind::Adt(_, k, _, _, act) => match act {
                Some(i) => if vs.len() == 1 && vs[0].bs.len() <= n && (fld_tys(m, dt, 0) matches Some(ts) && i < ts.len() && ts[i as int] == vs[0].ty) { Ok(over(blank(n), 0, vs[0].bs)) } else { Err(Er::Unsup) },
                None => match var_offs(l, k as nat) {
                    Some(os) => if os.len() == vs.len() && typed(m, dt, k as nat, vs) && agg_of(m, ak, dt) {
                        match build(os, vs, n, vs.len()) { Ok(x) => set_tag(m, dt, k as nat, x), Err(r) => Err(r) }
                    } else { Err(Er::Unsup) },
                    None => if absent(l, k as nat) { Err(Er::Ub(Uk::Invalid)) } else { Err(Er::Unsup) },
                },
            },
            AggregateKind::RawPtr(_, _) => if vs.len() == 2 && vs[0].bs.len() == 8 && 8 + vs[1].bs.len() == n { Ok(vs[0].bs + vs[1].bs) } else { Err(Er::Unsup) },
            _ => Err(Er::Unsup),
        },
        _ => Err(Er::Unsup),
    }
}

/// The first `k` elements of an array at stride `z`.
pub open spec fn build_arr(z: nat, vs: Seq<EV>, n: nat, k: nat) -> Result<Seq<AB>, Er>
    decreases k,
{
    if k == 0 { Ok(blank(n)) } else if k > vs.len() { Err(Er::Unsup) } else {
        match build_arr(z, vs, n, (k - 1) as nat) {
            Ok(acc) => if vs[k - 1].bs.len() == z && k * z <= n { Ok(over(acc, ((k - 1) * z) as nat, vs[k - 1].bs)) } else { Err(Er::Unsup) },
            Err(r) => Err(r),
        }
    }
}

/// The tag `y` is a number without provenance, or, where the layout says it is a pointer (`ptr`), one whole pointer. Of another tag nothing can be said: its number depends on where an
/// object lies, and the value is no valid one of the enum.
pub open spec fn clean(y: Seq<AB>, ptr: bool) -> bool { (forall|i: int| 0 <= i < y.len() ==> ((#[trigger] y[i]) matches AB::By(_, p) ==> p is None)) || (ptr && prov_of(y) is Some) }

pub open spec fn ptr_tag(l: LayoutShape) -> bool { l.variants matches VariantsShape::Multiple { tag: Scalar::Initialized { value: Primitive::Pointer(_), .. }, .. } }

/// The tag of the value at `pl` is `clean`.
#[verifier::opaque]
pub open spec fn clean_at(m: MirCrate, e: EEnv, mem: Mem, pl: Pl) -> bool {
    match (szal(m, pl.ty), layout(m, pl.ty)) {
        (Some((n, al)), Some(l)) => match (load(e.strict, mem, pl.p, n, al), tag_at(l)) { (Ok(bs), Some((off, k, _))) => clean(part(bs, off, k), ptr_tag(l)), _ => true },
        _ => true,
    }
}

/// `Discriminant`, at the destination's integer type; 0 for a type without variants.
pub open spec fn rdiscr(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, dt: Ty) -> Result<Seq<AB>, Er> {
    match (prim(m, dt), adt_row(m, pl.ty)) {
        (Some(it), Some(row)) => if !(rigid(m, pl.ty) is Some && rigid(m, pl.ty)->Some_0 is Adt) { Err(Er::Unsup) } else if row.kind is Enum {
            match pl_active(m, e, mem, pl) {
                Ok(k) => if !clean_at(m, e, mem, pl) { Err(Er::Ub(Uk::Invalid)) } else if k < row.variants@.len() && row.variants@[k as int].discr is Some && dec(enc_int(it, row.variants@[k as int].discr->Some_0)) == Some(row.variants@[k as int].discr->Some_0 as nat) { Ok(enc_int(it, row.variants@[k as int].discr->Some_0)) } else { Err(Er::Unsup) },
                Err(r) => Err(r),
            }
        } else { Ok(enc(0, pbytes(it), None)) },
        _ => Err(Er::Unsup),
    }
}

/// The pointer to `pl`, at type `dt`. A reference must point to live memory of its pointee's size, aligned; one made by `Shared` to
/// memory without `UnsafeCell` freezes it from now on (`since`).
pub open spec fn rref(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, shared: bool, dt: Ty) -> Result<Seq<AB>, Er> {
    let p = match pl.p.prov {
        Some(Prov::Obj { id, since: None, .. }) => if shared && frozen(m, pl.ty, tfuel(m)) { PV { addr: pl.p.addr, prov: Some(Prov::Obj { id, since: Some(mem.log.len()), gd: seq![] }) } } else { pl.p },
        _ => pl.p,
    };
    let out = match pl.meta { Some(d) => enc_pv(p) + enc_pv(d), None => enc_pv(p) };
    if !(rigid(m, dt) matches Some(RigidTy::Ref(_, q, mu)) && q == pl.ty && (if shared { mu is Not } else { mu is Mut })) { Err(Er::Unsup) }
    else if e.strict && !gd_ok(m, mem, pl.p) { Err(Er::Ub(Uk::Inactive)) }
    else { match dsz(m, mem, pl.ty, pl.meta, tfuel(m)) {
        Ok((n, al)) => if pl.p.addr == 0 { Err(Er::Ub(Uk::Invalid)) } else {
            match load(e.strict, mem, pl.p, n, al) { Ok(_) => Ok(out), Err(r) => Err(r) }
        },
        Err(r) => Err(r),
    } }
}

/// The bytes of an rvalue assigned to a place of type `dt`.
pub open spec fn rval(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty) -> Result<Seq<AB>, Er> {
    match rv {
        Rvalue::Use(Operand::RuntimeChecks(j), _) => if j matches Json::Str(s) && s@ == b"UbChecks"@ { Ok(enc(0, 1, None)) } else { Err(Er::Unsup) },
        Rvalue::Use(x, _) => same(oper(m, e, b, mem, fr, x), dt),
        Rvalue::BinaryOp(op, x, y) => match (oper(m, e, b, mem, fr, x), oper(m, e, b, mem, fr, y)) {
            (Ok(u), Ok(w)) => rbin(m, mem, op, u, w, dt),
            (Err(r), _) => Err(r),
            (_, Err(r)) => Err(r),
        },
        Rvalue::CheckedBinaryOp(op, x, y) => match (oper(m, e, b, mem, fr, x), oper(m, e, b, mem, fr, y)) {
            (Ok(u), Ok(w)) => rchecked(m, op, u, w, dt),
            (Err(r), _) => Err(r),
            (_, Err(r)) => Err(r),
        },
        Rvalue::UnaryOp(op, x) => match oper(m, e, b, mem, fr, x) {
            Ok(v) => if e.strict && op is PtrMetadata && (split_ptr(v.bs) matches Ok((p, _)) && !gd_ok(m, mem, p)) { Err(Er::Ub(Uk::Inactive)) } else { runary(m, op, v, dt) },
            Err(r) => Err(r),
        },
        Rvalue::Cast(ck, x, to) => if to != dt { Err(Er::Unsup) } else { match oper(m, e, b, mem, fr, x) { Ok(v) => rcast(m, e, ck, v, to), Err(r) => Err(r) } },
        Rvalue::Aggregate(ak, ops) => match opers(m, e, b, mem, fr, ops@, ops@.len()) { Ok(vs) => ragg(m, ak, vs, dt), Err(r) => Err(r) },
        Rvalue::Repeat(x, k) => match (oper(m, e, b, mem, fr, x), arr_len(m, dt), elem(m, dt), szal(m, dt)) {
            (Ok(v), Some(c), Some((x, z)), Some((n, _))) => if v.ty == x && v.bs.len() == z && n == c * z && const_usize(m, k.id) == Some(c as u64) && c <= crate::sem::USZ {
                Ok(Seq::new(n, |i: int| v.bs[i % z as int]))
            } else { Err(Er::Unsup) },
            (Err(r), _, _, _) => Err(r),
            _ => Err(Er::Unsup),
        },
        Rvalue::Ref(_, bk, p) => match place(m, e, b, mem, fr, p) {
            Ok(pl) => match bk { BorrowKind::Shared => rref(m, e, mem, pl, true, dt), BorrowKind::Mut { .. } => rref(m, e, mem, pl, false, dt), _ => Err(Er::Unsup) },
            Err(r) => Err(r),
        },
        Rvalue::Reborrow(_, _, p) => match place(m, e, b, mem, fr, p) { Ok(pl) => rref(m, e, mem, pl, false, dt), Err(r) => Err(r) },
        // no access and no claim on the memory: only the pointer
        Rvalue::AddressOf(_, p) => match place(m, e, b, mem, fr, p) {
            Ok(pl) => if pointee(m, dt) == Some(pl.ty) { Ok(match pl.meta { Some(d) => enc_pv(pl.p) + enc_pv(d), None => enc_pv(pl.p) }) } else { Err(Er::Unsup) },
            Err(r) => Err(r),
        },
        Rvalue::Len(p) => match place(m, e, b, mem, fr, p) {
            Ok(pl) => match pl_len(m, pl) { Ok(n) => int_res(m, dt, CTy::Usize, n as u128), Err(r) => Err(r) },
            Err(r) => Err(r),
        },
        Rvalue::Discriminant(p) => match place(m, e, b, mem, fr, p) { Ok(pl) => rdiscr(m, e, mem, pl, dt), Err(r) => Err(r) },
        Rvalue::CopyForDeref(p) => match place(m, e, b, mem, fr, p) {
            Ok(pl) => same(get(m, e, mem, pl), dt),
            Err(r) => Err(r),
        },
        Rvalue::ThreadLocalRef(_) | Rvalue::Unknown(_) => Err(Er::Unsup),
    }
}

} // verus!
