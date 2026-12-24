//! Types and layouts for `sem_eff`: sizes, field offsets, enum tags, and which byte strings are values of a type
//! (`norm`). Everything comes from the dump's `layouts` rows (`CT_LAYOUTS=all` in tools/ct-driver: a row for each local's
//! type and for what it holds); a type without a row is `Unsup`.
#[allow(unused_imports)]
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::json::obj_get_spec;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, int_of, offs_of, tag_bytes, tag_variant, tfuel, layout, rigid};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::bits;
#[allow(unused_imports)]
use ctcore::syntax::IntTy as CTy;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ sizes

pub open spec fn jget(j: Json, k: Seq<u8>) -> Option<Json> { match j { Json::Obj(f) => obj_get_spec(f@, k), _ => None } }

/// `str`, a slice, a trait object, or a struct whose last field is one (`ValueAbi::Aggregate { sized: false }`).
pub open spec fn unsz_lay(l: LayoutShape) -> bool {
    match jget(l.abi, b"Aggregate"@) { Some(a) => jget(a, b"sized"@) == Some(Json::Bool(false)), None => false }
}

/// Size and alignment, in bytes, of a sized type with a row.
pub open spec fn szal(m: MirCrate, t: Ty) -> Option<(nat, nat)> {
    match layout(m, t) {
        Some(l) => if unsz_lay(l) || l.size.num_bits % 8 != 0 || l.abi_align == 0 { None } else { Some((l.size.num_bits as nat / 8, l.abi_align as nat)) },
        None => None,
    }
}

/// The alignment of any type with a row but a trait object (whose own is in its vtable).
pub open spec fn al_of(m: MirCrate, t: Ty) -> Option<nat> {
    match (layout(m, t), rigid(m, t)) {
        (Some(l), Some(r)) => if l.abi_align == 0 || r is Dynamic { None } else { Some(l.abi_align as nat) },
        _ => None,
    }
}

/// The pointee of a reference or raw pointer.
pub open spec fn pointee(m: MirCrate, t: Ty) -> Option<Ty> {
    match rigid(m, t) { Some(RigidTy::Ref(_, p, _)) => Some(p), Some(RigidTy::RawPtr(p, _)) => Some(p), _ => None }
}

/// Whether a pointer type is two words (`Some(true)`) or one.
pub open spec fn wide(m: MirCrate, t: Ty) -> Option<bool> {
    match szal(m, t) { Some((n, _)) => if n == 8 { Some(false) } else if n == 16 { Some(true) } else { None }, None => None }
}

/// The element type and stride, in bytes, of an array or slice.
pub open spec fn elem(m: MirCrate, t: Ty) -> Option<(Ty, nat)> {
    match (rigid(m, t), stride(m, t)) {
        (Some(RigidTy::Array(e, _)), Some(z)) => Some((e, z)),
        (Some(RigidTy::Slice(e)), Some(z)) => Some((e, z)),
        _ => None,
    }
}

/// The stride, in bytes, of an array, a slice or `str`.
pub open spec fn stride(m: MirCrate, t: Ty) -> Option<nat> {
    match (rigid(m, t), layout(m, t)) {
        (Some(r), Some(l)) => match l.fields {
            FieldsShape::Array { stride, .. } => if stride.num_bits % 8 == 0 && (r is Array || r is Slice || r is Str) { Some(stride.num_bits as nat / 8) } else { None },
            _ => None,
        },
        _ => None,
    }
}

/// The length of an array type.
pub open spec fn arr_len(m: MirCrate, t: Ty) -> Option<nat> {
    match (rigid(m, t), layout(m, t)) {
        (Some(RigidTy::Array(_, _)), Some(l)) => match l.fields { FieldsShape::Array { count, .. } => Some(count as nat), _ => None },
        _ => None,
    }
}

// ------------------------------------------------------------------ scalars

/// The integer view of a scalar: `char` as its 32 bits.
pub open spec fn prim(m: MirCrate, t: Ty) -> Option<CTy> {
    match rigid(m, t) { Some(RigidTy::Char) => Some(CTy::U32), Some(r) => int_of(r), None => None }
}

/// As `prim`, and a thin raw pointer or fn pointer as its address: what comparisons take.
pub open spec fn cmp_prim(m: MirCrate, t: Ty) -> Option<CTy> {
    match prim(m, t) {
        Some(it) => Some(it),
        None => match rigid(m, t) {
            Some(RigidTy::RawPtr(_, _)) => if wide(m, t) == Some(false) { Some(CTy::Usize) } else { None },
            Some(RigidTy::FnPtr(_)) => Some(CTy::Usize),
            _ => None,
        },
    }
}

/// Bytes an integer view occupies.
pub open spec fn pbytes(it: CTy) -> nat { if it is Bool { 1 } else { bits(it) / 8 } }

/// `v` is a value of the scalar type `t`: a `bool` is 0 or 1, a `char` a Unicode scalar value (Reference, "char").
pub open spec fn prim_ok(m: MirCrate, t: Ty, v: nat) -> bool {
    match rigid(m, t) {
        Some(RigidTy::Bool) => v <= 1,
        Some(RigidTy::Char) => v < 0xd800 || 0xe000 <= v < 0x11_0000,
        _ => true,
    }
}

/// The integer in the bytes of a scalar.
pub open spec fn int_val(bs: Seq<AB>) -> Result<u128, Er> {
    match dec(bs) { Some(v) => if bs.len() <= 16 { Ok(v as u128) } else { Err(Er::Unsup) }, None => Err(Er::Ub(Uk::Invalid)) }
}

/// The valid range in a layout's first scalar (`Scalar::Initialized`'s `valid_range`; `Union` has none).
pub open spec fn scalar_range(l: LayoutShape) -> Result<Option<(u128, u128)>, Er> {
    let s = match jget(l.abi, b"Scalar"@) {
        Some(s) => Some(s),
        None => match jget(l.abi, b"ScalarPair"@) { Some(Json::Arr(v)) => if v@.len() == 2 { Some(v@[0]) } else { None }, _ => None },
    };
    match s {
        Some(s) => match jget(s, b"Initialized"@) {
            Some(i) => match jget(i, b"valid_range"@) {
                Some(r) => match (jget(r, b"start"@), jget(r, b"end"@)) {
                    (Some(Json::Num(false, a)), Some(Json::Num(false, z))) => Ok(Some((a, z))),
                    _ => Err(Er::Unsup),
                },
                None => Err(Er::Unsup),
            },
            None => if jget(s, b"Union"@) is Some { Ok(None) } else { Err(Er::Unsup) },
        },
        None => Err(Er::Unsup),
    }
}

/// `v` in the range `a..=z`, which wraps when `a > z` (rustc_abi `WrappingRange`).
pub open spec fn in_wrap(r: (u128, u128), v: nat) -> bool { if r.0 <= r.1 { r.0 <= v <= r.1 } else { r.0 <= v || v <= r.1 } }

// ------------------------------------------------------------------ fields and variants

pub open spec fn off_at(os: Seq<MachineSize>, i: nat) -> Option<nat> {
    if i < os.len() && os[i as int].num_bits % 8 == 0 { Some(os[i as int].num_bits as nat / 8) } else { None }
}

/// The type arguments of a closure's captures: its last generic argument, a tuple.
pub open spec fn upvars(m: MirCrate, g: GenericArgs) -> Option<Seq<Ty>> {
    if g.0@.len() == 0 { None } else {
        match g.0@.last() {
            GenericArgKind::Type(t) => match rigid(m, t) { Some(RigidTy::Tuple(ts)) => Some(ts@), _ => None },
            _ => None,
        }
    }
}

/// The field types of a tuple, a closure, or variant `k` of a struct or enum.
pub open spec fn fld_tys(m: MirCrate, t: Ty, k: nat) -> Option<Seq<Ty>> {
    match rigid(m, t) {
        Some(RigidTy::Tuple(ts)) => if k == 0 { Some(ts@) } else { None },
        Some(RigidTy::Closure(_, g)) => if k == 0 { upvars(m, g) } else { None },
        Some(RigidTy::Adt(_, _)) => match adt_row(m, t) {
            Some(a) => if k < a.variants@.len() { Some(a.variants@[k as int].fields@) } else { None },
            None => None,
        },
        _ => None,
    }
}

/// The field offsets of variant `k`; of a type without variants, `k` is 0.
pub open spec fn var_offs(l: LayoutShape, k: nat) -> Option<Seq<MachineSize>> {
    match l.variants {
        VariantsShape::Single { index } => if index == k { offs_of(l.fields) } else { None },
        VariantsShape::Multiple { variants, .. } => if k < variants@.len() { Some(variants@[k as int].offsets@) } else { None },
        _ => None,
    }
}

/// Where the tag is, its size, and its encoding.
pub open spec fn tag_at(l: LayoutShape) -> Option<(nat, nat, TagEncoding)> {
    match l.variants {
        VariantsShape::Multiple { tag, tag_encoding, tag_field, .. } => match (tag, offs_of(l.fields)) {
            (Scalar::Initialized { value, valid_range: _ }, Some(o)) => match (tag_bytes(value), off_at(o, tag_field as nat)) {
                (Some(n), Some(off)) => Some((off, n, tag_encoding)),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// The values the tag may have: `LayoutShape::variants`' own `valid_range`, which rustc gives LLVM as `!range` with every load of the tag. The bytes of an enum with another tag
/// are no value of it: the tag of a niche is one of the values that the field in the niche may have, or one that stands for another variant.
pub open spec fn tag_range(l: LayoutShape) -> (u128, u128) {
    match l.variants { VariantsShape::Multiple { tag: Scalar::Initialized { value: _, valid_range }, .. } => (valid_range.start, valid_range.end), _ => (0, u128::MAX) }
}

/// The variant the bytes of an enum hold (`Single`: its only inhabited one). A tag naming no variant, or outside its range, is invalid.
pub open spec fn active(m: MirCrate, t: Ty, bs: Seq<AB>) -> Result<nat, Er> {
    match (adt_row(m, t), layout(m, t)) {
        (Some(row), Some(l)) => match l.variants {
            VariantsShape::Single { index } => if index < row.variants@.len() { Ok(index as nat) } else { Err(Er::Ub(Uk::Invalid)) },
            VariantsShape::Multiple { .. } => match tag_at(l) {
                Some((off, n, enc)) => match dec(part(bs, off, n)) {
                    Some(v) => match tag_variant(row, enc, v, 8 * n) {
                        Some(k) => if k < row.variants@.len() && in_wrap(tag_range(l), v) { Ok(k) } else { Err(Er::Ub(Uk::Invalid)) },
                        None => Err(Er::Ub(Uk::Invalid)),
                    },
                    None => Err(Er::Ub(Uk::Invalid)),
                },
                None => Err(Er::Unsup),
            },
            VariantsShape::Empty => Err(Er::Ub(Uk::Invalid)),
            VariantsShape::Unknown(_) => Err(Er::Unsup),
        },
        _ => Err(Er::Unsup),
    }
}

/// The tag value that encodes variant `k`; `Ok(None)`: the variant is stored without one (a single variant, or the
/// untagged one of a niche).
pub open spec fn tag_of(m: MirCrate, t: Ty, k: nat) -> Result<Option<(nat, nat, nat)>, Er> {
    match (adt_row(m, t), layout(m, t)) {
        (Some(row), Some(l)) => match l.variants {
            VariantsShape::Single { index } => if index == k { Ok(None) } else { Err(Er::Ub(Uk::Invalid)) },
            VariantsShape::Multiple { .. } => match tag_at(l) {
                Some((off, n, TagEncoding::Direct)) => if k < row.variants@.len() && row.variants@[k as int].discr is Some {
                    Ok(Some((off, n, (row.variants@[k as int].discr->Some_0 as int % pow2(8 * n) as int) as nat)))
                } else { Err(Er::Unsup) },
                Some((off, n, TagEncoding::Niche { untagged_variant, niche_variants, niche_start })) =>
                    if k == untagged_variant { Ok(None) }
                    else if niche_variants.start <= k <= niche_variants.end {
                        Ok(Some((off, n, ((niche_start as int + k - niche_variants.start) % (pow2(8 * n) as int)) as nat)))
                    } else { Err(Er::Ub(Uk::Invalid)) },
                _ => Err(Er::Unsup),
            },
            VariantsShape::Empty => Err(Er::Ub(Uk::Invalid)),
            VariantsShape::Unknown(_) => Err(Er::Unsup),
        },
        _ => Err(Er::Unsup),
    }
}

/// `bs` with the tag of variant `k` written. Bytes that then do not hold `k` (a payload with a niche's value, a layout
/// that contradicts itself) are no value.
pub open spec fn set_tag(m: MirCrate, t: Ty, k: nat, bs: Seq<AB>) -> Result<Seq<AB>, Er> {
    let r = match tag_of(m, t, k) { Ok(Some((off, n, v))) => Ok(over(bs, off, enc(v, n, None))), Ok(None) => Ok(bs), Err(e) => Err(e) };
    match r { Ok(x) => if active(m, t, x) == Ok::<nat, Er>(k) { Ok(x) } else { Err(Er::Ub(Uk::Invalid)) }, Err(e) => Err(e) }
}

/// The object `p` points into is live, and the enums `p` was projected through still hold the variants they did.
pub open spec fn gd_ok(m: MirCrate, mem: Mem, p: PV) -> bool {
    match p.prov {
        Some(Prov::Obj { id, gd, .. }) => id < mem.objs.len() && mem.objs[id as int].live && forall|i: int| 0 <= i < gd.len() ==> gd1_ok(m, mem, id, #[trigger] gd[i]),
        _ => true,
    }
}

pub open spec fn gd1_ok(m: MirCrate, mem: Mem, id: nat, g: Gd) -> bool {
    id < mem.objs.len() && mem.objs[id as int].live && match szal(m, g.ty) {
        Some((n, _)) => active(m, g.ty, part(mem.objs[id as int].bytes, g.off, n)) == Ok::<nat, Er>(g.k),
        None => false,
    }
}

/// `p`, into variant `k` of the enum of type `t` that is at `p`.
pub open spec fn guard(mem: Mem, p: PV, t: Ty, k: nat) -> PV {
    match p.prov {
        Some(Prov::Obj { id, since, gd }) => if id < mem.objs.len() && mem.objs[id as int].addr <= p.addr {
            PV { addr: p.addr, prov: Some(Prov::Obj { id, since, gd: gd.push(Gd { off: (p.addr - mem.objs[id as int].addr) as nat, ty: t, k }) }) }
        } else { p },
        _ => p,
    }
}

// ------------------------------------------------------------------ values

/// The metadata of a pointer to `p` is a length, a `usize`, and no pointer (Reference, "Behavior considered undefined": slice and `str` metadata "must be a valid `usize`", and slice
/// metadata is among the "pure integer data"; that of `dyn Trait` is a pointer to a vtable).
pub open spec fn counts(m: MirCrate, p: Ty) -> bool { rigid(m, p) matches Some(r) && (r is Slice || r is Str) }

/// The metadata as a typed copy leaves it: a length has no provenance.
pub open spec fn md_of(m: MirCrate, p: Ty, d: PV) -> PV { if counts(m, p) { word(d.addr) } else { d } }

/// A pointer's bytes, one or two words: each initialised, with one provenance or none. A reference is non-null, aligned
/// for its pointee, and a slice's is no longer than `isize::MAX` bytes (Reference, "Behavior considered undefined").
pub open spec fn norm_ptr(m: MirCrate, t: Ty, bs: Seq<AB>) -> Result<Seq<AB>, Er> {
    match (wide(m, t), pointee(m, t), rigid(m, t)) {
        (Some(w), Some(p), Some(r)) => if bs.len() != (if w { 16nat } else { 8 }) { Err(Er::Unsup) } else {
            match (dec_pv(part(bs, 0, 8)), if w { dec_pv(part(bs, 8, 8)) } else { Some(word(0)) }) {
                (Some(a), Some(md)) => {
                    let out = if w { enc_pv(a) + enc_pv(md_of(m, p, md)) } else { enc_pv(a) };
                    if r is RawPtr { Ok(out) } else if a.addr == 0 { Err(Er::Ub(Uk::Invalid)) } else {
                        match (al_of(m, p), rigid(m, p)) {
                            (Some(al), _) => if a.addr % al != 0 { Err(Er::Ub(Uk::Invalid)) } else {
                                match stride(m, p) {
                                    Some(z) => if w && md.addr * z > 0x7fff_ffff_ffff_ffff { Err(Er::Ub(Uk::Invalid)) } else { Ok(out) },
                                    None => Ok(out),
                                }
                            },
                            (None, Some(RigidTy::Dynamic(_, _))) => Ok(out),
                            _ => Err(Er::Unsup),
                        }
                    }
                },
                _ => Err(Er::Ub(Uk::Invalid)),
            }
        },
        _ => Err(Er::Unsup),
    }
}

/// **The value of type `t` in `bs`**, as a typed copy leaves it: padding uninitialised, the bytes of integers without
/// provenance. `Uk::Invalid` when `bs` holds no value of `t`. A union keeps its bytes as they are.
pub open spec fn norm(m: MirCrate, t: Ty, bs: Seq<AB>, fuel: nat) -> Result<Seq<AB>, Er>
    decreases fuel, 0nat, 0nat,
{
    if fuel == 0 { Err(Er::Unsup) } else {
        let f = (fuel - 1) as nat;
        match (szal(m, t), rigid(m, t)) {
            (Some((n, _)), Some(r)) => if bs.len() != n { Err(Er::Unsup) } else {
                match prim(m, t) {
                    Some(it) => if n != pbytes(it) { Err(Er::Unsup) } else {
                        match dec(bs) { Some(v) => if prim_ok(m, t, v) { Ok(enc(v, n, None)) } else { Err(Er::Ub(Uk::Invalid)) }, None => Err(Er::Ub(Uk::Invalid)) }
                    },
                    None => match r {
                        RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) => norm_ptr(m, t, bs),
                        RigidTy::FnPtr(_) => match dec_pv(bs) {
                            Some(p) => if p.addr == 0 { Err(Er::Ub(Uk::Invalid)) } else { Ok(enc_pv(p)) },
                            None => Err(Er::Ub(Uk::Invalid)),
                        },
                        RigidTy::FnDef(_, _) => if n == 0 { Ok(bs) } else { Err(Er::Unsup) },
                        RigidTy::Never => Err(Er::Ub(Uk::Invalid)),
                        RigidTy::Pat(base, _) => match (norm(m, base, bs, f), scalar_range(layout(m, t)->Some_0)) {
                            (Ok(out), Ok(Some(rg))) => match dec(part(bs, 0, if n == 16 && rigid(m, base) is Some && rigid(m, base)->Some_0 is RawPtr { 8 } else { n })) {
                                Some(v) => if in_wrap(rg, v) { Ok(out) } else { Err(Er::Ub(Uk::Invalid)) },
                                None => Err(Er::Ub(Uk::Invalid)),
                            },
                            (Ok(out), Ok(None)) => Ok(out),
                            (Err(e), _) => Err(e),
                            (_, Err(e)) => Err(e),
                        },
                        RigidTy::Array(_, _) => match (elem(m, t), arr_len(m, t)) {
                            (Some((e, z)), Some(c)) => norm_elems(m, e, z, bs, f, c),
                            _ => Err(Er::Unsup),
                        },
                        RigidTy::Tuple(_) | RigidTy::Closure(_, _) => match (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) {
                            (Some(ts), Some(os)) => if ts.len() == os.len() { norm_flds(m, ts, os, bs, f, ts.len()) } else { Err(Er::Unsup) },
                            _ => Err(Er::Unsup),
                        },
                        RigidTy::Adt(_, _) => match adt_row(m, t) {
                            Some(row) => if row.kind is Union { Ok(bs) } else {
                                match active(m, t, bs) {
                                    Ok(k) => match (fld_tys(m, t, k), var_offs(layout(m, t)->Some_0, k)) {
                                        (Some(ts), Some(os)) => if ts.len() != os.len() { Err(Er::Unsup) } else {
                                            match norm_flds(m, ts, os, bs, f, ts.len()) { Ok(x) => set_tag(m, t, k, x), Err(e) => Err(e) }
                                        },
                                        _ => Err(Er::Unsup),
                                    },
                                    Err(e) => Err(e),
                                }
                            },
                            None => Err(Er::Unsup),
                        },
                        _ => Err(Er::Unsup),
                    },
                }
            },
            _ => Err(Er::Unsup),
        }
    }
}

/// The first `n` fields, on uninitialised bytes.
pub open spec fn norm_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, n: nat) -> Result<Seq<AB>, Er>
    decreases fuel, 1nat, n,
{
    if n == 0 { Ok(blank(bs.len())) } else if n > ts.len() { Err(Er::Unsup) } else {
        match (norm_flds(m, ts, os, bs, fuel, (n - 1) as nat), off_at(os, (n - 1) as nat), szal(m, ts[n - 1])) {
            (Ok(acc), Some(o), Some((z, _))) => if o + z > bs.len() { Err(Er::Unsup) } else {
                match norm(m, ts[n - 1], part(bs, o, z), fuel) { Ok(x) => Ok(over(acc, o, x)), Err(e) => Err(e) }
            },
            (Err(e), _, _) => Err(e),
            _ => Err(Er::Unsup),
        }
    }
}

/// The first `n` elements at stride `z`.
pub open spec fn norm_elems(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, n: nat) -> Result<Seq<AB>, Er>
    decreases fuel, 1nat, n,
{
    if n == 0 { Ok(blank(bs.len())) } else {
        match norm_elems(m, e, z, bs, fuel, (n - 1) as nat) {
            Ok(acc) => if n * z > bs.len() { Err(Er::Unsup) } else {
                match norm(m, e, part(bs, ((n - 1) * z) as nat, z), fuel) { Ok(x) => Ok(over(acc, ((n - 1) * z) as nat, x)), Err(e) => Err(e) }
            },
            Err(e) => Err(e),
        }
    }
}

/// `norm` at the bound on type nesting.
pub open spec fn tnorm(m: MirCrate, t: Ty, bs: Seq<AB>) -> Result<Seq<AB>, Er> { norm(m, t, bs, tfuel(m)) }

/// The bytes of fields `vs` at offsets `os`, on `n` uninitialised bytes.
pub open spec fn build(os: Seq<MachineSize>, vs: Seq<EV>, n: nat, k: nat) -> Result<Seq<AB>, Er>
    decreases k,
{
    if k == 0 { Ok(blank(n)) } else if k > vs.len() { Err(Er::Unsup) } else {
        match (build(os, vs, n, (k - 1) as nat), off_at(os, (k - 1) as nat)) {
            (Ok(acc), Some(o)) => if o + vs[k - 1].bs.len() <= n { Ok(over(acc, o, vs[k - 1].bs)) } else { Err(Er::Unsup) },
            (Err(e), _) => Err(e),
            _ => Err(Er::Unsup),
        }
    }
}

/// No `UnsafeCell` in the bytes of a `t` (a trait object may hold one): memory a shared reference to it freezes.
pub open spec fn frozen(m: MirCrate, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    if fuel == 0 { false } else {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(r) => match r {
                RigidTy::Dynamic(_, _) => false,
                RigidTy::Tuple(ts) => forall|k: int| 0 <= k < ts@.len() ==> frozen(m, #[trigger] ts@[k], f),
                RigidTy::Array(e, _) => frozen(m, e, f),
                RigidTy::Slice(e) => frozen(m, e, f),
                RigidTy::Closure(_, g) => match upvars(m, g) {
                    Some(ts) => forall|k: int| 0 <= k < ts.len() ==> frozen(m, #[trigger] ts[k], f),
                    None => false,
                },
                RigidTy::Adt(_, _) => match adt_row(m, t) {
                    Some(a) => a.name@ != b"std::cell::UnsafeCell"@ && forall|k: int, i: int|
                        0 <= k < a.variants@.len() && 0 <= i < a.variants@[k].fields@.len() ==> frozen(m, #[trigger] a.variants@[k].fields@[i], f),
                    None => false,
                },
                _ => true,
            },
            None => false,
        }
    }
}

} // verus!
