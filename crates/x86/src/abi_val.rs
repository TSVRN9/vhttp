//! The representation of `ctcore::sem::Val` values in bytes, for `abi::entry_rel`/`exit_rel` (docs/x86/design.md §7.2).
//! A value is read through `rd`, a byte reader at offsets: memory at an address, or the registers that hold it. Sizes,
//! offsets and tags come from the type and, for tuples and ADTs, from the dump's layout row (rustc_abi `LayoutData`); a
//! type without one is refused. Padding is unconstrained.
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{bits, Val};
#[cfg(verus_keep_ghost)]
use ctmir::json::Json;
#[cfg(verus_keep_ghost)]
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ---- the layout's `ValueAbi` (raw JSON in the dump) ----

pub open spec fn jget(j: Json, key: Seq<u8>) -> Option<Json> {
    match j {
        Json::Obj(v) => match find(v@, |e: (Vec<u8>, Json)| e.0@ == key) { Some(k) => Some(v@[k as int].1), None => None },
        _ => None,
    }
}

/// Bytes of an integer or pointer `Scalar` (rustc_abi `Primitive::size`); floats are refused.
pub open spec fn prim_size(s: Json) -> Option<nat> {
    let inner = match jget(s, b"Initialized"@) { Some(x) => Some(x), None => jget(s, b"Union"@) };
    match inner {
        Some(x) => match jget(x, b"value"@) {
            Some(v) => match jget(v, b"Int"@) {
                Some(i) => match jget(i, b"length"@) {
                    Some(Json::Str(l)) =>
                        if l@ == b"I8"@ { Some(1nat) } else if l@ == b"I16"@ { Some(2nat) } else if l@ == b"I32"@ { Some(4nat) }
                        else if l@ == b"I64"@ { Some(8nat) } else if l@ == b"I128"@ { Some(16nat) } else { None },
                    _ => None,
                },
                None => if jget(v, b"Pointer"@) is Some { Some(8nat) } else { None },
            },
            None => None,
        },
        None => None,
    }
}

// ---- size, alignment, pointer width ----

/// Whether a reference to `p` is wide (address and length). `None`: not supported (trait objects, unsized or unknown
/// ADTs).
pub open spec fn fat(m: MirCrate, p: Ty) -> Option<bool> {
    let p = strip_pat(m, p);
    match rigid(m, p) {
        Some(r) => match r {
            RigidTy::Slice(_) | RigidTy::Str => Some(true),
            RigidTy::Bool | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Array(_, _) | RigidTy::Ref(_, _, _) => Some(false),
            RigidTy::Tuple(ts) if ts@.len() == 0 => Some(false),
            RigidTy::Tuple(_) | RigidTy::Adt(_, _) => match layout(m, p) {
                Some(l) => if jget(l.abi, b"Aggregate"@) matches Some(a) && jget(a, b"sized"@) == Some(Json::Bool(false)) {
                    None
                } else {
                    Some(false)
                },
                None => None,
            },
            _ => None,
        },
        None => None,
    }
}

/// `size_of`, from the type where the language fixes it (Reference, "Type Layout"), else from the layout row.
pub open spec fn size_of(m: MirCrate, t: Ty, fuel: nat) -> Option<nat>
    decreases fuel,
{
    let t = strip_pat(m, t);
    if fuel == 0 { None } else {
        match rigid(m, t) {
            Some(r) => match int_of(r) {
                Some(it) => Some(ibytes(it)),
                None => match r {
                    RigidTy::Ref(_, p, _) => match fat(m, p) { Some(w) => Some(if w { 16nat } else { 8nat }), None => None },
                    RigidTy::Array(e, c) => match (size_of(m, e, (fuel - 1) as nat), const_usize(m, c.id)) {
                        (Some(z), Some(n)) => Some(z * n as nat),
                        _ => None,
                    },
                    RigidTy::Tuple(ts) if ts@.len() == 0 => Some(0nat),
                    RigidTy::Never => Some(0nat),
                    RigidTy::Tuple(_) | RigidTy::Adt(_, _) => match layout(m, t) {
                        Some(l) => Some(l.size.num_bits as nat / 8),
                        None => None,
                    },
                    _ => None,
                },
            },
            None => None,
        }
    }
}

/// `align_of` on x86-64 (integers are naturally aligned, `u128` to 16).
pub open spec fn align_of(m: MirCrate, t: Ty, fuel: nat) -> Option<nat>
    decreases fuel,
{
    let t = strip_pat(m, t);
    if fuel == 0 { None } else {
        match rigid(m, t) {
            Some(r) => match int_of(r) {
                Some(it) => Some(ibytes(it)),
                None => match r {
                    RigidTy::Ref(_, _, _) => Some(8nat),
                    RigidTy::Array(e, _) => align_of(m, e, (fuel - 1) as nat),
                    RigidTy::Tuple(ts) if ts@.len() == 0 => Some(1nat),
                    RigidTy::Tuple(_) | RigidTy::Adt(_, _) => match layout(m, t) {
                        Some(l) => Some(l.abi_align as nat),
                        None => None,
                    },
                    _ => None,
                },
            },
            None => None,
        }
    }
}

// ---- bytes ----

/// The little-endian value of the `n` bytes of `rd` from `off` (SDM Vol. 1 §1.3.1).
pub open spec fn rd_le(rd: spec_fn(int) -> u8, off: int, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { rd(off) as nat + 0x100 * rd_le(rd, off + 1, (n - 1) as nat) }
}

pub open spec fn mem_rd(mem: Map<u64, u8>, a: int) -> spec_fn(int) -> u8 {
    |i: int| mem[wrap(a + i)]
}

/// A reference's target: non-null, aligned, and when `n > 0` not wrapping, mapped and allowed by `ok`.
pub open spec fn pointee_ok(mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool, a: int, n: int, al: int) -> bool {
    &&& a != 0 && al > 0 && a % al == 0
    &&& n > 0 ==> {
        &&& a + n <= 0x1_0000_0000_0000_0000
        &&& forall|k: int| 0 <= k < n ==> mem.dom().contains(#[trigger] wrap(a + k))
        &&& ok(a, n)
    }
}

// ---- values ----

/// The field offsets of a tuple or struct-like layout.
pub open spec fn fields_at(m: MirCrate, t: Ty) -> Option<Seq<MachineSize>> {
    match layout(m, t) { Some(l) => offs_of(l.fields), None => None }
}

/// The field offsets of variant `k` if the bytes hold it: `Single` names its only variant, `Multiple` reads the tag
/// (rustc_abi `Variants`, `TagEncoding`; `ctmir::sem::tag_variant`, as constants are decoded).
pub open spec fn variant_at(row: Adt, l: LayoutShape, k: nat, rd: spec_fn(int) -> u8, off: int) -> Option<Seq<MachineSize>> {
    match l.variants {
        VariantsShape::Single { index } => if index as nat == k { offs_of(l.fields) } else { None },
        VariantsShape::Multiple { tag, tag_encoding, tag_field, variants } => match (tag, offs_of(l.fields)) {
            (Scalar::Initialized { value, valid_range: _ }, Some(o)) =>
                if tag_field < o.len() && tag_bytes(value) is Some && k < variants@.len() {
                    let n = tag_bytes(value)->Some_0;
                    let t = rd_le(rd, off + o[tag_field as int].num_bits / 8, n);
                    if tag_variant(row, tag_encoding, t, 8 * n) == Some(k) { Some(variants@[k as int].offsets@) } else { None }
                } else { None },
            _ => None,
        },
        _ => None,
    }
}

/// `v`, of type `t`, is what `rd` holds from offset `off`; what it refers to is in `mem`, in regions `ok` allows.
/// Supported: `bool`, integers, zero-sized tuples, arrays and ADTs, `!`, tuples, arrays, structs, enums, `&T` (sized,
/// slice, `str`). Everything
/// else (`Box`, `Vec`, unions, raw pointers, floats, `char`, trait objects, nested `&mut`) is `false`.
pub open spec fn repr(m: MirCrate, t: Ty, v: Val, rd: spec_fn(int) -> u8, off: int, mem: Map<u64, u8>,
    ok: spec_fn(int, int) -> bool) -> bool
    decreases v, 0nat,
{
    let t = strip_pat(m, t);
    if size_of(m, t, tfuel(m)) == Some(0nat) { true } else {
        match rigid(m, t) {
            None => false,
            Some(r) => match int_of(r) {
                Some(it) => v matches Val::Int(n) && (n as int) < pow2(bits(it)) && rd_le(rd, off, ibytes(it)) == n,
                None => match v {
                    Val::Tup(vs) => r matches RigidTy::Tuple(ts) && (fields_at(m, t) matches Some(o)
                        && vs.len() == ts@.len() && o.len() == vs.len()
                        && forall|i: int| 0 <= i < vs.len()
                            ==> repr(m, ts@[i], #[trigger] vs[i], rd, off + o[i].num_bits / 8, mem, ok)),
                    Val::Arr(vs) => r matches RigidTy::Array(e, c) && (size_of(m, e, tfuel(m)) matches Some(z)
                        && const_usize(m, c.id) == Some(vs.len() as u64) && vs.len() <= u64::MAX
                        && forall|i: int| 0 <= i < vs.len() ==> repr(m, e, #[trigger] vs[i], rd, off + i * z, mem, ok)),
                    Val::Adt(k, vs) => r is Adt && (adt_row(m, t) matches Some(row) && layout(m, t) matches Some(l)
                        && vec_elem(m, t) is None && !row.is_box && !(row.kind is Union) && k < row.variants@.len()
                        && vs.len() == row.variants@[k as int].fields@.len()
                        && (variant_at(row, l, k, rd, off) matches Some(o) && o.len() == vs.len()
                        && forall|i: int| 0 <= i < vs.len() ==> repr(m, row.variants@[k as int].fields@[i], #[trigger] vs[i], rd,
                            off + o[i].num_bits / 8, mem, ok))),
                    Val::Shr(b) => r matches RigidTy::Ref(_, p, Mutability::Not)
                        && pointee_repr(m, p, *b, rd_le(rd, off, 8) as int, rd_le(rd, off + 8, 8), mem, ok, ok),
                    // `&str`, whose contents MIR never reads, and `&Z` to a zero-sized `Z` without a structural value
                    Val::Unit => r matches RigidTy::Ref(_, p, Mutability::Not) && (
                        if rigid(m, p) matches Some(RigidTy::Str) {
                            pointee_ok(mem, ok, rd_le(rd, off, 8) as int, rd_le(rd, off + 8, 8) as int, 1)
                        } else {
                            size_of(m, p, tfuel(m)) == Some(0nat)
                                && (align_of(m, p, tfuel(m)) matches Some(al) && al > 0
                                && rd_le(rd, off, 8) != 0 && rd_le(rd, off, 8) as int % al as int == 0)
                        }),
                    _ => false,
                },
            },
        }
    }
}

/// The memory at `a` (with `len` elements when `p` is a slice or `str`) holds `v: p`. `ok_here` is asked of this
/// region, `ok` of the regions it refers to in turn.
pub open spec fn pointee_repr(m: MirCrate, p: Ty, v: Val, a: int, len: nat, mem: Map<u64, u8>,
    ok_here: spec_fn(int, int) -> bool, ok: spec_fn(int, int) -> bool) -> bool
    decreases v, 1nat,
{
    let p = strip_pat(m, p);
    match rigid(m, p) {
        Some(RigidTy::Slice(e)) => size_of(m, e, tfuel(m)) matches Some(z) && (align_of(m, e, tfuel(m)) matches Some(al)
            && (v matches Val::Arr(vs) && len == vs.len()
            && pointee_ok(mem, ok_here, a, (vs.len() * z) as int, al as int)
            && forall|i: int| 0 <= i < vs.len() ==> repr(m, e, #[trigger] vs[i], mem_rd(mem, a), i * z, mem, ok))),
        Some(RigidTy::Str) => v == Val::Unit && pointee_ok(mem, ok_here, a, len as int, 1),
        _ => fat(m, p) == Some(false) && (size_of(m, p, tfuel(m)) matches Some(z) && (align_of(m, p, tfuel(m)) matches Some(al)
            && pointee_ok(mem, ok_here, a, z as int, al as int) && repr(m, p, v, mem_rd(mem, a), 0, mem, ok))),
    }
}

} // verus!
