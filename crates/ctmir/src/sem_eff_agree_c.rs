//! Constants, for the proof of `sem_eff_agree`: what `sem::dec` reads in an allocation is what its bytes hold.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{
    adt_row, adt_sel, alloc_mem, byte_at, const_usize, dec as vdec, dec_adt, dec_array, dec_elems, dec_fields, dec_ref, dec_tuple, dec_zst_ref, find, ibytes, int_of, is_zst, layout, le,
    no_prov, offs_of, prov_at, rd_int, rigid, strip_pat, tfuel, ul_val, unit_like, unit_likes, vec_elem,
};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use crate::sem_subset::lemma_find;
#[allow(unused_imports)]
use ctcore::sem::Val;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ types of one value

/// **The value of a type of one value is held by any bytes.**
pub proof fn lemma_unit(m: MirCrate, mem: Mem, am: AMap, t: Ty, fuel: nat, clos: bool, bs: Seq<AB>, w: Seq<bool>)
    requires unit_like(m, t, fuel, clos) is Some, lay_ok(m),
    ensures rep(m, mem, am, unit_like(m, t, fuel, clos)->Some_0.0, t, bs, w),
    decreases fuel, 0nat,
{
    let v = unit_like(m, t, fuel, clos)->Some_0.0;
    let f = (fuel - 1) as nat;
    match rigid(m, t)->Some_0 {
        RigidTy::Tuple(ts) => {
            lemma_units(m, ts@, f, ts@.len(), clos);
            if let Val::Tup(vs) = v {
                if let (Some(ts1), Some(os)) = (fld_tys(m, t, 0), rg_offs(m, t, None)) {
                    assert forall|i: int| 0 <= i < vs.len() && i < ts1.len() implies rep_at(m, mem, am, #[trigger] vs[i], ts1[i], off_at(os, i as nat), bs, w) by {
                        lemma_unit_at(m, mem, am, ts1[i], f, clos, off_at(os, i as nat), bs, w);
                    }
                }
            }
        },
        RigidTy::Adt(_, _) => {
            let a = adt_row(m, t)->Some_0;
            let ts = a.variants@[0].fields@;
            lemma_units(m, ts, f, ts.len(), clos);
            let vs = v->Adt_1;
            if let Some(l) = layout(m, t) {
                if let Some(os) = var_offs(l, 0) {
                    assert forall|i: int| 0 <= i < vs.len() && i < ts.len() implies rep_at(m, mem, am, #[trigger] vs[i], ts[i], off_at(os, i as nat), bs, w) by {
                        lemma_unit_at(m, mem, am, ts[i], f, clos, off_at(os, i as nat), bs, w);
                    }
                }
            }
        },
        RigidTy::Array(x, c) => {
            let vs = v->Arr_0;
            if let Some((y, z)) = elem(m, t) {
                assert(arr_ok(m, t));
                assert forall|i: int| 0 <= i < vs.len() implies rep_at(m, mem, am, #[trigger] vs[i], y, Some((i * z) as nat), bs, w) by {
                    lemma_unit_at(m, mem, am, x, f, clos, Some((i * z) as nat), bs, w);
                }
            }
        },
        _ => {},
    }
}

pub proof fn lemma_unit_at(m: MirCrate, mem: Mem, am: AMap, t: Ty, fuel: nat, clos: bool, o: Option<nat>, bs: Seq<AB>, w: Seq<bool>)
    requires unit_like(m, t, fuel, clos) is Some, lay_ok(m),
    ensures rep_at(m, mem, am, unit_like(m, t, fuel, clos)->Some_0.0, t, o, bs, w),
    decreases fuel, 1nat,
{
    if let (Some(o), Some((n, _))) = (o, szal(m, t)) { lemma_unit(m, mem, am, t, fuel, clos, part(bs, o, n), wpart(w, o, n)); }
}

proof fn lemma_units(m: MirCrate, ts: Seq<Ty>, fuel: nat, n: nat, clos: bool)
    requires unit_likes(m, ts, fuel, n, clos) is Some,
    ensures
        unit_likes(m, ts, fuel, n, clos)->Some_0.0.len() == n, n <= ts.len(),
        forall|i: int| 0 <= i < n ==> (#[trigger] unit_like(m, ts[i], fuel, clos)) is Some && unit_likes(m, ts, fuel, n, clos)->Some_0.0[i] == unit_like(m, ts[i], fuel, clos)->Some_0.0,
    decreases n,
{
    if n > 0 { lemma_units(m, ts, fuel, (n - 1) as nat, clos); }
}

/// What `sem` gives a local or constant of such a type.
pub proof fn lemma_ul(m: MirCrate, mem: Mem, am: AMap, t: Ty, bs: Seq<AB>, w: Seq<bool>)
    requires lay_ok(m),
    ensures rep(m, mem, am, ul_val(m, t), t, bs, w),
{
    if unit_like(m, t, tfuel(m), true) is Some { lemma_unit(m, mem, am, t, tfuel(m), true, bs, w); }
}

// ------------------------------------------------------------------ an allocation's bytes

/// Bytes outside pointers.
pub proof fn lemma_le(m: MirCrate, e: EEnv, a: Allocation, off: nat, n: nat)
    requires alloc_ok(m, e, a), no_prov(a, off, n), le(a, off, n) is Some,
    ensures off + n <= a.bytes@.len() || n == 0, off + n <= a.bytes@.len() ==> dec(part(alloc_bytes(m, e, a)->Ok_0, off, n)) == le(a, off, n),
    decreases n,
{
    if n > 0 {
        lemma_le(m, e, a, off + 1, (n - 1) as nat);
        let bs = alloc_bytes(m, e, a)->Ok_0;
        let p = part(bs, off, n);
        if off + n <= a.bytes@.len() {
            assert(p.drop_first() =~= part(bs, off + 1, (n - 1) as nat));
            assert(abyte(m, e, a, off) is Some);
            lemma_find(a.provenance.ptrs@, |r: (usize, AllocId)| r.0 <= off && off < r.0 + 8, 0);
            assert(prov_row(a, off) is None);
            assert(p[0] == bs[off as int]);
        }
    }
}

/// The value modulo what `n` bytes hold.
pub proof fn lemma_enc_mod(v: nat, n: nat, p: Option<Prov>)
    ensures dec(enc(v, n, p)) matches Some(x) && x <= v && (v >= cap(n) ==> x + cap(n) <= v) && (v < cap(n) ==> x == v), cap(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_enc_mod(v / 256, (n - 1) as nat, p);
        let e = enc(v, n, p);
        assert(e.drop_first() =~= enc(v / 256, (n - 1) as nat, p));
        lemma_enc(v, n, p);
    }
}

/// The pointer at `off`: which entry it is.
proof fn lemma_prov_at(a: Allocation, off: nat) -> (k: nat)
    requires prov_at(a, off) is Some,
    ensures k < a.provenance.ptrs@.len(), a.provenance.ptrs@[k as int].0 == off, prov_at(a, off) == Some(a.provenance.ptrs@[k as int].1),
{
    broadcast use crate::look::lemma_find_spec;
    let k = choose|k: nat| k < a.provenance.ptrs@.len() && (#[trigger] a.provenance.ptrs@[k as int]).0 as nat == off && prov_at(a, off) == Some(a.provenance.ptrs@[k as int].1);
    k
}

/// The 8 bytes of a pointer.
pub proof fn lemma_prov(m: MirCrate, e: EEnv, a: Allocation, off: nat, id: AllocId)
    requires alloc_ok(m, e, a), prov_at(a, off) == Some(id), off + 8 <= a.bytes@.len(), le(a, off, 8) is Some,
    ensures alloc_pv(m, e, id) matches Some(p) && part(alloc_bytes(m, e, a)->Ok_0, off, 8) == enc_pv(PV { addr: p.addr + le(a, off, 8)->Some_0, prov: p.prov }),
{
    let ps = a.provenance.ptrs@;
    let k = lemma_prov_at(a, off);
    let bs = alloc_bytes(m, e, a)->Ok_0;
    assert forall|i: nat| i < 8 implies prov_row(a, #[trigger] (off + i)) == Some(k) by {
        lemma_find_first(ps, |r: (usize, AllocId)| r.0 <= off + i && off + i < r.0 + 8, k, 0);
    }
    assert(prov_row(a, (off + 0) as nat) == Some(k));
    assert(abyte(m, e, a, off) is Some);
    let p = alloc_pv(m, e, id)->Some_0;
    let w = enc_pv(PV { addr: p.addr + le(a, off, 8)->Some_0, prov: p.prov });
    lemma_enc((p.addr + le(a, off, 8)->Some_0) as nat, 8, p.prov);
    assert forall|i: int| 0 <= i < 8 implies part(bs, off, 8)[i] == w[i] by {
        assert(prov_row(a, (off + i as nat) as nat) == Some(k));
        assert(abyte(m, e, a, (off + i) as nat) is Some);
    }
    assert(part(bs, off, 8) =~= w);
}

/// The only row that fits is the first.
pub proof fn lemma_find_first<T>(s: Seq<T>, p: spec_fn(T) -> bool, k: nat, from: nat)
    requires from <= k < s.len(), p(s[k as int]), forall|j: int| from <= j < k ==> !p(#[trigger] s[j]),
    ensures crate::sem::find_from(s, p, from) == Some(k),
    decreases k - from,
{
    if from < k { assert(!p(s[from as int])); lemma_find_first(s, p, k, from + 1); }
}

// ------------------------------------------------------------------ decoding

/// `bs` are the bytes of the allocation `a`, and memory holds the dump's constants, never written.
pub open spec fn cmem(m: MirCrate, e: EEnv, mem: Mem, a: Allocation, bs: Seq<AB>) -> bool {
    alloc_ok(m, e, a) && bs == alloc_bytes(m, e, a)->Ok_0 && mem_ok(m, e, mem) && const_mem(m) && lay_ok(m)
}

proof fn lemma_dec_fields(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, a: Allocation, base: nat, fuel: nat, n: nat)
    requires dec_fields(m, ts, os, a, base, fuel, n) is Some,
    ensures
        n <= ts.len(), n <= os.len(), dec_fields(m, ts, os, a, base, fuel, n)->Some_0.0.len() == n,
        forall|i: int| 0 <= i < n ==> off_at(os, i as nat) is Some && (#[trigger] vdec(m, ts[i], a, (base + off_at(os, i as nat)->Some_0) as nat, fuel)) is Some
            && dec_fields(m, ts, os, a, base, fuel, n)->Some_0.0[i] == vdec(m, ts[i], a, (base + off_at(os, i as nat)->Some_0) as nat, fuel)->Some_0.0,
    decreases n,
{
    if n > 0 { lemma_dec_fields(m, ts, os, a, base, fuel, (n - 1) as nat); }
}

proof fn lemma_dec_elems(m: MirCrate, x: Ty, z: nat, a: Allocation, base: nat, fuel: nat, n: nat)
    requires dec_elems(m, x, z, a, base, fuel, n) is Some,
    ensures
        dec_elems(m, x, z, a, base, fuel, n)->Some_0.0.len() == n,
        forall|i: int| 0 <= i < n ==> (#[trigger] vdec(m, x, a, (base + i * z) as nat, fuel)) is Some
            && dec_elems(m, x, z, a, base, fuel, n)->Some_0.0[i] == vdec(m, x, a, (base + i * z) as nat, fuel)->Some_0.0,
    decreases n,
{
    if n > 0 { lemma_dec_elems(m, x, z, a, base, fuel, (n - 1) as nat); }
}

/// The value at `off + o`, in the bytes from `off`.
proof fn lemma_vdec_at(m: MirCrate, e: EEnv, mem: Mem, am: AMap, a: Allocation, bs: Seq<AB>, t: Ty, off: nat, o: Option<nat>, n: nat, fuel: nat)
    requires cmem(m, e, mem, a, bs), off + n <= bs.len(), o is Some, vdec(m, t, a, (off + o->Some_0) as nat, fuel) is Some,
    ensures rep_at(m, mem, am, vdec(m, t, a, (off + o->Some_0) as nat, fuel)->Some_0.0, t, o, part(bs, off, n), yes(n)),
    decreases fuel, 5nat,
{
    if let Some((z, _)) = szal(m, t) {
        let o = o->Some_0;
        if o + z <= n {
            lemma_vdec(m, e, mem, am, a, bs, t, (off + o) as nat, fuel);
            lemma_part(bs, off, n, o, z);
            lemma_yes(n, o, z);
        }
    }
}

proof fn lemma_vdec_tup(m: MirCrate, e: EEnv, mem: Mem, am: AMap, a: Allocation, bs: Seq<AB>, t: Ty, off: nat, fuel: nat)
    requires cmem(m, e, mem, a, bs), vdec(m, t, a, off, fuel) is Some, szal(m, t) matches Some((n, _)) && off + n <= bs.len(), rigid(m, t) matches Some(r) && r is Tuple,
    ensures rep(m, mem, am, vdec(m, t, a, off, fuel)->Some_0.0, t, part(bs, off, szal(m, t)->Some_0.0), yes(szal(m, t)->Some_0.0)),
    decreases fuel, 0nat,
{
    let f = (fuel - 1) as nat;
    let n = szal(m, t)->Some_0.0;
    let ts = rigid(m, t)->Some_0->Tuple_0;
    let o = offs_of(layout(m, t)->Some_0.fields)->Some_0;
    assert(dec_tuple(m, t, ts@, a, off, f) == vdec(m, t, a, off, fuel));
    lemma_dec_fields(m, ts@, o, a, off, f, ts@.len());
    if let Val::Tup(vs) = vdec(m, t, a, off, fuel)->Some_0.0 {
        if let Some(os) = rg_offs(m, t, None) {
            assert(os == o);
            assert forall|i: int| 0 <= i < vs.len() && i < ts@.len() implies rep_at(m, mem, am, #[trigger] vs[i], ts@[i], off_at(os, i as nat), part(bs, off, n), yes(n)) by {
                assert(vdec(m, ts@[i], a, (off + off_at(o, i as nat)->Some_0) as nat, f) is Some);
                lemma_vdec_at(m, e, mem, am, a, bs, ts@[i], off, off_at(os, i as nat), n, f);
            }
        }
    }
}

proof fn lemma_vdec_arr(m: MirCrate, e: EEnv, mem: Mem, am: AMap, a: Allocation, bs: Seq<AB>, t: Ty, off: nat, fuel: nat)
    requires cmem(m, e, mem, a, bs), vdec(m, t, a, off, fuel) is Some, szal(m, t) matches Some((n, _)) && off + n <= bs.len(), rigid(m, t) matches Some(r) && r is Array,
    ensures rep(m, mem, am, vdec(m, t, a, off, fuel)->Some_0.0, t, part(bs, off, szal(m, t)->Some_0.0), yes(szal(m, t)->Some_0.0)),
    decreases fuel, 0nat,
{
    let f = (fuel - 1) as nat;
    let n = szal(m, t)->Some_0.0;
    let (x, c) = (rigid(m, t)->Some_0->Array_0, rigid(m, t)->Some_0->Array_1);
    assert(dec_array(m, t, x, c.id, a, off, f) == vdec(m, t, a, off, fuel));
    assert(arr_ok(m, t));
    let z = elem(m, t)->Some_0.1;
    let vs = vdec(m, t, a, off, fuel)->Some_0.0->Arr_0;
    lemma_dec_elems(m, x, z, a, off, f, arr_len(m, t)->Some_0);
    assert forall|i: int| 0 <= i < vs.len() implies rep_at(m, mem, am, #[trigger] vs[i], x, Some((i * z) as nat), part(bs, off, n), yes(n)) by {
        assert(i * z >= 0) by (nonlinear_arith) requires i >= 0;
        assert(vdec(m, x, a, (off + i * z) as nat, f) is Some);
        lemma_vdec_at(m, e, mem, am, a, bs, x, off, Some((i * z) as nat), n, f);
    }
}

proof fn lemma_vdec_adt(m: MirCrate, e: EEnv, mem: Mem, am: AMap, a: Allocation, bs: Seq<AB>, t: Ty, off: nat, fuel: nat)
    requires cmem(m, e, mem, a, bs), vdec(m, t, a, off, fuel) is Some, szal(m, t) matches Some((n, _)) && off + n <= bs.len(), rigid(m, t) matches Some(r) && r is Adt,
    ensures rep(m, mem, am, vdec(m, t, a, off, fuel)->Some_0.0, t, part(bs, off, szal(m, t)->Some_0.0), yes(szal(m, t)->Some_0.0)),
    decreases fuel, 0nat,
{
    let f = (fuel - 1) as nat;
    let n = szal(m, t)->Some_0.0;
    assert(dec_adt(m, t, a, off, f) == vdec(m, t, a, off, fuel));
    let row = adt_row(m, t)->Some_0;
    let l = layout(m, t)->Some_0;
    let (k, o) = adt_sel(row, l, a, off)->Some_0;
    let ts = row.variants@[k as int].fields@;
    lemma_dec_fields(m, ts, o, a, off, f, o.len());
    let vs = vdec(m, t, a, off, fuel)->Some_0.0->Adt_1;
    lemma_dec_tag(m, e, a, bs, t, off, n);
    if let Some(os) = var_offs(l, k) {
        assert(os == o);
        assert forall|i: int| 0 <= i < vs.len() && i < ts.len() implies rep_at(m, mem, am, #[trigger] vs[i], ts[i], off_at(os, i as nat), part(bs, off, n), yes(n)) by {
            assert(vdec(m, ts[i], a, (off + off_at(o, i as nat)->Some_0) as nat, f) is Some);
            lemma_vdec_at(m, e, mem, am, a, bs, ts[i], off, off_at(os, i as nat), n, f);
        }
    }
}

/// The integer at `off`, at a type of `it`'s size.
proof fn lemma_vdec_int(m: MirCrate, e: EEnv, a: Allocation, bs: Seq<AB>, off: nat, u: Ty, n: nat, fuel: nat)
    requires alloc_ok(m, e, a), bs == alloc_bytes(m, e, a)->Ok_0, off + n <= bs.len(), vdec(m, u, a, off, fuel) is Some, prim(m, u) matches Some(it) && n == pbytes(it),
    ensures vdec(m, u, a, off, fuel)->Some_0.0 matches Val::Int(x) && (dec(part(bs, off, n)) matches Some(y) ==> y == x),
{
    assert(int_of(rigid(m, u)->Some_0) is Some);
    lemma_le(m, e, a, off, n);
    lemma_le_cap(a, off, n);
    lemma_cap();
}

/// **What `sem` decodes at `off`, the bytes there hold.**
pub proof fn lemma_vdec(m: MirCrate, e: EEnv, mem: Mem, am: AMap, a: Allocation, bs: Seq<AB>, t: Ty, off: nat, fuel: nat)
    requires cmem(m, e, mem, a, bs), vdec(m, t, a, off, fuel) is Some, szal(m, t) matches Some((n, _)) && off + n <= bs.len(),
    ensures rep(m, mem, am, vdec(m, t, a, off, fuel)->Some_0.0, t, part(bs, off, szal(m, t)->Some_0.0), yes(szal(m, t)->Some_0.0)),
    decreases fuel, 3nat,
{
    let n = szal(m, t)->Some_0.0;
    let r = rigid(m, t)->Some_0;
    assert(scalar_ok(m, t));
    if int_of(r) is Some { lemma_vdec_int(m, e, a, bs, off, t, n, fuel); } else {
        match r {
            RigidTy::Pat(base, _) => {
                let f = (fuel - 1) as nat;
                assert(vdec(m, t, a, off, fuel) == vdec(m, base, a, off, f));
                if prim(m, base) is Some { lemma_vdec_int(m, e, a, bs, off, base, n, f); } else { assert(vdec(m, base, a, off, f) is None); }
            },
            RigidTy::Tuple(_) => { lemma_vdec_tup(m, e, mem, am, a, bs, t, off, fuel); },
            RigidTy::Array(_, _) => { lemma_vdec_arr(m, e, mem, am, a, bs, t, off, fuel); },
            RigidTy::Adt(_, _) => { lemma_vdec_adt(m, e, mem, am, a, bs, t, off, fuel); },
            RigidTy::Ref(_, q, mu) => {
                let f = (fuel - 1) as nat;
                assert(vdec(m, t, a, off, fuel) == dec_ref(m, q, a, off, f));
                lemma_vdec_ref(m, e, mem, am, a, bs, t, q, off, f);
            },
            _ => {},
        }
    }
}

/// The tag `sem` reads is the bytes'.
proof fn lemma_dec_tag(m: MirCrate, e: EEnv, a: Allocation, bs: Seq<AB>, t: Ty, off: nat, n: nat)
    requires
        alloc_ok(m, e, a), bs == alloc_bytes(m, e, a)->Ok_0, off + n <= bs.len(), adt_row(m, t) is Some, layout(m, t) is Some,
        adt_sel(adt_row(m, t)->Some_0, layout(m, t)->Some_0, a, off) is Some,
    ensures tag_rep(m, t, layout(m, t)->Some_0, adt_sel(adt_row(m, t)->Some_0, layout(m, t)->Some_0, a, off)->Some_0.0, part(bs, off, n), yes(n)),
{
    let l = layout(m, t)->Some_0;
    if let Some((o, z, _)) = tag_at(l) {
        let p = part(part(bs, off, n), o, z);
        if o + z <= n {
            lemma_part(bs, off, n, o, z);
            lemma_le(m, e, a, (off + o) as nat, z);
        } else {
            lemma_dec(p);
            assert(z > 0);
            if z > 0 { assert(p[0] is Un); }
        }
    }
}

/// An array decoded, or of a type of one value, has its type's length.
proof fn lemma_arr_count(m: MirCrate, q: Ty, v: Val, a: Allocation, off: nat, fuel: nat)
    requires lay_ok(m), (unit_like(m, q, tfuel(m), true) is Some && unit_like(m, q, tfuel(m), true)->Some_0.0 == v) || (vdec(m, q, a, off, fuel) is Some && vdec(m, q, a, off, fuel)->Some_0.0 == v),
    ensures meta_ok(m, q, v, None),
{
    if arr_len(m, q) is Some && v is Arr {
        assert(rigid(m, q) is Some && layout(m, q) is Some);
        assert(arr_ok(m, q));
        let c = rigid(m, q)->Some_0->Array_1;
        let x = rigid(m, q)->Some_0->Array_0;
        if vdec(m, q, a, off, fuel) is Some && vdec(m, q, a, off, fuel)->Some_0.0 == v {
            assert(dec_array(m, q, x, c.id, a, off, (fuel - 1) as nat) == vdec(m, q, a, off, fuel));
            lemma_dec_elems(m, x, elem(m, q)->Some_0.1, a, off, (fuel - 1) as nat, arr_len(m, q)->Some_0);
        }
    }
}

/// A shared reference to an array, or to a type of one value.
proof fn lemma_vdec_ref(m: MirCrate, e: EEnv, mem: Mem, am: AMap, a: Allocation, bs: Seq<AB>, t: Ty, q: Ty, off: nat, f: nat)
    requires
        cmem(m, e, mem, a, bs), dec_ref(m, q, a, off, f) is Some, szal(m, t) matches Some((n, _)) && off + n <= bs.len(),
        rigid(m, t) matches Some(RigidTy::Ref(_, q1, Mutability::Not)) && q1 == q,
    ensures rep(m, mem, am, dec_ref(m, q, a, off, f)->Some_0.0, t, part(bs, off, szal(m, t)->Some_0.0), yes(szal(m, t)->Some_0.0)),
    decreases f, 4nat,
{
    let v = dec_ref(m, q, a, off, f)->Some_0.0;
    let n = szal(m, t)->Some_0.0;
    assert(scalar_ok(m, t));
    if let Val::Shr(x) = v {
        let p8 = part(bs, off, n);
        if is_zst(m, q) {
            lemma_unit(m, mem, am, q, tfuel(m), true, seq![], seq![]);
            lemma_arr_count(m, q, *x, a, off, f);
        } else {
            let id = prov_at(a, off)->Some_0;
            let a2 = alloc_mem(m, id)->Some_0;
            let addr = le(a, off, 8)->Some_0;
            lemma_arr_count(m, q, *x, a2, addr, f);
            lemma_prov(m, e, a, off, id);
            let k = alloc_row(m, id)->Some_0;
            lemma_find(m.allocs@, |r: AllocRow| r.id == id, 0);
            let g = glob_pv(m, e, k);
            let w = PV { addr: g.addr + addr, prov: g.prov };
            lemma_dec_pv_mod(w);
            assert(mem.objs[k as int] == glob_obj(m, e, k));
            assert(m.allocs@[k as int].alloc == GlobalAlloc::Memory(a2));
            lemma_le_cap(a, off, 8);
            let (p, d) = split_ptr(p8)->Ok_0;
            if let Some((z, _)) = szal(m, q) {
                if z == 0 { assert(rigid(m, q)->Some_0 is Array); } else {
                    let o = mem.objs[k as int];
                    if o.addr <= p.addr && (p.addr - o.addr) + z <= o.size {
                        let b2 = alloc_bytes(m, e, a2)->Ok_0;
                        assert(alloc_ok(m, e, a2));
                        let at = (p.addr - o.addr) as nat;
                        assert(at == addr);
                        lemma_vdec(m, e, mem, am, a2, b2, q, addr, f);
                        assert(mask(mem, k, at, z, 0) =~= yes(z));
                    }
                }
            }
        }
    }
}

/// What the 8 bytes of a word that is too large hold.
proof fn lemma_dec_pv_mod(w: PV)
    ensures split_ptr(enc_pv(w)) matches Ok((p, d)) && d is None && p.prov == w.prov && p.addr <= w.addr && (w.addr < cap(8) ==> p.addr == w.addr)
        && (w.addr >= cap(8) ==> p.addr + cap(8) <= w.addr),
{
    let b = enc_pv(w);
    lemma_enc_mod(w.addr, 8, w.prov);
    lemma_enc(w.addr, 8, w.prov);
    assert(b[0] is By);
    assert(prov_of(b) == w.prov);
}

proof fn lemma_le_cap(a: Allocation, off: nat, n: nat)
    ensures le(a, off, n) matches Some(v) ==> v < cap(n),
    decreases n,
{
    if n > 0 { lemma_le_cap(a, off + 1, (n - 1) as nat); }
}

} // verus!
