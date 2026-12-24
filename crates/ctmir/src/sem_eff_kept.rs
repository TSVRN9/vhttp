//! What a typed copy (`sem_eff_ty::norm`) does to each byte: it keeps it, forgets it, or takes its provenance (`kept`). So whoever knows what the bytes in memory
//! are knows it of the value read, whatever its type (`thm_get`; used by `x86::ef_load`).
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, find, layout, offs_of, rigid, tag_variant};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::{cap, lemma_dec, lemma_enc};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_n::{lemma_norm_elems_len, lemma_norm_flds_len, lemma_norm_len};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma_pow2_pos, pow2};
use vstd::prelude::*;

verus! {

/// `y` is `b`, or `b` without its provenance, or uninitialised.
pub open spec fn kept1(b: AB, y: AB) -> bool { y matches AB::By(v, p) ==> (b matches AB::By(w, r) && v == w && (p == r || p is None)) }

pub open spec fn kept(bs: Seq<AB>, y: Seq<AB>) -> bool { y.len() == bs.len() && forall|i: int| 0 <= i < bs.len() ==> kept1(bs[i], #[trigger] y[i]) }

proof fn lemma_low(x: u8, r: nat)
    ensures (x as nat + 256 * r) % 256 == x as nat, (x as nat + 256 * r) / 256 == r,
{
}

/// The bytes of the number that `bs` holds are `bs`.
proof fn lemma_enc_dec(bs: Seq<AB>, p: Option<Prov>)
    requires dec(bs) is Some, p is None || forall|i: int| 0 <= i < bs.len() ==> (#[trigger] bs[i])->By_1 == p,
    ensures kept(bs, enc(dec(bs)->Some_0, bs.len(), p)),
    decreases bs.len(),
{
    lemma_enc(dec(bs)->Some_0, bs.len(), p);
    if bs.len() > 0 {
        let d = bs.drop_first();
        let (v, r) = (dec(bs)->Some_0, dec(d)->Some_0);
        assert forall|i: int| 0 <= i < d.len() && p is Some implies (#[trigger] d[i])->By_1 == p by { assert(bs[i + 1]->By_1 == p); }
        lemma_enc_dec(d, p);
        let x = bs[0]->By_0;
        assert(v == x as nat + 256 * r);
        lemma_low(x, r);
        let y = enc(v, bs.len(), p);
        assert(y =~= seq![AB::By(x, p)] + enc(r, d.len(), p));
        let z = enc(r, d.len(), p);
        assert(kept(d, z));
        assert forall|i: int| 0 <= i < bs.len() implies kept1(bs[i], #[trigger] y[i]) by { if i > 0 { assert(y[i] == z[i - 1]); assert(d[i - 1] == bs[i]); assert(kept1(d[i - 1], z[i - 1])); } }
    }
}

pub proof fn lemma_kept_pv(bs: Seq<AB>)
    requires dec_pv(bs) is Some,
    ensures kept(bs, enc_pv(dec_pv(bs)->Some_0)),
{
    lemma_dec(bs);
    lemma_enc_dec(bs, prov_of(bs));
}

/// A part copied over.
proof fn lemma_kept_over(bs: Seq<AB>, acc: Seq<AB>, o: nat, x: Seq<AB>)
    requires kept(bs, acc), o + x.len() <= bs.len(), kept(part(bs, o, x.len()), x),
    ensures kept(bs, over(acc, o, x)),
{
    let y = over(acc, o, x);
    assert forall|i: int| 0 <= i < bs.len() implies kept1(bs[i], #[trigger] y[i]) by {
        if o <= i < o + x.len() { assert(kept1(part(bs, o, x.len())[i - o], x[i - o])); } else { assert(kept1(bs[i], acc[i])); }
    }
}

/// The tag that `set_tag` writes for the active variant is the one in the bytes.
proof fn lemma_tag_same(m: MirCrate, t: Ty, k: nat, bs: Seq<AB>)
    requires active(m, t, bs) == Ok::<nat, Er>(k), tag_of(m, t, k) matches Ok(Some(_)),
    ensures ({ let (o, n, v) = tag_of(m, t, k)->Ok_0->Some_0; o + n <= bs.len() && dec(part(bs, o, n)) == Some(v) }),
{
    let (row, l) = (adt_row(m, t)->Some_0, layout(m, t)->Some_0);
    let (o, n, e) = tag_at(l)->Some_0;
    let w = part(bs, o, n);
    let v = dec(w)->Some_0;
    lemma_dec(w);
    lemma_cap(n);
    let c = pow2(8 * n) as int;
    lemma_pow2_pos(8 * n);
    if o + n > bs.len() { assert(w[0] is Un); }
    match e {
        TagEncoding::Direct => { crate::sem_subset::lemma_find(row.variants@, |v2: AdtVariant| v2.discr is Some && (v2.discr->Some_0 as int) % c == v as int, 0); },
        TagEncoding::Niche { untagged_variant, niche_variants, niche_start } => {
            let rel = (v as int - niche_start as int) % c;
            assert(k == niche_variants.start + rel);
            vstd::arithmetic::div_mod::lemma_add_mod_noop_right(niche_start as int, v as int - niche_start as int, c);
            vstd::arithmetic::div_mod::lemma_small_mod(v, c as nat);
        },
        _ => {},
    }
}

proof fn lemma_cap(n: nat)
    ensures cap(n) == pow2(8 * n),
    decreases n,
{
    vstd::arithmetic::power2::lemma2_to64();
    if n > 0 { lemma_cap((n - 1) as nat); vstd::arithmetic::power2::lemma_pow2_adds(8, (8 * (n - 1)) as nat); }
}

proof fn lemma_kept_tag(m: MirCrate, t: Ty, k: nat, bs: Seq<AB>, x: Seq<AB>)
    requires active(m, t, bs) == Ok::<nat, Er>(k), kept(bs, x), set_tag(m, t, k, x) is Ok,
    ensures kept(bs, set_tag(m, t, k, x)->Ok_0),
{
    if let Ok(Some((o, n, v))) = tag_of(m, t, k) {
        lemma_tag_same(m, t, k, bs);
        lemma_enc_dec(part(bs, o, n), None);
        lemma_kept_over(bs, x, o, enc(v, n, None));
    }
}

/// **A typed copy keeps each byte, forgets it, or takes its provenance.**
pub proof fn lemma_norm_kept(m: MirCrate, t: Ty, bs: Seq<AB>, fuel: nat)
    ensures norm(m, t, bs, fuel) matches Ok(y) ==> kept(bs, y),
    decreases fuel, 0nat, 0nat,
{
    lemma_norm_len(m, t, bs, fuel);
    if norm(m, t, bs, fuel) is Ok {
        let f = (fuel - 1) as nat;
        if prim(m, t) is Some { lemma_enc_dec(bs, None); } else {
            match rigid(m, t)->Some_0 {
                RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) => { lemma_kept_ptr(m, t, bs); },
                RigidTy::FnPtr(_) => { lemma_kept_pv(bs); },
                RigidTy::Pat(base, _) => { lemma_norm_kept(m, base, bs, f); },
                RigidTy::Array(_, _) => {
                    let ((e, z), c) = (elem(m, t)->Some_0, arr_len(m, t)->Some_0);
                    lemma_elems_kept(m, e, z, bs, f, c);
                },
                RigidTy::Tuple(_) | RigidTy::Closure(_, _) => {
                    let ts = fld_tys(m, t, 0)->Some_0;
                    lemma_flds_kept(m, ts, offs_of(layout(m, t)->Some_0.fields)->Some_0, bs, f, ts.len());
                },
                RigidTy::Adt(_, _) => {
                    if !(adt_row(m, t)->Some_0.kind is Union) {
                        let k = active(m, t, bs)->Ok_0;
                        let (ts, os) = (fld_tys(m, t, k)->Some_0, var_offs(layout(m, t)->Some_0, k)->Some_0);
                        lemma_flds_kept(m, ts, os, bs, f, ts.len());
                        lemma_kept_tag(m, t, k, bs, norm_flds(m, ts, os, bs, f, ts.len())->Ok_0);
                    }
                },
                _ => {},
            }
        }
    }
}

proof fn lemma_kept_ptr(m: MirCrate, t: Ty, bs: Seq<AB>)
    ensures norm_ptr(m, t, bs) matches Ok(y) ==> kept(bs, y),
{
    if let Ok(y) = norm_ptr(m, t, bs) {
        let (a, b) = (part(bs, 0, 8), part(bs, 8, 8));
        lemma_kept_pv(a);
        if wide(m, t) == Some(true) {
            lemma_kept_pv(b);
            let d = dec_pv(b)->Some_0;
            lemma_enc_dec(b, None);
            let (x, z) = (enc_pv(dec_pv(a)->Some_0), enc_pv(crate::sem_eff_ty::md_of(m, crate::sem_eff_ty::pointee(m, t)->Some_0, d)));
            assert(kept(b, z));
            assert forall|i: int| 0 <= i < 16 implies kept1(bs[i], #[trigger] y[i]) by { if i < 8 { assert(kept1(a[i], x[i])); } else { assert(kept1(b[i - 8], z[i - 8])); } }
        } else { assert(a =~= bs); }
    }
}

proof fn lemma_flds_kept(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, n: nat)
    ensures norm_flds(m, ts, os, bs, fuel, n) matches Ok(y) ==> kept(bs, y),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_flds(m, ts, os, bs, fuel, n) is Ok {
        let k = (n - 1) as nat;
        lemma_flds_kept(m, ts, os, bs, fuel, k);
        let (o, z) = (off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0);
        lemma_norm_kept(m, ts[k as int], part(bs, o, z), fuel);
        lemma_kept_over(bs, norm_flds(m, ts, os, bs, fuel, k)->Ok_0, o, norm(m, ts[k as int], part(bs, o, z), fuel)->Ok_0);
    }
}

proof fn lemma_elems_kept(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, n: nat)
    ensures norm_elems(m, e, z, bs, fuel, n) matches Ok(y) ==> kept(bs, y),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_elems(m, e, z, bs, fuel, n) is Ok {
        let k = (n - 1) as nat;
        lemma_elems_kept(m, e, z, bs, fuel, k);
        assert(k * z + z == n * z) by (nonlinear_arith) requires k == n - 1;
        assert(k * z >= 0) by (nonlinear_arith);
        lemma_norm_kept(m, e, part(bs, (k * z) as nat, z), fuel);
        lemma_kept_over(bs, norm_elems(m, e, z, bs, fuel, k)->Ok_0, (k * z) as nat, norm(m, e, part(bs, (k * z) as nat, z), fuel)->Ok_0);
    }
}

/// Byte `i` of a value read where memory has `bs`, `ns` being the numbers for bytes of pointers: uninitialised; the byte of memory; or a number, that of
/// memory if it is one there and else `ns[i]`.
pub open spec fn read1(b: AB, n: u8, y: AB) -> bool { y matches AB::By(v, p) ==> b is By && if p is Some { y == b } else { v == if has_prov(b) { n } else { b->By_0 } } }

/// **A typed read with chosen numbers.**
pub proof fn thm_get(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    requires e.num is Some, get(m, e, mem, pl) is Ok,
    ensures ({
        let (n, al) = szal(m, pl.ty)->Some_0;
        let (bs, y) = (load(e.strict, mem, pl.p, n, al)->Ok_0, get(m, e, mem, pl)->Ok_0.bs);
        &&& szal(m, pl.ty) is Some && load(e.strict, mem, pl.p, n, al) is Ok && y.len() == bs.len() && bs.len() == n
        &&& forall|i: int| 0 <= i < n ==> read1(bs[i], (e.num->Some_0)(mem, pl.p)[i], #[trigger] y[i])
    }),
{
    let (n, al) = szal(m, pl.ty)->Some_0;
    let bs = load(e.strict, mem, pl.p, n, al)->Ok_0;
    let (x, y, ns) = (tnorm(m, pl.ty, bs)->Ok_0, get(m, e, mem, pl)->Ok_0.bs, (e.num->Some_0)(mem, pl.p));
    lemma_norm_kept(m, pl.ty, bs, crate::sem::tfuel(m));
    lemma_norm_len(m, pl.ty, bs, crate::sem::tfuel(m));
    if stripped(bs, x) {
        let u = as_nums(bs, x, ns);
        lemma_norm_kept(m, pl.ty, u, crate::sem::tfuel(m));
        assert forall|i: int| 0 <= i < n implies read1(bs[i], ns[i], #[trigger] y[i]) by { assert(kept1(u[i], y[i])); assert(!loses(u[i], y[i])); }
    } else {
        assert forall|i: int| 0 <= i < n implies read1(bs[i], ns[i], #[trigger] y[i]) by { assert(kept1(bs[i], x[i])); assert(!loses(bs[i], x[i])); }
    }
}

} // verus!
