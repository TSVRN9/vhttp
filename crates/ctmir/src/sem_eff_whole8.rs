//! Where a type has a pointer: a typed copy (`sem_eff_ty::norm`) of a value of type `t` leaves the 8 bytes at an offset as they are, or forgets some, but never takes
//! their provenance. `x_keeps` decides it on the dump. For `x86::ef_own`: a pointer to an object that the machine does not have has no number there.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::{lemma_dec, lemma_enc};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_n::{lemma_norm_elems_len, lemma_norm_flds_len, lemma_norm_len};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_kept::{kept, lemma_norm_kept};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_xt::cx_ok;
use crate::sem_eff_xt::{x_counts, x_elem, x_fld_tys, x_layout, x_off_at, x_offs_of, x_prim, x_rigid, x_row, x_szal, x_tag_at, x_var_offs, Cx};
use vstd::prelude::*;

verus! {

/// The 8 bytes at `off` and the `z` bytes at `o` have none in common.
pub open spec fn clear(off: nat, o: nat, z: nat) -> bool { z == 0 || off + 8 <= o || o + z <= off }

/// `i`: a term of its own to match on, since the functions below are recursive and their quantifiers cannot match on themselves.
pub open spec fn at<T>(s: Seq<T>, i: int) -> nat { i as nat }

/// `un`: a union, whose bytes a typed copy leaves as they are, will do. Field `i`, if it has any of the 8 bytes at `off`, has them all and keeps them.
pub open spec fn fld_keeps(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, i: nat, off: nat, un: bool, fuel: nat) -> bool
    decreases fuel, 1nat,
{
    (off_at(os, i), szal(m, ts[i as int])) matches (Some(o), Some((z, _))) && (clear(off, o, z) || o <= off && off + 8 <= o + z && keeps(m, ts[i as int], (off - o) as nat, un, fuel))
}

pub open spec fn keeps(m: MirCrate, t: Ty, off: nat, un: bool, fuel: nat) -> bool
    decreases fuel, 0nat,
{
    if fuel == 0 { false } else {
        let f = (fuel - 1) as nat;
        prim(m, t) is None && match rigid(m, t) {
            Some(RigidTy::Ref(_, p, _)) | Some(RigidTy::RawPtr(p, _)) => off == 0 || off == 8 && !counts(m, p),
            Some(RigidTy::FnPtr(_)) => off == 0,
            Some(RigidTy::Pat(b, _)) => keeps(m, b, off, un, f),
            Some(RigidTy::Array(_, _)) => elem(m, t) matches Some((e, z)) && z > 0 && off % z + 8 <= z && keeps(m, e, off % z, un, f),
            Some(RigidTy::Tuple(_)) | Some(RigidTy::Closure(_, _)) => (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) matches (Some(ts), Some(os))
                && forall|i: int| 0 <= i < ts.len() ==> fld_keeps(m, ts, os, #[trigger] at(ts, i), off, un, f),
            Some(RigidTy::Adt(_, _)) => adt_row(m, t) matches Some(a) && layout(m, t) matches Some(l) && (if a.kind is Union { un } else {
                &&& tag_at(l) matches Some((o, n, _)) ==> clear(off, o, n)
                &&& forall|k: int| 0 <= k < a.variants@.len() ==> var_keeps(m, t, l, #[trigger] at(a.variants@, k), off, un, f)
            }),
            _ => false,
        }
    }
}

pub open spec fn var_keeps(m: MirCrate, t: Ty, l: LayoutShape, k: nat, off: nat, un: bool, fuel: nat) -> bool
    decreases fuel, 2nat,
{
    (fld_tys(m, t, k), var_offs(l, k)) matches (Some(ts), Some(os)) ==> forall|i: int| 0 <= i < ts.len() ==> fld_keeps(m, ts, os, #[trigger] at(ts, i), off, un, fuel)
}

/// The 8 bytes at `off` are, if all there, a pointer with provenance.
pub open spec fn ptr8(bs: Seq<AB>, off: nat) -> bool { off + 8 <= bs.len() && (dec_pv(bs.subrange(off as int, (off + 8) as int)) matches Some(p) ==> p.prov is Some) }

/// In `y` each of them is as it was or uninitialised.
pub open spec fn same8(bs: Seq<AB>, y: Seq<AB>, off: nat) -> bool { y.len() == bs.len() && forall|i: int| off <= i < off + 8 ==> #[trigger] y[i] is Un || y[i] == bs[i] }

proof fn lemma_pv_same(bs: Seq<AB>)
    requires dec_pv(bs) matches Some(p) && p.prov is Some,
    ensures enc_pv(dec_pv(bs)->Some_0) =~= bs,
{
    let p = dec_pv(bs)->Some_0;
    lemma_dec(bs);
    crate::sem_eff_kept::lemma_kept_pv(bs);
    lemma_enc(p.addr, 8, p.prov);
    let y = enc_pv(p);
    assert forall|i: int| 0 <= i < bs.len() implies y[i] == bs[i] by { assert(crate::sem_eff_kept::kept1(bs[i], y[i])); assert(bs[i]->By_1 == p.prov); }
}

/// A part laid over, clear of the 8 bytes or with all of them.
proof fn lemma_over8(bs: Seq<AB>, acc: Seq<AB>, o: nat, x: Seq<AB>, off: nat)
    requires
        same8(bs, acc, off), off + 8 <= bs.len(), o + x.len() <= bs.len(),
        clear(off, o, x.len()) || o <= off && off + 8 <= o + x.len() && same8(part(bs, o, x.len()), x, (off - o) as nat),
    ensures same8(bs, over(acc, o, x), off),
{
    let y = over(acc, o, x);
    assert forall|i: int| off <= i < off + 8 implies #[trigger] y[i] is Un || y[i] == bs[i] by {
        if clear(off, o, x.len()) { assert(y[i] == acc[i]); } else { assert(y[i] == x[i - o]); assert(part(bs, o, x.len())[i - o] == bs[i]); }
    }
}

proof fn lemma_part8(bs: Seq<AB>, o: nat, z: nat, off: nat)
    requires ptr8(bs, off), o <= off, off + 8 <= o + z, o + z <= bs.len(),
    ensures ptr8(part(bs, o, z), (off - o) as nat),
{
    assert(part(bs, o, z).subrange(off - o, off - o + 8) =~= bs.subrange(off as int, (off + 8) as int));
}

/// **What the check says.**
pub proof fn lemma_keeps(m: MirCrate, t: Ty, bs: Seq<AB>, off: nat, fuel: nat, un: bool, g: nat)
    requires keeps(m, t, off, un, g), ptr8(bs, off),
    ensures norm(m, t, bs, fuel) matches Ok(y) ==> same8(bs, y, off),
    decreases fuel, 0nat, 0nat,
{
    lemma_norm_len(m, t, bs, fuel);
    if norm(m, t, bs, fuel) is Ok {
        let (f, h) = ((fuel - 1) as nat, (g - 1) as nat);
        match rigid(m, t)->Some_0 {
            RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) => { lemma_keeps_ptr(m, t, bs, off); },
            RigidTy::FnPtr(_) => { assert(bs.subrange(0, 8) =~= bs) by { lemma_dec(bs); } lemma_pv_same(bs); },
            RigidTy::Pat(b, _) => { lemma_keeps(m, b, bs, off, f, un, h); },
            RigidTy::Array(_, _) => {
                let (e, z) = elem(m, t)->Some_0;
                lemma_keeps_elems(m, e, z, bs, off, f, arr_len(m, t)->Some_0, un, h);
            },
            RigidTy::Tuple(_) | RigidTy::Closure(_, _) => {
                let ts = fld_tys(m, t, 0)->Some_0;
                lemma_keeps_flds(m, ts, offs_of(layout(m, t)->Some_0.fields)->Some_0, bs, off, f, ts.len(), un, h);
            },
            RigidTy::Adt(_, _) => {
                if !(adt_row(m, t)->Some_0.kind is Union) {
                    let l = layout(m, t)->Some_0;
                    let k = active(m, t, bs)->Ok_0;
                    assert(at(adt_row(m, t)->Some_0.variants@, k as int) == k);
                    assert(var_keeps(m, t, l, k, off, un, h));
                    let (ts, os) = (fld_tys(m, t, k)->Some_0, var_offs(l, k)->Some_0);
                    lemma_keeps_flds(m, ts, os, bs, off, f, ts.len(), un, h);
                    let x = norm_flds(m, ts, os, bs, f, ts.len())->Ok_0;
                    if let Ok(Some((o, n, v))) = tag_of(m, t, k) {
                        lemma_enc(v, n, None);
                        let u = over(x, o, enc(v, n, None));
                        assert forall|i: int| off <= i < off + 8 implies #[trigger] u[i] is Un || u[i] == bs[i] by { assert(u[i] == x[i]); }
                    }
                }
            },
            _ => {},
        }
    }
}

proof fn lemma_keeps_ptr(m: MirCrate, t: Ty, bs: Seq<AB>, off: nat)
    requires off == 0 || off == 8 && !(pointee(m, t) matches Some(p) && counts(m, p)), ptr8(bs, off),
    ensures norm_ptr(m, t, bs) matches Ok(y) ==> same8(bs, y, off),
{
    if let Ok(y) = norm_ptr(m, t, bs) {
        let (a, b) = (part(bs, 0, 8), part(bs, 8, 8));
        let (p, d) = (dec_pv(a)->Some_0, dec_pv(b)->Some_0);
        lemma_enc(p.addr, 8, p.prov);
        lemma_enc(d.addr, 8, d.prov);
        let w = wide(m, t) == Some(true);
        lemma_enc(d.addr, 8, None);
        assert(y.len() == bs.len());
        if off == 0 { lemma_pv_same(a); } else { assert(w); assert(y == enc_pv(p) + enc_pv(d)); lemma_pv_same(b); }
        assert forall|i: int| off <= i < off + 8 implies #[trigger] y[i] is Un || y[i] == bs[i] by {
            if off == 0 { assert(y[i] == enc_pv(p)[i]); assert(a[i] == bs[i]); } else { assert(y[i] == enc_pv(d)[i - 8]); assert(b[i - 8] == bs[i]); }
        }
    }
}

proof fn lemma_keeps_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, off: nat, fuel: nat, n: nat, un: bool, g: nat)
    requires forall|i: int| 0 <= i < ts.len() ==> fld_keeps(m, ts, os, #[trigger] at(ts, i), off, un, g), ptr8(bs, off),
    ensures norm_flds(m, ts, os, bs, fuel, n) matches Ok(y) ==> same8(bs, y, off),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_flds(m, ts, os, bs, fuel, n) is Ok {
        let k = (n - 1) as nat;
        lemma_keeps_flds(m, ts, os, bs, off, fuel, k, un, g);
        assert(at(ts, k as int) == k);
        assert(fld_keeps(m, ts, os, k, off, un, g));
        let (o, z) = (off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0);
        lemma_norm_len(m, ts[k as int], part(bs, o, z), fuel);
        if !clear(off, o, z) {
            lemma_part8(bs, o, z, off);
            lemma_keeps(m, ts[k as int], part(bs, o, z), (off - o) as nat, fuel, un, g);
        }
        lemma_over8(bs, norm_flds(m, ts, os, bs, fuel, k)->Ok_0, o, norm(m, ts[k as int], part(bs, o, z), fuel)->Ok_0, off);
    }
}

/// The element at stride `z` that has byte `off` is number `off / z`.
pub proof fn lemma_which(k: nat, z: nat, off: nat)
    requires z > 0, off % z + 8 <= z,
    ensures k * z >= 0, (k + 1) * z == k * z + z, !clear(off, (k * z) as nat, z) ==> k * z <= off && off + 8 <= k * z + z && off - k * z == off % z,
{
    let j = off / z;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(off as int, z as int);
    assert(z * j == j * z && (k + 1) * z == k * z + z && k * z >= 0) by (nonlinear_arith);
    if k < j { assert(k * z + z <= j * z) by (nonlinear_arith) requires k + 1 <= j, z > 0; }
    if k > j { assert(j * z + z <= k * z) by (nonlinear_arith) requires j + 1 <= k, z > 0; }
}

proof fn lemma_keeps_elems(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, off: nat, fuel: nat, n: nat, un: bool, g: nat)
    requires z > 0, off % z + 8 <= z, keeps(m, e, off % z, un, g), ptr8(bs, off),
    ensures norm_elems(m, e, z, bs, fuel, n) matches Ok(y) ==> same8(bs, y, off),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_elems(m, e, z, bs, fuel, n) is Ok {
        let k = (n - 1) as nat;
        lemma_keeps_elems(m, e, z, bs, off, fuel, k, un, g);
        lemma_which(k, z, off);
        let o = (k * z) as nat;
        lemma_norm_len(m, e, part(bs, o, z), fuel);
        if !clear(off, o, z) {
            lemma_part8(bs, o, z, off);
            lemma_keeps(m, e, part(bs, o, z), off % z, fuel, un, g);
        }
        lemma_over8(bs, norm_elems(m, e, z, bs, fuel, k)->Ok_0, o, norm(m, e, part(bs, o, z), fuel)->Ok_0, off);
    }
}

/// Of the 8 bytes at `off`, those there are parts of one pointer, or of none.
pub open spec fn one8(y: Seq<AB>, off: nat) -> bool {
    forall|i: int, j: int| off <= i < off + 8 && off <= j < off + 8 && i < y.len() && j < y.len() && y[i] is By && y[j] is By ==> (#[trigger] y[i])->By_1 == (#[trigger] y[j])->By_1
}

proof fn lemma_over_one(acc: Seq<AB>, o: nat, x: Seq<AB>, off: nat)
    requires one8(acc, off), o + x.len() <= acc.len(), clear(off, o, x.len()) || o <= off && off + 8 <= o + x.len() && one8(x, (off - o) as nat),
    ensures one8(over(acc, o, x), off),
{
    let y = over(acc, o, x);
    assert forall|i: int, j: int| off <= i < off + 8 && off <= j < off + 8 && i < y.len() && j < y.len() && y[i] is By && y[j] is By implies (#[trigger] y[i])->By_1 == (#[trigger] y[j])->By_1 by {
        if clear(off, o, x.len()) { assert(y[i] == acc[i] && y[j] == acc[j]); } else { assert(y[i] == x[i - o] && y[j] == x[j - o]); }
    }
}

/// **What a typed copy makes at an offset where the type has a pointer, unions aside, is no mixture.**
pub proof fn lemma_lone(m: MirCrate, t: Ty, bs: Seq<AB>, off: nat, fuel: nat, g: nat)
    requires keeps(m, t, off, false, g),
    ensures norm(m, t, bs, fuel) matches Ok(y) ==> one8(y, off),
    decreases fuel, 0nat, 0nat,
{
    lemma_norm_len(m, t, bs, fuel);
    if norm(m, t, bs, fuel) is Ok {
        let (f, h) = ((fuel - 1) as nat, (g - 1) as nat);
        match rigid(m, t)->Some_0 {
            RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) => {
                let (p, d) = (dec_pv(part(bs, 0, 8))->Some_0, dec_pv(part(bs, 8, 8))->Some_0);
                lemma_enc(p.addr, 8, p.prov);
                lemma_enc(d.addr, 8, d.prov);
                let y = norm_ptr(m, t, bs)->Ok_0;
                assert(forall|i: int| 0 <= i < 8 ==> y[i] == enc_pv(p)[i]);
                assert(off == 8 && wide(m, t) == Some(true) ==> forall|i: int| 8 <= i < 16 ==> y[i] == enc_pv(d)[i - 8]);
            },
            RigidTy::FnPtr(_) => { let p = dec_pv(bs)->Some_0; lemma_enc(p.addr, 8, p.prov); },
            RigidTy::Pat(b, _) => { lemma_lone(m, b, bs, off, f, h); },
            RigidTy::Array(_, _) => {
                let (e, z) = elem(m, t)->Some_0;
                lemma_lone_elems(m, e, z, bs, off, f, arr_len(m, t)->Some_0, h);
            },
            RigidTy::Tuple(_) | RigidTy::Closure(_, _) => {
                let ts = fld_tys(m, t, 0)->Some_0;
                lemma_lone_flds(m, ts, offs_of(layout(m, t)->Some_0.fields)->Some_0, bs, off, f, ts.len(), h);
            },
            RigidTy::Adt(_, _) => {
                let l = layout(m, t)->Some_0;
                let k = active(m, t, bs)->Ok_0;
                assert(at(adt_row(m, t)->Some_0.variants@, k as int) == k);
                assert(var_keeps(m, t, l, k, off, false, h));
                let (ts, os) = (fld_tys(m, t, k)->Some_0, var_offs(l, k)->Some_0);
                lemma_lone_flds(m, ts, os, bs, off, f, ts.len(), h);
                let x = norm_flds(m, ts, os, bs, f, ts.len())->Ok_0;
                lemma_norm_flds_len(m, ts, os, bs, f, ts.len());
                if let Ok(Some((o, n, v))) = tag_of(m, t, k) {
                    lemma_enc(v, n, None);
                    lemma_over_one(x, o, enc(v, n, None), off);
                }
            },
            _ => {},
        }
    }
}

proof fn lemma_lone_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, off: nat, fuel: nat, n: nat, g: nat)
    requires forall|i: int| 0 <= i < ts.len() ==> fld_keeps(m, ts, os, #[trigger] at(ts, i), off, false, g),
    ensures norm_flds(m, ts, os, bs, fuel, n) matches Ok(y) ==> one8(y, off),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_flds(m, ts, os, bs, fuel, n) is Ok {
        let k = (n - 1) as nat;
        lemma_lone_flds(m, ts, os, bs, off, fuel, k, g);
        lemma_norm_flds_len(m, ts, os, bs, fuel, k);
        assert(at(ts, k as int) == k);
        assert(fld_keeps(m, ts, os, k, off, false, g));
        let (o, z) = (off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0);
        lemma_norm_len(m, ts[k as int], part(bs, o, z), fuel);
        if !clear(off, o, z) { lemma_lone(m, ts[k as int], part(bs, o, z), (off - o) as nat, fuel, g); }
        lemma_over_one(norm_flds(m, ts, os, bs, fuel, k)->Ok_0, o, norm(m, ts[k as int], part(bs, o, z), fuel)->Ok_0, off);
    }
}

proof fn lemma_lone_elems(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, off: nat, fuel: nat, n: nat, g: nat)
    requires z > 0, off % z + 8 <= z, keeps(m, e, off % z, false, g),
    ensures norm_elems(m, e, z, bs, fuel, n) matches Ok(y) ==> one8(y, off),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_elems(m, e, z, bs, fuel, n) is Ok {
        let k = (n - 1) as nat;
        lemma_lone_elems(m, e, z, bs, off, fuel, k, g);
        lemma_norm_elems_len(m, e, z, bs, fuel, k);
        lemma_which(k, z, off);
        let o = (k * z) as nat;
        lemma_norm_len(m, e, part(bs, o, z), fuel);
        if !clear(off, o, z) { lemma_lone(m, e, part(bs, o, z), off % z, fuel, g); }
        lemma_over_one(norm_elems(m, e, z, bs, fuel, k)->Ok_0, o, norm(m, e, part(bs, o, z), fuel)->Ok_0, off);
    }
}

/// `x` is what a typed copy makes.
pub open spec fn came(m: MirCrate, x: EV) -> bool { exists|u: Seq<AB>| #[trigger] tnorm(m, x.ty, u) == Ok::<Seq<AB>, Er>(x.bs) }

/// A value read is.
pub proof fn thm_came(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    ensures get(m, e, mem, pl) matches Ok(x) ==> came(m, x) && x.ty == pl.ty,
{
    if let Ok(x) = get(m, e, mem, pl) {
        let (n, al) = szal(m, pl.ty)->Some_0;
        let bs = load(e.strict, mem, pl.p, n, al)->Ok_0;
        let y = tnorm(m, pl.ty, bs)->Ok_0;
        let u = if e.num is Some && stripped(bs, y) { as_nums(bs, y, (e.num->Some_0)(mem, pl.p)) } else { bs };
        assert(tnorm(m, x.ty, u) == Ok::<Seq<AB>, Er>(x.bs));
    }
}

/// **The same of a typed read with chosen numbers.**
pub proof fn thm_keeps(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, off: nat, un: bool, g: nat)
    requires
        keeps(m, pl.ty, off, un, g), szal(m, pl.ty) matches Some((n, al)) ==> (load(e.strict, mem, pl.p, n, al) matches Ok(bs) ==> ptr8(bs, off)),
    ensures get(m, e, mem, pl) matches Ok(v) ==> same8(load(e.strict, mem, pl.p, szal(m, pl.ty)->Some_0.0, szal(m, pl.ty)->Some_0.1)->Ok_0, v.bs, off),
{
    if get(m, e, mem, pl) is Ok {
        let (n, al) = szal(m, pl.ty)->Some_0;
        let bs = load(e.strict, mem, pl.p, n, al)->Ok_0;
        let x = tnorm(m, pl.ty, bs)->Ok_0;
        lemma_keeps(m, pl.ty, bs, off, tfuel(m), un, g);
        if let Some(f) = e.num {
            if stripped(bs, x) {
                let u = as_nums(bs, x, f(mem, pl.p));
                assert forall|i: int| off <= i < off + 8 implies #[trigger] u[i] == bs[i] by { assert(x[i] is Un || x[i] == bs[i]); }
                assert(u.subrange(off as int, (off + 8) as int) =~= bs.subrange(off as int, (off + 8) as int));
                lemma_keeps(m, pl.ty, u, off, tfuel(m), un, g);
                let y = tnorm(m, pl.ty, u)->Ok_0;
                assert forall|i: int| off <= i < off + 8 implies #[trigger] y[i] is Un || y[i] == bs[i] by { assert(u[i] == bs[i]); }
            }
        }
    }
}

// ---- decided ----

pub fn x_clear(off: usize, o: usize, z: usize) -> (r: bool)
    ensures r ==> clear(off as nat, o as nat, z as nat),
{
    z == 0 || (o >= 8 && off <= o - 8) || (off >= z && o <= off - z)
}

fn x_flds(c: &Cx, ts: &Vec<Ty>, os: &Vec<MachineSize>, off: usize, un: bool, fuel: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> forall|i: int| 0 <= i < ts@.len() ==> fld_keeps(*c.m, ts@, os@, #[trigger] at(ts@, i), off as nat, un, fuel as nat),
    decreases fuel, 1nat,
{
    let mut i: usize = 0;
    while i < ts.len()
        invariant cx_ok(*c), i <= ts@.len(), forall|j: int| 0 <= j < i ==> fld_keeps(*c.m, ts@, os@, #[trigger] at(ts@, j), off as nat, un, fuel as nat),
        decreases ts@.len() - i,
    {
        let ok = match (x_off_at(os, i), x_szal(c, ts[i])) {
            (Some(o), Some((z, _))) => x_clear(off, o, z) || (o <= off && z >= 8 && off - o <= z - 8 && x_keeps(c, ts[i], off - o, un, fuel)),
            _ => false,
        };
        if !ok { return false; }
        i += 1;
    }
    true
}

fn x_vars(c: &Cx, t: Ty, l: &LayoutShape, vs: &Vec<AdtVariant>, off: usize, un: bool, fuel: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> forall|k: int| 0 <= k < vs@.len() ==> var_keeps(*c.m, t, *l, #[trigger] at(vs@, k), off as nat, un, fuel as nat),
    decreases fuel, 2nat,
{
    let mut k: usize = 0;
    while k < vs.len()
        invariant cx_ok(*c), k <= vs@.len(), forall|j: int| 0 <= j < k ==> var_keeps(*c.m, t, *l, #[trigger] at(vs@, j), off as nat, un, fuel as nat),
        decreases vs@.len() - k,
    {
        if let (Some(ts), Some(os)) = (x_fld_tys(c, t, k), x_var_offs(l, k)) { if !x_flds(c, ts, os, off, un, fuel) { return false; } }
        k += 1;
    }
    true
}

/// `keeps`; false may only be too little fuel.
pub fn x_keeps(c: &Cx, t: Ty, off: usize, un: bool, fuel: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> keeps(*c.m, t, off as nat, un, fuel as nat),
    decreases fuel, 0nat,
{
    if fuel == 0 || x_prim(c, t).is_some() { return false; }
    match x_rigid(c, t) {
        Some(RigidTy::Ref(_, p, _)) | Some(RigidTy::RawPtr(p, _)) => off == 0 || off == 8 && !x_counts(c, *p),
        Some(RigidTy::FnPtr(_)) => off == 0,
        Some(RigidTy::Pat(b, _)) => x_keeps(c, *b, off, un, fuel - 1),
        Some(RigidTy::Array(_, _)) => match x_elem(c, t) { Some((e, z)) => z >= 8 && off % z <= z - 8 && x_keeps(c, e, off % z, un, fuel - 1), None => false },
        Some(RigidTy::Tuple(_)) | Some(RigidTy::Closure(_, _)) => match (x_fld_tys(c, t, 0), x_layout(c, t)) {
            (Some(ts), Some(l)) => match x_offs_of(&l.fields) { Some(os) => x_flds(c, ts, os, off, un, fuel - 1), None => false },
            _ => false,
        },
        Some(RigidTy::Adt(_, _)) => match (x_row(c, t), x_layout(c, t)) {
            (Some(a), Some(l)) => if matches!(a.kind, AdtKind::Union) { un } else {
                (match x_tag_at(l) { Some((o, n, _)) => x_clear(off, o, n), None => true }) && x_vars(c, t, l, &a.variants, off, un, fuel - 1)
            },
            _ => false,
        },
        _ => false,
    }
}

} // verus!
