//! Where a type has no pointer: a typed copy (`sem_eff_ty::norm`) of a value of type `t` leaves 8 bytes at an offset that have no provenance, whatever the other fields are.
//! `x_bare` decides it on the dump. For `x86::ef_load`: the length in a `Vec` is a number once the `Vec` was read, though its pointer is not.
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
#[cfg(verus_keep_ghost)]
use crate::sem_eff_noptr::{lemma_noptr, no_prov, noptr};
use crate::sem_eff_noptr::x_noptr;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_whole8::{at, clear, lemma_which};
use crate::sem_eff_whole8::x_clear;
use vstd::prelude::*;

verus! {

/// Field `i` has none of the 8 bytes at `off`, or no pointer, or has them all and no pointer there.
pub open spec fn fld_bare(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, i: nat, off: nat, fuel: nat) -> bool
    decreases fuel, 1nat,
{
    (off_at(os, i), szal(m, ts[i as int])) matches (Some(o), Some((z, _)))
        && (clear(off, o, z) || noptr(m, ts[i as int], fuel) || o <= off && off + 8 <= o + z && bare(m, ts[i as int], (off - o) as nat, fuel))
}

pub open spec fn bare(m: MirCrate, t: Ty, off: nat, fuel: nat) -> bool
    decreases fuel, 0nat,
{
    if fuel == 0 { false } else {
        let f = (fuel - 1) as nat;
        noptr(m, t, fuel) || prim(m, t) is None && match rigid(m, t) {
            Some(RigidTy::Ref(_, p, _)) | Some(RigidTy::RawPtr(p, _)) => off == 8 && counts(m, p),
            Some(RigidTy::Pat(b, _)) => bare(m, b, off, f),
            Some(RigidTy::Array(_, _)) => elem(m, t) matches Some((e, z)) && z > 0 && off % z + 8 <= z && bare(m, e, off % z, f),
            Some(RigidTy::Tuple(_)) | Some(RigidTy::Closure(_, _)) => (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) matches (Some(ts), Some(os))
                && forall|i: int| 0 <= i < ts.len() ==> fld_bare(m, ts, os, #[trigger] at(ts, i), off, f),
            Some(RigidTy::Adt(_, _)) => adt_row(m, t) matches Some(a) && layout(m, t) matches Some(l) && !(a.kind is Union)
                && forall|k: int| 0 <= k < a.variants@.len() ==> var_bare(m, t, l, #[trigger] at(a.variants@, k), off, f),
            _ => false,
        }
    }
}

pub open spec fn var_bare(m: MirCrate, t: Ty, l: LayoutShape, k: nat, off: nat, fuel: nat) -> bool
    decreases fuel, 2nat,
{
    (fld_tys(m, t, k), var_offs(l, k)) matches (Some(ts), Some(os)) ==> forall|i: int| 0 <= i < ts.len() ==> fld_bare(m, ts, os, #[trigger] at(ts, i), off, fuel)
}

/// The 8 bytes at `off` have no provenance.
pub open spec fn none8(y: Seq<AB>, off: nat) -> bool { forall|i: int| off <= i < off + 8 && i < y.len() ==> !has_prov(#[trigger] y[i]) }

/// **What the check says.**
pub proof fn lemma_bare(m: MirCrate, t: Ty, bs: Seq<AB>, off: nat, fuel: nat, g: nat)
    requires bare(m, t, off, g),
    ensures norm(m, t, bs, fuel) matches Ok(y) ==> none8(y, off),
    decreases fuel, 0nat, 0nat,
{
    if noptr(m, t, g) { lemma_noptr(m, t, bs, fuel, g); } else if norm(m, t, bs, fuel) is Ok {
        let (f, h) = ((fuel - 1) as nat, (g - 1) as nat);
        match rigid(m, t)->Some_0 {
            RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) => {
                let (a, d) = (dec_pv(part(bs, 0, 8))->Some_0, dec_pv(part(bs, 8, 8))->Some_0);
                lemma_enc(a.addr, 8, a.prov);
                lemma_enc(d.addr, 8, None);
                let y = norm_ptr(m, t, bs)->Ok_0;
                assert(wide(m, t) == Some(true) ==> y == enc_pv(a) + enc_pv(word(d.addr)));
            },
            RigidTy::Pat(b, _) => { lemma_bare(m, b, bs, off, f, h); },
            RigidTy::Array(_, _) => {
                let (e, z) = elem(m, t)->Some_0;
                lemma_bare_elems(m, e, z, bs, off, f, arr_len(m, t)->Some_0, h);
            },
            RigidTy::Tuple(_) | RigidTy::Closure(_, _) => {
                let ts = fld_tys(m, t, 0)->Some_0;
                lemma_bare_flds(m, ts, offs_of(layout(m, t)->Some_0.fields)->Some_0, bs, off, f, ts.len(), h);
            },
            RigidTy::Adt(_, _) => {
                let l = layout(m, t)->Some_0;
                let k = active(m, t, bs)->Ok_0;
                assert(at(adt_row(m, t)->Some_0.variants@, k as int) == k);
                assert(var_bare(m, t, l, k, off, h));
                let (ts, os) = (fld_tys(m, t, k)->Some_0, var_offs(l, k)->Some_0);
                lemma_bare_flds(m, ts, os, bs, off, f, ts.len(), h);
                if let Ok(Some((_, n, v))) = tag_of(m, t, k) { lemma_enc(v, n, None); }
            },
            _ => {},
        }
    }
}

proof fn lemma_bare_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, off: nat, fuel: nat, n: nat, g: nat)
    requires forall|i: int| 0 <= i < ts.len() ==> fld_bare(m, ts, os, #[trigger] at(ts, i), off, g),
    ensures norm_flds(m, ts, os, bs, fuel, n) matches Ok(y) ==> none8(y, off),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_flds(m, ts, os, bs, fuel, n) is Ok {
        let k = (n - 1) as nat;
        lemma_bare_flds(m, ts, os, bs, off, fuel, k, g);
        assert(at(ts, k as int) == k);
        assert(fld_bare(m, ts, os, k, off, g));
        let (o, z) = (off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0);
        lemma_norm_len(m, ts[k as int], part(bs, o, z), fuel);
        if noptr(m, ts[k as int], g) { lemma_noptr(m, ts[k as int], part(bs, o, z), fuel, g); } else if !clear(off, o, z) { lemma_bare(m, ts[k as int], part(bs, o, z), (off - o) as nat, fuel, g); }
        lemma_over_none(norm_flds(m, ts, os, bs, fuel, k)->Ok_0, o, norm(m, ts[k as int], part(bs, o, z), fuel)->Ok_0, off);
    }
}

proof fn lemma_over_none(acc: Seq<AB>, o: nat, x: Seq<AB>, off: nat)
    requires none8(acc, off), clear(off, o, x.len()) || no_prov(x) || o <= off && off + 8 <= o + x.len() && none8(x, (off - o) as nat),
    ensures none8(over(acc, o, x), off),
{
    let y = over(acc, o, x);
    assert forall|i: int| off <= i < off + 8 && i < y.len() implies !has_prov(#[trigger] y[i]) by { if o <= i < o + x.len() { assert(y[i] == x[i - o]); } else { assert(y[i] == acc[i]); } }
}

proof fn lemma_bare_elems(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, off: nat, fuel: nat, n: nat, g: nat)
    requires z > 0, off % z + 8 <= z, bare(m, e, off % z, g),
    ensures norm_elems(m, e, z, bs, fuel, n) matches Ok(y) ==> none8(y, off),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_elems(m, e, z, bs, fuel, n) is Ok {
        let k = (n - 1) as nat;
        lemma_bare_elems(m, e, z, bs, off, fuel, k, g);
        lemma_which(k, z, off);
        let o = (k * z) as nat;
        lemma_norm_len(m, e, part(bs, o, z), fuel);
        lemma_bare(m, e, part(bs, o, z), off % z, fuel, g);
        lemma_over_none(norm_elems(m, e, z, bs, fuel, k)->Ok_0, o, norm(m, e, part(bs, o, z), fuel)->Ok_0, off);
    }
}

/// The same of any value that a typed copy made.
pub proof fn lemma_came_bare(m: MirCrate, x: EV, off: nat, g: nat)
    requires bare(m, x.ty, off, g), crate::sem_eff_whole8::came(m, x),
    ensures none8(x.bs, off),
{
    let u = choose|u: Seq<AB>| #[trigger] tnorm(m, x.ty, u) == Ok::<Seq<AB>, Er>(x.bs);
    lemma_bare(m, x.ty, u, off, tfuel(m), g);
}

/// **The same of a typed read with chosen numbers.**
pub proof fn thm_bare(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, off: nat, g: nat)
    requires bare(m, pl.ty, off, g),
    ensures get(m, e, mem, pl) matches Ok(v) ==> none8(v.bs, off),
{
    if get(m, e, mem, pl) is Ok {
        let (n, al) = szal(m, pl.ty)->Some_0;
        let bs = load(e.strict, mem, pl.p, n, al)->Ok_0;
        let x = tnorm(m, pl.ty, bs)->Ok_0;
        lemma_bare(m, pl.ty, bs, off, tfuel(m), g);
        if let Some(f) = e.num { lemma_bare(m, pl.ty, as_nums(bs, x, f(mem, pl.p)), off, tfuel(m), g); }
    }
}

// ---- decided ----

fn x_flds(c: &Cx, ts: &Vec<Ty>, os: &Vec<MachineSize>, off: usize, fuel: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> forall|i: int| 0 <= i < ts@.len() ==> fld_bare(*c.m, ts@, os@, #[trigger] at(ts@, i), off as nat, fuel as nat),
    decreases fuel, 1nat,
{
    let mut i: usize = 0;
    while i < ts.len()
        invariant cx_ok(*c), i <= ts@.len(), forall|j: int| 0 <= j < i ==> fld_bare(*c.m, ts@, os@, #[trigger] at(ts@, j), off as nat, fuel as nat),
        decreases ts@.len() - i,
    {
        let ok = match (x_off_at(os, i), x_szal(c, ts[i])) {
            (Some(o), Some((z, _))) => x_clear(off, o, z) || x_noptr(c, ts[i], fuel) || (o <= off && z >= 8 && off - o <= z - 8 && x_bare(c, ts[i], off - o, fuel)),
            _ => false,
        };
        if !ok { return false; }
        i += 1;
    }
    true
}

fn x_vars(c: &Cx, t: Ty, l: &LayoutShape, vs: &Vec<AdtVariant>, off: usize, fuel: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> forall|k: int| 0 <= k < vs@.len() ==> var_bare(*c.m, t, *l, #[trigger] at(vs@, k), off as nat, fuel as nat),
    decreases fuel, 2nat,
{
    let mut k: usize = 0;
    while k < vs.len()
        invariant cx_ok(*c), k <= vs@.len(), forall|j: int| 0 <= j < k ==> var_bare(*c.m, t, *l, #[trigger] at(vs@, j), off as nat, fuel as nat),
        decreases vs@.len() - k,
    {
        if let (Some(ts), Some(os)) = (x_fld_tys(c, t, k), x_var_offs(l, k)) { if !x_flds(c, ts, os, off, fuel) { return false; } }
        k += 1;
    }
    true
}

/// `bare`; false may only be too little fuel.
pub fn x_bare(c: &Cx, t: Ty, off: usize, fuel: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> bare(*c.m, t, off as nat, fuel as nat),
    decreases fuel, 0nat,
{
    if fuel == 0 { return false; }
    if x_noptr(c, t, fuel) { return true; }
    if x_prim(c, t).is_some() { return false; }
    match x_rigid(c, t) {
        Some(RigidTy::Ref(_, p, _)) | Some(RigidTy::RawPtr(p, _)) => off == 8 && x_counts(c, *p),
        Some(RigidTy::Pat(b, _)) => x_bare(c, *b, off, fuel - 1),
        Some(RigidTy::Array(_, _)) => match x_elem(c, t) { Some((e, z)) => z >= 8 && off % z <= z - 8 && x_bare(c, e, off % z, fuel - 1), None => false },
        Some(RigidTy::Tuple(_)) | Some(RigidTy::Closure(_, _)) => match (x_fld_tys(c, t, 0), x_layout(c, t)) {
            (Some(ts), Some(l)) => match x_offs_of(&l.fields) { Some(os) => x_flds(c, ts, os, off, fuel - 1), None => false },
            _ => false,
        },
        Some(RigidTy::Adt(_, _)) => match (x_row(c, t), x_layout(c, t)) {
            (Some(a), Some(l)) => if matches!(a.kind, AdtKind::Union) { false } else {
                x_vars(c, t, l, &a.variants, off, fuel - 1)
            },
            _ => false,
        },
        _ => false,
    }
}

} // verus!
