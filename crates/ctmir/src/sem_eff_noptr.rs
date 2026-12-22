//! Types without a pointer in them: a value read at one (`sem_eff_ty::norm`) has no byte with provenance. `x_noptr` decides it on the dump, for `x86::ef_load`.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::lemma_enc;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_xt::cx_ok;
use crate::sem_eff_xt::{x_prim, x_rigid, x_row, x_upvars, Cx};
use vstd::prelude::*;

verus! {

/// Integers, and arrays, tuples, structs and enums of them. A union keeps what is in it, pointers too, and is not one.
pub open spec fn noptr(m: MirCrate, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    if fuel == 0 { false } else {
        let f = (fuel - 1) as nat;
        prim(m, t) is Some || match rigid(m, t) {
            Some(RigidTy::FnDef(_, _)) | Some(RigidTy::Never) => true,
            Some(RigidTy::Pat(b, _)) => noptr(m, b, f),
            Some(RigidTy::Array(e, _)) => noptr(m, e, f),
            Some(RigidTy::Tuple(ts)) => forall|i: int| 0 <= i < ts@.len() ==> noptr(m, #[trigger] ts@[i], f),
            Some(RigidTy::Closure(_, g)) => upvars(m, g) matches Some(ts) && forall|i: int| 0 <= i < ts.len() ==> noptr(m, #[trigger] ts[i], f),
            Some(RigidTy::Adt(_, _)) => adt_row(m, t) matches Some(a) && !(a.kind is Union)
                && forall|k: int, i: int| 0 <= k < a.variants@.len() && 0 <= i < a.variants@[k].fields@.len() ==> noptr(m, #[trigger] a.variants@[k].fields@[i], f),
            _ => false,
        }
    }
}

pub open spec fn no_prov(y: Seq<AB>) -> bool { forall|i: int| 0 <= i < y.len() ==> !has_prov(#[trigger] y[i]) }

/// **A value of such a type has no provenance.**
pub proof fn lemma_noptr(m: MirCrate, t: Ty, bs: Seq<AB>, fuel: nat, g: nat)
    requires noptr(m, t, g),
    ensures norm(m, t, bs, fuel) matches Ok(y) ==> no_prov(y),
    decreases fuel, 0nat, 0nat,
{
    if norm(m, t, bs, fuel) is Ok {
        let (f, h) = ((fuel - 1) as nat, (g - 1) as nat);
        if prim(m, t) is Some { lemma_enc(dec(bs)->Some_0, bs.len(), None); } else {
            match rigid(m, t)->Some_0 {
                RigidTy::Pat(b, _) => { lemma_noptr(m, b, bs, f, h); },
                RigidTy::Array(e, _) => { lemma_noptr_elems(m, e, elem(m, t)->Some_0.1, bs, f, arr_len(m, t)->Some_0, h); },
                RigidTy::Tuple(_) | RigidTy::Closure(_, _) => {
                    let ts = fld_tys(m, t, 0)->Some_0;
                    lemma_noptr_flds(m, ts, offs_of(layout(m, t)->Some_0.fields)->Some_0, bs, f, ts.len(), h);
                },
                RigidTy::Adt(_, _) => {
                    let k = active(m, t, bs)->Ok_0;
                    let (ts, os) = (fld_tys(m, t, k)->Some_0, var_offs(layout(m, t)->Some_0, k)->Some_0);
                    assert forall|i: int| 0 <= i < ts.len() implies noptr(m, #[trigger] ts[i], h) by { assert(ts[i] == adt_row(m, t)->Some_0.variants@[k as int].fields@[i]); }
                    lemma_noptr_flds(m, ts, os, bs, f, ts.len(), h);
                    if let Ok(Some((_, n, v))) = tag_of(m, t, k) { lemma_enc(v, n, None); }
                },
                _ => {},
            }
        }
    }
}

proof fn lemma_noptr_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, n: nat, g: nat)
    requires forall|i: int| 0 <= i < ts.len() ==> noptr(m, #[trigger] ts[i], g),
    ensures norm_flds(m, ts, os, bs, fuel, n) matches Ok(y) ==> no_prov(y),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_flds(m, ts, os, bs, fuel, n) is Ok {
        let k = (n - 1) as nat;
        lemma_noptr_flds(m, ts, os, bs, fuel, k, g);
        lemma_noptr(m, ts[k as int], part(bs, off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0), fuel, g);
    }
}

proof fn lemma_noptr_elems(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, n: nat, g: nat)
    requires noptr(m, e, g),
    ensures norm_elems(m, e, z, bs, fuel, n) matches Ok(y) ==> no_prov(y),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_elems(m, e, z, bs, fuel, n) is Ok {
        lemma_noptr_elems(m, e, z, bs, fuel, (n - 1) as nat, g);
        lemma_noptr(m, e, part(bs, ((n - 1) * z) as nat, z), fuel, g);
    }
}

/// The same of a read with chosen numbers.
pub proof fn thm_noptr(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, g: nat)
    requires noptr(m, pl.ty, g),
    ensures get(m, e, mem, pl) matches Ok(v) ==> no_prov(v.bs),
{
    if get(m, e, mem, pl) is Ok {
        let (n, al) = szal(m, pl.ty)->Some_0;
        let bs = load(e.strict, mem, pl.p, n, al)->Ok_0;
        let x = tnorm(m, pl.ty, bs)->Ok_0;
        lemma_noptr(m, pl.ty, bs, tfuel(m), g);
        if let Some(f) = e.num { lemma_noptr(m, pl.ty, as_nums(bs, x, f(mem, pl.p)), tfuel(m), g); }
    }
}

fn x_noptrs(c: &Cx, ts: &Vec<Ty>, fuel: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> forall|i: int| 0 <= i < ts@.len() ==> noptr(*c.m, #[trigger] ts@[i], fuel as nat),
    decreases fuel, 1nat,
{
    let mut i: usize = 0;
    while i < ts.len()
        invariant cx_ok(*c), i <= ts@.len(), forall|j: int| 0 <= j < i ==> noptr(*c.m, #[trigger] ts@[j], fuel as nat),
        decreases ts@.len() - i,
    {
        if !x_noptr(c, ts[i], fuel) { return false; }
        i += 1;
    }
    true
}

/// `noptr`; false may only be too little fuel.
pub fn x_noptr(c: &Cx, t: Ty, fuel: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> noptr(*c.m, t, fuel as nat),
    decreases fuel, 0nat,
{
    if fuel == 0 { return false; }
    if x_prim(c, t).is_some() { return true; }
    match x_rigid(c, t) {
        Some(RigidTy::FnDef(_, _)) | Some(RigidTy::Never) => true,
        Some(RigidTy::Pat(b, _)) => x_noptr(c, *b, fuel - 1),
        Some(RigidTy::Array(e, _)) => x_noptr(c, *e, fuel - 1),
        Some(RigidTy::Tuple(ts)) => x_noptrs(c, ts, fuel - 1),
        Some(RigidTy::Closure(_, g)) => match x_upvars(c, g) { Some(ts) => x_noptrs(c, ts, fuel - 1), None => false },
        Some(RigidTy::Adt(_, _)) => match x_row(c, t) {
            Some(a) => {
                if matches!(a.kind, AdtKind::Union) { return false; }
                let mut k: usize = 0;
                while k < a.variants.len()
                    invariant cx_ok(*c), fuel > 0, k <= a.variants@.len(),
                        forall|j: int, i: int| 0 <= j < k && 0 <= i < a.variants@[j].fields@.len() ==> noptr(*c.m, #[trigger] a.variants@[j].fields@[i], (fuel - 1) as nat),
                    decreases a.variants@.len() - k,
                {
                    if !x_noptrs(c, &a.variants[k].fields, fuel - 1) { return false; }
                    k += 1;
                }
                true
            },
            None => false,
        },
        _ => false,
    }
}

} // verus!
