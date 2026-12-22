//! A shape inside `z` bytes (docs/x86/design.md §8): what it holds then depends on those bytes only. An array is one of ints.
#[cfg(verus_keep_ghost)]
use crate::abi_val::rd_le;
use crate::tv_layout::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Val;
use vstd::prelude::*;

verus! {

pub open spec fn tg_fits(t: Tg, o: int, z: int) -> bool {
    match t { Tg::Any => true, Tg::Is { off, n, .. } => o + off + n <= z, Tg::Not { off, n, .. } => o + off + n <= z }
}

pub open spec fn fits(s: Sh, o: int, z: int) -> bool
    decreases s,
{
    match s {
        Sh::No => true,
        Sh::Zst => true,
        Sh::Int(n, _) => o + n <= z,
        Sh::Tup(fs) => forall|i: int| 0 <= i < fs@.len() ==> fits((#[trigger] fs@[i]).1, o + fs@[i].0, z),
        Sh::Adt(ks) => (forall|k: int| 0 <= k < ks@.len() ==> tg_fits((#[trigger] ks@[k]).tg, o, z))
            && forall|k: int, i: int| 0 <= k < ks@.len() && 0 <= i < ks@[k].fs@.len() ==> fits((#[trigger] ks@[k].fs@[i]).1, o + ks@[k].fs@[i].0, z),
        Sh::Arr { n, z: w, e } => (*e matches Sh::Int(b, _) && b <= w) && o + n * w <= z,
    }
}

/// `f` and `g` read the same bytes below `z`.
pub open spec fn agree(f: spec_fn(int) -> u8, g: spec_fn(int) -> u8, z: int) -> bool { forall|i: int| 0 <= i < z ==> #[trigger] f(i) == g(i) }

proof fn lemma_rd_agree(f: spec_fn(int) -> u8, g: spec_fn(int) -> u8, o: int, n: nat, z: int)
    requires agree(f, g, z), 0 <= o, o + n <= z,
    ensures rd_le(f, o, n) == rd_le(g, o, n),
    decreases n,
{
    if n > 0 { lemma_rd_agree(f, g, o + 1, (n - 1) as nat, z); }
}

#[verifier::spinoff_prover]
pub proof fn lemma_fits(s: Sh, v: Val, f: spec_fn(int) -> u8, g: spec_fn(int) -> u8, o: int, z: int)
    requires fits(s, o, z), agree(f, g, z), 0 <= o, holds(s, v, f, o),
    ensures holds(s, v, g, o),
    decreases s,
{
    match s {
        Sh::Int(n, _) => { lemma_rd_agree(f, g, o, n as nat, z); },
        Sh::Tup(fs) => {
            assert forall|i: int| 0 <= i < fs@.len() implies holds((#[trigger] fs@[i]).1, v->Tup_0[i], g, o + fs@[i].0) by { lemma_fits(fs@[i].1, v->Tup_0[i], f, g, o + fs@[i].0, z); }
        },
        Sh::Adt(ks) => {
            let k = v->Adt_0 as int;
            let r = ks@[k];
            assert(tg_fits(ks@[k].tg, o, z));
            match r.tg { Tg::Any => {}, Tg::Is { off, n, .. } => lemma_rd_agree(f, g, o + off, n as nat, z), Tg::Not { off, n, .. } => lemma_rd_agree(f, g, o + off, n as nat, z) }
            assert forall|i: int| 0 <= i < r.fs@.len() implies holds((#[trigger] ks@[k].fs@[i]).1, v->Adt_1[i], g, o + ks@[k].fs@[i].0) by { lemma_fits(ks@[k].fs@[i].1, v->Adt_1[i], f, g, o + ks@[k].fs@[i].0, z); }
        },
        Sh::Arr { n, z: w, e } => {
            assert forall|i: int| 0 <= i < n implies holds(*e, #[trigger] v->Arr_0[i], g, o + i * w) by {
                assert(0 <= i * w) by (nonlinear_arith) requires 0 <= i, 0 <= w;
                assert(i * w + w <= n * w) by (nonlinear_arith) requires i < n, 0 <= w;
                assert(holds(*e, v->Arr_0[i], f, o + i * w));
                lemma_fits(*e, v->Arr_0[i], f, g, o + i * w, z);
            }
        },
        _ => {},
    }
}

fn tg_x(t: &Tg, o: usize, z: usize) -> (r: bool)
    requires o <= 0xffff,
    ensures r ==> tg_fits(*t, o as int, z as int),
{
    match *t { Tg::Any => true, Tg::Is { off, n, .. } | Tg::Not { off, n, .. } => off <= 0xffff && o + off + n as usize <= z }
}

fn all_fit(fs: &Vec<(usize, Sh)>, o: usize, z: usize) -> (r: bool)
    requires o <= 0xffff,
    ensures r ==> forall|i: int| 0 <= i < fs@.len() ==> fits((#[trigger] fs@[i]).1, o + fs@[i].0, z as int),
    decreases fs, 0nat,
{
    let mut i: usize = 0;
    while i < fs.len()
        invariant i <= fs@.len(), o <= 0xffff, forall|j: int| 0 <= j < i ==> fits((#[trigger] fs@[j]).1, o + fs@[j].0, z as int),
        decreases fs@.len() - i,
    {
        proof { assert(fs@[i as int] == fs[i as int]); }
        if fs[i].0 > 0xffff - o || !fits_x(&fs[i].1, o + fs[i].0, z) { return false; }
        i += 1;
    }
    true
}

pub fn fits_x(s: &Sh, o: usize, z: usize) -> (r: bool)
    requires o <= 0xffff,
    ensures r ==> fits(*s, o as int, z as int),
    decreases s, 1nat,
{
    match s {
        Sh::No | Sh::Zst => true,
        Sh::Int(n, _) => o + *n as usize <= z,
        Sh::Tup(fs) => all_fit(fs, o, z),
        Sh::Adt(ks) => {
            let mut k: usize = 0;
            while k < ks.len()
                invariant
                    k <= ks@.len(), o <= 0xffff, *s matches Sh::Adt(k0) && k0 == *ks,
                    forall|j: int| 0 <= j < k ==> tg_fits((#[trigger] ks@[j]).tg, o as int, z as int),
                    forall|j: int, i: int| 0 <= j < k && 0 <= i < ks@[j].fs@.len() ==> fits((#[trigger] ks@[j].fs@[i]).1, o + ks@[j].fs@[i].0, z as int),
                decreases ks@.len() - k,
            {
                proof { assert(ks@[k as int] == ks[k as int]); }
                if !tg_x(&ks[k].tg, o, z) || !all_fit(&ks[k].fs, o, z) { return false; }
                k += 1;
            }
            true
        },
        Sh::Arr { n, z: w, e } => {
            if !matches!(&**e, Sh::Int(b, _) if *b as usize <= *w) || *n > 0xffff || *w > 0xffff { return false; }
            proof { assert(0 <= *n * *w <= 0xffff * 0xffff) by (nonlinear_arith) requires *n <= 0xffff, *w <= 0xffff; }
            o + *n * *w <= z
        },
    }
}

} // verus!
