//! **A read at a type of rank above 0 has a meaning** (`Er::Unsup` is no answer of `norm` and `get`), whatever the bytes point to. `sem_eff_okp::lemma_get` says it of memory that the
//! witness knows; here only the ranks matter (`nd_ok`), so it holds of every memory.
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_n::lemma_norm_len;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::{as_nums, get};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::{lemma_active, nu};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

proof fn lemma_tag(m: MirCrate, t: Ty, k: nat, bs: Seq<AB>)
    requires act_st(m, t), k < adt_row(m, t)->Some_0.variants@.len(),
    ensures nu(set_tag(m, t, k, bs)),
{
    let row = adt_row(m, t)->Some_0;
    if tag_at(layout(m, t)->Some_0) matches Some((_, _, TagEncoding::Direct)) { assert(row.variants@[k as int].discr is Some); }
}

pub proof fn lemma_norm(m: MirCrate, w: Wit, t: Ty, bs: Seq<AB>, fuel: nat)
    requires nd_ok(m, w), 0 < rank(w, t) <= fuel, sz(m, t) == Some(bs.len()),
    ensures nu(norm(m, t, bs, fuel)),
    decreases fuel, 2nat, 0nat,
{
    let f = (fuel - 1) as nat;
    let r = rigid(m, t)->Some_0;
    let l = layout(m, t)->Some_0;
    assert(norm_st(m, w, t));
    if prim(m, t) is Some {
    } else if let RigidTy::Pat(base, _) = r {
        lemma_norm(m, w, base, bs, f);
    } else if r is Array {
        let (e, k) = elem(m, t)->Some_0;
        let c = arr_len(m, t)->Some_0;
        if c > 0 { lemma_elems(m, w, e, k, bs, f, c, c); }
        assert(norm(m, t, bs, fuel) == norm_elems(m, e, k, bs, f, c));
    } else if r is Tuple || r is Closure {
        lemma_flds(m, w, fld_tys(m, t, 0)->Some_0, offs_of(l.fields)->Some_0, bs, f, fld_tys(m, t, 0)->Some_0.len());
    } else if r is Adt {
        lemma_adt(m, w, t, bs, fuel);
    }
}

proof fn lemma_adt(m: MirCrate, w: Wit, t: Ty, bs: Seq<AB>, fuel: nat)
    requires nd_ok(m, w), 0 < rank(w, t) <= fuel, sz(m, t) == Some(bs.len()), rigid(m, t)->Some_0 is Adt,
    ensures nu(norm(m, t, bs, fuel)),
    decreases fuel, 1nat, 0nat,
{
    let f = (fuel - 1) as nat;
    let l = layout(m, t)->Some_0;
    assert(norm_st(m, w, t));
    let row = adt_row(m, t)->Some_0;
    if !(row.kind is Union) {
        lemma_active(m, t, bs);
        if let Ok(k) = active(m, t, bs) {
            assert(var_st(m, w, t, l, k, bs.len(), rank(w, t)));
            let (ts, os) = (fld_tys(m, t, k)->Some_0, var_offs(l, k)->Some_0);
            lemma_flds(m, w, ts, os, bs, f, ts.len());
            if let Ok(x) = norm_flds(m, ts, os, bs, f, ts.len()) { lemma_tag(m, t, k, x); }
        }
    }
}

proof fn lemma_flds(m: MirCrate, w: Wit, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, n: nat)
    requires nd_ok(m, w), fits(m, ts, os, bs.len()), below(w, ts, fuel + 1), n <= ts.len(),
    ensures nu(norm_flds(m, ts, os, bs, fuel, n)),
    decreases fuel, 3nat, n,
{
    if n > 0 {
        lemma_flds(m, w, ts, os, bs, fuel, (n - 1) as nat);
        let t = ts[n - 1];
        assert(fit(m, t, os, (n - 1) as nat, bs.len()));
        assert(0 < rank(w, t) < fuel + 1);
        lemma_norm(m, w, t, part(bs, off_at(os, (n - 1) as nat)->Some_0, sz(m, t)->Some_0), fuel);
    }
}

proof fn lemma_elems(m: MirCrate, w: Wit, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, n: nat, c: nat)
    requires nd_ok(m, w), sz(m, e) == Some(z), 0 < rank(w, e) <= fuel, n <= c, c * z <= bs.len(),
    ensures nu(norm_elems(m, e, z, bs, fuel, n)),
    decreases fuel, 3nat, n,
{
    if n > 0 {
        lemma_elems(m, w, e, z, bs, fuel, (n - 1) as nat, c);
        let o = ((n - 1) * z) as nat;
        assert(n * z <= c * z) by (nonlinear_arith) requires n <= c;
        assert(o + z == n * z) by (nonlinear_arith) requires o == (n - 1) * z;
        lemma_norm(m, w, e, part(bs, o, z), fuel);
    }
}

pub proof fn thm_get(m: MirCrate, w: Wit, e: EEnv, mem: Mem, pl: Pl)
    requires nd_ok(m, w), rank(w, pl.ty) > 0,
    ensures nu(get(m, e, mem, pl)),
{
    hide(norm);
    assert(norm_st(m, w, pl.ty));
    let (n, al) = szal(m, pl.ty)->Some_0;
    if let Ok(bs) = load(e.strict, mem, pl.p, n, al) {
        lemma_norm(m, w, pl.ty, bs, tfuel(m));
        lemma_norm_len(m, pl.ty, bs, tfuel(m));
        if let (Ok(x), Some(f)) = (tnorm(m, pl.ty, bs), e.num) { lemma_norm(m, w, pl.ty, as_nums(bs, x, f(mem, pl.p)), tfuel(m)); }
    }
}

/// **Nor does a typed copy** of as many bytes as the type has.
pub proof fn thm_copy(m: MirCrate, w: Wit, t: Ty, bs: Seq<AB>)
    requires nd_ok(m, w), rank(w, t) > 0, szal(m, t) matches Some((n, _)) && n == bs.len(),
    ensures nu(tnorm(m, t, bs)),
{
    hide(norm);
    assert(norm_st(m, w, t));
    lemma_norm(m, w, t, bs, tfuel(m));
}

} // verus!
