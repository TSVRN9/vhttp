//! Rvalues, for the proof of `sem_eff_agree`: the bytes `sem_eff` computes hold the value `sem` does.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{
    adt_row, bin_ok, const_usize, core_bin, eval_op, eval_ops, eval_place, eval_rv, in_range, int_ty, layout, load as vload, offs_of, op_ty, place_ok, place_ty, pres_val, read_place, rigid,
    rv_agg, rv_bin, rv_cast, rv_checked, rv_discr, rv_ok, rv_ref, rv_un, strip_pat, tfuel, tys_along, unit_like,
};
#[allow(unused_imports)]
use crate::sem::PRes;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_f::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_i::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_j::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_n::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_o::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_p::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, cast, ival, signed, unop};
#[allow(unused_imports)]
use ctcore::sem::{Frame, Loc, Val};
#[allow(unused_imports)]
use ctcore::syntax::{BinOp as COp, IntTy as CTy, UnOp as CUn};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ integers

pub proof fn lemma_rbin(m: MirCrate, mem: Mem, am: AMap, op: BinOp, x: EV, y: EV, a: u128, c: u128, it: CTy, rt: CTy, dt: Ty)
    requires
        holds(m, mem, am, Val::Int(a), x), holds(m, mem, am, Val::Int(c), y), int_ty(m, x.ty) == Some(it), int_ty(m, y.ty) == Some(rt), core_bin(op) is Some,
        rbin(m, mem, op, x, y, dt) is Ok,
    ensures ({ let bs = rbin(m, mem, op, x, y, dt)->Ok_0; rep(m, mem, am, Val::Int(binop(core_bin(op)->Some_0, it, a, c)), dt, bs, yes(bs.len())) }),
{
    let cop = core_bin(op)->Some_0;
    assert(prim(m, x.ty) == Some(it) && prim(m, y.ty) == Some(rt));
    lemma_int_of(m, mem, am, a, x.ty, x.bs);
    lemma_int_of(m, mem, am, c, y.ty, y.bs);
    lemma_binop_fits(cop, it, a, c);
    lemma_int_rep(m, mem, am, dt, if is_rel(cop) { CTy::Bool } else { it }, binop(cop, it, a, c));
}

pub proof fn lemma_run_int(m: MirCrate, mem: Mem, am: AMap, op: UnOp, x: EV, a: u128, it: CTy, dt: Ty)
    requires holds(m, mem, am, Val::Int(a), x), int_ty(m, x.ty) == Some(it), op is Not || op is Neg, runary(m, op, x, dt) is Ok,
    ensures ({ let bs = runary(m, op, x, dt)->Ok_0; rep(m, mem, am, Val::Int(unop(if op is Not { CUn::Not } else { CUn::Neg }, it, a)), dt, bs, yes(bs.len())) }),
{
    assert(prim(m, x.ty) == Some(it));
    lemma_int_of(m, mem, am, a, x.ty, x.bs);
    let u = if op is Not { CUn::Not } else { CUn::Neg };
    assert(unop(u, it, a) < cap(pbytes(it))) by {
        reveal(unop);
        lemma_trunc(it, vstd::arithmetic::power2::pow2(ctcore::sem::bits(it)) - 1 - ctcore::sem::uval(it, a));
        lemma_trunc(it, -ival(it, a));
    }
    lemma_int_rep(m, mem, am, dt, it, unop(u, it, a));
}

pub proof fn lemma_rcast_int(m: MirCrate, e: EEnv, mem: Mem, am: AMap, x: EV, a: u128, f: CTy, t: CTy, to: Ty)
    requires holds(m, mem, am, Val::Int(a), x), int_ty(m, x.ty) == Some(f), int_ty(m, to) == Some(t), rcast(m, e, CastKind::IntToInt, x, to) is Ok,
    ensures ({ let bs = rcast(m, e, CastKind::IntToInt, x, to)->Ok_0; rep(m, mem, am, Val::Int(cast(f, t, a)), to, bs, yes(bs.len())) }),
{
    lemma_int_of(m, mem, am, a, x.ty, x.bs);
    assert(cast(f, t, a) < cap(pbytes(t))) by { reveal(cast); lemma_trunc(t, ival(f, a)); }
    lemma_int_rep(m, mem, am, to, t, cast(f, t, a));
}

// ------------------------------------------------------------------ aggregates

/// A part that is laid holds its value.
pub proof fn lemma_laid(m: MirCrate, mem: Mem, am: AMap, v: Val, x: EV, bs: Seq<AB>, o: Option<nat>)
    requires holds(m, mem, am, v, x), laid(bs, o, x),
    ensures rep_at(m, mem, am, v, x.ty, o, bs, yes(bs.len())),
{
    lemma_yes(bs.len(), o->Some_0, x.bs.len());
}

pub open spec fn all_hold(m: MirCrate, mem: Mem, am: AMap, vs: Seq<Val>, xs: Seq<EV>) -> bool {
    vs.len() == xs.len() && forall|i: int| 0 <= i < xs.len() ==> holds(m, mem, am, vs[i], #[trigger] xs[i])
}

pub proof fn lemma_tup(m: MirCrate, mem: Mem, am: AMap, dt: Ty, os: Seq<MachineSize>, xs: Seq<EV>, vs: Seq<Val>, n: nat)
    requires
        lay_ok(m), rigid(m, dt) is Some, rigid(m, dt)->Some_0 is Tuple, szal(m, dt) matches Some((k, _)) && k == n, layout(m, dt) matches Some(l) && offs_of(l.fields) == Some(os),
        typed(m, dt, 0, xs), all_hold(m, mem, am, vs, xs), build(os, xs, n, xs.len()) is Ok,
    ensures ({ let bs = build(os, xs, n, xs.len())->Ok_0; rep(m, mem, am, Val::Tup(vs), dt, bs, yes(bs.len())) }),
{
    let ts = fld_tys(m, dt, 0)->Some_0;
    let bs = build(os, xs, n, xs.len())->Ok_0;
    if let Some(o2) = rg_offs(m, dt, None) {
        assert(o2 == os);
        assert(var_offs(layout(m, dt)->Some_0, 0) == Some(os));
        assert(flds_ok(m, ts, os, n));
        assert forall|i: int| 0 <= i < xs.len() implies szal(m, #[trigger] ts[i]) is Some && szal(m, ts[i])->Some_0.0 == xs[i].bs.len() by { assert(holds(m, mem, am, vs[i], xs[i])); }
        lemma_build(m, os, xs, n, xs.len(), ts);
        assert forall|i: int| 0 <= i < vs.len() && i < ts.len() implies rep_at(m, mem, am, #[trigger] vs[i], ts[i], off_at(os, i as nat), bs, yes(bs.len())) by {
            assert(laid(bs, off_at(os, i as nat), xs[i]));
            lemma_laid(m, mem, am, vs[i], xs[i], bs, off_at(os, i as nat));
        }
    }
}

pub proof fn lemma_adt(m: MirCrate, mem: Mem, am: AMap, dt: Ty, k: nat, os: Seq<MachineSize>, xs: Seq<EV>, vs: Seq<Val>, n: nat)
    requires
        lay_ok(m), rigid(m, dt) is Some, rigid(m, dt)->Some_0 is Adt, !is_union(m, dt), szal(m, dt) matches Some((z, _)) && z == n, layout(m, dt) matches Some(l) && var_offs(l, k) == Some(os),
        typed(m, dt, k, xs), all_hold(m, mem, am, vs, xs), build(os, xs, n, xs.len()) is Ok, set_tag(m, dt, k, build(os, xs, n, xs.len())->Ok_0) is Ok,
    ensures ({ let bs = set_tag(m, dt, k, build(os, xs, n, xs.len())->Ok_0)->Ok_0; rep(m, mem, am, Val::Adt(k, vs), dt, bs, yes(bs.len())) }),
{
    let ts = fld_tys(m, dt, k)->Some_0;
    let x = build(os, xs, n, xs.len())->Ok_0;
    let bs = set_tag(m, dt, k, x)->Ok_0;
    assert(flds_ok(m, ts, os, n) && tag_ok(m, dt, k, ts, os));
    assert forall|i: int| 0 <= i < xs.len() implies szal(m, #[trigger] ts[i]) is Some && szal(m, ts[i])->Some_0.0 == xs[i].bs.len() by { assert(holds(m, mem, am, vs[i], xs[i])); }
    lemma_build(m, os, xs, n, xs.len(), ts);
    assert forall|i: int| 0 <= i < vs.len() && i < ts.len() implies rep_at(m, mem, am, #[trigger] vs[i], ts[i], off_at(os, i as nat), bs, yes(bs.len())) by {
        assert(laid(x, off_at(os, i as nat), xs[i]));
        assert(szal(m, ts[i]) is Some);
        lemma_set_tag_part(m, dt, k, ts, os, x, i);
        lemma_laid(m, mem, am, vs[i], xs[i], bs, off_at(os, i as nat));
    }
    assert(active(m, dt, bs) == Ok::<nat, Er>(k));
}

pub proof fn lemma_arr(m: MirCrate, mem: Mem, am: AMap, dt: Ty, xs: Seq<EV>, vs: Seq<Val>, n: nat)
    requires
        rigid(m, dt) is Some, rigid(m, dt)->Some_0 is Array, elem(m, dt) is Some, arr_len(m, dt) == Some(xs.len()), all_hold(m, mem, am, vs, xs),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).ty == elem(m, dt)->Some_0.0, build_arr(elem(m, dt)->Some_0.1, xs, n, xs.len()) is Ok,
    ensures ({ let bs = build_arr(elem(m, dt)->Some_0.1, xs, n, xs.len())->Ok_0; rep(m, mem, am, Val::Arr(vs), dt, bs, yes(bs.len())) }),
{
    let (x, z) = elem(m, dt)->Some_0;
    let bs = build_arr(z, xs, n, xs.len())->Ok_0;
    lemma_build_arr(z, xs, n, xs.len());
    assert forall|i: int| 0 <= i < vs.len() implies rep_at(m, mem, am, #[trigger] vs[i], x, Some((i * z) as nat), bs, yes(bs.len())) by {
        assert(xs[i].bs.len() == z);
        assert(i * z >= 0) by (nonlinear_arith) requires i >= 0;
        assert(laid(bs, Some((i * z) as nat), xs[i]));
        lemma_laid(m, mem, am, vs[i], xs[i], bs, Some((i * z) as nat));
    }
}

pub proof fn lemma_repeat(m: MirCrate, mem: Mem, am: AMap, dt: Ty, x: EV, v: Val, c: nat)
    requires
        rigid(m, dt) is Some, rigid(m, dt)->Some_0 is Array, elem(m, dt) == Some((x.ty, x.bs.len())), arr_len(m, dt) == Some(c), holds(m, mem, am, v, x),
    ensures
        ({
            let z = x.bs.len();
            let bs = Seq::new((c * z) as nat, |i: int| x.bs[i % z as int]);
            rep(m, mem, am, Val::Arr(Seq::new(c, |_i: int| v)), dt, bs, yes(bs.len()))
        }),
{
    let z = x.bs.len();
    let bs = Seq::new((c * z) as nat, |i: int| x.bs[i % z as int]);
    let vs = Seq::new(c, |_i: int| v);
    assert forall|i: int| 0 <= i < vs.len() implies rep_at(m, mem, am, #[trigger] vs[i], x.ty, Some((i * z) as nat), bs, yes(bs.len())) by {
        assert(i * z >= 0 && i * z + z <= c * z) by (nonlinear_arith) requires 0 <= i < c, z >= 0;
        assert(part(bs, (i * z) as nat, z) =~= x.bs) by {
            assert forall|j: int| 0 <= j < z implies #[trigger] part(bs, (i * z) as nat, z)[j] == x.bs[j] by {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i * z + j, z as int, i, j);
            }
        }
        assert(laid(bs, Some((i * z) as nat), x));
        lemma_laid(m, mem, am, v, x, bs, Some((i * z) as nat));
    }
}

} // verus!
