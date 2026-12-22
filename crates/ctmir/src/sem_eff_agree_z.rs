//! Evaluation never ends in `Er::Panic`, for the proof of `sem_eff_agree`: only a terminator and a leaf do.
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

/// Not a panic.
pub open spec fn np<T>(r: Result<T, Er>) -> bool { r matches Err(x) ==> !(x is Panic) }

proof fn lemma_np_norm(m: MirCrate, t: Ty, bs: Seq<AB>, fuel: nat)
    ensures np(norm(m, t, bs, fuel)),
{
    crate::sem_eff_agree_n::lemma_norm_len(m, t, bs, fuel);
}

pub proof fn lemma_np_get(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    ensures np(get(m, e, mem, pl)),
{
    assert forall|bs: Seq<AB>| np(#[trigger] tnorm(m, pl.ty, bs)) by { lemma_np_norm(m, pl.ty, bs, crate::sem::tfuel(m)); }
}

pub proof fn lemma_np_set(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>)
    ensures np(set(m, e, mem, pl, bs)),
{
}

proof fn lemma_np_vt(mem: Mem, vt: PV, i: nat)
    ensures np(vt_word(mem, vt, i)),
{
}

proof fn lemma_np_dsz(m: MirCrate, mem: Mem, t: Ty, d: Option<PV>, fuel: nat)
    ensures np(dsz(m, mem, t, d, fuel)),
    decreases fuel,
{
    hide(vt_word);
    if let Some(c) = d { lemma_np_vt(mem, c, 1); lemma_np_vt(mem, c, 2); }
    if let Some(ts) = fld_tys(m, t, 0) { if fuel > 0 { lemma_np_dsz(m, mem, ts.last(), d, (fuel - 1) as nat); } }
}

proof fn lemma_np_active(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    ensures np(pl_active(m, e, mem, pl)),
{
}

proof fn lemma_np_fld(m: MirCrate, mem: Mem, pl: Pl, i: nat, ft: Ty)
    ensures np(fld_pl(m, mem, pl, i, ft)),
{
    hide(dsz);
    lemma_np_dsz(m, mem, ft, pl.meta, crate::sem::tfuel(m));
}

proof fn lemma_np_proj(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, pl: Pl, pe: ProjectionElem)
    ensures np(proj(m, e, b, mem, f, pl, pe)),
{
    hide(get); hide(fld_pl); hide(pl_active);
    lemma_np_get(m, e, mem, pl);
    lemma_np_active(m, e, mem, pl);
    match pe {
        ProjectionElem::Field(i, ft) => lemma_np_fld(m, mem, pl, i as nat, ft),
        ProjectionElem::Index(x) => if loc_pl(b, mem, f, x as nat) is Ok { lemma_np_get(m, e, mem, loc_pl(b, mem, f, x as nat)->Ok_0); },
        _ => {},
    }
}

proof fn lemma_np_projs(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, base: Pl, ps: Seq<ProjectionElem>, n: nat)
    ensures np(projs(m, e, b, mem, f, base, ps, n)),
    decreases n,
{
    hide(proj); hide(gd_ok);
    if 0 < n <= ps.len() {
        lemma_np_projs(m, e, b, mem, f, base, ps, (n - 1) as nat);
        if let Ok(pl) = projs(m, e, b, mem, f, base, ps, (n - 1) as nat) { lemma_np_proj(m, e, b, mem, f, pl, ps[n - 1]); }
    }
}

pub proof fn lemma_np_place(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place)
    ensures np(place(m, e, b, mem, f, p)),
{
    hide(projs);
    if let Ok(base) = loc_pl(b, mem, f, p.local as nat) { lemma_np_projs(m, e, b, mem, f, base, p.projection@, p.projection@.len()); }
}

pub proof fn lemma_np_oper(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, x: Operand)
    ensures np(oper(m, e, b, mem, f, x)),
{
    hide(place); hide(get); hide(norm);
    match x {
        Operand::Copy(p) | Operand::Move(p) => {
            lemma_np_place(m, e, b, mem, f, p);
            if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_np_get(m, e, mem, pl); }
        },
        Operand::Constant(c) => { assert forall|bs: Seq<AB>| np(#[trigger] norm(m, c.const_.ty, bs, crate::sem::tfuel(m))) by { lemma_np_norm(m, c.const_.ty, bs, crate::sem::tfuel(m)); } },
        _ => {},
    }
}

pub proof fn lemma_np_opers(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, xs: Seq<Operand>, n: nat)
    ensures np(opers(m, e, b, mem, f, xs, n)),
    decreases n,
{
    hide(oper);
    if 0 < n <= xs.len() { lemma_np_opers(m, e, b, mem, f, xs, (n - 1) as nat); lemma_np_oper(m, e, b, mem, f, xs[n - 1]); }
}

proof fn lemma_np_build(os: Seq<MachineSize>, vs: Seq<EV>, n: nat, k: nat)
    ensures np(build(os, vs, n, k)),
    decreases k,
{
    if k > 0 { lemma_np_build(os, vs, n, (k - 1) as nat); }
}

proof fn lemma_np_build_arr(z: nat, vs: Seq<EV>, n: nat, k: nat)
    ensures np(build_arr(z, vs, n, k)),
    decreases k,
{
    if k > 0 { lemma_np_build_arr(z, vs, n, (k - 1) as nat); }
}

proof fn lemma_np_ragg(m: MirCrate, ak: AggregateKind, vs: Seq<EV>, dt: Ty)
    ensures np(ragg(m, ak, vs, dt)),
{
    assert forall|os: Seq<MachineSize>, n: nat, us: Seq<EV>, k: nat| np(#[trigger] build(os, us, n, k)) by { lemma_np_build(os, us, n, k); }
    assert forall|z: nat, n: nat, k: nat| np(#[trigger] build_arr(z, vs, n, k)) by { lemma_np_build_arr(z, vs, n, k); }
}

proof fn lemma_np_rbin(m: MirCrate, mem: Mem, op: BinOp, x: EV, y: EV, dt: Ty)
    ensures np(rbin(m, mem, op, x, y, dt)),
{
}

proof fn lemma_np_rchecked(m: MirCrate, op: BinOp, x: EV, y: EV, dt: Ty)
    ensures np(rchecked(m, op, x, y, dt)),
{
    assert forall|os: Seq<MachineSize>, n: nat, us: Seq<EV>, k: nat| np(#[trigger] build(os, us, n, k)) by { lemma_np_build(os, us, n, k); }
}

proof fn lemma_np_runary(m: MirCrate, op: UnOp, x: EV, dt: Ty)
    ensures np(runary(m, op, x, dt)),
{
}

proof fn lemma_np_rcast(m: MirCrate, e: EEnv, ck: CastKind, x: EV, to: Ty)
    ensures np(rcast(m, e, ck, x, to)),
{
    hide(norm);
    assert forall|t: Ty, bs: Seq<AB>| np(#[trigger] norm(m, t, bs, crate::sem::tfuel(m))) by { lemma_np_norm(m, t, bs, crate::sem::tfuel(m)); }
}

proof fn lemma_np_rref(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, shared: bool, dt: Ty)
    ensures np(rref(m, e, mem, pl, shared, dt)),
{
    hide(dsz);
    lemma_np_dsz(m, mem, pl.ty, pl.meta, crate::sem::tfuel(m));
}

proof fn lemma_np_rdiscr(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, dt: Ty)
    ensures np(rdiscr(m, e, mem, pl, dt)),
{
    hide(pl_active);
    lemma_np_active(m, e, mem, pl);
}

pub proof fn lemma_np_rval(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty)
    ensures np(rval(m, e, b, mem, f, rv, dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get);
    assert forall|pl: Pl| np(#[trigger] get(m, e, mem, pl)) by { lemma_np_get(m, e, mem, pl); }
    assert forall|x: Operand| np(#[trigger] oper(m, e, b, mem, f, x)) by { lemma_np_oper(m, e, b, mem, f, x); }
    assert forall|xs: Seq<Operand>, n: nat| np(#[trigger] opers(m, e, b, mem, f, xs, n)) by { lemma_np_opers(m, e, b, mem, f, xs, n); }
    assert forall|p: Place| np(#[trigger] place(m, e, b, mem, f, p)) by { lemma_np_place(m, e, b, mem, f, p); }
    assert forall|ak: AggregateKind, vs: Seq<EV>| np(#[trigger] ragg(m, ak, vs, dt)) by { lemma_np_ragg(m, ak, vs, dt); }
    assert forall|op: BinOp, x: EV, y: EV| np(#[trigger] rbin(m, mem, op, x, y, dt)) by { lemma_np_rbin(m, mem, op, x, y, dt); }
    assert forall|op: BinOp, x: EV, y: EV| np(#[trigger] rchecked(m, op, x, y, dt)) by { lemma_np_rchecked(m, op, x, y, dt); }
    assert forall|op: UnOp, x: EV| np(#[trigger] runary(m, op, x, dt)) by { lemma_np_runary(m, op, x, dt); }
    assert forall|ck: CastKind, x: EV, to: Ty| np(#[trigger] rcast(m, e, ck, x, to)) by { lemma_np_rcast(m, e, ck, x, to); }
    assert forall|pl: Pl, sh: bool| np(#[trigger] rref(m, e, mem, pl, sh, dt)) by { lemma_np_rref(m, e, mem, pl, sh, dt); }
    assert forall|pl: Pl| np(#[trigger] rdiscr(m, e, mem, pl, dt)) by { lemma_np_rdiscr(m, e, mem, pl, dt); }
    assert forall|z: nat, vs: Seq<EV>, n: nat, k: nat| np(#[trigger] build_arr(z, vs, n, k)) by { lemma_np_build_arr(z, vs, n, k); }
}

/// A statement of `sem`'s subset.
pub proof fn lemma_np_stmt(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, s: StatementKind)
    requires !(s is SetDiscriminant), !(s is Intrinsic),
    ensures np(stmt(m, e, b, mem, f, s)),
{
    hide(place); hide(rval); hide(set);
    if let StatementKind::Assign(p, rv) = s {
        lemma_np_place(m, e, b, mem, f, p);
        if let Ok(pl) = place(m, e, b, mem, f, p) {
            lemma_np_rval(m, e, b, mem, f, rv, pl.ty);
            if let Ok(bs) = rval(m, e, b, mem, f, rv, pl.ty) { lemma_np_set(m, e, mem, pl, bs); }
        }
    }
}

pub proof fn lemma_np_stmts(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, ss: Seq<Statement>, n: nat)
    requires forall|i: int| 0 <= i < ss.len() ==> !((#[trigger] ss[i]).kind is SetDiscriminant) && !(ss[i].kind is Intrinsic),
    ensures np(stmts(m, e, b, mem, f, ss, n)),
    decreases n,
{
    hide(stmt);
    if 0 < n <= ss.len() {
        lemma_np_stmts(m, e, b, mem, f, ss, (n - 1) as nat);
        if let Ok((m1, f1)) = stmts(m, e, b, mem, f, ss, (n - 1) as nat) { lemma_np_stmt(m, e, b, m1, f1, ss[n - 1].kind); }
    }
}

proof fn lemma_np_pbytes(m: MirCrate, b: Body, vs: Seq<EV>, n: nat)
    ensures np(param_bytes(m, b, vs, n)),
    decreases n,
{
    hide(norm);
    if n > 0 {
        lemma_np_pbytes(m, b, vs, (n - 1) as nat);
        assert forall|t: Ty, bs: Seq<AB>| np(#[trigger] norm(m, t, bs, crate::sem::tfuel(m))) by { lemma_np_norm(m, t, bs, crate::sem::tfuel(m)); }
    }
}

proof fn lemma_np_locals(m: MirCrate, e: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, n: nat)
    ensures np(new_locals(m, e, mem, b, args, n)),
    decreases n,
{
    if n > 0 { lemma_np_locals(m, e, mem, b, args, (n - 1) as nat); }
}

pub proof fn lemma_np_enter(m: MirCrate, e: EEnv, mem: Mem, j: nat, b: Body, vs: Seq<EV>, dest: Option<Pl>, next: Option<nat>)
    requires b.spread_arg is None,
    ensures np(enter(m, e, mem, j, b, vs, dest, next)),
{
    hide(param_bytes); hide(new_locals); hide(args_apart); hide(muts_ok); hide(args_cover);
    lemma_np_pbytes(m, b, vs, vs.len());
    assert forall|a: Seq<Seq<AB>>, n: nat| np(#[trigger] new_locals(m, e, mem, b, a, n)) by { lemma_np_locals(m, e, mem, b, a, n); }
}

} // verus!
