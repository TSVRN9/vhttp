//! **Two runs entering a function**: the arguments as the callee takes them, and an object for each local.
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_rv::*;
#[allow(unused_imports)]
use crate::leak_rval::*;
#[allow(unused_imports)]
use crate::leak_stm::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{is_mut_ref, layout, offs_of, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the parameters

/// The classes `ps` of the parameters of `b`, from the ones of the arguments: a spread tuple holds the last arguments.
pub open spec fn params_to(m: MirCrate, b: Body, ks: Seq<Seq<Cb>>, ps: Seq<Seq<Cb>>) -> bool {
    match b.spread_arg {
        None => ps == ks,
        Some(l) => 0 < l < b.locals@.len() && l <= ks.len() + 1 ==> match (szal(m, b.locals@[l as int].ty), layout(m, b.locals@[l as int].ty)) {
            (Some((n, _)), Some(y)) => offs_of(y.fields) matches Some(os) ==> {
                let rest = ks.subrange(l - 1, ks.len() as int);
                os.len() == rest.len() ==> ps.len() == l && ps.drop_last() == ks.take(l - 1) && ps.last().len() == n && parts_to(offs(os, rest.len()), rest, ps.last())
            },
            _ => true,
        },
    }
}

/// Equal but for what the classes let differ, or a run without meaning.
pub proof fn lemma_params(m: MirCrate, b: Body, us: Seq<EV>, vs: Seq<EV>, ks: Seq<Seq<Cb>>, ps: Seq<Seq<Cb>>)
    requires
        vls(ks, us, vs),
        params_to(m, b, ks, ps),
    ensures
        rvs(ps, params(m, b, us), params(m, b, vs)),
{
    if let Some(l) = b.spread_arg {
        if 0 < l < b.locals@.len() && l == b.arg_count && l <= us.len() + 1 {
            let t = b.locals@[l as int].ty;
            if let (Some((n, _)), Some(y)) = (szal(m, t), layout(m, t)) {
                if let Some(os) = offs_of(y.fields) {
                    let (ru, rv, rk) = (us.subrange(l - 1, us.len() as int), vs.subrange(l - 1, vs.len() as int), ks.subrange(l - 1, ks.len() as int));
                    assert(vls(rk, ru, rv)) by {
                        assert forall|i: int| 0 <= i < rk.len() implies (#[trigger] ru[i]).ty == rv[i].ty && lo(rk[i], ru[i].bs, rv[i].bs) by { assert(us[i + l - 1].ty == vs[i + l - 1].ty); }
                    }
                    if os.len() == ru.len() { lemma_build(os, rk, ps.last(), ru, rv, ru.len()); }
                    if let (true, Ok(x), Ok(z)) = (os.len() == ru.len(), build(os, ru, n, ru.len()), build(os, rv, n, rv.len())) {
                        let (pu, pv) = (us.take(l - 1).push(EV { ty: t, bs: x }), vs.take(l - 1).push(EV { ty: t, bs: z }));
                        assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] pu[i]).ty == pv[i].ty && lo(ps[i], pu[i].bs, pv[i].bs) by {
                            if i < l - 1 { assert(us[i].ty == vs[i].ty); assert(ps[i] == ps.drop_last()[i]); }
                        }
                    }
                }
            }
        }
    }
}

/// Parameter `i` of classes `ps[i]`, if it has the local's size, is copied into local `i + 1` of classes `ls[i + 1]`.
pub open spec fn copies_to(m: MirCrate, b: Body, ps: Seq<Seq<Cb>>, ls: Seq<Seq<Cb>>) -> bool {
    ps.len() < ls.len() && ls.len() == b.locals@.len() && forall|i: int| 0 <= i < ps.len() ==> copy_to(m, b.locals@[i + 1].ty, #[trigger] ps[i], ls[i + 1])
}

pub open spec fn copy_to(m: MirCrate, t: Ty, p: Seq<Cb>, l: Seq<Cb>) -> bool { szal(m, t) matches Some((z, _)) ==> (z == p.len() ==> nl(m, t, p, l, tfuel(m))) }

/// Two lists of byte strings at classes `ls[1..]`.
pub open spec fn bls(ls: Seq<Seq<Cb>>, xs: Seq<Seq<AB>>, ys: Seq<Seq<AB>>) -> bool {
    xs.len() == ys.len() && xs.len() < ls.len() && forall|i: int| 0 <= i < xs.len() ==> lo(ls[i + 1], #[trigger] xs[i], ys[i])
}

pub proof fn lemma_param_bytes(m: MirCrate, b: Body, us: Seq<EV>, vs: Seq<EV>, ps: Seq<Seq<Cb>>, ls: Seq<Seq<Cb>>, n: nat)
    requires
        vls(ps, us, vs),
        copies_to(m, b, ps, ls),
        n <= us.len(),
    ensures
        match (param_bytes(m, b, us, n), param_bytes(m, b, vs, n)) {
            (Ok(x), Ok(y)) => x.len() == n && bls(ls, x, y),
            (r, s) => ub(r) || ub(s) || (r is Err && s is Err && r->Err_0 == s->Err_0),
        },
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        lemma_param_bytes(m, b, us, vs, ps, ls, i as nat);
        assert(us[i].ty == vs[i].ty && lo(ps[i], us[i].bs, vs[i].bs));
        if szal(m, b.locals@[n as int].ty) matches Some((z, _)) && z == ps[i].len() { lemma_norm(m, b.locals@[n as int].ty, ps[i], ls[n as int], us[i].bs, vs[i].bs, tfuel(m)); }
    }
}

/// The `&mut` arguments are public.
pub open spec fn muts_pub(m: MirCrate, b: Body, ps: Seq<Seq<Cb>>) -> bool { forall|i: int| 0 <= i < ps.len() && is_mut_ref(m, #[trigger] b.locals@[i + 1].ty) ==> pb(ps[i]) }

pub proof fn lemma_muts(m: MirCrate, b: Body, us: Seq<EV>, vs: Seq<EV>, ps: Seq<Seq<Cb>>)
    requires
        vls(ps, us, vs),
        muts_pub(m, b, ps),
    ensures
        muts_of(m, b, us) == muts_of(m, b, vs),
{
    assert forall|i: int| 0 <= i < us.len() implies muts_of(m, b, us)[i] == muts_of(m, b, vs)[i] by {
        assert(us[i].ty == vs[i].ty);
        if is_mut_ref(m, b.locals@[i + 1].ty) { lemma_lo_pub(ps[i], us[i].bs, vs[i].bs); }
    }
    assert(muts_of(m, b, us) =~= muts_of(m, b, vs));
}

// ------------------------------------------------------------------ the locals

/// Local `x` has as many classes as bytes.
pub open spec fn sized(m: MirCrate, b: Body, ls: Seq<Seq<Cb>>) -> bool {
    ls.len() == b.locals@.len() && forall|x: int| 0 <= x < ls.len() ==> (szal(m, b.locals@[x].ty) matches Some((z, _)) ==> (#[trigger] ls[x]).len() == z)
}

pub proof fn lemma_new_locals(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, b: Body, xs: Seq<Seq<AB>>, ys: Seq<Seq<AB>>, ls: Seq<Seq<Cb>>, n: nat)
    requires
        ml(lm, a, c),
        ee(e, f),
        sized(m, b, ls),
        bls(ls, xs, ys),
        n <= ls.len(),
    ensures
        match (new_locals(m, e, a, b, xs, n), new_locals(m, f, c, b, ys, n)) {
            (Ok((a1, i)), Ok((c1, j))) => i == j && ml(lm + ls.take(n as int), a1, c1),
            (r, s) => ub(r) || ub(s) || (r is Err && s is Err && r->Err_0 == s->Err_0),
        },
    decreases n,
{
    if n == 0 { assert(lm + ls.take(0) =~= lm); } else {
        let k = (n - 1) as nat;
        lemma_new_locals(m, e, f, lm, a, c, b, xs, ys, ls, k);
        if let (Ok((a1, i)), Ok((c1, _)), Some((z, al))) = (new_locals(m, e, a, b, xs, k), new_locals(m, f, c, b, ys, k), szal(m, b.locals@[k as int].ty)) {
            let l1 = lm + ls.take(k as int);
            let (x, y) = (init_bytes(xs, k, z), init_bytes(ys, k, z));
            if 1 <= k <= xs.len() { assert(lo(ls[k - 1 + 1], xs[k - 1], ys[k - 1])); }
            if x.len() == z {
                assert(ls[k as int].len() == z);
                assert(lo(ls[k as int], x, y));
                lemma_mshape(l1, a1, c1);
                lemma_new_obj(l1, a1, c1, (e.stack)(mshape(a1), z, al), z, al, OKind::Stack, ls[k as int], x, y);
                assert(l1.push(ls[k as int]) =~= lm + ls.take(n as int));
            }
        }
    }
}

// ------------------------------------------------------------------ a frame

pub open spec fn enter_by(m: MirCrate, b: Body, ks: Seq<Seq<Cb>>, ps: Seq<Seq<Cb>>, ls: Seq<Seq<Cb>>) -> bool {
    params_to(m, b, ks, ps) && (ps.len() == b.arg_count && b.arg_count < b.locals@.len() ==> copies_to(m, b, ps, ls) && muts_pub(m, b, ps) && sized(m, b, ls))
}

/// **The rule of a call into `b`** with arguments of classes `ks`: the locals get the classes `ls`.
pub open spec fn enter_to(m: MirCrate, b: Body, ks: Seq<Seq<Cb>>, ls: Seq<Seq<Cb>>) -> bool { exists|ps: Seq<Seq<Cb>>| #[trigger] enter_by(m, b, ks, ps, ls) }

/// **A call into `b` in two runs.**
pub proof fn lemma_enter(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, j: nat, b: Body, us: Seq<EV>, vs: Seq<EV>, dest: Option<Pl>, next: Option<nat>, ks: Seq<Seq<Cb>>, ls: Seq<Seq<Cb>>)
    requires
        ml(lm, a, c),
        ee(e, f),
        vls(ks, us, vs),
        enter_to(m, b, ks, ls),
    ensures
        rf(lm + ls, enter(m, e, a, j, b, us, dest, next), enter(m, f, c, j, b, vs, dest, next)),
{
    hide(params);
    hide(params_to);
    hide(param_bytes);
    hide(new_locals);
    hide(muts_of);
    hide(copies_to);
    hide(muts_pub);
    hide(sized);
    hide(args_apart);
    hide(args_cover);
    hide(muts_ok);
    hide(ml);
    let ps = choose|ps: Seq<Seq<Cb>>| #[trigger] enter_by(m, b, ks, ps, ls);
    lemma_params(m, b, us, vs, ks, ps);
    if let (Ok(pu), Ok(pv)) = (params(m, b, us), params(m, b, vs)) {
        assert(pu.len() == ps.len() && pv.len() == ps.len());
        if pu.len() == b.arg_count && b.arg_count < b.locals@.len() {
            lemma_param_bytes(m, b, pu, pv, ps, ls, pu.len());
            lemma_muts(m, b, pu, pv, ps);
            if let (Ok(x), Ok(y)) = (param_bytes(m, b, pu, pu.len()), param_bytes(m, b, pv, pv.len())) {
                assert(ls.len() == b.locals@.len()) by { reveal(copies_to); }
                lemma_new_locals(m, e, f, lm, a, c, b, x, y, ls, ls.len());
                assert(ls.take(ls.len() as int) =~= ls);
            }
        }
    }
}

} // verus!
