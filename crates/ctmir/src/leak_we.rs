//! Labels of one run: a call into a fn where everything is public.
#[allow(unused_imports)]
use crate::leak_ca::*;
#[allow(unused_imports)]
use crate::leak_cm::*;
#[allow(unused_imports)]
use crate::leak_cp::*;
#[allow(unused_imports)]
use crate::leak_cr::*;
#[allow(unused_imports)]
use crate::leak_ct::*;
#[allow(unused_imports)]
use crate::leak_cv::*;
#[allow(unused_imports)]
use crate::leak_cw::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaves::store_to;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rval::*;
#[cfg(verus_keep_ghost)]
use crate::leak_stm::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{layout, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::leak_cc::*;
#[allow(unused_imports)]
use crate::leak_cs::*;
#[cfg(verus_keep_ghost)]
use crate::leak_call::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rv::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{is_mut_ref, offs_of};

#[cfg(verus_keep_ghost)]
use crate::leak_call::*;
#[allow(unused_imports)]
use crate::leak_cl::*;
#[allow(unused_imports)]
use crate::leak_cn::*;
#[allow(unused_imports)]
use crate::leak_wd::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rv::*;

verus! {

pub open spec fn wargs(rm: Rm, vs: Seq<EV>) -> bool { forall|i: int| 0 <= i < vs.len() ==> wbs(rm, (#[trigger] vs[i]).bs) }

pub open spec fn zeros(ls: Seq<usize>) -> bool { forall|x: int| 0 <= x < ls.len() ==> #[trigger] ls[x] == 0 }

/// The world's cells.
pub proof fn lemma_cut0(c: Cert, x: int, n: nat)
    requires
        regs_ok(c),
        0 <= x,
    ensures
        cut(reg_of(c, 0), x, n) == fill(Cell::W, n),
        clss(cut(reg_of(c, 0), x, n)) == wcl(n),
{
    let r = reg_of(c, 0);
    assert forall|i: int| 0 <= i < n implies #[trigger] cut(r, x, n)[i] == Cell::W by { assert((x + i) % 1 == 0) by (nonlinear_arith); assert(r.cells@[0] == Cell::W); }
    assert(cut(r, x, n) =~= fill(Cell::W, n));
    assert(clss(cut(r, x, n)) =~= wcl(n));
}

pub proof fn lemma_pubw_pb(l: Cs)
    requires
        pubw(l),
    ensures
        pb(clss(l)),
{
}

/// The classes of the parameters of a call where everything is public.
pub open spec fn wps(m: MirCrate, b: Body, ks: Seq<Seq<Cb>>) -> Seq<Seq<Cb>> {
    match b.spread_arg { None => ks, Some(l) => ks.take(l - 1).push(wcl(match szal(m, b.locals@[l as int].ty) { Some((n, _)) => n, None => 0 })) }
}

pub open spec fn pbs(ks: Seq<Seq<Cb>>) -> bool { forall|i: int| 0 <= i < ks.len() ==> pb(#[trigger] ks[i]) }

proof fn lemma_wps(m: MirCrate, b: Body, ks: Seq<Seq<Cb>>)
    requires
        pbs(ks),
        b.spread_arg matches Some(l) ==> 0 < l <= ks.len() + 1,
    ensures
        params_to(m, b, ks, wps(m, b, ks)),
        pbs(wps(m, b, ks)),
{
    hide(szal); hide(layout); hide(offs_of); hide(pb);
    let ps = wps(m, b, ks);
    if let Some(l) = b.spread_arg {
        let w = ps.last();
        assert(ps.drop_last() =~= ks.take(l - 1));
        assert(pb(w)) by { reveal(pb); }
        assert forall|i: int| 0 <= i < ps.len() implies pb(#[trigger] ps[i]) by { if i < l - 1 { assert(ps[i] == ks[i]); } }
        let rest = ks.subrange(l - 1, ks.len() as int);
        assert forall|o: nat, i: int| 0 <= i < rest.len() && o + rest[i].len() <= w.len() implies lle(#[trigger] rest[i], #[trigger] cpart(w, o, rest[i].len())) by {
            assert(rest[i] == ks[l - 1 + i]);
            assert(pb(ks[l - 1 + i]));
            reveal(pb);
        }
    }
}

proof fn lemma_wcopies(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, ps: Seq<Seq<Cb>>)
    requires
        regs_ok(c),
        ls.len() == b.locals@.len(),
        zeros(ls),
        pbs(ps),
        ps.len() < ls.len(),
    ensures
        copies_to(m, b, ps, lcl(c, m, b, ls)),
        muts_pub(m, b, ps),
        sized(m, b, lcl(c, m, b, ls)),
{
    hide(nl); hide(szal); hide(regs_ok); hide(clss); hide(cut); hide(pb);
    let l = lcl(c, m, b, ls);
    assert forall|x: int| 0 <= x < ls.len() implies #[trigger] l[x] == wcl(match szal(m, b.locals@[x].ty) { Some((z, _)) => z, None => 0 }) by {
        assert(ls[x] == 0);
        lemma_cut0(c, 0, match szal(m, b.locals@[x].ty) { Some((z, _)) => z, None => 0 });
    }
    assert forall|i: int| 0 <= i < ps.len() implies copy_to(m, b.locals@[i + 1].ty, #[trigger] ps[i], l[i + 1]) by { assert(pb(ps[i])); lemma_wnl(m, b.locals@[i + 1].ty, ps[i], tfuel(m)); }
    assert forall|i: int| 0 <= i < ps.len() && is_mut_ref(m, #[trigger] b.locals@[i + 1].ty) implies pb(ps[i]) by {}
}

proof fn lemma_wbuild(rm: Rm, os: Seq<MachineSize>, vs: Seq<EV>, n: nat, k: nat)
    requires
        wargs(rm, vs),
    ensures
        build(os, vs, n, k) matches Ok(x) ==> wbs(rm, x),
    decreases k,
{
    hide(wbs); hide(over); hide(blank);
    assert(wbs(rm, blank(n))) by { reveal(wbs); reveal(blank); }
    if 0 < k <= vs.len() {
        lemma_wbuild(rm, os, vs, n, (k - 1) as nat);
        if let (Ok(a), Some(o)) = (build(os, vs, n, (k - 1) as nat), off_at(os, (k - 1) as nat)) { assert(wbs(rm, vs[k - 1].bs)); lemma_wover(rm, a, o, vs[k - 1].bs); }
    }
}

proof fn lemma_wparams(rm: Rm, m: MirCrate, b: Body, vs: Seq<EV>, ks: Seq<Seq<Cb>>)
    requires
        wargs(rm, vs),
        ks.len() == vs.len(),
    ensures
        params(m, b, vs) matches Ok(ps) ==> wargs(rm, ps) && ps.len() == wps(m, b, ks).len(),
{
    hide(wbs); hide(szal); hide(layout); hide(offs_of); hide(build);
    if let (Some(l), Ok(ps)) = (b.spread_arg, params(m, b, vs)) {
        let t = b.locals@[l as int].ty;
        let rest = vs.subrange(l - 1, vs.len() as int);
        assert forall|i: int| 0 <= i < rest.len() implies wbs(rm, (#[trigger] rest[i]).bs) by { assert(rest[i] == vs[l - 1 + i]); }
        if let (Some((n, _)), Some(y)) = (szal(m, t), layout(m, t)) { if let Some(os) = offs_of(y.fields) { lemma_wbuild(rm, os, rest, n, rest.len()); } }
        assert forall|i: int| 0 <= i < ps.len() implies wbs(rm, (#[trigger] ps[i]).bs) by { if i < l - 1 { assert(ps[i] == vs[i]); } }
    }
}

proof fn lemma_wparam_bytes(c: Cert, rm: Rm, m: MirCrate, mem: Mem, b: Body, ls: Seq<usize>, vs: Seq<EV>, n: nat)
    requires
        regs_ok(c),
        wargs(rm, vs),
        zeros(ls),
        ls.len() == b.locals@.len(),
        n <= vs.len() < ls.len(),
    ensures
        param_bytes(m, b, vs, n) matches Ok(xs) ==> xs.len() == n && argok(c, rm, mem, ls, xs),
    decreases n,
{
    hide(norm); hide(raw); hide(cut); hide(wf); hide(regs_ok); hide(wbs); hide(fill);
    if n > 0 {
        let i = n - 1;
        lemma_wparam_bytes(c, rm, m, mem, b, ls, vs, i as nat);
        if let Ok(xs) = param_bytes(m, b, vs, n) {
            assert(wbs(rm, vs[i].bs));
            lemma_wnorm(rm, m, b.locals@[i + 1].ty, vs[i].bs, tfuel(m));
            lemma_wbs_vok(c, rm, mem, xs[i]);
            assert(ls[i + 1] == 0);
            lemma_cut0(c, 0, xs[i].len());
        }
    }
}

/// **A call into `b` where everything is public.**
pub proof fn lemma_wenter(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, b: Body, ls: Seq<usize>, ks: Seq<Seq<Cb>>, us: Seq<EV>, j: nat, dest: Option<Pl>, next: Option<nat>)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        glob_w(m, rm),
        !e.strict,
        ls_ok(c, m, b, ls),
        zeros(ls),
        pbs(ks),
        ks.len() == us.len(),
        wargs(rm, us),
    ensures
        enter_to(m, b, ks, lcl(c, m, b, ls)),
        inok(c, rm, m, e, mem, b, ls, j, dest, next, enter(m, e, mem, j, b, us, dest, next)),
{
    hide(glob_w); hide(lcs); hide(params); hide(params_to); hide(param_bytes); hide(new_locals); hide(muts_of); hide(copies_to); hide(muts_pub); hide(sized); hide(args_apart); hide(args_cover);
    hide(muts_ok); hide(mok); hide(labs); hide(regs_ok); hide(argok); hide(lcl); hide(wps); hide(pbs); hide(wargs); hide(zeros);
    let l = lcl(c, m, b, ls);
    let ps = if b.spread_arg matches Some(l) && !(0 < l <= ks.len() + 1) { Seq::empty() } else { wps(m, b, ks) };
    assert(pbs(ps) && params_to(m, b, ks, ps)) by {
        if b.spread_arg matches Some(l) && !(0 < l <= ks.len() + 1) { reveal(pbs); reveal(params_to); } else { lemma_wps(m, b, ks); }
    }
    if ps.len() == b.arg_count && b.arg_count < b.locals@.len() { lemma_wcopies(c, m, b, ls, ps); }
    assert(enter_by(m, b, ks, ps, l));
    if let Ok((m1, f)) = enter(m, e, mem, j, b, us, dest, next) {
        let vs = params(m, b, us)->Ok_0;
        lemma_wparams(rm, m, b, us, ks);
        lemma_wparam_bytes(c, rm, m, mem, b, ls, vs, vs.len());
        let xs = param_bytes(m, b, vs, vs.len())->Ok_0;
        lemma_cnew_locals(c, rm, m, e, mem, b, ls, xs, ls.len());
        assert(rm.len() == mem.objs.len()) by { reveal(mok); }
        lemma_framed(c, rm, m, e, mem, b, ls, m1, f);
    }
}

} // verus!
