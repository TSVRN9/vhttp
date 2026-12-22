//! Labels of one run: calls of what a value names.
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

#[cfg(verus_keep_ghost)]
use crate::leak_ck::*;
#[cfg(verus_keep_ghost)]
use crate::leak_step::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaves::*;
#[cfg(verus_keep_ghost)]
use crate::sem::inst_idx;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_keep::well;
#[allow(unused_imports)]
use crate::leak_we::*;

#[allow(unused_imports)]
use crate::leak_ci::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_sys::sys_leaf;

#[allow(unused_imports)]
use crate::leak_cj::*;
#[cfg(verus_keep_ghost)]
use crate::leak_term::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{closed, fn_ok, on, Wit, fp_ok, leaf_st, nd_ok, sig_st};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::{cl, minv, pok};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okr::vgs;
#[allow(unused_imports)]
use crate::leak_cu::*;
#[cfg(verus_keep_ghost)]
use crate::leak_ch::*;

#[allow(unused_imports)]
use crate::leak_cg::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{call_st, callee_st, flat_st};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_oks::cls as cls_w;

verus! {

// ------------------------------------------------------------------ exchanges

/// The call only fills a buffer: `read` and `getrandom`.
pub open spec fn feeds(q: IoCall) -> bool { q.nr == 0 || q.nr == 318 }

/// `b` is `a` and at most one exchange more.
pub open spec fn one_io(a: Io, b: Io) -> bool { b == a || (b.len() == a.len() + 1 && b.take(a.len() as int) == a) }

/// If the next exchange is a secret one, the step does not make it, or it fills a buffer while a fn runs whose reads are secret.
pub open spec fn sfct(se: Set<nat>, io: Io, hot: bool, s: St) -> bool {
    se.contains(io.len()) ==> (s matches St::Go(c1) && (c1.io == io || hot && c1.io.len() == io.len() + 1 && feeds(c1.io[io.len() as int].0)))
}

proof fn lemma_sys_io(e: EEnv, mem: Mem, io: Io, vs: Seq<EV>)
    requires
        vs.len() == 7,
        vs[0].bs.len() == 8,
    ensures
        sys_leaf(e, mem, io, vs) matches LRes::Val(_, io2, _) ==> io2 == io || num_arg(vs[0]) is Ok && io2.len() == io.len() + 1 && io2[io.len() as int].0.nr == num_arg(vs[0])->Ok_0,
{
    crate::sem_eff_xb::lemma_dec_bound(vs[0].bs);
    vstd::arithmetic::power2::lemma2_to64();
    assert(num_arg(vs[0]) is Err || num_arg(vs[0]) is Ok);
}

proof fn lemma_se(e: EEnv, m: MirCrate, se: Set<nat>, cf: Cfg, mem: Mem, fr: EFr, t: Tgt, d: Pl, next: Option<nat>, hot: bool)
    requires
        t.j < m.insts@.len(),
        leaf_of(m.insts@[t.j as int]) == Some(Leaf::Syscall),
        t.vs.len() == 7,
        t.vs[0].bs.len() == 8,
        sfct(se, cf.io, hot, call(m, e, cf, mem, fr, t, Some(d), next)),
    ensures
        se_ok(se, cf.io, hot, num_arg(t.vs[0])->Ok_0, sys_leaf(e, mem, cf.io, t.vs)),
{
    lemma_open_call(m, e, cf, mem, fr, t, Some(d), next);
    lemma_sys_io(e, mem, cf.io, t.vs);
}

// ------------------------------------------------------------------ a call by name

/// What holds where a block ends: the run is as the certificate says, and the program is one of its closed set.
pub open spec fn mid(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr) -> bool {
    &&& cf.stk.len() > 0 && rio(c, rm, m, e, dc, mem, qs, tp(cf, fr))
    &&& good(c, m, w, src, dc) && minv(m, w, mem) && well(mem)
}

/// The two halves of a call: its rule, and the state after it.
pub open spec fn cboth(c: Cert, rm: Rm, m: MirCrate, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, fr: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>, kt: Seq<Seq<Cb>>, l2: Lm) -> bool {
    call_to(se, m, e, labs(c, rm, mem), mem, cf.io, t, dest, next, kt, l2) && cgood(c, m, e, dc, call(m, e, cf, mem, fr, t, dest, next), l2)
}

/// A call of a fn or a leaf, not a virtual one.
proof fn lemma_plain_call(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, s: Site, t: Tgt, d: Pl, dd: Pd, next: Option<nat>, us: Seq<Cs>, ts: Seq<Ty>) -> (l2: Lm)
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
        ptok(c, rm, mem, dd, d.p),
        t.j < m.insts@.len(),
        avs(c, rm, mem, us, t.vs),
        panics(m.insts@[t.j as int]) && next is None || match leaf_of(m.insts@[t.j as int]) {
            Some(l) => {
                &&& szal(m, d.ty) matches Some((n, _)) && (aleaf(c, m, qof(c, qs.last()).hot, l, ty_arg(t.g), us, n, s.reg) matches Some(k) && wr(c, dd, k))
                &&& vgs(m, w, t.vs, ts) && leaf_st(m, w, l, ty_arg(t.g), ts, d.ty)
            },
            None => acall(c, m, dc, qof(c, qs.last()).hot, s.q, t.j, us, Some(dd)),
        },
        sfct(se, cf.io, qof(c, qs.last()).hot, call(m, e, cf, mem, fr, t, Some(d), next)),
    ensures
        cboth(c, rm, m, dc, e, se, cf, mem, fr, t, Some(d), next, clsss(us), l2),
{
    let x = m.insts@[t.j as int];
    if panics(x) && next is None {
        lemma_open_call(m, e, cf, mem, fr, t, Some(d), next);
        lemma_stopped(c, m, e, dc, cf, labs(c, rm, mem));
        labs(c, rm, mem)
    } else if let Some(l) = leaf_of(x) {
        let hot = qof(c, qs.last()).hot;
        lemma_llen(m, w, e, mem, cf.io, l, t.g, t.vs, ts, d.ty);
        if l is Syscall {
            assert(asys(c, hot, us));
            assert(aptr(us[0]) is Some);
            assert(vok(c, rm, mem, us[0], t.vs[0].bs));
            lemma_se(e, m, se, cf, mem, fr, t, d, next, hot);
        }
        lemma_acall_leaf(c, rm, m, e, dc, se, cf, mem, qs, fr, t, l, d, dd, next, us, s.reg)
    } else {
        lemma_qls(c, m, w, src, dc, s.q as nat);
        lemma_acall(c, rm, m, e, dc, se, cf, mem, qs, fr, t, Some(d), Some(dd), next, s.q, us);
        labs(c, rm, mem) + lcl(c, m, x.body->Some_0, qof(c, s.q as nat).ls@)
    }
}

/// A call through a pointer or a vtable, or of glue through one.
pub proof fn lemma_world_call(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, t: Tgt, dest: Option<Pl>, to: Option<(Pd, Ty)>, next: Option<nat>, ks: Seq<Seq<Cb>>) -> (l2: Lm)
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
        dto2(c, rm, mem, dest, to),
        !qof(c, qs.last()).hot,
        awr(c, m, to),
        t.j < m.insts@.len(),
        wq_ok(c, m, dc, t.j),
        m.insts@[t.j as int].body matches Some(b) && ls_ok(c, m, b, qof(c, wq(c, t.j)).ls@) && b.locals@.len() > 0 && szal(m, b.locals@[0].ty) is Some,
        wargs(rm, t.vs),
        pbs(ks),
        ks.len() == t.vs.len(),
    ensures
        cboth(c, rm, m, dc, e, se, cf, mem, fr, t, dest, next, ks, l2),
{
    lemma_aind(c, rm, m, e, dc, se, cf, mem, qs, fr, t, dest, to, next, ks);
    labs(c, rm, mem) + lcl(c, m, m.insts@[t.j as int].body->Some_0, qof(c, wq(c, t.j)).ls@)
}

/// The two halves for a callee that may not be there.
pub open spec fn tboth(c: Cert, rm: Rm, m: MirCrate, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, fr: EFr, func: EV, vs: Seq<EV>, kf: Seq<Cb>, ks: Seq<Seq<Cb>>, d: Pl, next: Option<nat>, kt: Seq<Seq<Cb>>, l2: Lm) -> bool {
    let r = target_of(m, e, mem, func, vs);
    target_to(m, labs(c, rm, mem), mem, func, vs, kf, ks, r, kt) && (r matches Ok(t) ==> cboth(c, rm, m, dc, e, se, cf, mem, fr, t, Some(d), next, kt, l2))
}

/// The state a call leads to, for the exchanges.
pub open spec fn tst(m: MirCrate, e: EEnv, cf: Cfg, mem: Mem, fr: EFr, func: EV, vs: Seq<EV>, d: Pl, next: Option<nat>) -> St {
    match target_of(m, e, mem, func, vs) { Ok(t) => call(m, e, cf, mem, fr, t, Some(d), next), Err(r) => stop(cf, r) }
}

/// The first argument of a virtual call, for the closed set.
proof fn lemma_first(m: MirCrate, w: Wit, x: Inst, vs: Seq<EV>, ts: Seq<Ty>)
    requires
        vgs(m, w, vs, ts),
        flat_st(m, x, ts) is Some,
    ensures
        flat_of(m, x, vs) matches Ok(f) ==> (f.len() > 0 ==> cl(m, w, f[0].bs)),
{
    if rust_call(x) { crate::sem_eff_oks::lemma_untuple(m, w, x, vs, ts); } else if vs.len() > 0 { assert(vg_first(m, w, vs, ts)); }
}

pub open spec fn vg_first(m: MirCrate, w: Wit, vs: Seq<EV>, ts: Seq<Ty>) -> bool { crate::sem_eff_okp::vg(m, w, vs[0], ts[0]) }

/// **A call of what an item names.**
pub proof fn lemma_aitem(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, s: Site, func: EV, kf: Seq<Cb>, ts: Seq<Ty>, ks: Seq<Cs>, vs: Seq<EV>, d: Pl, dd: Pd, next: Option<nat>) -> (r: (Seq<Seq<Cb>>, Lm))
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
        ptok(c, rm, mem, dd, d.p),
        avs(c, rm, mem, ks, vs),
        vgs(m, w, vs, ts),
        tyd(vs, ts),
        rigid(m, func.ty) matches Some(RigidTy::FnDef(_, _)),
        call_st(m, w, func.ty, ts, d.ty, next is Some),
        aitem(c, m, dc, qof(c, qs.last()).hot, s, func.ty, ts, ks, dd, d.ty, next is Some),
        sfct(se, cf.io, qof(c, qs.last()).hot, tst(m, e, cf, mem, fr, func, vs, d, next)),
    ensures
        tboth(c, rm, m, dc, e, se, cf, mem, fr, func, vs, kf, clsss(ks), d, next, r.0, r.1),
{
    let (j, g) = item_of(m, func.ty)->Some_0;
    let x = m.insts@[j as int];
    let us = aflat(m, x, ts, ks)->Some_0;
    let lm = labs(c, rm, mem);
    lemma_open_target(m, e, mem, func, vs);
    lemma_aflat(c, rm, m, mem, x, ts, ks, vs);
    lemma_first(m, w, x, vs, ts);
    if let InstanceKind::Virtual { idx } = x.kind {
        let kt = virt_cl(clsss(us));
        if let Ok(f) = flat_of(m, x, vs) {
            lemma_vsok_w(c, rm, mem, us, f);
            assert(vok(c, rm, mem, us[0], f[0].bs));
            lemma_dvt(c, rm, m, w, src, dc, e, mem, idx as nat, clsss(us), f);
            if let Ok((i, f1)) = devirt(m, e, mem, idx as nat, f) {
                let l2 = lemma_world_call(c, rm, m, w, src, dc, e, se, cf, mem, qs, fr, Tgt { j: i, vs: f1, g: Some(g) }, Some(d), Some((dd, d.ty)), next, kt);
                (kt, l2)
            } else { (kt, lm) }
        } else { (kt, lm) }
    } else if let Ok(f) = flat_of(m, x, vs) {
        let l2 = lemma_plain_call(c, rm, m, w, src, dc, e, se, cf, mem, qs, fr, s, Tgt { j, vs: f, g: Some(g) }, d, dd, next, us, ts);
        (clsss(us), l2)
    } else { (clsss(us), lm) }
}

/// **A call through a fn pointer.**
pub proof fn lemma_aptrc(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, func: EV, kf: Cs, ks: Seq<Cs>, vs: Seq<EV>, d: Pl, dd: Pd, next: Option<nat>) -> (r: (Seq<Seq<Cb>>, Lm))
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
        ptok(c, rm, mem, dd, d.p),
        avs(c, rm, mem, ks, vs),
        rigid(m, func.ty) matches Some(RigidTy::FnPtr(_)),
        cl(m, w, func.bs),
        pubw(kf),
        aind(c, m, qof(c, qs.last()).hot, ks, Some((dd, d.ty))),
    ensures
        tboth(c, rm, m, dc, e, se, cf, mem, fr, func, vs, clss(kf), clsss(ks), d, next, r.0, r.1),
{
    let lm = labs(c, rm, mem);
    lemma_open_target(m, e, mem, func, vs);
    lemma_pubw_pb(kf);
    lemma_vsok_w(c, rm, mem, ks, vs);
    crate::sem_eff_okp::lemma_dec_pv(m, w, func.bs);
    if let Ok(t) = target_ptr(m, e, func, vs) {
        lemma_wfun(c, m, w, src, dc, e, dec_pv(func.bs)->Some_0);
        let kt = if rust_call(m.insts@[t.j as int]) { seq![Seq::<Cb>::empty()] + clsss(ks) } else { clsss(ks) };
        assert forall|i: int| 0 <= i < t.vs.len() implies wbs(rm, (#[trigger] t.vs[i]).bs) by { if t.vs.len() != vs.len() && i > 0 { assert(t.vs[i] == vs[i - 1]); } }
        assert forall|i: int| 0 <= i < kt.len() implies pb(#[trigger] kt[i]) by { if kt.len() != ks.len() && i > 0 { assert(kt[i] == clsss(ks)[i - 1]); } }
        let l2 = lemma_world_call(c, rm, m, w, src, dc, e, se, cf, mem, qs, fr, t, Some(d), Some((dd, d.ty)), next, kt);
        (kt, l2)
    } else { (clsss(ks), lm) }
}

} // verus!
