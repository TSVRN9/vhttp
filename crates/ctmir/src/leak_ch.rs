//! Labels of one run: calls without a body.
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


verus! {

// ------------------------------------------------------------------ leaves

/// A leaf's result, stored.
proof fn lemma_after_ok(c: Cert, rm: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, d: Pl, dd: Pd, next: Option<nat>, k: Cs, nw: Seq<Cb>, g: usize, r: LRes)
    requires
        cf.stk.len() > 0,
        rio(c, rm, m, e, dc, mem, qs, tp(cf, fr)),
        ptok(c, rm, mem, dd, d.p),
        wr(c, dd, k),
        lfok(c, rm, mem, g, nw, k, r),
    ensures
        cgood(c, m, e, dc, after(m, e, cf, fr, d, next, r), lnext(labs(c, rm, mem), nw, r)),
        r matches LRes::Val(m1, _, _) ==> store_to(lnext(labs(c, rm, mem), nw, r), m1, d.p, clss(k)),
{
    hide(mok); hide(regs_ok); hide(wr); hide(ptok); hide(glob_w); hide(labs); hide(stko); hide(cgood); hide(placed); hide(vok); hide(store); hide(store_to); hide(lnext); hide(fq);
    let l2 = lnext(labs(c, rm, mem), nw, r);
    lemma_stopped(c, m, e, dc, cf, l2);
    if let LRes::Val(m1, io, bs) = r {
        let rn = lrm(rm, mem, g, r);
        let s = tp(cf, fr);
        assert(rm.is_prefix_of(rn)) by { assert(rn.subrange(0, rm.len() as int) =~= rm); }
        assert(rm.len() == mem.objs.len()) by { reveal(mok); }
        lemma_ptok_later(c, rm, rn, mem, m1, dd, d.p);
        lemma_write_to(c, rn, m1, dd, d.p, k);
        lemma_glob_later(m, rm, rn);
        assert(fq(c, rn, qs.last(), s.last())) by { reveal(stko); assert(fq(c, rm, qs[qs.len() - 1], s[s.len() - 1])); lemma_fq_later(c, rm, rn, qs.last(), s.last()); }
        lemma_stko(c, rm, rn, m, dc, mem, m1, qs, s, s.last());
        assert(s.update(s.len() - 1, s.last()) =~= s);
        if let Some(n) = next {
            if let Ok(m2) = set(m, e, m1, d, bs) {
                lemma_write(c, rn, m1, dd, d.p, k, bs, szal(m, d.ty)->Some_0.1);
                lemma_cat_ok(c, rn, m, e, dc, cf, m1, m2, io, qs, fr, n);
                assert(cgo(c, rn, qs, m, e, dc, after(m, e, cf, fr, d, next, r), l2));
                reveal(cgood);
            }
        }
    }
}

proof fn lemma_leaf_to(se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, mem: Mem, io: Io, t: Tgt, l: Leaf, d: Pl, next: Option<nat>, ks: Seq<Seq<Cb>>, k: Seq<Cb>, nw: Seq<Cb>, l2: Lm)
    requires
        t.j < m.insts@.len(),
        leaf_of(m.insts@[t.j as int]) == Some(l),
        leaf_by(se, m, e, lm, mem, io, l, t, d, ks, k, nw, l2),
    ensures
        call_to(se, m, e, lm, mem, io, t, Some(d), next, ks, l2),
{
    hide(panics); hide(leaf_of); hide(enter_to); hide(leaf_by);
}

/// **A call without a body.**
pub proof fn lemma_acall_leaf(c: Cert, rm: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, t: Tgt, l: Leaf, d: Pl, dd: Pd, next: Option<nat>, ks: Seq<Cs>, g: usize) -> (l2: Lm)
    requires
        cf.stk.len() > 0,
        rio(c, rm, m, e, dc, mem, qs, tp(cf, fr)),
        ptok(c, rm, mem, dd, d.p),
        t.j < m.insts@.len(),
        leaf_of(m.insts@[t.j as int]) == Some(l),
        avs(c, rm, mem, ks, t.vs),
        szal(m, d.ty) matches Some((n, _)) && (aleaf(c, m, qof(c, qs.last()).hot, l, ty_arg(t.g), ks, n, g) matches Some(k) && wr(c, dd, k)),
        well(mem),
        lenr(leaf(m, e, mem, cf.io, l, t.g, t.vs, d.ty), szal(m, d.ty)->Some_0.0),
        l is Syscall ==> se_ok(se, cf.io, qof(c, qs.last()).hot, num_arg(t.vs[0])->Ok_0, sys_leaf(e, mem, cf.io, t.vs)),
    ensures
        call_to(se, m, e, labs(c, rm, mem), mem, cf.io, t, Some(d), next, clsss(ks), l2) && cgood(c, m, e, dc, call(m, e, cf, mem, fr, t, Some(d), next), l2),
{
    hide(mok); hide(regs_ok); hide(wr); hide(ptok); hide(glob_w); hide(labs); hide(stko); hide(cgood); hide(leaf_of); hide(leaf); hide(call); hide(after); hide(leaf_to); hide(lnext); hide(aleaf); hide(avs); hide(well);
    hide(lfok); hide(store_to); hide(panics); hide(se_ok); hide(sys_leaf); hide(num_arg); hide(clsss); hide(ty_arg); hide(clss); hide(lnw); hide(szal); hide(call_to); hide(qof); hide(fq);
    let hot = qof(c, qs.last()).hot;
    let n = szal(m, d.ty)->Some_0.0;
    let k = aleaf(c, m, hot, l, ty_arg(t.g), ks, n, g)->Some_0;
    let nw = lnw(c, l, t.vs, g);
    let r = leaf(m, e, mem, cf.io, l, t.g, t.vs, d.ty);
    let l2 = lnext(labs(c, rm, mem), nw, r);
    lemma_lout(c, rm, m, e, mem, cf.io, se, hot, l, t.g, ks, t.vs, d.ty, n, g);
    lemma_after_ok(c, rm, m, e, dc, cf, mem, qs, fr, d, dd, next, k, nw, g, r);
    lemma_open_call(m, e, cf, mem, fr, t, Some(d), next);
    lemma_stopped(c, m, e, dc, cf, l2);
    lemma_leaf_to(se, m, e, labs(c, rm, mem), mem, cf.io, t, l, d, next, clsss(ks), clss(k), nw, l2);
    l2
}

proof fn lemma_sys_open(c: Cert, m: MirCrate, e: EEnv, mem: Mem, io: Io, hot: bool, ga: Option<GenericArgs>, ks: Seq<Cs>, vs: Seq<EV>, rt: Ty, n: nat, g: usize)
    ensures
        aleaf(c, m, hot, Leaf::Syscall, ty_arg(ga), ks, n, g) matches Some(k) ==> asys(c, hot, ks) && n == 8 && k == num(8, true),
        vs.len() == 7 ==> leaf(m, e, mem, io, Leaf::Syscall, ga, vs, rt) == sys_leaf(e, mem, io, vs),
{
    hide(asys); hide(sys_leaf);
}

proof fn lemma_lsys(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, se: Set<nat>, hot: bool, ga: Option<GenericArgs>, ks: Seq<Cs>, vs: Seq<EV>, rt: Ty, n: nat, g: usize)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        avs(c, rm, mem, ks, vs),
        aleaf(c, m, hot, Leaf::Syscall, ty_arg(ga), ks, n, g) is Some,
        well(mem),
        se_ok(se, io, hot, num_arg(vs[0])->Ok_0, sys_leaf(e, mem, io, vs)),
        lenr(leaf(m, e, mem, io, Leaf::Syscall, ga, vs, rt), n),
    ensures
        ({
            let (k, r, nw) = (aleaf(c, m, hot, Leaf::Syscall, ty_arg(ga), ks, n, g)->Some_0, leaf(m, e, mem, io, Leaf::Syscall, ga, vs, rt), lnw(c, Leaf::Syscall, vs, g));
            leaf_to(se, m, e, labs(c, rm, mem), mem, io, Leaf::Syscall, ga, clsss(ks), vs, rt, clss(k), nw) && lfok(c, rm, mem, g, nw, k, r)
        }),
{
    hide(mok); hide(regs_ok); hide(labs); hide(leaf_to); hide(well); hide(lfok); hide(se_ok); hide(sys_leaf); hide(num_arg); hide(clsss); hide(ty_arg); hide(leaf); hide(aleaf); hide(vok); hide(pds_ok); hide(lnw); hide(num); hide(clss);
    lemma_sys_open(c, m, e, mem, io, hot, ga, ks, vs, rt, n, g);
    assert(ks.len() == 7 && vs.len() == 7) by { reveal(asys); }
    lemma_asys(c, rm, m, e, mem, io, se, hot, ga, ks, vs, rt, g);
}

/// The leaf itself.
proof fn lemma_lout(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, se: Set<nat>, hot: bool, l: Leaf, ga: Option<GenericArgs>, ks: Seq<Cs>, vs: Seq<EV>, rt: Ty, n: nat, g: usize)
    requires
        memo(c, rm, m, e, mem),
        avs(c, rm, mem, ks, vs),
        szal(m, rt) matches Some((z, _)) && z == n,
        aleaf(c, m, hot, l, ty_arg(ga), ks, n, g) is Some,
        well(mem),
        lenr(leaf(m, e, mem, io, l, ga, vs, rt), n),
        l is Syscall ==> se_ok(se, io, hot, num_arg(vs[0])->Ok_0, sys_leaf(e, mem, io, vs)),
    ensures
        ({
            let (k, r, nw) = (aleaf(c, m, hot, l, ty_arg(ga), ks, n, g)->Some_0, leaf(m, e, mem, io, l, ga, vs, rt), lnw(c, l, vs, g));
            leaf_to(se, m, e, labs(c, rm, mem), mem, io, l, ga, clsss(ks), vs, rt, clss(k), nw) && lfok(c, rm, mem, g, nw, k, r)
        }),
{
    hide(mok); hide(regs_ok); hide(glob_w); hide(labs); hide(leaf_to); hide(avs); hide(well); hide(lfok); hide(se_ok); hide(sys_leaf); hide(num_arg); hide(clsss); hide(ty_arg); hide(asys); hide(leaf); hide(aleaf); hide(szal); hide(clss); hide(lnw); hide(lenr);
    if l is Syscall {
        lemma_lsys(c, rm, m, e, mem, io, se, hot, ga, ks, vs, rt, n, g);
    } else { lemma_aleaf(c, rm, m, e, mem, io, se, hot, l, ga, ks, vs, rt, n, g); }
}

} // verus!
