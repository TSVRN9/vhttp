//! Labels of one run: what the closed set of fns gives.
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

#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::stmt_st;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::lg;
verus! {

/// **What the certificate says of every fn**, without the program's start.
pub open spec fn good(c: Cert, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>) -> bool {
    &&& closed(m, w) && regs_ok(c)
    &&& forall|q: int| 0 <= q < c.qs@.len() ==> qi_ok(c, m, w, src, dc, #[trigger] c.qs@[q])
    &&& forall|a: usize| #[trigger] on(w.fp@, a as nat) ==> (inst_idx(m, a) matches Some(j) ==> wq_ok(c, m, dc, j))
}

pub proof fn lemma_qls(c: Cert, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, q: nat)
    requires
        good(c, m, w, src, dc),
        q < c.qs@.len(),
    ensures
        m.insts@[qof(c, q).j as int].body matches Some(b) && ls_ok(c, m, b, qof(c, q).ls@),
        qof(c, q).j < m.insts@.len(),
{
    assert(qi_ok(c, m, w, src, dc, c.qs@[q as int]));
}

/// A fn that a pointer names.
pub proof fn lemma_wqj(c: Cert, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, a: usize, j: nat)
    requires
        good(c, m, w, src, dc),
        on(w.fp@, a as nat),
        inst_idx(m, a) == Some(j),
    ensures
        j < m.insts@.len(),
        wq_ok(c, m, dc, j),
        m.insts@[j as int].body matches Some(b) && ls_ok(c, m, b, qof(c, wq(c, j)).ls@) && b.locals@.len() > 0 && szal(m, b.locals@[0].ty) is Some,
{
    assert(on(w.s@, j) && fn_ok(m, w, j));
    let b = m.insts@[j as int].body->Some_0;
    assert(sig_st(m, w, b));
    assert(szal(m, b.locals@[0].ty) is Some);
    lemma_qls(c, m, w, src, dc, wq(c, j));
}

/// The fn a public pointer names.
pub proof fn lemma_wfun(c: Cert, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, p: PV)
    requires
        good(c, m, w, src, dc),
        pok(m, w, p.prov),
    ensures
        fun_at(m, e, p) matches Ok(j) ==> {
            &&& j < m.insts@.len() && wq_ok(c, m, dc, j)
            &&& m.insts@[j as int].body matches Some(b) && ls_ok(c, m, b, qof(c, wq(c, j)).ls@) && b.locals@.len() > 0 && szal(m, b.locals@[0].ty) is Some
        },
{
    if let Ok(j) = fun_at(m, e, p) { lemma_wqj(c, m, w, src, dc, p.prov->Some_0->Fun_0, j); }
}

/// A virtual call on public arguments: the vtable is public, and what it names may be called.
pub proof fn lemma_dvt(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, mem: Mem, idx: nat, ks: Seq<Seq<Cb>>, vs: Seq<EV>)
    requires
        good(c, m, w, src, dc),
        mok(c, rm, mem),
        minv(m, w, mem),
        wargs(rm, vs),
        pbs(ks),
        ks.len() == vs.len(),
        vs.len() > 0 ==> ks[0].len() == 16 && vs[0].bs.len() == 16 && cl(m, w, vs[0].bs),
    ensures
        virt_pub(labs(c, rm, mem), mem, idx, vs, ks),
        vs.len() > 0 ==> pbs(virt_cl(ks)) && virt_cl(ks).len() == vs.len(),
        devirt(m, e, mem, idx, vs) matches Ok((j, us)) ==> {
            &&& wargs(rm, us) && us.len() == vs.len() && vs.len() > 0
            &&& j < m.insts@.len() && wq_ok(c, m, dc, j)
            &&& m.insts@[j as int].body matches Some(b) && ls_ok(c, m, b, qof(c, wq(c, j)).ls@) && b.locals@.len() > 0 && szal(m, b.locals@[0].ty) is Some
        },
{
    if vs.len() > 0 {
        let bs = vs[0].bs;
        assert(pb(ks[0]));
        lemma_pb_part(ks[0], 0, 8);
        assert forall|i: int| 0 <= i < virt_cl(ks).len() implies pb(#[trigger] virt_cl(ks)[i]) by { if i > 0 { assert(virt_cl(ks)[i] == ks[i]); } }
        assert(wbs(rm, vs[0].bs));
        crate::sem_eff_okp::lemma_split_ptr(m, w, bs);
        if let Ok((p, Some(vt))) = split_ptr(bs) {
            lemma_wpart(rm, bs, 8, 8);
            lemma_wword(rm, part(bs, 8, 8));
            lemma_wpub(c, rm, mem, PV { addr: vt.addr + 8 * idx, prov: vt.prov }, 8);
            crate::sem_eff_okp::lemma_vt_word(m, w, mem, vt, idx);
            if let Ok(f) = vt_word(mem, vt, idx) { lemma_wfun(c, m, w, src, dc, e, f); }
            if let Ok((j, us)) = devirt(m, e, mem, idx, vs) {
                lemma_wpart(rm, bs, 0, 8);
                assert forall|i: int| 0 <= i < us.len() implies wbs(rm, (#[trigger] us[i]).bs) by { if i > 0 { assert(us[i] == vs[i]); } }
            }
        }
    }
}

/// How long a leaf's result is.
pub proof fn lemma_llen(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, l: Leaf, ga: Option<GenericArgs>, vs: Seq<EV>, ts: Seq<Ty>, rt: Ty)
    requires
        nd_ok(m, w),
        minv(m, w, mem),
        vgs(m, w, vs, ts),
        leaf_st(m, w, l, ty_arg(ga), ts, rt),
        szal(m, rt) is Some,
    ensures
        lenr(leaf(m, e, mem, io, l, ga, vs, rt), szal(m, rt)->Some_0.0),
{
    crate::sem_eff_okr::lemma_leaf(m, w, e, mem, io, l, ga, vs, ts, rt);
}

/// The closed set's facts where the statements end.
pub proof fn lemma_send_m(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>)
    requires
        nd_ok(m, w),
        minv(m, w, mem),
        lg(m, b, mem, fr.locs),
        sig_st(m, w, b),
        forall|i: int| 0 <= i < ss.len() ==> stmt_st(m, w, b, (#[trigger] ss[i]).kind),
        well(mem),
    ensures
        stmts(m, e, b, mem, fr, ss, ss.len()) matches Ok((m1, f1)) ==> minv(m, w, m1) && well(m1) && lg(m, b, m1, f1.locs),
{
    crate::sem_eff_oks::lemma_stmts(m, w, e, b, mem, fr, ss, ss.len());
    crate::sem_eff_keep::thm_stmts_well(m, e, b, mem, fr, ss);
}

} // verus!
