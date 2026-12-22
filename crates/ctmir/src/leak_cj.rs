//! Labels of one run: calls through pointers.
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

// ------------------------------------------------------------------ calls where everything is public

proof fn lemma_vsok_w(c: Cert, rm: Rm, mem: Mem, ks: Seq<Cs>, vs: Seq<EV>)
    requires
        vsok(c, rm, mem, ks, vs),
        pubn(ks),
    ensures
        wargs(rm, vs),
        pbs(clsss(ks)),
{
    hide(raw); hide(wbs); hide(wf); hide(pubw); hide(pb); hide(clss);
    assert forall|i: int| 0 <= i < vs.len() implies wbs(rm, (#[trigger] vs[i]).bs) by { assert(vok(c, rm, mem, ks[i], vs[i].bs)); assert(pubw(ks[i])); lemma_vok_wbs(c, rm, mem, ks[i], vs[i].bs); }
    assert forall|i: int| 0 <= i < clsss(ks).len() implies pb(#[trigger] clsss(ks)[i]) by { assert(pubw(ks[i])); lemma_pubw_pb(ks[i]); }
}

/// What an instance in the world returns.
proof fn lemma_aret0(c: Cert, m: MirCrate, dc: Set<nat>, q: Qi, n: nat)
    requires
        regs_ok(c),
        zlocs(q.ls@),
        !dc.contains(q.j as nat),
        m.insts@[q.j as int].body matches Some(b) && szal(m, b.locals@[0].ty) matches Some((z, _)) && z == n,
    ensures
        aret(c, m, dc, q) matches Some(v) ==> tc(m, m.insts@[q.j as int].body->Some_0.locals@[0].ty, fill(Cell::W, n), tfuel(m)) == Some(v),
{
    hide(regs_ok); hide(tc); hide(cut); hide(fill); hide(roomy);
    if aret(c, m, dc, q) is Some { assert(q.ls@[0] == 0); lemma_cut0(c, 0, n); }
}

/// The instance for calls through a pointer.
pub open spec fn wq(c: Cert, j: nat) -> nat { c.wq@[j as int] as nat }

/// What the caller asks of the result.
pub open spec fn awr(c: Cert, m: MirCrate, to: Option<(Pd, Ty)>) -> bool {
    to matches Some((d, t)) ==> (szal(m, t) matches Some((n, _)) ==> tc(m, t, fill(Cell::W, n), tfuel(m)) matches Some(v) && wr(c, d, v))
}

pub open spec fn dto2(c: Cert, rm: Rm, mem: Mem, dest: Option<Pl>, to: Option<(Pd, Ty)>) -> bool { dest matches Some(d) ==> to matches Some((dd, t)) && t == d.ty && ptok(c, rm, mem, dd, d.p) }

proof fn lemma_aind_to(c: Cert, rm: Rm, m: MirCrate, dc: Set<nat>, mem: Mem, j: nat, b: Body, dest: Option<Pl>, to: Option<(Pd, Ty)>)
    requires
        regs_ok(c),
        dto2(c, rm, mem, dest, to),
        awr(c, m, to),
        wq_ok(c, m, dc, j),
        m.insts@[j as int].body == Some(b),
        b.locals@.len() > 0 ==> szal(m, b.locals@[0].ty) is Some,
    ensures
        dest matches Some(d) ==> to is Some && lto(c, rm, m, dc, mem, wq(c, j), d, to->Some_0.0),
{
    hide(regs_ok); hide(aret); hide(wr); hide(ptok); hide(tc); hide(szal); hide(fill);
    let q = qof(c, wq(c, j));
    if let Some(d) = dest {
        if d.ty == b.locals@[0].ty && aret(c, m, dc, q) is Some {
            assert(b.locals@.len() > 0) by { reveal(aret); }
            lemma_aret0(c, m, dc, q, szal(m, b.locals@[0].ty)->Some_0.0);
        }
    }
}

/// **A call through a pointer** of a fn that a pointer may name.
pub proof fn lemma_aind(c: Cert, rm: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, t: Tgt, dest: Option<Pl>, to: Option<(Pd, Ty)>, next: Option<nat>, ks: Seq<Seq<Cb>>)
    requires
        cf.stk.len() > 0,
        rio(c, rm, m, e, dc, mem, qs, tp(cf, fr)),
        dto2(c, rm, mem, dest, to),
        !qof(c, qs.last()).hot,
        awr(c, m, to),
        t.j < m.insts@.len(),
        wq_ok(c, m, dc, t.j),
        m.insts@[t.j as int].body matches Some(b) ==> ls_ok(c, m, b, qof(c, wq(c, t.j)).ls@) && (b.locals@.len() > 0 ==> szal(m, b.locals@[0].ty) is Some),
        wargs(rm, t.vs),
        pbs(ks),
        ks.len() == t.vs.len(),
    ensures
        ({
            let l2 = labs(c, rm, mem) + lcl(c, m, m.insts@[t.j as int].body->Some_0, qof(c, wq(c, t.j)).ls@);
            call_to(se, m, e, labs(c, rm, mem), mem, cf.io, t, dest, next, ks, l2) && cgood(c, m, e, dc, call(m, e, cf, mem, fr, t, dest, next), l2)
        }),
{
    hide(stko); hide(aret); hide(wr); hide(ptok); hide(enter); hide(labs); hide(lcl); hide(enter_to); hide(inok); hide(ls_ok); hide(leaf_of); hide(call); hide(call_to); hide(cgood); hide(regs_ok); hide(mok); hide(glob_w); hide(wargs); hide(pbs); hide(tc); hide(szal); hide(lto); hide(awr);
    let q = wq(c, t.j);
    let to1 = match to { Some((d, _)) => Some(d), None => None };
    if let Some(b) = m.insts@[t.j as int].body {
        lemma_wenter(c, rm, m, e, mem, b, qof(c, q).ls@, ks, t.vs, t.j, dest, next);
        lemma_aind_to(c, rm, m, dc, mem, t.j, b, dest, to);
    }
    lemma_called(c, rm, m, e, dc, se, cf, mem, qs, fr, t, dest, to1, next, q, ks);
}

} // verus!
