//! Labels of one run: returns and drops.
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

#[allow(unused_imports)]
use crate::leak_ce::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{oper_st, opers_st, place_st, rb, term_st};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::{lg, pg};
#[cfg(verus_keep_ghost)]
use crate::sem::drop_row;

verus! {

// ------------------------------------------------------------------ returns

/// The caller's frame goes on at block `k`.
proof fn lemma_popped(c: Cert, rm: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, cf: Cfg, a: Mem, b: Mem, qs: Seq<nat>, fr: EFr, k: nat)
    requires
        cf.stk.len() > 1,
        rio(c, rm, m, e, dc, a, qs, tp(cf, fr)),
        kpt(c, rm, a, b),
    ensures
        ({ let s = cf.stk.drop_last(); rio(c, rm, m, e, dc, b, qs.drop_last(), s.update(s.len() - 1, EFr { bb: k, ..s.last() })) }),
{
    let s0 = tp(cf, fr);
    let s = cf.stk.drop_last();
    let q1 = qs.drop_last();
    let f = EFr { bb: k, ..s.last() };
    assert(s0.drop_last() =~= s);
    assert(stko(c, rm, m, dc, a, q1, s)) by {
        assert forall|i: int| 0 <= i < s.len() implies fq(c, rm, #[trigger] q1[i], s[i]) by { assert(fq(c, rm, qs[i], s0[i])); }
        assert forall|i: int| 1 <= i < s.len() implies lnk(c, rm, m, dc, a, q1[i - 1], #[trigger] q1[i], s[i]) by { assert(lnk(c, rm, m, dc, a, qs[i - 1], qs[i], s0[i])); }
    }
    assert(rm.is_prefix_of(rm)) by { assert(rm.subrange(0, rm.len() as int) =~= rm); }
    assert(fq(c, rm, q1[q1.len() - 1], s[s.len() - 1]));
    lemma_stko(c, rm, rm, m, dc, a, b, q1, s, f);
}

/// A copied integer has no provenance.
proof fn lemma_get_plain(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    requires
        crate::sem_eff_ty::prim(m, pl.ty) is Some,
    ensures
        get(m, e, mem, pl) matches Ok(v) ==> plain(v.bs),
{
    if let (Some((n, al)), Ok(v)) = (szal(m, pl.ty), get(m, e, mem, pl)) {
        let bs = load(e.strict, mem, pl.p, n, al)->Ok_0;
        lemma_enc_plain(dec(bs)->Some_0, n);
    }
}

/// What `fr` returns: its cells there, and as the caller gets them.
proof fn lemma_result(c: Cert, rm: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, mem: Mem, b: Body, fr: EFr, q: Qi) -> (k: Cs)
    requires
        memo(c, rm, m, e, mem),
        locs_ok(c, rm, fr.locs, q.ls@),
        q.j == fr.inst,
        m.insts@[q.j as int].body == Some(b),
        aret(c, m, dc, q) is Some,
    ensures
        loc_pl(b, mem, fr, 0) matches Ok(p0) ==> {
            &&& get_to(m, labs(c, rm, mem), mem, p0, clss(k))
            &&& get(m, e, mem, p0) matches Ok(v) ==> vok(c, rm, mem, aret(c, m, dc, q)->Some_0, v.bs)
        },
        aret(c, m, dc, q)->Some_0 == k || dc.contains(fr.inst),
{
    let t = b.locals@[0].ty;
    let k = rd(c, m, at0(q.ls@[0]), t)->Some_0;
    lemma_base(c, rm, mem, b, fr, q.ls@, 0);
    let p0 = loc_pl(b, mem, fr, 0)->Ok_0;
    lemma_read(c, rm, m, e, mem, at0(q.ls@[0]), p0);
    if let Ok(v) = get(m, e, mem, p0) {
        if dc.contains(q.j as nat) && crate::sem_eff_ty::prim(m, t) is Some {
            lemma_get_plain(m, e, mem, p0);
            assert(v.bs.len() == k.len());
            assert(num(k.len(), true) =~= fill(Cell::N, k.len()));
            lemma_num(c, rm, mem, k.len(), true, v.bs);
        }
    }
    k
}

/// **A return.**
pub proof fn lemma_aret(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, b: Body)
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
        m.insts@[fr.inst as int].body == Some(b),
        aret(c, m, dc, qof(c, qs.last())) is Some,
    ensures
        exists|k: Seq<Cb>, k2: Seq<Cb>| #[trigger] ret_by(dc, m, e, labs(c, rm, mem), b, mem, fr, k, k2),
        cgood(c, m, e, dc, ret(m, e, cf, b, mem, fr), labs(c, rm, mem)),
{
    let (q, lm, s0) = (qof(c, qs.last()), labs(c, rm, mem), tp(cf, fr));
    assert(fq(c, rm, qs[qs.len() - 1], s0[s0.len() - 1]));
    let k = lemma_result(c, rm, m, e, dc, mem, b, fr, q);
    let v = aret(c, m, dc, q)->Some_0;
    let m1 = kill_all(mem, fr.locs, fr.locs.len());
    lemma_dead_all(c, rm, mem, fr.locs, fr.locs.len());
    if let Some(d) = fr.dest {
        if d.ty == b.locals@[0].ty {
            assert(cf.stk.len() > 1);
            assert(lnk(c, rm, m, dc, mem, qs[qs.len() - 2], qs[qs.len() - 1], s0[s0.len() - 1]));
            let dd = choose|dd: Pd| #[trigger] lto(c, rm, m, dc, mem, qs.last(), d, dd);
            lemma_same_ptok(c, rm, mem, m1, dd, d.p);
            lemma_write_to(c, rm, m1, dd, d.p, v);
        }
    }
    if let Ok(p0) = loc_pl(b, mem, fr, 0) { if let Ok(x) = get(m, e, mem, p0) { lemma_vok_lo(c, rm, mem, v, x.bs); } }
    assert(ret_by(dc, m, e, lm, b, mem, fr, clss(k), clss(v)));
    lemma_open_ret(m, e, cf, b, mem, fr);
    lemma_stopped(c, m, e, dc, cf, lm);
    if let Ok(p0) = loc_pl(b, mem, fr, 0) { if let Ok(x) = get(m, e, mem, p0) { lemma_back(c, rm, m, e, dc, cf, mem, m1, qs, fr, b, x.bs); } }
}

proof fn lemma_same_ptok(c: Cert, rm: Rm, a: Mem, b: Mem, d: Pd, p: PV)
    requires
        ptok(c, rm, a, d, p),
        kpt(c, rm, a, b),
    ensures
        ptok(c, rm, b, d, p),
{
    assert(rm.is_prefix_of(rm)) by { assert(rm.subrange(0, rm.len() as int) =~= rm); }
    lemma_ptok_later(c, rm, rm, a, b, d, p);
}

/// The result goes to the caller.
proof fn lemma_back(c: Cert, rm: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, cf: Cfg, mem: Mem, m1: Mem, qs: Seq<nat>, fr: EFr, b: Body, x: Seq<AB>)
    requires
        cf.stk.len() > 0,
        rio(c, rm, m, e, dc, mem, qs, tp(cf, fr)),
        kpt(c, rm, mem, m1),
        m.insts@[fr.inst as int].body == Some(b),
        aret(c, m, dc, qof(c, qs.last())) matches Some(v) && vok(c, rm, mem, v, x),
    ensures
        cgood(c, m, e, dc, back(m, e, cf, b, m1, fr, x), labs(c, rm, mem)),
{
    let (lm, s0) = (labs(c, rm, mem), tp(cf, fr));
    let v = aret(c, m, dc, qof(c, qs.last()))->Some_0;
    lemma_stopped(c, m, e, dc, cf, lm);
    assert(fq(c, rm, qs[qs.len() - 1], s0[s0.len() - 1]));
    if let St::Go(c1) = back(m, e, cf, b, m1, fr, x) {
        let m2 = c1.mem;
        assert(kpt(c, rm, mem, m2)) by {
            if let Some(d) = fr.dest {
                assert(lnk(c, rm, m, dc, mem, qs[qs.len() - 2], qs[qs.len() - 1], s0[s0.len() - 1]));
                let dd = choose|dd: Pd| #[trigger] lto(c, rm, m, dc, mem, qs.last(), d, dd);
                lemma_same_ptok(c, rm, mem, m1, dd, d.p);
                assert(rm.is_prefix_of(rm)) by { assert(rm.subrange(0, rm.len() as int) =~= rm); }
                lemma_raw_later(c, rm, rm, mem, m1, v, x);
                lemma_write(c, rm, m1, dd, d.p, v, x, szal(m, d.ty)->Some_0.1);
            }
        }
        lemma_popped(c, rm, m, e, dc, cf, mem, m2, qs, fr, fr.next->Some_0);
        assert(cgo(c, rm, qs.drop_last(), m, e, dc, back(m, e, cf, b, m1, fr, x), lm));
    }
}

// ------------------------------------------------------------------ drops

/// **A drop.**
pub proof fn lemma_adrop(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, s: Site, a: Ap, pl: Pl, k: nat) -> (l2: Lm)
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
        plok(c, rm, mem, pl, a),
        pl.meta matches Some(d) ==> pok(m, w, d.prov),
        adrop(c, m, dc, qof(c, qs.last()).hot, s, a),
    ensures
        drop_to(se, m, e, labs(c, rm, mem), mem, cf.io, pl, k, l2),
        cgood(c, m, e, dc, drop(m, e, cf, mem, fr, pl, k), l2),
{
    let lm = labs(c, rm, mem);
    lemma_open_drop(m, e, cf, mem, fr, pl, k);
    lemma_stopped(c, m, e, dc, cf, lm);
    lemma_kpt_refl(c, rm, mem);
    lemma_cat_ok(c, rm, m, e, dc, cf, mem, mem, cf.io, qs, fr, k);
    assert(cgood(c, m, e, dc, at(cf, mem, fr, k), lm)) by { assert(cgo(c, rm, qs, m, e, dc, at(Cfg { io: cf.io, ..cf }, mem, fr, k), lm)); }
    if rigid(m, pl.ty) matches Some(RigidTy::Dynamic(_, _)) {
        if let Some(vt) = pl.meta {
            lemma_wpub(c, rm, mem, PV { addr: vt.addr + 8 * 0nat, prov: vt.prov }, 8);
            crate::sem_eff_okp::lemma_vt_word(m, w, mem, vt, 0);
            if let Ok(f) = vt_word(mem, vt, 0) { lemma_wfun(c, m, w, src, dc, e, f); }
        }
        if let Ok(Some(t)) = glue(m, e, mem, pl) {
            let ks = seq![pw(a.d)];
            lemma_pw(c, rm, mem, a.d, pl.p);
            assert(pubw(ks[0]));
            assert forall|i: int| 0 <= i < ks.len() implies pubw(#[trigger] ks[i]) by {}
            assert(vsok(c, rm, mem, ks, t.vs));
            lemma_vsok_w(c, rm, mem, ks, t.vs);
            lemma_vls_self(c, rm, mem, ks, t.vs);
            lemma_world_call(c, rm, m, w, src, dc, e, se, cf, mem, qs, fr, t, None, None, Some(k), clsss(ks))
        } else { lm }
    } else if let Ok(Some(t)) = glue(m, e, mem, pl) {
        let ks = seq![apw(a)];
        lemma_apw(c, rm, mem, a, pl.p, pl.meta);
        assert(vsok(c, rm, mem, ks, t.vs));
        lemma_vls_self(c, rm, mem, ks, t.vs);
        lemma_qls(c, m, w, src, dc, s.q as nat);
        lemma_acall(c, rm, m, e, dc, se, cf, mem, qs, fr, t, None, None, Some(k), s.q, ks);
        lm + lcl(c, m, m.insts@[t.j as int].body->Some_0, qof(c, s.q as nat).ls@)
    } else { lm }
}

pub proof fn lemma_vls_self(c: Cert, rm: Rm, mem: Mem, ks: Seq<Cs>, vs: Seq<EV>)
    requires
        vsok(c, rm, mem, ks, vs),
    ensures
        vls(clsss(ks), vs, vs),
{
    assert forall|i: int| 0 <= i < vs.len() implies lo(#[trigger] clsss(ks)[i], vs[i].bs, vs[i].bs) by { assert(vok(c, rm, mem, ks[i], vs[i].bs)); lemma_vok_lo(c, rm, mem, ks[i], vs[i].bs); }
}

} // verus!
