//! Labels of one run: what a call names, and its arguments.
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

verus! {

// ------------------------------------------------------------------ the arguments as the callee takes them

pub open spec fn tyd(vs: Seq<EV>, ts: Seq<Ty>) -> bool { vs.len() == ts.len() && forall|i: int| 0 <= i < vs.len() ==> (#[trigger] vs[i]).ty == ts[i] }

pub proof fn lemma_aflat(c: Cert, rm: Rm, m: MirCrate, mem: Mem, x: Inst, ts: Seq<Ty>, ks: Seq<Cs>, vs: Seq<EV>)
    requires
        aflat(m, x, ts, ks) is Some,
        avs(c, rm, mem, ks, vs),
        tyd(vs, ts),
    ensures
        rust_call(x) && vs.len() > 0 ==> fields_in(m, vs.last()),
        flat_cl(m, x, vs, clsss(ks)) == clsss(aflat(m, x, ts, ks)->Some_0),
        flat_of(m, x, vs) matches Ok(f) ==> avs(c, rm, mem, aflat(m, x, ts, ks)->Some_0, f),
{
    hide(raw); hide(szal); hide(layout); hide(offs_of); hide(rust_call); hide(wf);
    if rust_call(x) {
        let n = vs.len() - 1;
        let (v, k) = (vs[n], ks[n]);
        assert(v.ty == ts[n]);
        assert(vok(c, rm, mem, k, v.bs) && pds_ok(c, k));
        assert(k.len() == v.bs.len()) by { reveal(raw); }
        let us = rigid(m, v.ty)->Some_0->Tuple_0@;
        let os = offs_of(layout(m, v.ty)->Some_0.fields)->Some_0;
        let g = Seq::new(us.len(), |i: int| csub(k, off_at(os, i as nat)->Some_0, szal(m, us[i])->Some_0.0));
        assert forall|i: int| 0 <= i < us.len() implies afield(m, os, k, i, #[trigger] us[i]) by {}
        assert forall|i: int| 0 <= i < us.len() implies (szal(m, #[trigger] us[i]) matches Some((z, _)) ==> (off_at(os, i as nat) matches Some(o) ==> o + z <= v.bs.len())) by { assert(afield(m, os, k, i, us[i])); }
        assert(fields_in(m, vs.last()));
        let r = aflat(m, x, ts, ks)->Some_0;
        assert(r == ks.drop_last() + g);
        let l = fields_cl(m, v, clss(k));
        assert forall|i: int| 0 <= i < us.len() implies l[i] == clss(#[trigger] g[i]) by { assert(afield(m, os, k, i, us[i])); lemma_part_cls(k, off_at(os, i as nat)->Some_0, szal(m, us[i])->Some_0.0); }
        assert(flat_cl(m, x, vs, clsss(ks)) =~= clsss(r)) by {
            assert(clsss(ks).last() == clss(k));
            assert forall|i: int| 0 <= i < r.len() implies flat_cl(m, x, vs, clsss(ks))[i] == #[trigger] clsss(r)[i] by { if i >= n { assert(r[i] == g[i - n]); } }
        }
        if let Ok(f) = flat_of(m, x, vs) {
            assert forall|i: int| 0 <= i < r.len() implies vok(c, rm, mem, #[trigger] r[i], f[i].bs) && pds_ok(c, r[i]) by {
                if i < n { assert(vok(c, rm, mem, ks[i], vs[i].bs) && pds_ok(c, ks[i])); } else {
                    let h = i - n;
                    assert(afield(m, os, k, h, us[h]));
                    let (o, z) = (off_at(os, h as nat)->Some_0, szal(m, us[h])->Some_0.0);
                    lemma_raw_part(c, rm, mem, k, v.bs, o, z);
                    assert(r[i] == csub(k, o, z));
                    assert forall|y: int| 0 <= y < r[i].len() implies ((#[trigger] r[i][y]) matches Cell::P(d, _) ==> d.reg != 0 && pd_ok(c, d)) by { assert(r[i][y] == k[o + y]); }
                }
            }
        }
    }
}

} // verus!
