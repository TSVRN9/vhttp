//! CMOVcc whose source lies outside the stack frame that the machine keeps, or in a place of it that MIR's memory holds: `cmove rbx, [rsp + 0x50]`. The place is read whether or not the condition holds.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::*;
#[cfg(verus_keep_ghost)]
use crate::grp_flag::exec_flag;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::exec_instr;
#[cfg(verus_keep_ghost)]
use crate::tv_step::Go;
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_flags::*;
use crate::tv_step_opnd::*;
use crate::tv_step_src::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

#[verifier::spinoff_prover]
pub fn sym_cmov_rg(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, c: Cond, w: Width, dst: Gpr, src: Opnd, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, Instr::Cmov { c, w, dst, src }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(read_opnd);
    hide(write_opnd);
    hide(exec_instr);
    hide(doit);
    hide(sl_vals);
    hide(rd_ev);
    hide(cond);
    if matches!(w, Width::W16) { return None; }
    let ghost i = Instr::Cmov { c, w, dst, src };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let fl = m.fl;
    let (y, rd) = sym_src(a, stk, gs, fs, m, src, w)?;
    let ghost a1 = *a;
    let (o, _) = sym_read(a, stk, m, Opnd::Reg(dst), w)?;
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_rel_ext(a0, a2, stk, m0); }
    let k = cond_term(a, fl, c)?;
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a1, a2, a3); lemma_ext_trans(a0, a2, a3); lemma_ext(a1, a3); lemma_rel_ext(a0, a3, stk, m0); }
    let v = crate::tv_select::select(a, k, y, o);
    let ghost a4 = *a;
    proof {
        lemma_ext_trans(a1, a3, a4);
        lemma_ext_trans(a0, a3, a4);
        lemma_ext(a1, a4);
        lemma_rel_ext(a0, a4, stk, m0);
        lemma_facts_ext(a0, a4, fs@);
        crate::tv_step_rmw::lemma_rd_ext(a1, a4, arbitrary(), rd, wn(w));
    }
    let ev = finish(a, stk, gs, fs, m, Opnd::Reg(dst), w, v, fl, rd, None, l, Ghost(a0), Ghost(i), Ghost(None))?;
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            assert(finished(gs@, fs@, a0.ns@, m0, a4.ns@, a.ns@, *m, stk, i, l, Opnd::Reg(dst), w, v, fl, rd, None, None, ev@, q, lay, s0, s));
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            lemma_rel_ext(a0, a1, stk, m0);
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1) && rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(fl_ok(a0.ns@, q, m0.fl, s.flags)) by { reveal(mrel); }
            crate::tv_step_alu::lemma_fl_ext(a0, a2, q, fl, s1.flags);
            crate::tv_step_alu::lemma_fl_ext(a0, a4, q, fl, s1.flags);
            let b = cond(c, s1.flags)->Some_0;
            assert(cond(c, s1.flags) == Some(b) && val(a3.ns@, q, k) == b2u(b));
            crate::tv_step_rmw::lemma_rd_ext(a1, a4, q, rd, wn(w));
            let (p, r1) = (val(a1.ns@, q, y), rd_ev(a4.ns@, q, rd, wn(w)));
            assert(read_opnd(s1, src, w, s1.rip) == Some((p, r1)) && p < wmod(w));
            let z = val(a2.ns@, q, o);
            assert(z == (s1.gpr[gpr_index(dst) as int] as nat % wmod(w)) as u64) by {
                assert(read_opnd(s1, Opnd::Reg(dst), w, s1.rip)->Some_0.0 == z);
                reveal(read_opnd);
            }
            lemma_ext_val(a1, a3, q, y);
            lemma_ext_val(a2, a3, q, o);
            let x: u64 = if b { p } else { z };
            assert(val(a4.ns@, q, v) == x);
            let (s2, wl) = write_opnd(s1, Opnd::Reg(dst), w, x, s1.rip)->Some_0;
            assert(wl =~= Seq::<Leak>::empty() && s2.flags == s1.flags) by { reveal(write_opnd); }
            assert(r1 + rd_ev(a4.ns@, q, None, wn(w)) + wl =~= r1 + wl) by { reveal(rd_ev); }
            assert(exec_flag(lay.fs, i, s1) == Some((s2, r1 + wl)));
            assert(exec_instr(lay.fs, i, s1) == exec_flag(lay.fs, i, s1)) by { reveal(exec_instr); }
            assert(MState { flags: s1.flags, ..s2 } == s2);
            assert(doit(i)) by { reveal(doit); }
        }
    }
    Some((None, ev))
}

} // verus!
