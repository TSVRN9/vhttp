//! CMP and TEST whose first operand is in memory, a stack slot or a region: the flags of `tv_step_alu`, no write.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::{alu_flags, alu_val};
#[cfg(verus_keep_ghost)]
use crate::tv_step_flags::fl_for;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr};
#[cfg(verus_keep_ghost)]
use crate::tv_step::Go;
use crate::tv_step_alu::*;
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_opnd::*;
use crate::tv_step_src::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

#[verifier::spinoff_prover]
pub fn sym_cmp(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, op: Alu, w: Width, dst: Opnd, src: Opnd, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, Instr::Alu { op, w, dst, src }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(read_opnd);
    hide(alu_val);
    hide(alu_flags);
    hide(sl_vals);
    hide(rd_ev);
    hide(exec_instr);
    if matches!(w, Width::W16) || !(matches!(op, Alu::Cmp) || matches!(op, Alu::Test)) { return None; }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_src(a, stk, gs, fs, m, dst, w)?;
    let ghost a1 = *a;
    let (y, rd2) = sym_src(a, stk, gs, fs, m, src, w)?;
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let v = sym_val(a, op, w, x, y);
    let ghost a3 = *a;
    let fl = sym_flags(a, op, w, x, y, v);
    proof {
        lemma_ext_trans(a2, a3, *a);
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_ext(a1, *a);
        lemma_ext(a2, *a);
    }
    m.fl = fl;
    m.pc = m.pc + l;
    let ghost m2 = MS { g: m0.g, fl: m0.fl, stk: m0.stk, pc: m.pc, log: m0.log, x: m0.x, hs: m0.hs };
    let n = wn_x(w);
    let ev = evs2(rd, rd2, None, n, Ghost(a.ns@));
    proof {
        lemma_rel_ext(a0, *a, stk, m0);
        assert(ms_in(a.ns@, stk, *m)) by { assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len()); }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, Instr::Alu { op, w, dst, src }, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let (u, z) = (val(a3.ns@, q, x), val(a3.ns@, q, y));
            assert(u < wmod(w) && z < wmod(w) && val(a3.ns@, q, v) == alu_val(op, w, u, z, false) ==> fl_ok(a.ns@, q, fl_for(fl, q), alu_flags(op, w, u, z, false, val(a3.ns@, q, v))));
            lemma_cmp_state(a0, a1, a2, a3, *a, gs@, fs@, m0, m2, *m, stk, op, w, dst, src, l, x, y, v, rd, rd2, ev@, q, lay, s0, s);
        }
    }
    Some((None, ev))
}

/// One state's step.
#[verifier::spinoff_prover]
proof fn lemma_cmp_state(a0: Arena, a1: Arena, a2: Arena, a3: Arena, a: Arena, gs: Seq<Rg>, fs: Seq<Fact>, m0: MS, m2: MS, m: MS, stk: u64, op: Alu, w: Width,
    dst: Opnd, src: Opnd, l: u64, x: usize, y: usize, v: usize, rd: Option<usize>, rd2: Option<usize>, ev: Seq<SL>, q: Rho, lay: Layout, s0: MState, s: MState)
    requires
        ext(a0, a1), ext(a1, a2), ext(a2, a3), ext(a3, a), ext(a0, a2), a0.wf(), a1.wf(), a2.wf(), a3.wf(), a.wf(), op is Cmp || op is Test, !(w is W16), 1 <= l <= 15,
        m0.pc + l <= u64::MAX, m2 == (MS { g: m0.g, fl: m0.fl, stk: m0.stk, pc: (m0.pc + l) as u64, log: m0.log, x: m0.x, hs: m0.hs }),
        m.pc == m2.pc, m.g == m0.g, m.stk == m0.stk && m.hs == m0.hs, m.log == m0.log, m.x == m0.x, ms_in(a0.ns@, stk, m0), a1.has(x), a2.has(y), a3.has(v), facts_in(a0.ns@, fs),
        ad_in(a1.ns@, rd), ad_in(a2.ns@, rd2), q.gs == gs, facts_ok(a0.ns@, q, fs), pre(a0.ns@, q, lay, s0, m0, stk, s),
        ({
            let s1 = next_of(s, l);
            &&& rel(a0.ns@, q, lay, s0, m0, stk, s1) ==> read_opnd(s1, dst, w, s1.rip) == Some((val(a1.ns@, q, x), rd_ev(a1.ns@, q, rd, wn(w)))) && val(a1.ns@, q, x) < wmod(w)
            &&& rel(a1.ns@, q, lay, s0, m0, stk, s1) && facts_ok(a1.ns@, q, fs) ==>
                read_opnd(s1, src, w, s1.rip) == Some((val(a2.ns@, q, y), rd_ev(a2.ns@, q, rd2, wn(w)))) && val(a2.ns@, q, y) < wmod(w)
        }),
        val(a2.ns@, q, x) < wmod(w) && val(a2.ns@, q, y) < wmod(w) ==> val(a3.ns@, q, v) == alu_val(op, w, val(a2.ns@, q, x), val(a2.ns@, q, y), false),
        val(a3.ns@, q, x) < wmod(w) && val(a3.ns@, q, y) < wmod(w) && val(a3.ns@, q, v) == alu_val(op, w, val(a3.ns@, q, x), val(a3.ns@, q, y), false)
            ==> fl_ok(a.ns@, q, m.fl, alu_flags(op, w, val(a3.ns@, q, x), val(a3.ns@, q, y), false, val(a3.ns@, q, v))),
        sl_vals(a.ns@, q, ev) == rd_ev(a.ns@, q, rd, wn(w)) + rd_ev(a.ns@, q, rd2, wn(w)) + wr_ev(a.ns@, q, None, wn(w)),
    ensures eff_at(a.ns@, m, Instr::Alu { op, w, dst, src }, l as nat, Go::On, None, ev, q, lay, s0, s),
{
    hide(op_val);
    hide(mrel);
    hide(read_opnd);
    hide(alu_val);
    hide(alu_flags);
    hide(sl_vals);
    hide(fl_ok);
    hide(eff_at);
    let s1 = next_of(s, l);
    lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
    lemma_rel_ext(a0, a1, stk, m0);
    assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
    lemma_facts_ext(a0, a1, fs);
    lemma_ext_val(a1, a2, q, x);
    lemma_ext_val(a2, a3, q, x);
    lemma_ext_val(a2, a3, q, y);
    lemma_ext_trans(a2, a3, a);
    lemma_ext_trans(a0, a2, a);
    lemma_ext_trans(a1, a2, a);
    lemma_rel_ext(a0, a, stk, m0);
    lemma_rel_pc(a.ns@, q, lay, s0, m0, stk, s1, m2.pc);
    let (rl, rl2) = (rd_ev(a1.ns@, q, rd, wn(w)), rd_ev(a2.ns@, q, rd2, wn(w)));
    assert(rd_ev(a.ns@, q, rd, wn(w)) == rl && rd_ev(a.ns@, q, rd2, wn(w)) == rl2) by {
        if let Some(ad) = rd { lemma_ext_val(a1, a, q, ad); }
        if let Some(ad) = rd2 { lemma_ext_val(a2, a, q, ad); }
    }
    lemma_alu(a, m2, m, stk, l, op, w, dst, src, ev, q, lay, s0, s, val(a1.ns@, q, x), val(a2.ns@, q, y), rl, rl2, s1, Seq::<Leak>::empty());
}

} // verus!
