//! The ALU operations, NOT, NEG, INC, DEC and SETcc on memory of an exclusive region: `add [rdi + 8], esi`, `inc dword [rdi + 8]`, `sete [rdi + 12]`.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::*;
#[cfg(verus_keep_ghost)]
use crate::grp_arith::exec_un;
#[cfg(verus_keep_ghost)]
use crate::grp_arith_val::un_val;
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
use crate::tv_step::{rebased, Go};
use crate::tv_step_alu::{sym_flags, sym_val};
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_flags::*;
use crate::tv_step_opnd::*;
use crate::tv_step_rg::off_stack;
use crate::tv_step_src::*;
use crate::tv_step_un::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Whether the instruction writes, in one of the forms here, memory outside the stack frame, or is a conditional move from there.
pub fn is_rmw(a: &Arena, stk: u64, m: &MS, i: &Instr) -> (r: bool)
    requires a.wf(), ms_in(a.ns@, stk, *m),
{
    match *i { Instr::Alu { dst, .. } | Instr::Un { dst, .. } | Instr::Setcc { dst, .. } => off_stack(a, stk, m, dst), Instr::Cmov { src, .. } => off_stack(a, stk, m, src), _ => false }
}

/// A read's events in a longer arena.
pub proof fn lemma_rd_ext(a: Arena, b: Arena, q: Rho, rd: Option<usize>, n: u8)
    requires ext(a, b), ad_in(a.ns@, rd),
    ensures rd_ev(b.ns@, q, rd, n) == rd_ev(a.ns@, q, rd, n), ad_in(b.ns@, rd),
{
    lemma_ext(a, b);
    if let Some(ad) = rd { assert(a.has(ad)); }
}

#[verifier::spinoff_prover]
pub fn sym_alu_rg(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, op: Alu, w: Width, dst: Opnd, src: Opnd, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, Instr::Alu { op, w, dst, src }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(read_opnd);
    hide(write_opnd);
    hide(alu_val);
    hide(alu_flags);
    hide(exec_instr);
    hide(doit);
    hide(sl_vals);
    hide(rd_ev);
    if matches!(w, Width::W16) || matches!(op, Alu::Adc | Alu::Sbb | Alu::Cmp | Alu::Test) { return None; }
    let ghost i = Instr::Alu { op, w, dst, src };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_src(a, stk, gs, fs, m, dst, w)?;
    let ghost a1 = *a;
    let (y, rd2) = sym_src(a, stk, gs, fs, m, src, w)?;
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let v = sym_val(a, op, w, x, y);
    let ghost a3 = *a;
    let fl = sym_flags(a, op, w, x, y, v);
    let ghost a4 = *a;
    proof {
        lemma_ext(a2, a3);
        lemma_ext(a3, a4);
        lemma_ext_trans(a2, a3, a4);
        lemma_ext_trans(a0, a2, a4);
        lemma_ext_trans(a1, a2, a4);
        lemma_rd_ext(a1, a4, arbitrary(), rd, wn(w));
        lemma_rd_ext(a2, a4, arbitrary(), rd2, wn(w));
    }
    let ev = finish(a, stk, gs, fs, m, dst, w, v, fl, rd, rd2, l, Ghost(a0), Ghost(i), Ghost(None))?;
    proof {
        lemma_rel_ext(a0, a1, stk, m0);
        lemma_facts_ext(a0, a1, fs@);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            assert(finished(gs@, fs@, a0.ns@, m0, a4.ns@, a.ns@, *m, stk, i, l, dst, w, v, fl, rd, rd2, None, ev@, q, lay, s0, s));
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1) && rel(a1.ns@, q, lay, s0, m0, stk, s1));
            let (p, z) = (val(a1.ns@, q, x), val(a2.ns@, q, y));
            lemma_rd_ext(a1, a4, q, rd, wn(w));
            lemma_rd_ext(a2, a4, q, rd2, wn(w));
            let (r1, r2) = (rd_ev(a4.ns@, q, rd, wn(w)), rd_ev(a4.ns@, q, rd2, wn(w)));
            assert(read_opnd(s1, dst, w, s1.rip) == Some((p, r1)) && p < wmod(w));
            assert(read_opnd(s1, src, w, s1.rip) == Some((z, r2)) && z < wmod(w));
            assert(val(a2.ns@, q, x) == p);
            let o = alu_val(op, w, p, z, false);
            assert(val(a3.ns@, q, v) == o && val(a4.ns@, q, v) == o);
            assert(val(a3.ns@, q, x) == p && val(a3.ns@, q, y) == z);
            let f = alu_flags(op, w, p, z, false, o);
            assert(fl_ok(a4.ns@, q, fl_for(fl, q), f));
            let (s2, wl) = write_opnd(s1, dst, w, o, s1.rip)->Some_0;
            assert(exec_alu(lay.fs, i, s1) == Some((MState { flags: f, ..s2 }, r1 + r2 + wl)));
            crate::mem_run::lemma_disp(lay.fs, i, s1);
            assert(doit(i)) by { reveal(doit); }
        }
    }
    Some((None, ev))
}

#[verifier::spinoff_prover]
pub fn sym_un_rg(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, op: Unary, w: Width, dst: Opnd, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, Instr::Un { op, w, dst }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(read_opnd);
    hide(write_opnd);
    hide(un_val);
    hide(exec_instr);
    hide(doit);
    hide(sl_vals);
    hide(rd_ev);
    if matches!(w, Width::W16) || matches!(op, Unary::Bswap) { return None; }
    let ghost i = Instr::Un { op, w, dst };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_src(a, stk, gs, fs, m, dst, w)?;
    let ghost a1 = *a;
    let (v, fl) = sym_unval(a, op, w, x, m.fl);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_rd_ext(a1, a2, arbitrary(), rd, wn(w)); }
    let ev = finish(a, stk, gs, fs, m, dst, w, v, fl, rd, None, l, Ghost(a0), Ghost(i), Ghost(None))?;
    proof {
        lemma_rel_ext(a0, a1, stk, m0);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            assert(finished(gs@, fs@, a0.ns@, m0, a2.ns@, a.ns@, *m, stk, i, l, dst, w, v, fl, rd, None, None, ev@, q, lay, s0, s));
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1) && rel(a1.ns@, q, lay, s0, m0, stk, s1));
            let p = val(a1.ns@, q, x);
            lemma_rd_ext(a1, a2, q, rd, wn(w));
            let r1 = rd_ev(a2.ns@, q, rd, wn(w));
            assert(read_opnd(s1, dst, w, s1.rip) == Some((p, r1)) && p < wmod(w));
            assert(fl_ok(a1.ns@, q, m0.fl, s.flags)) by { reveal(mrel); }
            let z = val(a2.ns@, q, v);
            assert(un_post(a2.ns@, q, op, w, p, s.flags, v, fl_for(fl, q)));
            let f = un_val(op, w, p, s.flags, dst is Reg)->Some_0.1;
            assert(un_val(op, w, p, s1.flags, dst is Reg) == Some((z, f)) && fl_ok(a2.ns@, q, fl, f));
            let (s2, wl) = write_opnd(s1, dst, w, z, s1.rip)->Some_0;
            assert(r1 + rd_ev(a2.ns@, q, None, wn(w)) + wl =~= r1 + wl) by { reveal(rd_ev); }
            assert(exec_un(op, w, dst, s1) == Some((MState { flags: f, ..s2 }, r1 + wl)));
            assert(exec_instr(lay.fs, i, s1) == exec_un(op, w, dst, s1)) by { reveal(exec_instr); }
            assert(doit(i)) by { reveal(doit); }
        }
    }
    Some((None, ev))
}

#[verifier::spinoff_prover]
pub fn sym_setcc_rg(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, c: Cond, dst: Opnd, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, Instr::Setcc { c, dst }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(write_opnd);
    hide(exec_instr);
    hide(doit);
    hide(sl_vals);
    hide(rd_ev);
    hide(cond);
    let w = Width::W1;
    let ghost i = Instr::Setcc { c, dst };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let fl = m.fl;
    let t = cond_term(a, fl, c)?;
    let ghost a1 = *a;
    let ev = finish(a, stk, gs, fs, m, dst, w, t, fl, None, None, l, Ghost(a0), Ghost(i), Ghost(None))?;
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            assert(finished(gs@, fs@, a0.ns@, m0, a1.ns@, a.ns@, *m, stk, i, l, dst, w, t, fl, None, None, None, ev@, q, lay, s0, s));
            let s1 = next_of(s, l);
            assert(fl_ok(a0.ns@, q, m0.fl, s.flags)) by { reveal(mrel); }
            crate::tv_step_alu::lemma_fl_ext(a0, a1, q, fl, s1.flags);
            let x: u64 = if cond(c, s.flags)->Some_0 { 1 } else { 0 };
            assert(val(a1.ns@, q, t) == x);
            let (s2, wl) = write_opnd(s1, dst, w, x, s1.rip)->Some_0;
            let e = rd_ev(a1.ns@, q, None, wn(w));
            assert(e + e + wl =~= wl) by { reveal(rd_ev); }
            assert(s2.flags == s1.flags) by { reveal(write_opnd); }
            assert(exec_flag(lay.fs, i, s1) == Some((s2, wl)));
            assert(exec_instr(lay.fs, i, s1) == exec_flag(lay.fs, i, s1)) by { reveal(exec_instr); }
            assert(MState { flags: s1.flags, ..s2 } == s2);
            assert(doit(i)) by { reveal(doit); }
        }
    }
    Some((None, ev))
}

} // verus!
