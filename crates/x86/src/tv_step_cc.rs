//! `tv_step`'s condition forms: SETcc and CMOVcc.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_flag::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr};
#[cfg(verus_keep_ghost)]
use crate::tv_step::rebased;
use crate::tv_step::Go;
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_flags::*;
use crate::tv_step_opnd::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// A step that falls through: from the instruction's effect and the relation at the new state.
pub proof fn lemma_on(n1: Seq<Node>, m1: MS, m: MS, stk: u64, pc0: u64, l: u64, i: Instr, vt: Option<Vec<usize>>, ev: Seq<SL>,
    q: Rho, lay: Layout, s0: MState, s: MState, s3: MState)
    requires
        1 <= l <= 15, pc0 + l <= u64::MAX, m.pc == pc0 + l, m.g == m1.g, m.fl == m1.fl, m.stk == m1.stk && m.hs == m1.hs, m.log == m1.log, m.x == m1.x,
        s.rip == wrap(lay.base + pc0), rel(n1, q, lay, s0, m1, stk, s3), s3.rip == wrap(s.rip + l),
        exec_instr(lay.fs, rebased(lay.base, i), at_rip(s, wrap(s.rip + l))) == Some((s3, sl_vals(n1, q, ev))),
        doit(rebased(lay.base, i)) <==> vt is None,
        vt matches Some(v) ==> data_operands(rebased(lay.base, i), at_rip(s, wrap(s.rip + l))) == vals(n1, q, v@),
    ensures eff_at(n1, m, i, l as nat, Go::On, vt, ev, q, lay, s0, s),
{
    hide(mrel);
    hide(exec_instr);
    hide(doit);
    hide(data_operands);
    lemma_rel_pc(n1, q, lay, s0, m1, stk, s3, m.pc);
    lemma_next(lay.base, pc0, l as nat);
}

/// SETcc: the condition's term is the byte written.
#[verifier::spinoff_prover]
pub fn sym_setcc(a: &mut Arena, stk: u64, m: &mut MS, c: Cond, dst: Opnd, l: u64)
    -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Setcc { c, dst }, l as nat, go, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(write_opnd);
    hide(sl_vals);
    hide(wr_ev);
    hide(cond);
    let ghost a0 = *a;
    let ghost m0 = *m;
    let t = cond_term(a, m.fl, c)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let wr = sym_write(a, stk, m, dst, Width::W1, t)?;
    let ghost m1 = *m;
    m.pc = m.pc + l;
    proof {
        lemma_ext_trans(a0, a1, *a);
    }
    let ev = evs(None, wr, 1, Ghost(a.ns@));
    proof {
        let i = Instr::Setcc { c, dst };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            lemma_rel_ext(a0, a1, stk, m0);
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(fl_ok(a0.ns@, q, m0.fl, s.flags)) by { reveal(mrel); }
            let b = cond(c, s.flags)->Some_0;
            let x: u64 = if b { 1 } else { 0 };
            assert(val(a1.ns@, q, t) == x);
            let out = write_opnd(s1, dst, Width::W1, x, s1.rip);
            assert(out is Some && rel(a.ns@, q, lay, s0, m1, stk, out->Some_0.0) && out->Some_0.0.rip == s1.rip
                && out->Some_0.1 == wr_ev(a.ns@, q, wr, 1));
            let (s2, wl) = out->Some_0;
            assert(exec_flag(lay.fs, i, s1) == Some((s2, wl)));
            assert(sl_vals(a.ns@, q, ev@) =~= wl) by { reveal(rd_ev); }
            lemma_on(a.ns@, m1, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s2);
        }
    }
    Some((Go::On, None, ev))
}

/// `old ^ ((old ^ v) & (0 - t))` is `v` when `t` is 1 and `old` when it is 0.
proof fn lemma_select(old: u64, v: u64, b: bool)
    ensures
        old ^ ((old ^ v) & op_val(Op::Sub, 0, b2u(b))) == (if b { v } else { old }),
{
    let m = op_val(Op::Sub, 0, b2u(b));
    assert(m == if b { 0xffff_ffff_ffff_ffffu64 } else { 0 });
    assert(old ^ ((old ^ v) & 0xffff_ffff_ffff_ffffu64) == v) by (bit_vector);
    assert(old ^ ((old ^ v) & 0u64) == old) by (bit_vector);
}

/// The term of `if t { v } else { old }` for a 0/1 term `t`.
#[verifier::spinoff_prover]
pub fn sym_select(a: &mut Arena, t: usize, v: usize, o: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(t), old(a).has(v), old(a).has(o),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho, b: bool| #![trigger val(final(a).ns@, q, r), b2u(b)]
            val(old(a).ns@, q, t) == b2u(b) ==> val(final(a).ns@, q, r) == (if b { val(old(a).ns@, q, v) } else { val(old(a).ns@, q, o) }),
{
    hide(op_val);
    let ghost a0 = *a;
    let zero = konst(a, 0);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let mask = bin(a, Op::Sub, zero, t, FUEL);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); }
    let diff = bin(a, Op::Xor, o, v, FUEL);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); lemma_ext(a0, a3); }
    let both = bin(a, Op::And, diff, mask, FUEL);
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a0, a3, a4); lemma_ext(a0, a4); }
    let r = bin(a, Op::Xor, o, both, FUEL);
    proof {
        lemma_ext_trans(a0, a4, *a);
        assert forall|q: Rho, b: bool| #![trigger val(a.ns@, q, r), b2u(b)] val(a0.ns@, q, t) == b2u(b)
            implies val(a.ns@, q, r) == (if b { val(a0.ns@, q, v) } else { val(a0.ns@, q, o) }) by {
            let (p, y) = (val(a0.ns@, q, o), val(a0.ns@, q, v));
            assert(a0.has(t) && a0.has(v) && a0.has(o));
            assert(a1.has(zero) && a2.has(mask) && a3.has(diff) && a4.has(both));
            let k = op_val(Op::Sub, 0, b2u(b));
            assert(val(a2.ns@, q, mask) == k);
            assert(val(a3.ns@, q, diff) == p ^ y) by { reveal(op_val); }
            assert(val(a4.ns@, q, both) == (p ^ y) & k) by { reveal(op_val); }
            assert(val(a.ns@, q, r) == p ^ ((p ^ y) & k)) by { reveal(op_val); }
            lemma_select(p, y, b);
        }
    }
    r
}

/// CMOVcc: the source is read, then the register written with one of the two, both at width `w`.
#[verifier::spinoff_prover]
pub fn sym_cmov(a: &mut Arena, stk: u64, m: &mut MS, c: Cond, w: Width, dst: Gpr, src: Opnd, l: u64)
    -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Cmov { c, w, dst, src }, l as nat, go, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(read_opnd);
    hide(write_opnd);
    hide(sl_vals);
    hide(rd_ev);
    hide(wr_ev);
    hide(cond);
    if matches!(w, Width::W16) {
        return None;
    }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let k = cond_term(a, m.fl, c)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let (y, rd) = sym_read(a, stk, m, src, w)?;
    let ghost a2 = *a;
    proof {
        lemma_rel_ext(a1, a2, stk, m0);
        lemma_ext_trans(a0, a1, a2);
    }
    let (o, _) = sym_read(a, stk, m, Opnd::Reg(dst), w)?;
    let ghost a3 = *a;
    proof {
        lemma_rel_ext(a2, a3, stk, m0);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a1, a2, a3);
        lemma_ext(a1, a3);
        lemma_ext(a2, a3);
    }
    let v = crate::tv_select::select(a, k, y, o);
    let ghost a4 = *a;
    proof {
        lemma_rel_ext(a3, a4, stk, m0);
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a1, a3, a4);
        lemma_ext_trans(a2, a3, a4);
    }
    let wr = sym_write(a, stk, m, Opnd::Reg(dst), w, v)?;
    let ghost m1 = *m;
    m.pc = m.pc + l;
    proof {
        lemma_ext_trans(a0, a4, *a);
        lemma_ext_trans(a2, a4, *a);
    }
    let n = wn_x(w);
    let ev = evs(rd, None, n, Ghost(a.ns@));
    proof {
        let i = Instr::Cmov { c, w, dst, src };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            lemma_rel_ext(a0, a1, stk, m0);
            lemma_rel_ext(a1, a2, stk, m0);
            lemma_rel_ext(a2, a3, stk, m0);
            lemma_rel_ext(a3, a4, stk, m0);
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a2.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a3.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a4.ns@, q, lay, s0, m0, stk, s1));
            assert(fl_ok(a0.ns@, q, m0.fl, s.flags)) by { reveal(mrel); }
            let b = cond(c, s.flags)->Some_0;
            assert(cond(c, s1.flags) == Some(b));
            assert(val(a1.ns@, q, k) == b2u(b));
            let (p, rl) = (val(a2.ns@, q, y), rd_ev(a2.ns@, q, rd, n));
            assert(read_opnd(s1, src, w, s1.rip) == Some((p, rl)));
            let z = val(a3.ns@, q, o);
            assert(z == (s1.gpr[gpr_index(dst) as int] as nat % wmod(w)) as u64) by {
                assert(read_opnd(s1, Opnd::Reg(dst), w, s1.rip)->Some_0.0 == z);
                reveal(read_opnd);
            }
            lemma_ext_val(a1, a3, q, k);
            lemma_ext_val(a2, a3, q, y);
            let x: u64 = if b { p } else { z };
            assert(val(a4.ns@, q, v) == x);
            let out = write_opnd(s1, Opnd::Reg(dst), w, x, s1.rip);
            assert(out is Some && rel(a.ns@, q, lay, s0, m1, stk, out->Some_0.0) && out->Some_0.0.rip == s1.rip
                && out->Some_0.1 == wr_ev(a.ns@, q, wr, n));
            let (s2, wl) = out->Some_0;
            assert(wl =~= Seq::<Leak>::empty()) by { reveal(wr_ev); }
            assert(exec_flag(lay.fs, i, s1) == Some((s2, rl + wl)));
            assert(sl_vals(a.ns@, q, ev@) =~= rl + wl) by {
                reveal(rd_ev);
                reveal(wr_ev);
                if let Some(ad) = rd { assert(a2.has(ad)); lemma_ext_val(a2, *a, q, ad); }
            }
            lemma_on(a.ns@, m1, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s2);
        }
    }
    Some((Go::On, None, ev))
}

} // verus!
