//! DIV at widths 2, 4 and 8 whose high half (`dx`, `edx`, `rdx`) is the constant 0 and whose divisor the facts of the path make other than 0
//! (`tv_div_term::nonzero`): the quotient of `rax` then fits, so neither cause of #DE can arise. Quotient and remainder are the terms MIR's `/`
//! and `%` build. No flag is tracked after one. DIV is off Intel's DOIT list: `rax`, `rdx` and the divisor leak. Refused: a divisor that may be
//! 0, a high half not known to be 0, one byte, IDIV.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_arith::*;
#[cfg(verus_keep_ghost)]
use crate::grp_arith_val::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr};
use crate::tv_div_term::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, Go};
use crate::tv_step_base::*;
use crate::tv_step_cc::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_flags::*;
use crate::tv_step_opnd::*;
use crate::tv_step_src::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Without a high half no fault but a divisor of 0.
#[verifier::spinoff_prover]
proof fn lemma_div_nums(w: Width, b: u64, rax: u64, rdx: u64)
    requires w is W2 || w is W4 || w is W8, 0 < b < wmod(w), rdx as nat % wmod(w) == 0,
    ensures ({
        let x = (rax as nat % wmod(w)) as int;
        &&& div_val(w, b, rax, rdx) == Some(((x / b as int) as nat, (x % b as int) as nat, div_flags()))
        &&& 0 <= x / b as int && x / b as int <= u64::MAX && 0 <= x % b as int && x % b as int <= u64::MAX
    }),
{
    let x = (rax as nat % wmod(w)) as int;
    vstd::arithmetic::div_mod::lemma_small_mod(b as nat, wmod(w));
    assert(0 * wmod(w) == 0) by (nonlinear_arith);
    assert(dividend(w, rax, rdx) == x);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(x, 1, b as int);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(x, b as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(x, b as int);
}

/// The machine's side.
#[verifier::spinoff_prover]
proof fn lemma_div_exec(fs: u64, w: Width, src: Opnd, s: MState, b: u64, rl: Seq<Leak>, lo: nat, hi: nat)
    requires
        read_opnd(s, src, w, s.rip) == Some((b, rl)), div_val(w, b, s.gpr[0], s.gpr[2]) == Some((lo, hi, div_flags())),
    ensures
        exec_instr(fs, Instr::MulDiv { op: MulDiv::Div, w, src }, s) == Some((MState { gpr: put_pair(s.gpr, w, lo, hi), flags: div_flags(), ..s }, rl)),
{
    hide(read_opnd);
    hide(div_val);
    hide(put_pair);
    hide(div_flags);
    assert(muldiv_val(MulDiv::Div, w, b, s.gpr[0], s.gpr[2]) == div_val(w, b, s.gpr[0], s.gpr[2]));
    assert(exec_instr(fs, Instr::MulDiv { op: MulDiv::Div, w, src }, s) == exec_muldiv(MulDiv::Div, w, src, s));
}

/// What leaks.
#[verifier::spinoff_prover]
proof fn lemma_div_leak(w: Width, src: Opnd, s: MState, b: u64, rl: Seq<Leak>)
    requires read_opnd(s, src, w, s.rip) == Some((b, rl)),
    ensures
        !doit(Instr::MulDiv { op: MulDiv::Div, w, src }),
        data_operands(Instr::MulDiv { op: MulDiv::Div, w, src }, s) == seq![s.gpr[0], s.gpr[2], b],
{
    hide(read_opnd);
    assert(rv(s, src, w) == b);
}

/// The step from the values of the operands: `ax` the low part of `rax`, `d` that of `rdx`.
#[verifier::spinoff_prover]
proof fn lemma_div_all(fs: u64, w: Width, src: Opnd, s: MState, b: u64, rl: Seq<Leak>, ax: u64, d: u64, l0: u64, h0: u64)
    requires
        w is W2 || w is W4 || w is W8, read_opnd(s, src, w, s.rip) == Some((b, rl)), 0 < b < wmod(w), d == 0,
        read_opnd(s, Opnd::Reg(Gpr::Rax), w, s.rip) == Some((ax, Seq::<Leak>::empty())),
        read_opnd(s, Opnd::Reg(Gpr::Rdx), w, s.rip) == Some((d, Seq::<Leak>::empty())),
        l0 == ax as int / b as int, h0 == ax as int % b as int,
    ensures ({
        let i = Instr::MulDiv { op: MulDiv::Div, w, src };
        &&& exec_instr(fs, i, s) == Some((MState { gpr: put_pair(s.gpr, w, l0 as nat, h0 as nat), flags: div_flags(), ..s }, rl))
        &&& !doit(i)
        &&& data_operands(i, s) == seq![s.gpr[0], s.gpr[2], b]
        &&& ax < wmod(w)
    }),
{
    hide(exec_instr);
    hide(doit);
    hide(data_operands);
    hide(put_pair);
    hide(div_val);
    assert(gpr_index(Gpr::Rax) == 0 && gpr_index(Gpr::Rdx) == 2);
    assert(ax == s.gpr[0] as nat % wmod(w) && d == s.gpr[2] as nat % wmod(w));
    lemma_div_nums(w, b, s.gpr[0], s.gpr[2]);
    lemma_div_exec(fs, w, src, s, b, rl, l0 as nat, h0 as nat);
    lemma_div_leak(w, src, s, b, rl);
}

proof fn lemma_small(u: u64, v: u64)
    requires v != 0,
    ensures 0 <= u as int / v as int <= u, 0 <= u as int % v as int <= u,
{
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(u as int, 1, v as int);
    vstd::arithmetic::div_mod::lemma_div_basics(u as int);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(u as int, v as int);
    vstd::arithmetic::div_mod::lemma_mod_decreases(u as nat, v as nat);
}

/// The quotient and the remainder of `x0` by `y0`, once neither fault can arise; `h` is the high half.
#[verifier::spinoff_prover]
fn div_terms(a: &mut Arena, fs: &Vec<Fact>, w: Width, x0: usize, h: usize, y0: usize) -> (r: Option<(usize, usize)>)
    requires old(a).wf(), old(a).has(x0), old(a).has(h), old(a).has(y0), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((lo, hi)) ==> final(a).has(lo) && final(a).has(hi) && forall|q: Rho|
            #![trigger val(final(a).ns@, q, lo)] #![trigger val(final(a).ns@, q, hi)] facts_ok(old(a).ns@, q, fs@) ==> {
                let (u, v) = (val(old(a).ns@, q, x0) as int, val(old(a).ns@, q, y0) as int);
                &&& val(old(a).ns@, q, h) == 0 && v != 0
                &&& val(final(a).ns@, q, lo) == u / v && val(final(a).ns@, q, hi) == u % v
            },
{
    hide(op_val);
    hide(facts_ok);
    let ghost a0 = *a;
    if !matches!(as_const(a, h), Some(0)) { return None; }
    let (x, y) = if matches!(w, Width::W4) { (full(a, fs, x0), full(a, fs, y0)) } else { (x0, y0) };
    if !nonzero(a, fs, y) && !nonzero(a, fs, y0) { return None; }
    let lo = t_quot(a, x, y);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let hi = t_rem(a, x, y);
    proof {
        lemma_ext(a1, *a);
        lemma_ext_trans(a0, a1, *a);
        lemma_node_const(a0, h, 0);
        assert forall|q: Rho| #![trigger val(a.ns@, q, lo)] #![trigger val(a.ns@, q, hi)] facts_ok(a0.ns@, q, fs@) implies {
                let (u, v) = (val(a0.ns@, q, x0) as int, val(a0.ns@, q, y0) as int);
                &&& val(a0.ns@, q, h) == 0 && v != 0
                &&& val(a.ns@, q, lo) == u / v && val(a.ns@, q, hi) == u % v
            } by {
            assert(val(a0.ns@, q, y) == val(a0.ns@, q, y0) && val(a0.ns@, q, x) == val(a0.ns@, q, x0));
            assert(val(a1.ns@, q, y) == val(a0.ns@, q, y0) && val(a1.ns@, q, x) == val(a0.ns@, q, x0));
            assert(val(a.ns@, q, lo) == val(a1.ns@, q, lo));
        }
    }
    Some((lo, hi))
}

/// `rax` and `rdx` written. At 32 bits the values, which are below 2^32, are the whole registers: the terms need no cut.
#[verifier::spinoff_prover]
fn put_two(a: &mut Arena, stk: u64, m: &mut MS, w: Width, lo: usize, hi: usize)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), old(a).has(lo), old(a).has(hi), !(w is W1 || w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), ms_in(final(a).ns@, stk, *final(m)),
        final(m).fl == old(m).fl, final(m).pc == old(m).pc, final(m).stk == old(m).stk,
        forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *old(m), stk, s)
            && val(old(a).ns@, q, lo) < wmod(w) && val(old(a).ns@, q, hi) < wmod(w) ==>
            rel(final(a).ns@, q, lay, s0, *final(m), stk,
                MState { gpr: put_pair(s.gpr, w, val(old(a).ns@, q, lo) as nat, val(old(a).ns@, q, hi) as nat), ..s }),
{
    hide(op_val);
    hide(mrel);
    hide(ms_in);
    hide(merge_gpr);
    let ghost a0 = *a;
    let ghost m0 = *m;
    let ww = if matches!(w, Width::W4) { Width::W8 } else { w };
    write_reg(a, stk, m, Gpr::Rax, ww, false, lo);
    let ghost a1 = *a;
    let ghost m1 = *m;
    proof { lemma_ext(a0, a1); }
    write_reg(a, stk, m, Gpr::Rdx, ww, false, hi);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s)
            && val(a0.ns@, q, lo) < wmod(w) && val(a0.ns@, q, hi) < wmod(w) implies
            rel(a.ns@, q, lay, s0, *m, stk, MState { gpr: put_pair(s.gpr, w, val(a0.ns@, q, lo) as nat, val(a0.ns@, q, hi) as nat), ..s }) by {
            lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, s);
            let (l0, h0) = (val(a0.ns@, q, lo), val(a0.ns@, q, hi));
            assert(gpr_index(Gpr::Rax) == 0 && gpr_index(Gpr::Rdx) == 2 && s.gpr.len() == 16);
            let g1 = s.gpr.update(0, merged(s.gpr[0], ww, false, l0));
            let t1 = MState { gpr: g1, ..s };
            assert(rel(a1.ns@, q, lay, s0, m1, stk, t1));
            assert(val(a1.ns@, q, hi) == h0);
            let g2 = g1.update(2, merged(g1[2], ww, false, h0));
            assert(t1.gpr[2] == g1[2]);
            assert(rel(a.ns@, q, lay, s0, *m, stk, MState { gpr: g2, ..t1 }));
            assert(g1[2] == s.gpr[2]);
            assert(merged(s.gpr[0], ww, false, l0) == merged(s.gpr[0], w, false, l0) && merged(g1[2], ww, false, h0) == merged(g1[2], w, false, h0)) by { reveal(merge_gpr); }
            assert(g2 == put_pair(s.gpr, w, l0 as nat, h0 as nat));
        }
    }
}

/// What the first half of the step knows, in a state `s` of the machine: the operands and the two results.
pub open spec fn divided(n: Seq<Node>, q: Rho, fs: u64, w: Width, src: Opnd, s: MState, y0: usize, rd: Option<usize>, lo: usize, hi: usize) -> bool {
    let i = Instr::MulDiv { op: MulDiv::Div, w, src };
    let (l0, h0) = (val(n, q, lo), val(n, q, hi));
    &&& l0 < wmod(w) && h0 < wmod(w)
    &&& exec_instr(fs, i, s) == Some((MState { gpr: put_pair(s.gpr, w, l0 as nat, h0 as nat), flags: div_flags(), ..s }, rd_ev(n, q, rd, wn(w))))
    &&& !doit(i)
    &&& data_operands(i, s) == seq![s.gpr[0], s.gpr[2], val(n, q, y0)]
}

/// The operands read and divided: the divisor, the address it is at, the quotient and the remainder.
#[verifier::spinoff_prover]
fn div_vals(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &MS, w: Width, src: Opnd) -> (r: Option<(usize, Option<usize>, usize, usize)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@), w is W2 || w is W4 || w is W8,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((y0, rd, lo, hi)) ==> final(a).has(y0) && ad_in(final(a).ns@, rd) && final(a).has(lo) && final(a).has(hi)
            && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *m, stk, s) && q.gs == gs@
                && facts_ok(old(a).ns@, q, fs@) ==> divided(final(a).ns@, q, lay.fs, w, src, s, y0, rd, lo, hi),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(read_opnd);
    hide(ms_in);
    hide(put_pair);
    hide(exec_instr);
    hide(doit);
    hide(data_operands);
    let ghost a0 = *a;
    let (y0, rd) = sym_src(a, stk, gs, fs, m, src, w)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, *m); }
    let x0 = read_reg(a, stk, m, Gpr::Rax, w);
    let ghost a2 = *a;
    proof { lemma_rel_ext(a1, a2, stk, *m); lemma_ext_trans(a0, a1, a2); lemma_ext(a1, a2); }
    let h = read_reg(a, stk, m, Gpr::Rdx, w);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext(a2, a3); lemma_ext_trans(a1, a2, a3); lemma_ext(a1, a3); lemma_facts_ext(a0, a3, fs@); }
    let (lo, hi) = div_terms(a, fs, w, x0, h, y0)?;
    proof {
        lemma_ext_trans(a0, a3, *a);
        lemma_ext_trans(a1, a3, *a);
        lemma_ext(a1, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@
                && facts_ok(a0.ns@, q, fs@) implies divided(a.ns@, q, lay.fs, w, src, s, y0, rd, lo, hi) by {
            assert(rel(a1.ns@, q, lay, s0, *m, stk, s));
            assert(rel(a2.ns@, q, lay, s0, *m, stk, s));
            assert(facts_ok(a3.ns@, q, fs@));
            let b = val(a1.ns@, q, y0);
            let rl = rd_ev(a1.ns@, q, rd, wn(w));
            assert(read_opnd(s, src, w, s.rip) == Some((b, rl)) && b < wmod(w));
            let ax = val(a2.ns@, q, x0);
            let d = val(a3.ns@, q, h);
            assert(read_opnd(s, Opnd::Reg(Gpr::Rax), w, s.rip) == Some((ax, Seq::<Leak>::empty())));
            assert(read_opnd(s, Opnd::Reg(Gpr::Rdx), w, s.rip) == Some((d, Seq::<Leak>::empty())));
            assert(val(a3.ns@, q, y0) == b && val(a3.ns@, q, x0) == ax);
            let (l0, h0) = (val(a.ns@, q, lo), val(a.ns@, q, hi));
            assert(l0 == ax as int / b as int && h0 == ax as int % b as int && b != 0 && d == 0);
            lemma_small(ax, b);
            lemma_div_all(lay.fs, w, src, s, b, rl, ax, d, l0, h0);
            assert(rd_ev(a.ns@, q, rd, wn(w)) == rl) by { if let Some(ad) = rd { assert(a1.has(ad)); } }
            assert(val(a.ns@, q, y0) == b);
        }
    }
    Some((y0, rd, lo, hi))
}

/// The state after the division, from `s`: `a1` has the operands and the results, `a2` the registers they went to.
proof fn lemma_div_at(a0: Arena, a1: Arena, a2: Arena, stk: u64, m0: MS, m2: MS, m: MS, w: Width, src: Opnd, l: u64, y0: usize, rd: Option<usize>, lo: usize, hi: usize,
    v: Vec<usize>, ev: Seq<SL>, q: Rho, lay: Layout, s0: MState, s: MState)
    requires
        ext(a0, a1), ext(a1, a2), ms_in(a0.ns@, stk, m0), 1 <= l <= 15, m0.pc + l <= u64::MAX, a1.has(y0), a1.has(lo), a1.has(hi),
        pre(a0.ns@, q, lay, s0, m0, stk, s), rel(a0.ns@, q, lay, s0, m0, stk, next_of(s, l)), divided(a1.ns@, q, lay.fs, w, src, next_of(s, l), y0, rd, lo, hi),
        rel(a2.ns@, q, lay, s0, m2, stk, MState { gpr: put_pair(next_of(s, l).gpr, w, val(a1.ns@, q, lo) as nat, val(a1.ns@, q, hi) as nat), ..next_of(s, l) }),
        v@ == seq![m0.g@[0], m0.g@[2], y0], sl_vals(a2.ns@, q, ev) == rd_ev(a1.ns@, q, rd, wn(w)),
        m == (MS { fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, pc: (m0.pc + l) as u64, ..m2 }),
    ensures eff_at(a2.ns@, m, Instr::MulDiv { op: MulDiv::Div, w, src }, l as nat, Go::On, Some(v), ev, q, lay, s0, s),
{
    hide(op_val);
    hide(mrel);
    hide(sl_vals);
    hide(ms_in);
    hide(put_pair);
    hide(exec_instr);
    hide(doit);
    hide(data_operands);
    let i = Instr::MulDiv { op: MulDiv::Div, w, src };
    let s1 = next_of(s, l);
    assert(m0.g@.len() == 16 && m0.g@[0] < a0.ns@.len() && m0.g@[2] < a0.ns@.len()) by { reveal(ms_in); }
    lemma_ext(a0, a1);
    lemma_ext(a1, a2);
    lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, s1);
    let t2 = MState { gpr: put_pair(s1.gpr, w, val(a1.ns@, q, lo) as nat, val(a1.ns@, q, hi) as nat), ..s1 };
    let t3 = MState { flags: div_flags(), ..t2 };
    assert(fl_ok(a2.ns@, q, m.fl, div_flags()));
    lemma_set_flags(a2.ns@, q, lay, s0, m2, stk, t2, m.fl, div_flags());
    assert(vals(a2.ns@, q, v@) =~= seq![s1.gpr[0], s1.gpr[2], val(a1.ns@, q, y0)]) by {
        assert(a0.has(m0.g@[0]) && a0.has(m0.g@[2]) && a1.has(m0.g@[0]) && a1.has(m0.g@[2]));
        assert(s1.gpr[0] == val(a0.ns@, q, m0.g@[0]) && s1.gpr[2] == val(a0.ns@, q, m0.g@[2]));
    }
    lemma_on(a2.ns@, MS { fl: m.fl, ..m2 }, m, stk, m0.pc, l, i, Some(v), ev, q, lay, s0, s, t3);
}

#[verifier::spinoff_prover]
pub fn sym_div(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, w: Width, src: Opnd, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk,
            Instr::MulDiv { op: MulDiv::Div, w, src }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(sl_vals);
    hide(ms_in);
    hide(put_pair);
    hide(exec_instr);
    hide(doit);
    hide(data_operands);
    hide(divided);
    hide(rel);
    hide(eff_at);
    if !matches!(w, Width::W2 | Width::W4 | Width::W8) {
        return None;
    }
    let ghost i = Instr::MulDiv { op: MulDiv::Div, w, src };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (y0, rd, lo, hi) = div_vals(a, stk, gs, fs, m, w, src)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); lemma_ext(a0, a1); }
    let mut v: Vec<usize> = Vec::new();
    proof { assert(m0.g@.len() == 16 && m0.g@[0] < a0.ns@.len() && m0.g@[2] < a0.ns@.len()) by { reveal(ms_in); } }
    v.push(m.g[0]);
    v.push(m.g[2]);
    v.push(y0);
    proof { assert(v@ =~= seq![m0.g@[0], m0.g@[2], y0]); }
    put_two(a, stk, m, w, lo, hi);
    let ghost m2 = *m;
    let fl = SFl { cf: None, zf: None, sf: None, of: None, lt: None };
    m.fl = fl;
    m.pc = m.pc + l;
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
        assert(ms_in(a.ns@, stk, *m)) by { reveal(ms_in); assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len()); }
    }
    let n = wn_x(w);
    let ev = evs(rd, None, n, Ghost(a.ns@));
    let vt = Some(v);
    proof {
        assert(ids_in(a.ns@, v@)) by { assert(a1.has(y0)); }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, vt, ev@, q, lay, s0, s) by {
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            assert(divided(a1.ns@, q, lay.fs, w, src, s1, y0, rd, lo, hi));
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(val(a1.ns@, q, lo) < wmod(w) && val(a1.ns@, q, hi) < wmod(w)) by { reveal(divided); }
            assert(sl_vals(a.ns@, q, ev@) =~= rd_ev(a1.ns@, q, rd, wn(w))) by { if let Some(ad) = rd { assert(a1.has(ad)); } }
            lemma_div_at(a0, a1, *a, stk, m0, m2, *m, w, src, l, y0, rd, lo, hi, v, ev@, q, lay, s0, s);
        }
    }
    Some((vt, ev))
}

} // verus!
