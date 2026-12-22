//! MUL, one operand, at widths 4 and 8: the low and the high half of `rax * src`, and CF = OF = the high half is not 0. The high
//! half of a word product is the term `Mulh`; a product of two 4-byte values is one word, cut in two.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_arith::*;
#[cfg(verus_keep_ghost)]
use crate::grp_arith_val::{mul_flags, mul_val, put_pair};
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr};
use crate::tv_step_base::*;
use crate::tv_step_cc::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, Go};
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
proof fn lemma_mul_nums(w: Width, x: u64, y: u64)
    requires w is W4 || w is W8, x < wmod(w), y < wmod(w),
    ensures ({
        let (lo, hi, _) = mul_val(w, y, x);
        let p = op_val(Op::Mul, x, y);
        &&& lo < wmod(w) && hi < wmod(w)
        &&& w is W8 ==> lo == p && hi == op_val(Op::Mulh, x, y)
        &&& w is W4 ==> lo == p as nat % wmod(w) && hi == op_val(Op::Shr, p, 32)
    }),
{
    let m = wmod(w) as int;
    let k = x * y;
    assert(x as nat % wmod(w) == x && y as nat % wmod(w) == y);
    assert(0 <= k <= (m - 1) * (m - 1)) by (nonlinear_arith) requires 0 <= x <= m - 1, 0 <= y <= m - 1, k == x * y;
    assert((m - 1) * (m - 1) < m * m) by (nonlinear_arith) requires m > 1;
    assert(0 <= k / m < m) by (nonlinear_arith) requires 0 <= k < m * m, m > 0;
    vstd::arithmetic::div_mod::lemma_small_mod((k / m) as nat, m as nat);
    if w is W4 {
        assert(m * m == 0x1_0000_0000_0000_0000);
        vstd::arithmetic::div_mod::lemma_small_mod(k as nat, 0x1_0000_0000_0000_0000);
        vstd::arithmetic::power2::lemma2_to64();
    }
}

/// The halves and the overflow flag.
#[verifier::spinoff_prover]
fn mul_terms(a: &mut Arena, w: Width, x: usize, y: usize) -> (r: (usize, usize, usize))
    requires old(a).wf(), old(a).has(x), old(a).has(y), w is W4 || w is W8,
    ensures
        final(a).wf(), ext(*old(a), *final(a)), final(a).has(r.0), final(a).has(r.1), final(a).has(r.2),
        forall|q: Rho| #![trigger val(final(a).ns@, q, r.0)] #![trigger val(final(a).ns@, q, r.1)] #![trigger val(final(a).ns@, q, r.2)]
            val(old(a).ns@, q, x) < wmod(w) && val(old(a).ns@, q, y) < wmod(w) ==> {
                let (lo, hi, _) = mul_val(w, val(old(a).ns@, q, y), val(old(a).ns@, q, x));
                &&& val(final(a).ns@, q, r.0) == lo && val(final(a).ns@, q, r.1) == hi
                &&& val(final(a).ns@, q, r.2) == b2u(hi != 0)
            },
{
    hide(op_val);
    hide(mul_val);
    let ghost a0 = *a;
    let p = bin(a, Op::Mul, x, y, FUEL);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let (lo, hi) = if matches!(w, Width::W8) {
        (p, bin(a, Op::Mulh, x, y, FUEL))
    } else {
        let lo = low(a, 4, p);
        let ghost b = *a;
        proof { lemma_ext(a1, b); }
        let hi = bin_c(a, Op::Shr, p, 32, FUEL);
        proof { lemma_ext(b, *a); lemma_ext_trans(a1, b, *a); }
        (lo, hi)
    };
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let z = bin_c(a, Op::Eq, hi, 0, FUEL);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
    let c = bin_c(a, Op::Eq, z, 0, FUEL);
    proof {
        lemma_ext_trans(a2, a3, *a);
        lemma_ext(a2, *a);
        lemma_ext_trans(a0, a3, *a);
        assert forall|q: Rho| #![trigger val(a.ns@, q, lo)] #![trigger val(a.ns@, q, hi)] #![trigger val(a.ns@, q, c)]
            val(a0.ns@, q, x) < wmod(w) && val(a0.ns@, q, y) < wmod(w) implies {
                let (l, h, _) = mul_val(w, val(a0.ns@, q, y), val(a0.ns@, q, x));
                &&& val(a.ns@, q, lo) == l && val(a.ns@, q, hi) == h
                &&& val(a.ns@, q, c) == b2u(h != 0)
            } by {
            lemma_mul_nums(w, val(a0.ns@, q, x), val(a0.ns@, q, y));
            assert(a2.has(lo) && a2.has(hi) && a1.has(p));
            assert(val(a.ns@, q, c) == b2u(val(a2.ns@, q, hi) != 0)) by { reveal(op_val); assert(val(a3.ns@, q, z) == b2u(val(a2.ns@, q, hi) == 0)); }
        }
    }
    (lo, hi, c)
}

#[verifier::spinoff_prover]
pub fn sym_mul(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, w: Width, src: Opnd, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk,
            Instr::MulDiv { op: MulDiv::Mul, w, src }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(read_opnd);
    hide(mul_val);
    hide(sl_vals);
    hide(merge_gpr);
    if !matches!(w, Width::W4 | Width::W8) {
        return None;
    }
    let ghost i = Instr::MulDiv { op: MulDiv::Mul, w, src };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (y, rd) = sym_src(a, stk, gs, fs, m, src, w)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let x = read_reg(a, stk, m, Gpr::Rax, w);
    let ghost a2 = *a;
    proof { lemma_rel_ext(a1, a2, stk, m0); lemma_ext_trans(a0, a1, a2); lemma_ext(a1, a2); }
    let (lo, hi, c) = mul_terms(a, w, x, y);
    let ghost a3 = *a;
    proof { lemma_rel_ext(a2, a3, stk, m0); lemma_ext_trans(a0, a2, a3); }
    write_reg(a, stk, m, Gpr::Rax, w, false, lo);
    let ghost a4 = *a;
    let ghost m1 = *m;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a0, a3, a4); }
    write_reg(a, stk, m, Gpr::Rdx, w, false, hi);
    let ghost m2 = *m;
    let fl = SFl { cf: Some(c), zf: None, sf: None, of: Some(c), lt: None };
    m.fl = fl;
    m.pc = m.pc + l;
    proof {
        lemma_ext_trans(a0, a4, *a);
        lemma_ext_trans(a3, a4, *a);
        lemma_ext_trans(a2, a3, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_ext(a1, *a);
        lemma_ext(a3, *a);
        assert(ms_in(a.ns@, stk, *m)) by { assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len()); }
    }
    let n = wn_x(w);
    let ev = evs(rd, None, n, Ghost(a.ns@));
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a2.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a3.ns@, q, lay, s0, m0, stk, s1));
            lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, s1);
            let b = val(a1.ns@, q, y);
            let rl = rd_ev(a1.ns@, q, rd, wn(w));
            assert(read_opnd(s1, src, w, s1.rip) == Some((b, rl)) && b < wmod(w));
            let ax = val(a2.ns@, q, x);
            assert(read_opnd(s1, Opnd::Reg(Gpr::Rax), w, s1.rip) == Some((ax, Seq::<Leak>::empty())));
            lemma_read_bound(s1, Opnd::Reg(Gpr::Rax), w, s1.rip);
            assert(ax == s1.gpr[0] as nat % wmod(w)) by { reveal(read_opnd); }
            let (l0, h0, f) = mul_val(w, b, s1.gpr[0]);
            assert(mul_val(w, b, ax) == mul_val(w, b, s1.gpr[0]) && f == mul_flags(h0 != 0)) by {
                reveal(mul_val);
                vstd::arithmetic::div_mod::lemma_mod_twice(s1.gpr[0] as int, wmod(w) as int);
            }
            assert(val(a3.ns@, q, lo) == l0 && val(a3.ns@, q, hi) == h0 && val(a3.ns@, q, c) == b2u(h0 != 0));
            let g1 = s1.gpr.update(0, merged(s1.gpr[0], w, false, l0 as u64));
            let t1 = MState { gpr: g1, ..s1 };
            assert(gpr_index(Gpr::Rax) == 0 && gpr_index(Gpr::Rdx) == 2);
            assert(rel(a4.ns@, q, lay, s0, m1, stk, t1));
            assert(val(a4.ns@, q, hi) == h0 as u64);
            let g2 = g1.update(2, merged(g1[2], w, false, h0 as u64));
            let t2 = MState { gpr: g2, ..t1 };
            assert(rel(a.ns@, q, lay, s0, m2, stk, t2)) by { assert(t1.gpr[2] == g1[2]); }
            assert(g2 == put_pair(s1.gpr, w, l0, h0)) by { assert(g1[2] == s1.gpr[2]) by { assert(s1.gpr.len() == 16); } }
            let t3 = MState { flags: f, ..t2 };
            assert(fl_ok(a.ns@, q, fl, f)) by { assert(a3.has(c)); }
            lemma_set_flags(a.ns@, q, lay, s0, m2, stk, t2, fl, f);
            assert(exec_instr(lay.fs, i, s1) == exec_muldiv(MulDiv::Mul, w, src, s1));
            assert(exec_muldiv(MulDiv::Mul, w, src, s1) == Some((t3, rl)));
            assert(sl_vals(a.ns@, q, ev@) =~= rl) by { if let Some(ad) = rd { assert(a1.has(ad)); } }
            lemma_on(a.ns@, MS { g: m2.g, fl, stk: m2.stk, pc: m2.pc, log: m2.log, x: m2.x, hs: m2.hs }, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, t3);
        }
    }
    Some((None, ev))
}

} // verus!
