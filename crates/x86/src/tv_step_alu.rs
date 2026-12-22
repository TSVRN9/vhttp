//! `tv_step`'s ALU forms: ADD, OR, AND, SUB, XOR, CMP, TEST (ADC and SBB are refused).
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr};
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, stepped};
use crate::tv_step::Go;
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_flags::*;
use crate::tv_step_opnd::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::xops::with_flags;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub open spec fn alu_ok(op: Alu) -> bool { !(op is Adc || op is Sbb) }

/// The result term of `op` on the truncated operands.
#[verifier::spinoff_prover]
pub fn sym_val(a: &mut Arena, op: Alu, w: Width, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y), alu_ok(op), !(w is W16),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(old(a).ns@, q, x) < wmod(w) && val(old(a).ns@, q, y) < wmod(w)
            ==> #[trigger] val(final(a).ns@, q, r) == alu_val(op, w, val(old(a).ns@, q, x), val(old(a).ns@, q, y), false)
                && val(final(a).ns@, q, r) < wmod(w),
{
    hide(op_val);
    let n = wn_x(w);
    let ghost a0 = *a;
    let o = match op {
        Alu::Add => Op::Add,
        Alu::Sub | Alu::Cmp => Op::Sub,
        Alu::And | Alu::Test => Op::And,
        Alu::Or => Op::Or,
        _ => Op::Xor,
    };
    let v = bin(a, o, x, y, FUEL);
    let ghost a1 = *a;
    let r = low(a, n, v);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| val(a0.ns@, q, x) < wmod(w) && val(a0.ns@, q, y) < wmod(w)
            implies #[trigger] val(a.ns@, q, r) == alu_val(op, w, val(a0.ns@, q, x), val(a0.ns@, q, y), false)
                && val(a.ns@, q, r) < wmod(w) by {
            let (p, s) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
            assert(val(a1.ns@, q, v) == op_val(o, p, s));
            assert(val(a.ns@, q, r) == op_val(o, p, s) as nat % wmod(w));
            lemma_alu_val(op, w, p, s);
        }
    }
    r
}

/// ADD's result, as the term computes it.
#[verifier::spinoff_prover]
proof fn lemma_val_add(w: Width, x: u64, y: u64)
    requires !(w is W16), x < wmod(w), y < wmod(w),
    ensures ((x + y) % (wmod(w) as int)) as u64 == wrap(x + y) as nat % wmod(w), (x + y) % (wmod(w) as int) < wmod(w),
        0 <= (x + y) % (wmod(w) as int),
{
    hide(wmod);
    hide(wrap);
    let m = wmod(w) as int;
    lemma_wmod(w, x as int);
    lemma_mod_narrow(x + y, w);
    vstd::arithmetic::div_mod::lemma_mod_bound(x + y, m);
    if w is W8 {
        lemma_w8(wrap(x + y));
    }
}

/// SUB's.
#[verifier::spinoff_prover]
proof fn lemma_val_sub(w: Width, x: u64, y: u64)
    requires !(w is W16), x < wmod(w), y < wmod(w),
    ensures ((x - y) % (wmod(w) as int)) as u64 == wrap(x - y) as nat % wmod(w), (x - y) % (wmod(w) as int) < wmod(w),
        0 <= (x - y) % (wmod(w) as int),
{
    hide(wmod);
    hide(wrap);
    let m = wmod(w) as int;
    lemma_wmod(w, x as int);
    lemma_mod_narrow(x - y, w);
    vstd::arithmetic::div_mod::lemma_mod_bound(x - y, m);
    if w is W8 {
        lemma_w8(wrap(x - y));
    }
}

/// The logic ops'.
#[verifier::spinoff_prover]
proof fn lemma_val_bits(w: Width, v: u64)
    requires !(w is W16),
    ensures (v as nat % wmod(w)) < wmod(w), (v as nat % wmod(w)) as u64 == v as nat % wmod(w),
{
    hide(wmod);
    lemma_wmod(w, 0);
    vstd::arithmetic::div_mod::lemma_mod_bound(v as int, wmod(w) as int);
}

#[verifier::spinoff_prover]
proof fn lemma_alu_val(op: Alu, w: Width, x: u64, y: u64)
    requires alu_ok(op), !(w is W16), x < wmod(w), y < wmod(w),
    ensures
        ({
            let o = match op {
                Alu::Add => Op::Add,
                Alu::Sub | Alu::Cmp => Op::Sub,
                Alu::And | Alu::Test => Op::And,
                Alu::Or => Op::Or,
                _ => Op::Xor,
            };
            alu_val(op, w, x, y, false) == op_val(o, x, y) as nat % wmod(w)
        }),
        alu_val(op, w, x, y, false) < wmod(w),
{
    hide(wmod);
    hide(wrap);
    lemma_wmod(w, x as int);
    lemma_wmod(w, y as int);
    assert(x as nat % wmod(w) == x && y as nat % wmod(w) == y);
    match op {
        Alu::Add => { lemma_val_add(w, x, y); },
        Alu::Sub | Alu::Cmp => { lemma_val_sub(w, x, y); },
        Alu::And | Alu::Test => { lemma_val_bits(w, x & y); },
        Alu::Or => { lemma_val_bits(w, x | y); },
        _ => { lemma_val_bits(w, x ^ y); },
    }
}

/// Every word is its own remainder at width 8.
proof fn lemma_w8(x: u64)
    ensures x as int % (wmod(Width::W8) as int) == x,
{
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, wmod(Width::W8));
}

/// What ADD and SUB compute, and that every result fits.
#[verifier::spinoff_prover]
proof fn lemma_alu_bound(op: Alu, w: Width, x: u64, y: u64)
    requires alu_ok(op), !(w is W16), x < wmod(w), y < wmod(w),
    ensures
        alu_val(op, w, x, y, false) < wmod(w),
        op is Add ==> alu_val(op, w, x, y, false) == (x + y) % (wmod(w) as int),
        (op is Sub || op is Cmp) ==> alu_val(op, w, x, y, false) == (x - y) % (wmod(w) as int),
{
    hide(wmod);
    hide(wrap);
    hide(op_val);
    lemma_alu_val(op, w, x, y);
    lemma_wmod(w, x as int);
    lemma_wmod(w, y as int);
    assert(x as nat % wmod(w) == x && y as nat % wmod(w) == y);
    let m = wmod(w) as int;
    vstd::arithmetic::div_mod::lemma_mod_bound(x + y, m);
    vstd::arithmetic::div_mod::lemma_mod_bound(x - y, m);
}

/// The flag terms of `op`.
#[verifier::spinoff_prover]
pub fn sym_flags(a: &mut Arena, op: Alu, w: Width, x: usize, y: usize, r: usize) -> (fl: SFl)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(r), alu_ok(op), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        forall|q: Rho|
            val(old(a).ns@, q, x) < wmod(w) && val(old(a).ns@, q, y) < wmod(w)
            && val(old(a).ns@, q, r) == alu_val(op, w, val(old(a).ns@, q, x), val(old(a).ns@, q, y), false)
            ==> fl_ok(final(a).ns@, q, #[trigger] fl_for(fl, q),
                alu_flags(op, w, val(old(a).ns@, q, x), val(old(a).ns@, q, y), false, val(old(a).ns@, q, r))),
{
    hide(flags_add);
    hide(flags_sub);
    hide(flags_logic);
    hide(alu_val);
    let ghost a0 = *a;
    let fl = match op {
        Alu::Add => add_fl(a, x, y, r, w),
        Alu::Sub | Alu::Cmp => sub_fl(a, x, y, r, w),
        _ => logic_fl(a, r, w),
    };
    proof {
        assert forall|q: Rho|
            val(a0.ns@, q, x) < wmod(w) && val(a0.ns@, q, y) < wmod(w)
            && val(a0.ns@, q, r) == alu_val(op, w, val(a0.ns@, q, x), val(a0.ns@, q, y), false)
            implies fl_ok(a.ns@, q, #[trigger] fl_for(fl, q),
                alu_flags(op, w, val(a0.ns@, q, x), val(a0.ns@, q, y), false, val(a0.ns@, q, r))) by {
            let (p, s) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
            assert(alu_flags(op, w, p, s, false, val(a0.ns@, q, r)) == match op {
                Alu::Add => flags_add(w, p, s, false),
                Alu::Sub | Alu::Cmp => flags_sub(w, p, s, false),
                _ => flags_logic(w, val(a0.ns@, q, r)),
            });
            assert(val(a0.ns@, q, r) == alu_val(op, w, p, s, false));
            lemma_alu_bound(op, w, p, s);
        }
    }
    fl
}

/// The step from what the operands read, the flags' terms and the write.
#[verifier::spinoff_prover]
pub proof fn lemma_alu(a: Arena, m1: MS, m: MS, stk: u64, l: u64, op: Alu, w: Width, dst: Opnd, src: Opnd, ev: Seq<SL>, q: Rho,
    lay: Layout, s0: MState, s: MState, x: u64, y: u64, rl: Seq<Leak>, rl2: Seq<Leak>, s2: MState, wl: Seq<Leak>)
    requires
        alu_ok(op), !(w is W16), 1 <= l <= 15, m.pc == m1.pc, m.g == m1.g, m.stk == m1.stk && m.hs == m1.hs, m.log == m1.log, m.x == m1.x, m.pc <= u64::MAX,
        s.rip == wrap(lay.base + (m.pc - l)), l <= m.pc,
        ({
            let s1 = at_rip(s, wrap(s.rip + l));
            let r = alu_val(op, w, x, y, false);
            &&& read_opnd(s1, dst, w, s1.rip) == Some((x, rl))
            &&& read_opnd(s1, src, w, s1.rip) == Some((y, rl2))
            &&& fl_ok(a.ns@, q, m.fl, alu_flags(op, w, x, y, false, r))
            &&& s2.rip == s1.rip
            &&& rel(a.ns@, q, lay, s0, m1, stk, s2)
            &&& if op is Cmp || op is Test { s2 == s1 && wl == Seq::<Leak>::empty() }
                else { write_opnd(s1, dst, w, r, s1.rip) == Some((s2, wl)) }
        }),
        sl_vals(a.ns@, q, ev) == rl + rl2 + wl,
    ensures eff_at(a.ns@, m, Instr::Alu { op, w, dst, src }, l as nat, Go::On, None, ev, q, lay, s0, s),
{
    hide(mrel);
    hide(exec_instr);
    hide(doit);
    hide(read_opnd);
    hide(write_opnd);
    hide(alu_val);
    hide(alu_flags);
    hide(sl_vals);
    let s1 = at_rip(s, wrap(s.rip + l));
    let r = alu_val(op, w, x, y, false);
    let f = alu_flags(op, w, x, y, false, r);
    let s3 = MState { flags: f, ..s2 };
    lemma_set_flags(a.ns@, q, lay, s0, m1, stk, s2, m.fl, f);
    lemma_rel_pc(a.ns@, q, lay, s0, MS { g: m1.g, fl: m.fl, stk: m1.stk, pc: m1.pc, log: m1.log, x: m1.x, hs: m1.hs }, stk, s3, m.pc);
    assert(exec_alu(lay.fs, Instr::Alu { op, w, dst, src }, s1) == Some((s3, rl + rl2 + wl))) by {
        assert(rl + rl2 + Seq::<Leak>::empty() =~= rl + rl2);
    }
    crate::mem_run::lemma_disp(lay.fs, Instr::Alu { op, w, dst, src }, s1);
    assert(doit(Instr::Alu { op, w, dst, src })) by { reveal(doit); }
    lemma_next(lay.base, (m.pc - l) as u64, l as nat);
}

#[verifier::spinoff_prover]
pub fn sym_alu(a: &mut Arena, stk: u64, m: &mut MS, op: Alu, w: Width, dst: Opnd, src: Opnd, l: u64)
    -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Alu { op, w, dst, src }, l as nat, go, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(read_opnd);
    hide(write_opnd);
    hide(alu_val);
    hide(alu_flags);
    hide(sl_vals);
    hide(rd_ev);
    hide(wr_ev);
    if matches!(w, Width::W16) || matches!(op, Alu::Adc) || matches!(op, Alu::Sbb) {
        return None;
    }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_read(a, stk, m, dst, w)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let (y, rd2) = sym_read(a, stk, m, src, w)?;
    let ghost a2 = *a;
    proof {
        lemma_rel_ext(a1, a2, stk, m0);
        lemma_ext_trans(a0, a1, a2);
    }
    let v = sym_val(a, op, w, x, y);
    let ghost a3 = *a;
    proof {
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a1, a2, a3);
    }
    let fl = sym_flags(a, op, w, x, y, v);
    let ghost a4 = *a;
    proof {
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a1, a3, a4);
        lemma_ext_trans(a2, a3, a4);
        lemma_rel_ext(a0, a4, stk, m0);
    }
    let writes = !(matches!(op, Alu::Cmp) || matches!(op, Alu::Test));
    let wr = if writes { sym_write(a, stk, m, dst, w, v)? } else { None };
    let ghost m1 = *m;
    m.fl = fl;
    m.pc = m.pc + l;
    let ghost m2 = MS { g: m1.g, fl: m1.fl, stk: m1.stk, pc: m.pc, log: m1.log, x: m1.x, hs: m1.hs };
    let n = wn_x(w);
    proof {
        lemma_ext_trans(a0, a4, *a);
        lemma_ext_trans(a1, a4, *a);
        lemma_ext_trans(a2, a4, *a);
        lemma_ext_trans(a3, a4, *a);
        lemma_ext(a1, *a);
        lemma_ext(a2, *a);
        assert(a1.has(x) && a2.has(y) && a3.has(v));
    }
    let ev = evs2(rd, rd2, wr, n, Ghost(a.ns@));
    proof {
        let i = Instr::Alu { op, w, dst, src };
        assert(ms_in(a.ns@, stk, *m)) by {
            lemma_rel_ext(a4, *a, stk, m0);
            if !writes { lemma_rel_ext(a0, *a, stk, m0); }
            assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len());
        }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            let (p, rl) = (val(a1.ns@, q, x), rd_ev(a1.ns@, q, rd, n));
            assert(read_opnd(s1, dst, w, s1.rip) == Some((p, rl)));
            assert(rel(a2.ns@, q, lay, s0, m0, stk, s1)) by { lemma_rel_ext(a1, a2, stk, m0); }
            let (t, rl2) = (val(a2.ns@, q, y), rd_ev(a2.ns@, q, rd2, n));
            assert(read_opnd(s1, src, w, s1.rip) == Some((t, rl2)));
            lemma_read_bound(s1, dst, w, s1.rip);
            lemma_read_bound(s1, src, w, s1.rip);
            lemma_ext_val(a1, a2, q, x);
            let z = alu_val(op, w, p, t, false);
            assert(val(a3.ns@, q, v) == z);
            lemma_ext_val(a2, a3, q, x);
            lemma_ext_val(a2, a3, q, y);
            let fw = alu_flags(op, w, p, t, false, z);
            assert(fl_ok(a4.ns@, q, fl_for(fl, q), fw));
            lemma_ext_val(a3, *a, q, v);
            lemma_ext_val(a3, a4, q, v);
            assert(fl_ok(a.ns@, q, fl, fw)) by { lemma_fl_ext(a4, *a, q, fl, fw); }
            assert(rel(a4.ns@, q, lay, s0, m0, stk, s1));
            let (s2, wl) = if writes { write_opnd(s1, dst, w, z, s1.rip)->Some_0 } else { (s1, Seq::<Leak>::empty()) };
            if writes {
                assert(write_opnd(s1, dst, w, z, s1.rip) is Some && rel(a.ns@, q, lay, s0, m1, stk, s2) && s2.rip == s1.rip
                    && wl == wr_ev(a.ns@, q, wr, n));
                lemma_rel_pc(a.ns@, q, lay, s0, m1, stk, s2, m.pc);
            } else {
                assert(rel(a.ns@, q, lay, s0, m0, stk, s1)) by { lemma_rel_ext(a4, *a, stk, m0); }
                lemma_rel_pc(a.ns@, q, lay, s0, m0, stk, s1, m.pc);
                assert(wr_ev(a.ns@, q, wr, n) == Seq::<Leak>::empty()) by { reveal(wr_ev); }
            }
            assert(rel(a.ns@, q, lay, s0, m2, stk, s2));
            assert(rd_ev(a.ns@, q, rd, n) == rl && rd_ev(a.ns@, q, rd2, n) == rl2) by {
                reveal(rd_ev);
                if let Some(ad) = rd { assert(a1.has(ad)); }
                if let Some(ad) = rd2 { assert(a2.has(ad)); }
            }
            lemma_alu(*a, m2, *m, stk, l, op, w, dst, src, ev@, q, lay, s0, s, p, t, rl, rl2, s2, wl);
        }
    }
    Some((Go::On, None, ev))
}

pub proof fn lemma_fl_ext(a: Arena, b: Arena, q: Rho, fl: SFl, f: Flags)
    requires ext(a, b), fl_ok(a.ns@, q, fl, f),
    ensures fl_ok(b.ns@, q, fl, f),
{
    if fl.cf is Some { lemma_ext_val(a, b, q, fl.cf->Some_0); }
    if fl.zf is Some { lemma_ext_val(a, b, q, fl.zf->Some_0); }
    if fl.sf is Some { lemma_ext_val(a, b, q, fl.sf->Some_0); }
    if fl.of is Some { lemma_ext_val(a, b, q, fl.of->Some_0); }
    if fl.lt is Some { lemma_ext_val(a, b, q, fl.lt->Some_0); }
}

} // verus!
