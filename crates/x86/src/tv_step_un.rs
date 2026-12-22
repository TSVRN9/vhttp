//! `tv_step`'s unary forms (NOT, NEG, INC, DEC), the shifts (SHL, SHR) and IMUL r, r/m[, imm].
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_arith::*;
#[cfg(verus_keep_ghost)]
use crate::grp_arith_val::*;
#[cfg(verus_keep_ghost)]
use crate::grp_shift::*;
#[cfg(verus_keep_ghost)]
use crate::grp_shift_val::*;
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
#[cfg(verus_keep_ghost)]
use crate::tv_step_alu::lemma_fl_ext;
use crate::tv_step_base::*;
use crate::tv_step_cc::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_flags::*;
use crate::tv_step_opnd::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::xops::with_flags;
use vstd::prelude::*;

verus! {

pub open spec fn un_ok(op: Unary) -> bool { !(op is Bswap) }

fn umax(w: Width) -> (r: u64)
    requires !(w is W16),
    ensures r + 1 == wmod(w),
{
    match w { Width::W1 => 0xff, Width::W2 => 0xffff, Width::W4 => 0xffff_ffff, _ => 0xffff_ffff_ffff_ffff }
}

/// The result of a unary op as a number.
proof fn lemma_un_num(w: Width, x: u64)
    requires !(w is W16), x < wmod(w),
    ensures
        x as nat % wmod(w) == x,
        ((wmod(w) - x) as nat % wmod(w)) as int == (0 - x) % (wmod(w) as int),
        ((x + wmod(w) - 1) as nat % wmod(w)) as int == (x - 1) % (wmod(w) as int),
        (x + 1) as nat % wmod(w) == (x + 1) % (wmod(w) as int),
        (0 - x) % (wmod(w) as int) == wrap(0 - x) as int % (wmod(w) as int),
        (x + 1) % (wmod(w) as int) == wrap(x + 1) as int % (wmod(w) as int),
        (x - 1) % (wmod(w) as int) == wrap(x - 1) as int % (wmod(w) as int),
{
    let m = wmod(w) as int;
    assert(x as nat % wmod(w) == x);
    lemma_mod_once(wmod(w) - x, m);
    lemma_mod_once(0 - x, m);
    lemma_mod_once(x + wmod(w) - 1, m);
    lemma_mod_once(x - 1, m);
    lemma_mod_narrow(0 - x, w);
    lemma_mod_narrow(x + 1, w);
    lemma_mod_narrow(x - 1, w);
}

/// `un_val`'s result and flags, from the result term.
pub open spec fn un_post(ns: Seq<Node>, q: Rho, op: Unary, w: Width, x: u64, f: Flags, r: usize, fl: SFl) -> bool {
    &&& un_val(op, w, x, f, true) matches Some((y, g)) && y == val(ns, q, r) && fl_ok(ns, q, fl, g)
    &&& un_val(op, w, x, f, false) == un_val(op, w, x, f, true)
}

proof fn lemma_unval_not(w: Width, x: u64, f: Flags, reg: bool)
    requires !(w is W16), x < wmod(w),
    ensures un_val(Unary::Not, w, x, f, reg) == Some(((wmod(w) - 1 - x) as u64, f)),
{
    hide(wmod);
    hide(flags_add);
    hide(flags_sub);
    hide(bsw);
    lemma_wmod(w, x as int);
    assert(x as nat % wmod(w) == x);
}

#[verifier::spinoff_prover]
proof fn lemma_unval_neg(w: Width, x: u64, f: Flags, reg: bool)
    requires !(w is W16), x < wmod(w),
    ensures un_val(Unary::Neg, w, x, f, reg) == Some((((0 - x) % (wmod(w) as int)) as u64, flags_sub(w, 0, x, false))),
{
    hide(flags_sub);
    hide(flags_add);
    lemma_un_num(w, x);
}

#[verifier::spinoff_prover]
proof fn lemma_unval_incdec(inc: bool, w: Width, x: u64, f: Flags, reg: bool)
    requires !(w is W16), x < wmod(w),
    ensures
        un_val(idop(inc), w, x, f, reg) == Some((
            (if inc { (x + 1) % (wmod(w) as int) } else { (x - 1) % (wmod(w) as int) }) as u64,
            Flags { cf: f.cf, ..(if inc { flags_add(w, x, 1, false) } else { flags_sub(w, x, 1, false) }) },
        )),
{
    hide(flags_sub);
    hide(flags_add);
    lemma_un_num(w, x);
}

proof fn lemma_un_post(ns: Seq<Node>, q: Rho, op: Unary, w: Width, x: u64, f: Flags, r: usize, fl: SFl, g: Flags)
    requires
        un_val(op, w, x, f, true) == Some((val(ns, q, r), g)), un_val(op, w, x, f, false) == un_val(op, w, x, f, true),
        fl_ok(ns, q, fl, g),
    ensures un_post(ns, q, op, w, x, f, r, fl),
{
    hide(un_val);
}

/// NOT: all ones minus the operand; the flags are as before.
#[verifier::spinoff_prover]
fn sym_not(a: &mut Arena, w: Width, x: usize, old_fl: SFl) -> (r: usize)
    requires old(a).wf(), old(a).has(x), !(w is W16),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho, f: Flags|
            val(old(a).ns@, q, x) < wmod(w) && fl_ok(old(a).ns@, q, old_fl, f)
            ==> #[trigger] un_post(final(a).ns@, q, Unary::Not, w, val(old(a).ns@, q, x), f, r, old_fl),
{
    hide(op_val);
    hide(un_val);
    hide(un_post);
    let ghost a0 = *a;
    let k = konst(a, umax(w));
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let r = bin(a, Op::Sub, k, x, FUEL);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, f: Flags|
            val(a0.ns@, q, x) < wmod(w) && fl_ok(a0.ns@, q, old_fl, f)
            implies #[trigger] un_post(a.ns@, q, Unary::Not, w, val(a0.ns@, q, x), f, r, old_fl) by {
            let v = val(a0.ns@, q, x);
            assert(a0.has(x) && a1.has(k));
            assert(val(a.ns@, q, r) == op_val(Op::Sub, val(a1.ns@, q, k), v));
            assert(v as nat % wmod(w) == v);
            assert(op_val(Op::Sub, val(a1.ns@, q, k), v) == (wmod(w) - 1 - v) as u64) by { reveal(op_val); }
            lemma_fl_ext(a0, *a, q, old_fl, f);
            lemma_unval_not(w, v, f, true);
            lemma_unval_not(w, v, f, false);
            lemma_un_post(a.ns@, q, Unary::Not, w, v, f, r, old_fl, f);
        }
    }
    r
}

/// NEG: `0 - x`, with SUB's flags.
#[verifier::spinoff_prover]
fn sym_neg(a: &mut Arena, w: Width, x: usize) -> (r: (usize, SFl))
    requires old(a).wf(), old(a).has(x), !(w is W16),
    ensures
        grew(*old(a), *final(a), r.0),
        forall|q: Rho, f: Flags|
            val(old(a).ns@, q, x) < wmod(w)
            ==> #[trigger] un_post(final(a).ns@, q, Unary::Neg, w, val(old(a).ns@, q, x), f, r.0, r.1),
{
    hide(op_val);
    hide(un_val);
    hide(un_post);
    hide(flags_sub);
    hide(flags_add);
    let ghost a0 = *a;
    let k = konst(a, 0);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let d = bin(a, Op::Sub, k, x, FUEL);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let n = wn_x(w);
    let r = low(a, n, d);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); lemma_ext(a0, a3); lemma_ext(a1, a3); }
    let fl = sub_fl(a, k, x, r, w);
    proof {
        lemma_ext_trans(a0, a3, *a);
        lemma_ext(a3, *a);
        assert forall|q: Rho, f: Flags|
            val(a0.ns@, q, x) < wmod(w)
            implies #[trigger] un_post(a.ns@, q, Unary::Neg, w, val(a0.ns@, q, x), f, r, fl) by {
            let v = val(a0.ns@, q, x);
            assert(a0.has(x) && a1.has(k) && a2.has(d) && a3.has(r) && a3.has(k) && a3.has(x));
            lemma_un_num(w, v);
            assert(val(a2.ns@, q, d) == wrap(0 - v)) by { reveal(op_val); }
            assert(val(a3.ns@, q, r) == (0 - v) % (wmod(w) as int));
            assert(val(a3.ns@, q, k) == 0 && val(a3.ns@, q, x) == v);
            let g = flags_sub(w, 0, v, false);
            assert(fl_ok(a.ns@, q, fl_for(fl, q), g));
            lemma_unval_neg(w, v, f, true);
            lemma_unval_neg(w, v, f, false);
            lemma_un_post(a.ns@, q, Unary::Neg, w, v, f, r, fl, g);
        }
    }
    (r, fl)
}

pub open spec fn idop(inc: bool) -> Unary { if inc { Unary::Inc } else { Unary::Dec } }

/// INC and DEC: ADD's or SUB's flags, but CF stays.
#[verifier::spinoff_prover]
fn sym_incdec(a: &mut Arena, inc: bool, w: Width, x: usize, old_fl: SFl) -> (r: (usize, SFl))
    requires old(a).wf(), old(a).has(x), !(w is W16),
    ensures
        grew(*old(a), *final(a), r.0),
        forall|q: Rho, f: Flags|
            val(old(a).ns@, q, x) < wmod(w) && fl_ok(old(a).ns@, q, old_fl, f)
            ==> #[trigger] un_post(final(a).ns@, q, idop(inc), w, val(old(a).ns@, q, x), f, r.0, r.1),
{
    hide(op_val);
    hide(un_val);
    hide(un_post);
    hide(flags_sub);
    hide(flags_add);
    let ghost a0 = *a;
    let k = konst(a, 1);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let o = if inc { Op::Add } else { Op::Sub };
    let d = bin(a, o, x, k, FUEL);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let n = wn_x(w);
    let r = low(a, n, d);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); lemma_ext(a0, a3); lemma_ext(a1, a3); }
    let g = if inc { add_fl(a, x, k, r, w) } else { sub_fl(a, x, k, r, w) };
    let fl = SFl { cf: old_fl.cf, zf: g.zf, sf: g.sf, of: g.of, lt: g.lt };
    proof {
        lemma_ext_trans(a0, a3, *a);
        lemma_ext(a3, *a);
        assert forall|q: Rho, f: Flags|
            val(a0.ns@, q, x) < wmod(w) && fl_ok(a0.ns@, q, old_fl, f)
            implies #[trigger] un_post(a.ns@, q, idop(inc), w, val(a0.ns@, q, x), f, r, fl) by {
            let v = val(a0.ns@, q, x);
            assert(a0.has(x) && a1.has(k) && a2.has(d) && a3.has(r) && a3.has(k) && a3.has(x));
            lemma_un_num(w, v);
            assert(val(a2.ns@, q, d) == wrap(if inc { v + 1 } else { v - 1 })) by { reveal(op_val); }
            assert(val(a3.ns@, q, r) == (if inc { v + 1 } else { v - 1 }) % (wmod(w) as int));
            assert(val(a3.ns@, q, k) == 1 && val(a3.ns@, q, x) == v);
            let h = if inc { flags_add(w, v, 1, false) } else { flags_sub(w, v, 1, false) };
            assert(fl_ok(a.ns@, q, fl_for(g, q), h));
            lemma_fl_ext(a0, *a, q, old_fl, f);
            let op = idop(inc);
            let k2 = Flags { cf: f.cf, ..h };
            assert(fl_ok(a.ns@, q, fl, k2));
            lemma_unval_incdec(inc, w, v, f, true);
            lemma_unval_incdec(inc, w, v, f, false);
            lemma_un_post(a.ns@, q, op, w, v, f, r, fl, k2);
        }
    }
    (r, fl)
}

/// The result term and flags of a unary op.
#[verifier::spinoff_prover]
fn sym_unval(a: &mut Arena, op: Unary, w: Width, x: usize, old_fl: SFl) -> (r: (usize, SFl))
    requires old(a).wf(), old(a).has(x), un_ok(op), !(w is W16),
    ensures
        grew(*old(a), *final(a), r.0),
        forall|q: Rho, f: Flags|
            val(old(a).ns@, q, x) < wmod(w) && fl_ok(old(a).ns@, q, old_fl, f)
            ==> #[trigger] un_post(final(a).ns@, q, op, w, val(old(a).ns@, q, x), f, r.0, r.1),
{
    hide(un_post);
    match op {
        Unary::Not => {
            let v = sym_not(a, w, x, old_fl);
            (v, old_fl)
        },
        Unary::Neg => sym_neg(a, w, x),
        Unary::Inc => sym_incdec(a, true, w, x, old_fl),
        _ => sym_incdec(a, false, w, x, old_fl),
    }
}

#[verifier::spinoff_prover]
pub fn sym_un(a: &mut Arena, stk: u64, m: &mut MS, op: Unary, w: Width, dst: Opnd, l: u64)
    -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Un { op, w, dst }, l as nat, go, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(read_opnd);
    hide(write_opnd);
    hide(un_val);
    hide(sl_vals);
    hide(rd_ev);
    hide(wr_ev);
    if matches!(w, Width::W16) || matches!(op, Unary::Bswap) {
        return None;
    }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_read(a, stk, m, dst, w)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let (v, fl) = sym_unval(a, op, w, x, m.fl);
    let ghost a2 = *a;
    proof {
        lemma_rel_ext(a1, a2, stk, m0);
        lemma_ext_trans(a0, a1, a2);
    }
    let wr = sym_write(a, stk, m, dst, w, v)?;
    let ghost m1 = *m;
    m.fl = fl;
    m.pc = m.pc + l;
    let ghost m2 = MS { g: m1.g, fl: m1.fl, stk: m1.stk, pc: m.pc, log: m1.log, x: m1.x };
    let n = wn_x(w);
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_ext(a1, *a);
        assert(a1.has(x) && a2.has(v));
    }
    let ev = evs(rd, wr, n, Ghost(a.ns@));
    proof {
        let i = Instr::Un { op, w, dst };
        assert(ms_in(a.ns@, stk, *m)) by {
            assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len());
        }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            lemma_rel_ext(a0, a1, stk, m0);
            lemma_rel_ext(a1, a2, stk, m0);
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a2.ns@, q, lay, s0, m0, stk, s1));
            let (p, rl) = (val(a1.ns@, q, x), rd_ev(a1.ns@, q, rd, n));
            assert(read_opnd(s1, dst, w, s1.rip) == Some((p, rl)));
            lemma_read_bound(s1, dst, w, s1.rip);
            assert(fl_ok(a1.ns@, q, m0.fl, s.flags)) by { reveal(mrel); }
            let z = val(a2.ns@, q, v);
            assert(un_post(a2.ns@, q, op, w, p, s.flags, v, fl_for(fl, q)));
            let g = un_val(op, w, p, s.flags, dst is Reg)->Some_0.1;
            assert(un_val(op, w, p, s1.flags, dst is Reg) == Some((z, g)) && fl_ok(a2.ns@, q, fl, g));
            let out = write_opnd(s1, dst, w, z, s1.rip);
            assert(out is Some && rel(a.ns@, q, lay, s0, m1, stk, out->Some_0.0) && out->Some_0.0.rip == s1.rip
                && out->Some_0.1 == wr_ev(a.ns@, q, wr, n));
            let (s2, wl) = out->Some_0;
            let s3 = MState { flags: g, ..s2 };
            lemma_fl_ext(a2, *a, q, fl, g);
            lemma_set_flags(a.ns@, q, lay, s0, m1, stk, s2, fl, g);
            lemma_rel_pc(a.ns@, q, lay, s0, MS { g: m1.g, fl, stk: m1.stk, pc: m1.pc, log: m1.log, x: m1.x }, stk, s3, m.pc);
            assert(exec_un(op, w, dst, s1) == Some((s3, rl + wl)));
            assert(exec_instr(lay.fs, rebased(lay.base, i), s1) == Some((s3, rl + wl)));
            assert(sl_vals(a.ns@, q, ev@) =~= rl + wl) by {
                reveal(rd_ev);
                reveal(wr_ev);
                if let Some(ad) = rd { assert(a1.has(ad)); lemma_ext_val(a1, *a, q, ad); }
            }
            let m3 = MS { g: m1.g, fl, stk: m1.stk, pc: m.pc, log: m1.log, x: m1.x };
            lemma_on(a.ns@, m3, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s3);
        }
    }
    Some((Go::On, None, ev))
}

// ---- shifts ----

/// The term of the masked count, and CL's low byte for the leak.
#[verifier::spinoff_prover]
fn sym_count(a: &mut Arena, stk: u64, m: &MS, w: Width, count: Count) -> (r: (usize, Option<usize>))
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), !(w is W16),
    ensures
        grew(*old(a), *final(a), r.0),
        r.1 matches Some(d) ==> final(a).has(d),
        count is Cl <==> r.1 is Some,
        forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *m, stk, s) ==> {
            &&& val(final(a).ns@, q, r.0) == shift_count(w, count_val(s, count))
            &&& r.1 matches Some(d) ==> val(final(a).ns@, q, d) == count_val(s, count)
        },
{
    hide(op_val);
    hide(mrel);
    let ghost a0 = *a;
    let mask: u64 = if matches!(w, Width::W8) { 63 } else { 31 };
    proof { lemma_ext(a0, a0); }
    match count {
        Count::Imm(k) => (konst(a, k as u64 % (mask + 1)), None),
        Count::One => (konst(a, 1), None),
        Count::Cl => {
            proof { assert(m.g@[1] < a.ns@.len()) by { reveal(ms_in); } }
            let g = m.g[1];
            let t = bin_c(a, Op::And, g, mask, FUEL);
            let ghost a1 = *a;
            let d = low(a, 1, g);
            proof {
                lemma_ext_trans(a0, a1, *a);
                lemma_ext(a1, *a);
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) implies {
                    &&& val(a.ns@, q, t) == shift_count(w, count_val(s, count))
                    &&& val(a.ns@, q, d) == count_val(s, count)
                } by {
                    lemma_rel_facts(a0.ns@, q, lay, s0, *m, stk, s);
                    let x = s.gpr[1];
                    assert(x == val(a0.ns@, q, m.g@[1]));
                    assert(a0.has(g) && a1.has(t));
                    assert(val(a1.ns@, q, t) == x & mask) by { reveal(op_val); }
                    assert(x & 63 == (x % 256) % 64) by (bit_vector);
                    assert(x & 31 == (x % 256) % 32) by (bit_vector);
                    assert(val(a1.ns@, q, g) == x) by { lemma_ext_val(a0, a1, q, g); }
                }
            }
            (t, Some(d))
        },
    }
}

pub open spec fn shop(left: bool) -> Shift { if left { Shift::Shl } else { Shift::Shr } }

/// The result term of SHL or SHR by the masked count `t`.
#[verifier::spinoff_prover]
fn sym_shval(a: &mut Arena, left: bool, w: Width, x: usize, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(t), !(w is W16),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho, cnt: nat, cf: bool|
            val(old(a).ns@, q, x) < wmod(w) && val(old(a).ns@, q, t) == shift_count(w, cnt)
            ==> #[trigger] shift_val(shop(left), w, val(old(a).ns@, q, x), cnt, cf)
                == val(final(a).ns@, q, r),
{
    hide(op_val);
    let ghost a0 = *a;
    let o = if left { Op::Shl } else { Op::Shr };
    let d = bin(a, o, x, t, FUEL);
    let ghost a1 = *a;
    let r = if left { let n = wn_x(w); low(a, n, d) } else { d };
    proof {
        if left {
            lemma_ext_trans(a0, a1, *a);
        }
        assert forall|q: Rho, cnt: nat, cf: bool|
            val(a0.ns@, q, x) < wmod(w) && val(a0.ns@, q, t) == shift_count(w, cnt)
            implies #[trigger] shift_val(shop(left), w, val(a0.ns@, q, x), cnt, cf)
                == val(a.ns@, q, r) by {
            let v = val(a0.ns@, q, x);
            let c = shift_count(w, cnt);
            assert(c < 64);
            assert(val(a1.ns@, q, d) == op_val(o, v, c as u64));
            lemma_shift_num(left, w, v, c, cnt, cf);
        }
    }
    r
}

#[verifier::spinoff_prover]
proof fn lemma_shift_num(left: bool, w: Width, v: u64, c: nat, cnt: nat, cf: bool)
    requires !(w is W16), v < wmod(w), c == shift_count(w, cnt), c < 64,
    ensures
        left ==> shift_val(Shift::Shl, w, v, cnt, cf) == op_val(Op::Shl, v, c as u64) as nat % wmod(w),
        !left ==> shift_val(Shift::Shr, w, v, cnt, cf) == op_val(Op::Shr, v, c as u64),
{
    let p = vstd::arithmetic::power2::pow2(c);
    vstd::arithmetic::power2::lemma_pow2_pos(c);
    assert(v as nat % wmod(w) == v);
    assert((c as u64 % 64) as nat == c);
    if left {
        lemma_mod_narrow(v * p, w);
        assert(v * p >= 0) by (nonlinear_arith) requires v >= 0, p >= 0;
    } else {
        assert(v as nat / p <= v) by { vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(v as int, 1, p as int); }
        assert(v as nat / p < wmod(w));
        vstd::arithmetic::div_mod::lemma_small_mod(v as nat / p, wmod(w));
    }
}

/// SHL and SHR; the flags are not tracked. A count in CL leaks.
#[verifier::spinoff_prover]
pub fn sym_sh(a: &mut Arena, stk: u64, m: &mut MS, op: Shift, w: Width, dst: Opnd, count: Count, l: u64)
    -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Sh { op, w, dst, count }, l as nat, go, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(read_opnd);
    hide(write_opnd);
    hide(shift_val);
    hide(flags_shift);
    hide(sl_vals);
    hide(rd_ev);
    hide(wr_ev);
    if matches!(w, Width::W16) || !(matches!(op, Shift::Shl) || matches!(op, Shift::Shr)) {
        return None;
    }
    let left = matches!(op, Shift::Shl);
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_read(a, stk, m, dst, w)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let (t, data) = sym_count(a, stk, m, w, count);
    let ghost a2 = *a;
    proof {
        lemma_rel_ext(a1, a2, stk, m0);
        lemma_ext_trans(a0, a1, a2);
        lemma_ext(a1, a2);
    }
    let v = sym_shval(a, left, w, x, t);
    let ghost a3 = *a;
    proof {
        lemma_rel_ext(a2, a3, stk, m0);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a1, a2, a3);
    }
    let wr = sym_write(a, stk, m, dst, w, v)?;
    let ghost m1 = *m;
    let fl = SFl { cf: None, zf: None, sf: None, of: None, lt: None };
    m.fl = fl;
    m.pc = m.pc + l;
    let n = wn_x(w);
    proof {
        lemma_ext_trans(a0, a3, *a);
        lemma_ext_trans(a1, a3, *a);
        lemma_ext_trans(a2, a3, *a);
        lemma_ext(a1, *a);
        lemma_ext(a2, *a);
        assert(a1.has(x) && a2.has(t) && a3.has(v));
    }
    let vt = match data {
        Some(d) => {
            let mut s = Vec::new();
            s.push(d);
            Some(s)
        },
        None => None,
    };
    let ev = evs(rd, wr, n, Ghost(a.ns@));
    proof {
        let i = Instr::Sh { op, w, dst, count };
        assert(ms_in(a.ns@, stk, *m)) by {
            assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len());
        }
        assert(vt matches Some(s) ==> ids_in(a.ns@, s@)) by {
            if let Some(d) = data { assert(a2.has(d)); }
        }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, vt, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            lemma_rel_ext(a0, a1, stk, m0);
            lemma_rel_ext(a1, a2, stk, m0);
            lemma_rel_ext(a2, a3, stk, m0);
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a2.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a3.ns@, q, lay, s0, m0, stk, s1));
            let (p, rl) = (val(a1.ns@, q, x), rd_ev(a1.ns@, q, rd, n));
            assert(read_opnd(s1, dst, w, s1.rip) == Some((p, rl)));
            lemma_read_bound(s1, dst, w, s1.rip);
            lemma_ext_val(a1, a2, q, x);
            let cnt = count_val(s1, count);
            assert(val(a2.ns@, q, t) == shift_count(w, cnt));
            let z = shift_val(op, w, p, cnt, s1.flags.cf == Some(true));
            assert(op == shop(left));
            assert(val(a3.ns@, q, v) == z);
            let out = write_opnd(s1, dst, w, z, s1.rip);
            assert(out is Some && rel(a.ns@, q, lay, s0, m1, stk, out->Some_0.0) && out->Some_0.0.rip == s1.rip
                && out->Some_0.1 == wr_ev(a.ns@, q, wr, n));
            let (s2, wl) = out->Some_0;
            let g = flags_shift(op, w, p, cnt, s1.flags);
            let s3 = MState { flags: g, ..s2 };
            assert(fl_ok(a.ns@, q, fl, g));
            lemma_set_flags(a.ns@, q, lay, s0, m1, stk, s2, fl, g);
            let m3 = MS { g: m1.g, fl, stk: m1.stk, pc: m.pc, log: m1.log, x: m1.x };
            lemma_rel_pc(a.ns@, q, lay, s0, MS { g: m1.g, fl, stk: m1.stk, pc: m1.pc, log: m1.log, x: m1.x }, stk, s3, m.pc);
            assert(exec_sh(op, w, dst, count, s1) == Some((s3, rl + wl)));
            assert(exec_instr(lay.fs, rebased(lay.base, i), s1) == Some((s3, rl + wl)));
            assert(sl_vals(a.ns@, q, ev@) =~= rl + wl) by {
                reveal(rd_ev);
                reveal(wr_ev);
                if let Some(ad) = rd { assert(a1.has(ad)); lemma_ext_val(a1, *a, q, ad); }
            }
            assert(doit(rebased(lay.base, i)) <==> vt is None);
            assert(vt matches Some(sv) ==> data_operands(rebased(lay.base, i), s1) == vals(a.ns@, q, sv@)) by {
                if let Some(d) = data {
                    assert(a2.has(d));
                    lemma_ext_val(a2, *a, q, d);
                    assert(data_operands(i, s1) =~= seq![cnt as u64]);
                    assert(vals(a.ns@, q, vt->Some_0@) =~= seq![cnt as u64]);
                }
            }
            lemma_on(a.ns@, m3, *m, stk, m0.pc, l, i, vt, ev@, q, lay, s0, s, s3);
        }
    }
    Some((Go::On, vt, ev))
}

// ---- IMUL ----

/// The signed product and the unsigned one agree modulo `2^w`.
#[verifier::spinoff_prover]
proof fn lemma_imul_num(w: Width, x: u64, y: u64)
    requires !(w is W16), x < wmod(w), y < wmod(w),
    ensures imul_val(w, x, y).0 == wrap(x * y) as nat % wmod(w),
{
    let m = wmod(w) as int;
    let i: int = if x >= wmod(w) / 2 { -1 } else { 0 };
    let j: int = if y >= wmod(w) / 2 { -1 } else { 0 };
    assert(x as nat % wmod(w) == x && y as nat % wmod(w) == y);
    let (p, r) = (sx(w, x as nat), sx(w, y as nat));
    assert(p == m * i + x && r == m * j + y);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(i, x as int, m);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(j, y as int, m);
    lemma_mod_once(x as int, m);
    lemma_mod_once(y as int, m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(p, r, m);
    lemma_mod_narrow(x * y, w);
}

/// IMUL's two factors: `r/m` and the register, or `r/m` and the immediate.
#[verifier::spinoff_prover]
fn sym_factors(a: &mut Arena, stk: u64, m: &MS, w: Width, dst: Gpr, b: usize, imm: Option<i64>) -> (r: (usize, usize))
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), old(a).has(b), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), final(a).has(r.0), final(a).has(r.1),
        forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *m, stk, s)
            && val(old(a).ns@, q, b) < wmod(w) ==> {
            let p = val(old(a).ns@, q, b);
            &&& val(final(a).ns@, q, r.0) == (match imm { None => (s.gpr[gpr_index(dst) as int] as nat % wmod(w)) as u64, Some(_) => p })
            &&& val(final(a).ns@, q, r.1) == (match imm { None => p, Some(k) => (k as int % wmod(w) as int) as u64 })
        },
{
    hide(mrel);
    hide(read_opnd);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    match imm {
        None => {
            let t = read_reg(a, stk, m, dst, w);
            proof {
                lemma_ext(a0, *a);
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s)
                    implies val(a.ns@, q, t) == (s.gpr[gpr_index(dst) as int] as nat % wmod(w)) as u64 by {
                    assert(read_opnd(s, Opnd::Reg(dst), w, 0)->Some_0.0 == val(a.ns@, q, t));
                    reveal(read_opnd);
                }
            }
            (t, b)
        },
        Some(k) => {
            let c = konst(a, i2u(k));
            let ghost a1 = *a;
            let n = wn_x(w);
            let t = low(a, n, c);
            proof {
                lemma_ext_trans(a0, a1, *a);
                lemma_ext(a0, *a);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == (k as int % wmod(w) as int) as u64 by {
                    assert(val(a1.ns@, q, c) == wrap(k as int));
                    lemma_mod_narrow(k as int, w);
                }
            }
            (b, t)
        },
    }
}

#[verifier::spinoff_prover]
pub fn sym_imul(a: &mut Arena, stk: u64, m: &mut MS, w: Width, dst: Gpr, src: Opnd, imm: Option<i64>, l: u64)
    -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Imul { w, dst, src, imm }, l as nat, go, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(read_opnd);
    hide(write_opnd);
    hide(imul_val);
    hide(sl_vals);
    hide(rd_ev);
    hide(wr_ev);
    if !(matches!(w, Width::W4) || matches!(w, Width::W8)) {
        return None;
    }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (b, rd) = sym_read(a, stk, m, src, w)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let (x, y) = sym_factors(a, stk, m, w, dst, b, imm);
    let ghost a2 = *a;
    proof {
        lemma_rel_ext(a1, a2, stk, m0);
        lemma_ext_trans(a0, a1, a2);
    }
    let d = bin(a, Op::Mul, x, y, FUEL);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a1, a2, a3); }
    let n = wn_x(w);
    let v = low(a, n, d);
    let ghost a4 = *a;
    proof {
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a1, a3, a4);
        lemma_rel_ext(a0, a4, stk, m0);
    }
    let wr = sym_write(a, stk, m, Opnd::Reg(dst), w, v)?;
    let ghost m1 = *m;
    let fl = SFl { cf: None, zf: None, sf: None, of: None, lt: None };
    m.fl = fl;
    m.pc = m.pc + l;
    proof {
        lemma_ext_trans(a0, a4, *a);
        lemma_ext_trans(a1, a4, *a);
        lemma_ext(a1, *a);
    }
    let ev = evs(rd, None, n, Ghost(a.ns@));
    proof {
        let i = Instr::Imul { w, dst, src, imm };
        assert(ms_in(a.ns@, stk, *m)) by {
            assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len());
        }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            lemma_rel_ext(a0, a1, stk, m0);
            lemma_rel_ext(a0, a4, stk, m0);
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a4.ns@, q, lay, s0, m0, stk, s1));
            let (p, rl) = (val(a1.ns@, q, b), rd_ev(a1.ns@, q, rd, n));
            assert(read_opnd(s1, src, w, s1.rip) == Some((p, rl)));
            lemma_read_bound(s1, src, w, s1.rip);
            let f: u64 = match imm { None => (s1.gpr[gpr_index(dst) as int] as nat % wmod(w)) as u64, Some(_) => p };
            let g: u64 = match imm { None => p, Some(k) => (k as int % wmod(w) as int) as u64 };
            assert(val(a2.ns@, q, x) == f && val(a2.ns@, q, y) == g);
            assert(f < wmod(w) && g < wmod(w));
            let z = imul_val(w, f, g).0;
            assert(val(a4.ns@, q, v) == z) by {
                assert(val(a3.ns@, q, d) == wrap(f * g)) by { reveal(op_val); }
                lemma_imul_num(w, f, g);
            }
            let out = write_opnd(s1, Opnd::Reg(dst), w, z, s1.rip);
            assert(out is Some && rel(a.ns@, q, lay, s0, m1, stk, out->Some_0.0) && out->Some_0.0.rip == s1.rip
                && out->Some_0.1 == wr_ev(a.ns@, q, wr, n));
            let (s2, wl) = out->Some_0;
            assert(wl =~= Seq::<Leak>::empty()) by { reveal(wr_ev); }
            let c = mul_flags(imul_val(w, f, g).1);
            let s3 = MState { flags: c, ..s2 };
            assert(fl_ok(a.ns@, q, fl, c));
            lemma_set_flags(a.ns@, q, lay, s0, m1, stk, s2, fl, c);
            let m3 = MS { g: m1.g, fl, stk: m1.stk, pc: m.pc, log: m1.log, x: m1.x };
            lemma_rel_pc(a.ns@, q, lay, s0, MS { g: m1.g, fl, stk: m1.stk, pc: m1.pc, log: m1.log, x: m1.x }, stk, s3, m.pc);
            assert(exec_imul(w, dst, src, imm, s1) == Some((s3, rl + wl)));
            assert(exec_instr(lay.fs, rebased(lay.base, i), s1) == Some((s3, rl + wl)));
            assert(sl_vals(a.ns@, q, ev@) =~= rl + wl) by {
                reveal(rd_ev);
                reveal(wr_ev);
                if let Some(ad) = rd { assert(a1.has(ad)); lemma_ext_val(a1, *a, q, ad); }
            }
            lemma_on(a.ns@, m3, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s3);
        }
    }
    Some((Go::On, None, ev))
}

} // verus!
