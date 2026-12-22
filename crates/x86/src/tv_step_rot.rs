//! `tv_step`'s rotates: ROL and ROR by a constant, 16, 32 and 64 bits. The result is the OR of the two shifts, the term the
//! MIR's `(x << n) | (x >> (bits - n))` builds.
use crate::abi::Layout;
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
#[cfg(verus_keep_ghost)]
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

pub open spec fn rot_ok(op: Shift, w: Width) -> bool { (op is Rol || op is Ror) && (w is W2 || w is W4 || w is W8) }

pub open spec fn bits(w: Width) -> u64 { if w is W2 { 16 } else if w is W4 { 32 } else { 64 } }

/// A 64-bit shift left is the product, wrapped.
#[verifier::spinoff_prover]
pub proof fn lemma_shl64(x: u64, k: u64)
    requires 0 < k < 64,
    ensures x << k == wrap(x * pow2(k as nat)),
{
    let j = (64 - k) as u64;
    let p = pow2(k as nat);
    vstd::bits::lemma_u64_pow2_no_overflow(k as nat);
    vstd::bits::lemma_u64_shl_is_mul(1, k);
    let h = 1u64 << k;
    assert(h == p);
    // `x << k` is the low `64 - k` bits times `2^k`, which fits; the rest of `x * 2^k` is a multiple of 2^64
    let g = 1u64 << j;
    vstd::bits::lemma_u64_pow2_no_overflow(j as nat);
    vstd::bits::lemma_u64_shl_is_mul(1, j);
    let y = x % g;
    let z = sub(g, 1);
    assert(x & z == y) by {
        vstd::bits::lemma_u64_low_bits_mask_is_mod(x, j as nat);
        reveal(vstd::bits::low_bits_mask);
        assert(z == vstd::bits::low_bits_mask(j as nat));
    }
    let qq = x / g;
    assert(g > 0 && g * h == 0x1_0000_0000_0000_0000) by {
        vstd::arithmetic::power2::lemma_pow2_adds(j as nat, k as nat);
        vstd::arithmetic::power2::lemma_pow2_pos(j as nat);
        vstd::arithmetic::power2::lemma2_to64();
    }
    assert(y * h <= u64::MAX) by (nonlinear_arith) requires y < g, g * h == 0x1_0000_0000_0000_0000int, h > 0;
    vstd::bits::lemma_u64_shl_is_mul(y, k);
    assert(y << k == x << k) by (bit_vector)
        requires 0 < k < 64, j == 64 - k, g == 1u64 << j, z == sub(g, 1), y == x & z;
    assert(x == g * qq + y) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, g as int); }
    assert(x * h == qq * 0x1_0000_0000_0000_0000 + y * h) by (nonlinear_arith)
        requires x == g * qq + y, g * h == 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x * p, 0x1_0000_0000_0000_0000, qq as int, y * h);
    assert(x << k == wrap(x * p));
}

/// The two halves of a 64-bit rotate left share no bit.
#[verifier::spinoff_prover]
proof fn lemma_rot64(x: u64, k: u64)
    requires 0 < k < 64,
    ensures wrap(x * pow2(k as nat)) | ((x as nat / pow2((64 - k) as nat)) as u64)
        == wrap(x * pow2(k as nat)) as int + x as nat / pow2((64 - k) as nat),
{
    let j = (64 - k) as u64;
    lemma_shl64(x, k);
    vstd::bits::lemma_u64_shr_is_div(x, j);
    lemma_disj64(x, k, j);
}

proof fn lemma_disj64(x: u64, k: u64, j: u64)
    requires 0 < k < 64, j == 64 - k,
    ensures (x << k) | (x >> j) == add(x << k, x >> j), (x << k) <= sub(0xffff_ffff_ffff_ffff, x >> j),
{
    assert((x << k) | (x >> j) == add(x << k, x >> j) && (x << k) <= sub(0xffff_ffff_ffff_ffff, x >> j)) by (bit_vector)
        requires 0 < k < 64, j == 64 - k;
}

/// And of a 32-bit one.
#[verifier::spinoff_prover]
proof fn lemma_rot32(x: u64, k: u64)
    requires 0 < k < 32, x < 0x1_0000_0000,
    ensures ({
        let hi = (x * pow2(k as nat)) % 0x1_0000_0000;
        let lo = x as nat / pow2((32 - k) as nat);
        (hi as u64) | (lo as u64) == hi + lo && hi + lo < 0x1_0000_0000
    }),
{
    let j = (32 - k) as u64;
    let p = pow2(k as nat);
    vstd::bits::lemma_u64_pow2_no_overflow(k as nat);
    vstd::bits::lemma_u64_shl_is_mul(1, k);
    vstd::bits::lemma_u64_shr_is_div(x, j);
    let h = 1u64 << k;
    assert(h == p);
    assert(h <= 0x1_0000_0000) by (bit_vector) requires k < 32, h == 1u64 << k;
    assert(x * h <= u64::MAX) by (nonlinear_arith) requires x < 0x1_0000_0000, h <= 0x1_0000_0000;
    vstd::bits::lemma_u64_shl_is_mul(x, k);
    let y = x << k;
    assert(y == x * p);
    let c = y % 0x1_0000_0000;
    let d = x >> j;
    assert(c | d == add(c, d) && add(c, d) < 0x1_0000_0000 && d <= x) by (bit_vector)
        requires 0 < k < 32, j == 32 - k, x < 0x1_0000_0000, y == x << k, c == y % 0x1_0000_0000, d == x >> j;
    assert(add(c, d) == c + d);
    assert(c as int == (x * p) % 0x1_0000_0000);
    assert(d as int == x as nat / pow2((32 - k) as nat));
}

/// And of a 16-bit one.
#[verifier::spinoff_prover]
proof fn lemma_rot16(x: u64, k: u64)
    requires 0 < k < 16, x < 0x1_0000,
    ensures ({
        let hi = (x * pow2(k as nat)) % 0x1_0000;
        let lo = x as nat / pow2((16 - k) as nat);
        (hi as u64) | (lo as u64) == hi + lo && hi + lo < 0x1_0000
    }),
{
    let j = (16 - k) as u64;
    let p = pow2(k as nat);
    vstd::bits::lemma_u64_pow2_no_overflow(k as nat);
    vstd::bits::lemma_u64_shl_is_mul(1, k);
    vstd::bits::lemma_u64_shr_is_div(x, j);
    let h = 1u64 << k;
    assert(h == p);
    assert(h <= 0x1_0000) by (bit_vector) requires k < 16, h == 1u64 << k;
    assert(x * h <= u64::MAX) by (nonlinear_arith) requires x < 0x1_0000, h <= 0x1_0000;
    vstd::bits::lemma_u64_shl_is_mul(x, k);
    let y = x << k;
    let c = y % 0x1_0000;
    let d = x >> j;
    assert(c | d == add(c, d) && add(c, d) < 0x1_0000 && d <= x) by (bit_vector)
        requires 0 < k < 16, j == 16 - k, x < 0x1_0000, y == x << k, c == y % 0x1_0000, d == x >> j;
    assert(c as int == (x * p) % 0x1_0000);
}

/// The result of a rotate as one of the left, `k` bits.
#[verifier::spinoff_prover]
proof fn lemma_rot_val(op: Shift, w: Width, x: u64, cnt: nat, cf: bool, k: u64)
    requires
        rot_ok(op, w), x < wmod(w), 0 < shift_count(w, cnt) < bits(w),
        k == (if op is Rol { shift_count(w, cnt) as int } else { bits(w) - shift_count(w, cnt) }),
    ensures
        shift_val(op, w, x, cnt, cf) == (x * pow2(k as nat)) % (wmod(w) as int) + x as nat / pow2((bits(w) - k) as nat),
{
    let t = shift_count(w, cnt);
    let n = bits(w) as nat;
    assert(x as nat % wmod(w) == x);
    assert(t % n == t) by { vstd::arithmetic::div_mod::lemma_small_mod(t, n); }
    assert(wbits(w) == n);
    if w is W4 {
        lemma_rot32(x, k);
    } else if w is W8 {
        lemma_rot64(x, k);
    } else {
        lemma_rot16(x, k);
    }
}

/// The result term.
#[verifier::spinoff_prover]
fn sym_rotval(a: &mut Arena, left: bool, w: Width, x: usize, t: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(x), w is W2 || w is W4 || w is W8, 0 < t < bits(w),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho, cnt: nat, cf: bool|
            val(old(a).ns@, q, x) < wmod(w) && shift_count(w, cnt) == t
            ==> #[trigger] shift_val(rop(left), w, val(old(a).ns@, q, x), cnt, cf) == val(final(a).ns@, q, r),
{
    hide(op_val);
    let ghost a0 = *a;
    let n: u64 = match w { Width::W2 => 16, Width::W4 => 32, _ => 64 };
    let k = if left { t } else { n - t };
    let s = bin_c(a, Op::Shl, x, k, FUEL);
    let ghost a1 = *a;
    let h = match w { Width::W2 => low(a, 2, s), Width::W4 => low(a, 4, s), _ => s };
    let ghost a2 = *a;
    proof {
        lemma_ext(a0, a1);
        lemma_ext_trans(a0, a1, a2);
        lemma_ext(a0, a2);
    }
    let d = bin_c(a, Op::Shr, x, n - k, FUEL);
    let ghost a3 = *a;
    proof {
        lemma_ext_trans(a0, a2, a3);
        lemma_ext(a2, a3);
        lemma_ext(a0, a3);
    }
    let r = if left { bin(a, Op::Or, h, d, FUEL) } else { bin(a, Op::Or, d, h, FUEL) };
    proof {
        lemma_ext_trans(a0, a3, *a);
        assert forall|q: Rho, cnt: nat, cf: bool|
            val(a0.ns@, q, x) < wmod(w) && shift_count(w, cnt) == t
            implies #[trigger] shift_val(rop(left), w, val(a0.ns@, q, x), cnt, cf) == val(a.ns@, q, r) by {
            let v = val(a0.ns@, q, x);
            assert(a0.has(x) && a1.has(s) && a2.has(h) && a3.has(d) && a3.has(h));
            let p = wrap(v * pow2(k as nat));
            assert(val(a1.ns@, q, s) == p) by {
                assert(val(a1.ns@, q, s) == op_val(Op::Shl, v, k));
                lemma_shl_val(v, k);
            }
            let hi = val(a3.ns@, q, h);
            assert(hi == (v * pow2(k as nat)) % (wmod(w) as int)) by {
                lemma_rot_hi(w, v, k);
                if w is W4 {
                    assert(val(a2.ns@, q, h) == p as nat % 0x1_0000_0000);
                } else if w is W2 {
                    assert(val(a2.ns@, q, h) == p as nat % 0x1_0000);
                } else {
                    assert(a2 == a1);
                }
            }
            let lo = val(a3.ns@, q, d);
            assert(lo == v as nat / pow2((n - k) as nat)) by {
                assert(val(a3.ns@, q, d) == op_val(Op::Shr, val(a2.ns@, q, x), (n - k) as u64));
                lemma_shr_val(v, (n - k) as u64);
            }
            assert(val(a.ns@, q, r) == hi | lo) by { lemma_or_val(hi, lo); }
            if w is W4 { lemma_rot32(v, k); } else if w is W8 { lemma_rot64(v, k); } else { lemma_rot16(v, k); }
            lemma_rot_val(rop(left), w, v, cnt, cf, k);
        }
    }
    r
}

pub open spec fn rop(left: bool) -> Shift { if left { Shift::Rol } else { Shift::Ror } }

pub proof fn lemma_shl_val(v: u64, k: u64)
    requires k < 64,
    ensures op_val(Op::Shl, v, k) == wrap(v * pow2(k as nat)),
{
    assert(k % 64 == k);
}

pub proof fn lemma_shr_val(v: u64, k: u64)
    requires k < 64,
    ensures op_val(Op::Shr, v, k) == v as nat / pow2(k as nat),
{
    assert(k % 64 == k);
    vstd::arithmetic::power2::lemma_pow2_pos(k as nat);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(v as int, 1, pow2(k as nat) as int);
}

proof fn lemma_or_val(x: u64, y: u64)
    ensures op_val(Op::Or, x, y) == x | y, op_val(Op::Or, y, x) == x | y,
{
    assert(x | y == y | x) by (bit_vector);
}

proof fn lemma_rot_hi(w: Width, v: u64, k: u64)
    requires w is W2 || w is W4 || w is W8,
    ensures
        (v * pow2(k as nat)) % (wmod(w) as int) == if w is W2 { wrap(v * pow2(k as nat)) as int % 0x1_0000 } else if w is W4 { wrap(v * pow2(k as nat)) as int % 0x1_0000_0000 } else {
            wrap(v * pow2(k as nat)) as int },
{
    crate::tv_step_opnd::lemma_mod_narrow(v * pow2(k as nat), w);
    if w is W8 {
        lemma_mod_once(wrap(v * pow2(k as nat)) as int, 0x1_0000_0000_0000_0000);
    }
}

/// The machine's side of a rotate by a count that is not 0.
#[verifier::spinoff_prover]
proof fn lemma_rot_exec(lay: Layout, op: Shift, w: Width, dst: Opnd, count: Count, s: MState, p: u64, rl: Seq<Leak>, s2: MState, wl: Seq<Leak>)
    requires
        op is Rol || op is Ror, read_opnd(s, dst, w, s.rip) == Some((p, rl)),
        write_opnd(s, dst, w, shift_val(op, w, p, count_val(s, count), s.flags.cf == Some(true)), s.rip) == Some((s2, wl)),
    ensures ({
        let g = flags_shift(op, w, p, count_val(s, count), s.flags);
        &&& g.zf == s.flags.zf && g.sf == s.flags.sf
        &&& exec_instr(lay.fs, rebased(lay.base, Instr::Sh { op, w, dst, count }), s) == Some((MState { flags: g, ..s2 }, rl + wl))
    }),
{
    hide(read_opnd);
    hide(write_opnd);
    hide(shift_val);
    let i = Instr::Sh { op, w, dst, count };
    assert(exec_sh(op, w, dst, count, s) == Some((MState { flags: flags_shift(op, w, p, count_val(s, count), s.flags), ..s2 }, rl + wl)));
    assert(rebased(lay.base, i) == i);
    crate::mem_run::lemma_disp(lay.fs, i, s);
}

/// From the write of the result on: the flags, the instruction pointer, the step.
#[verifier::spinoff_prover]
proof fn lemma_rot_tail(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m0: MS, m1: MS, m: MS, stk: u64, s: MState, op: Shift, w: Width, dst: Opnd,
    count: Count, l: u64, p: u64, rl: Seq<Leak>, s2: MState, wl: Seq<Leak>, ev: Seq<SL>)
    requires
        op is Rol || op is Ror, !(count is Cl), 1 <= l <= 15, m0.pc + l <= u64::MAX, s.rip == wrap(lay.base + m0.pc),
        m1.fl == m0.fl, m1.pc == m0.pc, m == (MS { fl: SFl { cf: None, zf: m0.fl.zf, sf: m0.fl.sf, of: None, lt: None }, pc: (m0.pc + l) as u64, ..m1 }),
        fl_ok(ns, q, m0.fl, s.flags), rel(ns, q, lay, s0, m1, stk, s2), sl_vals(ns, q, ev) == rl + wl,
        ({
            let s1 = at_rip(s, wrap(s.rip + l));
            &&& s2.rip == s1.rip && read_opnd(s1, dst, w, s1.rip) == Some((p, rl))
            &&& write_opnd(s1, dst, w, shift_val(op, w, p, count_val(s1, count), s1.flags.cf == Some(true)), s1.rip) == Some((s2, wl))
        }),
    ensures eff_at(ns, m, Instr::Sh { op, w, dst, count }, l as nat, Go::On, None, ev, q, lay, s0, s),
{
    hide(mrel);
    hide(exec_instr);
    hide(read_opnd);
    hide(write_opnd);
    hide(shift_val);
    hide(flags_shift);
    hide(sl_vals);
    let s1 = at_rip(s, wrap(s.rip + l));
    let g = flags_shift(op, w, p, count_val(s1, count), s1.flags);
    lemma_rot_exec(lay, op, w, dst, count, s1, p, rl, s2, wl);
    assert(fl_ok(ns, q, m.fl, g));
    lemma_set_flags(ns, q, lay, s0, m1, stk, s2, m.fl, g);
    let s3 = MState { flags: g, ..s2 };
    lemma_rel_pc(ns, q, lay, s0, MS { fl: m.fl, ..m1 }, stk, s3, m.pc);
    lemma_on(ns, m, m, stk, m0.pc, l, Instr::Sh { op, w, dst, count }, None, ev, q, lay, s0, s, s3);
}

/// ROL and ROR: CF and OF become unknown, ZF and SF stay.
#[verifier::spinoff_prover]
pub fn sym_rot(a: &mut Arena, stk: u64, m: &mut MS, op: Shift, w: Width, dst: Opnd, count: Count, l: u64)
    -> (r: Option<(Go, Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, vt, ev)) ==> kept(*old(a), *final(a), stk, *final(m), go, vt, ev@)
            && eff(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Sh { op, w, dst, count }, l as nat, go, vt, ev@),
{
    hide(op_val);
    hide(exec_instr);
    hide(eff_at);
    hide(fl_ok);
    hide(mrel);
    hide(read_opnd);
    hide(write_opnd);
    hide(shift_val);
    hide(flags_shift);
    hide(sl_vals);
    hide(rd_ev);
    hide(wr_ev);
    let n: u64 = match w { Width::W2 => 16, Width::W4 => 32, Width::W8 => 64, _ => return None };
    let left = match op { Shift::Rol => true, Shift::Ror => false, _ => return None };
    let t: u64 = match count { Count::Imm(k) => k as u64 % (if n == 64 { 64 } else { 32 }), Count::One => 1, Count::Cl => return None };
    if t == 0 || t >= n {
        return None;
    }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_read(a, stk, m, dst, w)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let v = sym_rotval(a, left, w, x, t);
    let ghost a2 = *a;
    proof {
        lemma_rel_ext(a1, a2, stk, m0);
        lemma_ext_trans(a0, a1, a2);
    }
    let wr = sym_write(a, stk, m, dst, w, v)?;
    let ghost m1 = *m;
    let fl = SFl { cf: None, zf: m.fl.zf, sf: m.fl.sf, of: None, lt: None };
    m.fl = fl;
    m.pc = m.pc + l;
    let wn = wn_x(w);
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_ext(a1, *a);
        assert(a1.has(x) && a2.has(v));
    }
    let ev = evs(rd, wr, wn, Ghost(a.ns@));
    proof {
        let i = Instr::Sh { op, w, dst, count };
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
            let (p, rl) = (val(a1.ns@, q, x), rd_ev(a1.ns@, q, rd, wn));
            assert(read_opnd(s1, dst, w, s1.rip) == Some((p, rl)));
            lemma_read_bound(s1, dst, w, s1.rip);
            assert(fl_ok(a0.ns@, q, m0.fl, s.flags)) by { reveal(mrel); }
            let cnt = count_val(s1, count);
            assert(shift_count(w, cnt) == t);
            let z = shift_val(op, w, p, cnt, s1.flags.cf == Some(true));
            assert(op == rop(left));
            assert(val(a2.ns@, q, v) == z);
            let out = write_opnd(s1, dst, w, z, s1.rip);
            assert(out is Some && rel(a.ns@, q, lay, s0, m1, stk, out->Some_0.0) && out->Some_0.0.rip == s1.rip
                && out->Some_0.1 == wr_ev(a.ns@, q, wr, wn));
            let (s2, wl) = out->Some_0;
            lemma_fl_ext(a0, *a, q, m0.fl, s.flags);
            assert(sl_vals(a.ns@, q, ev@) =~= rl + wl) by {
                reveal(rd_ev);
                reveal(wr_ev);
                if let Some(ad) = rd { assert(a1.has(ad)); lemma_ext_val(a1, *a, q, ad); }
            }
            lemma_rot_tail(a.ns@, q, lay, s0, m0, m1, *m, stk, s, op, w, dst, count, l, p, rl, s2, wl, ev@);
        }
        assert(eff(a0.ns@, m0, a.ns@, *m, stk, i, l as nat, Go::On, None, ev@)) by { reveal(eff_at); }
    }
    Some((Go::On, None, ev))
}

/// SDM Vol. 2 "RCL/RCR/ROL/ROR-Rotate": known rotates, by hand.
proof fn witness_rot()
    ensures
        shift_val(Shift::Rol, Width::W8, 0x8000_0000_0000_0001, 1, false) == 3,
        shift_val(Shift::Ror, Width::W4, 0x1234_5678, 8, false) == 0x7812_3456,
{
    vstd::arithmetic::power2::lemma2_to64();
    assert(shift_count(Width::W8, 1) == 1 && shift_count(Width::W4, 8) == 8);
    assert(wmod(Width::W8) == 0x1_0000_0000_0000_0000 && wmod(Width::W4) == 0x1_0000_0000);
    assert(wbits(Width::W8) == 64 && wbits(Width::W4) == 32);
    vstd::arithmetic::power2::lemma_pow2_unfold(64);
    assert(pow2(1) == 2 && pow2(63) == 0x8000_0000_0000_0000);
    assert(pow2(8) == 0x100 && pow2(24) == 0x100_0000);
    assert(0x1234_5678nat % 0x1_0000_0000 == 0x1234_5678 && 0x1234_5678nat / 0x100 == 0x12_3456) by (compute);
    assert((0x1234_5678nat * 0x100_0000) % 0x1_0000_0000 == 0x7800_0000) by (compute);
}

} // verus!
