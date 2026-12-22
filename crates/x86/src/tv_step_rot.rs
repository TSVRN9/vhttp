//! `tv_step`'s rotates: ROL and ROR by a constant (by CL: `tv_step_shcl`). The result is the OR of the two shifts, the term the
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
use crate::tv_step::{rebased, Go};
#[cfg(verus_keep_ghost)]
use crate::tv_step_alu::lemma_fl_ext;
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
#[cfg(verus_keep_ghost)]
use crate::tv_step_flags::*;
use crate::tv_step_opnd::*;
use crate::tv_step_src::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub open spec fn rot_ok(op: Shift, w: Width) -> bool { (op is Rol || op is Ror) && !(w is W16) }

pub open spec fn bits(w: Width) -> u64 { if w is W1 { 8 } else if w is W2 { 16 } else if w is W4 { 32 } else { 64 } }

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

/// And of an 8-bit one.
#[verifier::spinoff_prover]
proof fn lemma_rot8(x: u64, k: u64)
    requires 0 < k < 8, x < 0x100,
    ensures ({
        let hi = (x * pow2(k as nat)) % 0x100;
        let lo = x as nat / pow2((8 - k) as nat);
        (hi as u64) | (lo as u64) == hi + lo && hi + lo < 0x100
    }),
{
    let j = (8 - k) as u64;
    let p = pow2(k as nat);
    vstd::bits::lemma_u64_pow2_no_overflow(k as nat);
    vstd::bits::lemma_u64_shl_is_mul(1, k);
    vstd::bits::lemma_u64_shr_is_div(x, j);
    let h = 1u64 << k;
    assert(h == p);
    assert(h <= 0x100) by (bit_vector) requires k < 8, h == 1u64 << k;
    assert(x * h <= u64::MAX) by (nonlinear_arith) requires x < 0x100, h <= 0x100;
    vstd::bits::lemma_u64_shl_is_mul(x, k);
    let y = x << k;
    let c = y % 0x100;
    let d = x >> j;
    assert(c | d == add(c, d) && add(c, d) < 0x100 && d <= x) by (bit_vector)
        requires 0 < k < 8, j == 8 - k, x < 0x100, y == x << k, c == y % 0x100, d == x >> j;
    assert(c as int == (x * p) % 0x100);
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
    } else if w is W2 {
        lemma_rot16(x, k);
    } else {
        lemma_rot8(x, k);
    }
}

/// The result term.
#[verifier::spinoff_prover]
fn sym_rotval(a: &mut Arena, left: bool, w: Width, x: usize, t: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(x), !(w is W16), 0 < t < bits(w),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho, cnt: nat, cf: bool|
            val(old(a).ns@, q, x) < wmod(w) && shift_count(w, cnt) == t
            ==> #[trigger] shift_val(rop(left), w, val(old(a).ns@, q, x), cnt, cf) == val(final(a).ns@, q, r),
{
    hide(op_val);
    let ghost a0 = *a;
    let n: u64 = match w { Width::W1 => 8, Width::W2 => 16, Width::W4 => 32, _ => 64 };
    let k = if left { t } else { n - t };
    let s = bin_c(a, Op::Shl, x, k, FUEL);
    let ghost a1 = *a;
    let h = match w { Width::W1 => low(a, 1, s), Width::W2 => low(a, 2, s), Width::W4 => low(a, 4, s), _ => s };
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
                } else if w is W1 {
                    assert(val(a2.ns@, q, h) == p as nat % 0x100);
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
            if w is W4 { lemma_rot32(v, k); } else if w is W8 { lemma_rot64(v, k); } else if w is W2 { lemma_rot16(v, k); } else { lemma_rot8(v, k); }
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
    requires !(w is W16),
    ensures
        (v * pow2(k as nat)) % (wmod(w) as int) == if w is W1 { wrap(v * pow2(k as nat)) as int % 0x100 } else if w is W2 { wrap(v * pow2(k as nat)) as int % 0x1_0000 } else if w is W4 { wrap(v * pow2(k as nat)) as int % 0x1_0000_0000 } else {
            wrap(v * pow2(k as nat)) as int },
{
    crate::tv_step_opnd::lemma_mod_narrow(v * pow2(k as nat), w);
    if w is W8 {
        lemma_mod_once(wrap(v * pow2(k as nat)) as int, 0x1_0000_0000_0000_0000);
    }
}

/// The machine's side of a rotate, from the read of `p` and the write of the result.
proof fn lemma_rot_exec(fs: u64, op: Shift, w: Width, dst: Opnd, count: Count, s: MState, p: u64, rl: Seq<Leak>, z: u64, s2: MState, wl: Seq<Leak>)
    requires
        op is Rol || op is Ror, !(count is Cl), read_opnd(s, dst, w, s.rip) == Some((p, rl)),
        z == shift_val(op, w, p, count_val(s, count), s.flags.cf == Some(true)), write_opnd(s, dst, w, z, s.rip) == Some((s2, wl)),
    ensures ({
        let f = flags_shift(op, w, p, count_val(s, count), s.flags);
        &&& exec_instr(fs, Instr::Sh { op, w, dst, count }, s) == Some((MState { flags: f, ..s2 }, rl + wl))
        &&& f.zf == s.flags.zf && f.sf == s.flags.sf && doit(Instr::Sh { op, w, dst, count })
    }),
{
    hide(read_opnd);
    hide(write_opnd);
    hide(shift_val);
}

/// One state's rotate, from the written term.
#[verifier::spinoff_prover]
proof fn lemma_rot_state(gs: Seq<Rg>, fs: Seq<Fact>, a0: Arena, m0: MS, a1: Arena, a2: Arena, a: Arena, m: MS, stk: u64, op: Shift, w: Width, dst: Opnd, count: Count,
    l: u64, x: usize, v: usize, t: u64, left: bool, fl: SFl, rd: Option<usize>, ev: Seq<SL>, q: Rho, lay: Layout, s0: MState, s: MState)
    requires
        ext(a0, a1), ext(a1, a2), ext(a0, a2), ms_in(a0.ns@, stk, m0), a1.has(x), ad_in(a1.ns@, rd), op == rop(left), !(count is Cl), !(w is W16),
        shift_count(w, count_val(next_of(s, l), count)) == t, fl == (SFl { cf: None, zf: m0.fl.zf, sf: m0.fl.sf, of: None, lt: None }),
        q.gs == gs, facts_ok(a0.ns@, q, fs), pre(a0.ns@, q, lay, s0, m0, stk, s),
        finished(gs, fs, a0.ns@, m0, a2.ns@, a.ns@, m, stk, Instr::Sh { op, w, dst, count }, l, dst, w, v, fl, rd, None, None, ev, q, lay, s0, s),
        forall|cnt: nat, cf: bool| val(a1.ns@, q, x) < wmod(w) && shift_count(w, cnt) == t ==> #[trigger] shift_val(op, w, val(a1.ns@, q, x), cnt, cf) == val(a2.ns@, q, v),
        read_opnd(next_of(s, l), dst, w, next_of(s, l).rip) == Some((val(a1.ns@, q, x), rd_ev(a1.ns@, q, rd, wn(w)))), val(a1.ns@, q, x) < wmod(w),
    ensures eff_at(a.ns@, m, Instr::Sh { op, w, dst, count }, l as nat, Go::On, None, ev, q, lay, s0, s),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(read_opnd);
    hide(write_opnd);
    hide(shift_val);
    hide(flags_shift);
    hide(exec_instr);
    hide(doit);
    hide(sl_vals);
    hide(rd_ev);
    hide(eff_at);
    lemma_ext(a1, a2);
    let s1 = next_of(s, l);
    let p = val(a1.ns@, q, x);
    let rl = rd_ev(a2.ns@, q, rd, wn(w));
    assert(rl == rd_ev(a1.ns@, q, rd, wn(w))) by {
        reveal(rd_ev);
        if let Some(ad) = rd { assert(a1.has(ad)); }
    }
    assert(read_opnd(s1, dst, w, s1.rip) == Some((p, rl)) && p < wmod(w));
    let cnt = count_val(s1, count);
    assert(shift_count(w, cnt) == t);
    let z = shift_val(op, w, p, cnt, s1.flags.cf == Some(true));
    assert(val(a2.ns@, q, v) == z);
    let (s2, wl) = write_opnd(s1, dst, w, z, s1.rip)->Some_0;
    let f = flags_shift(op, w, p, cnt, s1.flags);
    lemma_rot_exec(lay.fs, op, w, dst, count, s1, p, rl, z, s2, wl);
    assert(fl_ok(a0.ns@, q, m0.fl, s.flags)) by { reveal(mrel); }
    lemma_fl_ext(a0, a2, q, m0.fl, s.flags);
    assert(fl_ok(a2.ns@, q, fl, f));
    assert(rl + rd_ev(a2.ns@, q, None, wn(w)) + wl =~= rl + wl) by { reveal(rd_ev); }
}

/// ROL and ROR: CF and OF become unknown, ZF and SF stay.
#[verifier::spinoff_prover]
pub fn sym_rot(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, op: Shift, w: Width, dst: Opnd, count: Count, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, Instr::Sh { op, w, dst, count }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(read_opnd);
    hide(write_opnd);
    hide(shift_val);
    hide(flags_shift);
    hide(exec_instr);
    hide(doit);
    hide(sl_vals);
    hide(rd_ev);
    let n: u64 = match w { Width::W1 => 8, Width::W2 => 16, Width::W4 => 32, Width::W8 => 64, _ => return None };
    let left = match op { Shift::Rol => true, Shift::Ror => false, _ => return None };
    let t: u64 = match count { Count::Imm(k) => k as u64 % (if n == 64 { 64 } else { 32 }), Count::One => 1, Count::Cl => return None };
    if t == 0 || t >= n {
        return None;
    }
    let ghost i = Instr::Sh { op, w, dst, count };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_src(a, stk, gs, fs, m, dst, w)?;
    let ghost a1 = *a;
    let v = sym_rotval(a, left, w, x, t);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let fl = SFl { cf: None, zf: m.fl.zf, sf: m.fl.sf, of: None, lt: None };
    let ev = finish(a, stk, gs, fs, m, dst, w, v, fl, rd, None, l, Ghost(a0), Ghost(i), Ghost(None))?;
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            assert(finished(gs@, fs@, a0.ns@, m0, a2.ns@, a.ns@, *m, stk, i, l, dst, w, v, fl, rd, None, None, ev@, q, lay, s0, s));
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            assert(read_opnd(s1, dst, w, s1.rip) == Some((val(a1.ns@, q, x), rd_ev(a1.ns@, q, rd, wn(w)))));
            assert(shift_count(w, count_val(s1, count)) == t && op == rop(left));
            lemma_rot_state(gs@, fs@, a0, m0, a1, a2, *a, *m, stk, op, w, dst, count, l, x, v, t, left, fl, rd, ev@, q, lay, s0, s);
        }
    }
    Some((None, ev))
}

} // verus!
