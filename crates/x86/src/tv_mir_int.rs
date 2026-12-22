//! Integer operations of `tv_mir` as terms: `ctcore::sem`'s `binop`, `unop` and `cast` at `bool` and the types of at
//! most 64 bits, on operands that are the low bits of 64-bit terms. `Div` and `Rem` are `tv_mir_div`'s.
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, bits, cast, ival, signed, trunc, unop, uval};
use ctcore::syntax::{BinOp, IntTy, UnOp};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub const TWO64: u128 = 0x1_0000_0000_0000_0000;

/// `2^w` for the supported widths.
pub open spec fn md(w: u8) -> nat {
    if w == 1 { 2 } else if w == 8 { 0x100 } else if w == 16 { 0x1_0000 } else if w == 32 { 0x1_0000_0000 } else { 0x1_0000_0000_0000_0000 }
}

pub open spec fn w_ok(w: u8) -> bool { w == 1 || w == 8 || w == 16 || w == 32 || w == 64 }

/// The width of a supported type.
pub fn width(it: &IntTy) -> (r: Option<u8>)
    ensures r matches Some(w) ==> w_ok(w) && bits(*it) == w,
{
    match it {
        IntTy::Bool => Some(1),
        IntTy::U8 | IntTy::I8 => Some(8),
        IntTy::U16 | IntTy::I16 => Some(16),
        IntTy::U32 | IntTy::I32 => Some(32),
        IntTy::U64 | IntTy::I64 | IntTy::Usize | IntTy::Isize => Some(64),
        _ => None,
    }
}

pub fn is_signed(it: &IntTy) -> (r: bool)
    ensures r == signed(*it),
{
    matches!(it, IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128 | IntTy::Isize)
}

proof fn lemma_md(w: u8)
    requires w_ok(w),
    ensures pow2(w as nat) == md(w), md(w) > 0, 0x1_0000_0000_0000_0000int % (md(w) as int) == 0,
{
    vstd::arithmetic::power2::lemma2_to64();
}

/// Reducing modulo 2^64 first changes nothing modulo `md(w)`.
proof fn lemma_wrap_md(x: int, w: u8)
    requires w_ok(w),
    ensures (wrap(x) as int) % (md(w) as int) == x % (md(w) as int),
{
    let m = md(w) as int;
    let k = 0x1_0000_0000_0000_0000int / m;
    lemma_md(w);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(0x1_0000_0000_0000_0000int, m);
    assert(m * k == 0x1_0000_0000_0000_0000int);
    assert(k > 0) by (nonlinear_arith) requires m * k == 0x1_0000_0000_0000_0000int, m > 0;
    vstd::arithmetic::div_mod::lemma_mod_mod(x, m, k);
}

/// The low `w` bits of `t`.
pub fn tr(a: &mut Arena, w: u8, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(t), w_ok(w),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, t) as nat % md(w),
{
    if w == 1 {
        let ghost a0 = *a;
        let r = bin_c(a, Op::And, t, 1, 8);
        proof {
            assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) as nat % md(w) by {
                let x = val(a0.ns@, q, t);
                assert(x & 1 == x % 2) by (bit_vector);
            }
        }
        r
    } else {
        low(a, w / 8, t)
    }
}

/// The value of `ty` whose bits are `x`, reduced modulo `2^w`, is `x`'s.
proof fn lemma_ival_md(it: IntTy, w: u8, a: u128)
    requires w_ok(w), bits(it) == w,
    ensures
        uval(it, a) == a as int % (md(w) as int),
        ival(it, a) % (md(w) as int) == a as int % (md(w) as int),
        !signed(it) ==> ival(it, a) == a as int % (md(w) as int),
{
    let m = md(w) as int;
    lemma_md(w);
    let u = uval(it, a);
    vstd::arithmetic::div_mod::lemma_mod_twice(a as int, m);
    if ival(it, a) != u {
        vstd::arithmetic::div_mod::lemma_mod_sub_multiples_vanish(u, m);
    }
}

proof fn lemma_trunc(it: IntTy, w: u8, x: int)
    requires w_ok(w), bits(it) == w,
    ensures trunc(it, x) == x % (md(w) as int),
{
    lemma_md(w);
    let m = md(w) as int;
    vstd::arithmetic::div_mod::lemma_mod_bound(x, m);
}

/// Add, subtract and multiply depend only on the operands' low bits.
proof fn lemma_arith(it: IntTy, w: u8, a: u128, c: u128, x: int, y: int)
    requires w_ok(w), bits(it) == w, x == a as int % (md(w) as int), y == c as int % (md(w) as int),
    ensures
        (ival(it, a) + ival(it, c)) % (md(w) as int) == (x + y) % (md(w) as int),
        (ival(it, a) - ival(it, c)) % (md(w) as int) == (x - y) % (md(w) as int),
        (ival(it, a) * ival(it, c)) % (md(w) as int) == (x * y) % (md(w) as int),
{
    let m = md(w) as int;
    lemma_md(w);
    lemma_ival_md(it, w, a);
    lemma_ival_md(it, w, c);
    let (i, j) = (ival(it, a), ival(it, c));
    vstd::arithmetic::div_mod::lemma_mod_twice(a as int, m);
    vstd::arithmetic::div_mod::lemma_mod_twice(c as int, m);
    assert(i % m == x % m && j % m == y % m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(i, j, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(x, y, m);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(i, j, m);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(x, y, m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(i, j, m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(x, y, m);
}

pub proof fn lemma_bitops(w: u8, a: u64, c: u64)
    requires w_ok(w),
    ensures
        ((a as u128) ^ (c as u128)) as int % (md(w) as int) == ((a as int % (md(w) as int)) as u64 ^ (c as int % (md(w) as int)) as u64),
        ((a as u128) & (c as u128)) as int % (md(w) as int) == ((a as int % (md(w) as int)) as u64 & (c as int % (md(w) as int)) as u64),
        ((a as u128) | (c as u128)) as int % (md(w) as int) == ((a as int % (md(w) as int)) as u64 | (c as int % (md(w) as int)) as u64),
{
    let (x, y, z) = (a ^ c, a & c, a | c);
    assert((a as u128) ^ (c as u128) == (a ^ c) as u128) by (bit_vector);
    assert((a as u128) & (c as u128) == (a & c) as u128) by (bit_vector);
    assert((a as u128) | (c as u128) == (a | c) as u128) by (bit_vector);
    let (p, q) = ((a as int % (md(w) as int)) as u64, (c as int % (md(w) as int)) as u64);
    if w == 1 {
        assert(p == a % 2 && q == c % 2);
        assert((a ^ c) % 2 == (a % 2) ^ (c % 2)) by (bit_vector);
        assert((a & c) % 2 == (a % 2) & (c % 2)) by (bit_vector);
        assert((a | c) % 2 == (a % 2) | (c % 2)) by (bit_vector);
    } else if w == 8 {
        assert(p == a % 0x100 && q == c % 0x100);
        assert((a ^ c) % 0x100 == (a % 0x100) ^ (c % 0x100)) by (bit_vector);
        assert((a & c) % 0x100 == (a % 0x100) & (c % 0x100)) by (bit_vector);
        assert((a | c) % 0x100 == (a % 0x100) | (c % 0x100)) by (bit_vector);
    } else if w == 16 {
        assert(p == a % 0x1_0000 && q == c % 0x1_0000);
        assert((a ^ c) % 0x1_0000 == (a % 0x1_0000) ^ (c % 0x1_0000)) by (bit_vector);
        assert((a & c) % 0x1_0000 == (a % 0x1_0000) & (c % 0x1_0000)) by (bit_vector);
        assert((a | c) % 0x1_0000 == (a % 0x1_0000) | (c % 0x1_0000)) by (bit_vector);
    } else if w == 32 {
        assert(p == a % 0x1_0000_0000 && q == c % 0x1_0000_0000);
        assert((a ^ c) % 0x1_0000_0000 == (a % 0x1_0000_0000) ^ (c % 0x1_0000_0000)) by (bit_vector);
        assert((a & c) % 0x1_0000_0000 == (a % 0x1_0000_0000) & (c % 0x1_0000_0000)) by (bit_vector);
        assert((a | c) % 0x1_0000_0000 == (a % 0x1_0000_0000) | (c % 0x1_0000_0000)) by (bit_vector);
    } else {
        assert(p == a && q == c);
        assert(x as int % (md(w) as int) == x && y as int % (md(w) as int) == y && z as int % (md(w) as int) == z);
    }
}

/// The term of a binary operator's result on `x` and `y`, operands already narrowed.
pub open spec fn bin_res(op: BinOp, it: IntTy, a: u64, c: u64) -> u64 {
    binop(op, it, a as u128, c as u128) as u64
}

/// `x + y`, `x - y`, `x * y` or a bit operation at width `w`.
fn t_arith(a: &mut Arena, op: &BinOp, w: u8, Ghost(it): Ghost<IntTy>, x: usize, y: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y), w_ok(w), bits(it) == w,
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, u: u64, v: u64|
            val(old(a).ns@, q, x) == u as nat % md(w) && val(old(a).ns@, q, y) == v as nat % md(w)
            ==> #[trigger] binop(*op, it, u as u128, v as u128) == #[trigger] val(final(a).ns@, q, t),
{
    let ghost a0 = *a;
    let o = match op {
        BinOp::Add => Op::Add,
        BinOp::Sub => Op::Sub,
        BinOp::Mul => Op::Mul,
        BinOp::BitXor => Op::Xor,
        BinOp::BitAnd => Op::And,
        BinOp::BitOr => Op::Or,
        _ => return None,
    };
    let s = bin(a, o, x, y, 8);
    let ghost a1 = *a;
    let arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul);
    let t = if arith { tr(a, w, s) } else { s };
    proof {
        assert forall|q: Rho, u: u64, v: u64|
            val(a0.ns@, q, x) == u as nat % md(w) && val(a0.ns@, q, y) == v as nat % md(w)
            implies #[trigger] binop(*op, it, u as u128, v as u128) == #[trigger] val(a.ns@, q, t) by {
            reveal(binop);
            let (p, s0) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
            let m = md(w) as int;
            lemma_md(w);
            if arith {
                lemma_arith(it, w, u as u128, v as u128, p as int, s0 as int);
                let e: int = if *op is Add { p + s0 } else if *op is Sub { p - s0 } else { p * s0 };
                lemma_wrap_md(e, w);
                assert(val(a1.ns@, q, s) == wrap(e));
                lemma_trunc(it, w, ival(it, u as u128) + ival(it, v as u128));
                lemma_trunc(it, w, ival(it, u as u128) - ival(it, v as u128));
                lemma_trunc(it, w, ival(it, u as u128) * ival(it, v as u128));
            } else {
                lemma_bitops(w, u, v);
                lemma_trunc(it, w, ((u as u128) ^ (v as u128)) as int);
                lemma_trunc(it, w, ((u as u128) & (v as u128)) as int);
                lemma_trunc(it, w, ((u as u128) | (v as u128)) as int);
            }
        }
    }
    Some(t)
}

pub open spec fn shift_op(left: bool) -> BinOp { if left { BinOp::Shl } else { BinOp::Shr } }

/// `x << sh` or, on unsigned types, `x >> sh`, the count taken modulo `w`.
fn t_shift(a: &mut Arena, left: bool, w: u8, Ghost(it): Ghost<IntTy>, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y), w_ok(w), w != 1, bits(it) == w,
    ensures
        final(a).wf() && ext(*old(a), *final(a)), final(a).has(r),
        forall|q: Rho, u: u64, v: u64|
            val(old(a).ns@, q, x) == u as nat % md(w) && val(old(a).ns@, q, y) == v as nat % md(w) && (left || !signed(it))
            ==> #[trigger] binop(shift_op(left), it, u as u128, v as u128) == #[trigger] val(final(a).ns@, q, r),
{
    let ghost a0 = *a;
    let sh = bin_c(a, Op::And, y, (w - 1) as u64, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let s = bin(a, if left { Op::Shl } else { Op::Shr }, x, sh, 8);
    let ghost a2 = *a;
    let r = if left { tr(a, w, s) } else { s };
    proof {
        assert forall|q: Rho, u: u64, v: u64|
            val(a0.ns@, q, x) == u as nat % md(w) && val(a0.ns@, q, y) == v as nat % md(w) && (left || !signed(it))
            implies #[trigger] binop(shift_op(left), it, u as u128, v as u128) == #[trigger] val(a.ns@, q, r) by {
            let (p, c) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
            let k = v as int % (w as int);
            assert(val(a1.ns@, q, sh) == c & ((w - 1) as u64));
            lemma_count(w, v, c);
            assert(val(a1.ns@, q, x) == p);
            lemma_shift(left, it, w, u, v, p);
            assert(val(a1.ns@, q, sh) == k as u64 && 0 <= k < 64);
            assert((k as u64 % 64) as nat == k as nat);
            if left {
                assert(val(a2.ns@, q, s) == wrap(p * pow2(k as nat)));
                assert(val(a.ns@, q, r) == val(a2.ns@, q, s) as nat % md(w));
            } else {
                assert(val(a2.ns@, q, s) == (p as nat / pow2(k as nat)) as u64);
                assert(r == s);
                assert(0 <= p as nat / pow2(k as nat) <= p) by {
                    vstd::arithmetic::power2::lemma_pow2_pos(k as nat);
                    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(p as int, 1, pow2(k as nat) as int);
                    vstd::arithmetic::div_mod::lemma_div_basics(p as int);
                    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(p as int, pow2(k as nat) as int);
                }
            }
        }
    }
    r
}

/// The shifts of `binop` in terms of the narrowed operand `p` and the count.
proof fn lemma_shift(left: bool, it: IntTy, w: u8, u: u64, v: u64, p: u64)
    requires w_ok(w), w != 1, bits(it) == w, p == u as nat % md(w), left || !signed(it),
    ensures ({
        let k = v as int % (w as int);
        binop(shift_op(left), it, u as u128, v as u128) == if left {
            (wrap(p * pow2(k as nat)) as int) % (md(w) as int)
        } else {
            (p as nat / pow2(k as nat)) as int
        }
    }),
{
    reveal(binop);
    let m = md(w) as int;
    let k = v as int % (w as int);
    lemma_md(w);
    lemma_ival_md(it, w, u as u128);
    lemma_ival_md(it, w, v as u128);
    lemma_count(w, v, p_of(w, v));
    assert(uval(it, v as u128) == v as int % m);
    assert((v as int % m) % (w as int) == k) by {
        lemma_mod_w(w, v);
    }
    vstd::arithmetic::power2::lemma_pow2_pos(k as nat);
    let pk = pow2(k as nat) as int;
    if left {
        let i = ival(it, u as u128);
        lemma_wrap_md(p * pk, w);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(i, pk, m);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(p as int, pk, m);
        vstd::arithmetic::div_mod::lemma_mod_twice(u as int, m);
        assert((i * pk) % m == (p * pk) % m);
        lemma_trunc(it, w, i * pk);
    } else {
        let d = p as int / pk;
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(p as int, 1, pk);
        vstd::arithmetic::div_mod::lemma_div_basics(p as int);
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(p as int, pk);
        lemma_trunc(it, w, d);
        vstd::arithmetic::div_mod::lemma_small_mod(d as nat, md(w));
    }
}

pub open spec fn p_of(w: u8, v: u64) -> u64 { (v as nat % md(w)) as u64 }

proof fn lemma_mod_w(w: u8, v: u64)
    requires w_ok(w), w != 1,
    ensures (v as int % (md(w) as int)) % (w as int) == v as int % (w as int),
{
    if w == 8 {
        assert((v % 0x100) % 8 == v % 8) by (bit_vector);
    } else if w == 16 {
        assert((v % 0x1_0000) % 16 == v % 16) by (bit_vector);
    } else if w == 32 {
        assert((v % 0x1_0000_0000) % 32 == v % 32) by (bit_vector);
    }
}

/// The sign bit of a `w`-bit value.
pub open spec fn sbit(w: u8) -> u64 { if w == 8 { 0x80 } else if w == 16 { 0x8000 } else if w == 32 { 0x8000_0000 } else { 0x8000_0000_0000_0000 } }

fn x_sbit(w: u8) -> (r: u64)
    ensures r == sbit(w),
{
    if w == 8 { 0x80 } else if w == 16 { 0x8000 } else if w == 32 { 0x8000_0000 } else { 0x8000_0000_0000_0000 }
}

/// The two's-complement 64-bit pattern of the signed value whose low `w` bits are `p`.
pub open spec fn sext(w: u8, p: u64) -> u64 { wrap((p ^ sbit(w)) - sbit(w)) }

/// Sign extension of a narrowed operand.
fn t_sext(a: &mut Arena, w: u8, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), w_ok(w),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == sext(w, val(old(a).ns@, q, x)),
{
    let ghost a0 = *a;
    let y = bin_c(a, Op::Xor, x, x_sbit(w), 8);
    let ghost a1 = *a;
    let r = bin_c(a, Op::Sub, y, x_sbit(w), 8);
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == sext(w, val(a0.ns@, q, x)) by {
            assert(val(a1.ns@, q, y) == val(a0.ns@, q, x) ^ sbit(w));
        }
    }
    r
}

/// The arithmetic shift: shift the biased value `i + 2^(w-1)` and take the shifted bias back off.
fn t_sar(a: &mut Arena, w: u8, Ghost(it): Ghost<IntTy>, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y), w_ok(w), w != 1, bits(it) == w, signed(it),
    ensures
        final(a).wf() && ext(*old(a), *final(a)), final(a).has(r),
        forall|q: Rho, u: u64, v: u64|
            val(old(a).ns@, q, x) == u as nat % md(w) && val(old(a).ns@, q, y) == v as nat % md(w)
            ==> #[trigger] binop(BinOp::Shr, it, u as u128, v as u128) == #[trigger] val(final(a).ns@, q, r),
{
    let ghost a0 = *a;
    let sh = bin_c(a, Op::And, y, (w - 1) as u64, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let b = bin_c(a, Op::Xor, x, x_sbit(w), 8);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); }
    let s = bin(a, Op::Shr, b, sh, 8);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); }
    let k0 = konst(a, x_sbit(w));
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); }
    let s0 = bin(a, Op::Shr, k0, sh, 8);
    let ghost a5 = *a;
    proof { lemma_ext(a4, a5); }
    let d = bin(a, Op::Sub, s, s0, 8);
    let ghost a6 = *a;
    let r = tr(a, w, d);
    proof {
        assert forall|q: Rho, u: u64, v: u64|
            val(a0.ns@, q, x) == u as nat % md(w) && val(a0.ns@, q, y) == v as nat % md(w)
            implies #[trigger] binop(BinOp::Shr, it, u as u128, v as u128) == #[trigger] val(a.ns@, q, r) by {
            let (p, c) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
            let k = v as int % (w as int);
            assert(val(a1.ns@, q, sh) == c & ((w - 1) as u64));
            lemma_count(w, v, c);
            assert(val(a1.ns@, q, x) == p);
            assert(val(a2.ns@, q, b) == p ^ sbit(w));
            assert(val(a2.ns@, q, sh) == k && val(a3.ns@, q, sh) == k && val(a4.ns@, q, sh) == k);
            assert((k as u64 % 64) as nat == k as nat);
            assert(val(a3.ns@, q, s) == ((p ^ sbit(w)) as nat / pow2(k as nat)) as u64);
            assert(val(a4.ns@, q, k0) == sbit(w));
            assert(val(a5.ns@, q, s0) == (sbit(w) as nat / pow2(k as nat)) as u64);
            assert(val(a5.ns@, q, s) == val(a3.ns@, q, s));
            assert(val(a6.ns@, q, d) == wrap(val(a5.ns@, q, s) - val(a5.ns@, q, s0)));
            lemma_sar(it, w, u, v, p);
        }
    }
    r
}

proof fn lemma_sar(it: IntTy, w: u8, u: u64, v: u64, p: u64)
    requires w_ok(w), w != 1, bits(it) == w, signed(it), p == u as nat % md(w),
    ensures ({
        let k = (v as int % (w as int)) as nat;
        let s = ((p ^ sbit(w)) as nat / pow2(k)) as u64;
        let s0 = (sbit(w) as nat / pow2(k)) as u64;
        binop(BinOp::Shr, it, u as u128, v as u128) == (wrap(s - s0) as int) % (md(w) as int)
    }),
{
    reveal(binop);
    let m = md(w) as int;
    let k = v as int % (w as int);
    lemma_md(w);
    lemma_ival_md(it, w, u as u128);
    lemma_ival_md(it, w, v as u128);
    lemma_mod_w(w, v);
    assert(uval(it, v as u128) == v as int % m);
    vstd::arithmetic::power2::lemma_pow2_pos(k as nat);
    let pk = pow2(k as nat) as int;
    let i = ival(it, u as u128);
    assert(sbit(w) == md(w) / 2);
    lemma_order(it, w, u as u128, p, sbit(w));
    let h = sbit(w) as int;
    // the bias is a multiple of the divisor
    vstd::arithmetic::power2::lemma_pow2_adds(k as nat, (w - 1 - k) as nat);
    vstd::arithmetic::power2::lemma_pow2_unfold(w as nat);
    vstd::arithmetic::power2::lemma2_to64();
    let z = pow2((w - 1 - k) as nat) as int;
    assert(h == pk * z);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(z, pk);
    vstd::arithmetic::div_mod::lemma_hoist_over_denominator(i, z, pk as nat);
    assert(z * pk == h) by (nonlinear_arith) requires h == pk * z;
    let s = (p ^ sbit(w)) as int / pk;
    assert(s == i / pk + z);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos((p ^ sbit(w)) as int, pk);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(h, pk);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator((p ^ sbit(w)) as int, 1, pk);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(h, 1, pk);
    vstd::arithmetic::div_mod::lemma_div_basics((p ^ sbit(w)) as int);
    vstd::arithmetic::div_mod::lemma_div_basics(h);
    assert(h / pk == z);
    lemma_wrap_md(i / pk, w);
    lemma_trunc(it, w, i / pk);
}

/// The count of a `w`-bit shift.
proof fn lemma_count(w: u8, v: u64, c: u64)
    requires w_ok(w), w != 1, c == v as nat % md(w),
    ensures (c & ((w - 1) as u64)) == v as int % (w as int),
{
    if w == 8 {
        assert((v % 0x100) & 7 == v % 8) by (bit_vector);
    } else if w == 16 {
        assert((v % 0x1_0000) & 15 == v % 16) by (bit_vector);
    } else if w == 32 {
        assert((v % 0x1_0000_0000) & 31 == v % 32) by (bit_vector);
    } else {
        assert(v & 63 == v % 64) by (bit_vector);
    }
}

/// A comparison; on signed types both sides are offset by the sign bit, which orders them as `ival` does.
fn t_cmp(a: &mut Arena, op: &BinOp, w: u8, sg: bool, Ghost(it): Ghost<IntTy>, x: usize, y: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y), w_ok(w), bits(it) == w, sg == signed(it),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, u: u64, v: u64|
            val(old(a).ns@, q, x) == u as nat % md(w) && val(old(a).ns@, q, y) == v as nat % md(w)
            ==> #[trigger] binop(*op, it, u as u128, v as u128) == #[trigger] val(final(a).ns@, q, t),
{
    let (swap, neg, eq) = match op {
        BinOp::Eq => (false, false, true),
        BinOp::Ne => (false, true, true),
        BinOp::Lt => (false, false, false),
        BinOp::Ge => (false, true, false),
        BinOp::Gt => (true, false, false),
        BinOp::Le => (true, true, false),
        _ => return None,
    };
    if sg && w == 1 { return None; }
    let ghost a0 = *a;
    let off: u64 = if sg && !eq { if w == 8 { 0x80 } else if w == 16 { 0x8000 } else if w == 32 { 0x8000_0000 } else { 0x8000_0000_0000_0000 } } else { 0 };
    let x1 = bin_c(a, Op::Xor, x, off, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let y1 = bin_c(a, Op::Xor, y, off, 8);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); }
    let c = if eq { bin(a, Op::Eq, x1, y1, 8) } else if swap { bin(a, Op::Lt, y1, x1, 8) } else { bin(a, Op::Lt, x1, y1, 8) };
    let ghost a3 = *a;
    let t = if neg { bin_c(a, Op::Eq, c, 0, 8) } else { c };
    proof {
        assert forall|q: Rho, u: u64, v: u64|
            val(a0.ns@, q, x) == u as nat % md(w) && val(a0.ns@, q, y) == v as nat % md(w)
            implies #[trigger] binop(*op, it, u as u128, v as u128) == #[trigger] val(a.ns@, q, t) by {
            reveal(binop);
            let (p, s0) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
            lemma_md(w);
            lemma_ival_md(it, w, u as u128);
            lemma_ival_md(it, w, v as u128);
            let (p1, s1) = (val(a1.ns@, q, x1), val(a2.ns@, q, y1));
            assert(val(a2.ns@, q, x1) == p1);
            assert(p1 == p ^ off && s1 == s0 ^ off);
            lemma_order(it, w, u as u128, p, off);
            lemma_order(it, w, v as u128, s0, off);
            let (i, j) = (ival(it, u as u128), ival(it, v as u128));
            let rel = if eq { i == j } else if swap { j < i } else { i < j };
            let cv = val(a3.ns@, q, c);
            assert(cv == b2u(rel));
            assert(val(a.ns@, q, t) == b2u(if neg { !rel } else { rel }));
        }
    }
    Some(t)
}

/// With `off` the sign bit of a signed type (else 0), `x ^ off` is `ival` shifted to be non-negative; with `off == 0` it
/// is `x`, which is one-to-one with `ival`.
proof fn lemma_order(it: IntTy, w: u8, a: u128, x: u64, off: u64)
    requires
        w_ok(w), bits(it) == w, x == a as int % (md(w) as int),
        off != 0 ==> signed(it) && w != 1 && off == md(w) / 2,
    ensures
        off != 0 ==> (x ^ off) == ival(it, a) + off,
        off == 0 ==> (x ^ off) == x && (!signed(it) ==> ival(it, a) == x),
        ival(it, a) == (if signed(it) && x >= pow2((w - 1) as nat) { x - md(w) } else { x as int }),
        w != 1 ==> pow2((w - 1) as nat) == md(w) / 2,
{
    lemma_md(w);
    lemma_ival_md(it, w, a);
    vstd::arithmetic::power2::lemma_pow2_unfold(w as nat);
    assert(x ^ 0 == x) by (bit_vector);
    if off != 0 {
        if w == 8 {
            assert(x < 0x100 ==> (x ^ 0x80) == (if x >= 0x80 { x - 0x80 } else { x + 0x80 })) by (bit_vector);
        } else if w == 16 {
            assert(x < 0x1_0000 ==> (x ^ 0x8000) == (if x >= 0x8000 { x - 0x8000 } else { x + 0x8000 })) by (bit_vector);
        } else if w == 32 {
            assert(x < 0x1_0000_0000 ==> (x ^ 0x8000_0000) == (if x >= 0x8000_0000 { x - 0x8000_0000 } else { x + 0x8000_0000 }))
                by (bit_vector);
        } else {
            assert((x ^ 0x8000_0000_0000_0000) == (if x >= 0x8000_0000_0000_0000 { x - 0x8000_0000_0000_0000 }
                else { x + 0x8000_0000_0000_0000 })) by (bit_vector);
        }
    }
}

/// `binop(op, it, ..)` on operands already narrowed to `it`'s width: the term of the result.
pub fn t_binop(a: &mut Arena, op: &BinOp, it: &IntTy, w: u8, x: usize, y: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y), w_ok(w), bits(*it) == w,
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, u: u64, v: u64|
            val(old(a).ns@, q, x) == u as nat % md(w) && val(old(a).ns@, q, y) == v as nat % md(w)
            ==> #[trigger] binop(*op, *it, u as u128, v as u128) == #[trigger] val(final(a).ns@, q, t),
{
    let sg = is_signed(it);
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::BitXor | BinOp::BitAnd | BinOp::BitOr => t_arith(a, op, w, Ghost(*it), x, y),
        BinOp::Shl => if w == 1 { None } else { Some(t_shift(a, true, w, Ghost(*it), x, y)) },
        BinOp::Shr => if w == 1 { None } else if sg { Some(t_sar(a, w, Ghost(*it), x, y)) } else {
            Some(t_shift(a, false, w, Ghost(*it), x, y))
        },
        BinOp::Div => crate::tv_mir_div::t_div(a, false, sg, Ghost(*it), Ghost(w), x, y),
        BinOp::Rem => crate::tv_mir_div::t_div(a, true, sg, Ghost(*it), Ghost(w), x, y),
        _ => t_cmp(a, op, w, sg, Ghost(*it), x, y),
    }
}

/// The overflow flag of a checked `+`, `-` or `*` on an unsigned type, from the narrowed operands and the narrowed
/// result `r`.
pub fn t_overflow(a: &mut Arena, op: &BinOp, it: &IntTy, w: u8, x: usize, y: usize, r: usize) -> (f: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(r), w_ok(w), bits(*it) == w, !signed(*it),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        f matches Some(t) ==> final(a).has(t) && forall|q: Rho, u: u64, v: u64|
            val(old(a).ns@, q, x) == u as nat % md(w) && val(old(a).ns@, q, y) == v as nat % md(w)
            && #[trigger] binop(*op, *it, u as u128, v as u128) == val(old(a).ns@, q, r)
            ==> #[trigger] val(final(a).ns@, q, t) == b2u(!in_w(*op, *it, w, u, v)),
{
    let ghost a0 = *a;
    let m: u64 = if w == 1 { 1 } else if w == 8 { 0xff } else if w == 16 { 0xffff } else if w == 32 { 0xffff_ffff } else { u64::MAX };
    proof { lemma_md(w); }
    assert(m == md(w) - 1);
    let t = match op {
        BinOp::Add => if w == 64 {
            let t = bin(a, Op::Lt, r, x, 8);
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == flag_val(*op, w, val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, r)) by {}
            }
            t
        } else {
            let k = konst(a, m);
            let ghost a1 = *a;
            proof { lemma_ext(a0, a1); }
            let s = bin(a, Op::Add, x, y, 8);
            let ghost a2 = *a;
            proof { lemma_ext(a1, a2); }
            let t = bin(a, Op::Lt, k, s, 8);
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == flag_val(*op, w, val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, r)) by {
                    let (p, s0) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
                    assert(val(a1.ns@, q, x) == p && val(a1.ns@, q, y) == s0 && val(a1.ns@, q, k) == m);
                    assert(val(a2.ns@, q, k) == m && val(a2.ns@, q, s) == wrap(p + s0));
                }
            }
            t
        },
        BinOp::Sub => {
            let t = bin(a, Op::Lt, x, y, 8);
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == flag_val(*op, w, val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, r)) by {}
            }
            t
        },
        BinOp::Mul => if w == 64 {
            return Some(crate::tv_mir_wide::t_mul_over(a, Ghost(*it), x, y));
        } else {
            let k = konst(a, m);
            let ghost a1 = *a;
            proof { lemma_ext(a0, a1); }
            let s = bin(a, Op::Mul, x, y, 8);
            let ghost a2 = *a;
            proof { lemma_ext(a1, a2); }
            let t = bin(a, Op::Lt, k, s, 8);
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == flag_val(*op, w, val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, r)) by {
                    let (p, s0) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
                    assert(val(a1.ns@, q, x) == p && val(a1.ns@, q, y) == s0 && val(a1.ns@, q, k) == m);
                    assert(val(a2.ns@, q, k) == m && val(a2.ns@, q, s) == wrap(p * s0));
                }
            }
            t
        },
        _ => return None,
    };
    proof {
        assert forall|q: Rho, u: u64, v: u64|
            val(a0.ns@, q, x) == u as nat % md(w) && val(a0.ns@, q, y) == v as nat % md(w)
            && #[trigger] binop(*op, *it, u as u128, v as u128) == val(a0.ns@, q, r)
            implies #[trigger] val(a.ns@, q, t) == b2u(!in_w(*op, *it, w, u, v)) by {
            let (p, s0, rv) = (val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, r));
            lemma_flag(*op, *it, w, u, v, p, s0, rv);
            assert(val(a.ns@, q, t) == flag_val(*op, w, p, s0, rv));
        }
    }
    Some(t)
}

/// What the flag term computes from the narrowed operands `p`, `s` and the narrowed result `r`.
pub open spec fn flag_val(op: BinOp, w: u8, p: u64, s: u64, r: u64) -> u64 {
    let m = (md(w) - 1) as u64;
    if op is Add { if w == 64 { b2u(r < p) } else { b2u(m < wrap(p + s)) } }
    else if op is Sub { b2u(p < s) }
    else { b2u(m < wrap(p * s)) }
}

/// The exact result of `+`, `-` or `*` fits `it`, of width `w`.
pub open spec fn in_w(op: BinOp, it: IntTy, w: u8, u: u64, v: u64) -> bool {
    let (i, j) = (ival(it, u as u128), ival(it, v as u128));
    let e: int = if op is Add { i + j } else if op is Sub { i - j } else { i * j };
    0 <= e < pow2(w as nat)
}

proof fn lemma_flag(op: BinOp, it: IntTy, w: u8, u: u64, v: u64, p: u64, s: u64, r: u64)
    requires
        w_ok(w), bits(it) == w, !signed(it), op is Add || op is Sub || op is Mul, op is Mul ==> w != 64,
        p == u as nat % md(w), s == v as nat % md(w), binop(op, it, u as u128, v as u128) == r,
    ensures
        ({
            let e: int = if op is Add { p + s } else if op is Sub { p - s } else { p * s };
            &&& in_w(op, it, w, u, v) == (0 <= e < md(w))
            &&& r == e % (md(w) as int)
            &&& op is Mul ==> 0 <= p * s < 0x1_0000_0000_0000_0000
            &&& w != 64 && op is Add ==> wrap(p + s) == p + s
            &&& w == 64 && op is Add ==> (r < p) == (p + s >= 0x1_0000_0000_0000_0000)
            &&& op is Mul ==> wrap(p * s) == p * s
        }),
{
    reveal(binop);
    lemma_md(w);
    lemma_ival_md(it, w, u as u128);
    lemma_ival_md(it, w, v as u128);
    assert(ival(it, u as u128) == p && ival(it, v as u128) == s);
    let e: int = if op is Add { p + s } else if op is Sub { p - s } else { p * s };
    lemma_trunc(it, w, e);
    if op is Mul {
        lemma_prod(p as int, s as int, md(w) as int);
        vstd::arithmetic::div_mod::lemma_small_mod((p * s) as nat, 0x1_0000_0000_0000_0000);
    }
    if op is Add && w != 64 {
        vstd::arithmetic::div_mod::lemma_small_mod((p + s) as nat, 0x1_0000_0000_0000_0000);
    }
    if w == 64 && op is Add {
        lemma_carry(p, s, r);
    }
}

proof fn lemma_prod(p: int, s: int, m: int)
    requires 0 <= p < m, 0 <= s < m, m <= 0x1_0000_0000,
    ensures 0 <= p * s < 0x1_0000_0000_0000_0000,
{
    assert(0 <= p * s <= (m - 1) * (m - 1)) by (nonlinear_arith) requires 0 <= p <= m - 1, 0 <= s <= m - 1;
    assert((m - 1) * (m - 1) <= 0xffff_ffff * 0xffff_ffff) by (nonlinear_arith) requires 1 <= m <= 0x1_0000_0000;
}

proof fn lemma_carry(p: u64, s: u64, r: u64)
    requires r == (p + s) % 0x1_0000_0000_0000_0000,
    ensures (r < p) == (p + s >= 0x1_0000_0000_0000_0000),
{
    if p + s >= 0x1_0000_0000_0000_0000 {
        vstd::arithmetic::div_mod::lemma_mod_sub_multiples_vanish(p + s, 0x1_0000_0000_0000_0000);
    }
    vstd::arithmetic::div_mod::lemma_small_mod(if p + s >= 0x1_0000_0000_0000_0000 { (p + s - 0x1_0000_0000_0000_0000) as nat } else { (p + s) as nat },
        0x1_0000_0000_0000_0000);
}

pub open spec fn un_op(neg: bool) -> UnOp { if neg { UnOp::Neg } else { UnOp::Not } }

/// The signed overflow flag's term, from the narrowed operands and the narrowed result.
pub open spec fn sflag_val(op: BinOp, w: u8, p: u64, s: u64, r: u64) -> u64 {
    let (x, y, z) = (sext(w, p), sext(w, s), sext(w, r));
    if w == 64 {
        let neg = b2u(s64(y) < 0);
        let below = if op is Add { b2u(s64(z) < s64(x)) } else { b2u(s64(x) < s64(z)) };
        b2u(b2u(neg == below) == 0)
    } else {
        b2u(((md(w) - 1) as u64) < wrap((if op is Add { wrap(x + y) } else { wrap(x - y) }) + sbit(w)))
    }
}

/// The operands and the result of a signed operation: `i` and `j` their readings, `e` the exact result.
#[verifier::spinoff_prover]
proof fn lemma_sflag_parts(op: BinOp, it: IntTy, w: u8, u: u64, v: u64, p: u64, s: u64, r: u64, i: int, j: int, e: int)
    requires
        w_ok(w), w != 1, bits(it) == w, signed(it), op is Add || op is Sub,
        p == u as nat % md(w), s == v as nat % md(w), binop(op, it, u as u128, v as u128) == r,
        i == ival(it, u as u128), j == ival(it, v as u128), e == (if op is Add { i + j } else { i - j }),
    ensures
        sbit(w) == md(w) / 2, r == e % (md(w) as int), -sbit(w) <= i < sbit(w), -sbit(w) <= j < sbit(w), sext(w, p) == wrap(i), sext(w, s) == wrap(j),
{
    reveal(binop);
    lemma_md(w);
    lemma_ival_md(it, w, u as u128);
    lemma_ival_md(it, w, v as u128);
    lemma_order(it, w, u as u128, p, sbit(w));
    lemma_order(it, w, v as u128, s, sbit(w));
    lemma_trunc(it, w, e);
}

/// Below 64 bits: the exact result plus the sign bit is above the width's mask.
#[verifier::spinoff_prover]
proof fn lemma_sflag_narrow(op: BinOp, w: u8, i: int, j: int, e: int, t: u64)
    requires
        w == 8 || w == 16 || w == 32, op is Add || op is Sub, -sbit(w) <= i < sbit(w), -sbit(w) <= j < sbit(w),
        e == (if op is Add { i + j } else { i - j }), t == (if op is Add { wrap(wrap(i) + wrap(j)) } else { wrap(wrap(i) - wrap(j)) }),
    ensures (((md(w) - 1) as u64) < wrap(t + sbit(w))) == !(-(md(w) / 2) <= e < md(w) / 2),
{
    let h = sbit(w) as int;
    lemma_wrap_sum(op, i, j);
    assert(t == wrap(e));
    assert(wrap(t + sbit(w)) == wrap(e + h)) by { lemma_wrap_sum(BinOp::Add, e, h); lemma_small(h); }
    lemma_small(e + h);
}

/// At 64 bits: the wrapped result's signed value is on the wrong side of the first operand's.
#[verifier::spinoff_prover]
proof fn lemma_sflag_64(e: int, r: u64)
    requires r == e % 0x1_0000_0000_0000_0000, -0x1_0000_0000_0000_0000 <= e < 0x1_0000_0000_0000_0000,
    ensures
        s64(r) == if e >= 0x8000_0000_0000_0000 { e - 0x1_0000_0000_0000_0000 } else if e < -0x8000_0000_0000_0000 { e + 0x1_0000_0000_0000_0000 } else { e },
{
    let m = 0x1_0000_0000_0000_0000int;
    let h = 0x8000_0000_0000_0000int;
    let c: int = if e >= h { e - m } else if e < -h { e + m } else { e };
    lemma_mod_shift(e, c, m);
    lemma_small(c);
}

#[verifier::spinoff_prover]
pub proof fn lemma_sflag(op: BinOp, it: IntTy, w: u8, u: u64, v: u64, p: u64, s: u64, r: u64)
    requires
        w_ok(w), w != 1, bits(it) == w, signed(it), op is Add || op is Sub,
        p == u as nat % md(w), s == v as nat % md(w), binop(op, it, u as u128, v as u128) == r,
    ensures sflag_val(op, w, p, s, r) == b2u(!({
        let (i, j) = (ival(it, u as u128), ival(it, v as u128));
        let e: int = if op is Add { i + j } else { i - j };
        -(md(w) / 2) <= e < md(w) / 2
    })),
{
    hide(ival);
    hide(sext);
    hide(wrap);
    let (i, j) = (ival(it, u as u128), ival(it, v as u128));
    let e: int = if op is Add { i + j } else { i - j };
    lemma_sflag_parts(op, it, w, u, v, p, s, r, i, j, e);
    if w != 64 {
        let t: u64 = if op is Add { wrap(wrap(i) + wrap(j)) } else { wrap(wrap(i) - wrap(j)) };
        lemma_sflag_narrow(op, w, i, j, e, t);
    } else {
        lemma_order_bits(r);
        lemma_sflag_64(e, r);
        lemma_pattern(i);
        lemma_pattern(j);
    }
}

/// `wrap` of a value within one modulus of zero.
proof fn lemma_small(x: int)
    requires -0x1_0000_0000_0000_0000 <= x < 0x1_0000_0000_0000_0000,
    ensures
        x >= 0 ==> wrap(x) == x,
        x < 0 ==> wrap(x) == x + 0x1_0000_0000_0000_0000,
        -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000 ==> s64(wrap(x)) == x,
{
    if x >= 0 {
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000);
    } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(x, 0x1_0000_0000_0000_0000);
        vstd::arithmetic::div_mod::lemma_small_mod((x + 0x1_0000_0000_0000_0000) as nat, 0x1_0000_0000_0000_0000);
    }
}

proof fn lemma_pattern(x: int)
    requires -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000,
    ensures s64(wrap(x)) == x,
{
    lemma_small(x);
}

proof fn lemma_wrap_sum(op: BinOp, i: int, j: int)
    ensures
        wrap(if op is Add { wrap(i) + wrap(j) } else { wrap(i) - wrap(j) }) == wrap(if op is Add { i + j } else { i - j }),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_add_mod_noop(i, j, m);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(i, j, m);
}

proof fn lemma_mod_shift(e: int, c: int, m: int)
    requires m == 0x1_0000_0000_0000_0000, c == e || c == e - m || c == e + m,
    ensures wrap(c) == e % m,
{
    if c == e - m {
        vstd::arithmetic::div_mod::lemma_mod_sub_multiples_vanish(e, m);
    } else if c == e + m {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(e, m);
    }
}

/// At 64 bits sign extension is the identity.
proof fn lemma_order_bits(r: u64)
    ensures sext(64, r) == r,
{
    assert((r ^ 0x8000_0000_0000_0000) == (if r >= 0x8000_0000_0000_0000 { r - 0x8000_0000_0000_0000 }
        else { r + 0x8000_0000_0000_0000 })) by (bit_vector);
    lemma_small((r ^ 0x8000_0000_0000_0000) - 0x8000_0000_0000_0000);
    let y = (r ^ 0x8000_0000_0000_0000) - 0x8000_0000_0000_0000;
    if y < 0 {
        assert(y + 0x1_0000_0000_0000_0000 == r);
    }
}

/// The overflow flag of a checked `+` or `-` on a signed type.
pub fn t_soverflow(a: &mut Arena, op: &BinOp, it: &IntTy, w: u8, x: usize, y: usize, r: usize) -> (f: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(r), w_ok(w), bits(*it) == w, signed(*it),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        f matches Some(t) ==> final(a).has(t) && forall|q: Rho|
            #[trigger] val(final(a).ns@, q, t) == sflag_val(*op, w, val(old(a).ns@, q, x), val(old(a).ns@, q, y), val(old(a).ns@, q, r)),
        f is Some ==> (op is Add || op is Sub) && w != 1,
{
    let add = match op { BinOp::Add => true, BinOp::Sub => false, _ => return None };
    if w == 1 { return None; }
    let ghost a0 = *a;
    let sx = t_sext(a, w, x);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let sy = t_sext(a, w, y);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); }
    if w == 64 {
        let sr = t_sext(a, w, r);
        let ghost a3 = *a;
        proof { lemma_ext(a2, a3); }
        let z = konst(a, 0);
        let ghost a4 = *a;
        proof { lemma_ext(a3, a4); }
        let neg = bin(a, Op::Slt, sy, z, 8);
        let ghost a5 = *a;
        proof { lemma_ext(a4, a5); }
        let below = if add { bin(a, Op::Slt, sr, sx, 8) } else { bin(a, Op::Slt, sx, sr, 8) };
        let ghost a6 = *a;
        proof { lemma_ext(a5, a6); }
        let same = bin(a, Op::Eq, neg, below, 8);
        let ghost a7 = *a;
        let t = bin_c(a, Op::Eq, same, 0, 8);
        proof {
            assert forall|q: Rho| #[trigger] val(a.ns@, q, t)
                == sflag_val(*op, w, val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, r)) by {
                let (p, s0, rv) = (val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, r));
                assert(val(a1.ns@, q, y) == s0 && val(a2.ns@, q, r) == rv);
                assert(val(a3.ns@, q, sr) == sext(w, rv));
                assert(val(a3.ns@, q, sx) == sext(w, p) && val(a3.ns@, q, sy) == sext(w, s0));
                assert(val(a4.ns@, q, z) == 0 && val(a4.ns@, q, sy) == sext(w, s0));
                assert(val(a5.ns@, q, neg) == b2u(s64(sext(w, s0)) < 0));
                assert(val(a5.ns@, q, sr) == sext(w, rv) && val(a5.ns@, q, sx) == sext(w, p));
                assert(val(a6.ns@, q, neg) == val(a5.ns@, q, neg));
                assert(val(a7.ns@, q, same) == b2u(val(a6.ns@, q, neg) == val(a6.ns@, q, below)));
            }
        }
        Some(t)
    } else {
        let s = if add { bin(a, Op::Add, sx, sy, 8) } else { bin(a, Op::Sub, sx, sy, 8) };
        let ghost a3 = *a;
        proof { lemma_ext(a2, a3); }
        let b = bin_c(a, Op::Add, s, x_sbit(w), 8);
        let ghost a4 = *a;
        proof { lemma_ext(a3, a4); }
        let m: u64 = if w == 8 { 0xff } else if w == 16 { 0xffff } else { 0xffff_ffff };
        let k = konst(a, m);
        let ghost a5 = *a;
        proof { lemma_ext(a4, a5); }
        let t = bin(a, Op::Lt, k, b, 8);
        proof {
            assert forall|q: Rho| #[trigger] val(a.ns@, q, t)
                == sflag_val(*op, w, val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, r)) by {
                let (p, s0) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
                assert(val(a1.ns@, q, y) == s0);
                assert(val(a2.ns@, q, sx) == sext(w, p) && val(a2.ns@, q, sy) == sext(w, s0));
                assert(val(a3.ns@, q, s) == if add { wrap(sext(w, p) + sext(w, s0)) } else { wrap(sext(w, p) - sext(w, s0)) });
                assert(val(a4.ns@, q, b) == wrap(val(a3.ns@, q, s) + sbit(w)));
                assert(val(a5.ns@, q, k) == m && val(a5.ns@, q, b) == val(a4.ns@, q, b));
            }
        }
        Some(t)
    }
}

/// `!` or, on signed types, wrapping `-`, of the narrowed operand.
pub fn t_unop(a: &mut Arena, neg: bool, it: &IntTy, w: u8, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), w_ok(w), bits(*it) == w,
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho, u: u64| val(old(a).ns@, q, x) == u as nat % md(w)
            ==> #[trigger] unop(un_op(neg), *it, u as u128) == #[trigger] val(final(a).ns@, q, r),
{
    let ghost a0 = *a;
    if neg {
        let z = konst(a, 0);
        let ghost a1 = *a;
        proof { lemma_ext(a0, a1); }
        let s = bin(a, Op::Sub, z, x, 8);
        let ghost a2 = *a;
        let r = tr(a, w, s);
        proof {
            assert forall|q: Rho, u: u64| val(a0.ns@, q, x) == u as nat % md(w)
                implies #[trigger] unop(UnOp::Neg, *it, u as u128) == #[trigger] val(a.ns@, q, r) by {
                reveal(unop);
                let p = val(a0.ns@, q, x);
                let m = md(w) as int;
                lemma_md(w);
                lemma_ival_md(*it, w, u as u128);
                assert(val(a1.ns@, q, x) == p);
                assert(val(a2.ns@, q, s) == wrap(0 - p));
                lemma_wrap_md(0 - p, w);
                let i = ival(*it, u as u128);
                vstd::arithmetic::div_mod::lemma_mod_twice(u as int, m);
                vstd::arithmetic::div_mod::lemma_sub_mod_noop(0, i, m);
                vstd::arithmetic::div_mod::lemma_sub_mod_noop(0, p as int, m);
                lemma_trunc(*it, w, -i);
            }
        }
        r
    } else {
        let mk: u64 = if w == 1 { 1 } else if w == 8 { 0xff } else if w == 16 { 0xffff } else if w == 32 { 0xffff_ffff } else { u64::MAX };
        let r = bin_c(a, Op::Xor, x, mk, 8);
        proof {
            assert forall|q: Rho, u: u64| val(a0.ns@, q, x) == u as nat % md(w)
                implies #[trigger] unop(UnOp::Not, *it, u as u128) == #[trigger] val(a.ns@, q, r) by {
                reveal(unop);
                let p = val(a0.ns@, q, x);
                let m = md(w) as int;
                lemma_md(w);
                lemma_ival_md(*it, w, u as u128);
                if w == 1 {
                    assert(p < 2 ==> p ^ 1 == 1 - p) by (bit_vector);
                } else if w == 8 {
                    assert(p < 0x100 ==> p ^ 0xff == 0xff - p) by (bit_vector);
                } else if w == 16 {
                    assert(p < 0x1_0000 ==> p ^ 0xffff == 0xffff - p) by (bit_vector);
                } else if w == 32 {
                    assert(p < 0x1_0000_0000 ==> p ^ 0xffff_ffff == 0xffff_ffff - p) by (bit_vector);
                } else {
                    assert(p ^ 0xffff_ffff_ffff_ffff == 0xffff_ffff_ffff_ffff - p) by (bit_vector);
                }
                lemma_trunc(*it, w, m - 1 - p);
                vstd::arithmetic::div_mod::lemma_small_mod((m - 1 - p) as nat, md(w));
            }
        }
        r
    }
}

/// `x as t`: the narrowed operand `x` of type `f` (width `wf`), sign-extended when `f` is signed, narrowed to `wt`.
pub fn t_cast(a: &mut Arena, f: &IntTy, wf: u8, t: &IntTy, wt: u8, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), w_ok(wf), bits(*f) == wf, w_ok(wt), bits(*t) == wt,
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho, u: u64| val(old(a).ns@, q, x) == u as nat % md(wf)
            ==> #[trigger] cast(*f, *t, u as u128) == #[trigger] val(final(a).ns@, q, r),
{
    let ghost a0 = *a;
    let off: u64 = if is_signed(f) && wt > wf {
        if wf == 1 { 1 } else if wf == 8 { 0x80 } else if wf == 16 { 0x8000 } else if wf == 32 { 0x8000_0000 } else { 0 }
    } else { 0 };
    let y = bin_c(a, Op::Xor, x, off, 8);
    let ghost a1 = *a;
    let z = bin_c(a, Op::Sub, y, off, 8);
    let ghost a2 = *a;
    let r = tr(a, wt, z);
    proof {
        assert forall|q: Rho, u: u64| val(a0.ns@, q, x) == u as nat % md(wf)
            implies #[trigger] cast(*f, *t, u as u128) == #[trigger] val(a.ns@, q, r) by {
            reveal(cast);
            let p = val(a0.ns@, q, x);
            lemma_md(wf);
            lemma_md(wt);
            lemma_ival_md(*f, wf, u as u128);
            let i = ival(*f, u as u128);
            assert(val(a1.ns@, q, y) == p ^ off);
            assert(val(a2.ns@, q, z) == wrap((p ^ off) - off));
            assert(p ^ 0 == p) by (bit_vector);
            if off != 0 {
                lemma_order(*f, wf, u as u128, p, off);
                assert((p ^ off) - off == i);
            } else if signed(*f) && wt > wf {
                // no sign bit: `f` is a signed `bool`-width or 64-bit type, which has nothing wider
                assert(false);
            }
            lemma_wrap_md((p ^ off) - off, wt);
            lemma_trunc(*t, wt, i);
            if off == 0 {
                lemma_narrow(*f, wf, wt, u as u128, p);
            }
        }
    }
    r
}

/// Narrowing forgets the sign extension.
proof fn lemma_narrow(f: IntTy, wf: u8, wt: u8, a: u128, p: u64)
    requires w_ok(wf), w_ok(wt), bits(f) == wf, p == a as int % (md(wf) as int), !signed(f) || wt <= wf,
    ensures ival(f, a) % (md(wt) as int) == p as int % (md(wt) as int),
{
    lemma_ival_md(f, wf, a);
    if signed(f) && ival(f, a) != p {
        let mt = md(wt) as int;
        lemma_md(wf);
        lemma_md(wt);
        let k = lemma_div_md(wf, wt);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-k, p as int, mt);
        assert(mt * -k == -(mt * k)) by (nonlinear_arith);
    }
}

/// A wider modulus is a multiple of a narrower one.
pub proof fn lemma_div_md(wf: u8, wt: u8) -> (k: int)
    requires w_ok(wf), w_ok(wt), wt <= wf,
    ensures md(wt) * k == md(wf),
{
    md(wf) as int / md(wt) as int
}

} // verus!
