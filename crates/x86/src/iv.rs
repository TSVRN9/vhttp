//! **Intervals of 64-bit words**: what an operation makes of two intervals (`up`), and what its result says of its operands (`down`). `ef_iv` carries them along the terms of a path to see that
//! no valuation meets its facts, such as those of two ways to compute the variant of one enum. An interval that is too wide loses a refusal, never a proof.
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The words from `lo` to `hi`; none if `lo > hi`.
#[derive(Clone, Copy)]
pub struct Iv { pub lo: u64, pub hi: u64 }

pub open spec fn isin(i: Iv, v: u64) -> bool { i.lo <= v && v <= i.hi }

pub fn top() -> (r: Iv)
    ensures forall|v: u64| #[trigger] isin(r, v),
{
    Iv { lo: 0, hi: u64::MAX }
}

pub fn pt(v: u64) -> (r: Iv)
    ensures r == (Iv { lo: v, hi: v }),
{
    Iv { lo: v, hi: v }
}

pub fn is_pt(a: Iv, v: u64) -> (r: bool)
    ensures r == (a.lo == v && a.hi == v),
{
    a.lo == v && a.hi == v
}

pub fn meet(a: Iv, b: Iv) -> (r: Iv)
    ensures forall|v: u64| #[trigger] isin(r, v) == (isin(a, v) && isin(b, v)),
{
    Iv { lo: if a.lo < b.lo { b.lo } else { a.lo }, hi: if a.hi < b.hi { a.hi } else { b.hi } }
}

proof fn lemma_wrap(x: u64, y: u64)
    ensures
        wrap(x + y) == if x + y <= u64::MAX { x + y } else { x + y - 0x1_0000_0000_0000_0000 },
        wrap(x - y) == if x >= y { x - y } else { x - y + 0x1_0000_0000_0000_0000 },
{
}

/// The words of `a` that `c` more takes into `r`.
fn clip(a: Iv, r: Iv, c: u64) -> (o: Iv)
    ensures forall|x: u64| isin(a, x) && isin(r, #[trigger] wrap(x + c)) ==> isin(o, x),
{
    proof { assert forall|x: u64| true implies #[trigger] wrap(x + c) == if x + c <= u64::MAX { x + c } else { x + c - 0x1_0000_0000_0000_0000 } by { lemma_wrap(x, c); } }
    if r.lo > r.hi { return a; }
    let (l, h) = (r.lo.wrapping_sub(c), r.hi.wrapping_sub(c));
    if l <= h { return meet(a, Iv { lo: l, hi: h }); }
    // from `l` on, or up to `h`
    Iv { lo: if a.lo > h && a.lo < l { l } else { a.lo }, hi: if a.hi < l && a.hi > h { h } else { a.hi } }
}

fn add_up(a: Iv, b: Iv) -> (r: Iv)
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) ==> isin(r, #[trigger] wrap(x + y)),
{
    proof { assert forall|x: u64, y: u64| true implies #[trigger] wrap(x + y) == if x + y <= u64::MAX { x + y } else { x + y - 0x1_0000_0000_0000_0000 } by { lemma_wrap(x, y); } }
    if a.hi <= u64::MAX - b.hi { if a.lo <= u64::MAX - b.lo { Iv { lo: a.lo + b.lo, hi: a.hi + b.hi } } else { top() } }
    else if a.lo > u64::MAX - b.lo { Iv { lo: a.lo.wrapping_add(b.lo), hi: a.hi.wrapping_add(b.hi) } }
    else { top() }
}

fn sub_up(a: Iv, b: Iv) -> (r: Iv)
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) ==> isin(r, #[trigger] wrap(x - y)),
{
    proof { assert forall|x: u64, y: u64| true implies #[trigger] wrap(x - y) == if x >= y { x - y } else { x - y + 0x1_0000_0000_0000_0000 } by { lemma_wrap(x, y); } }
    if a.lo >= b.hi || a.hi < b.lo { Iv { lo: a.lo.wrapping_sub(b.hi), hi: a.hi.wrapping_sub(b.lo) } } else { top() }
}

fn mul_up(a: Iv, b: Iv) -> (r: Iv)
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) ==> isin(r, #[trigger] wrap(x * y)),
{
    if a.lo > a.hi || b.lo > b.hi { return top(); }
    match a.hi.checked_mul(b.hi) {
        Some(h) => {
            proof {
                assert(a.lo * b.lo <= a.hi * b.hi) by (nonlinear_arith) requires 0 <= a.lo <= a.hi, 0 <= b.lo <= b.hi;
                assert(0 <= a.lo * b.lo) by (nonlinear_arith) requires 0 <= a.lo, 0 <= b.lo;
                assert forall|x: u64, y: u64| isin(a, x) && isin(b, y) implies a.lo * b.lo <= #[trigger] wrap(x * y) <= a.hi * b.hi by {
                    assert(a.lo * b.lo <= x * y <= a.hi * b.hi) by (nonlinear_arith) requires 0 <= a.lo <= x <= a.hi, 0 <= b.lo <= y <= b.hi;
                    vstd::arithmetic::div_mod::lemma_small_mod((x * y) as nat, 0x1_0000_0000_0000_0000);
                }
            }
            Iv { lo: a.lo * b.lo, hi: h }
        },
        None => top(),
    }
}

pub proof fn lemma_neg(x: u64)
    ensures sub(0, x) == wrap(0 - x),
{
    lemma_wrap(0, x);
    assert(x != 0 ==> sub(0, x) == add(sub(0xffff_ffff_ffff_ffff, x), 1)) by (bit_vector);
}

proof fn lemma_and(x: u64, y: u64)
    ensures
        x & y <= x, x & y <= y, y == 0xffff_ffff_ffff_ffff ==> x & y == x, x == 0xffff_ffff_ffff_ffff ==> x & y == y,
        x < (y & crate::state::wrap(0 - y)) ==> x & y == 0, y < (x & crate::state::wrap(0 - x)) ==> x & y == 0,
        y <= x && y != 0 && x - y <= y - 1 && y & ((y - 1) as u64) == 0 ==> x & y == y,
{
    assert(x & y <= x && x & y <= y && (y == 0xffff_ffff_ffff_ffff ==> x & y == x) && (x == 0xffff_ffff_ffff_ffff ==> x & y == y)) by (bit_vector);
    lemma_neg(x);
    lemma_neg(y);
    assert(x < (y & sub(0, y)) ==> x & y == 0) by (bit_vector);
    assert(y < (x & sub(0, x)) ==> x & y == 0) by (bit_vector);
    assert(y <= x && y != 0 && sub(x, y) <= sub(y, 1) && y & sub(y, 1) == 0 ==> x & y == y) by (bit_vector);
}

fn and_up(a: Iv, b: Iv) -> (r: Iv)
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) ==> isin(r, #[trigger] (x & y)),
{
    let r = if is_pt(a, u64::MAX) { b }
        else if is_pt(b, u64::MAX) { a }
        else if a.lo == a.hi && b.hi < (a.lo & 0u64.wrapping_sub(a.lo)) { pt(0) }
        else if b.lo == b.hi && a.hi < (b.lo & 0u64.wrapping_sub(b.lo)) { pt(0) }
        // a bit that all of them have
        else if b.lo == b.hi && b.lo != 0 && b.lo & (b.lo - 1) == 0 && a.lo >= b.lo && a.hi >= b.lo && a.hi - b.lo <= b.lo - 1 { b }
        else { Iv { lo: 0, hi: if a.hi < b.hi { a.hi } else { b.hi } } };
    proof { assert forall|x: u64, y: u64| isin(a, x) && isin(b, y) implies isin(r, #[trigger] (x & y)) by { lemma_and(x, y); } }
    r
}

fn or_up(a: Iv, b: Iv) -> (r: Iv)
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) ==> isin(r, #[trigger] (x | y)),
{
    proof {
        assert(forall|x: u64, y: u64| #[trigger] (x | y) >= x && x | y >= y) by (bit_vector);
        assert(forall|x: u64| #[trigger] (x | 0u64) == x) by (bit_vector);
        assert(forall|x: u64| #[trigger] (0u64 | x) == x) by (bit_vector);
    }
    if is_pt(a, 0) { return b; }
    if is_pt(b, 0) { return a; }
    Iv { lo: if a.lo < b.lo { b.lo } else { a.lo }, hi: crate::tv_canon::cover(a.hi, b.hi) }
}

proof fn lemma_flip(x: u64)
    ensures x ^ 0x8000_0000_0000_0000 == wrap(x + 0x8000_0000_0000_0000), 0x8000_0000_0000_0000 ^ x == wrap(x + 0x8000_0000_0000_0000),
{
    assert(x ^ 0x8000_0000_0000_0000 == (if x < 0x8000_0000_0000_0000 { add(x, 0x8000_0000_0000_0000) } else { sub(x, 0x8000_0000_0000_0000) })) by (bit_vector);
    assert(0x8000_0000_0000_0000 ^ x == x ^ 0x8000_0000_0000_0000) by (bit_vector);
    lemma_wrap(x, 0x8000_0000_0000_0000);
}

fn xor_up(a: Iv, b: Iv) -> (r: Iv)
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) ==> isin(r, #[trigger] (x ^ y)),
{
    proof {
        assert(forall|x: u64| #[trigger] (x ^ 0u64) == x) by (bit_vector);
        assert(forall|x: u64| #[trigger] (0u64 ^ x) == x) by (bit_vector);
        assert forall|x: u64| true implies #[trigger] (x ^ 0x8000_0000_0000_0000) == wrap(x + 0x8000_0000_0000_0000) by { lemma_flip(x); }
        assert forall|x: u64| true implies #[trigger] (0x8000_0000_0000_0000 ^ x) == wrap(x + 0x8000_0000_0000_0000) by { lemma_flip(x); }
    }
    if is_pt(a, 0) { return b; }
    if is_pt(b, 0) { return a; }
    if is_pt(a, 0x8000_0000_0000_0000) { return add_up(b, a); }
    if is_pt(b, 0x8000_0000_0000_0000) { return add_up(a, b); }
    Iv { lo: 0, hi: crate::tv_canon::cover(a.hi, b.hi) }
}

fn div_up(a: Iv, c: u64) -> (r: Iv)
    requires c > 0,
    ensures forall|x: u64| isin(a, x) ==> isin(r, #[trigger] ((x as nat / c as nat) as u64)),
{
    proof {
        assert forall|x: u64| isin(a, x) implies a.lo as int / c as int <= #[trigger] ((x as nat / c as nat) as u64) <= a.hi as int / c as int by {
            vstd::arithmetic::div_mod::lemma_div_is_ordered(a.lo as int, x as int, c as int);
            vstd::arithmetic::div_mod::lemma_div_is_ordered(x as int, a.hi as int, c as int);
            vstd::arithmetic::div_mod::lemma_div_decreases(1, 2);
            assert(0 <= x as int / c as int <= x) by (nonlinear_arith) requires x >= 0, c > 0;
        }
    }
    Iv { lo: a.lo / c, hi: a.hi / c }
}

/// The high word of a product.
fn high_up(a: Iv, b: Iv) -> (r: Iv)
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) ==> isin(r, #[trigger] op_val(Op::Mulh, x, y)),
{
    proof { assert(a.hi as int * b.hi as int <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires 0 <= a.hi <= 0xffff_ffff_ffff_ffff, 0 <= b.hi <= 0xffff_ffff_ffff_ffff; }
    let h = (a.hi as u128 * b.hi as u128) / 0x1_0000_0000_0000_0000;
    proof {
        assert forall|x: u64, y: u64| isin(a, x) && isin(b, y) implies #[trigger] op_val(Op::Mulh, x, y) <= h by {
            assert(0 <= x * y <= a.hi * b.hi) by (nonlinear_arith) requires 0 <= x <= a.hi, 0 <= y <= b.hi;
        }
    }
    Iv { lo: 0, hi: h as u64 }
}

/// `x`, where the high word of `x * y` is at most `h`, `y` being at least `c`.
fn unhigh(h: u64, a: Iv, c: u64) -> (o: Iv)
    ensures forall|x: u64, y: u64| isin(a, x) && y >= c && #[trigger] op_val(Op::Mulh, x, y) <= h ==> isin(o, x),
{
    if c == 0 || h == u64::MAX { return a; }
    let m: u128 = (h as u128 + 1) * 0x1_0000_0000_0000_0000 - 1;
    let k = m / c as u128;
    proof {
        assert forall|x: u64, y: u64| y >= c && #[trigger] op_val(Op::Mulh, x, y) <= h implies x <= k by {
            assert(0 <= x * c <= x * y <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires 0 <= x <= 0xffff_ffff_ffff_ffff, 0 <= c <= y <= 0xffff_ffff_ffff_ffff;
            assert(x * y <= m);
            vstd::arithmetic::div_mod::lemma_div_is_ordered(x * c, m as int, c as int);
            vstd::arithmetic::div_mod::lemma_div_by_multiple(x as int, c as int);
        }
    }
    meet(a, Iv { lo: 0, hi: if k > u64::MAX as u128 { u64::MAX } else { k as u64 } })
}

fn high_down(r: Iv, a: Iv, b: Iv) -> (o: (Iv, Iv))
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] op_val(Op::Mulh, x, y)) ==> isin(o.0, x) && isin(o.1, y),
{
    let o = (unhigh(r.hi, a, b.lo), unhigh(r.hi, b, a.lo));
    proof {
        assert forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] op_val(Op::Mulh, x, y)) implies isin(o.0, x) && isin(o.1, y) by {
            assert(x * y == y * x) by (nonlinear_arith);
            assert(op_val(Op::Mulh, y, x) == op_val(Op::Mulh, x, y));
        }
    }
    o
}

fn bit() -> (r: Iv)
    ensures r == (Iv { lo: 0, hi: 1 }),
{
    Iv { lo: 0, hi: 1 }
}

/// A shift to the right by any count.
fn shr_up(a: Iv) -> (r: Iv)
    ensures forall|x: u64, y: u64| isin(a, x) ==> isin(r, #[trigger] op_val(Op::Shr, x, y)),
{
    proof {
        assert forall|x: u64, y: u64| isin(a, x) implies #[trigger] op_val(Op::Shr, x, y) <= a.hi by {
            let p = vstd::arithmetic::power2::pow2((y % 64) as nat);
            vstd::arithmetic::power2::lemma_pow2_pos((y % 64) as nat);
            assert(0 <= x as nat / p <= x) by (nonlinear_arith) requires p > 0;
        }
    }
    Iv { lo: 0, hi: a.hi }
}

/// A shift by one of several counts below 64.
fn shl_up(a: Iv, b: Iv) -> (r: Iv)
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) ==> isin(r, #[trigger] op_val(Op::Shl, x, y)),
{
    if b.hi >= 64 || b.lo > b.hi { return top(); }
    let p = Iv { lo: crate::tv_bits::pow2_x(b.lo), hi: crate::tv_bits::pow2_x(b.hi) };
    let r = mul_up(a, p);
    proof {
        assert forall|x: u64, y: u64| isin(a, x) && isin(b, y) implies isin(r, #[trigger] op_val(Op::Shl, x, y)) by {
            crate::tv_bits::lemma_pow2_u64(y as nat);
            if b.lo < y { vstd::arithmetic::power2::lemma_pow2_strictly_increases(b.lo as nat, y as nat); }
            if y < b.hi { vstd::arithmetic::power2::lemma_pow2_strictly_increases(y as nat, b.hi as nat); }
            let z = vstd::arithmetic::power2::pow2(y as nat) as u64;
            assert(isin(p, z));
            assert(op_val(Op::Shl, x, y) == wrap(x * z));
        }
    }
    r
}

/// **The results of the operation.**
pub fn up(op: Op, a: Iv, b: Iv) -> (r: Iv)
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) ==> isin(r, #[trigger] op_val(op, x, y)),
{
    if a.lo == a.hi && b.lo == b.hi { return pt(op_x(op, a.lo, b.lo)); }
    match op {
        Op::Add => add_up(a, b),
        Op::Sub => sub_up(a, b),
        Op::Mul => mul_up(a, b),
        Op::Mulh => high_up(a, b),
        Op::Div => if b.lo == b.hi && b.lo > 0 { div_up(a, b.lo) } else { top() },
        Op::And => and_up(a, b),
        Op::Or => or_up(a, b),
        Op::Xor => xor_up(a, b),
        Op::Shl => if b.lo == b.hi { mul_up(a, pt(crate::tv_bits::pow2_x(b.lo % 64))) } else { shl_up(a, b) },
        Op::Shr => if b.lo == b.hi { let p = crate::tv_bits::pow2_x(b.lo % 64); div_up(a, p) } else { shr_up(a) },
        Op::Lt => if a.hi < b.lo { pt(1) } else if a.lo >= b.hi { pt(0) } else { bit() },
        Op::Slt => bit(),
        Op::Eq => if a.hi < b.lo || b.hi < a.lo { pt(0) } else { bit() },
    }
}

/// `x != c`.
fn trim(a: Iv, c: u64) -> (r: Iv)
    ensures forall|x: u64| isin(a, x) && x != c ==> #[trigger] isin(r, x),
{
    if a.lo > a.hi { a }
    else if a.lo == c { if a.hi == c { Iv { lo: 1, hi: 0 } } else { Iv { lo: c + 1, hi: a.hi } } }
    else if a.hi == c { Iv { lo: a.lo, hi: c - 1 } }
    else { a }
}

fn lt_down(r: Iv, a: Iv, b: Iv) -> (o: (Iv, Iv))
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] op_val(Op::Lt, x, y)) ==> isin(o.0, x) && isin(o.1, y),
{
    if r.lo >= 1 {
        if b.hi == 0 || a.lo == u64::MAX { return (Iv { lo: 1, hi: 0 }, b); }
        (meet(a, Iv { lo: 0, hi: b.hi - 1 }), meet(b, Iv { lo: a.lo + 1, hi: u64::MAX }))
    } else if r.hi == 0 { (meet(a, Iv { lo: b.lo, hi: u64::MAX }), meet(b, Iv { lo: 0, hi: a.hi })) }
    else { (a, b) }
}

fn eq_down(r: Iv, a: Iv, b: Iv) -> (o: (Iv, Iv))
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] op_val(Op::Eq, x, y)) ==> isin(o.0, x) && isin(o.1, y),
{
    if r.lo >= 1 { let m = meet(a, b); (m, m) }
    else if r.hi == 0 { (if b.lo == b.hi { trim(a, b.lo) } else { a }, if a.lo == a.hi { trim(b, a.lo) } else { b }) }
    else { (a, b) }
}

proof fn lemma_unadd(x: u64, y: u64)
    ensures wrap(wrap(x + y) - y) == x, wrap(wrap(x + y) - x) == y, wrap(x + y) == wrap(y + x),
{
    lemma_wrap(x, y);
    lemma_wrap(wrap(x + y), y);
    lemma_wrap(wrap(x + y), x);
}

fn add_down(r: Iv, a: Iv, b: Iv) -> (o: (Iv, Iv))
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] wrap(x + y)) ==> isin(o.0, x) && isin(o.1, y),
{
    hide(wrap);
    let o = (if b.lo == b.hi { clip(a, r, b.lo) } else { meet(a, sub_up(r, b)) }, if a.lo == a.hi { clip(b, r, a.lo) } else { meet(b, sub_up(r, a)) });
    proof {
        assert forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] wrap(x + y)) implies isin(o.0, x) && isin(o.1, y) by {
            lemma_unadd(x, y);
            if a.lo == a.hi { assert(isin(r, wrap(y + a.lo))); }
        }
    }
    o
}

fn sub_down(r: Iv, a: Iv, b: Iv) -> (o: (Iv, Iv))
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] wrap(x - y)) ==> isin(o.0, x) && isin(o.1, y),
{
    let c = 0u64.wrapping_sub(b.lo);
    proof {
        assert forall|x: u64, y: u64| true implies wrap(#[trigger] wrap(x - y) + y) == x && wrap(x - wrap(x - y)) == y by {
            lemma_wrap(x, y);
            lemma_wrap(wrap(x - y), y);
            lemma_wrap(x, wrap(x - y));
        }
        assert forall|x: u64| true implies #[trigger] wrap(x - b.lo) == wrap(x + c) by { lemma_wrap(x, b.lo); lemma_wrap(x, c); lemma_wrap(0, b.lo); }
    }
    (if b.lo == b.hi { clip(a, r, c) } else { meet(a, add_up(r, b)) }, meet(b, sub_up(a, r)))
}

fn mul_down(r: Iv, a: Iv, b: Iv) -> (o: (Iv, Iv))
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] wrap(x * y)) ==> isin(o.0, x) && isin(o.1, y),
{
    proof {
        assert forall|x: u64, y: u64| true implies (x == 0 || y == 0 ==> #[trigger] wrap(x * y) == 0) && (x == 1 ==> wrap(x * y) == y) && (y == 1 ==> wrap(x * y) == x) by {
            assert(x == 0 || y == 0 ==> x * y == 0) by (nonlinear_arith);
            assert(x == 1 ==> x * y == y) by (nonlinear_arith);
            assert(y == 1 ==> x * y == x) by (nonlinear_arith);
        }
    }
    let one = if r.lo >= 1 { Iv { lo: 1, hi: u64::MAX } } else { top() };
    (if is_pt(b, 1) { meet(a, r) } else { meet(a, one) }, if is_pt(a, 1) { meet(b, r) } else { meet(b, one) })
}

fn and_down(r: Iv, a: Iv, b: Iv) -> (o: (Iv, Iv))
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] (x & y)) ==> isin(o.0, x) && isin(o.1, y),
{
    proof {
        assert(forall|x: u64, y: u64| #[trigger] (x & y) <= x && x & y <= y) by (bit_vector);
        assert(forall|x: u64| #[trigger] (x & 0xffff_ffff_ffff_ffffu64) == x) by (bit_vector);
        assert(forall|x: u64| #[trigger] (0xffff_ffff_ffff_ffffu64 & x) == x) by (bit_vector);
        assert(1u64 & 1 == 1) by (bit_vector);
        assert(forall|x: u64, y: u64| #[trigger] (x & y) == 0 ==> x <= !y) by (bit_vector);
    }
    let w = Iv { lo: r.lo, hi: u64::MAX };
    let no = |x: Iv, y: Iv| -> (z: bool) ensures z ==> x.lo == 1 && x.hi == 1 && y.hi <= 1 && r.hi == 0, { r.hi == 0 && x.lo == 1 && x.hi == 1 && y.hi <= 1 };
    (if is_pt(b, u64::MAX) { meet(a, r) } else if no(b, a) { meet(a, pt(0)) } else if r.hi == 0 && b.lo == b.hi { meet(a, Iv { lo: 0, hi: !b.lo }) } else { meet(a, w) }, if is_pt(a, u64::MAX) { meet(b, r) } else if no(a, b) { meet(b, pt(0)) } else { meet(b, w) })
}

fn or_down(r: Iv, a: Iv, b: Iv) -> (o: (Iv, Iv))
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] (x | y)) ==> isin(o.0, x) && isin(o.1, y),
{
    proof {
        assert(forall|x: u64, y: u64| #[trigger] (x | y) >= x && x | y >= y) by (bit_vector);
        assert(forall|x: u64| #[trigger] (x | 0u64) == x) by (bit_vector);
        assert(forall|x: u64| #[trigger] (0u64 | x) == x) by (bit_vector);
    }
    let w = Iv { lo: 0, hi: r.hi };
    (if is_pt(b, 0) { meet(a, r) } else { meet(a, w) }, if is_pt(a, 0) { meet(b, r) } else { meet(b, w) })
}

/// `x`, where `x ^ c` is in `r`.
fn unxor(r: Iv, a: Iv, c: u64) -> (o: Iv)
    ensures forall|x: u64| isin(a, x) && isin(r, #[trigger] (x ^ c)) ==> isin(o, x),
{
    proof {
        assert(forall|x: u64| #[trigger] (x ^ c) ^ c == x) by (bit_vector);
        assert(forall|x: u64| #[trigger] (x ^ 0u64) == x) by (bit_vector);
        assert forall|x: u64| true implies #[trigger] (x ^ 0x8000_0000_0000_0000) == wrap(x + 0x8000_0000_0000_0000) by { lemma_flip(x); }
    }
    if r.lo == r.hi { meet(a, pt(r.lo ^ c)) } else if c == 0 { meet(a, r) } else if c == 0x8000_0000_0000_0000 { clip(a, r, c) } else { a }
}

fn xor_down(r: Iv, a: Iv, b: Iv) -> (o: (Iv, Iv))
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] (x ^ y)) ==> isin(o.0, x) && isin(o.1, y),
{
    let o = (if b.lo == b.hi { unxor(r, a, b.lo) } else { a }, if a.lo == a.hi { unxor(r, b, a.lo) } else { b });
    proof {
        assert forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] (x ^ y)) implies isin(o.0, x) && isin(o.1, y) by {
            assert(x ^ y == y ^ x) by (bit_vector);
            if b.lo == b.hi { assert(y == b.lo); assert(isin(r, x ^ b.lo)); }
            if a.lo == a.hi { assert(x == a.lo); assert(isin(r, y ^ a.lo)); }
        }
    }
    o
}

/// `x`, where `x / c` is in `r`.
fn undiv(r: Iv, a: Iv, c: u64) -> (o: Iv)
    requires c > 0,
    ensures forall|x: u64| isin(a, x) && isin(r, #[trigger] ((x as nat / c as nat) as u64)) ==> isin(o, x),
{
    proof { assert(r.lo as int * c as int <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires 0 <= r.lo <= 0xffff_ffff_ffff_ffff, 0 < c <= 0xffff_ffff_ffff_ffff; }
    let l = r.lo as u128 * c as u128;
    proof { assert(r.hi as int * c as int + c <= 0x1_0000_0000_0000_0000 * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires 0 <= r.hi <= 0xffff_ffff_ffff_ffff, 0 < c <= 0xffff_ffff_ffff_ffff; }
    let h = r.hi as u128 * c as u128 + (c - 1) as u128;
    proof {
        assert forall|x: u64| isin(r, #[trigger] ((x as nat / c as nat) as u64)) implies l <= x <= h by {
            let d = x as int / c as int;
            assert(x == d * c + x as int % c as int && 0 <= x as int % c as int && (x as int % c as int) < c) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, c as int); vstd::arithmetic::mul::lemma_mul_is_commutative(c as int, d); }
            assert(0 <= d <= x) by (nonlinear_arith) requires x == d * c + x as int % c as int, 0 <= x as int % c as int, (x as int % c as int) < c, c > 0, x >= 0;
            assert(r.lo * c <= d * c && d * c <= r.hi * c) by (nonlinear_arith) requires r.lo <= d <= r.hi, c > 0;
        }
    }
    if l > u64::MAX as u128 { return Iv { lo: 1, hi: 0 }; }
    meet(a, Iv { lo: l as u64, hi: if h > u64::MAX as u128 { u64::MAX } else { h as u64 } })
}

/// **The operands, given the results.**
pub fn down(op: Op, r: Iv, a: Iv, b: Iv) -> (o: (Iv, Iv))
    ensures forall|x: u64, y: u64| isin(a, x) && isin(b, y) && isin(r, #[trigger] op_val(op, x, y)) ==> isin(o.0, x) && isin(o.1, y),
{
    match op {
        Op::Add => add_down(r, a, b),
        Op::Sub => sub_down(r, a, b),
        Op::Mul => mul_down(r, a, b),
        Op::Mulh => high_down(r, a, b),
        Op::And => and_down(r, a, b),
        Op::Or => or_down(r, a, b),
        Op::Xor => xor_down(r, a, b),
        Op::Shr => if b.lo == b.hi { let p = crate::tv_bits::pow2_x(b.lo % 64); (undiv(r, a, p), b) } else { (a, b) },
        Op::Lt => lt_down(r, a, b),
        Op::Eq => eq_down(r, a, b),
        _ => (a, b),
    }
}

proof fn lemma_rem(lo: u64, hi: u64, x: u64, b: int)
    requires b > 0, lo <= x <= hi, lo as int / b == hi as int / b,
    ensures lo as int % b <= x as int % b <= hi as int % b,
{
    vstd::arithmetic::div_mod::lemma_div_is_ordered(lo as int, x as int, b);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(x as int, hi as int, b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(lo as int, b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(hi as int, b);
}

/// The low `n` bytes.
pub fn low_up(n: u8, a: Iv) -> (r: Iv)
    ensures forall|x: u64| isin(a, x) ==> isin(r, #[trigger] ((x as nat % bmod(n)) as u64)),
{
    let m = mask_of(n);
    let b: u64 = if n == 1 { 0x100 } else if n == 2 { 0x1_0000 } else { 0x1_0000_0000 };
    let near = (n == 1 || n == 2 || n == 4) && a.lo <= a.hi && a.lo / b == a.hi / b;
    let r = if a.hi <= m { a } else if near { Iv { lo: a.lo % b, hi: a.hi % b } } else { Iv { lo: 0, hi: m } };
    proof {
        assert forall|x: u64| isin(a, x) implies isin(r, #[trigger] ((x as nat % bmod(n)) as u64)) by {
            if a.hi <= m { vstd::arithmetic::div_mod::lemma_small_mod(x as nat, bmod(n)); }
            else if near { lemma_rem(a.lo, a.hi, x, b as int); }
        }
    }
    r
}

/// `x`, where its low `n` bytes are in `r`.
pub fn low_down(n: u8, r: Iv, a: Iv) -> (o: Iv)
    ensures forall|x: u64| isin(a, x) && isin(r, #[trigger] ((x as nat % bmod(n)) as u64)) ==> isin(o, x),
{
    proof {
        assert forall|x: u64| true implies ((#[trigger] ((x as nat % bmod(n)) as u64)) <= x) && (x < bmod(n) ==> (x as nat % bmod(n)) as u64 == x) by {
            vstd::arithmetic::div_mod::lemma_mod_decreases(x as nat, bmod(n));
            if x < bmod(n) { vstd::arithmetic::div_mod::lemma_small_mod(x as nat, bmod(n)); }
        }
    }
    if a.hi <= mask_of(n) { meet(a, r) } else { meet(a, Iv { lo: r.lo, hi: u64::MAX }) }
}

} // verus!
