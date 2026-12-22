//! The rules of `Div`, the unsigned quotient (0 for a divisor of 0): **a quotient by a constant has the normal form `Div(x, c)`**, `c` no
//! power of two, and the multiplications LLVM makes of one are rewritten to it. No magic number is trusted: `magic` checks the one inequality
//! under which `x * m >> k` is `x / c` for every `x` up to the bound the term's shape gives. Accepted, with constants `m`, `k`, `s`, `c`, `d`:
//! `Mulh(x, m)` alone or `>> s`; `x * m >> k` when the product cannot wrap; `(((x - q) >> 1) + q) >> s` with `q` the high part of `x * m` at
//! 8, 16, 32 or 64 bits (the multiplier one bit too long); a quotient or a shift of a quotient or a shift; a quotient with its low bits masked
//! off. A divisor that is a power of two makes a shift.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub fn div_x(a: u64, b: u64) -> (r: u64)
    ensures r == op_val(Op::Div, a, b),
{
    if b == 0 { return 0; }
    proof { lemma_div_val(a, b); }
    a / b
}

pub proof fn lemma_div_val(a: u64, b: u64)
    ensures
        b != 0 ==> op_val(Op::Div, a, b) == a as int / b as int && 0 <= a as int / b as int <= a,
        b == 0 ==> op_val(Op::Div, a, b) == 0,
{
    if b != 0 {
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(a as int, 1, b as int);
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(a as int, b as int);
        assert(a as int / 1 == a);
    }
}

/// `x / d / e` is `x / (d * e)`, which is 0 once `d * e` is above every word.
#[verifier::spinoff_prover]
proof fn lemma_quot2(x: u64, d: int, e: int)
    requires d > 0, e > 0,
    ensures
        d * e > 0, (x as int / d) / e == x as int / (d * e),
        d * e > u64::MAX ==> x as int / (d * e) == 0,
{
    assert(d * e > 0) by (nonlinear_arith) requires d > 0, e > 0;
    vstd::arithmetic::div_mod::lemma_div_denominator(x as int, d, e);
    if d * e > u64::MAX { vstd::arithmetic::div_mod::lemma_basic_div(x as int, d * e); }
}

/// The magic number: `m * c` is `p + e`, and `e` is small enough for every `x` up to `n`.
#[verifier::spinoff_prover]
proof fn lemma_magic(x: int, n: int, m: int, c: int, p: int, e: int)
    requires 0 <= x <= n, c > 0, p > 0, m * c == p + e, 0 <= e, e * n < p,
    ensures (x * m) / p == x / c,
{
    let (q, r) = (x / c, x % c);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, c);
    assert(x == q * c + r && 0 <= r < c) by (nonlinear_arith) requires x == c * q + r, 0 <= r < c;
    assert(0 <= x * e < p) by (nonlinear_arith) requires 0 <= x <= n, 0 <= e, e * n < p;
    let t = x * m - q * p;
    assert(t * c == r * p + x * e) by (nonlinear_arith)
        requires t == x * m - q * p, m * c == p + e, x == q * c + r;
    assert(0 <= r * p <= (c - 1) * p) by (nonlinear_arith) requires 0 <= r < c, p > 0;
    assert((c - 1) * p + p == c * p) by (nonlinear_arith);
    assert(0 <= t < p) by (nonlinear_arith) requires 0 <= t * c < c * p, c > 0, p > 0, t * c == r * p + x * e, 0 <= r * p <= (c - 1) * p, 0 <= x * e < p;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x * m, p, q, t);
}

pub fn is_pow2(c: u64) -> (r: Option<u64>)
    ensures r matches Some(k) ==> k < 64 && c == pow2(k as nat),
{
    let mut k: u64 = 0;
    while k < 64
        invariant k <= 64,
        decreases 64 - k,
    {
        if crate::tv_bits::pow2_x(k) == c { return Some(k); }
        k += 1;
    }
    None
}

/// The divisor `c`, no power of two, with `x * m >> k == x / c` for `x` up to `n`; none when the inequality fails.
#[verifier::spinoff_prover]
fn magic(n: u64, m: u128, k: u32) -> (r: Option<u64>)
    requires k <= 126, m <= 0x2_0000_0000_0000_0000,
    ensures r matches Some(c) ==> c != 0 && forall|x: u64| x <= n ==> (#[trigger] (x * m)) / (pow2(k as nat) as int) == x as int / c as int,
{
    if m == 0 { return None; }
    let p = crate::grp_shift_val::pow2_x(k);
    proof {
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::power2::lemma2_to64_rest();
        vstd::arithmetic::power2::lemma_pow2_adds(64, 62);
        if k < 126 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(k as nat, 126); }
        assert(0x1_0000_0000_0000_0000 * 0x4000_0000_0000_0000 == 0x4000_0000_0000_0000_0000_0000_0000_0000) by (compute_only);
    }
    let c0 = (p - 1) / m + 1;
    if c0 > u64::MAX as u128 || c0 < 3 || is_pow2(c0 as u64).is_some() { return None; }
    proof {
        let q = (p - 1) as int / m as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((p - 1) as int, m as int);
        assert(m * c0 == m * q + m) by (nonlinear_arith) requires c0 == q + 1;
    }
    let e = m * c0 - p;
    let b = match e.checked_mul(n as u128) { Some(b) => b, None => return None };
    if b >= p { return None; }
    proof {
        assert forall|x: u64| x <= n implies (#[trigger] (x * m)) / (pow2(k as nat) as int) == x as int / c0 as int by {
            lemma_magic(x as int, n as int, m as int, c0 as int, p as int, e as int);
        }
    }
    Some(c0 as u64)
}

/// `x / d` for a constant `d` other than 0.
spec fn quot_is(a: Arena, i: usize, z: usize, d: int) -> bool {
    a.has(z) && d > 0 && forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a.ns@, q, z) as int / d
}

/// The node as a quotient: `Div(z, d)` or `Shr(z, s)`.
#[verifier::spinoff_prover]
fn quot_of(a: &Arena, i: usize) -> (r: Option<(usize, u64)>)
    requires a.wf(), a.has(i),
    ensures r matches Some((z, d)) ==> quot_is(*a, i, z, d as int),
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    match a.ns[i] {
        Node::Bin(Op::Div, z, w) => {
            let d = as_const(a, w)?;
            if d == 0 { return None; }
            proof {
                lemma_node_bin(*a, i, Op::Div, z, w);
                lemma_node_const(*a, w, d);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a.ns@, q, z) as int / d as int by { lemma_div_val(val(a.ns@, q, z), d); }
            }
            Some((z, d))
        },
        Node::Bin(Op::Shr, z, w) => {
            let s = as_const(a, w)?;
            if s >= 64 { return None; }
            proof {
                lemma_node_bin(*a, i, Op::Shr, z, w);
                lemma_node_const(*a, w, s);
                vstd::arithmetic::power2::lemma_pow2_pos(s as nat);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a.ns@, q, z) as int / pow2(s as nat) as int by {
                    crate::tv_step_rot::lemma_shr_val(val(a.ns@, q, z), s);
                }
            }
            Some((z, crate::tv_bits::pow2_x(s)))
        },
        _ => None,
    }
}

/// `x / c`, `x` itself a quotient or not; `c` not 0.
#[verifier::spinoff_prover]
fn div_by(a: &Arena, x: usize, c: u64) -> (r: Option<Rw>)
    requires a.wf(), a.has(x), c != 0,
    ensures r matches Some(w) ==> rw_in(*a, w) && forall|q: Rho| #[trigger] rw_val(a.ns@, q, w) == val(a.ns@, q, x) as int / c as int,
{
    hide(op_val);
    let (z, d) = quot_of(a, x)?;
    proof {
        assert forall|q: Rho| (val(a.ns@, q, z) as int / d as int) / c as int == #[trigger] val(a.ns@, q, z) as int / (d * c)
            && (d * c > u64::MAX ==> val(a.ns@, q, z) as int / (d * c) == 0) by { lemma_quot2(val(a.ns@, q, z), d as int, c as int); }
        assert(d * c > 0) by (nonlinear_arith) requires d > 0, c > 0;
    }
    match d.checked_mul(c) {
        Some(e) => {
            proof {
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Div, z, e)) == val(a.ns@, q, x) as int / c as int by {
                    lemma_div_val(val(a.ns@, q, z), e);
                    assert(val(a.ns@, q, x) == val(a.ns@, q, z) as int / d as int);
                }
            }
            Some(Rw::Bc(Op::Div, z, e))
        },
        None => {
            proof {
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::C(0)) == val(a.ns@, q, x) as int / c as int by {
                    let v = val(a.ns@, q, z);
                    assert(val(a.ns@, q, x) == v as int / d as int);
                }
            }
            Some(Rw::C(0))
        },
    }
}

/// `x / c` for a constant `c`.
#[verifier::spinoff_prover]
fn r_quot(a: &Arena, x: usize, c: u64) -> (r: Option<Rw>)
    requires a.wf(), a.has(x),
    ensures r matches Some(w) ==> rw_in(*a, w) && forall|q: Rho| #[trigger] rw_val(a.ns@, q, w) == op_val(Op::Div, val(a.ns@, q, x), c),
{
    hide(op_val);
    proof { assert forall|u: u64| c != 0 ==> #[trigger] op_val(Op::Div, u, c) == u as int / c as int by { lemma_div_val(u, c); } }
    if c == 0 {
        proof { assert forall|u: u64| #[trigger] op_val(Op::Div, u, c) == 0 by { lemma_div_val(u, 0); } }
        return Some(Rw::C(0));
    }
    if ub(a, x, 8) < c {
        proof {
            assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::C(0)) == op_val(Op::Div, val(a.ns@, q, x), c) by {
                let v = val(a.ns@, q, x);
                assert(v < c);
                vstd::arithmetic::div_mod::lemma_basic_div(v as int, c as int);
            }
        }
        return Some(Rw::C(0));
    }
    if let Some(k) = is_pow2(c) {
        if k == 0 {
            proof {
                vstd::arithmetic::power2::lemma2_to64();
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Is(x)) == op_val(Op::Div, val(a.ns@, q, x), c) by {
                    assert(val(a.ns@, q, x) as int / 1 == val(a.ns@, q, x));
                }
            }
            return Some(Rw::Is(x));
        }
        proof {
            assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Shr, x, k)) == op_val(Op::Div, val(a.ns@, q, x), c) by {
                crate::tv_step_rot::lemma_shr_val(val(a.ns@, q, x), k);
            }
        }
        return Some(Rw::Bc(Op::Shr, x, k));
    }
    div_by(a, x, c)
}

/// The node as a product with a constant that does not wrap, or the high word of one: `x`, the constant, the bits cut off already.
#[verifier::spinoff_prover]
fn prod_of(a: &Arena, i: usize) -> (r: Option<(usize, u64, u32)>)
    requires a.wf(), a.has(i),
    ensures
        r matches Some((x, m, k)) ==> a.has(x) && (k == 0 || k == 64)
            && forall|q: Rho| #[trigger] val(a.ns@, q, i) == (val(a.ns@, q, x) * m) / (pow2(k as nat) as int),
{
    proof {
        assert(node_ok(a.ns@[i as int], i as int));
        vstd::arithmetic::power2::lemma2_to64();
        assert(pow2(64) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64_rest(); }
    }
    match a.ns[i] {
        Node::Bin(Op::Mulh, x, w) => {
            let m = as_const(a, w)?;
            proof {
                lemma_node_bin(*a, i, Op::Mulh, x, w);
                lemma_node_const(*a, w, m);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == (val(a.ns@, q, x) * m) / (pow2(64) as int) by { crate::tv_rule_mulh::lemma_mulh(val(a.ns@, q, x), m); }
            }
            Some((x, m, 64))
        },
        Node::Bin(Op::Mul, x, w) => {
            let m = as_const(a, w)?;
            let u = ub(a, x, 8);
            if u.checked_mul(m).is_none() { return None; }
            proof {
                lemma_node_bin(*a, i, Op::Mul, x, w);
                lemma_node_const(*a, w, m);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == (val(a.ns@, q, x) * m) / (pow2(0) as int) by {
                    let v = val(a.ns@, q, x);
                    assert(0 <= v * m <= u * m) by (nonlinear_arith) requires 0 <= v <= u, 0 <= m;
                    vstd::arithmetic::div_mod::lemma_small_mod((v * m) as nat, 0x1_0000_0000_0000_0000);
                    assert((v * m) / 1 == v * m);
                }
            }
            Some((x, m, 0))
        },
        _ => None,
    }
}

/// `(v / 2^k) / 2^s` for a product `v`.
proof fn lemma_cut2(v: int, k: nat, s: nat)
    requires 0 <= v,
    ensures (v / pow2(k) as int) / pow2(s) as int == v / pow2(k + s) as int,
{
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    vstd::arithmetic::power2::lemma_pow2_pos(s);
    vstd::arithmetic::power2::lemma_pow2_adds(k, s);
    vstd::arithmetic::div_mod::lemma_div_denominator(v, pow2(k) as int, pow2(s) as int);
}

/// `i >> s`, `i` a product or its high word.
#[verifier::spinoff_prover]
fn r_prod(a: &Arena, i: usize, s: u64) -> (r: Option<Rw>)
    requires a.wf(), a.has(i), s < 64,
    ensures r matches Some(w) ==> rw_in(*a, w) && forall|q: Rho| #[trigger] rw_val(a.ns@, q, w) == op_val(Op::Shr, val(a.ns@, q, i), s),
{
    hide(op_val);
    let (x, m, k) = prod_of(a, i)?;
    if k as u64 + s > 126 { return None; }
    let n = ub(a, x, 8);
    let c = magic(n, m as u128, k + s as u32)?;
    proof {
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Div, x, c)) == op_val(Op::Shr, val(a.ns@, q, i), s) by {
            let v = val(a.ns@, q, x);
            crate::tv_step_rot::lemma_shr_val(val(a.ns@, q, i), s);
            lemma_div_val(v, c);
            assert(0 <= v * m) by (nonlinear_arith) requires 0 <= v, 0 <= m;
            lemma_cut2(v * m, k as nat, s as nat);
            assert(v * (m as u128) == v * m);
        }
    }
    Some(Rw::Bc(Op::Div, x, c))
}

/// `floor((x - q) / 2) + q` with `q = floor(x * m / w)`, halved `s` times more, is `x * (w + m) / (2 * w * 2^s)`.
#[verifier::spinoff_prover]
proof fn lemma_long(x: int, m: int, w: int, s: nat)
    requires 0 <= x < w, 0 <= m < w,
    ensures ({
        let q = (x * m) / w;
        let t = (x - q) / 2 + q;
        &&& 0 <= q <= x && 0 <= t <= x
        &&& t / pow2(s) as int == (x * (w + m)) / (w * pow2(s + 1))
    }),
{
    let q = (x * m) / w;
    let r = (x * m) % w;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x * m, w);
    assert(0 <= x * m <= x * w) by (nonlinear_arith) requires 0 <= x, 0 <= m < w;
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(x * m, w);
    assert(q <= x) by (nonlinear_arith) requires x * m == w * q + r, 0 <= r, x * m <= x * w, w > 0;
    let t = (x - q) / 2 + q;
    assert(t == (x + q) / 2);
    assert(x * (w + m) == w * (x + q) + r) by (nonlinear_arith) requires x * m == w * q + r;
    let y = x * (w + m);
    assert(0 <= y) by (nonlinear_arith) requires 0 <= x, 0 <= m, 0 < w, y == x * (w + m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(y, w, x + q, r);
    assert(y / w == x + q);
    let p = pow2(s) as int;
    vstd::arithmetic::power2::lemma_pow2_pos(s);
    vstd::arithmetic::power2::lemma_pow2_unfold(s + 1);
    assert(pow2(s + 1) == 2 * p);
    vstd::arithmetic::div_mod::lemma_div_denominator(x + q, 2, p);
    vstd::arithmetic::div_mod::lemma_div_denominator(y, w, 2 * p);
}

/// The term without a truncation it does not need: `Low(n, t)` as `(t, bmod(n))`.
fn unlow(a: &Arena, i: usize) -> (r: (usize, u128))
    requires a.wf(), a.has(i),
    ensures a.has(r.0), 0 < r.1 <= 0x1_0000_0000_0000_0000, forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a.ns@, q, r.0) as int % r.1 as int,
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    match a.ns[i] {
        Node::Low(n, t) => (t, mask_of(n) as u128 + 1),
        _ => {
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a.ns@, q, i) as int % 0x1_0000_0000_0000_0000 by {
                    vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, i) as nat, 0x1_0000_0000_0000_0000);
                }
            }
            (i, 0x1_0000_0000_0000_0000)
        },
    }
}

/// `h` is `(x - q) >> 1`, the difference cut at some width: `x` and the width's modulus.
#[verifier::spinoff_prover]
fn half_of(a: &Arena, h: usize, y: usize) -> (r: Option<(usize, u128)>)
    requires a.wf(), a.has(h), a.has(y),
    ensures
        r matches Some((x, b)) ==> a.has(x) && 0 < b <= 0x1_0000_0000_0000_0000
            && forall|q: Rho| #[trigger] val(a.ns@, q, h) == (wrap(val(a.ns@, q, x) - val(a.ns@, q, y)) as int % b as int) / 2,
{
    proof { assert(node_ok(a.ns@[h as int], h as int)); }
    let (d, k) = match a.ns[h] { Node::Bin(Op::Shr, d, k) => (d, k), _ => return None };
    if !matches!(as_const(a, k), Some(1)) { return None; }
    let (e, b) = unlow(a, d);
    proof { assert(node_ok(a.ns@[e as int], e as int)); }
    let (x, v) = match a.ns[e] { Node::Bin(Op::Sub, x, v) => (x, v), _ => return None };
    if v != y { return None; }
    proof {
        lemma_node_bin(*a, h, Op::Shr, d, k);
        lemma_node_const(*a, k, 1);
        lemma_node_bin(*a, e, Op::Sub, x, v);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, h) == (wrap(val(a.ns@, q, x) - val(a.ns@, q, y)) as int % b as int) / 2 by {
            crate::tv_step_rot::lemma_shr_val(val(a.ns@, q, d), 1);
            vstd::arithmetic::power2::lemma2_to64();
        }
    }
    Some((x, b))
}

/// `y` is the high part of `x * m` at a width of `k` bits, above every value of `x`: `m` and `k`.
#[verifier::spinoff_prover]
fn high_of(a: &Arena, y: usize, x: usize, n: u64) -> (r: Option<(u64, u32)>)
    requires a.wf(), a.has(x), a.has(y), forall|q: Rho| #[trigger] val(a.ns@, q, x) <= n,
    ensures
        r matches Some((m, k)) ==> k <= 64 && n < pow2(k as nat) && m < pow2(k as nat)
            && forall|q: Rho| #[trigger] val(a.ns@, q, y) == (val(a.ns@, q, x) * m) / (pow2(k as nat) as int),
{
    proof {
        assert(node_ok(a.ns@[y as int], y as int));
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::power2::lemma2_to64_rest();
    }
    let (z, m, k) = match a.ns[y] {
        Node::Bin(Op::Shr, p, w) => {
            let k = as_const(a, w)?;
            if k != 8 && k != 16 && k != 32 { return None; }
            let (z, m, k0) = prod_of(a, p)?;
            if k0 != 0 { return None; }
            proof {
                lemma_node_bin(*a, y, Op::Shr, p, w);
                lemma_node_const(*a, w, k);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, y) == (val(a.ns@, q, z) * m) / (pow2(k as nat) as int) by {
                    crate::tv_step_rot::lemma_shr_val(val(a.ns@, q, p), k);
                    let v = val(a.ns@, q, z);
                    assert((v * m) / 1 == v * m);
                    assert(val(a.ns@, q, p) == v * m);
                }
            }
            (z, m, k as u32)
        },
        _ => {
            let (z, m, k0) = prod_of(a, y)?;
            if k0 != 64 { return None; }
            (z, m, k0)
        },
    };
    if z != x { return None; }
    if k < 64 {
        let p = crate::tv_bits::pow2_x(k as u64);
        if n >= p || m >= p { return None; }
    }
    Some((m, k))
}

/// `(((x - y) >> 1) + y) >> s` with `h` the halved difference.
#[verifier::spinoff_prover]
fn r_long(a: &Arena, i: usize, b1: u128, h: usize, y: usize, s: u64) -> (r: Option<Rw>)
    requires
        a.wf(), a.has(i), a.has(h), a.has(y), s < 64, 0 < b1 <= 0x1_0000_0000_0000_0000,
        forall|q: Rho| #[trigger] val(a.ns@, q, i) == wrap(val(a.ns@, q, h) + val(a.ns@, q, y)) as int % b1 as int,
    ensures r matches Some(w) ==> rw_in(*a, w) && forall|q: Rho| #[trigger] rw_val(a.ns@, q, w) == op_val(Op::Shr, val(a.ns@, q, i), s),
{
    hide(op_val);
    let (x, b) = half_of(a, h, y)?;
    let n = ub(a, x, 8);
    if n as u128 >= b || n as u128 >= b1 { return None; }
    let (m, k) = high_of(a, y, x, n)?;
    if k as u64 + s + 1 > 126 { return None; }
    let p = crate::grp_shift_val::pow2_x(k);
    proof {
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::power2::lemma2_to64_rest();
        if k < 64 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(k as nat, 64); }
    }
    let ml = p + m as u128;
    let c = magic(n, ml, k + s as u32 + 1)?;
    proof {
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Div, x, c)) == op_val(Op::Shr, val(a.ns@, q, i), s) by {
            let v = val(a.ns@, q, x);
            let w = val(a.ns@, q, y);
            lemma_long(v as int, m as int, p as int, s as nat);
            assert(w == (v * m) / (p as int));
            lemma_near((v - w) as int, b as int);
            assert(val(a.ns@, q, h) == (v - w) / 2);
            lemma_near((v - w) / 2 + w, b1 as int);
            crate::tv_step_rot::lemma_shr_val(val(a.ns@, q, i), s);
            vstd::arithmetic::power2::lemma_pow2_adds(k as nat, (s + 1) as nat);
            assert(v * ml == v * (p + m));
            lemma_div_val(v, c);
        }
    }
    Some(Rw::Bc(Op::Div, x, c))
}

/// A value below the modulus is not cut.
proof fn lemma_near(v: int, b: int)
    requires 0 <= v < b <= 0x1_0000_0000_0000_0000,
    ensures wrap(v) as int % b == v,
{
    vstd::arithmetic::div_mod::lemma_small_mod(v as nat, 0x1_0000_0000_0000_0000);
    vstd::arithmetic::div_mod::lemma_small_mod(v as nat, b as nat);
}

/// `i >> s` for a constant `s` other than 0.
#[verifier::spinoff_prover]
fn r_cut(a: &Arena, i: usize, s: u64) -> (r: Option<Rw>)
    requires a.wf(), a.has(i), 0 < s < 64,
    ensures r matches Some(w) ==> rw_in(*a, w) && forall|q: Rho| #[trigger] rw_val(a.ns@, q, w) == op_val(Op::Shr, val(a.ns@, q, i), s),
{
    hide(op_val);
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    if let Node::Bin(Op::Div, _, _) = a.ns[i] {
        let r = div_by(a, i, crate::tv_bits::pow2_x(s));
        proof {
            vstd::arithmetic::power2::lemma_pow2_pos(s as nat);
            if r is Some {
                let w = r->Some_0;
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, w) == op_val(Op::Shr, val(a.ns@, q, i), s) by { crate::tv_step_rot::lemma_shr_val(val(a.ns@, q, i), s); }
            }
        }
        return r;
    }
    let r = r_prod(a, i, s);
    if r.is_some() { return r; }
    let (t, b) = unlow(a, i);
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if let Node::Bin(Op::Add, u, v) = a.ns[t] {
        proof {
            lemma_node_bin(*a, t, Op::Add, u, v);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == wrap(val(a.ns@, q, u) + val(a.ns@, q, v)) as int % b as int by { reveal(op_val); }
            assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == wrap(val(a.ns@, q, v) + val(a.ns@, q, u)) as int % b as int by {
                assert(val(a.ns@, q, i) == wrap(val(a.ns@, q, u) + val(a.ns@, q, v)) as int % b as int);
            }
        }
        let r = r_long(a, i, b, u, v, s);
        if r.is_some() { return r; }
        return r_long(a, i, b, v, u, s);
    }
    None
}

proof fn lemma_unmask(v: u64, m: u64, j: u64, l: u64)
    requires 0 < j < 64, l == sub(1u64 << j, 1), m & l == 0, (m | l) & add(m | l, 1) == 0, v <= m | l,
    ensures v & m == (v >> j) << j,
{
    assert(v & m == (v >> j) << j) by (bit_vector)
        requires 0 < j < 64, l == sub(1u64 << j, 1), m & l == 0, (m | l) & add(m | l, 1) == 0, v <= m | l;
}

/// `(z / c) & m`, `m` the ones above bit `j`: `z / (c * 2^j) * 2^j`.
#[verifier::spinoff_prover]
fn r_mask_div(a: &Arena, x: usize, m: u64) -> (r: Option<Rw>)
    requires a.wf(), a.has(x),
    ensures r matches Some(w) ==> rw_in(*a, w) && forall|q: Rho| #[trigger] rw_val(a.ns@, q, w) == op_val(Op::And, val(a.ns@, q, x), m),
{
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    if let Node::Bin(Op::Div, _, _) = a.ns[x] {} else { return None; }
    let (z, c) = quot_of(a, x)?;
    let n = ub(a, x, 8);
    let mut j: u64 = 1;
    while j < 64
        invariant 1 <= j <= 64, a.wf(), a.has(x), quot_is(*a, x, z, c as int), forall|q: Rho| #[trigger] val(a.ns@, q, x) <= n,
        decreases 64 - j,
    {
        let p = crate::tv_bits::pow2_x(j);
        proof { vstd::arithmetic::power2::lemma_pow2_pos(j as nat); }
        let l = p - 1;
        let h = m | l;
        if m & l == 0 && h & h.wrapping_add(1) == 0 && n <= h {
            let e = match c.checked_mul(p) { Some(e) => e, None => return None };
            proof {
                vstd::bits::lemma_u64_pow2_no_overflow(j as nat);
                vstd::bits::lemma_u64_shl_is_mul(1, j);
                assert(1u64 << j == p && l == sub(1u64 << j, 1));
                assert(h.wrapping_add(1) == add(h, 1)) by { if h == u64::MAX { assert(add(0xffff_ffff_ffff_ffffu64, 1u64) == 0u64) by (bit_vector); } }
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Dm(z, e, p)) == op_val(Op::And, val(a.ns@, q, x), m) by {
                    let v = val(a.ns@, q, x);
                    let u = val(a.ns@, q, z);
                    lemma_unmask(v, m, j, l);
                    crate::tv_step_rot::lemma_shl64(v >> j, j);
                    vstd::bits::lemma_u64_shr_is_div(v, j);
                    lemma_quot2(u, c as int, p as int);
                    assert(v == u as int / c as int);
                    lemma_div_val(u, e);
                    assert((v >> j) as int == op_val(Op::Div, u, e));
                }
            }
            return Some(Rw::Dm(z, e, p));
        }
        j += 1;
    }
    None
}

/// The rules of this file.
#[verifier::spinoff_prover]
pub fn r_div(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    hide(op_val);
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    proof { lemma_node_const(*a, y, c); }
    match op {
        Op::Div => r_quot(a, x, c),
        Op::Shr => if 0 < c && c < 64 { r_cut(a, x, c) } else { None },
        Op::And => r_mask_div(a, x, c),
        Op::Mulh => {
            let n = ub(a, x, 8);
            let d = magic(n, c as u128, 64)?;
            proof {
                vstd::arithmetic::power2::lemma2_to64();
                vstd::arithmetic::power2::lemma2_to64_rest();
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Div, x, d)) == op_val(Op::Mulh, val(a.ns@, q, x), c) by {
                    let v = val(a.ns@, q, x);
                    lemma_div_val(v, d);
                    assert(v * (c as u128) == v * c);
                    assert(op_val(Op::Mulh, v, c) as int == (v * c) / 0x1_0000_0000_0000_0000) by { reveal(op_val); crate::tv_rule_mulh::lemma_mulh(v, c); }
                }
            }
            Some(Rw::Bc(Op::Div, x, d))
        },
        _ => None,
    }
}

// ---- bounds, for `ub` ----

/// A bound on the node `i = Div(x, y)` or `Shr(x, y)` from the bound `u` of `x`.
pub fn ub_quot(a: &Arena, i: usize, x: usize, u: u64) -> (r: u64)
    requires a.wf(), a.has(i), a.ns@[i as int] matches Node::Bin(o, x0, _) && (o is Div || o is Shr) && x0 == x, forall|q: Rho| #[trigger] val(a.ns@, q, x) <= u,
    ensures forall|q: Rho| #[trigger] val(a.ns@, q, i) <= r,
{
    let ghost (o, y) = (a.ns@[i as int]->Bin_0, a.ns@[i as int]->Bin_2);
    proof {
        lemma_node_bin(*a, i, o, x, y);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, i) <= u by {
            let v = val(a.ns@, q, x);
            if o is Div { lemma_div_val(v, val(a.ns@, q, y)); } else { crate::tv_bits::lemma_shr_le(v, (val(a.ns@, q, y) % 64) as nat); }
        }
    }
    match quot_of(a, i) {
        Some((z, d)) => {
            if z != x { return u; }
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, i) <= u as int / d as int by {
                    vstd::arithmetic::div_mod::lemma_div_is_ordered(val(a.ns@, q, z) as int, u as int, d as int);
                }
            }
            u / d
        },
        None => u,
    }
}

/// A bound on `i = Sub(x, y)`: of a remainder `x - x / c * c`, its divisor's; of anything else, none.
#[verifier::spinoff_prover]
pub fn ub_rem(a: &Arena, i: usize) -> (r: u64)
    requires a.wf(), a.has(i), a.ns@[i as int] matches Node::Bin(o, _, _) && o is Sub,
    ensures forall|q: Rho| #[trigger] val(a.ns@, q, i) <= r,
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let (x, y) = match a.ns[i] { Node::Bin(_, x, y) => (x, y), _ => return u64::MAX };
    proof { assert(node_ok(a.ns@[y as int], y as int)); }
    let (k, w) = match a.ns[y] { Node::Bin(Op::Mul, k, w) => (k, w), _ => return u64::MAX };
    let c = match as_const(a, w) { Some(c) => c, None => return u64::MAX };
    let (z, e) = match quot_of(a, k) { Some(p) => p, None => return u64::MAX };
    if c == 0 { return u64::MAX; }
    // `x` is `z`, or `z / d` with `d * c == e`
    let d = if x == z { 1 } else { match quot_of(a, x) { Some((z2, d)) => if z2 == z { d } else { return u64::MAX }, None => return u64::MAX } };
    match d.checked_mul(c) { Some(e2) => if e2 != e { return u64::MAX; }, None => return u64::MAX }
    proof {
        lemma_node_bin(*a, i, Op::Sub, x, y);
        lemma_node_bin(*a, y, Op::Mul, k, w);
        lemma_node_const(*a, w, c);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, i) <= c - 1 by {
            let v = val(a.ns@, q, x);
            let u = val(a.ns@, q, z);
            assert(u as int / 1 == u);
            assert(v == u as int / d as int);
            lemma_quot2(u, d as int, c as int);
            assert(val(a.ns@, q, k) == v as int / c as int);
            lemma_rem_val(v, c);
        }
    }
    c - 1
}

/// `x - x / c * c` is the remainder, and does not wrap.
pub proof fn lemma_rem_val(x: u64, c: u64)
    requires c != 0,
    ensures op_val(Op::Sub, x, op_val(Op::Mul, op_val(Op::Div, x, c), c)) == x as int % c as int, 0 <= (x as int % c as int) && (x as int % c as int) < c,
{
    lemma_div_val(x, c);
    let q = x as int / c as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, c as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(x as int, c as int);
    assert(q * c == c * q) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_small_mod((q * c) as nat, 0x1_0000_0000_0000_0000);
    vstd::arithmetic::div_mod::lemma_small_mod((x - q * c) as nat, 0x1_0000_0000_0000_0000);
}

} // verus!
