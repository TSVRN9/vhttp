//! The masks of constant-time byte code. "All ones if bit `j` of the byte `z` is set" is `((z >> j) & 1) * 0xff` in the MIR; LLVM shifts the bit to
//! the top of a byte and then right by 7 with sign, for which `tv_step_sh` has `((y ^ 0x80) >> 7) - 1`. Both are one term here, the MIR's:
//! - `(z >> i) >> j` is `z >> (i + j)`;
//! - bit `j` of a term, `(x >> j) & 1` or an `x >> j` that is below 2, is the bit of a smaller term where a truncation, a left shift, a right shift or an
//!   XOR with something below `2^j` made `x` from it, and always written with its `& 1` unless the shift alone is below 2 (`bit_of`);
//! - `(((y ^ 0x80) >> 7) - 1) & c` is `(y >> 7) * c`, and the low byte of that sum is `(y >> 7) * 0xff`, for `y` below 256.
//! Only for finished terms (`tv_mx::simp`).
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// `m` with every bit below its topmost one set.
fn smear(m: u64) -> (r: u64)
    ensures m <= r, r & add(r, 1) == 0,
{
    let m1 = m | (m >> 1);
    let m2 = m1 | (m1 >> 2);
    let m3 = m2 | (m2 >> 4);
    let m4 = m3 | (m3 >> 8);
    let m5 = m4 | (m4 >> 16);
    let r = m5 | (m5 >> 32);
    proof {
        assert(m <= r && r & add(r, 1) == 0) by (bit_vector)
            requires m1 == m | (m >> 1), m2 == m1 | (m1 >> 2), m3 == m2 | (m2 >> 4), m4 == m3 | (m3 >> 8), m5 == m4 | (m4 >> 16), r == m5 | (m5 >> 32);
    }
    r
}

/// An upper bound of `x`, as `ub`, but deeper along the operations of byte masks; the fuel is spent on those only.
pub fn bound(a: &Arena, x: usize, fuel: u8) -> (r: u64)
    requires a.wf(), a.has(x),
    ensures forall|q: Rho| #[trigger] val(a.ns@, q, x) <= r,
    decreases fuel,
{
    if fuel > 0 {
        proof { assert(node_ok(a.ns@[x as int], x as int)); }
        match a.ns[x] {
            Node::Bin(Op::Xor, u, v) => {
                let m = bound(a, v, fuel - 1);
                if m == u64::MAX { return m; }
                let k = bound(a, u, fuel - 1);
                let r = smear(if m < k { k } else { m });
                proof {
                    lemma_node_bin(*a, x, Op::Xor, u, v);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, x) <= r by {
                        let (c, d) = (val(a.ns@, q, u), val(a.ns@, q, v));
                        assert(c <= k && d <= m);
                        assert(c <= r && d <= r && r & add(r, 1) == 0 ==> c ^ d <= r) by (bit_vector);
                    }
                }
                return r;
            },
            Node::Bin(Op::And, u, v) => {
                // one operand that fits a byte is enough, and keeps the walk short
                let k = bound(a, v, fuel - 1);
                proof {
                    lemma_node_bin(*a, x, Op::And, u, v);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, x) <= val(a.ns@, q, u) && val(a.ns@, q, x) <= val(a.ns@, q, v) by {
                        let (c, d) = (val(a.ns@, q, u), val(a.ns@, q, v));
                        assert(c & d <= c && c & d <= d) by (bit_vector);
                    }
                }
                if k <= 0xff { return k; }
                let m = bound(a, u, fuel - 1);
                return if m < k { m } else { k };
            },
            Node::Bin(Op::Mul, u, v) => {
                let c = match as_const(a, v) { Some(c) => c, None => return ub(a, x, 8) };
                let k = bound(a, u, fuel - 1);
                proof {
                    lemma_node_bin(*a, x, Op::Mul, u, v);
                    lemma_node_const(*a, v, c);
                    assert forall|q: Rho| k * c <= u64::MAX implies #[trigger] val(a.ns@, q, x) <= k * c by {
                        let d = val(a.ns@, q, u);
                        assert(0 <= d * c <= k * c) by (nonlinear_arith) requires 0 <= d <= k, 0 <= c;
                        vstd::arithmetic::div_mod::lemma_small_mod((d * c) as nat, 0x1_0000_0000_0000_0000);
                    }
                }
                return match k.checked_mul(c) { Some(m) => m, None => u64::MAX };
            },
            Node::Bin(Op::Shr, u, v) => {
                let j = match as_const(a, v) { Some(j) => j, None => return ub(a, x, 8) };
                if j >= 64 { return u64::MAX; }
                let k = bound(a, u, fuel - 1);
                proof {
                    lemma_node_bin(*a, x, Op::Shr, u, v);
                    lemma_node_const(*a, v, j);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, x) <= k >> j by {
                        let d = val(a.ns@, q, u);
                        lemma_shr_is(d, j);
                        assert(d <= k && j < 64 ==> d >> j <= k >> j) by (bit_vector);
                    }
                }
                return k >> j;
            },
            _ => {},
        }
    }
    ub(a, x, 8)
}

/// `Shr` in bits.
pub proof fn lemma_shr_is(v: u64, k: u64)
    requires k < 64,
    ensures op_val(Op::Shr, v, k) == v >> k,
{
    crate::tv_step_rot::lemma_shr_val(v, k);
    vstd::bits::lemma_u64_shr_is_div(v, k);
}

/// `y`, if `x` is `((y ^ 0x80) >> 7) - 1` with `y` below 256.
fn top_mask(a: &Arena, x: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(x),
    ensures r matches Some(y) ==> a.has(y) && forall|q: Rho| #[trigger] val(a.ns@, q, x) == (if val(a.ns@, q, y) >> 7 == 0 { 0 } else { u64::MAX })
        && val(a.ns@, q, y) >> 7 <= 1,
{
    let (s, m) = match a.ns[x] { Node::Bin(Op::Add, s, m) => (s, m), _ => return None };
    proof { lemma_node_bin(*a, x, Op::Add, s, m); assert(node_ok(a.ns@[x as int], x as int)); assert(node_ok(a.ns@[s as int], s as int)); }
    let (t, k) = match a.ns[s] { Node::Bin(Op::Shr, t, k) => (t, k), _ => return None };
    proof { lemma_node_bin(*a, s, Op::Shr, t, k); assert(node_ok(a.ns@[t as int], t as int)); }
    let (y, c) = match a.ns[t] { Node::Bin(Op::Xor, y, c) => (y, c), _ => return None };
    proof { lemma_node_bin(*a, t, Op::Xor, y, c); }
    match (as_const(a, m), as_const(a, k), as_const(a, c)) { (Some(0xffff_ffff_ffff_ffff), Some(7), Some(0x80)) => {}, _ => return None }
    if bound(a, y, 16) > 0xff { return None; }
    proof {
        lemma_node_const(*a, m, u64::MAX);
        lemma_node_const(*a, k, 7);
        lemma_node_const(*a, c, 0x80);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == (if val(a.ns@, q, y) >> 7 == 0 { 0 } else { u64::MAX }) && val(a.ns@, q, y) >> 7 <= 1 by {
            let v = val(a.ns@, q, y);
            assert(v <= 0xff);
            lemma_shr_is(v ^ 0x80, 7);
            assert(v <= 0xff ==> v >> 7 <= 1 && (v ^ 0x80) >> 7 == 1 - (v >> 7)) by (bit_vector);
        }
    }
    Some(y)
}

/// `(y >> 7) * c` for a `y` as from `top_mask`.
fn top_times(a: &mut Arena, y: usize, c: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(y), forall|q: Rho| #[trigger] val(old(a).ns@, q, y) >> 7 <= 1,
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == if val(old(a).ns@, q, y) >> 7 == 0 { 0 } else { c },
{
    let ghost a0 = *a;
    let s = bit_of(a, y, 7, 16);
    let ghost a1 = *a;
    let r = bin_c(a, Op::Mul, s, c, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == if val(a0.ns@, q, y) >> 7 == 0 { 0 } else { c } by {
            let v = val(a0.ns@, q, y);
            assert(v >> 7 <= 1 ==> (v >> 7) & 1 == v >> 7) by (bit_vector);
            assert(val(a1.ns@, q, s) == v >> 7);
            assert(0 * c == 0 && 1 * c == c) by (nonlinear_arith);
        }
    }
    r
}

pub open spec fn bit(v: u64, j: u64) -> u64 { (v >> j) & 1 }

/// The log2 of a power of two.
pub fn log2(c: u64) -> (r: Option<u64>)
    ensures r matches Some(k) ==> k < 64 && c == 1u64 << k,
{
    let mut k: u64 = 0;
    while k < 64
        decreases 64 - k,
    {
        if 1u64 << k == c { return Some(k); }
        k += 1;
    }
    None
}

/// `v`'s bits below `8 * n` are those of its value modulo `bmod(n)`.
proof fn lemma_bit_low(v: u64, w: u64, j: u64, n: u8)
    requires n == 1 || n == 2 || n == 4, j < 8 * n, v as nat % bmod(n) == w as nat % bmod(n),
    ensures bit(v, j) == bit(w, j),
{
    assert(j < 8 && v % 0x100 == w % 0x100 ==> (v >> j) & 1 == (w >> j) & 1) by (bit_vector);
    assert(j < 16 && v % 0x1_0000 == w % 0x1_0000 ==> (v >> j) & 1 == (w >> j) & 1) by (bit_vector);
    assert(j < 32 && v % 0x1_0000_0000 == w % 0x1_0000_0000 ==> (v >> j) & 1 == (w >> j) & 1) by (bit_vector);
}

/// Bit `j` of `x` is 0.
fn nil(a: &Arena, x: usize, j: u64) -> (r: bool)
    requires a.wf(), a.has(x), j < 64,
    ensures r ==> forall|q: Rho| bit(#[trigger] val(a.ns@, q, x), j) == 0,
{
    let m = bound(a, x, 16);
    if m >> j == 0 {
        proof { assert forall|q: Rho| bit(#[trigger] val(a.ns@, q, x), j) == 0 by { let d = val(a.ns@, q, x); assert(d <= m && m >> j == 0 && j < 64 ==> (d >> j) & 1 == 0) by (bit_vector); } }
        return true;
    }
    if j == 0 && crate::ef_taken::even(a, x, 8) {
        proof { assert forall|q: Rho| bit(#[trigger] val(a.ns@, q, x), j) == 0 by { let d = val(a.ns@, q, x); assert(d & 1 == 0 ==> (d >> 0) & 1 == 0) by (bit_vector); } }
        return true;
    }
    false
}

/// Bit `j` of `x`.
pub fn bit_of(a: &mut Arena, x: usize, j: u64, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(x), j < 64,
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == bit(val(old(a).ns@, q, x), j),
    decreases fuel,
{
    let ghost a0 = *a;
    let ghost x0 = x;
    let x = if j < 8 { crate::tv_simp::strip(a, 1, x, 4) } else if j < 16 { crate::tv_simp::strip(a, 2, x, 4) } else if j < 32 { crate::tv_simp::strip(a, 4, x, 4) } else { x };
    proof {
        lemma_ext(a0, a0);
        assert(node_ok(a.ns@[x as int], x as int));
        assert forall|q: Rho| #[trigger] bit(val(a0.ns@, q, x), j) == bit(val(a0.ns@, q, x0), j) by {
            let (v, w) = (val(a0.ns@, q, x), val(a0.ns@, q, x0));
            if j < 8 { lemma_bit_low(v, w, j, 1); } else if j < 16 { lemma_bit_low(v, w, j, 2); } else if j < 32 { lemma_bit_low(v, w, j, 4); }
        }
    }
    if fuel > 0 {
        match a.ns[x] {
            Node::Bin(Op::Shr, z, h) => {
                if let Some(h1) = as_const(a, h) {
                    if h1 < 64 && h1 + j < 64 {
                        proof {
                            lemma_node_bin(*a, x, Op::Shr, z, h);
                            lemma_node_const(*a, h, h1);
                            assert forall|q: Rho| #[trigger] bit(val(a0.ns@, q, z), (h1 + j) as u64) == bit(val(a0.ns@, q, x0), j) by {
                                let v = val(a0.ns@, q, z);
                                lemma_shr_is(v, h1);
                                lemma_shr_shr(v, h1, j);
                                assert(bit(val(a0.ns@, q, x), j) == bit(val(a0.ns@, q, x0), j));
                            }
                        }
                        return bit_of(a, z, h1 + j, fuel - 1);
                    }
                }
            },
            Node::Bin(Op::Mul, z, m) => {
                if let Some(c) = as_const(a, m) {
                    if let Some(k) = log2(c) {
                        if k <= j {
                            proof {
                                lemma_node_bin(*a, x, Op::Mul, z, m);
                                lemma_node_const(*a, m, c);
                                assert forall|q: Rho| #[trigger] bit(val(a0.ns@, q, z), (j - k) as u64) == bit(val(a0.ns@, q, x0), j) by {
                                    let v = val(a0.ns@, q, z);
                                    lemma_mul_bits(v, k);
                                    assert(k <= j < 64 ==> ((v << k) >> j) & 1 == (v >> sub(j, k)) & 1) by (bit_vector);
                                    assert(bit(val(a0.ns@, q, x), j) == bit(val(a0.ns@, q, x0), j));
                                }
                            }
                            return bit_of(a, z, j - k, fuel - 1);
                        }
                    }
                }
            },
            Node::Bin(Op::Xor, u, v) => {
                let m = bound(a, v, 16);
                if m >> j == 0 {
                    proof {
                        lemma_node_bin(*a, x, Op::Xor, u, v);
                        assert forall|q: Rho| #[trigger] bit(val(a0.ns@, q, u), j) == bit(val(a0.ns@, q, x0), j) by {
                            let (c, d) = (val(a0.ns@, q, u), val(a0.ns@, q, v));
                            assert(d <= m && m >> j == 0 && j < 64 ==> ((c ^ d) >> j) & 1 == (c >> j) & 1) by (bit_vector);
                            assert(bit(val(a0.ns@, q, x), j) == bit(val(a0.ns@, q, x0), j));
                        }
                    }
                    return bit_of(a, u, j, fuel - 1);
                }
                let m = bound(a, u, 16);
                if m >> j == 0 {
                    proof {
                        lemma_node_bin(*a, x, Op::Xor, u, v);
                        assert forall|q: Rho| #[trigger] bit(val(a0.ns@, q, v), j) == bit(val(a0.ns@, q, x0), j) by {
                            let (c, d) = (val(a0.ns@, q, u), val(a0.ns@, q, v));
                            assert(c <= m && m >> j == 0 && j < 64 ==> ((c ^ d) >> j) & 1 == (d >> j) & 1) by (bit_vector);
                            assert(bit(val(a0.ns@, q, x), j) == bit(val(a0.ns@, q, x0), j));
                        }
                    }
                    return bit_of(a, v, j, fuel - 1);
                }
            },
            Node::Bin(Op::Or, u, v) => {
                if nil(a, v, j) {
                    proof {
                        lemma_node_bin(*a, x, Op::Or, u, v);
                        assert forall|q: Rho| #[trigger] bit(val(a0.ns@, q, u), j) == bit(val(a0.ns@, q, x0), j) by {
                            let (c, d) = (val(a0.ns@, q, u), val(a0.ns@, q, v));
                            assert(bit(val(a0.ns@, q, v), j) == 0);
                            assert((d >> j) & 1 == 0 && j < 64 ==> ((c | d) >> j) & 1 == (c >> j) & 1) by (bit_vector);
                            assert(bit(val(a0.ns@, q, x), j) == bit(val(a0.ns@, q, x0), j));
                        }
                    }
                    return bit_of(a, u, j, fuel - 1);
                }
                if nil(a, u, j) {
                    proof {
                        lemma_node_bin(*a, x, Op::Or, u, v);
                        assert forall|q: Rho| #[trigger] bit(val(a0.ns@, q, v), j) == bit(val(a0.ns@, q, x0), j) by {
                            let (c, d) = (val(a0.ns@, q, u), val(a0.ns@, q, v));
                            assert(bit(val(a0.ns@, q, u), j) == 0);
                            assert((c >> j) & 1 == 0 && j < 64 ==> ((c | d) >> j) & 1 == (d >> j) & 1) by (bit_vector);
                            assert(bit(val(a0.ns@, q, x), j) == bit(val(a0.ns@, q, x0), j));
                        }
                    }
                    return bit_of(a, v, j, fuel - 1);
                }
            },
            _ => {},
        }
    }
    let s = bin_c(a, Op::Shr, x, j, 8);
    let ghost a1 = *a;
    let b = bound(a, s, 16);
    proof {
        lemma_ext(a0, a1);
        assert forall|q: Rho| #[trigger] val(a1.ns@, q, s) & 1 == bit(val(a0.ns@, q, x0), j) by {
            lemma_shr_is(val(a0.ns@, q, x), j);
            assert(bit(val(a0.ns@, q, x), j) == bit(val(a0.ns@, q, x0), j));
        }
    }
    if b <= 1 {
        proof {
            assert forall|q: Rho| #[trigger] val(a1.ns@, q, s) == bit(val(a0.ns@, q, x0), j) by {
                let v = val(a1.ns@, q, s);
                assert(v <= 1 ==> v & 1 == v) by (bit_vector);
                assert(v & 1 == bit(val(a0.ns@, q, x0), j));
            }
        }
        return s;
    }
    let r = bin_c(a, Op::And, s, 1, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == bit(val(a0.ns@, q, x0), j) by { assert(val(a1.ns@, q, s) & 1 == bit(val(a0.ns@, q, x0), j)); }
    }
    r
}

proof fn lemma_shr_shr(v: u64, h: u64, j: u64)
    requires h + j < 64,
    ensures (v >> h) >> j == v >> ((h + j) as u64),
{
    vstd::bits::lemma_u64_shr_is_div(v, h);
    vstd::bits::lemma_u64_shr_is_div(v >> h, j);
    vstd::bits::lemma_u64_shr_is_div(v, (h + j) as u64);
    vstd::arithmetic::power2::lemma_pow2_adds(h as nat, j as nat);
    vstd::arithmetic::power2::lemma_pow2_pos(h as nat);
    vstd::arithmetic::power2::lemma_pow2_pos(j as nat);
    vstd::arithmetic::div_mod::lemma_div_denominator(v as int, pow2(h as nat) as int, pow2(j as nat) as int);
}

pub proof fn lemma_mul_bits(v: u64, k: u64)
    requires k < 64,
    ensures op_val(Op::Mul, v, 1u64 << k) == v << k,
{
    if k == 0 {
        assert(1u64 << 0 == 1 && v << 0 == v) by (bit_vector);
        assert(v * 1 == v);
        return;
    }
    crate::tv_step_rot::lemma_shl64(v, k);
    crate::tv_step_rot::lemma_shl64(1, k);
    vstd::arithmetic::power2::lemma_pow2_strictly_increases(k as nat, 64);
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::div_mod::lemma_small_mod(pow2(k as nat), 0x1_0000_0000_0000_0000);
}

/// `x` is `z * 2^m`, of which no bit is lost, and up to `b` more, which is below `2^m`.
pub open spec fn tops(ns: Seq<Node>, x: usize, z: usize, m: u64, b: u64) -> bool {
    m < 64 && b >> m == 0 && forall|q: Rho| #[trigger] val(ns, q, x) >= val(ns, q, z) << m && val(ns, q, z) <= 0xffff_ffff_ffff_ffffu64 >> m && val(ns, q, x) - (val(ns, q, z) << m) <= b
}

/// The part of the sum `x` that is above all the others: LLVM gathers a word from its bytes, and shifts it down again.
fn above(a: &Arena, x: usize, fuel: u8) -> (r: Option<(usize, u64, u64)>)
    requires a.wf(), a.has(x),
    ensures r matches Some((z, m, b)) ==> a.has(z) && tops(a.ns@, x, z, m, b),
    decreases fuel,
{
    if fuel == 0 { return None; }
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (op, u, v) = match a.ns[x] { Node::Bin(op, u, v) => (op, u, v), _ => return None };
    match op {
        Op::Mul => {
            let c = as_const(a, v)?;
            let m = log2(c)?;
            if bound(a, u, 16) > 0xffff_ffff_ffff_ffff >> m { return None; }
            proof {
                lemma_node_bin(*a, x, Op::Mul, u, v);
                lemma_node_const(*a, v, c);
                assert(0u64 >> m == 0) by (bit_vector);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == val(a.ns@, q, u) << m by { lemma_mul_bits(val(a.ns@, q, u), m); }
            }
            return Some((u, m, 0));
        },
        Op::Add | Op::Or => {},
        _ => return None,
    }
    proof { lemma_node_bin(*a, x, op, u, v); }
    if let Some((z, m, b)) = above(a, u, fuel - 1) {
        if let Some(c) = b.checked_add(bound(a, v, 16)) { if c >> m == 0 { proof { lemma_tops(a.ns@, x, op, u, v, z, m, b, c); } return Some((z, m, c)); } }
    }
    if let Some((z, m, b)) = above(a, v, fuel - 1) {
        if let Some(c) = b.checked_add(bound(a, u, 16)) { if c >> m == 0 { proof { lemma_op_swap(op); lemma_tops(a.ns@, x, op, v, u, z, m, b, c); } return Some((z, m, c)); } }
    }
    None
}

proof fn lemma_op_swap(op: Op)
    requires op == Op::Add || op == Op::Or,
    ensures forall|c: u64, d: u64| #[trigger] op_val(op, c, d) == op_val(op, d, c),
{
    assert forall|c: u64, d: u64| #[trigger] op_val(op, c, d) == op_val(op, d, c) by { assert(c | d == d | c) by (bit_vector); }
}

proof fn lemma_tops(ns: Seq<Node>, x: usize, op: Op, u: usize, v: usize, z: usize, m: u64, b: u64, c: u64)
    requires tops(ns, u, z, m, b), op == Op::Add || op == Op::Or, forall|q: Rho| #[trigger] val(ns, q, x) == op_val(op, val(ns, q, u), val(ns, q, v)), b <= c, forall|q: Rho| #[trigger] val(ns, q, v) <= c - b, c >> m == 0,
    ensures tops(ns, x, z, m, c),
{
    assert forall|q: Rho| #[trigger] val(ns, q, x) >= val(ns, q, z) << m && val(ns, q, z) <= 0xffff_ffff_ffff_ffffu64 >> m && val(ns, q, x) - (val(ns, q, z) << m) <= c by {
        let (t, w) = (val(ns, q, z) << m, val(ns, q, v));
        let r = (val(ns, q, u) - t) as u64;
        assert(val(ns, q, u) >= t);
        assert(val(ns, q, x) == op_val(op, val(ns, q, u), w));
        lemma_put_low(val(ns, q, z), t, m, r, w, c);
    }
}

proof fn lemma_put_low(z: u64, t: u64, m: u64, r: u64, w: u64, c: u64)
    requires m < 64, t == z << m, z <= 0xffff_ffff_ffff_ffffu64 >> m, r + w <= c, c >> m == 0,
    ensures t + r + w <= 0xffff_ffff_ffff_ffff, t <= ((t + r) as u64 | w), ((t + r) as u64 | w) - t <= c,
{
    let k = sub(1u64 << m, 1);
    assert(k & add(k, 1) == 0 && c <= k && t & k == 0) by (bit_vector) requires m < 64, t == z << m, c >> m == 0, k == sub(1u64 << m, 1);
    assert(t <= sub(0xffff_ffff_ffff_ffff, k)) by (bit_vector) requires t & k == 0;
    let s = (t + r) as u64;
    assert(s == add(t, r));
    assert(t <= s | w && sub(s | w, t) <= add(r, w)) by (bit_vector) requires s == add(t, r), t & k == 0, k & add(k, 1) == 0, r <= k, w <= k, add(r, w) <= k, r <= add(r, w);
}

/// Shifted down past what is below, only the part above is left.
proof fn lemma_beside(c: u64, x: u64, b: u64, m: u64, j: u64)
    requires m <= j < 64, c <= 0xffff_ffff_ffff_ffffu64 >> m, x >= c << m, x - (c << m) <= b, b >> m == 0,
    ensures x >> j == c >> ((j - m) as u64),
{
    let t = c << m;
    let d = (j - m) as u64;
    let y = (x - t) as u64;
    assert(y >> m == 0) by (bit_vector) requires y <= b, b >> m == 0;
    assert((c << m) >> m == c) by (bit_vector) requires m < 64, c <= 0xffff_ffff_ffff_ffffu64 >> m;
    assert(t & y == 0) by (bit_vector) requires m < 64, y >> m == 0, t == c << m;
    assert(add(t, y) == (t | y)) by (bit_vector) requires t & y == 0;
    assert(x == (t | y));
    assert((t | y) >> m == (t >> m) | (y >> m)) by (bit_vector) requires m < 64;
    assert(c | 0 == c) by (bit_vector);
    lemma_shr_shr(x, m, d);
}

/// The rules for a term `i = x >> c`; else `i`.
fn shr(a: &mut Arena, i: usize, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
    decreases fuel,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (x, k) = match a.ns[i] { Node::Bin(Op::Shr, x, k) => (x, k), _ => return i };
    let j = match as_const(a, k) { Some(j) => j, None => return i };
    proof { lemma_node_bin(*a, i, Op::Shr, x, k); lemma_node_const(*a, k, j); assert(node_ok(a.ns@[x as int], x as int)); }
    if j >= 64 { return i; }
    if bound(a, i, 16) <= 1 {
        let r = bit_of(a, x, j, 16);
        proof {
            assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                lemma_shr_is(val(a0.ns@, q, x), j);
                let v = val(a0.ns@, q, i);
                assert(v <= 1 ==> v & 1 == v) by (bit_vector);
            }
        }
        return r;
    }
    if fuel == 0 { return i; }
    if let Node::Bin(Op::Shr, z, h) = a.ns[x] {
        let h1 = match as_const(a, h) { Some(h) => h, None => return i };
        if h1 >= 64 || h1 + j >= 64 { return i; }
        proof {
            lemma_node_bin(*a, x, Op::Shr, z, h);
            lemma_node_const(*a, h, h1);
            assert forall|q: Rho| #[trigger] val(a0.ns@, q, i) == op_val(Op::Shr, val(a0.ns@, q, z), (h1 + j) as u64) by {
                let v = val(a0.ns@, q, z);
                lemma_shr_is(v, h1);
                lemma_shr_is(v >> h1, j);
                lemma_shr_is(v, (h1 + j) as u64);
                lemma_shr_shr(v, h1, j);
            }
        }
        let s = bin_c(a, Op::Shr, z, h1 + j, 8);
        let ghost a1 = *a;
        let r = shr(a, s, fuel - 1);
        proof { lemma_ext_trans(a0, a1, *a); }
        return r;
    }
    if let Some((z, m, b)) = above(a, x, 12) {
        if m > j { return i; }
        proof {
            assert forall|q: Rho| #[trigger] val(a0.ns@, q, i) == op_val(Op::Shr, val(a0.ns@, q, z), (j - m) as u64) by {
                lemma_shr_is(val(a0.ns@, q, x), j);
                lemma_shr_is(val(a0.ns@, q, z), (j - m) as u64);
                assert(val(a0.ns@, q, x) >= val(a0.ns@, q, z) << m);
                lemma_beside(val(a0.ns@, q, z), val(a0.ns@, q, x), b, m, j);
            }
        }
        let s = bin_c(a, Op::Shr, z, j - m, 8);
        let ghost a1 = *a;
        let r = shr(a, s, fuel - 1);
        proof { lemma_ext_trans(a0, a1, *a); }
        return r;
    }
    i
}

/// `i` with the rules of this file at its topmost operation.
pub fn masks(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    match a.ns[i] {
        Node::Bin(Op::Shr, _, _) => shr(a, i, 8),
        Node::Bin(Op::Add, _, _) => crate::tv_rule_pair::pairs(a, i, 8),
        Node::Bin(Op::And, x, y) => {
            let c = match as_const(a, y) { Some(c) => c, None => return i };
            if c == 1 {
                let r = bit_of(a, x, 0, 16);
                proof {
                    lemma_node_bin(a0, i, Op::And, x, y);
                    lemma_node_const(a0, y, c);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                        let v = val(a0.ns@, q, x);
                        assert(v >> 0 == v) by (bit_vector);
                    }
                }
                return r;
            }
            let z = match top_mask(a, x) { Some(z) => z, None => return i };
            proof {
                lemma_node_bin(*a, i, Op::And, x, y);
                lemma_node_const(*a, y, c);
                assert forall|q: Rho| #[trigger] val(a0.ns@, q, z) >> 7 <= 1 by { let _ = val(a0.ns@, q, x); }
            }
            let r = top_times(a, z, c);
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                    let _ = val(a0.ns@, q, x);
                    assert(0u64 & c == 0 && 0xffff_ffff_ffff_ffffu64 & c == c) by (bit_vector);
                }
            }
            r
        },
        _ => i,
    }
}

/// `low(1, x)` for an `x` as in `top_mask`.
pub fn low_mask(a: &mut Arena, x: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x),
    ensures
        r is None ==> *final(a) == *old(a),
        r matches Some(r) ==> grew(*old(a), *final(a), r) && forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, x) as nat % 0x100,
{
    let ghost a0 = *a;
    let z = match top_mask(a, x) { Some(z) => z, None => return None };
    proof { assert forall|q: Rho| #[trigger] val(a0.ns@, q, z) >> 7 <= 1 by { let _ = val(a0.ns@, q, x); } }
    let r = top_times(a, z, 0xff);
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x) as nat % 0x100 by { let _ = val(a0.ns@, q, x); } }
    Some(r)
}

} // verus!
