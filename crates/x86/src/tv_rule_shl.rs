//! **Bytes of a word that has been shifted to the left**: `(x * 2^s) >> k`, cut to what lies above bit `k`, is those bytes of `x` at `k - s`. The length in bits that closes a hash is written
//! byte by byte by MIR, from `8 * len`; LLVM takes each byte from `len` itself.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `x` and `k - s`, for the term `(x * 2^s) >> k`; the number `k` too.
fn shifted(a: &Arena, t: usize) -> (r: Option<(usize, u64, u64)>)
    requires a.wf(), a.has(t),
    ensures
        r matches Some((x, d, k)) ==> a.has(x) && d <= k < 64
            && forall|q: Rho| #[trigger] val(a.ns@, q, t) == (val(a.ns@, q, x) << sub(k, d)) >> k,
{
    let (m, c) = match a.ns[t] { Node::Bin(Op::Shr, m, c) => (m, c), _ => return None };
    let k = as_const(a, c)?;
    proof { lemma_node_bin(*a, t, Op::Shr, m, c); lemma_node_const(*a, c, k); }
    let (x, p) = match a.ns[m] { Node::Bin(Op::Mul, x, p) => (x, p), _ => return None };
    let z = as_const(a, p)?;
    proof { lemma_node_bin(*a, m, Op::Mul, x, p); lemma_node_const(*a, p, z); }
    let s = crate::tv_rule_msk::log2(z)?;
    if k >= 64 || s > k { return None; }
    let d = k - s;
    proof {
        assert(sub(k, d) == s);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == (val(a.ns@, q, x) << sub(k, d)) >> k by {
            let _ = (val(a.ns@, q, m), val(a.ns@, q, c), val(a.ns@, q, p));
            crate::tv_rule_msk::lemma_mul_bits(val(a.ns@, q, x), s);
            crate::tv_dshv::lemma_shl_bits(val(a.ns@, q, m), k);
        }
    }
    Some((x, d, k))
}

proof fn lemma_twice(y: u64, s: u64, d: u64)
    requires s + d < 64,
    ensures (y >> s) >> d == y >> add(s, d),
{
    use vstd::arithmetic::power2::*;
    vstd::bits::lemma_u64_shr_is_div(y, s);
    vstd::bits::lemma_u64_shr_is_div(y >> s, d);
    vstd::bits::lemma_u64_shr_is_div(y, (s + d) as u64);
    lemma_pow2_pos(s as nat);
    lemma_pow2_pos(d as nat);
    lemma_pow2_adds(s as nat, d as nat);
    vstd::arithmetic::div_mod::lemma_div_denominator(y as int, pow2(s as nat) as int, pow2(d as nat) as int);
}

/// The one shift undoes a part of the other: what is left of `x` loses the bits at its top only.
proof fn lemma_top(x: u64, d: u64, k: u64)
    requires d <= k < 64,
    ensures (x << sub(k, d)) >> k == (x >> d) & (0xffff_ffff_ffff_ffffu64 >> k),
{
    let (s, m) = (sub(k, d), 0xffff_ffff_ffff_ffffu64);
    lemma_twice(x << s, s, d);
    lemma_twice(m, s, d);
    assert((x << s) >> s == x & (m >> s)) by (bit_vector) requires m == 0xffff_ffff_ffff_ffffu64;
    let w = m >> s;
    assert((x & w) >> d == (x >> d) & (w >> d)) by (bit_vector);
}

proof fn lemma_mask(y: u64, k: u64, n: u8)
    requires n == 1 && k <= 56 || n == 2 && k <= 48 || n == 4 && k <= 32,
    ensures (y & (0xffff_ffff_ffff_ffffu64 >> k)) as nat % bmod(n) == y as nat % bmod(n), k == 64 - 8 * n ==> y & (0xffff_ffff_ffff_ffffu64 >> k) < bmod(n),
{
    if n == 1 {
        assert((y & (0xffff_ffff_ffff_ffffu64 >> k)) % 0x100 == y % 0x100) by (bit_vector) requires k <= 56;
        assert(k == 56 ==> y & (0xffff_ffff_ffff_ffffu64 >> k) < 0x100) by (bit_vector);
    } else if n == 2 {
        assert((y & (0xffff_ffff_ffff_ffffu64 >> k)) % 0x1_0000 == y % 0x1_0000) by (bit_vector) requires k <= 48;
        assert(k == 48 ==> y & (0xffff_ffff_ffff_ffffu64 >> k) < 0x1_0000) by (bit_vector);
    } else {
        assert((y & (0xffff_ffff_ffff_ffffu64 >> k)) % 0x1_0000_0000 == y % 0x1_0000_0000) by (bit_vector) requires k <= 32;
        assert(k == 32 ==> y & (0xffff_ffff_ffff_ffffu64 >> k) < 0x1_0000_0000) by (bit_vector);
    }
}

proof fn lemma_narrow(x: u64, k: u64, n: u8, m: u8)
    requires n == 1 && m == 2 && k <= 8 || n == 1 && m == 4 && k <= 24 || n == 2 && m == 4 && k <= 16,
    ensures (((x as nat % bmod(m)) as u64) >> k) as nat % bmod(n) == (x >> k) as nat % bmod(n),
{
    if m == 2 {
        assert(((x % 0x1_0000) >> k) % 0x100 == (x >> k) % 0x100) by (bit_vector) requires k <= 8;
    } else if n == 1 {
        assert(((x % 0x1_0000_0000) >> k) % 0x100 == (x >> k) % 0x100) by (bit_vector) requires k <= 24;
    } else {
        assert(((x % 0x1_0000_0000) >> k) % 0x1_0000 == (x >> k) % 0x1_0000) by (bit_vector) requires k <= 16;
    }
}

/// `i`, or, for the low bytes of `x >> k` where only the lower half of `x` is shifted, the same of all of `x`: they come from the lower half.
fn narrow(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (n, t) = match a.ns[i] { Node::Low(n, t) => (n, t), _ => return i };
    let (h, c) = match a.ns[t] { Node::Bin(Op::Shr, h, c) => (h, c), _ => return i };
    let k = match as_const(a, c) { Some(k) => k, None => return i };
    proof { lemma_node_bin(*a, t, Op::Shr, h, c); lemma_node_const(*a, c, k); assert(node_ok(a.ns@[h as int], h as int)); }
    let (m, x) = match a.ns[h] { Node::Low(m, x) => (m, x), _ => return i };
    if !(n == 1 && m == 2 && k <= 8 || n == 1 && m == 4 && k <= 24 || n == 2 && m == 4 && k <= 16) { return i; }
    let y = bin_c(a, Op::Shr, x, k, 8);
    let ghost a1 = *a;
    let r = low(a, n, y);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            let _ = (val(a1.ns@, q, y), val(a0.ns@, q, t), val(a0.ns@, q, c));
            crate::tv_dshv::lemma_shl_bits(val(a0.ns@, q, x), k);
            crate::tv_dshv::lemma_shl_bits(val(a0.ns@, q, h), k);
            lemma_narrow(val(a0.ns@, q, x), k, n, m);
            assert(val(a0.ns@, q, i) == (val(a0.ns@, q, t) as nat % bmod(n)) as u64);
            assert(val(a0.ns@, q, h) == (val(a0.ns@, q, x) as nat % bmod(m)) as u64);
        }
    }
    r
}

/// `i`, or the bytes that it is of the word before the shift.
pub fn shl(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    let j = narrow(a, i);
    let ghost a1 = *a;
    let r = back(a, j);
    proof { lemma_ext_trans(a0, a1, *a); assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by { let _ = val(a1.ns@, q, j); } }
    r
}

/// The same for a shift to the left and back.
fn back(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (n, t) = match a.ns[i] {
        Node::Low(n, t) => (n, t),
        Node::Bin(Op::Shr, _, c) => match as_const(a, c) { Some(56) => (1, i), Some(48) => (2, i), Some(32) => (4, i), _ => return i },
        _ => return i,
    };
    let (x, d, k) = match shifted(a, t) { Some(r) => r, None => return i };
    if matches!(a.ns[i], Node::Bin(..)) && k != 64 - 8 * n as u64 { return i; }
    if !(n == 1 && k <= 56 || n == 2 && k <= 48 || n == 4 && k <= 32) || d == k { return i; }
    let y = bin_c(a, Op::Shr, x, d, 8);
    let ghost a1 = *a;
    let r = low(a, n, y);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            let _ = (val(a1.ns@, q, y), val(a0.ns@, q, t));
            crate::tv_dshv::lemma_shl_bits(val(a0.ns@, q, x), d);
            lemma_top(val(a0.ns@, q, x), d, k);
            lemma_mask(val(a0.ns@, q, x) >> d, k, n);
            if a0.ns@[i as int] is Low { assert(val(a0.ns@, q, i) == (val(a0.ns@, q, t) as nat % bmod(n)) as u64); }
        }
    }
    r
}

} // verus!
