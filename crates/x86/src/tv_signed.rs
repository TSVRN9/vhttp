//! **A signed comparison with a constant, as the flags have it** (docs/x86/calls.md §2.4a): `8 * n + 0x1e3 < 0x243` is a check that the machine has made, and the next lap's `8 * n + 0x1e4 < 0x243` it asks as
//! `8 * n > 0x5e`, signed. That is never so: 0x5f is no multiple of 8. `sum` finds between which signed numbers the facts have a term, and `less` what the flags' term says then.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// SF ^ OF after `x - k`.
proof fn lemma_flags(x: u64, k: u64, r: u64)
    requires r == wrap(x - k),
    ensures op_val(Op::Xor, op_val(Op::Shr, r, 63), op_val(Op::Shr, (x ^ k) & (x ^ r), 63)) == b2u(s64(x) < s64(k)),
{
    let m = (x ^ k) & (x ^ r);
    let h = 0x8000_0000_0000_0000u64;
    vstd::bits::lemma_u64_shr_is_div(r, 63);
    vstd::bits::lemma_u64_shr_is_div(m, 63);
    crate::tv_bits::lemma_s64(x);
    crate::tv_bits::lemma_s64(k);
    let z = 0x1_0000_0000_0000_0000int;
    if x < k {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(x - k, z);
        vstd::arithmetic::div_mod::lemma_small_mod((x - k + z) as nat, z as nat);
        let e = (k - x) as u64;
        assert(!e == u64::MAX - e) by { assert(!e == sub(0xffff_ffff_ffff_ffff, e)) by (bit_vector); }
        assert((r >> 63) ^ (((x ^ k) & (x ^ r)) >> 63) == if (x ^ h) < (k ^ h) { 1u64 } else { 0u64 }) by (bit_vector) requires e == sub(k, x), x < k, r == add(!e, 1), h == 0x8000_0000_0000_0000u64;
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod((x - k) as nat, z as nat);
        assert((r >> 63) ^ (((x ^ k) & (x ^ r)) >> 63) == if (x ^ h) < (k ^ h) { 1u64 } else { 0u64 }) by (bit_vector) requires r == sub(x, k), k <= x, h == 0x8000_0000_0000_0000u64;
    }
}

/// `x + c < m` puts `x` between `-c` and `m - c`, signed.
proof fn lemma_moved(x: u64, c: u64, m: u64)
    requires c < 0x4000_0000_0000_0000, m < 0x4000_0000_0000_0000, wrap(x + c) < m,
    ensures -c <= s64(x) < m - c,
{
    if x + c >= 0x1_0000_0000_0000_0000 {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(x + c - 0x1_0000_0000_0000_0000, 0x1_0000_0000_0000_0000);
        vstd::arithmetic::div_mod::lemma_small_mod((x + c - 0x1_0000_0000_0000_0000) as nat, 0x1_0000_0000_0000_0000);
    } else { vstd::arithmetic::div_mod::lemma_small_mod((x + c) as nat, 0x1_0000_0000_0000_0000); }
}

/// A multiple of 8 is one around the end of the numbers too, and signed.
proof fn lemma_eighths(z: u64, c: u64, h: int)
    requires c % 8 == 0, 0 <= h, s64(wrap(z * c)) <= h,
    ensures s64(wrap(z * c)) <= h - h % 8,
{
    let (m, d, e) = (0x1_0000_0000_0000_0000int, c as int / 8, z * c / 0x1_0000_0000_0000_0000int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(z * c, m);
    vstd::arithmetic::div_mod::lemma_mod_bound(z * c, m);
    let x = wrap(z * c) as int;
    assert(z * c == 8 * (z * d)) by (nonlinear_arith) requires c == 8 * d;
    assert(x == 8 * (z * d - 0x2000_0000_0000_0000 * e));
}

/// Between which numbers the facts have `x`, signed.
fn sum(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: Option<(i128, i128)>)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures r matches Some((lo, hi)) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> lo <= s64(#[trigger] val(a.ns@, q, x)) <= hi,
{
    let mut r: Option<(i128, i128)> = None;
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(), a.wf(), a.has(x), facts_in(a.ns@, fs@), r matches Some((lo, hi)) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> lo <= s64(#[trigger] val(a.ns@, q, x)) <= hi,
        decreases fs.len() - k,
    {
        let f = fs[k];
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        k += 1;
        if f.v != 1 { continue; }
        let (u, w) = match a.ns[f.t] { Node::Bin(Op::Lt, u, w) => (u, w), _ => continue };
        proof { lemma_node_bin(*a, f.t, Op::Lt, u, w); }
        let (z, cn) = match a.ns[u] { Node::Bin(Op::Add, z, cn) => (z, cn), _ => continue };
        proof { lemma_node_bin(*a, u, Op::Add, z, cn); }
        if z != x { continue; }
        let (Some(m), Some(c)) = (as_const(a, w), as_const(a, cn)) else { continue };
        if m >= 0x4000_0000_0000_0000 || c >= 0x4000_0000_0000_0000 { continue; }
        let (l, h) = (0 - c as i128, m as i128 - 1 - c as i128);
        proof {
            lemma_node_const(*a, w, m);
            lemma_node_const(*a, cn, c);
            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies l <= s64(#[trigger] val(a.ns@, q, x)) <= h by {
                assert(val(a.ns@, q, fs@[k - 1].t) == 1);
                assert(val(a.ns@, q, u) == wrap(val(a.ns@, q, x) + c));
                lemma_moved(val(a.ns@, q, x), c, m);
            }
        }
        r = Some(match r { Some((lo, hi)) => (if l > lo { l } else { lo }, if h < hi { h } else { hi }), None => (l, h) });
    }
    let (lo, hi) = r?;
    if let Node::Bin(Op::Mul, z, cn) = a.ns[x] {
        proof { lemma_node_bin(*a, x, Op::Mul, z, cn); }
        if let Some(c) = as_const(a, cn) {
            if c % 8 == 0 && 0 <= hi {
                proof {
                    lemma_node_const(*a, cn, c);
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies lo <= s64(#[trigger] val(a.ns@, q, x)) <= hi - hi % 8 by { assert(val(a.ns@, q, x) == wrap(val(a.ns@, q, z) * c)); assert(s64(val(a.ns@, q, x)) <= hi); lemma_eighths(val(a.ns@, q, z), c, hi as int); }
                }
                return Some((lo, hi - hi % 8));
            }
        }
    }
    Some((lo, hi))
}

/// `t` is `x ^ y`: `y`.
fn beside(a: &Arena, t: usize, x: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(t),
    ensures r matches Some(y) ==> y < t && forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, x) ^ val(a.ns@, q, y),
{
    let (u, v) = match a.ns[t] { Node::Bin(Op::Xor, u, v) => (u, v), _ => return None };
    proof { lemma_node_bin(*a, t, Op::Xor, u, v); assert(forall|x: u64, y: u64| x ^ y == y ^ x) by (bit_vector); }
    if u == x { Some(v) } else if v == x { Some(u) } else { None }
}

/// The value of `x >> 63` for its `x`.
fn sign_of(a: &Arena, t: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(t),
    ensures r matches Some(x) ==> x < t && forall|q: Rho| #[trigger] val(a.ns@, q, t) == op_val(Op::Shr, val(a.ns@, q, x), 63),
{
    let (x, n) = match a.ns[t] { Node::Bin(Op::Shr, x, n) => (x, n), _ => return None };
    proof { lemma_node_bin(*a, t, Op::Shr, x, n); }
    if as_const(a, n)? != 63 { return None; }
    proof { lemma_node_const(*a, n, 63); }
    Some(x)
}

/// `c` is `x < k`, signed: `x` and `k`.
fn split(a: &Arena, c: usize) -> (r: Option<(usize, u64)>)
    requires a.wf(), a.has(c),
    ensures r matches Some((x, k)) ==> a.has(x) && forall|q: Rho| #[trigger] val(a.ns@, q, c) == b2u(s64(val(a.ns@, q, x)) < s64(k)),
{
    hide(op_val);
    let (s, o) = match a.ns[c] { Node::Bin(Op::Xor, s, o) => (s, o), _ => return None };
    proof { lemma_node_bin(*a, c, Op::Xor, s, o); }
    let (r, m) = (sign_of(a, s)?, sign_of(a, o)?);
    let (x, kn) = match a.ns[r] { Node::Bin(Op::Add, x, kn) => (x, kn), _ => return None };
    proof { lemma_node_bin(*a, r, Op::Add, x, kn); }
    let (u, v) = match a.ns[m] { Node::Bin(Op::And, u, v) => (u, v), _ => return None };
    proof { lemma_node_bin(*a, m, Op::And, u, v); }
    let (y, z) = (beside(a, u, x)?, beside(a, v, x)?);
    let (n, k) = (as_const(a, kn)?, as_const(a, y)?);
    if z != r || n != 0u64.wrapping_sub(k) { return None; }
    proof {
        lemma_node_const(*a, kn, n);
        lemma_node_const(*a, y, k);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, c) == b2u(s64(val(a.ns@, q, x)) < s64(k)) by {
            let (e, w) = (val(a.ns@, q, x), val(a.ns@, q, r));
            assert(w == wrap(e + n)) by { reveal(op_val); }
            assert(w == wrap(e - k)) by { if k > 0 { vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(e - k, 0x1_0000_0000_0000_0000); } }
            assert(val(a.ns@, q, m) == (e ^ k) & (e ^ w)) by { reveal(op_val); }
            lemma_flags(e, k, w);
        }
    }
    Some((x, k))
}

/// The value the facts give to such a comparison.
fn one(a: &Arena, fs: &Vec<Fact>, c: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(c), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, c) == v,
{
    let (x, k) = split(a, c)?;
    if k >= 0x8000_0000_0000_0000 { return None; }
    let (lo, hi) = sum(a, fs, x)?;
    if hi < k as i128 { Some(1) } else if lo >= k as i128 { Some(0) } else { None }
}

/// `x == k` or `x < k`, one of them: `x` is at most `k`.
fn up_to(a: &Arena, fs: &Vec<Fact>, e: usize, l: usize) -> (r: bool)
    requires a.wf(), a.has(e), a.has(l), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, e) | val(a.ns@, q, l) == 1 && val(a.ns@, q, l) | val(a.ns@, q, e) == 1,
{
    let (y, n) = match a.ns[e] { Node::Bin(Op::Eq, y, n) => (y, n), _ => return false };
    proof { lemma_node_bin(*a, e, Op::Eq, y, n); }
    let (Some((x, k)), Some(c)) = (split(a, l), as_const(a, n)) else { return false; };
    if x != y || c != k || k >= 0x8000_0000_0000_0000 { return false; }
    let Some((lo, hi)) = sum(a, fs, x) else { return false; };
    if hi > k as i128 { return false; }
    proof {
        lemma_node_const(*a, n, k);
        assert(0u64 | 1u64 == 1u64 && 1u64 | 1u64 == 1u64 && 1u64 | 0u64 == 1u64) by (bit_vector);
        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, e) | val(a.ns@, q, l) == 1 && val(a.ns@, q, l) | val(a.ns@, q, e) == 1 by {
            let v = val(a.ns@, q, x);
            assert(s64(v) <= hi);
            assert(val(a.ns@, q, l) == b2u(s64(v) < s64(k)));
        }
    }
    true
}

/// `x + d < m` where the facts bound `x`, signed: the check of the next lap.
fn next(a: &Arena, fs: &Vec<Fact>, c: usize, u: usize, w: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(c), facts_in(a.ns@, fs@), a.ns@[c as int] == Node::Bin(Op::Lt, u, w),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, c) == v,
{
    proof { lemma_node_bin(*a, c, Op::Lt, u, w); }
    let m = as_const(a, w)?;
    let (x, dn) = match a.ns[u] { Node::Bin(Op::Add, x, dn) => (x, dn), _ => return None };
    proof { lemma_node_bin(*a, u, Op::Add, x, dn); }
    let d = as_const(a, dn)?;
    if d >= 0x4000_0000_0000_0000 { return None; }
    // (only a multiple has more to say than its interval)
    if !matches!(a.ns[x], Node::Bin(Op::Mul, _, _)) { return None; }
    let (lo, hi) = sum(a, fs, x)?;
    let e = d as i128;
    if lo < 0 - e || hi >= 0x4000_0000_0000_0000 { return None; }
    proof {
        lemma_node_const(*a, w, m);
        lemma_node_const(*a, dn, d);
        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies lo + d <= #[trigger] val(a.ns@, q, u) <= hi + d by {
            let v = val(a.ns@, q, x);
            assert(val(a.ns@, q, u) == wrap(v + d));
            assert(lo <= s64(v) <= hi);
            let z = 0x1_0000_0000_0000_0000int;
            if v >= 0x8000_0000_0000_0000 { vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(v + d - z, z); }
            vstd::arithmetic::div_mod::lemma_small_mod((s64(v) + d) as nat, z as nat);
        }
    }
    let r = if hi + e < m as i128 { Some(1u64) } else if lo >= m as i128 - e { Some(0u64) } else { None };
    proof { if r is Some { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, c) == r->0 by { assert(lo + d <= val(a.ns@, q, u) <= hi + d); } } }
    r
}

/// Also of one that is asked together with whether the two are the same, and of what is not so.
pub fn less(a: &Arena, fs: &Vec<Fact>, c: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(c), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, c) == v,
    decreases c,
{
    match a.ns[c] {
        Node::Bin(Op::Xor, _, _) => one(a, fs, c),
        Node::Bin(Op::Lt, u, w) => next(a, fs, c, u, w),
        Node::Bin(Op::Eq, x, z) => {
            proof { lemma_node_bin(*a, c, Op::Eq, x, z); }
            if as_const(a, z)? != 0 { return None; }
            proof { lemma_node_const(*a, z, 0); }
            if !matches!(a.ns[x], Node::Bin(Op::Xor | Op::Or, _, _)) { return None; }
            let v = less(a, fs, x)?;
            Some(if v == 0 { 1 } else { 0 })
        },
        // (both are 0 or 1: the one that is 1 is the whole)
        Node::Bin(Op::Or, x, y) => {
            proof { lemma_node_bin(*a, c, Op::Or, x, y); }
            let e = matches!(a.ns[x], Node::Bin(Op::Eq, _, _));
            let (e, l) = if e { (x, y) } else { (y, x) };
            if !matches!(a.ns[e], Node::Bin(Op::Eq, _, _)) || !matches!(a.ns[l], Node::Bin(Op::Xor, _, _)) { return None; }
            if up_to(a, fs, e, l) { return Some(1); }
            if one(a, fs, l)? != 1 { return None; }
            proof {
                let (g, h) = match a.ns@[e as int] { Node::Bin(_, g, h) => (g, h), _ => (0usize, 0usize) };
                lemma_node_bin(*a, e, Op::Eq, g, h);
                assert(0u64 | 1u64 == 1u64 && 1u64 | 1u64 == 1u64 && 1u64 | 0u64 == 1u64) by (bit_vector);
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, c) == 1 by { assert(val(a.ns@, q, l) == 1); assert(val(a.ns@, q, e) == 0 || val(a.ns@, q, e) == 1); }
            }
            Some(1)
        },
        _ => None,
    }
}

} // verus!
