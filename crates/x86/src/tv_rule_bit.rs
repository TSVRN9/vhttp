//! **One bit of a word** (docs/x86/calls.md §2.4), in one form. MIR asks `(y & 2^k) != 0`, which is `((y & 2^k) == 0) == 0` here; compiled code shifts the bit down and masks it. And of a word in
//! memory it loads only the bytes that the mask keeps.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `x & c` of a load, where `c` keeps only its low `n` bytes: of the narrower load.
fn fewer(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (x, w) = match a.ns[i] { Node::Bin(Op::And, x, w) => (x, w), _ => return i };
    proof { lemma_node_bin(*a, i, Op::And, x, w); assert(node_ok(a.ns@[x as int], x as int)); }
    let c = match as_const(a, w) { Some(c) => c, None => return i };
    proof { lemma_node_const(*a, w, c); }
    let k = match a.ns[x] { Node::Load(k, _) => k, _ => return i };
    let n = if c <= 0xff { 1 } else if c <= 0xffff { 2 } else if c <= 0xffff_ffff { 4 } else { return i };
    if n >= k { return i; }
    let y = low(a, n, x);
    let ghost a1 = *a;
    let r = intern(a, Node::Bin(Op::And, y, w));
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_node_bin(*a, r, Op::And, y, w);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            lemma_ext_val(a1, *a, q, y);
            lemma_ext_val(a0, *a, q, w);
            let v = val(a0.ns@, q, x);
            assert(val(a0.ns@, q, w) == c);
            assert(c <= 0xff ==> (v % 0x100) & c == v & c) by (bit_vector);
            assert(c <= 0xffff ==> (v % 0x1_0000) & c == v & c) by (bit_vector);
            assert(c <= 0xffff_ffff ==> (v % 0x1_0000_0000) & c == v & c) by (bit_vector);
        }
    }
    r
}

/// The `k` with `c == 2^k`.
fn bit_of(c: u64) -> (r: Option<u64>)
    ensures r matches Some(k) ==> k < 64 && c == 1u64 << k,
{
    let mut k: u64 = 0;
    while k < 64
        invariant k <= 64,
        decreases 64 - k,
    {
        if c == 1u64 << k { return Some(k); }
        k += 1;
    }
    None
}

/// `t` is `x == 0`.
fn is_zero(a: &Arena, t: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(t),
    ensures r matches Some(x) ==> a.has(x) && x < t && forall|q: Rho| #[trigger] val(a.ns@, q, t) == b2u(val(a.ns@, q, x) == 0),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (x, z) = match a.ns[t] { Node::Bin(Op::Eq, x, z) => (x, z), _ => return None };
    if !matches!(as_const(a, z), Some(0)) { return None; }
    proof {
        lemma_node_bin(*a, t, Op::Eq, x, z);
        lemma_node_const(*a, z, 0);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == b2u(val(a.ns@, q, x) == 0) by { let _ = val(a.ns@, q, z); }
    }
    Some(x)
}

/// `((y & 2^k) == 0) == 0` as the bit `(y >> k) & 1`.
fn set(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let t = match is_zero(a, i) { Some(t) => t, None => return i };
    let x = match is_zero(a, t) { Some(x) => x, None => return i };
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (y, w) = match a.ns[x] { Node::Bin(Op::And, y, w) => (y, w), _ => return i };
    proof { lemma_node_bin(*a, x, Op::And, y, w); }
    let c = match as_const(a, w) { Some(c) => c, None => return i };
    proof { lemma_node_const(*a, w, c); }
    let k = match bit_of(c) { Some(k) => k, None => return i };
    let s = if k == 0 { y } else {
        let kk = konst(a, k);
        let ghost b = *a;
        let s = bin(a, Op::Shr, y, kk, 8);
        proof {
            lemma_ext_trans(a0, b, *a);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, s) == val(a0.ns@, q, y) >> k by {
                let v = val(a0.ns@, q, y);
                lemma_ext_val(a0, b, q, y);
                assert(val(b.ns@, q, kk) == k);
                vstd::bits::lemma_u64_shr_is_div(v, k);
                assert(k as nat % 64 == k);
            }
        }
        s
    };
    let ghost a1 = *a;
    proof {
        assert forall|q: Rho| #[trigger] val(a1.ns@, q, s) == val(a0.ns@, q, y) >> k by {
            let v = val(a0.ns@, q, y);
            assert(v >> 0u64 == v) by (bit_vector);
        }
    }
    let one = konst(a, 1);
    let ghost a2 = *a;
    let r = intern(a, Node::Bin(Op::And, s, one));
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_node_bin(*a, r, Op::And, s, one);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            lemma_ext_val(a1, *a, q, s);
            lemma_ext_val(a2, *a, q, one);
            let v = val(a0.ns@, q, y);
            let _ = (val(a0.ns@, q, i), val(a0.ns@, q, t), val(a0.ns@, q, x), val(a0.ns@, q, w));
            assert(val(a1.ns@, q, s) == v >> k);
            assert(k < 64 ==> ((v >> k) & 1 == 1 <==> v & (1u64 << k) != 0) && (v >> k) & 1 <= 1) by (bit_vector);
        }
    }
    r
}

/// `i` in the form that a test of a bit has.
pub fn bits(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    let x = set(a, i);
    let ghost a1 = *a;
    let r = fewer(a, x);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by { assert(val(a1.ns@, q, x) == val(a0.ns@, q, i)); }
    }
    r
}

/// `v` is `w` where bit `k` of `y` is set, and 0 where it is not.
pub open spec fn bit_at(v: u64, y: u64, k: u64, w: u64) -> bool { v == if (y >> k) & 1 == 1 { w } else { 0 } }

/// A bit of the low bytes is that of the word.
proof fn lemma_bit_low(v: u64, y: u64, n: u8, k: u64, w: u64)
    requires bit_at(v, (y as nat % bmod(n)) as u64, k, w), n == 1 || n == 2 || n == 4, k < 8 * n,
    ensures bit_at(v, y, k, w),
{
    assert(k < 8 ==> ((y % 0x100) >> k) & 1 == (y >> k) & 1) by (bit_vector);
    assert(k < 16 ==> ((y % 0x1_0000) >> k) & 1 == (y >> k) & 1) by (bit_vector);
    assert(k < 32 ==> ((y % 0x1_0000_0000) >> k) & 1 == (y >> k) & 1) by (bit_vector);
}

/// The top bit, shifted down, is the word shifted.
proof fn lemma_bit_top(y: u64, n: u8)
    requires n == 1 || n == 2 || n == 4,
    ensures bit_at(((y as nat % bmod(n)) as u64) >> (8 * n - 1) as u64, (y as nat % bmod(n)) as u64, (8 * n - 1) as u64, 1),
{
    assert(((y % 0x100) >> 7) <= 1) by (bit_vector);
    assert(((y % 0x1_0000) >> 15) <= 1) by (bit_vector);
    assert(((y % 0x1_0000_0000) >> 31) <= 1) by (bit_vector);
    let z = (y as nat % bmod(n)) as u64;
    let k = (8 * n - 1) as u64;
    let v = z >> k;
    assert(v <= 1 ==> v & 1 == v) by (bit_vector);
}

/// `t` shifted down, and how far.
fn down(a: &Arena, t: usize) -> (r: (usize, u64))
    requires a.wf(), a.has(t),
    ensures a.has(r.0), r.1 < 64, forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, r.0) >> r.1,
{
    proof {
        assert(node_ok(a.ns@[t as int], t as int));
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, t) >> 0u64 by { let v = val(a.ns@, q, t); assert(v >> 0u64 == v) by (bit_vector); }
    }
    let (x, s) = match a.ns[t] { Node::Bin(Op::Shr, x, s) => (x, s), _ => return (t, 0) };
    let c = match as_const(a, s) { Some(c) => c, None => return (t, 0) };
    if c >= 64 { return (t, 0); }
    proof {
        lemma_node_bin(*a, t, Op::Shr, x, s);
        lemma_node_const(*a, s, c);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, x) >> c by {
            assert(val(a.ns@, q, s) == c);
            vstd::bits::lemma_u64_shr_is_div(val(a.ns@, q, x), c);
        }
    }
    (x, c)
}

/// The word, the bit of it and the number, if `t` is one bit of a word.
fn one(a: &Arena, t: usize) -> (r: Option<(usize, u64, u64)>)
    requires a.wf(), a.has(t),
    ensures r matches Some(b) ==> a.has(b.0) && b.1 < 64 && b.2 > 0 && forall|q: Rho| bit_at(#[trigger] val(a.ns@, q, t), val(a.ns@, q, b.0), b.1, b.2),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (y, k, w) = match a.ns[t] {
        Node::Bin(Op::And, x, c) => {
            let c0 = c;
            let c = match as_const(a, c) { Some(c) => c, None => return None };
            let j = match bit_of(c) { Some(j) => j, None => return None };
            let (y, s) = down(a, x);
            if s + j >= 64 { return None; }
            proof {
                lemma_node_bin(*a, t, Op::And, x, c0);
                lemma_node_const(*a, c0, c);
                let k = (s + j) as u64;
                assert(j < 64 ==> 1u64 << j > 0) by (bit_vector);
                assert forall|q: Rho| bit_at(#[trigger] val(a.ns@, q, t), val(a.ns@, q, y), k, c) by {
                    let v = val(a.ns@, q, y);
                    assert(val(a.ns@, q, c0) == c && val(a.ns@, q, x) == v >> s);
                    assert(s < 64 && j < 64 && k == add(s, j) && k < 64 && c == 1u64 << j ==> (v >> s) & c == if (v >> k) & 1 == 1 { c } else { 0 }) by (bit_vector);
                }
            }
            (y, s + j, c)
        }
        Node::Bin(Op::Shr, _, _) => {
            let (y, s) = down(a, t);
            let n = match a.ns[y] { Node::Low(n, _) => n, _ => return None };
            if !(n == 1 || n == 2 || n == 4) || s != 8 * n as u64 - 1 { return None; }
            proof {
                assert(node_ok(a.ns@[y as int], y as int));
                assert forall|q: Rho| bit_at(#[trigger] val(a.ns@, q, t), val(a.ns@, q, y), s, 1) by { lemma_bit_top(val(a.ns@, q, a.ns@[y as int]->Low_1), n); }
            }
            (y, s, 1)
        }
        _ => return None,
    };
    if let Node::Low(n, z) = a.ns[y] {
        proof { assert(node_ok(a.ns@[y as int], y as int)); }
        if (n == 1 || n == 2 || n == 4) && k < 8 * n as u64 {
            proof {
                assert forall|q: Rho| bit_at(#[trigger] val(a.ns@, q, t), val(a.ns@, q, z), k, w) by {
                    assert(bit_at(val(a.ns@, q, t), val(a.ns@, q, y), k, w));
                    lemma_bit_low(val(a.ns@, q, t), val(a.ns@, q, z), n, k, w);
                }
            }
            return Some((z, k, w));
        }
    }
    Some((y, k, w))
}

/// `v` is `w` where bit `k` of `y` is set, and `u` where it is not.
pub open spec fn picks(v: u64, y: u64, k: u64, w: u64, u: u64) -> bool { v == if (y >> k) & 1 == 1 { w } else { u } }

/// `one`, and what a comparison of such a term with a number is: the word, the bit, the value where it is set and where it is not, which are two.
fn two(a: &Arena, t: usize) -> (r: Option<(usize, u64, u64, u64)>)
    requires a.wf(), a.has(t),
    ensures r matches Some(b) ==> a.has(b.0) && b.1 < 64 && b.2 != b.3 && forall|q: Rho| picks(#[trigger] val(a.ns@, q, t), val(a.ns@, q, b.0), b.1, b.2, b.3),
    decreases t,
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if let Node::Bin(Op::Eq, x, z) = a.ns[t] {
        let c = match as_const(a, z) { Some(c) => c, None => return None };
        let (y, k, w, u) = match two(a, x) { Some(b) => b, None => return None };
        let (w1, u1) = (if w == c { 1u64 } else { 0 }, if u == c { 1u64 } else { 0 });
        if w1 == u1 { return None; }
        proof {
            lemma_node_bin(*a, t, Op::Eq, x, z);
            lemma_node_const(*a, z, c);
            assert forall|q: Rho| picks(#[trigger] val(a.ns@, q, t), val(a.ns@, q, y), k, w1, u1) by {
                assert(val(a.ns@, q, z) == c);
                assert(picks(val(a.ns@, q, x), val(a.ns@, q, y), k, w, u));
            }
        }
        return Some((y, k, w1, u1));
    }
    let (y, k, w) = match one(a, t) { Some(b) => b, None => return None };
    proof { assert forall|q: Rho| picks(#[trigger] val(a.ns@, q, t), val(a.ns@, q, y), k, w, 0) by { assert(bit_at(val(a.ns@, q, t), val(a.ns@, q, y), k, w)); } }
    Some((y, k, w, 0))
}

/// The value of a term that is one bit of a word, or asks for it, if a fact is about the same bit: `y & 0x40` is 0, and `(low1(y) >> 6) & 1` is asked.
pub fn told(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures r matches Some(k) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, i) == k,
{
    let (y, k, w, u) = match two(a, i) { Some(b) => b, None => return None };
    let mut j: usize = 0;
    while j < fs.len()
        invariant a.wf(), a.has(i), facts_in(a.ns@, fs@), j <= fs@.len(), forall|q: Rho| picks(#[trigger] val(a.ns@, q, i), val(a.ns@, q, y), k, w, u),
        decreases fs.len() - j,
    {
        proof { assert(fs@[j as int].t < a.ns@.len()); }
        let (t, v) = (fs[j].t, fs[j].v);
        if let Some((z, l, w1, u1)) = two(a, t) {
            if z == y && l == k {
                let r = if v != u1 { w } else { u };
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, i) == r by {
                        assert(val(a.ns@, q, fs@[j as int].t) == v);
                        assert(picks(val(a.ns@, q, t), val(a.ns@, q, z), l, w1, u1));
                    }
                }
                return Some(r);
            }
        }
        j += 1;
    }
    None
}

} // verus!
