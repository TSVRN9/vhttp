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

} // verus!
