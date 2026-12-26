//! **Bytes in the other order** (docs/x86/calls.md §2.4a). LLVM reads a word at once and turns it around, `low2(w << 8) | w >> 8`, where MIR reads each byte: what a shift to the left leaves of a load in
//! a narrow word is the load of fewer bytes, shifted.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

proof fn lemma_up(v: u64, n: u8, c: u64, k: u8)
    requires n == 2 && c == 0x100 && k == 1 || n == 4 && c == 0x1_0000 && k == 2 || n == 4 && c == 0x100_0000 && k == 1,
    ensures op_val(Op::Mul, v, c) as nat % bmod(n) == op_val(Op::Mul, (v as nat % bmod(k)) as u64, c),
{
    let (w, m, u) = (v as int, bmod(k) as int, bmod(n) as int);
    let (q, r, d) = (w / m, w % m, c as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(w, m);
    assert(w == q * m + r) by { vstd::arithmetic::mul::lemma_mul_is_commutative(m, q); }
    assert(w * d == q * u + r * d) by (nonlinear_arith) requires w == q * m + r, m * d == u;
    assert(0 <= r * d < u) by (nonlinear_arith) requires 0 <= r < m, m * d == u, d > 0;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(w * d, u, q, r * d);
    vstd::arithmetic::div_mod::lemma_small_mod((r * d) as nat, 0x1_0000_0000_0000_0000);
    if n == 2 { vstd::arithmetic::div_mod::lemma_mod_mod(w * d, 0x1_0000, 0x1_0000_0000_0000); } else { vstd::arithmetic::div_mod::lemma_mod_mod(w * d, 0x1_0000_0000, 0x1_0000_0000); }
}

/// `x` is a load, or one shifted down.
fn is_load(a: &Arena, x: usize) -> (r: bool)
    requires a.wf(), a.has(x),
{
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    match a.ns[x] { Node::Load(..) => true, Node::Bin(Op::Shr, y, _) => matches!(a.ns[y], Node::Load(..)), _ => false }
}

/// `x & c` for a `c` of the lowest bytes; and a mask of bits that a word does not have leaves nothing.
fn none_of(a: &mut Arena, i: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(i),
    ensures r is None ==> *final(a) == *old(a), r matches Some(r) ==> grew(*old(a), *final(a), r) && forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let (x, y) = match a.ns[i] { Node::Bin(Op::And, x, y) => (x, y), _ => return None };
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    let n: u8 = if c == 0xff { 1 } else if c == 0xffff { 2 } else if c == 0xffff_ffff { 4 } else { 0 };
    if n != 0 {
        // a byte of a load, or all of a narrow one
        if !is_load(a, x) { return None; }
        let ghost a0 = *a;
        let l = low(a, n, x);
        let ghost a1 = *a;
        let r = crate::tv_rule_part::part(a, l);
        proof {
            lemma_ext_trans(a0, a1, *a);
            lemma_node_bin(a0, i, Op::And, x, y);
            lemma_node_const(a0, y, c);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                let v = val(a0.ns@, q, x);
                assert(v & 0xff == v % 0x100 && v & 0xffff == v % 0x1_0000 && v & 0xffff_ffff == v % 0x1_0000_0000) by (bit_vector);
                assert(val(a1.ns@, q, l) == v as nat % bmod(n));
            }
        }
        return Some(r);
    }
    let hi = ub(a, x, 8);
    if !(hi <= 0xff && c & 0xff == 0 || hi <= 0xffff && c & 0xffff == 0 || hi <= 0xffff_ffff && c & 0xffff_ffff == 0) { return None; }
    proof {
        lemma_node_bin(*a, i, Op::And, x, y);
        lemma_node_const(*a, y, c);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == 0 by {
            let v = val(a.ns@, q, x);
            assert(v & c == 0) by (bit_vector) requires v <= hi, hi <= 0xff && c & 0xff == 0 || hi <= 0xffff && c & 0xffff == 0 || hi <= 0xffff_ffff && c & 0xffff_ffff == 0;
        }
    }
    let z = konst(a, 0);
    Some(z)
}

/// `i`, if it asks whether the low bits `(C - b) & M` are `c`, as what it asks of those of `b`.
fn asked(a: &mut Arena, i: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(i),
    ensures r is None ==> *final(a) == *old(a), r matches Some(r) ==> grew(*old(a), *final(a), r) && forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let (t, y) = match a.ns[i] { Node::Bin(Op::Eq, t, y) => (t, y), _ => return None };
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    proof { lemma_node_bin(*a, i, Op::Eq, t, y); lemma_node_const(*a, y, c); assert(node_ok(a.ns@[t as int], t as int)); }
    let (d, z) = match a.ns[t] { Node::Bin(Op::And, d, z) => (d, z), _ => return None };
    let m = match as_const(a, z) { Some(m) => m, None => return None };
    if m >= 0xffff_ffff || m & (m + 1) != 0 || c > m { return None; }
    proof { lemma_node_bin(*a, t, Op::And, d, z); lemma_node_const(*a, z, m); assert(node_ok(a.ns@[d as int], d as int)); }
    let (e, b) = match a.ns[d] { Node::Bin(Op::Sub, e, b) => (e, b), _ => return None };
    let k = match as_const(a, e) { Some(k) => k, None => return None };
    proof { lemma_node_bin(*a, d, Op::Sub, e, b); lemma_node_const(*a, e, k); }
    let v = k.wrapping_sub(c) & m;
    let u = bin_c(a, Op::And, b, m, 8);
    let ghost a1 = *a;
    let r = bin_c(a, Op::Eq, u, v, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            let w = val(a0.ns@, q, b);
            let (x, x2) = (val(a0.ns@, q, d), k.wrapping_sub(c));
            assert(x == sub(k, w)) by { assert(sub(k, w) == if k >= w { (k - w) as u64 } else { (k - w + 0x1_0000_0000_0000_0000) as u64 }) by (bit_vector); let _ = val(a0.ns@, q, e); }
            assert(x2 == sub(k, c)) by { assert(sub(k, c) == if k >= c { (k - c) as u64 } else { (k - c + 0x1_0000_0000_0000_0000) as u64 }) by (bit_vector); }
            lemma_asked(k, w, c, m);
            assert(val(a1.ns@, q, u) == w & m);
            let _ = (val(a0.ns@, q, t), val(a0.ns@, q, y), val(a0.ns@, q, z));
        }
    }
    Some(r)
}

/// The last bits of `u + c` are those of `u` where `c` has none of them: a counter that goes up by 2 stays even.
fn even(a: &mut Arena, i: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(i),
    ensures r is None ==> *final(a) == *old(a), r matches Some(r) ==> grew(*old(a), *final(a), r) && forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let (x, y) = match a.ns[i] { Node::Bin(Op::And, x, y) => (x, y), _ => return None };
    let m = match as_const(a, y) { Some(m) => m, None => return None };
    if m != 1 && m != 3 && m != 7 { return None; }
    let (u, c) = crate::tv_rule_tag::plus(a, x);
    if c == 0 || c & m != 0 { return None; }
    proof { lemma_node_bin(*a, i, Op::And, x, y); lemma_node_const(*a, y, m); }
    let r = bin_c(a, Op::And, u, m, 8);
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            let (vu, vx) = (val(a0.ns@, q, u), val(a0.ns@, q, x));
            assert(vx & m == vu & m) by (bit_vector) requires vx == add(vu, c), c & m == 0, m == 1 || m == 3 || m == 7;
        }
    }
    Some(r)
}

/// `y - 1 < y`, the borrow of a counter that goes down, says that `y` is not 0.
fn counted(a: &mut Arena, i: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(i),
    ensures r is None ==> *final(a) == *old(a), r matches Some(r) ==> grew(*old(a), *final(a), r) && forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let (x, y) = match a.ns[i] { Node::Bin(Op::Lt, x, y) => (x, y), _ => return None };
    let ((u, c), (w, d)) = (crate::tv_rule_tag::plus(a, x), crate::tv_rule_tag::plus(a, y));
    if u != w || c != d.wrapping_sub(1) || as_const(a, y).is_some() { return None; }
    proof { lemma_node_bin(*a, i, Op::Lt, x, y); }
    let z = bin_c(a, Op::Eq, y, 0, 8);
    let ghost a1 = *a;
    let r = bin_c(a, Op::Eq, z, 0, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            let (vu, vx, vy) = (val(a0.ns@, q, u), val(a0.ns@, q, x), val(a0.ns@, q, y));
            assert(sub(d, 1) == if d >= 1 { (d - 1) as u64 } else { 0xffff_ffff_ffff_ffff }) by (bit_vector);
            assert(vx < vy <==> vy != 0) by (bit_vector) requires vx == add(vu, sub(d, 1)), vy == add(vu, d);
            assert(val(a1.ns@, q, z) == b2u(vy == 0));
        }
    }
    Some(r)
}

proof fn lemma_asked(k: u64, w: u64, c: u64, m: u64)
    requires m & add(m, 1) == 0, c <= m, m < 0xffff_ffff,
    ensures sub(k, w) & m == c <==> w & m == sub(k, c) & m,
{
    assert(sub(k, w) & m == c <==> w & m == sub(k, c) & m) by (bit_vector) requires m & add(m, 1) == 0, c <= m, m < 0xffff_ffff;
}

/// `i`, or for the low `n` bytes of a load shifted up the shifted load of the bytes that stay.
pub fn swap(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (n, t) = match a.ns[i] {
        Node::Low(n, t) => (n, t),
        Node::Bin(Op::And, _, _) => return match none_of(a, i) { Some(r) => r, None => match even(a, i) { Some(r) => r, None => i } },
        Node::Bin(Op::Eq, _, _) => return match asked(a, i) { Some(r) => r, None => i },
        Node::Bin(Op::Lt, _, _) => return match counted(a, i) { Some(r) => r, None => i },
        _ => return i,
    };
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (x, y) = match a.ns[t] { Node::Bin(Op::Mul, x, y) => (x, y), _ => return i };
    if !matches!(a.ns[x], Node::Load(..)) { return i; }
    let c = match as_const(a, y) { Some(c) => c, None => return i };
    let k: u8 = if n == 2 && c == 0x100 { 1 } else if n == 4 && c == 0x1_0000 { 2 } else if n == 4 && c == 0x100_0000 { 1 } else { return i };
    proof { lemma_node_bin(*a, t, Op::Mul, x, y); lemma_node_const(*a, y, c); }
    let l = low(a, k, x);
    let ghost a1 = *a;
    let l1 = crate::tv_rule_part::part(a, l);
    let ghost a2 = *a;
    let r = bin_c(a, Op::Mul, l1, c, 8);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            let v = val(a0.ns@, q, x);
            lemma_up(v, n, c, k);
            assert(val(a0.ns@, q, t) == op_val(Op::Mul, v, c));
            assert(val(a1.ns@, q, l) == v as nat % bmod(k));
            assert(val(a2.ns@, q, l1) == val(a1.ns@, q, l));
        }
    }
    r
}

} // verus!
