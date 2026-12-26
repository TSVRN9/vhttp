//! The borrow of `x - b - e` for a bit `e` (docs/x86/design.md §8.4), in one form: `1 - (x < b) - (x - b < e)` is 1 if there is none. Compiled code may
//! add `b + e` first, and then has `1 - carry(b + e) - (x < b + e)`.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

proof fn lemma_brw(x: u64, b: u64, e: u64)
    requires e <= 1,
    ensures ({
        let s = wrap(b + e);
        let d = wrap(x - b);
        &&& (s < b) == (s < e)
        &&& 1 - b2u(s < b) - b2u(x < s) == 1 - b2u(x < b) - b2u(d < e)
        &&& 0 <= 1 - b2u(x < b) - b2u(d < e)
    }),
{
    let m = 0x1_0000_0000_0000_0000int;
    if b + e < m { vstd::arithmetic::div_mod::lemma_small_mod((b + e) as nat, m as nat); } else { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(b + e, m, 1, b + e - m); }
    if x >= b { vstd::arithmetic::div_mod::lemma_small_mod((x - b) as nat, m as nat); } else { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x - b, m, -1, x - b + m); }
}

/// `t` is `(p < q) == 0`.
fn not_lt(a: &Arena, t: usize) -> (r: Option<(usize, usize)>)
    requires a.wf(), a.has(t),
    ensures r matches Some((p, q)) ==> a.has(p) && a.has(q) && forall|r: Rho| #[trigger] val(a.ns@, r, t) == 1 - b2u(val(a.ns@, r, p) < val(a.ns@, r, q)),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (c, z) = match a.ns[t] { Node::Bin(Op::Eq, c, z) => (c, z), _ => return None };
    if !matches!(as_const(a, z), Some(0)) { return None; }
    proof { lemma_node_bin(*a, t, Op::Eq, c, z); lemma_node_const(*a, z, 0); assert(node_ok(a.ns@[c as int], c as int)); }
    match a.ns[c] {
        Node::Bin(Op::Lt, p, q) => {
            proof {
                lemma_node_bin(*a, c, Op::Lt, p, q);
                assert forall|r: Rho| #[trigger] val(a.ns@, r, t) == 1 - b2u(val(a.ns@, r, p) < val(a.ns@, r, q)) by { let _ = (val(a.ns@, r, c), val(a.ns@, r, z)); }
            }
            Some((p, q))
        },
        _ => None,
    }
}

/// 1 for the borrow's form, which `ub` takes for a difference that may wrap; else the largest word.
pub fn ub_brw(a: &Arena, i: usize) -> (r: u64)
    requires a.wf(), a.has(i),
    ensures forall|q: Rho| #[trigger] val(a.ns@, q, i) <= r,
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let (n, l) = match a.ns[i] { Node::Bin(Op::Sub, n, l) => (n, l), _ => return u64::MAX };
    proof { lemma_node_bin(*a, i, Op::Sub, n, l); assert(node_ok(a.ns@[l as int], l as int)); }
    let (x, b) = match not_lt(a, n) { Some(p) => p, None => return u64::MAX };
    let (d, e) = match a.ns[l] { Node::Bin(Op::Lt, d, e) => (d, e), _ => return u64::MAX };
    proof { lemma_node_bin(*a, l, Op::Lt, d, e); assert(node_ok(a.ns@[d as int], d as int)); }
    match a.ns[d] {
        Node::Bin(Op::Sub, x2, b2) => if x2 == x && b2 == b && is_bit(a, e) {
            proof {
                lemma_node_bin(*a, d, Op::Sub, x, b);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, i) <= 1 by {
                    let _ = (val(a.ns@, q, n), val(a.ns@, q, l), val(a.ns@, q, d));
                    lemma_brw(val(a.ns@, q, x), val(a.ns@, q, b), val(a.ns@, q, e));
                    let v = 1 - b2u(val(a.ns@, q, x) < val(a.ns@, q, b)) - b2u(val(a.ns@, q, d) < val(a.ns@, q, e));
                    vstd::arithmetic::div_mod::lemma_small_mod(v as nat, 0x1_0000_0000_0000_0000);
                }
            }
            1
        } else { u64::MAX },
        _ => u64::MAX,
    }
}

/// `t` is a comparison or the constant 0 or 1: what the bit of a chain is.
fn is_bit(a: &Arena, t: usize) -> (r: bool)
    requires a.wf(), a.has(t),
    ensures r ==> forall|q: Rho| #[trigger] val(a.ns@, q, t) <= 1,
{
    if cmp_node(a, t) { return true; }
    match a.ns[t] {
        Node::Const(c) => { proof { lemma_node_const(*a, t, c); } c <= 1 },
        _ => false,
    }
}

/// `i`, or its form above if it is a borrow by way of the sum `b + e`.
pub fn borrow(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (n, l) = match a.ns[i] { Node::Bin(Op::Sub, n, l) => (n, l), _ => return i };
    proof { lemma_node_bin(*a, i, Op::Sub, n, l); assert(node_ok(a.ns@[l as int], l as int)); }
    let (s, w) = match not_lt(a, n) { Some(p) => p, None => return i };
    let (x, s2) = match a.ns[l] { Node::Bin(Op::Lt, x, s2) => (x, s2), _ => return i };
    proof { lemma_node_bin(*a, l, Op::Lt, x, s2); assert(node_ok(a.ns@[s as int], s as int)); }
    if s != s2 { return i; }
    let (p, r) = match a.ns[s] { Node::Bin(Op::Add, p, r) => (p, r), _ => return i };
    proof { lemma_node_bin(*a, s, Op::Add, p, r); }
    if w != p && w != r { return i; }
    let (b, e) = if is_bit(a, r) { (p, r) } else if is_bit(a, p) { (r, p) } else { return i };
    let u = bin(a, Op::Lt, x, b, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let n1 = bin_c(a, Op::Eq, u, 0, 8);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); }
    let d = bin(a, Op::Sub, x, b, 8);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext(a0, a3); lemma_ext(a2, a3); }
    let v = bin(a, Op::Lt, d, e, 8);
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a3, a4); lemma_ext_trans(a2, a3, a4); lemma_ext(a2, a4); }
    let t = bin(a, Op::Sub, n1, v, 8);
    proof {
        lemma_ext_trans(a0, a4, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a0.ns@, q, i) by {
            let (vx, vb, ve) = (val(a0.ns@, q, x), val(a0.ns@, q, b), val(a0.ns@, q, e));
            lemma_brw(vx, vb, ve);
            let _ = (val(a0.ns@, q, n), val(a0.ns@, q, l), val(a0.ns@, q, s));
            assert(val(a1.ns@, q, u) == b2u(vx < vb));
            assert(val(a2.ns@, q, n1) == 1 - b2u(vx < vb));
            assert(val(a4.ns@, q, n1) == val(a2.ns@, q, n1));
            assert(val(a3.ns@, q, d) == wrap(vx - vb));
            assert(val(a3.ns@, q, e) == ve);
            assert(val(a4.ns@, q, v) == b2u(wrap(vx - vb) < ve));
            assert(vb + ve == val(a0.ns@, q, p) + val(a0.ns@, q, r));
        }
    }
    t
}

/// Whether nothing is borrowed for `x - b - e`, as a number: what both forms say where `e` is a bit.
pub open spec fn none_lent(x: u64, b: u64, e: u64) -> int { 1 - b2u(x < b) - b2u(wrap(x - b) < e) }

/// The term of the first form.
fn form(a: &mut Arena, x: usize, b: usize, e: usize) -> (t: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(b), old(a).has(e),
    ensures grew(*old(a), *final(a), t), forall|q: Rho| val(old(a).ns@, q, e) <= 1 ==> #[trigger] val(final(a).ns@, q, t) == none_lent(val(old(a).ns@, q, x), val(old(a).ns@, q, b), val(old(a).ns@, q, e)),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let u = bin(a, Op::Lt, x, b, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let n1 = bin_c(a, Op::Eq, u, 0, 8);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); }
    let d = bin(a, Op::Sub, x, b, 8);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext(a0, a3); lemma_ext(a2, a3); }
    let v = bin(a, Op::Lt, d, e, 8);
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a3, a4); lemma_ext_trans(a2, a3, a4); lemma_ext(a2, a4); }
    let t = bin(a, Op::Sub, n1, v, 8);
    proof {
        lemma_ext_trans(a0, a4, *a);
        assert forall|q: Rho| val(a0.ns@, q, e) <= 1 implies #[trigger] val(a.ns@, q, t) == none_lent(val(a0.ns@, q, x), val(a0.ns@, q, b), val(a0.ns@, q, e)) by {
            let (vx, vb, ve) = (val(a0.ns@, q, x), val(a0.ns@, q, b), val(a0.ns@, q, e));
            lemma_brw(vx, vb, ve);
            assert(val(a1.ns@, q, u) == b2u(vx < vb));
            assert(val(a2.ns@, q, n1) == 1 - b2u(vx < vb));
            assert(val(a4.ns@, q, n1) == val(a2.ns@, q, n1));
            assert(val(a3.ns@, q, d) == wrap(vx - vb));
            assert(val(a3.ns@, q, e) == ve);
            assert(val(a4.ns@, q, v) == b2u(wrap(vx - vb) < ve));
            vstd::arithmetic::div_mod::lemma_small_mod(none_lent(vx, vb, ve) as nat, 0x1_0000_0000_0000_0000);
        }
    }
    t
}

/// `i` is either form, with a borrow that the facts say is a bit.
fn lent(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: Option<(usize, usize, usize)>)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures r matches Some((x, b, e)) ==> a.has(x) && a.has(b) && a.has(e)
        && forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, e) <= 1 && #[trigger] val(a.ns@, q, i) == none_lent(val(a.ns@, q, x), val(a.ns@, q, b), val(a.ns@, q, e)),
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let (n, l) = match a.ns[i] { Node::Bin(Op::Sub, n, l) => (n, l), _ => return None };
    proof { lemma_node_bin(*a, i, Op::Sub, n, l); assert(node_ok(a.ns@[l as int], l as int)); }
    let (s, w) = match not_lt(a, n) { Some(p) => p, None => return None };
    let (x, y) = match a.ns[l] { Node::Bin(Op::Lt, x, y) => (x, y), _ => return None };
    proof { lemma_node_bin(*a, l, Op::Lt, x, y); assert(node_ok(a.ns@[s as int], s as int)); assert(node_ok(a.ns@[x as int], x as int)); }
    if s == y {
        let (p, r) = match a.ns[s] { Node::Bin(Op::Add, p, r) => (p, r), _ => return None };
        proof { lemma_node_bin(*a, s, Op::Add, p, r); }
        if w != p && w != r { return None; }
        let (b, e) = if range(a, fs, r).1 <= 1 { (p, r) } else if range(a, fs, p).1 <= 1 { (r, p) } else { return None };
        proof {
            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, e) <= 1 && #[trigger] val(a.ns@, q, i) == none_lent(val(a.ns@, q, x), val(a.ns@, q, b), val(a.ns@, q, e)) by {
                let (vx, vb, ve) = (val(a.ns@, q, x), val(a.ns@, q, b), val(a.ns@, q, e));
                lemma_brw(vx, vb, ve);
                let _ = (val(a.ns@, q, n), val(a.ns@, q, l), val(a.ns@, q, s));
                assert(vb + ve == val(a.ns@, q, p) + val(a.ns@, q, r));
                vstd::arithmetic::div_mod::lemma_small_mod(none_lent(vx, vb, ve) as nat, 0x1_0000_0000_0000_0000);
            }
        }
        return Some((x, b, e));
    }
    // the first form: `s` less `w`
    match a.ns[x] {
        Node::Bin(Op::Sub, p, b) => if p == s && b == w && range(a, fs, y).1 <= 1 {
            proof {
                lemma_node_bin(*a, x, Op::Sub, p, b);
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, y) <= 1 && #[trigger] val(a.ns@, q, i) == none_lent(val(a.ns@, q, s), val(a.ns@, q, w), val(a.ns@, q, y)) by {
                    let (vx, vb, ve) = (val(a.ns@, q, s), val(a.ns@, q, w), val(a.ns@, q, y));
                    lemma_brw(vx, vb, ve);
                    let _ = (val(a.ns@, q, n), val(a.ns@, q, l), val(a.ns@, q, x));
                    vstd::arithmetic::div_mod::lemma_small_mod(none_lent(vx, vb, ve) as nat, 0x1_0000_0000_0000_0000);
                }
            }
            Some((s, w, y))
        } else { None },
        _ => None,
    }
}

/// `i` is `z ^ 1` or `1 - z`.
fn other(a: &Arena, i: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(i),
    ensures r matches Some(z) ==> a.has(z) && forall|q: Rho| val(a.ns@, q, z) <= 1 ==> #[trigger] val(a.ns@, q, i) == 1 - val(a.ns@, q, z),
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let (z, one, op) = match a.ns[i] { Node::Bin(Op::Xor, z, one) => (z, one, Op::Xor), Node::Bin(Op::Sub, one, z) => (z, one, Op::Sub), _ => return None };
    if !matches!(as_const(a, one), Some(1)) { return None; }
    proof {
        lemma_node_const(*a, one, 1);
        assert forall|q: Rho| val(a.ns@, q, z) <= 1 implies #[trigger] val(a.ns@, q, i) == 1 - val(a.ns@, q, z) by {
            let v = val(a.ns@, q, z);
            assert(val(a.ns@, q, one) == 1);
            assert(v <= 1 ==> v ^ 1 == sub(1, v)) by (bit_vector);
            if op == Op::Xor { lemma_node_bin(*a, i, Op::Xor, z, one); } else {
                lemma_node_bin(*a, i, Op::Sub, one, z);
                vstd::arithmetic::div_mod::lemma_small_mod((1 - v) as nat, 0x1_0000_0000_0000_0000);
            }
        }
    }
    Some(z)
}

/// **The borrow that goes on, `1 - ..` of either form, as one term** where the facts say that the one that came is a bit: in a loop it is a name.
pub fn goes_on(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let z = match other(a, i) { Some(z) => z, None => return i };
    let (x, b, e) = match lent(a, fs, z) { Some(p) => p, None => return i };
    let t = form(a, x, b, e);
    let ghost a1 = *a;
    let r = bin_c(a, Op::Eq, t, 0, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            let v = val(a0.ns@, q, z);
            let (vx, vb, ve) = (val(a0.ns@, q, x), val(a0.ns@, q, b), val(a0.ns@, q, e));
            assert(v == none_lent(vx, vb, ve) && ve <= 1);
            lemma_brw(vx, vb, ve);
            assert(v <= 1);
            assert(val(a1.ns@, q, t) == v);
        }
    }
    r
}

} // verus!
