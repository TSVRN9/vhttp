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

} // verus!
