//! **How many are left** (docs/x86/calls.md §2.4). LLVM ends a loop over an array where the offset is the array's size in bytes, and MIR where the index is the length: of `n * 32 - i * 32 = 32`
//! the walk keeps that `n - i = 1` too, so that MIR's
//! `i + 1 < n` is decided; and of `n * 32 - i * 32 != 32`, where the loop goes on, that `n - i != 1`.
use crate::tv_ord::*;
use crate::tv_term::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

proof fn lemma_scaled(u: u64, w: u64, c: u64, v: u64)
    requires w <= u, 0 < c, u * c <= u64::MAX, v % c == 0, op_val(Op::Sub, op_val(Op::Mul, u, c), op_val(Op::Mul, w, c)) == v,
    ensures op_val(Op::Sub, u, w) == v / c,
{
    lemma_mul_inequality(w as int, u as int, c as int);
    lemma_small_mod((u * c) as nat, 0x1_0000_0000_0000_0000);
    lemma_small_mod((w * c) as nat, 0x1_0000_0000_0000_0000);
    lemma_mul_is_distributive_sub_other_way(c as int, u as int, w as int);
    assert(v == (u - w) * c);
    lemma_div_multiples_vanish((u - w) as int, c as int);
    lemma_mul_is_commutative(u - w, c as int);
}

/// Of a difference of two products by one number, what the difference of the factors is.
pub fn scaled(a: &mut Arena, fs: &Vec<Fact>, x: &Fact) -> (r: Option<Fact>)
    requires old(a).wf(), old(a).has(x.t), facts_in(old(a).ns@, fs@), forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, x.t) == x.v,
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> final(a).has(y.t) && forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(final(a).ns@, q, y.t) == y.v,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[x.t as int], x.t as int)); }
    let (l, m) = match a.ns[x.t] { Node::Bin(Op::Sub, l, m) => (l, m), _ => return None };
    proof { assert(node_ok(a.ns@[l as int], l as int)); assert(node_ok(a.ns@[m as int], m as int)); }
    let (u, w, k) = match (a.ns[l], a.ns[m]) { (Node::Bin(Op::Mul, u, k), Node::Bin(Op::Mul, w, j)) if k == j => (u, w, k), _ => return None };
    proof { assert(node_ok(a.ns@[k as int], k as int)); }
    let c = match a.ns[k] { Node::Const(c) => c, _ => return None };
    if c == 0 || x.v % c != 0 { return None; }
    let top = range(a, fs, u).1;
    if top > u64::MAX / c || !le(a, fs, w, u, 0, 8) { return None; }
    let t = bin(a, Op::Sub, u, w, 8);
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a.ns@, q, t) == x.v / c by {
            let (p, r) = (val(a0.ns@, q, u), val(a0.ns@, q, w));
            lemma_node_bin(a0, x.t, Op::Sub, l, m);
            lemma_node_bin(a0, l, Op::Mul, u, k);
            lemma_node_bin(a0, m, Op::Mul, w, k);
            assert(val(a0.ns@, q, k) == c);
            assert(le_at(a0.ns@, q, w, u, 0));
            assert(r <= p);
            assert(p * c <= u64::MAX) by {
                lemma_mul_inequality(p as int, (u64::MAX / c) as int, c as int);
                lemma_fundamental_div_mod(u64::MAX as int, c as int);
                lemma_mul_is_commutative((u64::MAX / c) as int, c as int);
            }
            lemma_scaled(p, r, c, x.v);
        }
    }
    Some(Fact { t, v: x.v / c })
}

/// Factors that are `d` apart have products that are `d * c` apart, whatever wraps.
proof fn lemma_apart(u: u64, w: u64, c: u64, v: u64)
    requires 0 < c, v % c == 0, op_val(Op::Sub, u, w) == v / c,
    ensures op_val(Op::Sub, op_val(Op::Mul, u, c), op_val(Op::Mul, w, c)) == v,
{
    let m = 0x1_0000_0000_0000_0000int;
    let (d, uc, wc) = ((v / c) as int, u * c, w * c);
    lemma_fundamental_div_mod(v as int, c as int);
    lemma_mul_is_commutative(c as int, d);
    assert(d * c == v);
    // u - w is d, or d less the modulus
    let k: int = if u >= w { 0 } else { 1 };
    assert(u - w == d - k * m) by { if u >= w { lemma_small_mod((u - w) as nat, m as nat); } else { lemma_small_mod((u - w + m) as nat, m as nat); lemma_mod_add_multiples_vanish(u - w, m); } }
    lemma_mul_is_distributive_sub_other_way(c as int, u as int, w as int);
    assert((u - w) * c == d * c - (k * c) * m) by (nonlinear_arith) requires u - w == d - k * m;
    assert(uc - wc == v + (-(k * c)) * m) by (nonlinear_arith) requires uc - wc == d * c - (k * c) * m, d * c == v;
    lemma_mod_multiples_vanish(-(k * c), v as int, m);
    lemma_mul_is_commutative(m, -(k * c));
    lemma_small_mod(v as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(uc, wc, m);
}

/// Of two products by one number that do not differ by `v`, by what the factors do not.
pub fn unlike(a: &mut Arena, fs: &Vec<Fact>, x: &Fact) -> (r: Option<Fact>)
    requires old(a).wf(), old(a).has(x.t), facts_in(old(a).ns@, fs@), forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, x.t) == x.v,
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> final(a).has(y.t) && forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(final(a).ns@, q, y.t) == y.v,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[x.t as int], x.t as int)); }
    if x.v != 0 { return None; }
    let (d, e) = match a.ns[x.t] { Node::Bin(Op::Eq, d, e) => (d, e), _ => return None };
    proof { assert(node_ok(a.ns@[d as int], d as int)); assert(node_ok(a.ns@[e as int], e as int)); }
    let v = match a.ns[e] { Node::Const(v) => v, _ => return None };
    let (l, m) = match a.ns[d] { Node::Bin(Op::Sub, l, m) => (l, m), _ => return None };
    proof { assert(node_ok(a.ns@[l as int], l as int)); assert(node_ok(a.ns@[m as int], m as int)); }
    let (u, w, k) = match (a.ns[l], a.ns[m]) { (Node::Bin(Op::Mul, u, k), Node::Bin(Op::Mul, w, j)) if k == j => (u, w, k), _ => return None };
    proof { assert(node_ok(a.ns@[k as int], k as int)); }
    let c = match a.ns[k] { Node::Const(c) => c, _ => return None };
    if c == 0 || v % c != 0 { return None; }
    let s = bin(a, Op::Sub, u, w, 8);
    let ghost a1 = *a;
    let t = bin_c(a, Op::Eq, s, v / c, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a.ns@, q, t) == 0 by {
            lemma_node_bin(a0, x.t, Op::Eq, d, e);
            lemma_node_bin(a0, d, Op::Sub, l, m);
            lemma_node_bin(a0, l, Op::Mul, u, k);
            lemma_node_bin(a0, m, Op::Mul, w, k);
            assert(val(a0.ns@, q, k) == c && val(a0.ns@, q, e) == v);
            assert(val(a1.ns@, q, s) == op_val(Op::Sub, val(a0.ns@, q, u), val(a0.ns@, q, w)));
            if val(a1.ns@, q, s) == v / c { lemma_apart(val(a0.ns@, q, u), val(a0.ns@, q, w), c, v); }
        }
    }
    Some(Fact { t, v: 0 })
}

/// Of two terms that are not equal, neither a number, that what the facts say they are is not either: where `x` and `y` are one by their order, `z != x` says that `z != y`.
pub fn named(a: &mut Arena, fs: &Vec<Fact>, x: &Fact) -> (r: Option<Fact>)
    requires old(a).wf(), old(a).has(x.t), facts_in(old(a).ns@, fs@), forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, x.t) == x.v,
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> final(a).has(y.t) && forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(final(a).ns@, q, y.t) == y.v,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[x.t as int], x.t as int)); }
    if x.v != 0 { return None; }
    let (d, e) = match a.ns[x.t] { Node::Bin(Op::Eq, d, e) => (d, e), _ => return None };
    if matches!(a.ns[d], Node::Const(_)) || matches!(a.ns[e], Node::Const(_)) { return None; }
    let (u, w) = (crate::tv_was::told(a, fs, d), crate::tv_was::told(a, fs, e));
    if u == d && w == e { return None; }
    let t = bin(a, Op::Eq, u, w, 8);
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a.ns@, q, t) == 0 by {
            lemma_node_bin(a0, x.t, Op::Eq, d, e);
            assert(val(a0.ns@, q, u) == val(a0.ns@, q, d));
            assert(val(a0.ns@, q, w) == val(a0.ns@, q, e));
        }
    }
    Some(Fact { t, v: 0 })
}

} // verus!
