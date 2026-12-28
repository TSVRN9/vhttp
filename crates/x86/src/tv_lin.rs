//! Terms as sums `k + c0 * t0 + c1 * t1 + ..` modulo 2^64 (docs/x86/design.md §8.4), and comparisons decided by them: compiled code tests
//! `x - 1 == i + j` where the MIR knows of `x - i` and `j + 1`. `lin` decides `x == y` by a fact on `u == w` or `u < w` with `u - w` the same sum as
//! `x - y` or its negation, and `x < y` by a fact on `u < w` with the same sums on both sides.
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use vstd::prelude::*;

verus! {

pub struct Lin { pub ts: Vec<(usize, u64)>, pub k: u64 }

pub open spec fn md() -> int { 0x1_0000_0000_0000_0000 }

pub open spec fn cg(a: int, b: int) -> bool { a % md() == b % md() }

pub open spec fn lsum(ns: Seq<Node>, q: Rho, s: Seq<(usize, u64)>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { lsum(ns, q, s.drop_last()) + s.last().1 * val(ns, q, s.last().0) }
}

pub open spec fn lval(ns: Seq<Node>, q: Rho, l: Lin) -> int { l.k + lsum(ns, q, l.ts@) }

pub open spec fn lin_in(ns: Seq<Node>, l: Lin) -> bool { forall|i: int| 0 <= i < l.ts@.len() ==> (#[trigger] l.ts@[i]).0 < ns.len() }

pub proof fn lemma_cg_add(a: int, b: int, c: int, d: int)
    requires cg(a, b), cg(c, d),
    ensures cg(a + c, b + d), cg(a - c, b - d),
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a, c, md());
    vstd::arithmetic::div_mod::lemma_add_mod_noop(b, d, md());
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(a, c, md());
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(b, d, md());
}

pub proof fn lemma_cg_mul(a: int, b: int, c: int, d: int)
    requires cg(a, b), cg(c, d),
    ensures cg(a * c, b * d),
{
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(a, c, md());
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(b, d, md());
}

pub proof fn lemma_cg_wrap(x: int)
    ensures cg(wrap(x) as int, x),
{
    vstd::arithmetic::div_mod::lemma_mod_twice(x, md());
}

pub proof fn lemma_lsum_insert(ns: Seq<Node>, q: Rho, s: Seq<(usize, u64)>, i: int, x: (usize, u64))
    requires 0 <= i <= s.len(),
    ensures lsum(ns, q, s.insert(i, x)) == lsum(ns, q, s) + x.1 * val(ns, q, x.0),
    decreases s.len(),
{
    let t = s.insert(i, x);
    if i == s.len() { assert(t.drop_last() =~= s); } else {
        assert(t.drop_last() =~= s.drop_last().insert(i, x));
        assert(t.last() == s.last());
        lemma_lsum_insert(ns, q, s.drop_last(), i, x);
    }
}

/// Adds `c * t` for a term taken whole.
pub fn put(a: &Arena, l: &mut Lin, t: usize, c: u64)
    requires a.wf(), a.has(t), lin_in(a.ns@, *old(l)),
    ensures lin_in(a.ns@, *final(l)), forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *final(l)), lval(a.ns@, q, *old(l)) + c * val(a.ns@, q, t)),
{
    let ghost s0 = l.ts@;
    let mut i: usize = 0;
    while i < l.ts.len() && l.ts[i].0 < t
        invariant i <= l.ts@.len(), l.ts@ == s0,
        decreases l.ts@.len() - i,
    {
        i += 1;
    }
    if i < l.ts.len() && l.ts[i].0 == t {
        let ghost u = s0.remove(i as int);
        let d = l.ts[i].1;
        let e = d.wrapping_add(c);
        l.ts.remove(i);
        proof {
            assert(u.insert(i as int, (t, d)) =~= s0);
            assert forall|j: int| 0 <= j < u.len() implies (#[trigger] u[j]).0 < a.ns@.len() by { assert(u[j] == s0[if j < i { j } else { j + 1 }]); }
        }
        if e != 0 { l.ts.insert(i, (t, e)); }
        proof {
            assert forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *l), l.k + lsum(a.ns@, q, s0) + c * val(a.ns@, q, t)) by {
                let v = val(a.ns@, q, t) as int;
                lemma_lsum_insert(a.ns@, q, u, i as int, (t, d));
                if e != 0 { lemma_lsum_insert(a.ns@, q, u, i as int, (t, e)); }
                assert(e == d + c || e == d + c - md());
                let r = l.k + lsum(a.ns@, q, u);
                assert(e * v == (d + c) * v || e * v == (d + c) * v - md() * v) by (nonlinear_arith) requires e == d + c || e == d + c - md();
                assert((d + c) * v == d * v + c * v) by (nonlinear_arith);
                vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-v, r + (d + c) * v, md());
                assert(md() * (-v) == -(md() * v)) by (nonlinear_arith);
            }
        }
        return;
    }
    if c != 0 {
        l.ts.insert(i, (t, c));
        proof {
            assert forall|j: int| 0 <= j < l.ts@.len() implies (#[trigger] l.ts@[j]).0 < a.ns@.len() by { if j < i { assert(l.ts@[j] == s0[j]); } else if j > i { assert(l.ts@[j] == s0[j - 1]); } }
        }
    }
    proof {
        assert forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *l), l.k + lsum(a.ns@, q, s0) + c * val(a.ns@, q, t)) by {
            if c != 0 { lemma_lsum_insert(a.ns@, q, s0, i as int, (t, c)); } else { assert(c * val(a.ns@, q, t) == 0) by (nonlinear_arith) requires c == 0; }
        }
    }
}

/// Adds `c * t`.
#[verifier::spinoff_prover]
pub fn add_to(a: &Arena, l: &mut Lin, t: usize, c: u64, fuel: u8)
    requires a.wf(), a.has(t), lin_in(a.ns@, *old(l)),
    ensures lin_in(a.ns@, *final(l)), forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *final(l)), lval(a.ns@, q, *old(l)) + c * val(a.ns@, q, t)),
    decreases fuel,
{
    hide(val);
    hide(cg);
    let ghost l0 = *l;
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if fuel == 0 { return put(a, l, t, c); }
    match a.ns[t] {
        Node::Const(v) => {
            l.k = l.k.wrapping_add(c.wrapping_mul(v));
            proof {
                lemma_node_const(*a, t, v);
                assert forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *l), lval(a.ns@, q, l0) + c * val(a.ns@, q, t)) by {
                    let s = lsum(a.ns@, q, l0.ts@);
                    lemma_cg_wrap(c * v);
                    lemma_cg_wrap(l0.k + wrap(c * v));
                    assert(cg(l.k as int, l0.k + wrap(c * v)) && cg(l0.k as int, l0.k as int) && cg(s, s)) by { reveal(cg); }
                    lemma_cg_add(l0.k as int, l0.k as int, wrap(c * v) as int, c * v);
                    assert(cg(l.k as int, l0.k + c * v)) by { reveal(cg); }
                    lemma_cg_add(l.k as int, l0.k + c * v, s, s);
                }
            }
        },
        Node::Bin(Op::Add, x, y) => {
            proof { lemma_node_bin(*a, t, Op::Add, x, y); }
            add_to(a, l, x, c, fuel - 1);
            let ghost l1 = *l;
            add_to(a, l, y, c, fuel - 1);
            proof {
                assert forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *l), lval(a.ns@, q, l0) + c * val(a.ns@, q, t)) by {
                    lemma_two(lval(a.ns@, q, l0), lval(a.ns@, q, l1), lval(a.ns@, q, *l), c as int, c as int, val(a.ns@, q, x) as int, val(a.ns@, q, y) as int, val(a.ns@, q, t));
                }
            }
        },
        Node::Bin(Op::Sub, x, y) => {
            proof { lemma_node_bin(*a, t, Op::Sub, x, y); }
            add_to(a, l, x, c, fuel - 1);
            let ghost l1 = *l;
            let m = 0u64.wrapping_sub(c);
            proof { assert(cg(m as int, -c)) by { reveal(cg); vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(-c as int, md()); } }
            add_to(a, l, y, m, fuel - 1);
            proof {
                assert forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *l), lval(a.ns@, q, l0) + c * val(a.ns@, q, t)) by {
                    lemma_two(lval(a.ns@, q, l0), lval(a.ns@, q, l1), lval(a.ns@, q, *l), c as int, m as int, val(a.ns@, q, x) as int, val(a.ns@, q, y) as int, val(a.ns@, q, t));
                }
            }
        },
        Node::Bin(Op::Mul, x, y) => match as_const(a, y) {
            Some(k) => {
                proof { lemma_node_bin(*a, t, Op::Mul, x, y); lemma_node_const(*a, y, k); }
                let d = c.wrapping_mul(k);
                add_to(a, l, x, d, fuel - 1);
                proof {
                    assert forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *l), lval(a.ns@, q, l0) + c * val(a.ns@, q, t)) by {
                        let (v, w, s) = (val(a.ns@, q, x) as int, val(a.ns@, q, t) as int, lval(a.ns@, q, l0));
                        assert(val(a.ns@, q, y) == k);
                        lemma_cg_wrap(c * k);
                        lemma_cg_wrap(v * k);
                        assert(cg(v, v) && cg(c as int, c as int) && cg(s, s)) by { reveal(cg); }
                        lemma_cg_mul(d as int, c * k, v, v);
                        lemma_cg_mul(c as int, c as int, w, v * k);
                        assert(c * (v * k) == (c * k) * v) by (nonlinear_arith);
                        assert(cg(d * v, c * w)) by { reveal(cg); }
                        lemma_cg_add(s, s, d * v, c * w);
                        assert(cg(lval(a.ns@, q, *l), s + c * w)) by { reveal(cg); }
                    }
                }
            },
            None => put(a, l, t, c),
        },
        _ => put(a, l, t, c),
    }
}

/// `r1 == r0 + c x`, `r2 == r1 + m y`, `v == x + y` with `m == c`, or `v == x - y` with `m == -c`: `r2 == r0 + c v`.
proof fn lemma_two(r0: int, r1: int, r2: int, c: int, m: int, x: int, y: int, v: u64)
    requires cg(r1, r0 + c * x), cg(r2, r1 + m * y), (m == c && v == wrap(x + y)) || (cg(m, -c) && v == wrap(x - y)),
    ensures cg(r2, r0 + c * v),
{
    let z = if m == c && v == wrap(x + y) { x + y } else { x - y };
    lemma_cg_wrap(z);
    lemma_cg_mul(c, c, v as int, z);
    lemma_cg_add(r1, r0 + c * x, m * y, m * y);
    if m == c && v == wrap(x + y) { assert(c * z == c * x + m * y) by (nonlinear_arith) requires z == x + y, m == c; } else {
        lemma_cg_mul(m, -c, y, y);
        lemma_cg_add(r0 + c * x, r0 + c * x, m * y, (-c) * y);
        assert(c * z == c * x + (-c) * y) by (nonlinear_arith) requires z == x - y;
    }
    lemma_cg_add(r0, r0, c * v, c * z);
}

pub proof fn lemma_lsum_ext(a: Arena, b: Arena, q: Rho, s: Seq<(usize, u64)>)
    requires ext(a, b), forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0 < a.ns@.len(),
    ensures lsum(b.ns@, q, s) == lsum(a.ns@, q, s),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s[s.len() - 1].0 < a.ns@.len());
        assert forall|i: int| 0 <= i < s.len() - 1 implies (#[trigger] s.drop_last()[i]).0 < a.ns@.len() by { assert(s[i].0 < a.ns@.len()); }
        lemma_lsum_ext(a, b, q, s.drop_last());
        lemma_ext_val(a, b, q, s.last().0);
    }
}

/// `t` as the sum of its parts in the order of their ids.
pub fn as_sum(a: &mut Arena, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(t),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, t),
{
    hide(val);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if !matches!(a.ns[t], Node::Bin(Op::Add | Op::Sub, _, _)) { return t; }
    let mut l = Lin { ts: Vec::new(), k: 0 };
    let ghost l0 = l;
    add_to(a, &mut l, t, 1, 100);
    crate::tv_whole::whole(a, &mut l);
    let r = sum_of(a, &l);
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) by {
            assert(lval(a0.ns@, q, l0) == 0);
            assert(cg(lval(a0.ns@, q, l), val(a0.ns@, q, t) as int));
            vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, r) as nat, md() as nat);
            vstd::arithmetic::div_mod::lemma_small_mod(val(a0.ns@, q, t) as nat, md() as nat);
        }
    }
    r
}

/// The term of a sum.
#[verifier::spinoff_prover]
pub fn sum_of(a: &mut Arena, l: &Lin) -> (r: usize)
    requires old(a).wf(), lin_in(old(a).ns@, *l),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| cg(#[trigger] val(final(a).ns@, q, r) as int, lval(old(a).ns@, q, *l)),
{
    hide(val);
    let ghost a0 = *a;
    let ghost s = l.ts@;
    if l.k == 0 && l.ts.len() == 1 && l.ts[0].1 == 1 {
        let r = l.ts[0].0;
        proof {
            lemma_ext(a0, a0);
            assert(l.ts@[0].0 < a.ns@.len());
            assert(s.drop_last() =~= Seq::<(usize, u64)>::empty());
            assert forall|q: Rho| cg(#[trigger] val(a.ns@, q, r) as int, lval(a0.ns@, q, *l)) by { assert(lsum(a0.ns@, q, s.drop_last()) == 0); assert(1 * val(a0.ns@, q, r) == val(a0.ns@, q, r)); }
        }
        return r;
    }
    let mut r = konst(a, l.k);
    proof {
        assert(s.take(0) =~= Seq::<(usize, u64)>::empty());
        assert forall|q: Rho| cg(#[trigger] val(a.ns@, q, r) as int, l.k + lsum(a0.ns@, q, s.take(0))) by { }
    }
    let mut k: usize = 0;
    while k < l.ts.len()
        invariant
            k <= l.ts@.len(), s == l.ts@, a0.wf(), a.wf(), ext(a0, *a), a.has(r), lin_in(a0.ns@, *l),
            forall|q: Rho| cg(#[trigger] val(a.ns@, q, r) as int, l.k + lsum(a0.ns@, q, s.take(k as int))),
        decreases l.ts@.len() - k,
    {
        let ghost (a1, r1) = (*a, r);
        let (u, c) = l.ts[k];
        proof { assert(l.ts@[k as int].0 < a0.ns@.len()); }
        let z = konst(a, c);
        let ghost a2 = *a;
        proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
        let m = if c == 1 { u } else { intern(a, Node::Bin(Op::Mul, u, z)) };
        let ghost a3 = *a;
        proof { if c == 1 { lemma_ext(a2, a2); } else { lemma_node_bin(a3, m, Op::Mul, u, z); } lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a1, a2, a3); }
        r = intern(a, Node::Bin(Op::Add, r, m));
        proof {
            lemma_ext_trans(a0, a3, *a);
            lemma_node_bin(*a, r, Op::Add, r1, m);
            assert(s.take(k + 1).drop_last() =~= s.take(k as int));
            assert forall|q: Rho| cg(#[trigger] val(a.ns@, q, r) as int, l.k + lsum(a0.ns@, q, s.take(k + 1))) by {
                let (v, w) = (val(a0.ns@, q, u), val(a1.ns@, q, r1));
                lemma_ext_val(a0, a2, q, u);
                lemma_ext_val(a2, a3, q, u);
                lemma_ext_val(a2, a3, q, z);
                lemma_ext_val(a3, *a, q, m);
                lemma_ext_val(a1, a3, q, r1);
                lemma_ext_val(a3, *a, q, r1);
                assert(val(a2.ns@, q, z) == c);
                lemma_cg_wrap(v * c);
                assert(cg(val(a3.ns@, q, m) as int, c * v)) by { assert(c * v == v * c) by (nonlinear_arith); if c == 1 { assert(c * v == v); } }
                lemma_cg_wrap(w + val(a3.ns@, q, m));
                lemma_cg_add(w as int, l.k + lsum(a0.ns@, q, s.take(k as int)), val(a3.ns@, q, m) as int, c * v);
                assert(s.take(k + 1).last() == (u, c));
            }
        }
        k += 1;
    }
    proof { assert(s.take(k as int) =~= s); }
    r
}

/// `x - y`.
pub fn diff(a: &Arena, x: usize, y: usize) -> (r: Lin)
    requires a.wf(), a.has(x), a.has(y),
    ensures lin_in(a.ns@, r), forall|q: Rho| cg(#[trigger] lval(a.ns@, q, r), val(a.ns@, q, x) - val(a.ns@, q, y)),
{
    let mut l = Lin { ts: Vec::new(), k: 0 };
    let ghost l0 = l;
    add_to(a, &mut l, x, 1, 100);
    let ghost l1 = l;
    add_to(a, &mut l, y, u64::MAX, 100);
    proof {
        assert forall|q: Rho| cg(#[trigger] lval(a.ns@, q, l), val(a.ns@, q, x) - val(a.ns@, q, y)) by {
            let (v, w) = (val(a.ns@, q, x) as int, val(a.ns@, q, y) as int);
            assert(lval(a.ns@, q, l0) == 0);
            lemma_cg_add(lval(a.ns@, q, l1), v, u64::MAX * w, u64::MAX * w);
            assert(u64::MAX * w == -w + md() * w) by (nonlinear_arith);
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(w, v - w, md());
        }
    }
    crate::tv_whole::whole(a, &mut l);
    l
}

/// Every term of `l` is `m` times one of `k`; the constants are not compared.
fn sums_same(a: &Arena, l: &Lin, k: &Lin, neg: bool) -> (r: bool)
    requires a.wf(),
    ensures
        r && !neg ==> forall|q: Rho| lsum(a.ns@, q, l.ts@) == #[trigger] lsum(a.ns@, q, k.ts@),
        r && neg ==> forall|q: Rho| cg(lsum(a.ns@, q, l.ts@), -#[trigger] lsum(a.ns@, q, k.ts@)),
{
    if l.ts.len() != k.ts.len() { return false; }
    let mut i: usize = 0;
    while i < l.ts.len()
        invariant
            i <= l.ts@.len() == k.ts@.len(),
            !neg ==> forall|q: Rho| lsum(a.ns@, q, l.ts@.take(i as int)) == #[trigger] lsum(a.ns@, q, k.ts@.take(i as int)),
            neg ==> forall|q: Rho| cg(lsum(a.ns@, q, l.ts@.take(i as int)), -#[trigger] lsum(a.ns@, q, k.ts@.take(i as int))),
        decreases l.ts@.len() - i,
    {
        let (u, v) = (l.ts[i], k.ts[i]);
        if u.0 != v.0 { return false; }
        if if neg { u.1 != 0u64.wrapping_sub(v.1) } else { u.1 != v.1 } { return false; }
        proof {
            let (s, t) = (l.ts@.take(i + 1), k.ts@.take(i + 1));
            assert(s.drop_last() =~= l.ts@.take(i as int) && t.drop_last() =~= k.ts@.take(i as int));
            assert(s.last() == u && t.last() == v);
            if neg {
                assert forall|q: Rho| cg(lsum(a.ns@, q, s), -#[trigger] lsum(a.ns@, q, t)) by {
                    let w = val(a.ns@, q, u.0) as int;
                    let _ = lsum(a.ns@, q, k.ts@.take(i as int));
                    lemma_cg_mul(u.1 as int, -(v.1 as int), w, w);
                    assert((-(v.1 as int)) * w == -(v.1 * w)) by (nonlinear_arith);
                    lemma_cg_add(lsum(a.ns@, q, s.drop_last()), -lsum(a.ns@, q, t.drop_last()), u.1 * w, -(v.1 * w));
                }
            } else {
                assert forall|q: Rho| lsum(a.ns@, q, s) == #[trigger] lsum(a.ns@, q, t) by { let _ = lsum(a.ns@, q, k.ts@.take(i as int)); }
            }
        }
        i += 1;
    }
    proof { assert(l.ts@.take(i as int) =~= l.ts@ && k.ts@.take(i as int) =~= k.ts@); }
    true
}

/// `x - y` is `u - w + c`, or its negation: `x == y` exactly if `u - w` is `-c`, or `c`.
proof fn lemma_eqs(x: u64, y: u64, u: u64, w: u64, c: int)
    requires cg(x - y, u - w + c) || cg(x - y, w - u + c),
    ensures cg(c, 0) ==> (x == y) == (u == w), u == w && !cg(c, 0) ==> x != y,
{
    if x == y || u == w {
        vstd::arithmetic::div_mod::lemma_small_mod(0, md() as nat);
        let d = if cg(x - y, u - w + c) { u - w } else { w - u };
        assert(cg(x - y, d + c));
        if u == w { if cg(c, 0) { lemma_zero(x, y); } }
        if x == y && cg(c, 0) { lemma_cg_add(d + c, 0, c, 0); if d == u - w { lemma_zero(u, w); } else { lemma_zero(w, u); } }
    }
}

pub proof fn lemma_zero(x: u64, y: u64)
    requires cg(x - y, 0),
    ensures x == y,
{
    let d = x - y;
    if d > 0 { vstd::arithmetic::div_mod::lemma_small_mod(d as nat, md() as nat); }
    if d < 0 {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(d, md());
        vstd::arithmetic::div_mod::lemma_small_mod((d + md()) as nat, md() as nat);
    }
}

pub open spec fn cmp_is(a: Arena, fs: Seq<Fact>, op: Op, x: usize, y: usize, v: u64) -> bool {
    forall|q: Rho| facts_ok(a.ns@, q, fs) ==> #[trigger] op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) == v
}

/// `lemma_eqs` from the sums `ld` of `x - y` and `le` of `u - w`, whose constants are `dk` and `ek`.
proof fn lemma_by(x: u64, y: u64, u: u64, w: u64, ld: int, le: int, dk: u64, ek: u64, p: bool, c: u64)
    requires
        cg(ld, x - y), cg(le, u - w), p ==> ld - dk == le - ek, !p ==> cg(ld - dk, -(le - ek)),
        c == if p { dk.wrapping_sub(ek) } else { dk.wrapping_add(ek) },
    ensures c == 0 ==> (x == y) == (u == w), u == w && c != 0 ==> x != y,
{
    let g = if p { dk - ek } else { dk + ek };
    lemma_cg_wrap(g);
    assert(c == wrap(g)) by { vstd::arithmetic::div_mod::lemma_small_mod(c as nat, md() as nat); vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(g, md());
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(g - md(), md()); }
    vstd::arithmetic::div_mod::lemma_small_mod(0, md() as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(c as nat, md() as nat);
    if p { lemma_cg_add(le, u - w, g, g); } else {
        lemma_cg_add(ld - dk, -(le - ek), dk as int, dk as int);
        lemma_cg_add(g, g, le, u - w);
    }
    lemma_eqs(x, y, u, w, g);
}

/// `x` and `y` are the same sum.
fn alike(a: &Arena, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y),
    ensures r ==> forall|q: Rho| #[trigger] val(a.ns@, q, x) == val(a.ns@, q, y),
{
    if x == y { return true; }
    let d = diff(a, x, y);
    if d.ts.len() == 0 && d.k == 0 {
        proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == val(a.ns@, q, y) by { assert(lval(a.ns@, q, d) == 0); lemma_zero(val(a.ns@, q, x), val(a.ns@, q, y)); } }
        true
    } else { false }
}

/// On every valuation the facts allow, `u == w` is `v`.
pub open spec fn eq_is(a: Arena, fs: Seq<Fact>, u: usize, w: usize, v: bool) -> bool {
    forall|q: Rho| facts_ok(a.ns@, q, fs) ==> (#[trigger] val(a.ns@, q, u) == #[trigger] val(a.ns@, q, w)) == v
}

/// What the fact `i`, or two of them, says of two terms being equal: `u == w`, `u != w`; `u < w`; or `u + 1 == w` from `u < w` and `!(u + 1 < w)`; or `u == w`, where neither is below the other.
#[verifier::spinoff_prover]
fn says_eq(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: Option<(usize, usize, bool)>)
    requires a.wf(), facts_in(a.ns@, fs@), i < fs@.len(),
    ensures r matches Some((u, w, v)) ==> a.has(u) && a.has(w) && eq_is(*a, fs@, u, w, v),
{
    hide(val);
    let f = fs[i];
    proof { assert(fs@[i as int].t < a.ns@.len()); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
    let (op, u, w) = match a.ns[f.t] { Node::Bin(op, u, w) => (op, u, w), _ => return None };
    proof {
        lemma_node_bin(*a, f.t, op, u, w);
        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, f.t) == f.v by { assert(val(a.ns@, q, fs@[i as int].t) == fs@[i as int].v); }
        assert forall|q: Rho| #![trigger val(a.ns@, q, u), val(a.ns@, q, w)] val(a.ns@, q, f.t) == op_val(op, val(a.ns@, q, u), val(a.ns@, q, w)) by {}
    }
    match op {
        Op::Eq if f.v <= 1 => Some((u, w, f.v == 1)),
        Op::Lt if f.v == 1 => Some((u, w, false)),
        Op::Lt if f.v == 0 => {
            let mut k: usize = 0;
            while k < fs.len()
                invariant
                    a.wf(), facts_in(a.ns@, fs@), a.has(u), a.has(w), k <= fs@.len(),
                    forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> !(#[trigger] val(a.ns@, q, u) < #[trigger] val(a.ns@, q, w)),
                decreases fs@.len() - k,
            {
                let g = fs[k];
                proof { assert(fs@[k as int].t < a.ns@.len()); assert(node_ok(a.ns@[g.t as int], g.t as int)); }
                if let Node::Bin(Op::Lt, x, y) = a.ns[g.t] {
                    // nor the other way round
                    if g.v == 0 && alike(a, x, w) && alike(a, y, u) {
                        proof {
                            lemma_node_bin(*a, g.t, Op::Lt, x, y);
                            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies (#[trigger] val(a.ns@, q, u) == #[trigger] val(a.ns@, q, w)) == true by {
                                assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v);
                                assert(val(a.ns@, q, x) == val(a.ns@, q, w) && val(a.ns@, q, y) == val(a.ns@, q, u));
                                assert(val(a.ns@, q, g.t) == op_val(Op::Lt, val(a.ns@, q, x), val(a.ns@, q, y)));
                            }
                        }
                        return Some((u, w, true));
                    }
                    if g.v == 1 && alike(a, y, w) {
                        let d = diff(a, u, x);
                        if d.ts.len() == 0 && d.k == 1 {
                            proof {
                                lemma_node_bin(*a, g.t, Op::Lt, x, y);
                                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies (#[trigger] val(a.ns@, q, u) == #[trigger] val(a.ns@, q, w)) == true by {
                                    assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v);
                                    let (vu, vx, vw) = (val(a.ns@, q, u), val(a.ns@, q, x), val(a.ns@, q, w));
                                    assert(vx < vw) by { assert(val(a.ns@, q, y) == vw); assert(val(a.ns@, q, g.t) == op_val(Op::Lt, vx, val(a.ns@, q, y))); }
                                    assert(lval(a.ns@, q, d) == 1);
                                    lemma_cg_add(vu - vx, 1, -1, -1);
                                    assert(cg(vu - (vx + 1) as u64, 0));
                                    lemma_zero(vu, (vx + 1) as u64);
                                }
                            }
                            return Some((u, w, true));
                        }
                    }
                }
                k += 1;
            }
            None
        },
        _ => None,
    }
}

/// `x == y`, if it is decided by `u == w` being `v`; `d` is `x - y`.
#[verifier::spinoff_prover]
fn eq_by(a: &Arena, Ghost(fs): Ghost<Seq<Fact>>, x: usize, y: usize, d: &Lin, u: usize, w: usize, v: bool) -> (r: Option<u64>)
    requires a.wf(), a.has(x), a.has(y), a.has(u), a.has(w), eq_is(*a, fs, u, w, v), forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *d), val(a.ns@, q, x) - val(a.ns@, q, y)),
    ensures r matches Some(k) ==> cmp_is(*a, fs, Op::Eq, x, y, k),
{
    hide(val);
    let e = diff(a, u, w);
    let p = sums_same(a, d, &e, false);
    if !p && !sums_same(a, d, &e, true) { return None; }
    let c = if p { d.k.wrapping_sub(e.k) } else { d.k.wrapping_add(e.k) };
    let r = if c == 0 { Some(if v { 1u64 } else { 0 }) } else if v { Some(0) } else { None };
    proof {
        if let Some(k) = r {
            assert forall|q: Rho| facts_ok(a.ns@, q, fs) implies #[trigger] op_val(Op::Eq, val(a.ns@, q, x), val(a.ns@, q, y)) == k by {
                assert((val(a.ns@, q, u) == val(a.ns@, q, w)) == v);
                let _ = lsum(a.ns@, q, e.ts@);
                lemma_by(val(a.ns@, q, x), val(a.ns@, q, y), val(a.ns@, q, u), val(a.ns@, q, w), lval(a.ns@, q, *d), lval(a.ns@, q, e), d.k, e.k, p, c);
            }
        }
    }
    r
}

/// From the sums `ld` of `x - y` and `le` of `u - w`, which is 0: how far `x` is from `y`.
proof fn lemma_off(x: u64, y: u64, ld: int, le: int, dk: u64, ek: u64, p: bool, c: u64)
    requires
        cg(ld, x - y), cg(le, 0), p ==> ld - dk == le - ek, !p ==> cg(ld - dk, -(le - ek)),
        c == if p { dk.wrapping_sub(ek) } else { dk.wrapping_add(ek) },
    ensures x == wrap(y + c),
{
    let g = if p { dk - ek } else { dk + ek };
    lemma_cg_wrap(g);
    assert(c == wrap(g)) by { vstd::arithmetic::div_mod::lemma_small_mod(c as nat, md() as nat); vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(g, md());
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(g - md(), md()); }
    assert(cg(ld, g)) by {
        if p { lemma_cg_add(le, 0, g, g); } else {
            lemma_cg_add(ld - dk, -(le - ek), dk as int, dk as int);
            lemma_cg_add(g, g, le, 0);
        }
    }
    vstd::arithmetic::div_mod::lemma_small_mod(c as nat, md() as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, md() as nat);
    lemma_cg_add(x - y, c as int, y as int, y as int);
}

/// `x` is `y + d` wherever the facts hold: as sums, or by an equation that they give.
#[verifier::spinoff_prover]
pub fn off(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r matches Some(d) ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, x) == wrap(val(a.ns@, q, y) + d),
{
    hide(val);
    let d = diff(a, x, y);
    if d.ts.len() == 0 {
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) == wrap(val(a.ns@, q, y) + d.k) by {
                assert(lval(a.ns@, q, d) == d.k);
                lemma_off(val(a.ns@, q, x), val(a.ns@, q, y), d.k as int, 0, d.k, 0, true, d.k);
            }
        }
        return Some(d.k);
    }
    let mut i: usize = 0;
    while i < fs.len()
        invariant a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@), i <= fs@.len(), forall|q: Rho| cg(#[trigger] lval(a.ns@, q, d), val(a.ns@, q, x) - val(a.ns@, q, y)),
        decreases fs@.len() - i,
    {
        if let Some((u, w, true)) = says_eq(a, fs, i) {
            let e = diff(a, u, w);
            let p = sums_same(a, &d, &e, false);
            if p || sums_same(a, &d, &e, true) {
                let c = if p { d.k.wrapping_sub(e.k) } else { d.k.wrapping_add(e.k) };
                proof {
                    assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) == wrap(val(a.ns@, q, y) + c) by {
                        assert((val(a.ns@, q, u) == val(a.ns@, q, w)) == true);
                        let _ = lsum(a.ns@, q, e.ts@);
                        lemma_off(val(a.ns@, q, x), val(a.ns@, q, y), lval(a.ns@, q, d), lval(a.ns@, q, e), d.k, e.k, p, c);
                    }
                }
                return Some(c);
            }
        }
        i += 1;
    }
    None
}

/// Whether `x == y`, if the facts decide it as sums.
#[verifier::spinoff_prover]
pub fn lin_eq(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> cmp_is(*a, fs@, Op::Eq, x, y, v),
{
    hide(val);
    let d = diff(a, x, y);
    if d.ts.len() == 0 {
        proof {
            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies op_val(Op::Eq, #[trigger] val(a.ns@, q, x), val(a.ns@, q, y)) == (if d.k == 0 { 1u64 } else { 0 }) by {
                assert(lval(a.ns@, q, d) == d.k);
                vstd::arithmetic::div_mod::lemma_small_mod(d.k as nat, md() as nat);
                vstd::arithmetic::div_mod::lemma_small_mod(0, md() as nat);
                if d.k == 0 { lemma_zero(val(a.ns@, q, x), val(a.ns@, q, y)); }
            }
        }
        return Some(if d.k == 0 { 1 } else { 0 });
    }
    let mut i: usize = 0;
    while i < fs.len()
        invariant a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@), i <= fs@.len(), forall|q: Rho| cg(#[trigger] lval(a.ns@, q, d), val(a.ns@, q, x) - val(a.ns@, q, y)),
        decreases fs@.len() - i,
    {
        if let Some((u, w, b)) = says_eq(a, fs, i) {
            if let Some(v) = eq_by(a, Ghost(fs@), x, y, &d, u, w, b) { return Some(v); }
            if !b && crate::tv_stride::apart_by(a, Ghost(fs@), x, y, &d, u, w) { return Some(0); }
        }
        i += 1;
    }
    None
}

/// The comparison `t`, if the facts decide it as sums.
#[verifier::spinoff_prover]
pub fn lin(a: &Arena, fs: &Vec<Fact>, t: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) == v,
{
    hide(val);
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (op, x, y) = match a.ns[t] { Node::Bin(op, x, y) => (op, x, y), _ => return None };
    proof { lemma_node_bin(*a, t, op, x, y); }
    if let Op::Eq = op {
        let r = lin_eq(a, fs, x, y);
        proof { if let Some(v) = r { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == v by { assert(op_val(Op::Eq, val(a.ns@, q, x), val(a.ns@, q, y)) == v); } } }
        return r;
    }
    if let Op::Lt = op {
        let mut i: usize = 0;
        while i < fs.len()
            invariant a.wf(), a.has(t), a.has(x), a.has(y), facts_in(a.ns@, fs@), i <= fs@.len(), forall|q: Rho| #[trigger] val(a.ns@, q, t) == op_val(Op::Lt, val(a.ns@, q, x), val(a.ns@, q, y)),
            decreases fs@.len() - i,
        {
            let f = fs[i];
            proof { assert(fs@[i as int].t < a.ns@.len()); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
            if let Node::Bin(Op::Lt, u, w) = a.ns[f.t] {
                if alike(a, x, u) && alike(a, y, w) {
                    proof {
                        lemma_node_bin(*a, f.t, Op::Lt, u, w);
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == f.v by {
                            assert(val(a.ns@, q, fs@[i as int].t) == fs@[i as int].v);
                            assert(val(a.ns@, q, x) == val(a.ns@, q, u) && val(a.ns@, q, y) == val(a.ns@, q, w));
                        }
                    }
                    return Some(f.v);
                }
            }
            i += 1;
        }
    }
    None
}

} // verus!
