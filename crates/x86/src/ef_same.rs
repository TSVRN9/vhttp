//! **Two terms have one value, looked at case by case** (docs/x86/calls.md §2.4). The machine selects with `cmov`, `setcc` and masks where MIR branches, so that at the end of a piece
//! the same value stands as two terms. `same_val` puts the facts into both; if they still differ it takes a comparison that one of them is made of, and looks at both of its outcomes.
use crate::ef_cong::cong;
use crate::ef_iv::refute;
use crate::ef_join::one_val;
use crate::tv_case::back_to;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_mx::{add_fact, eq_under, simp};
use crate::tv_seg::facts_clone;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// How many comparisons are looked at one within the other.
pub const NEST: u8 = 4;

/// The two terms have one value where the facts hold.
pub open spec fn same(ns: Seq<Node>, fs: Seq<Fact>, x: usize, y: usize) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(ns, q, x) == val(ns, q, y) }

/// The first comparison that `x` or `y` is made of and the facts do not know.
fn open_cmp(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r matches Some(c) ==> a.has(c) && forall|q: Rho| #[trigger] val(a.ns@, q, c) <= 1,
{
    let _ = a.ns.len();
    let n = if x < y { y + 1 } else { x + 1 };
    let mut on: Vec<bool> = Vec::new();
    while on.len() < n
        invariant n <= a.ns@.len(), on@.len() <= n,
        decreases n - on@.len(),
    {
        let i = on.len();
        on.push(i == x || i == y);
    }
    let mut best: Option<usize> = None;
    let mut i = n;
    while i > 0
        invariant a.wf(), i <= n, n <= a.ns@.len(), on@.len() == n, facts_in(a.ns@, fs@), best matches Some(c) ==> a.has(c) && forall|q: Rho| #[trigger] val(a.ns@, q, c) <= 1,
        decreases i,
    {
        i -= 1;
        if !on[i] { continue; }
        proof { assert(node_ok(a.ns@[i as int], i as int)); }
        match a.ns[i] {
            Node::Bin(_, u, w) => {
                on.set(u, true);
                on.set(w, true);
                if cmp_node(a, i) && known(a, fs, i).is_none() { best = Some(i); }
            },
            Node::Low(_, u) => { on.set(u, true); },
            _ => {},
        }
    }
    best
}

/// The low bytes of two sums with the same constant: those of what it is added to.
fn bared(a: &mut Arena, u: usize, w: usize) -> (r: Option<(usize, usize)>)
    requires old(a).wf(), old(a).has(u), old(a).has(w),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((x, y)) ==> final(a).has(x) && final(a).has(y) && forall|q: Rho| #[trigger] val(final(a).ns@, q, x) == val(final(a).ns@, q, y) ==> val(old(a).ns@, q, u) == val(old(a).ns@, q, w),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[u as int], u as int)); assert(node_ok(a.ns@[w as int], w as int)); }
    let (n, x, y) = match (a.ns[u], a.ns[w]) { (Node::Low(n, x), Node::Low(k, y)) => if n == k && (n == 1 || n == 2 || n == 4) { (n, x, y) } else { return None }, _ => return None };
    proof { assert(node_ok(a.ns@[x as int], x as int)); assert(node_ok(a.ns@[y as int], y as int)); }
    let (p, q, c) = match (a.ns[x], a.ns[y]) { (Node::Bin(Op::Add, p, c), Node::Bin(Op::Add, q, d)) => if c == d { (p, q, c) } else { return None }, _ => return None };
    let s = low(a, n, p);
    let ghost a1 = *a;
    let t = low(a, n, q);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|r: Rho| #[trigger] val(a.ns@, r, s) == val(a.ns@, r, t) implies val(a0.ns@, r, u) == val(a0.ns@, r, w) by {
            lemma_ext_val(a1, *a, r, s);
            lemma_ext_val(a0, a1, r, q);
            let (vp, vq, vc) = (val(a0.ns@, r, p), val(a0.ns@, r, q), val(a0.ns@, r, c));
            assert(vp as nat % bmod(n) == vq as nat % bmod(n));
            crate::tv_lows::lemma_mod_arith(n, vp, vc, Op::Add);
            crate::tv_lows::lemma_mod_arith(n, vq, vc, Op::Add);
            assert(val(a0.ns@, r, x) == op_val(Op::Add, vp, vc));
            assert(val(a0.ns@, r, y) == op_val(Op::Add, vq, vc));
            assert(val(a0.ns@, r, u) == val(a0.ns@, r, x) as nat % bmod(n));
            assert(val(a0.ns@, r, w) == val(a0.ns@, r, y) as nat % bmod(n));
        }
    }
    Some((s, t))
}

/// That the two differ goes with no valuation that meets the facts: `1`, and an `h` below 2 that is not 0.
fn no_other(a: &mut Arena, fs: &Vec<Fact>, u: usize, w: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(u), old(a).has(w), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> same(old(a).ns@, fs@, u, w),
{
    let ghost a0 = *a;
    let o = bared(a, u, w);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, fs@); lemma_ext(a0, a1); }
    let (x, y) = match o { Some(o) => o, None => (u, w) };
    let r = not_apart(a, fs, x, y);
    proof {
        lemma_ext_trans(a0, a1, *a);
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, u) == val(a0.ns@, q, w) by {
                assert(facts_ok(a1.ns@, q, fs@));
                assert(val(a1.ns@, q, x) == val(a1.ns@, q, y));
                lemma_ext_val(a0, a1, q, u);
                lemma_ext_val(a0, a1, q, w);
            }
        }
    }
    r
}

fn not_apart(a: &mut Arena, fs: &Vec<Fact>, u: usize, w: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(u), old(a).has(w), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> same(old(a).ns@, fs@, u, w),
{
    let ghost a0 = *a;
    let e = bin(a, Op::Eq, u, w, 8);
    proof { lemma_facts_ext(a0, *a, fs@); }
    let mut g = facts_clone(fs);
    add_fact(a, &mut g, e, 0);
    let r = refute(a, &g, 100);
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, u) == val(a0.ns@, q, w) by {
                assert(facts_ok(a.ns@, q, fs@));
                assert(val(a.ns@, q, e) == op_val(Op::Eq, val(a0.ns@, q, u), val(a0.ns@, q, w)));
                assert(!facts_ok(a.ns@, q, g@));
            }
        }
    }
    r
}

/// `u` and `w` are the same if the comparison `c` has the value `v`.
fn one_case(a: &mut Arena, fs: &Vec<Fact>, c: usize, v: u64, u: usize, w: usize, depth: u8) -> (r: bool)
    requires old(a).wf(), old(a).has(c), old(a).has(u), old(a).has(w), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) && val(old(a).ns@, q, c) == v ==> val(old(a).ns@, q, u) == val(old(a).ns@, q, w),
    decreases depth, 1nat,
{
    // the facts say that this is not the case
    if let Some(d) = crate::tv_case::decide(a, fs, c) { if d != v { return true; } }
    let mut g = facts_clone(fs);
    add_fact(a, &mut g, c, v);
    let ghost a0 = *a;
    let r = refute(a, &g, 400) || same_val(a, &g, u, w, depth);
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) && val(a0.ns@, q, c) == v implies val(a0.ns@, q, u) == val(a0.ns@, q, w) by { assert(facts_ok(a0.ns@, q, g@)); }
        }
    }
    r
}

/// `w` is known and the facts give `u` that value, once they are put into it again.
fn value(a: &mut Arena, fs: &Vec<Fact>, u: usize, w: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(u), old(a).has(w), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> same(old(a).ns@, fs@, u, w),
{
    match known(a, fs, w) { Some(v) => match crate::tv_case::decide(a, fs, u) { Some(d) => d == v, None => false }, None => false }
}

/// **`x` and `y` have one value where the facts hold.** The arena is left as it was.
pub fn same_val(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize, depth: u8) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> same(old(a).ns@, fs@, x, y),
    decreases depth, 0nat,
{
    if one_val(a, fs, x, y) { return true; }
    let ghost a0 = *a;
    let n = a.ns.len();
    let r = eq_under(a, fs, x, y);
    back_to(a, n, Ghost(a0));
    if r || depth == 0 { return r; }
    let u = simp(a, fs, x, 32);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, fs@); }
    let w = simp(a, fs, y, 32);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_facts_ext(a0, a2, fs@); }
    // what the first rewriting brought to light the facts may tell more of
    let r1 = one_val(a, fs, u, w) || value(a, fs, u, w) || cong(a, fs, u, w) || ((u != x || w != y) && eq_under(a, fs, u, w));
    let ghost a3 = *a;
    proof { lemma_ext(a2, a2); lemma_ext_trans(a0, a2, a3); lemma_facts_ext(a0, a3, fs@); }
    let mut r = r1;
    if !r {
        if let Some(c) = open_cmp(a, fs, u, w) {
            r = one_case(a, fs, c, 1, u, w, depth - 1);
            if r { r = one_case(a, fs, c, 0, u, w, depth - 1); }
        } else {
            r = no_other(a, fs, u, w);
        }
    }
    proof {
        lemma_ext(a3, a3);
        assert(ext(a3, *a));
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, x) == val(a0.ns@, q, y) by {
                assert(facts_ok(a1.ns@, q, fs@));
                assert(facts_ok(a2.ns@, q, fs@));
                assert(val(a1.ns@, q, u) == val(a0.ns@, q, x));
                lemma_ext_val(a1, a2, q, u);
                assert(val(a2.ns@, q, w) == val(a1.ns@, q, y));
                lemma_ext_val(a0, a1, q, y);
                if !r1 {
                    assert(facts_ok(a3.ns@, q, fs@));
                    lemma_ext_val(a2, a3, q, u);
                    lemma_ext_val(a2, a3, q, w);
                    assert(val(a3.ns@, q, u) == val(a3.ns@, q, w));
                }
                assert(val(a2.ns@, q, u) == val(a2.ns@, q, w));
            }
        }
    }
    proof { lemma_ext_trans(a0, a3, *a); }
    back_to(a, n, Ghost(a0));
    r
}

/// **`x` has the value `v` where the facts hold**: by them, or looked at case by case. The arena is left as it was.
pub fn is_val(a: &mut Arena, fs: &Vec<Fact>, x: usize, v: u64) -> (r: bool)
    requires old(a).wf(), old(a).has(x), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, x) == v,
{
    if let Some(c) = known(a, fs, x) { return c == v; }
    let ghost a0 = *a;
    let n = a.ns.len();
    let d = crate::tv_case::decide(a, fs, x);
    back_to(a, n, Ghost(a0));
    if let Some(c) = d { return c == v; }
    let k = konst(a, v);
    proof { lemma_facts_ext(a0, *a, fs@); }
    let ghost a1 = *a;
    let r = same_val(a, fs, x, k, NEST);
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, x) == v by {
                assert(facts_ok(a1.ns@, q, fs@));
                lemma_ext_val(a0, a1, q, x);
                assert(val(a1.ns@, q, k) == v);
            }
        }
    }
    back_to(a, n, Ghost(a0));
    r
}

} // verus!
