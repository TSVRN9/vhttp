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

/// The first comparison that `x` or `y` is made of and the facts do not know, but before it one with a number, of a term that the facts bound already: the case may leave that one value. Without any, the first lowest bit of a word (`v & 1`), which a mask is made of.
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
    let mut low: Option<usize> = None;
    let mut near: Option<usize> = None;
    let mut i = n;
    while i > 0
        invariant a.wf(), i <= n, n <= a.ns@.len(), on@.len() == n, facts_in(a.ns@, fs@), best matches Some(c) ==> a.has(c) && forall|q: Rho| #[trigger] val(a.ns@, q, c) <= 1,
            low matches Some(c) ==> a.has(c) && forall|q: Rho| #[trigger] val(a.ns@, q, c) <= 1,
            near matches Some(c) ==> a.has(c) && forall|q: Rho| #[trigger] val(a.ns@, q, c) <= 1,
        decreases i,
    {
        i -= 1;
        if !on[i] { continue; }
        proof { assert(node_ok(a.ns@[i as int], i as int)); }
        match a.ns[i] {
            Node::Bin(_, u, w) => {
                on.set(u, true);
                on.set(w, true);
                if cmp_node(a, i) { if known(a, fs, i).is_none() { best = Some(i); if as_const(a, w).is_some() && bounded(a, fs, u) { near = Some(i); } } }
                else if best.is_none() && is_bit(a, i) && known(a, fs, i).is_none() { low = Some(i); }
            },
            Node::Low(_, u) => { on.set(u, true); },
            _ => {},
        }
    }
    if near.is_some() { near } else if best.is_some() { best } else { low }
}

/// The facts say of the term itself how large it is.
fn bounded(a: &Arena, fs: &Vec<Fact>, t: usize) -> bool
    requires a.wf(), facts_in(a.ns@, fs@),
{
    let mut i: usize = 0;
    while i < fs.len()
        invariant a.wf(), facts_in(a.ns@, fs@),
        decreases fs.len() - i,
    {
        proof { assert(a.has(fs@[i as int].t)); }
        if let Node::Bin(Op::Lt, x, y) = a.ns[fs[i].t] {
            proof { assert(node_ok(a.ns@[fs@[i as int].t as int], fs@[i as int].t as int)); }
            if x == t && as_const(a, y).is_some() { return true; }
        }
        i += 1;
    }
    false
}

/// Is `i` the lowest bit of something?
fn is_bit(a: &Arena, i: usize) -> (r: bool)
    requires a.wf(), a.has(i),
    ensures r ==> forall|q: Rho| #[trigger] val(a.ns@, q, i) <= 1,
{
    let (x, w) = match a.ns[i] { Node::Bin(Op::And, x, w) => (x, w), _ => return false };
    proof { lemma_node_bin(*a, i, Op::And, x, w); }
    match as_const(a, w) { Some(1) => {}, _ => return false }
    proof {
        lemma_node_const(*a, w, 1);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, i) <= 1 by {
            let v = val(a.ns@, q, x);
            assert(v & 1 <= 1) by (bit_vector);
            assert(val(a.ns@, q, w) == 1);
        }
    }
    true
}

/// `p + c` with `d` less: `p` itself if that is all.
fn less(a: &mut Arena, p: usize, c: u64, d: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(p), d <= c,
    ensures final(a).wf(), ext(*old(a), *final(a)), final(a).has(r), forall|q: Rho| op_val(Op::Add, #[trigger] val(final(a).ns@, q, r), d) == op_val(Op::Add, val(old(a).ns@, q, p), c),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if c == d { return p; }
    let e = konst(a, c - d);
    let ghost a1 = *a;
    let r = bin(a, Op::Add, p, e, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| op_val(Op::Add, #[trigger] val(a.ns@, q, r), d) == op_val(Op::Add, val(a0.ns@, q, p), c) by {
            lemma_ext_val(a0, a1, q, p);
            let v = val(a0.ns@, q, p);
            assert(val(a.ns@, q, r) == op_val(Op::Add, v, (c - d) as u64));
            lemma_less(v, c, d);
        }
    }
    r
}

proof fn lemma_less(v: u64, c: u64, d: u64)
    requires d <= c,
    ensures op_val(Op::Add, op_val(Op::Add, v, (c - d) as u64), d) == op_val(Op::Add, v, c),
{
    let (e, m) = (c - d, 0x1_0000_0000_0000_0000int);
    // once round at most, on either way
    if v + e >= m { assert((v + e) % m == v + e - m) by { lemma_round(v + e, m); } assert((v + c) % m == v + c - m) by { lemma_round(v + c, m); } }
    else if v + c >= m { assert((v + c) % m == v + c - m) by { lemma_round(v + c, m); } }
}

proof fn lemma_round(x: int, m: int)
    requires m <= x < 2 * m,
    ensures x % m == x - m,
{
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(x, m, m);
    vstd::arithmetic::div_mod::lemma_small_mod((x - m) as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_mod_self_0(m);
    vstd::arithmetic::div_mod::lemma_mod_twice(x, m);
}

/// What a sum with a constant under low bytes is made of.
proof fn lemma_low_sum(ns: Seq<Node>, u: usize, x: usize, p: usize, i: usize, n: u8, c: u64, r: Rho)
    requires u < ns.len(), x < u, p < x, i < x, ns[u as int] == Node::Low(n, x), ns[x as int] == Node::Bin(Op::Add, p, i), ns[i as int] == Node::Const(c), n == 1 || n == 2 || n == 4,
    ensures val(ns, r, u) as nat == op_val(Op::Add, val(ns, r, p), c) as nat % bmod(n),
{
    assert(val(ns, r, i) == c);
    assert(val(ns, r, x) == op_val(Op::Add, val(ns, r, p), c));
    assert(val(ns, r, u) == (val(ns, r, x) as nat % bmod(n)) as u64);
    assert(bmod(n) <= 0x1_0000_0000);
}

proof fn lemma_bared(n: u8, vp: u64, vq: u64, m: u64, x: u64, y: u64)
    requires vp as nat % bmod(n) == vq as nat % bmod(n), x == op_val(Op::Add, vp, m), y == op_val(Op::Add, vq, m), n == 1 || n == 2 || n == 4,
    ensures x as nat % bmod(n) == y as nat % bmod(n),
{
    crate::tv_lows::lemma_mod_arith(n, vp, m, Op::Add);
    crate::tv_lows::lemma_mod_arith(n, vq, m, Op::Add);
}

/// The low bytes of two sums with a constant: those of the two with the smaller constant left out of both.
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
    let (p, q, i, j) = match (a.ns[x], a.ns[y]) { (Node::Bin(Op::Add, p, c), Node::Bin(Op::Add, q, d)) => (p, q, c, d), _ => return None };
    let (c, d) = match (a.ns[i], a.ns[j]) { (Node::Const(c), Node::Const(d)) => (c, d), _ => return None };
    let m = if c < d { c } else { d };
    let p1 = less(a, p, c, m);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let q1 = less(a, q, d, m);
    let ghost a2 = *a;
    let s = low(a, n, p1);
    let ghost a3 = *a;
    let t = low(a, n, q1);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, *a);
        assert forall|r: Rho| #[trigger] val(a.ns@, r, s) == val(a.ns@, r, t) implies val(a0.ns@, r, u) == val(a0.ns@, r, w) by {
            lemma_ext_val(a3, *a, r, s);
            lemma_ext_val(a1, a2, r, p1);
            lemma_ext_val(a2, a3, r, q1);
            lemma_ext_val(a0, a1, r, q);
            lemma_low_sum(a0.ns@, u, x, p, i, n, c, r);
            lemma_low_sum(a0.ns@, w, y, q, j, n, d, r);
            lemma_bared(n, val(a2.ns@, r, p1), val(a2.ns@, r, q1), m, op_val(Op::Add, val(a0.ns@, r, p), c), op_val(Op::Add, val(a0.ns@, r, q), d));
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
    // the bare parts may be what the facts order, neither of them below the other
    let mut r = o.is_some() && eq_under(a, fs, x, y);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_facts_ext(a1, a2, fs@); lemma_ext(a2, a2); lemma_ext(a1, a2); }
    if !r {
        r = not_apart(a, fs, x, y);
        proof { if r { assert forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, fs@) implies val(a1.ns@, q, x) == val(a1.ns@, q, y) by { assert(facts_ok(a2.ns@, q, fs@)); lemma_ext_val(a1, a2, q, x); lemma_ext_val(a1, a2, q, y); } } }
    }
    proof {
        lemma_ext_trans(a0, a2, *a);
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

/// `facts`, and what the comparisons among those from the `k`th on say in the form that `simp` gives them under `few` of the facts. Not the others: what is at a place is told by the
/// shape of a fact, the read first (`ef_match::known_as`).
pub fn restated(a: &mut Arena, facts: Vec<Fact>, k: usize, few: &Vec<Fact>) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), facts_in(old(a).ns@, few@), forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, facts@) ==> facts_ok(old(a).ns@, q, few@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    let n = facts.len();
    restate(a, facts, k, n, 0, few)
}

/// What the comparison `t` can tell of has both its sides, and so comes after them in the arena; not after `t`, since it may have the comparison the other way round: a choice made by `x < y` is
/// told by `y < x` too.
fn after(a: &Arena, t: usize) -> (r: usize)
    requires a.wf(), a.has(t),
{
    let (mut t, mut left) = (t, 4u8);
    while left > 0
        invariant a.wf(), a.has(t),
        decreases left,
    {
        proof { assert(node_ok(a.ns@[t as int], t as int)); }
        match a.ns[t] {
            Node::Bin(Op::Lt | Op::Eq, x, y) => {
                if let Node::Const(_) = a.ns[y] { if cmp_node(a, x) { t = x; left -= 1; continue; } }
                return if x < y { y } else { x };
            },
            _ => return t,
        }
    }
    t
}

/// Those from the `k`th on, once more under what they say themselves, for the comparisons before the `k`th that may be made of what they compare: a term's parts come before it in the
/// arena.
/// So a choice that the machine has compared, `x - (y & -(x < y))`, is written without the choice as soon as MIR has compared `x` with `y`.
pub fn settled(a: &mut Arena, facts: Vec<Fact>, k: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    let mut few: Vec<Fact> = Vec::new();
    let mut low = usize::MAX;
    let mut i = k;
    while i < facts.len()
        invariant a.wf(), facts_in(a.ns@, facts@), facts_in(a.ns@, few@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) ==> facts_ok(a.ns@, q, few@),
        decreases facts.len() - i,
    {
        let x = facts[i];
        proof { assert(a.has(facts@[i as int].t)); }
        if cmp_node(a, x.t) {
            let l = after(a, x.t);
            if l < low { low = l; }
            // with what it says of its parts: `(x < y) == 0` that is false is `x < y`
            proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) implies val(a.ns@, q, x.t) == x.v by { assert(val(a.ns@, q, facts@[i as int].t) == facts@[i as int].v); } }
            crate::tv_mx::add_fact(a, &mut few, x.t, x.v);
        }
        // with the one before it that makes its two sides one, which a term may have without any comparison
        if x.v == 0 {
            if let Some(g) = evens(a, &facts, x.t) {
                low = 0;
                let ghost f0 = few@;
                let mut j: usize = 0;
                while j < g.len()
                    invariant
                        a.wf(), facts_in(a.ns@, facts@), facts_in(a.ns@, few@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) ==> facts_ok(a.ns@, q, few@),
                        forall|l: int| 0 <= l < g@.len() ==> exists|n: int| 0 <= n < facts@.len() && facts@[n] == #[trigger] g@[l],
                    decreases g.len() - j,
                {
                    let ghost f1 = few@;
                    few.push(g[j]);
                    proof {
                        let n = choose|n: int| 0 <= n < facts@.len() && facts@[n] == g@[j as int];
                        assert(facts@[n] == g@[j as int]);
                        assert forall|l: int| 0 <= l < few@.len() implies (#[trigger] few@[l]).t < a.ns@.len() by { if l < f1.len() { assert(few@[l] == f1[l]); } }
                        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) implies facts_ok(a.ns@, q, few@) by {
                            assert(val(a.ns@, q, facts@[n].t) == facts@[n].v);
                            assert forall|l: int| 0 <= l < few@.len() implies val(a.ns@, q, (#[trigger] few@[l]).t) == few@[l].v by { if l < f1.len() { assert(few@[l] == f1[l]); } }
                        }
                    }
                    j += 1;
                }
            }
        }
        i += 1;
    }
    proof { lemma_ext(*a, *a); }
    if few.len() == 0 { return facts; }
    let n = if k < facts.len() { k } else { facts.len() };
    restate(a, facts, 0, n, low, &few)
}

/// `t` shifts by a sum, as far as `depth` terms down.
fn has_shift(a: &Arena, t: usize, depth: u8) -> (r: bool)
    requires a.wf(), a.has(t),
    decreases depth,
{
    if depth == 0 { return false; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(Op::Shl, _, y) => as_const(a, y).is_none(),
        Node::Bin(_, x, y) => has_shift(a, x, depth - 1) || has_shift(a, y, depth - 1),
        Node::Low(_, x) => has_shift(a, x, depth - 1),
        _ => false,
    }
}

/// The counts that `t` shifts by, without their masks, as far as `depth` terms down.
fn counts(a: &Arena, t: usize, depth: u8, r: &mut Vec<usize>)
    requires a.wf(), a.has(t), forall|j: int| 0 <= j < old(r)@.len() ==> a.has(#[trigger] old(r)@[j]),
    ensures forall|j: int| 0 <= j < final(r)@.len() ==> a.has(#[trigger] final(r)@[j]),
    decreases depth,
{
    if depth == 0 { return; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(Op::Shl, _, y) => {
            proof { assert(node_ok(a.ns@[y as int], y as int)); }
            let z = match a.ns[y] { Node::Bin(Op::And, z, _) => z, _ => y };
            let mut i = 0;
            while i < r.len()
                invariant r@ == old(r)@, forall|j: int| 0 <= j < old(r)@.len() ==> a.has(#[trigger] old(r)@[j]),
                decreases r.len() - i,
            {
                if r[i] == z { return; }
                i += 1;
            }
            if as_const(a, z).is_none() { r.push(z); }
        },
        Node::Bin(_, x, y) => { counts(a, x, depth - 1, r); counts(a, y, depth - 1, r); },
        Node::Low(_, x) => counts(a, x, depth - 1, r),
        _ => {},
    }
}

/// `facts`, and that each of the counts `cs` is, as a number of 32 bits, the form of it that `simp` gives under `few` of the facts: what bounds the one bounds the other.
fn alike(a: &mut Arena, facts: Vec<Fact>, cs: &Vec<usize>, few: &Vec<Fact>) -> (r: Vec<Fact>)
    requires
        old(a).wf(), facts_in(old(a).ns@, facts@), facts_in(old(a).ns@, few@), forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, facts@) ==> facts_ok(old(a).ns@, q, few@),
        forall|j: int| 0 <= j < cs@.len() ==> old(a).has(#[trigger] cs@[j]),
    ensures
        r@.len() >= facts@.len(), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, r@) ==> facts_ok(final(a).ns@, q, facts@),
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    let ghost (a0, f0) = (*a, facts@);
    let mut r = facts;
    let mut i = 0;
    proof { lemma_ext(a0, a0); }
    while i < cs.len()
        invariant
            a0.wf(), a.wf(), ext(a0, *a), facts_in(a0.ns@, f0), facts_in(a0.ns@, few@), facts_in(a.ns@, r@), forall|j: int| 0 <= j < cs@.len() ==> a0.has(#[trigger] cs@[j]),
            r@.len() >= f0.len(), r@.take(f0.len() as int) == f0,
            forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, f0) ==> facts_ok(a0.ns@, q, few@),
            forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) ==> facts_ok(a.ns@, q, r@),
        decreases cs.len() - i,
    {
        let ghost (a1, r1) = (*a, r@);
        proof { assert(a0.has(cs@[i as int])); lemma_facts_ext(a0, a1, few@); }
        let x = low(a, 4, cs[i]);
        let ghost a2 = *a;
        proof { lemma_ext_trans(a0, a1, a2); lemma_facts_ext(a0, a2, few@); }
        let d = simp(a, few, x, 16);
        let ghost a3 = *a;
        proof { lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a1, a2, a3); }
        i += 1;
        let e = intern(a, Node::Bin(Op::Eq, x, d));
        proof { lemma_node_bin(*a, e, Op::Eq, x, d); lemma_ext_trans(a0, a3, *a); lemma_ext_trans(a1, a3, *a); lemma_facts_ext(a1, *a, r1); }
        if d != x { r.push(Fact { t: e, v: 1 }); }
        proof {
            assert(r@.take(f0.len() as int) =~= f0);
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) implies facts_ok(a.ns@, q, r@) by {
                lemma_facts_ext(a0, *a, f0);
                lemma_facts_ext(a0, a1, f0);
                assert(facts_ok(a0.ns@, q, f0));
                assert(facts_ok(a1.ns@, q, f0));
                assert(facts_ok(a1.ns@, q, r1));
                assert(facts_ok(a2.ns@, q, few@));
                lemma_ext_val(a2, a3, q, x);
                lemma_ext_val(a3, *a, q, x);
                lemma_ext_val(a3, *a, q, d);
                assert(val(a.ns@, q, e) == 1);
                assert(facts_ok(a.ns@, q, r1));
            }
        }
    }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, r@) implies facts_ok(a.ns@, q, f0) by {
            assert forall|j: int| 0 <= j < f0.len() implies val(a.ns@, q, (#[trigger] f0[j]).t) == f0[j].v by { assert(r@.take(f0.len() as int)[j] == r@[j]); }
        }
    }
    r
}

/// Those from the `k`th on that shift by a count that is no constant, once more under what is known of the order of other terms: how far the count goes tells whether `1 << (b + 1)` is `2 << b`
/// (`ef_shls::shift`).
pub fn shifted(a: &mut Arena, facts: Vec<Fact>, k: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    proof { lemma_ext(*a, *a); }
    let mut cs: Vec<usize> = Vec::new();
    let mut i = k;
    while i < facts.len()
        invariant a.wf(), facts_in(a.ns@, facts@), forall|j: int| 0 <= j < cs@.len() ==> a.has(#[trigger] cs@[j]),
        decreases facts.len() - i,
    {
        proof { assert(a.has(facts@[i as int].t)); }
        counts(a, facts[i].t, 8, &mut cs);
        i += 1;
    }
    if cs.len() == 0 { return facts; }
    let mut few: Vec<Fact> = Vec::new();
    i = 0;
    while i < facts.len()
        invariant a.wf(), facts_in(a.ns@, facts@), forall|j: int| 0 <= j < few@.len() ==> exists|l: int| 0 <= l < facts@.len() && facts@[l] == #[trigger] few@[j],
        decreases facts.len() - i,
    {
        let x = facts[i];
        proof { assert(a.has(facts@[i as int].t)); }
        if matches!(a.ns[x.t], Node::Bin(Op::Lt, _, _)) && !has_shift(a, x.t, 8) { few.push(x); }
        i += 1;
    }
    let n = facts.len();
    let ghost (a0, f0) = (*a, facts@);
    let fs = alike(a, facts, &cs, &few);
    let ghost (a1, f1) = (*a, fs@);
    proof {
        lemma_facts_ext(a0, a1, few@);
        lemma_facts_ext(a0, a1, f0);
        assert forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f1) implies facts_ok(a1.ns@, q, few@) by { assert(facts_ok(a1.ns@, q, f0)); assert(facts_ok(a0.ns@, q, f0)); assert(facts_ok(a0.ns@, q, few@)); }
    }
    let r = restate(a, fs, k, n, 0, &few);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) implies facts_ok(a.ns@, q, r@) by {
            lemma_facts_ext(a1, *a, f0);
            lemma_facts_ext(a1, *a, f1);
            assert(facts_ok(a1.ns@, q, f0));
            assert(facts_ok(a1.ns@, q, f1));
            assert(facts_ok(a.ns@, q, f1));
        }
    }
    r
}

/// `restated` from the `k`th to the `n`th, for those that come after `low` in the arena.
pub fn restate(a: &mut Arena, facts: Vec<Fact>, k: usize, n: usize, low: usize, few: &Vec<Fact>) -> (r: Vec<Fact>)
    requires n <= facts@.len(), old(a).wf(), facts_in(old(a).ns@, facts@), facts_in(old(a).ns@, few@), forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, facts@) ==> facts_ok(old(a).ns@, q, few@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    let ghost (a0, f0) = (*a, facts@);
    let mut r = facts;
    let mut i = k;
    proof { lemma_ext(a0, a0); }
    while i < n
        invariant
            a0.wf(), a.wf(), ext(a0, *a), facts_in(a0.ns@, f0), facts_in(a0.ns@, few@), n <= f0.len() <= r@.len(), r@.take(f0.len() as int) == f0, facts_in(a.ns@, r@),
            forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, f0) ==> facts_ok(a0.ns@, q, few@),
            forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) ==> facts_ok(a.ns@, q, r@),
        decreases (if i < n { n - i } else { 0 }),
    {
        let x = r[i];
        proof { assert(r@.take(f0.len() as int)[i as int] == f0[i as int]); assert(facts_in(a.ns@, r@)); assert(a.has(r@[i as int].t)); }
        // and a mask that is 0 or a number put together from its bytes, which MIR branches on as they stand
        if x.t < low || !(cmp_node(a, x.t) || x.v == 0 && matches!(a.ns[x.t], Node::Bin(Op::And, _, _)) || matches!(a.ns[x.t], Node::Bin(Op::Or, _, _))) { i += 1; continue; }
        let ghost (a1, r1) = (*a, r@);
        proof { lemma_facts_ext(a0, a1, few@); }
        let d = simp(a, few, x.t, 16);
        proof { lemma_ext_trans(a0, a1, *a); lemma_facts_ext(a1, *a, r1); }
        if d != x.t { r.push(Fact { t: d, v: x.v }); }
        proof {
            assert(r@.take(f0.len() as int) =~= f0);
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) implies facts_ok(a.ns@, q, r@) by {
                lemma_facts_ext(a0, a1, f0);
                lemma_facts_ext(a1, *a, f0);
                assert(facts_ok(a1.ns@, q, f0));
                assert(facts_ok(a1.ns@, q, r1));
                assert(val(a1.ns@, q, r1[i as int].t) == r1[i as int].v);
                assert(facts_ok(a0.ns@, q, f0));
                assert(facts_ok(a1.ns@, q, few@));
                assert(val(a.ns@, q, d) == x.v);
                assert(facts_ok(a.ns@, q, r1));
            }
        }
        i += 1;
    }
    r
}

/// The two facts that make the sides of the comparison `c` the same, if `fs` has them: neither is less than the other.
fn evens(a: &Arena, fs: &Vec<Fact>, c: usize) -> (r: Option<Vec<Fact>>)
    requires a.wf(), a.has(c), facts_in(a.ns@, fs@),
    ensures
        r matches Some(g) ==> facts_in(a.ns@, g@) && forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> facts_ok(a.ns@, q, g@),
        r matches Some(g) ==> forall|l: int| 0 <= l < g@.len() ==> exists|n: int| 0 <= n < fs@.len() && fs@[n] == #[trigger] g@[l],
{
    let (x, y) = match a.ns[c] { Node::Bin(Op::Lt, x, y) => (x, y), _ => return None };
    let (mut i, mut j): (Option<usize>, Option<usize>) = (None, None);
    let mut k: usize = 0;
    while k < fs.len()
        invariant facts_in(a.ns@, fs@), k <= fs@.len(), i matches Some(i) ==> i < fs@.len(), j matches Some(j) ==> j < fs@.len(),
        decreases fs.len() - k,
    {
        let f = fs[k];
        proof { assert(a.has(fs@[k as int].t)); }
        if f.v == 0 {
            if f.t == c { i = Some(k); }
            if let Node::Bin(Op::Lt, u, w) = a.ns[f.t] { if u == y && w == x { j = Some(k); } }
        }
        k += 1;
    }
    let (i, j) = match (i, j) { (Some(i), Some(j)) => (i, j), _ => return None };
    let mut g: Vec<Fact> = Vec::new();
    g.push(fs[i]);
    g.push(fs[j]);
    proof {
        assert(fs@[i as int] == g@[0] && fs@[j as int] == g@[1]);
        assert(a.has(fs@[i as int].t) && a.has(fs@[j as int].t));
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies facts_ok(a.ns@, q, g@) by { assert(val(a.ns@, q, fs@[i as int].t) == fs@[i as int].v); assert(val(a.ns@, q, fs@[j as int].t) == fs@[j as int].v); }
    }
    Some(g)
}

/// A side of the comparison `c` that the facts leave one value only, as `x < 0x12c0` that is false and `x < 0x12c1` that is true do.
fn pinned(a: &Arena, fs: &Vec<Fact>, c: usize) -> (r: Option<Fact>)
    requires a.wf(), a.has(c), facts_in(a.ns@, fs@),
    ensures r matches Some(f) ==> a.has(f.t) && forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, f.t) == f.v,
{
    proof { assert(node_ok(a.ns@[c as int], c as int)); }
    let (x, y) = match a.ns[c] { Node::Bin(Op::Lt, x, y) | Node::Bin(Op::Eq, x, y) => (x, y), _ => return None };
    let t = if as_const(a, y).is_some() { x } else if as_const(a, x).is_some() { y } else { return None };
    let (lo, hi) = range(a, fs, t);
    if lo != hi { return None; }
    Some(Fact { t, v: lo })
}

/// A fact says of a constant that it is another, or two facts say different things of one term.
pub fn clash(a: &Arena, fs: &Vec<Fact>) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| !#[trigger] facts_ok(a.ns@, q, fs@),
{
    let mut i: usize = 0;
    while i < fs.len()
        invariant a.wf(), facts_in(a.ns@, fs@),
        decreases fs.len() - i,
    {
        let x = fs[i];
        proof { assert(a.has(fs@[i as int].t)); }
        if let Node::Const(c) = a.ns[x.t] {
            if c != x.v {
                proof { assert forall|q: Rho| !#[trigger] facts_ok(a.ns@, q, fs@) by { if facts_ok(a.ns@, q, fs@) { assert(val(a.ns@, q, fs@[i as int].t) == fs@[i as int].v); } } }
                return true;
            }
        }
        // or of one term two things
        let mut j: usize = 0;
        while j < i
            invariant i < fs@.len(), x == fs@[i as int],
            decreases i - j,
        {
            if fs[j].t == x.t && fs[j].v != x.v {
                proof { assert forall|q: Rho| !#[trigger] facts_ok(a.ns@, q, fs@) by { if facts_ok(a.ns@, q, fs@) { assert(val(a.ns@, q, fs@[i as int].t) == x.v); assert(val(a.ns@, q, fs@[j as int].t) == fs@[j as int].v); } } }
                return true;
            }
            j += 1;
        }
        i += 1;
    }
    false
}

/// The facts with one more, which they give.
pub fn also(a: &Arena, facts: Vec<Fact>, f: Fact) -> (r: Vec<Fact>)
    requires a.wf(), facts_in(a.ns@, facts@), a.has(f.t), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) ==> val(a.ns@, q, f.t) == f.v,
    ensures r@ == facts@.push(f), facts_in(a.ns@, r@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) ==> facts_ok(a.ns@, q, r@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, r@) ==> facts_ok(a.ns@, q, facts@),
{
    let ghost g0 = facts@;
    let mut g = facts;
    g.push(f);
    proof {
        assert forall|j: int| 0 <= j < g@.len() implies (#[trigger] g@[j]).t < a.ns@.len() by { if j < g0.len() { assert(g@[j] == g0[j]); } }
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, g0) implies facts_ok(a.ns@, q, g@) by {
            assert forall|j: int| 0 <= j < g@.len() implies val(a.ns@, q, (#[trigger] g@[j]).t) == g@[j].v by { if j < g0.len() { assert(g@[j] == g0[j]); } }
        }
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, g@) implies facts_ok(a.ns@, q, g0) by {
            assert forall|j: int| 0 <= j < g0.len() implies val(a.ns@, q, (#[trigger] g0[j]).t) == g0[j].v by { assert(g@[j] == g0[j]); }
        }
    }
    g
}

/// `x` is `v`, and its low bytes are `v`'s: MIR may read fewer of them than the machine compares.
fn lows(a: &mut Arena, few: &mut Vec<Fact>, f: Fact)
    requires old(a).wf(), old(a).has(f.t), old(few)@ == seq![f],
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, final(few)@),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, f.t) == f.v ==> facts_ok(final(a).ns@, q, final(few)@),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if let Node::Load(8, _) = a.ns[f.t] {
        let t = low(a, 4, f.t);
        let ghost a1 = *a;
        let u = low(a, 1, f.t);
        proof { lemma_ext_trans(a0, a1, *a); }
        few.push(Fact { t, v: f.v % 0x1_0000_0000 });
        few.push(Fact { t: u, v: f.v % 0x100 });
        proof {
            assert forall|q: Rho| #[trigger] val(a.ns@, q, f.t) == f.v implies facts_ok(a.ns@, q, few@) by {
                lemma_ext_val(a0, *a, q, f.t);
                lemma_ext_val(a0, a1, q, f.t);
                lemma_ext_val(a1, *a, q, t);
                assert forall|j: int| 0 <= j < few@.len() implies val(a.ns@, q, (#[trigger] few@[j]).t) == few@[j].v by {}
            }
        }
    }
}

/// The facts, with `pinned`'s put into them.
fn fixed(a: &mut Arena, facts: Vec<Fact>, c: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), old(a).has(c), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    let ghost (a0, g0) = (*a, facts@);
    proof { lemma_ext(a0, a0); }
    let f = match pinned(a, &facts, c) { Some(f) => f, None => return facts };
    let g = also(a, facts, f);
    let ghost g1 = g@;
    let mut few: Vec<Fact> = Vec::new();
    few.push(f);
    lows(a, &mut few, f);
    let ghost a1 = *a;
    proof {
        lemma_facts_ext(a0, a1, g0);
        lemma_facts_ext(a0, a1, g1);
        assert forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, g1) implies facts_ok(a1.ns@, q, few@) by { assert(g1[g0.len() as int] == f); assert(val(a1.ns@, q, f.t) == f.v); }
    }
    let r = restated(a, g, 0, &few);
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_facts_ext(a0, *a, g0);
        lemma_facts_ext(a0, *a, g1);
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, g0) implies facts_ok(a.ns@, q, r@) by { assert(facts_ok(a0.ns@, q, g0)); assert(facts_ok(a0.ns@, q, g1)); assert(facts_ok(a.ns@, q, g1)); }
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
    let ghost g0 = g@;
    let n = a.ns.len();
    let mut r = refute(a, &g, 400);
    if !r {
        // two that the case makes the same: of one of them the facts may know what is asked of the other
        let few = if v == 0 { evens(a, &g, c) } else { None };
        if let Some(few) = few { g = restated(a, g, 0, &few); } else { g = fixed(a, g, c); }
        let ghost (a4, g4) = (*a, g@);
        proof { lemma_facts_ext(a0, a4, g0); }
        g = crate::ef_taken::taken(a, g, c);
        let ghost a1 = *a;
        proof { lemma_ext(a0, a0); lemma_ext_trans(a0, a4, a1); lemma_facts_ext(a0, a1, g0); lemma_facts_ext(a4, a1, g4); lemma_facts_ext(a4, a1, g0); }
        r = clash(a, &g) || same_val(a, &g, u, w, depth);
        proof {
            if r {
                assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, g0) implies val(a0.ns@, q, u) == val(a0.ns@, q, w) by {
                    assert(facts_ok(a1.ns@, q, g0));
                    assert(facts_ok(a4.ns@, q, g0));
                    assert(facts_ok(a4.ns@, q, g4));
                    assert(facts_ok(a1.ns@, q, g4));
                    assert(facts_ok(a1.ns@, q, g@));
                    lemma_ext_val(a0, a1, q, u);
                    lemma_ext_val(a0, a1, q, w);
                }
            }
        }
        back_to(a, n, Ghost(a0));
    }
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) && val(a0.ns@, q, c) == v implies val(a0.ns@, q, u) == val(a0.ns@, q, w) by { assert(facts_ok(a0.ns@, q, g0)); }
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

/// The facts make `x` and `y` the same as sums: `n` is `k + 1` where `n - k` is 1.
fn level(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> same(a.ns@, fs@, x, y),
{
    let r = match crate::tv_lin::lin_eq(a, fs, x, y) { Some(v) => v == 1, None => false };
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) == val(a.ns@, q, y) by { assert(op_val(Op::Eq, val(a.ns@, q, x), val(a.ns@, q, y)) == 1); }
        }
    }
    r
}

/// `tv_span::one_sum`, where the facts hold.
fn sums(a: &mut Arena, Ghost(fs): Ghost<Seq<Fact>>, x: usize, y: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> same(old(a).ns@, fs, x, y),
{
    let ghost a0 = *a;
    let n = a.ns.len();
    let r = crate::tv_span::one_sum(a, x, y, 4);
    back_to(a, n, Ghost(a0));
    r
}

/// `x` and `y`, which are `u` and `w`, by one of them as it was and the other rewritten.
fn crossed(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize, u: usize, w: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(u), old(a).has(w), facts_in(old(a).ns@, fs@), same(old(a).ns@, fs@, u, x), same(old(a).ns@, fs@, w, y),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> same(old(a).ns@, fs@, u, w),
{
    one_val(a, fs, u, y) || cong(a, fs, u, y) || crate::ef_bits::by_bits(a, fs, u, y, 4) || one_val(a, fs, x, w) || cong(a, fs, x, w) || crate::ef_bits::by_bits(a, fs, x, w, 4)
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
    // (as they stand too: the facts may write a place in one of them otherwise)
    if level(a, fs, x, y) || sums(a, Ghost(fs@), x, y) || crate::ef_halve::halves(a, fs, x, y) || crate::ef_bits::by_bits(a, fs, x, y, 4) { return true; }
    let u = crate::tv_case::settle(a, fs, x);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, fs@); }
    let w = crate::tv_case::settle(a, fs, y);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_facts_ext(a0, a2, fs@); }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a2.ns@, q, fs@) implies val(a2.ns@, q, u) == val(a2.ns@, q, x) && val(a2.ns@, q, w) == val(a2.ns@, q, y) by {
            assert(facts_ok(a0.ns@, q, fs@));
            assert(facts_ok(a1.ns@, q, fs@));
            assert(val(a1.ns@, q, u) == val(a0.ns@, q, x));
            assert(val(a2.ns@, q, w) == val(a1.ns@, q, y));
            lemma_ext_val(a0, a1, q, x);
            lemma_ext_val(a1, a2, q, x);
            lemma_ext_val(a1, a2, q, u);
            lemma_ext_val(a0, a1, q, y);
            lemma_ext_val(a1, a2, q, y);
        }
    }
    // what the first rewriting brought to light the facts may tell more of
    // (or of the one alone: a part that the facts bound where it stands for itself, and not where it is asked for in the register around it)
    let r1 = one_val(a, fs, u, w) || value(a, fs, u, w) || cong(a, fs, u, w) || crate::ef_shls::pows(a, fs, u, w) || sums(a, Ghost(fs@), u, w)
        || (u != x && w != y && crossed(a, fs, x, y, u, w)) || ((u != x || w != y) && eq_under(a, fs, u, w));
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

/// `x` is some bits of an address or a count, and a fact gives the same bits, as `v`, of one written otherwise that is the same, or of one some steps away. The arena is left as it was.
pub fn like_fact(a: &mut Arena, fs: &Vec<Fact>, x: usize, v: u64) -> (r: bool)
    requires old(a).wf(), old(a).has(x), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, x) == v,
{
    let ghost a0 = *a;
    let (p, c) = match a.ns[x] { Node::Bin(Op::And, p, c) => (p, c), _ => return false };
    proof { lemma_node_bin(*a, x, Op::And, p, c); }
    let m = match a.ns[c] { Node::Const(m) => m, _ => return false };
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(), a0 == *old(a), a.wf(), a.ns@ == a0.ns@, a0.wf(), a0.has(x), a0.has(p), a0.has(c), a0.ns@[x as int] == Node::Bin(Op::And, p, c), a0.ns@[c as int] == Node::Const(m), facts_in(a0.ns@, fs@),
        decreases fs@.len() - k,
    {
        let (t, w) = (fs[k].t, fs[k].v);
        proof { assert(fs@[k as int].t < a0.ns@.len()); }
        if w == v {
            if let Node::Bin(Op::And, p1, c1) = a.ns[t] {
                proof { lemma_node_bin(a0, t, Op::And, p1, c1); }
                if c1 == c && same_val(a, fs, p, p1, NEST) {
                    proof {
                        lemma_node_bin(a0, x, Op::And, p, c);
                        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, x) == v by { assert(val(a0.ns@, q, fs@[k as int].t) == w); }
                    }
                    return true;
                }
            }
        }
        // or those of one some steps away
        if let Node::Bin(Op::And, p1, c1) = a.ns[t] {
            proof { lemma_node_bin(a0, t, Op::And, p1, c1); }
            if c1 == c {
                if let Some(u) = crate::ef_cong::steps(a, fs, p, m, p1, w) {
                    if u == v {
                        proof {
                            lemma_node_bin(a0, x, Op::And, p, c);
                            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, x) == v by {
                                assert(val(a0.ns@, q, fs@[k as int].t) == w);
                                assert(val(a0.ns@, q, c) == m);
                            }
                        }
                        return true;
                    }
                }
            }
        }
        k += 1;
    }
    false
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
    r || v == 0 && crate::ef_gap::off_x(a, fs, x) || like_fact(a, fs, x, v)
}

/// `part_fact` where two terms are compared: MIR takes a byte out of the word that it holds, and the machine has loaded that byte.
fn eq_fact(a: &mut Arena, x: &Fact) -> (r: Option<Fact>)
    requires old(a).wf(), old(a).has(x.t),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> final(a).has(y.t) && forall|q: Rho| #[trigger] val(final(a).ns@, q, x.t) == x.v ==> val(final(a).ns@, q, y.t) == y.v,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[x.t as int], x.t as int)); }
    let (t, u) = match a.ns[x.t] { Node::Bin(Op::Eq, t, u) => (t, u), _ => return None };
    let p = crate::tv_rule_part::part(a, t);
    let ghost a1 = *a;
    let o = crate::tv_rule_part::part(a, u);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    if p == t && o == u { return None; }
    let y = bin(a, Op::Eq, p, o, 8);
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == x.v implies val(a.ns@, q, y) == x.v by {
            lemma_ext_val(a0, *a, q, x.t);
            lemma_node_bin(a0, x.t, Op::Eq, t, u);
            assert(val(a1.ns@, q, p) == val(a0.ns@, q, t));
            lemma_ext_val(a1, a2, q, p);
            lemma_ext_val(a0, a1, q, u);
            assert(val(a2.ns@, q, o) == val(a1.ns@, q, u));
        }
    }
    Some(Fact { t: y, v: x.v })
}

/// The same said of the load of the bytes, where a fact is about bytes that are shifted out of a wider load, or about how these compare with a constant.
fn part_fact(a: &mut Arena, x: &Fact) -> (r: Option<Fact>)
    requires old(a).wf(), old(a).has(x.t),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> final(a).has(y.t) && forall|q: Rho| #[trigger] val(final(a).ns@, q, x.t) == x.v ==> val(final(a).ns@, q, y.t) == y.v,
{
    let ghost a0 = *a;
    let (op, t, c) = match a.ns[x.t] {
        Node::Bin(op, t, k) => if op == Op::Eq || op == Op::Lt {
            proof { lemma_node_bin(*a, x.t, op, t, k); assert(node_ok(a.ns@[x.t as int], x.t as int)); }
            match crate::tv_simp::cst(a, k) { Some(c) => (op, t, Some(c)), None => return if op == Op::Eq { eq_fact(a, x) } else { proof { lemma_ext(a0, a0); } None } }
        } else { (op, x.t, None) },
        _ => (Op::Eq, x.t, None),
    };
    let p = crate::tv_rule_part::part(a, t);
    let ghost a1 = *a;
    if p == t { return None; }
    let y = match c { Some(c) => bin_c(a, op, p, c, 8), None => { proof { lemma_ext(a1, a1); } p } };
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == x.v implies val(a.ns@, q, y) == x.v by {
            lemma_ext_val(a0, *a, q, x.t);
            assert(val(a1.ns@, q, p) == val(a0.ns@, q, t));
            if c is None { lemma_ext_val(a1, *a, q, p); }
        }
    }
    Some(Fact { t: y, v: x.v })
}

/// What the fact is about is a load, or a load compared: its width and address.
fn load_of(a: &Arena, t: usize) -> (r: Option<(u8, usize)>)
    requires a.wf(), a.has(t),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Load(n, p) => Some((n, p)),
        Node::Bin(Op::Eq, u, _) | Node::Bin(Op::Lt, u, _) => match a.ns[u] { Node::Load(n, p) => Some((n, p)), _ => None },
        _ => None,
    }
}

/// A word that a fact knows, whose low bytes another fact is about, `x` one of the two: those bytes. The machine tests the first byte of an enum, MIR reads its whole tag.
fn low_fact(a: &mut Arena, fs: &Vec<Fact>, x: &Fact) -> (r: Option<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), old(a).has(x.t), forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, x.t) == x.v,
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> final(a).has(y.t) && forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(final(a).ns@, q, y.t) == y.v,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let (n, p) = match load_of(a, x.t) { Some(y) => y, None => return None };
    let wide = if let Node::Load(8, _) = a.ns[x.t] { true } else { false };
    if !wide && n >= 8 { return None; }
    let mut hit: Option<(Fact, u8)> = None;
    let mut j: usize = 0;
    while j < fs.len() && hit.is_none()
        invariant
            *a == a0, a.wf(), j <= fs@.len(), facts_in(a.ns@, fs@), a.has(x.t), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, x.t) == x.v,
            hit matches Some((f, _)) ==> a.has(f.t) && forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, f.t) == f.v,
        decreases fs.len() - j,
    {
        let f = fs[j];
        proof { assert(a.has(fs@[j as int].t)); }
        if wide { if let Some((k, u)) = load_of(a, f.t) { if u == p && k < 8 { hit = Some((*x, k)); } } }
        else if let Node::Load(8, u) = a.ns[f.t] { if u == p { hit = Some((f, n)); } }
        j += 1;
    }
    let (f, k) = match hit { Some(y) => y, None => return None };
    if k != 1 && k != 2 && k != 4 { return None; }
    let t = low(a, k, f.t);
    let v = if k == 1 { f.v % 0x100 } else if k == 2 { f.v % 0x1_0000 } else { f.v % 0x1_0000_0000 };
    Some(Fact { t, v })
}

/// A permission, or that bytes live, at the address as the other facts have it: that an array has 32 elements is known before MIR reads the last, and the machine reads at a fixed distance.
fn there(a: &mut Arena, fs: &Vec<Fact>, x: &Fact) -> (r: Option<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), old(a).has(x.t), forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, x.t) == x.v,
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> final(a).has(y.t) && forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(final(a).ns@, q, y.t) == y.v,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[x.t as int], x.t as int)); }
    let (u, n, w) = match a.ns[x.t] { Node::Can(w, u, n) => (u, n, Some(w)), Node::Live(u, n) => (u, n, None), _ => return None };
    let p = crate::tv_case::settle(a, fs, u);
    let ghost a1 = *a;
    if p == u { return None; }
    let t = intern(a, match w { Some(w) => Node::Can(w, p, n), None => Node::Live(p, n) });
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a.ns@, q, t) == x.v by {
            assert(val(a1.ns@, q, p) == val(a0.ns@, q, u));
            lemma_ext_val(a1, *a, q, p);
            lemma_ext_val(a0, a1, q, n);
            lemma_ext_val(a1, *a, q, n);
        }
    }
    Some(Fact { t, v: x.v })
}

/// What else the `i`th fact tells.
fn more_of(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: Option<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), i < fs@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, fs@), r matches Some(y) ==> final(a).has(y.t) && forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, fs@) ==> val(final(a).ns@, q, y.t) == y.v,
{
    let ghost a0 = *a;
    let x = fs[i];
    proof { assert(a.has(fs@[i as int].t)); }
    let y = part_fact(a, &x);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, fs@); }
    if y.is_some() {
        proof { assert forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, fs@) implies val(a1.ns@, q, x.t) == x.v by { assert(val(a1.ns@, q, fs@[i as int].t) == fs@[i as int].v); } }
        return y;
    }
    proof {
        assert(a1.has(x.t)) by { assert(fs@[i as int].t < a1.ns@.len()); }
        assert forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, fs@) implies val(a1.ns@, q, x.t) == x.v by { assert(val(a1.ns@, q, fs@[i as int].t) == fs@[i as int].v); }
    }
    let c = match a.ns[x.t] { Node::Can(..) | Node::Live(..) => true, _ => false };
    let y = if c { there(a, fs, &x) } else if let Node::Bin(Op::Sub, _, _) = a.ns[x.t] { crate::ef_scale::scaled(a, fs, &x) } else if let Node::Bin(Op::Eq, _, e) = a.ns[x.t] { if as_const(a, e).is_some() { crate::ef_scale::unlike(a, fs, &x) } else { crate::ef_scale::named(a, fs, &x) } } else { low_fact(a, fs, &x) };
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_facts_ext(a1, *a, fs@);
        if let Some(y) = y { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, y.t) == y.v by { assert(facts_ok(a1.ns@, q, fs@)); } }
    }
    y
}

/// The facts, and those from the `k`th on once more of the parts that they are about: the machine reads a word and shifts where MIR reads a byte, or the other way round, and what one has found must
/// be known of the other's term.
pub fn parted(a: &mut Arena, facts: Vec<Fact>, k: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    let ghost (a0, f0) = (*a, facts@);
    let n = facts.len();
    let mut r = facts;
    let mut i = k;
    proof { lemma_ext(a0, a0); }
    while i < n
        invariant n <= r@.len(), a.wf(), ext(a0, *a), facts_in(a.ns@, r@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) ==> facts_ok(a.ns@, q, r@), facts_in(a0.ns@, f0),
        decreases (if i < n { n - i } else { 0 }),
    {
        let ghost (a1, r1) = (*a, r@);
        let y = more_of(a, &r, i);
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) implies facts_ok(a.ns@, q, r1) by {
                lemma_facts_ext(a0, *a, f0);
                lemma_facts_ext(a0, a1, f0);
                lemma_facts_ext(a1, *a, r1);
                assert(facts_ok(a0.ns@, q, f0));
                assert(facts_ok(a1.ns@, q, f0));
            }
            lemma_facts_ext(a1, *a, r1);
        }
        if let Some(y) = y {
            r.push(y);
            proof {
                assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) implies facts_ok(a.ns@, q, r@) by {
                    assert(facts_ok(a.ns@, q, r1));
                    assert forall|j: int| 0 <= j < r@.len() implies val(a.ns@, q, (#[trigger] r@[j]).t) == r@[j].v by { if j < r1.len() { assert(r@[j] == r1[j]); } }
                }
            }
        }
        i += 1;
    }
    r
}

/// `shifted`, then `parted`, then `ef_twice::twice`.
pub fn told_more(a: &mut Arena, facts: Vec<Fact>, k: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    let ghost (a0, f0) = (*a, facts@);
    let fs = shifted(a, facts, k);
    let ghost (a1, f1) = (*a, fs@);
    let r = parted(a, fs, k);
    let r = crate::ef_twice::twice(a, r, k);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) implies facts_ok(a.ns@, q, r@) by {
            lemma_facts_ext(a0, a1, f0);
            lemma_facts_ext(a1, *a, f0);
            lemma_facts_ext(a1, *a, f1);
            assert(facts_ok(a1.ns@, q, f0));
            assert(facts_ok(a1.ns@, q, f1));
            assert(facts_ok(a.ns@, q, f1));
        }
    }
    r
}

} // verus!
