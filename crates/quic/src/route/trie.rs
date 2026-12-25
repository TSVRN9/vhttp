//! Tries of `byteq::avl` maps (9b4 F30): a key of two or three `u64` words, one tree per level, every inner tree
//! non-empty (an emptied one is removed). `T2` maps `(a, b)`, `T3` maps `(a, b, c)`. The entry counts `cnt2`/`cnt3`
//! are sums over the outer tree's sequence and bound every tree's size, so with `cnt <= cap()` every operation is of
//! constant cost (`c_*` below, at height at most 21 per level).
use vstd::prelude::*;

use super::map::*;
use byteq::avl::*;
use byteq::budget::Budget;

verus! {

pub type T2<V> = Tree<Tree<V>>;

pub type T3<V> = Tree<Tree<Tree<V>>>;

// =====================================================================================================================
// Two levels
// =====================================================================================================================

/// The entries of the inner trees of `s`.
pub open spec fn tot<V>(s: Seq<(u64, Tree<V>)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        tot(s.drop_last()) + seq(s.last().1).len()
    }
}

/// Every inner tree is well formed and non-empty.
pub open spec fn inner_ok<V>(s: Seq<(u64, Tree<V>)>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> wf((#[trigger] s[i]).1) && seq(s[i].1).len() > 0
}

pub open spec fn ok2<V>(t: T2<V>) -> bool {
    &&& wf(t)
    &&& inner_ok(seq(t))
    &&& tot(seq(t)) <= cap()
}

pub open spec fn cnt2<V>(t: T2<V>) -> nat {
    tot(seq(t))
}

/// The entry under `(a, b)`.
pub open spec fn g2<V>(t: T2<V>, a: u64, b: u64) -> Option<V> {
    match mget(t, a) {
        Some(i) => mget(i, b),
        None => None,
    }
}

/// The entries of an optional inner tree.
pub open spec fn olen<V>(r: Option<Tree<V>>) -> nat {
    match r {
        Some(i) => seq(i).len(),
        None => 0,
    }
}

pub proof fn lemma_tot_app<V>(x: Seq<(u64, Tree<V>)>, y: Seq<(u64, Tree<V>)>)
    ensures
        tot(x + y) == tot(x) + tot(y),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        assert((x + y).drop_last() =~= x + y.drop_last());
        lemma_tot_app(x, y.drop_last());
        assert((x + y).last() == y.last());
    }
}

pub proof fn lemma_tot_opt<V>(k: u64, r: Option<Tree<V>>)
    ensures
        tot(opt(k, r)) == olen(r),
{
    match r {
        Some(v) => {
            let e = seq![(k, v)];
            assert(e.drop_last() =~= Seq::<(u64, Tree<V>)>::empty());
            assert(tot(Seq::<(u64, Tree<V>)>::empty()) == 0);
            assert(e.last() == (k, v));
        },
        None => {
            assert(opt(k, r) =~= Seq::<(u64, Tree<V>)>::empty());
            assert(tot(Seq::<(u64, Tree<V>)>::empty()) == 0);
        },
    }
}

pub proof fn lemma_inner_ok_cat<V>(x: Seq<(u64, Tree<V>)>, y: Seq<(u64, Tree<V>)>)
    ensures
        inner_ok(x + y) == (inner_ok(x) && inner_ok(y)),
{
    let s = x + y;
    if inner_ok(s) {
        assert forall|i: int| 0 <= i < x.len() implies wf((#[trigger] x[i]).1) && seq(x[i].1).len() > 0 by {
            assert(s[i] == x[i]);
        }
        assert forall|i: int| 0 <= i < y.len() implies wf((#[trigger] y[i]).1) && seq(y[i].1).len() > 0 by {
            assert(s[x.len() + i] == y[i]);
        }
    }
    if inner_ok(x) && inner_ok(y) {
        assert forall|i: int| 0 <= i < s.len() implies wf((#[trigger] s[i]).1) && seq(s[i].1).len() > 0 by {
            if i < x.len() {
                assert(s[i] == x[i]);
            } else {
                assert(s[i] == y[i - x.len()]);
            }
        }
    }
}

/// With non-empty inner trees, the count bounds the outer tree's size and every inner tree's.
pub proof fn lemma_tot_bounds<V>(s: Seq<(u64, Tree<V>)>)
    requires
        inner_ok(s),
    ensures
        s.len() <= tot(s),
        forall|i: int| 0 <= i < s.len() ==> seq((#[trigger] s[i]).1).len() <= tot(s),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert(inner_ok(d)) by {
            assert forall|i: int| 0 <= i < d.len() implies wf((#[trigger] d[i]).1) && seq(d[i].1).len() > 0 by {
                assert(d[i] == s[i]);
            }
        }
        lemma_tot_bounds(d);
        assert(s.last() == s[s.len() - 1]);
        assert forall|i: int| 0 <= i < s.len() implies seq((#[trigger] s[i]).1).len() <= tot(s) by {
            if i < d.len() {
                assert(d[i] == s[i]);
            }
        }
    }
}

pub proof fn lemma_ok2_small<V>(t: T2<V>)
    requires
        ok2(t),
    ensures
        small(t),
{
    lemma_tot_bounds(seq(t));
}

/// The empty two-level trie.
pub proof fn lemma_ok2_empty<V>()
    ensures
        ok2(None::<Box<Node<Tree<V>>>>),
        cnt2(None::<Box<Node<Tree<V>>>>) == 0,
        forall|a: u64, b: u64| #[trigger] g2(None::<Box<Node<Tree<V>>>>, a, b) is None,
{
    assert(seq(None::<Box<Node<Tree<V>>>>) =~= Seq::<(u64, Tree<V>)>::empty());
    assert forall|a: u64, b: u64| #[trigger] g2(None::<Box<Node<Tree<V>>>>, a, b) is None by {
        lemma_mget_none::<Tree<V>>(a);
    }
}

/// A trie taken apart around `a`: its parts' counts and inner trees.
pub proof fn lemma_dec2<V>(t: T2<V>, lo: T2<V>, io: Option<Tree<V>>, hi: T2<V>, a: u64)
    requires
        ok2(t),
        seq(t) == seq(lo) + opt(a, io) + seq(hi),
    ensures
        inner_ok(seq(lo)),
        inner_ok(seq(hi)),
        cnt2(t) == cnt2(lo) + olen(io) + cnt2(hi),
        io matches Some(i) ==> wf(i) && seq(i).len() > 0 && seq(i).len() <= cnt2(t),
        seq(lo).len() + seq(hi).len() + (if io is Some { 1int } else { 0 }) <= cnt2(t),
{
    lemma_inner_ok_cat(seq(lo) + opt(a, io), seq(hi));
    lemma_inner_ok_cat(seq(lo), opt(a, io));
    lemma_tot_app(seq(lo) + opt(a, io), seq(hi));
    lemma_tot_app(seq(lo), opt(a, io));
    lemma_tot_opt(a, io);
    lemma_tot_bounds(seq(t));
    if let Some(i) = io {
        assert(seq(t)[seq(lo).len() as int] == (a, i));
    }
}

/// A trie put together from parts around `a`, with inner tree `w` at `a`.
pub proof fn lemma_comp2<V>(lo: T2<V>, a: u64, w: Option<Tree<V>>, hi: T2<V>, j: T2<V>)
    requires
        inner_ok(seq(lo)),
        inner_ok(seq(hi)),
        seq(j) == seq(lo) + opt(a, w) + seq(hi),
        w matches Some(i) ==> wf(i) && seq(i).len() > 0,
    ensures
        inner_ok(seq(j)),
        cnt2(j) == cnt2(lo) + olen(w) + cnt2(hi),
{
    assert(inner_ok(opt(a, w))) by {
        if let Some(i) = w {
            assert(opt(a, w)[0] == (a, i));
        }
    }
    lemma_inner_ok_cat(seq(lo) + opt(a, w), seq(hi));
    lemma_inner_ok_cat(seq(lo), opt(a, w));
    lemma_tot_app(seq(lo) + opt(a, w), seq(hi));
    lemma_tot_app(seq(lo), opt(a, w));
    lemma_tot_opt(a, w);
}

/// A present outer key's inner tree is well formed, non-empty and within the count.
pub proof fn lemma_inner2<V>(t: T2<V>, a: u64)
    requires
        ok2(t),
        mget(t, a) is Some,
    ensures
        small(mget(t, a)->0),
        seq(mget(t, a)->0).len() > 0,
        seq(mget(t, a)->0).len() <= cnt2(t),
{
    lemma_mget_some(t, a);
    lemma_tot_bounds(seq(t));
    let i = choose|i: int| 0 <= i < seq(t).len() && #[trigger] seq(t)[i] == (a, mget(t, a)->0);
}

pub open spec fn c_get2() -> nat {
    46
}

pub open spec fn c_ins2() -> nat {
    2200
}

pub open spec fn c_rem2() -> nat {
    2508
}

pub open spec fn c_pop2() -> nat {
    396
}

/// The entry under `(a, b)`.
pub fn get2_b<'a, V>(t: &'a T2<V>, a: u64, b: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<&'a V>)
    requires
        ok2(*t),
        old(bud).n() >= c_get2(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        r is Some <==> g2(*t, a, b) is Some,
        r matches Some(v) ==> g2(*t, a, b) == Some(*v),
        old(bud).n() - final(bud).n() <= c_get2(),
{
    proof {
        lemma_ok2_small(*t);
    }
    match m_get_b(t, a, Tracked(bud)) {
        None => None,
        Some(i) => {
            proof {
                lemma_inner2(*t, a);
            }
            m_get_b(i, b, Tracked(bud))
        },
    }
}

/// The nodes an insertion makes: one on each level it goes down.
pub open spec fn z_ins2<V>() -> nat {
    node_bytes::<V>() + node_bytes::<Tree<V>>()
}

pub open spec fn z_ins3<V>() -> nat {
    z_ins2::<V>() + node_bytes::<T2<V>>()
}

/// The nodes a removal makes: each outer level's entry, put back.
pub open spec fn z_rem2<V>() -> nat {
    node_bytes::<Tree<V>>()
}

pub open spec fn z_rem3<V>() -> nat {
    z_rem2::<V>() + node_bytes::<T2<V>>()
}

/// Adds `(a, b) -> v` at an absent key.
pub fn ins2_b<V>(t: T2<V>, a: u64, b: u64, v: V, Tracked(bud): Tracked<&mut Budget>) -> (r: T2<V>)
    requires
        ok2(t),
        cnt2(t) + 1 <= cap(),
        g2(t, a, b) is None,
        old(bud).n() >= c_ins2(),
    ensures
        final(bud).asked() <= old(bud).asked() + z_ins2::<V>(),
        ok2(r),
        cnt2(r) == cnt2(t) + 1,
        forall|x: u64, y: u64| #[trigger] g2(r, x, y) == if x == a && y == b { Some(v) } else { g2(t, x, y) },
        old(bud).n() - final(bud).n() <= c_ins2(),
{
    let ghost t0 = t;
    proof {
        lemma_ok2_small(t);
    }
    let (lo, io, hi) = m_take_b(t, a, Tracked(bud));
    proof {
        lemma_dec2(t0, lo, io, hi, a);
    }
    let inner = match io {
        Some(i) => i,
        None => None,
    };
    let ghost in0 = inner;
    proof {
        assert(seq(None::<Box<Node<V>>>) =~= Seq::<(u64, V)>::empty());
        lemma_mget_none::<V>(b);
    }
    let (ilo, iold, ihi) = m_take_b(inner, b, Tracked(bud));
    let ghost iv = iold;
    let inner2 = m_put_b(ilo, b, v, ihi, Tracked(bud));
    proof {
        lemma_put_view(in0, ilo, iv, ihi, b, inner2, Some(v));
        assert(iv is None);
    }
    let ghost w = inner2;
    let r = m_put_b(lo, a, inner2, hi, Tracked(bud));
    proof {
        lemma_put_view(t0, lo, io, hi, a, r, Some(w));
        lemma_comp2(lo, a, Some(w), hi, r);
        assert forall|x: u64, y: u64| #[trigger] g2(r, x, y) == if x == a && y == b { Some(v) } else { g2(t0, x, y) } by {
            if x == a {
                lemma_mget_none::<V>(y);
            }
        }
    }
    r
}

/// Removes the entry under `(a, b)`, if any, returning it.
pub fn rem2_b<V>(t: T2<V>, a: u64, b: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (T2<V>, Option<V>))
    requires
        ok2(t),
        old(bud).n() >= c_rem2(),
    ensures
        final(bud).asked() <= old(bud).asked() + z_rem2::<V>(),
        ok2(r.0),
        r.1 == g2(t, a, b),
        cnt2(r.0) + (if r.1 is Some { 1int } else { 0 }) == cnt2(t),
        forall|x: u64, y: u64| #[trigger] g2(r.0, x, y) == if x == a && y == b { None } else { g2(t, x, y) },
        old(bud).n() - final(bud).n() <= c_rem2(),
{
    let ghost t0 = t;
    proof {
        lemma_ok2_small(t);
    }
    let (lo, io, hi) = m_take_b(t, a, Tracked(bud));
    proof {
        lemma_dec2(t0, lo, io, hi, a);
    }
    match io {
        None => {
            let r = m_join_b(lo, hi, Ghost(a), Tracked(bud));
            proof {
                assert(seq(r) =~= seq(lo) + opt(a, None::<Tree<V>>) + seq(hi));
                lemma_put_view(t0, lo, None, hi, a, r, None);
                lemma_comp2(lo, a, None, hi, r);
            }
            (r, None)
        },
        Some(inner) => {
            let ghost in0 = inner;
            let (ilo, iv, ihi) = m_take_b(inner, b, Tracked(bud));
            let inner2 = m_join_b(ilo, ihi, Ghost(b), Tracked(bud));
            proof {
                assert(seq(inner2) =~= seq(ilo) + opt(b, None::<V>) + seq(ihi));
                lemma_put_view(in0, ilo, iv, ihi, b, inner2, None);
            }
            if inner2.is_none() {
                let r = m_join_b(lo, hi, Ghost(a), Tracked(bud));
                proof {
                    assert(seq(r) =~= seq(lo) + opt(a, None::<Tree<V>>) + seq(hi));
                    lemma_put_view(t0, lo, io, hi, a, r, None);
                    lemma_comp2(lo, a, None, hi, r);
                    assert forall|x: u64, y: u64| #[trigger] g2(r, x, y) == if x == a && y == b { None } else {
                        g2(t0, x, y)
                    } by {
                        if x == a {
                            lemma_mget_none::<V>(y);
                        }
                    }
                }
                (r, iv)
            } else {
                let ghost w = inner2;
                let r = m_put_b(lo, a, inner2, hi, Tracked(bud));
                proof {
                    lemma_put_view(t0, lo, io, hi, a, r, Some(w));
                    lemma_comp2(lo, a, Some(w), hi, r);
                }
                (r, iv)
            }
        },
    }
}

/// Pops the first entry `(a, b) -> v`.
pub fn pop2_b<V>(t: T2<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: (T2<V>, u64, u64, V))
    requires
        ok2(t),
        cnt2(t) > 0,
        old(bud).n() >= c_pop2(),
    ensures
        final(bud).asked() <= old(bud).asked() + z_rem2::<V>(),
        ok2(r.0),
        g2(t, r.1, r.2) == Some(r.3),
        cnt2(r.0) + 1 == cnt2(t),
        forall|x: u64, y: u64| #[trigger] g2(r.0, x, y) == if x == r.1 && y == r.2 { None } else { g2(t, x, y) },
        old(bud).n() - final(bud).n() <= c_pop2(),
{
    let ghost t0 = t;
    proof {
        lemma_ok2_small(t);
        if seq(t).len() == 0 {
            assert(seq(t) =~= Seq::<(u64, Tree<V>)>::empty());
        }
    }
    let (rest, a, inner) = m_pop_b(t, Tracked(bud));
    let ghost none2 = None::<Box<Node<Tree<V>>>>;
    proof {
        assert(seq(none2) =~= Seq::<(u64, Tree<V>)>::empty());
        assert(seq(t0) =~= seq(none2) + opt(a, Some(inner)) + seq(rest));
        lemma_dec2(t0, none2, Some(inner), rest, a);
    }
    let ghost in0 = inner;
    let (irest, b, v) = m_pop_b(inner, Tracked(bud));
    let ghost none1 = None::<Box<Node<V>>>;
    proof {
        assert(seq(none1) =~= Seq::<(u64, V)>::empty());
        assert(seq(in0) =~= seq(none1) + opt(b, Some(v)) + seq(irest));
        assert(seq(irest) =~= seq(none1) + opt(b, None::<V>) + seq(irest));
        lemma_put_view(in0, none1, Some(v), irest, b, irest, None);
    }
    if irest.is_none() {
        proof {
            assert(seq(rest) =~= seq(none2) + opt(a, None::<Tree<V>>) + seq(rest));
            lemma_put_view(t0, none2, Some(in0), rest, a, rest, None);
            lemma_comp2(none2, a, None, rest, rest);
            assert forall|x: u64, y: u64| #[trigger] g2(rest, x, y) == if x == a && y == b { None } else {
                g2(t0, x, y)
            } by {
                if x == a {
                    lemma_mget_none::<V>(y);
                }
            }
        }
        (rest, a, b, v)
    } else {
        let ghost w = irest;
        let r = m_put_b(None, a, irest, rest, Tracked(bud));
        proof {
            assert(seq(r) =~= seq(none2) + opt(a, Some(w)) + seq(rest));
            lemma_put_view(t0, none2, Some(in0), rest, a, r, Some(w));
            lemma_comp2(none2, a, Some(w), rest, r);
        }
        (r, a, b, v)
    }
}

// =====================================================================================================================
// Three levels
// =====================================================================================================================

/// The entries of the inner two-level tries of `s`.
pub open spec fn tot3<V>(s: Seq<(u64, T2<V>)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        tot3(s.drop_last()) + cnt2(s.last().1)
    }
}

pub open spec fn inner3_ok<V>(s: Seq<(u64, T2<V>)>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> ok2((#[trigger] s[i]).1) && cnt2(s[i].1) > 0
}

pub open spec fn ok3<V>(t: T3<V>) -> bool {
    &&& wf(t)
    &&& inner3_ok(seq(t))
    &&& tot3(seq(t)) <= cap()
}

pub open spec fn cnt3<V>(t: T3<V>) -> nat {
    tot3(seq(t))
}

/// The entry under `(a, b, c)`.
pub open spec fn g3<V>(t: T3<V>, a: u64, b: u64, c: u64) -> Option<V> {
    match mget(t, a) {
        Some(i) => g2(i, b, c),
        None => None,
    }
}

/// The entries under outer key `a`.
pub open spec fn c3at<V>(t: T3<V>, a: u64) -> nat {
    match mget(t, a) {
        Some(i) => cnt2(i),
        None => 0,
    }
}

pub open spec fn ocnt<V>(r: Option<T2<V>>) -> nat {
    match r {
        Some(i) => cnt2(i),
        None => 0,
    }
}

pub proof fn lemma_tot3_app<V>(x: Seq<(u64, T2<V>)>, y: Seq<(u64, T2<V>)>)
    ensures
        tot3(x + y) == tot3(x) + tot3(y),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        assert((x + y).drop_last() =~= x + y.drop_last());
        lemma_tot3_app(x, y.drop_last());
        assert((x + y).last() == y.last());
    }
}

pub proof fn lemma_tot3_opt<V>(k: u64, r: Option<T2<V>>)
    ensures
        tot3(opt(k, r)) == ocnt(r),
{
    match r {
        Some(v) => {
            let e = seq![(k, v)];
            assert(e.drop_last() =~= Seq::<(u64, T2<V>)>::empty());
            assert(tot3(Seq::<(u64, T2<V>)>::empty()) == 0);
            assert(e.last() == (k, v));
        },
        None => {
            assert(opt(k, r) =~= Seq::<(u64, T2<V>)>::empty());
            assert(tot3(Seq::<(u64, T2<V>)>::empty()) == 0);
        },
    }
}

pub proof fn lemma_inner3_ok_cat<V>(x: Seq<(u64, T2<V>)>, y: Seq<(u64, T2<V>)>)
    ensures
        inner3_ok(x + y) == (inner3_ok(x) && inner3_ok(y)),
{
    let s = x + y;
    if inner3_ok(s) {
        assert forall|i: int| 0 <= i < x.len() implies ok2((#[trigger] x[i]).1) && cnt2(x[i].1) > 0 by {
            assert(s[i] == x[i]);
        }
        assert forall|i: int| 0 <= i < y.len() implies ok2((#[trigger] y[i]).1) && cnt2(y[i].1) > 0 by {
            assert(s[x.len() + i] == y[i]);
        }
    }
    if inner3_ok(x) && inner3_ok(y) {
        assert forall|i: int| 0 <= i < s.len() implies ok2((#[trigger] s[i]).1) && cnt2(s[i].1) > 0 by {
            if i < x.len() {
                assert(s[i] == x[i]);
            } else {
                assert(s[i] == y[i - x.len()]);
            }
        }
    }
}

pub proof fn lemma_tot3_bounds<V>(s: Seq<(u64, T2<V>)>)
    requires
        inner3_ok(s),
    ensures
        s.len() <= tot3(s),
        forall|i: int| 0 <= i < s.len() ==> cnt2((#[trigger] s[i]).1) <= tot3(s),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert(inner3_ok(d)) by {
            assert forall|i: int| 0 <= i < d.len() implies ok2((#[trigger] d[i]).1) && cnt2(d[i].1) > 0 by {
                assert(d[i] == s[i]);
            }
        }
        lemma_tot3_bounds(d);
        assert(s.last() == s[s.len() - 1]);
        assert forall|i: int| 0 <= i < s.len() implies cnt2((#[trigger] s[i]).1) <= tot3(s) by {
            if i < d.len() {
                assert(d[i] == s[i]);
            }
        }
    }
}

pub proof fn lemma_ok3_small<V>(t: T3<V>)
    requires
        ok3(t),
    ensures
        small(t),
{
    lemma_tot3_bounds(seq(t));
}

/// The avl nodes of the two-level tries of `s`, each outer entry's own node included (T7).
pub open spec fn nod2_seq<V>(s: Seq<(u64, Tree<V>)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        nod2_seq(s.drop_last()) + 1 + seq(s.last().1).len()
    }
}

/// The avl nodes of the three-level tries of `s`, each outer entry's own node included (T7).
pub open spec fn nod3_seq<V>(s: Seq<(u64, T2<V>)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        nod3_seq(s.drop_last()) + 1 + nod2_seq(seq(s.last().1))
    }
}

/// The avl nodes a three-level trie holds.
pub open spec fn nod3<V>(t: T3<V>) -> nat {
    nod3_seq(seq(t))
}

proof fn lemma_nod2_seq<V>(s: Seq<(u64, Tree<V>)>)
    requires
        inner_ok(s),
    ensures
        nod2_seq(s) <= 2 * tot(s),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies wf((#[trigger] d[i]).1) && seq(d[i].1).len() > 0 by {
            assert(d[i] == s[i]);
        }
        lemma_nod2_seq(d);
        assert(seq(s[s.len() - 1].1).len() > 0);
    }
}

proof fn lemma_nod3_seq<V>(s: Seq<(u64, T2<V>)>)
    requires
        inner3_ok(s),
    ensures
        nod3_seq(s) <= 3 * tot3(s),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies ok2((#[trigger] d[i]).1) && cnt2(d[i].1) > 0 by {
            assert(d[i] == s[i]);
        }
        lemma_nod3_seq(d);
        assert(ok2(s[s.len() - 1].1));
        lemma_nod2_seq(seq(s.last().1));
    }
}

/// No inner tree is empty, so a trie holds at most three nodes per entry.
pub proof fn lemma_nod3<V>(t: T3<V>)
    requires
        ok3(t),
    ensures
        nod3(t) <= 3 * cnt3(t),
{
    lemma_nod3_seq(seq(t));
}

/// The empty three-level trie.
pub proof fn lemma_ok3_empty<V>()
    ensures
        ok3(None::<Box<Node<T2<V>>>>),
        cnt3(None::<Box<Node<T2<V>>>>) == 0,
        forall|a: u64, b: u64, c: u64| #[trigger] g3(None::<Box<Node<T2<V>>>>, a, b, c) is None,
        forall|a: u64| #[trigger] c3at(None::<Box<Node<T2<V>>>>, a) == 0,
{
    assert(seq(None::<Box<Node<T2<V>>>>) =~= Seq::<(u64, T2<V>)>::empty());
    assert forall|a: u64, b: u64, c: u64| #[trigger] g3(None::<Box<Node<T2<V>>>>, a, b, c) is None by {
        lemma_mget_none::<T2<V>>(a);
    }
    assert forall|a: u64| #[trigger] c3at(None::<Box<Node<T2<V>>>>, a) == 0 by {
        lemma_mget_none::<T2<V>>(a);
    }
}

pub proof fn lemma_dec3<V>(t: T3<V>, lo: T3<V>, io: Option<T2<V>>, hi: T3<V>, a: u64)
    requires
        ok3(t),
        seq(t) == seq(lo) + opt(a, io) + seq(hi),
    ensures
        inner3_ok(seq(lo)),
        inner3_ok(seq(hi)),
        cnt3(t) == cnt3(lo) + ocnt(io) + cnt3(hi),
        io matches Some(i) ==> ok2(i) && cnt2(i) > 0 && cnt2(i) <= cnt3(t),
        seq(lo).len() + seq(hi).len() + (if io is Some { 1int } else { 0 }) <= cnt3(t),
{
    lemma_inner3_ok_cat(seq(lo) + opt(a, io), seq(hi));
    lemma_inner3_ok_cat(seq(lo), opt(a, io));
    lemma_tot3_app(seq(lo) + opt(a, io), seq(hi));
    lemma_tot3_app(seq(lo), opt(a, io));
    lemma_tot3_opt(a, io);
    lemma_tot3_bounds(seq(t));
    if let Some(i) = io {
        assert(seq(t)[seq(lo).len() as int] == (a, i));
    }
}

pub proof fn lemma_comp3<V>(lo: T3<V>, a: u64, w: Option<T2<V>>, hi: T3<V>, j: T3<V>)
    requires
        inner3_ok(seq(lo)),
        inner3_ok(seq(hi)),
        seq(j) == seq(lo) + opt(a, w) + seq(hi),
        w matches Some(i) ==> ok2(i) && cnt2(i) > 0,
    ensures
        inner3_ok(seq(j)),
        cnt3(j) == cnt3(lo) + ocnt(w) + cnt3(hi),
{
    assert(inner3_ok(opt(a, w))) by {
        if let Some(i) = w {
            assert(opt(a, w)[0] == (a, i));
        }
    }
    lemma_inner3_ok_cat(seq(lo) + opt(a, w), seq(hi));
    lemma_inner3_ok_cat(seq(lo), opt(a, w));
    lemma_tot3_app(seq(lo) + opt(a, w), seq(hi));
    lemma_tot3_app(seq(lo), opt(a, w));
    lemma_tot3_opt(a, w);
}

pub proof fn lemma_inner3<V>(t: T3<V>, a: u64)
    requires
        ok3(t),
        mget(t, a) is Some,
    ensures
        ok2(mget(t, a)->0),
        cnt2(mget(t, a)->0) > 0,
        cnt2(mget(t, a)->0) <= cnt3(t),
{
    lemma_mget_some(t, a);
    lemma_tot3_bounds(seq(t));
    let i = choose|i: int| 0 <= i < seq(t).len() && #[trigger] seq(t)[i] == (a, mget(t, a)->0);
}

/// An empty two-level trie is `None`, a non-empty one holds an entry.
pub proof fn lemma_ok2_none<V>(t: T2<V>)
    requires
        ok2(t),
    ensures
        (t is None) == (cnt2(t) == 0),
{
    lemma_tot_bounds(seq(t));
    if t is None {
        assert(seq(t) =~= Seq::<(u64, Tree<V>)>::empty());
    }
}

pub open spec fn c_get3() -> nat {
    69
}

pub open spec fn c_ins3() -> nat {
    3300
}

pub open spec fn c_rem3() -> nat {
    3762
}

pub open spec fn c_pop3() -> nat {
    660
}

pub open spec fn c_take3() -> nat {
    1254
}

/// The entry under `(a, b, c)`.
pub fn get3_b<'a, V>(t: &'a T3<V>, a: u64, b: u64, c: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<&'a V>)
    requires
        ok3(*t),
        old(bud).n() >= c_get3(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        r is Some <==> g3(*t, a, b, c) is Some,
        r matches Some(v) ==> g3(*t, a, b, c) == Some(*v),
        old(bud).n() - final(bud).n() <= c_get3(),
{
    proof {
        lemma_ok3_small(*t);
    }
    match m_get_b(t, a, Tracked(bud)) {
        None => None,
        Some(i) => {
            proof {
                lemma_inner3(*t, a);
            }
            get2_b(i, b, c, Tracked(bud))
        },
    }
}

/// Adds `(a, b, c) -> v` at an absent key.
pub fn ins3_b<V>(t: T3<V>, a: u64, b: u64, c: u64, v: V, Tracked(bud): Tracked<&mut Budget>) -> (r: T3<V>)
    requires
        ok3(t),
        cnt3(t) + 1 <= cap(),
        g3(t, a, b, c) is None,
        old(bud).n() >= c_ins3(),
    ensures
        final(bud).asked() <= old(bud).asked() + z_ins3::<V>(),
        ok3(r),
        cnt3(r) == cnt3(t) + 1,
        forall|x: u64, y: u64, z: u64| #[trigger] g3(r, x, y, z) == if x == a && y == b && z == c {
            Some(v)
        } else {
            g3(t, x, y, z)
        },
        forall|x: u64| #[trigger] c3at(r, x) == c3at(t, x) + if x == a { 1nat } else { 0 },
        old(bud).n() - final(bud).n() <= c_ins3(),
{
    let ghost t0 = t;
    proof {
        lemma_ok3_small(t);
    }
    let (lo, io, hi) = m_take_b(t, a, Tracked(bud));
    proof {
        lemma_dec3(t0, lo, io, hi, a);
        lemma_ok2_empty::<V>();
    }
    let inner = match io {
        Some(i) => i,
        None => None,
    };
    let ghost in0 = inner;
    let inner2 = ins2_b(inner, b, c, v, Tracked(bud));
    let ghost w = inner2;
    let r = m_put_b(lo, a, inner2, hi, Tracked(bud));
    proof {
        assert(seq(r) =~= seq(lo) + opt(a, Some(w)) + seq(hi));
        lemma_put_view(t0, lo, io, hi, a, r, Some(w));
        lemma_comp3(lo, a, Some(w), hi, r);
        assert forall|x: u64, y: u64, z: u64| #[trigger] g3(r, x, y, z) == if x == a && y == b && z == c {
            Some(v)
        } else {
            g3(t0, x, y, z)
        } by {
            if x == a {
                assert(g2(w, y, z) == if y == b && z == c { Some(v) } else { g2(in0, y, z) });
            }
        }
        assert forall|x: u64| #[trigger] c3at(r, x) == c3at(t0, x) + if x == a { 1nat } else { 0 } by {}
    }
    r
}

/// Removes the entry under `(a, b, c)`, if any, returning it.
pub fn rem3_b<V>(t: T3<V>, a: u64, b: u64, c: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (T3<V>, Option<V>))
    requires
        ok3(t),
        old(bud).n() >= c_rem3(),
    ensures
        final(bud).asked() <= old(bud).asked() + z_rem3::<V>(),
        ok3(r.0),
        r.1 == g3(t, a, b, c),
        cnt3(r.0) + (if r.1 is Some { 1int } else { 0 }) == cnt3(t),
        forall|x: u64, y: u64, z: u64| #[trigger] g3(r.0, x, y, z) == if x == a && y == b && z == c {
            None
        } else {
            g3(t, x, y, z)
        },
        forall|x: u64| #[trigger] c3at(r.0, x) + (if x == a && r.1 is Some { 1int } else { 0 }) == c3at(t, x),
        old(bud).n() - final(bud).n() <= c_rem3(),
{
    let ghost t0 = t;
    proof {
        lemma_ok3_small(t);
    }
    let (lo, io, hi) = m_take_b(t, a, Tracked(bud));
    proof {
        lemma_dec3(t0, lo, io, hi, a);
    }
    match io {
        None => {
            let r = m_join_b(lo, hi, Ghost(a), Tracked(bud));
            proof {
                assert(seq(r) =~= seq(lo) + opt(a, None::<T2<V>>) + seq(hi));
                lemma_put_view(t0, lo, None, hi, a, r, None);
                lemma_comp3(lo, a, None, hi, r);
            }
            (r, None)
        },
        Some(inner) => {
            let ghost in0 = inner;
            let (inner2, iv) = rem2_b(inner, b, c, Tracked(bud));
            proof {
                lemma_ok2_none(inner2);
            }
            if inner2.is_none() {
                let r = m_join_b(lo, hi, Ghost(a), Tracked(bud));
                proof {
                    assert(seq(r) =~= seq(lo) + opt(a, None::<T2<V>>) + seq(hi));
                    lemma_put_view(t0, lo, io, hi, a, r, None);
                    lemma_comp3(lo, a, None, hi, r);
                    lemma_ok2_empty::<V>();
                    assert forall|x: u64, y: u64, z: u64| #[trigger] g3(r, x, y, z) == if x == a && y == b && z == c {
                        None
                    } else {
                        g3(t0, x, y, z)
                    } by {
                        if x == a {
                            assert(g2(inner2, y, z) is None);
                        }
                    }
                    assert forall|x: u64| #[trigger] c3at(r, x) + (if x == a && iv is Some { 1int } else { 0 })
                        == c3at(t0, x) by {}
                }
                (r, iv)
            } else {
                let ghost w = inner2;
                let r = m_put_b(lo, a, inner2, hi, Tracked(bud));
                proof {
                    assert(seq(r) =~= seq(lo) + opt(a, Some(w)) + seq(hi));
                    lemma_put_view(t0, lo, io, hi, a, r, Some(w));
                    lemma_comp3(lo, a, Some(w), hi, r);
                    assert forall|x: u64| #[trigger] c3at(r, x) + (if x == a && iv is Some { 1int } else { 0 })
                        == c3at(t0, x) by {}
                }
                (r, iv)
            }
        },
    }
}

/// Pops the first entry `(a, b, c) -> v`.
pub fn pop3_b<V>(t: T3<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: (T3<V>, u64, u64, u64, V))
    requires
        ok3(t),
        cnt3(t) > 0,
        old(bud).n() >= c_pop3(),
    ensures
        final(bud).asked() <= old(bud).asked() + z_rem3::<V>(),
        ok3(r.0),
        g3(t, r.1, r.2, r.3) == Some(r.4),
        cnt3(r.0) + 1 == cnt3(t),
        forall|x: u64, y: u64, z: u64| #[trigger] g3(r.0, x, y, z) == if x == r.1 && y == r.2 && z == r.3 {
            None
        } else {
            g3(t, x, y, z)
        },
        old(bud).n() - final(bud).n() <= c_pop3(),
{
    let ghost t0 = t;
    proof {
        lemma_ok3_small(t);
        if seq(t).len() == 0 {
            assert(seq(t) =~= Seq::<(u64, T2<V>)>::empty());
        }
    }
    let (rest, a, inner) = m_pop_b(t, Tracked(bud));
    let ghost none3 = None::<Box<Node<T2<V>>>>;
    proof {
        assert(seq(none3) =~= Seq::<(u64, T2<V>)>::empty());
        assert(seq(t0) =~= seq(none3) + opt(a, Some(inner)) + seq(rest));
        lemma_dec3(t0, none3, Some(inner), rest, a);
    }
    let ghost in0 = inner;
    let (inner2, b, c, v) = pop2_b(inner, Tracked(bud));
    proof {
        lemma_ok2_none(inner2);
    }
    if inner2.is_none() {
        proof {
            assert(seq(rest) =~= seq(none3) + opt(a, None::<T2<V>>) + seq(rest));
            lemma_put_view(t0, none3, Some(in0), rest, a, rest, None);
            lemma_comp3(none3, a, None, rest, rest);
            lemma_ok2_empty::<V>();
            assert forall|x: u64, y: u64, z: u64| #[trigger] g3(rest, x, y, z) == if x == a && y == b && z == c {
                None
            } else {
                g3(t0, x, y, z)
            } by {
                if x == a {
                    assert(g2(inner2, y, z) is None);
                }
            }
        }
        (rest, a, b, c, v)
    } else {
        let ghost w = inner2;
        let r = m_put_b(None, a, inner2, rest, Tracked(bud));
        proof {
            assert(seq(r) =~= seq(none3) + opt(a, Some(w)) + seq(rest));
            lemma_put_view(t0, none3, Some(in0), rest, a, r, Some(w));
            lemma_comp3(none3, a, Some(w), rest, r);
        }
        (r, a, b, c, v)
    }
}

/// Takes all of outer key `a`'s entries out, as a two-level trie.
pub fn take3_b<V>(t: T3<V>, a: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (T3<V>, T2<V>))
    requires
        ok3(t),
        old(bud).n() >= c_take3(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        ok3(r.0),
        ok2(r.1),
        cnt2(r.1) == c3at(t, a),
        cnt3(r.0) + cnt2(r.1) == cnt3(t),
        forall|y: u64, z: u64| #[trigger] g2(r.1, y, z) == g3(t, a, y, z),
        forall|x: u64, y: u64, z: u64| #[trigger] g3(r.0, x, y, z) == if x == a { None } else { g3(t, x, y, z) },
        forall|x: u64| #[trigger] c3at(r.0, x) == if x == a { 0 } else { c3at(t, x) },
        old(bud).n() - final(bud).n() <= c_take3(),
{
    let ghost t0 = t;
    proof {
        lemma_ok3_small(t);
    }
    let (lo, io, hi) = m_take_b(t, a, Tracked(bud));
    proof {
        lemma_dec3(t0, lo, io, hi, a);
        lemma_ok2_empty::<V>();
    }
    let r = m_join_b(lo, hi, Ghost(a), Tracked(bud));
    proof {
        assert(seq(r) =~= seq(lo) + opt(a, None::<T2<V>>) + seq(hi));
        lemma_put_view(t0, lo, io, hi, a, r, None);
        lemma_comp3(lo, a, None, hi, r);
    }
    let inner = match io {
        Some(i) => i,
        None => None,
    };
    (r, inner)
}

} // verus!
