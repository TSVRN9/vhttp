//! The index for values of any length up to `MAX_VALUE`: a `BTree` whose entries hold a value that fits a leaf after a byte 0, and
//! of a longer one, after a byte 1, its length and the first page of its `chain`. The tree and its proofs know nothing of it.
use crate::btree::{BTree, Batch, Error};
#[cfg(verus_only)]
use crate::btree::{bulk, hiv, inset, leaf_at, lemma_foot, lg, lookup, upto};
use crate::chain::*;
use crate::check::*;
use crate::node::*;
use crate::order::*;
#[cfg(verus_only)]
use crate::page::lies;
use crate::store::*;
use crate::tree::*;
use dbspec::bytes::*;
#[allow(unused_imports)]
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

/// Bytes of a value at most: 2^30, about SQLite's default limit.
pub const MAX_VALUE: usize = 0x4000_0000;

pub open spec fn fits(k: Bytes, v: Bytes) -> bool {
    k.len() <= MAX_KEY && v.len() <= MAX_VALUE
}

/// What the tree holds for a long value.
pub open spec fn stub(len: nat, at: u64) -> Bytes {
    seq![1u8] + le_bytes(len, 8) + ptr(at)
}

/// A value of at most so many bytes is in the leaf with its key, however long that is.
pub const LONG: usize = 506;

/// The tree's `s` stands for `v`, which has the pages `ids` to itself.
pub open spec fn entry(p: Pages, s: Bytes, v: Bytes, ids: Seq<u64>) -> bool {
    &&& s.len() > 0
    &&& if s[0] == 0 {
        ids.len() == 0 && v == s.skip(1)
    } else {
        s == stub(v.len(), ids[0]) && LONG < v.len() <= MAX_VALUE && chain(p, ids, v)
    }
}

/// The keys of `m` are the tree's, its values are what the tree's stand for, and no page has two owners. `m` may lack some.
pub open spec fn owns(p: Pages, tf: Set<u64>, tm: KvMap, m: KvMap, cs: Map<Bytes, Seq<u64>>) -> bool {
    &&& forall|k: Bytes| #[trigger] m.contains_key(k) ==> tm.contains_key(k) && entry(p, tm[k], m[k], cs[k])
    &&& forall|k: Bytes, x: u64| m.contains_key(k) && #[trigger] cs[k].contains(x) ==> !tf.contains(x)
    &&& forall|j: Bytes, k: Bytes, x: u64| #![trigger cs[j].contains(x), cs[k].contains(x)]
        m.contains_key(j) && m.contains_key(k) && j != k ==> !(cs[j].contains(x) && cs[k].contains(x))
}

/// Page `x` holds a part of a value.
pub open spec fn chained(m: KvMap, cs: Map<Bytes, Seq<u64>>, x: u64) -> bool {
    exists|k: Bytes| m.contains_key(k) && #[trigger] cs[k].contains(x)
}

/// How a map lies in its pages: the tree's own entries and pages, and each long value's.
pub ghost struct Parts {
    pub tm: KvMap,
    pub tf: Set<u64>,
    pub cs: Map<Bytes, Seq<u64>>,
}

pub open spec fn built(p: Pages, root: u64, m: KvMap, foot: Set<u64>, q: Parts) -> bool {
    &&& crate::btree::holds(p, root, q.tm, q.tf)
    &&& owns(p, q.tf, q.tm, m, q.cs)
    &&& forall|k: Bytes| #[trigger] q.tm.contains_key(k) ==> m.contains_key(k)
    &&& forall|x: u64| #[trigger] foot.contains(x) <==> q.tf.contains(x) || chained(m, q.cs, x)
}

/// The pages `foot`, all of them, hold a tree at `root` and its long values, together exactly `m`.
pub open spec fn holds(p: Pages, root: u64, m: KvMap, foot: Set<u64>) -> bool {
    exists|q: Parts| #[trigger] built(p, root, m, foot, q)
}

/// Pages that long values among the entries `s` take.
pub open spec fn heavy(s: Seq<(Bytes, Bytes)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        heavy(s.drop_last()) + pages_for(s.last().1.len())
    }
}

/// No value of `m` takes more than `c` pages.
pub open spec fn small(m: KvMap, c: nat) -> bool {
    forall|k: Bytes| #[trigger] m.contains_key(k) ==> pages_for(m[k].len()) <= c
}

/// What entries of `m` weigh, if none is heavier than `c`.
pub proof fn lemma_heavy(s: Seq<(Bytes, Bytes)>, m: KvMap, c: nat)
    requires
        small(m, c),
        forall|j: int| 0 <= j < s.len() ==> m.contains_pair((#[trigger] s[j]).0, s[j].1),
    ensures
        heavy(s) <= s.len() * c,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|j: int| 0 <= j < t.len() implies m.contains_pair((#[trigger] t[j]).0, t[j].1) by {
            assert(t[j] == s[j]);
        }
        lemma_heavy(t, m, c);
        assert(m.contains_pair(s[s.len() - 1].0, s[s.len() - 1].1));
        assert(t.len() * c + c == s.len() * c) by (nonlinear_arith)
            requires
                t.len() + 1 == s.len(),
        ;
    } else {
        assert(s.len() * c >= 0) by (nonlinear_arith);
    }
}

pub proof fn lemma_heavy_add(a: Seq<(Bytes, Bytes)>, b: Seq<(Bytes, Bytes)>)
    ensures
        heavy(a + b) == heavy(a) + heavy(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_heavy_add(a, b.drop_last());
    }
}

/// One value more, of `n` entries.
proof fn lemma_heavy_err(s: Seq<(Bytes, Bytes)>, k: Bytes, m: KvMap, n: nat)
    requires
        m.contains_key(k),
        s.len() < n,
        forall|j: int| 0 <= j < s.len() ==> m.contains_pair((#[trigger] s[j]).0, s[j].1),
    ensures
        forall|c: nat| #[trigger] small(m, c) ==> heavy(s) + pages_for(m[k].len()) <= n * c,
{
    assert forall|c: nat| #[trigger] small(m, c) implies heavy(s) + pages_for(m[k].len()) <= n * c by {
        lemma_heavy(s, m, c);
        assert(s.len() * c + c <= n * c) by (nonlinear_arith)
            requires
                s.len() + 1 <= n,
        ;
    }
}

pub open spec fn len_at(m: KvMap, k: Bytes) -> nat {
    if m.contains_key(k) {
        m[k].len()
    } else {
        0
    }
}

pub open spec fn ids_at(m: KvMap, cs: Map<Bytes, Seq<u64>>, k: Bytes) -> Seq<u64> {
    if m.contains_key(k) {
        cs[k]
    } else {
        Seq::empty()
    }
}

// --- laws ---

proof fn lemma_stub(a: nat, x: u64, b: nat, y: u64)
    requires
        a <= MAX_VALUE,
        b <= MAX_VALUE,
        stub(a, x) == stub(b, y),
    ensures
        a == b,
        x == y,
{
    lemma_p256();
    lemma_le_len(a, 8);
    lemma_le_len(b, 8);
    lemma_le_len(x as nat, 8);
    lemma_le_len(y as nat, 8);
    assert(stub(a, x).subrange(1, 9) =~= le_bytes(a, 8));
    assert(stub(b, y).subrange(1, 9) =~= le_bytes(b, 8));
    assert(stub(a, x).subrange(9, 17) =~= ptr(x));
    assert(stub(b, y).subrange(9, 17) =~= ptr(y));
    lemma_le_inj(a, b, 8);
    lemma_le_inj(x as nat, y as nat, 8);
}

/// What the tree holds determines the value and its pages.
proof fn lemma_entry_unique(p: Pages, s: Bytes, v: Bytes, w: Bytes, a: Seq<u64>, b: Seq<u64>)
    requires
        entry(p, s, v, a),
        entry(p, s, w, b),
    ensures
        v == w,
        a == b,
{
    if s[0] == 0 {
        assert(a =~= b);
    } else {
        lemma_stub(v.len(), a[0], w.len(), b[0]);
        lemma_chain_unique(p, a, b, v, w);
    }
}

proof fn lemma_entry_frame(p: Pages, q: Pages, s: Bytes, v: Bytes, ids: Seq<u64>)
    requires
        entry(p, s, v, ids),
        forall|x: u64| #[trigger] ids.contains(x) ==> same(p, q, x),
    ensures
        entry(q, s, v, ids),
{
    if s[0] != 0 {
        lemma_chain_frame(p, q, ids, v);
    }
}

proof fn lemma_entry_owned(p: Pages, s: Bytes, v: Bytes, ids: Seq<u64>)
    requires
        entry(p, s, v, ids),
    ensures
        forall|x: u64| #[trigger] ids.contains(x) ==> p.contains_key(x),
{
    if s[0] != 0 {
        lemma_chain_owned(p, ids, v);
    }
}

/// All owned pages are there.
proof fn lemma_built_owned(p: Pages, root: u64, m: KvMap, foot: Set<u64>, q: Parts)
    requires
        built(p, root, m, foot, q),
    ensures
        forall|x: u64| #[trigger] foot.contains(x) ==> p.contains_key(x),
{
    lemma_foot(p, root, q.tm, q.tf);
    assert forall|x: u64| #[trigger] foot.contains(x) implies p.contains_key(x) by {
        if chained(m, q.cs, x) {
            let k = choose|k: Bytes| m.contains_key(k) && #[trigger] q.cs[k].contains(x);
            lemma_entry_owned(p, q.tm[k], m[k], q.cs[k]);
        }
    }
}

pub proof fn lemma_frame(p0: Pages, p1: Pages, root: u64, m: KvMap, foot: Set<u64>)
    requires
        holds(p0, root, m, foot),
        forall|x: u64| #[trigger] foot.contains(x) ==> same(p0, p1, x),
    ensures
        holds(p1, root, m, foot),
{
    let q = choose|q: Parts| #[trigger] built(p0, root, m, foot, q);
    lemma_built_frame(p0, p1, root, m, foot, q);
}

proof fn lemma_built_frame(p0: Pages, p1: Pages, root: u64, m: KvMap, foot: Set<u64>, q: Parts)
    requires
        built(p0, root, m, foot, q),
        forall|x: u64| #[trigger] foot.contains(x) ==> same(p0, p1, x),
    ensures
        built(p1, root, m, foot, q),
{
    assert forall|x: u64| #[trigger] q.tf.contains(x) implies same(p0, p1, x) by {
        assert(foot.contains(x));
    }
    crate::btree::lemma_frame(p0, p1, root, q.tm, q.tf);
    assert forall|k: Bytes| #[trigger] m.contains_key(k) implies q.tm.contains_key(k) && entry(p1, q.tm[k], m[k], q.cs[k]) by {
        assert forall|x: u64| #[trigger] q.cs[k].contains(x) implies same(p0, p1, x) by {
            assert(foot.contains(x));
        }
        lemma_entry_frame(p0, p1, q.tm[k], m[k], q.cs[k]);
    }
}

/// The pages and the root determine the entries and the pages owned, so recovery may read both by `choose`.
pub proof fn lemma_unique(p: Pages, root: u64, m1: KvMap, foot1: Set<u64>, m2: KvMap, foot2: Set<u64>)
    requires
        holds(p, root, m1, foot1),
        holds(p, root, m2, foot2),
    ensures
        m1 == m2,
        foot1 == foot2,
{
    let a = choose|q: Parts| #[trigger] built(p, root, m1, foot1, q);
    let b = choose|q: Parts| #[trigger] built(p, root, m2, foot2, q);
    crate::btree::lemma_unique(p, root, a.tm, a.tf, b.tm, b.tf);
    assert forall|k: Bytes| #[trigger] m1.contains_key(k) <==> m2.contains_key(k) by {
        assert(m1.contains_key(k) ==> a.tm.contains_key(k));
        assert(m2.contains_key(k) ==> b.tm.contains_key(k));
    }
    assert forall|k: Bytes| #[trigger] m1.contains_key(k) implies m1[k] == m2[k] && a.cs[k] == b.cs[k] by {
        assert(m2.contains_key(k));
        lemma_entry_unique(p, a.tm[k], m1[k], m2[k], a.cs[k], b.cs[k]);
    }
    assert(m1 =~= m2);
    assert forall|x: u64| foot1.contains(x) <==> foot2.contains(x) by {
        if chained(m1, a.cs, x) {
            let k = choose|k: Bytes| m1.contains_key(k) && #[trigger] a.cs[k].contains(x);
            assert(b.cs[k].contains(x));
        }
        if chained(m2, b.cs, x) {
            let k = choose|k: Bytes| m2.contains_key(k) && #[trigger] b.cs[k].contains(x);
            assert(m1.contains_key(k));
            assert(a.cs[k].contains(x));
        }
    }
    assert(foot1 =~= foot2);
}

/// One key more: its value's pages are nobody's.
proof fn lemma_owns_insert(p: Pages, tf: Set<u64>, tm: KvMap, m: KvMap, cs: Map<Bytes, Seq<u64>>, k: Bytes, v: Bytes, ids: Seq<u64>)
    requires
        owns(p, tf, tm, m, cs),
        !m.contains_key(k),
        tm.contains_key(k),
        entry(p, tm[k], v, ids),
        forall|x: u64| #[trigger] ids.contains(x) ==> !tf.contains(x) && !chained(m, cs, x),
    ensures
        owns(p, tf, tm, m.insert(k, v), cs.insert(k, ids)),
        forall|x: u64| #[trigger] chained(m.insert(k, v), cs.insert(k, ids), x) <==> chained(m, cs, x) || ids.contains(x),
{
    let (m2, cs2) = (m.insert(k, v), cs.insert(k, ids));
    assert forall|x: u64| #[trigger] chained(m2, cs2, x) <==> chained(m, cs, x) || ids.contains(x) by {
        if chained(m, cs, x) {
            let j = choose|j: Bytes| m.contains_key(j) && #[trigger] cs[j].contains(x);
            assert(m2.contains_key(j) && cs2[j].contains(x));
        }
        if ids.contains(x) {
            assert(m2.contains_key(k) && cs2[k].contains(x));
        }
        if chained(m2, cs2, x) {
            let j = choose|j: Bytes| m2.contains_key(j) && #[trigger] cs2[j].contains(x);
            if j != k {
                assert(m.contains_key(j) && cs[j].contains(x));
            }
        }
    }
    assert forall|j: Bytes| #[trigger] m2.contains_key(j) implies tm.contains_key(j) && entry(p, tm[j], m2[j], cs2[j]) by {
        if j != k {
            assert(m.contains_key(j));
        }
    }
    assert forall|j: Bytes, x: u64| m2.contains_key(j) && #[trigger] cs2[j].contains(x) implies !tf.contains(x) by {
        if j != k {
            assert(m.contains_key(j) && cs[j].contains(x));
        }
    }
    assert forall|i: Bytes, j: Bytes, x: u64| #![trigger cs2[i].contains(x), cs2[j].contains(x)]
        m2.contains_key(i) && m2.contains_key(j) && i != j implies !(cs2[i].contains(x) && cs2[j].contains(x)) by {
        if cs2[i].contains(x) && cs2[j].contains(x) {
            if i == k {
                assert(cs[j].contains(x) && m.contains_key(j));
            } else if j == k {
                assert(cs[i].contains(x) && m.contains_key(i));
            } else {
                assert(cs[i].contains(x) && cs[j].contains(x));
            }
        }
    }
}

/// One key less.
proof fn lemma_owns_remove(p: Pages, tf: Set<u64>, tm: KvMap, m: KvMap, cs: Map<Bytes, Seq<u64>>, k: Bytes)
    requires
        owns(p, tf, tm, m, cs),
    ensures
        owns(p, tf, tm, m.remove(k), cs),
        forall|x: u64| #[trigger] chained(m.remove(k), cs, x) <==> chained(m, cs, x) && !ids_at(m, cs, k).contains(x),
{
    let m2 = m.remove(k);
    assert forall|x: u64| #[trigger] chained(m2, cs, x) <==> chained(m, cs, x) && !ids_at(m, cs, k).contains(x) by {
        if chained(m2, cs, x) {
            let j = choose|j: Bytes| m2.contains_key(j) && #[trigger] cs[j].contains(x);
            assert(m.contains_key(j) && cs[j].contains(x));
            assert(ids_at(m, cs, k).contains(x) ==> cs[k].contains(x));
        }
        if chained(m, cs, x) && !ids_at(m, cs, k).contains(x) {
            let j = choose|j: Bytes| m.contains_key(j) && #[trigger] cs[j].contains(x);
            assert(m2.contains_key(j) && cs[j].contains(x));
        }
    }
    assert forall|j: Bytes| #[trigger] m2.contains_key(j) implies tm.contains_key(j) && entry(p, tm[j], m2[j], cs[j]) by {
        assert(m.contains_key(j));
    }
}

/// The same owners in other pages, of a tree with other pages and the same entries for `m`.
proof fn lemma_owns_move(p: Pages, q: Pages, tf: Set<u64>, tf2: Set<u64>, tm: KvMap, tm2: KvMap, m: KvMap, cs: Map<Bytes, Seq<u64>>)
    requires
        owns(p, tf, tm, m, cs),
        forall|x: u64| #[trigger] chained(m, cs, x) ==> same(p, q, x) && !tf2.contains(x),
        forall|k: Bytes| #[trigger] m.contains_key(k) ==> tm2.contains_key(k) && tm2[k] == tm[k],
    ensures
        owns(q, tf2, tm2, m, cs),
{
    assert forall|k: Bytes| #[trigger] m.contains_key(k) implies tm2.contains_key(k) && entry(q, tm2[k], m[k], cs[k]) by {
        assert forall|x: u64| #[trigger] cs[k].contains(x) implies same(p, q, x) by {
            assert(chained(m, cs, x));
        }
        lemma_entry_frame(p, q, tm[k], m[k], cs[k]);
    }
    assert forall|k: Bytes, x: u64| m.contains_key(k) && #[trigger] cs[k].contains(x) implies !tf2.contains(x) by {
        assert(chained(m, cs, x));
    }
}

/// What a `put` or `delete` of `k` went through: the new value's pages were written, then the tree changed, then the old
/// value's pages were freed.
ghost struct Change {
    root: u64,
    k: Bytes,
    m: KvMap,
    foot: Set<u64>,
    q: Parts,
    /// The new value, what the tree holds for it, its pages.
    val: Option<(Bytes, Bytes, Seq<u64>)>,
    tf: Set<u64>,
    p0: Pages,
    p1: Pages,
    p2: Pages,
    p3: Pages,
}

impl Change {
    spec fn new_ids(self) -> Seq<u64> {
        match self.val {
            Some(n) => n.2,
            None => Seq::empty(),
        }
    }

    spec fn old_ids(self) -> Seq<u64> {
        ids_at(self.m, self.q.cs, self.k)
    }

    spec fn tm2(self) -> KvMap {
        match self.val {
            Some(n) => self.q.tm.insert(self.k, n.1),
            None => self.q.tm.remove(self.k),
        }
    }

    spec fn m2(self) -> KvMap {
        match self.val {
            Some(n) => self.m.insert(self.k, n.0),
            None => self.m.remove(self.k),
        }
    }

    spec fn cs2(self) -> Map<Bytes, Seq<u64>> {
        match self.val {
            Some(n) => self.q.cs.insert(self.k, n.2),
            None => self.q.cs,
        }
    }

    spec fn foot2(self) -> Set<u64> {
        self.foot.difference(self.q.tf).difference(self.old_ids().to_set()).union(self.tf).union(self.new_ids().to_set())
    }

    spec fn ok(self) -> bool {
        &&& built(self.p0, self.root, self.m, self.foot, self.q)
        &&& step(self.p0, self.p1, nothing(), among(self.new_ids()))
        &&& self.val matches Some(n) ==> entry(self.p1, n.1, n.0, n.2)
        &&& step(self.p1, self.p2, inset(self.q.tf), inset(self.tf))
        &&& crate::btree::holds(self.p2, self.root, self.tm2(), self.tf)
        &&& step(self.p2, self.p3, among(self.old_ids()), nothing())
    }
}

/// Whose page is whose along the way.
proof fn lemma_change_pages(c: Change)
    requires
        c.ok(),
    ensures
        forall|x: u64| #[trigger] c.new_ids().contains(x) ==> !c.p0.contains_key(x) && !c.tf.contains(x) && same(c.p1, c.p3, x),
        forall|x: u64| #[trigger] chained(c.m, c.q.cs, x) ==> c.p0.contains_key(x) && !c.tf.contains(x) && !c.q.tf.contains(x) && (
        !c.old_ids().contains(x) ==> same(c.p0, c.p3, x)),
        forall|x: u64| #[trigger] c.tf.contains(x) ==> same(c.p2, c.p3, x) && (c.q.tf.contains(x) || !c.p0.contains_key(x)),
        forall|x: u64| #[trigger] c.old_ids().contains(x) ==> chained(c.m, c.q.cs, x),
{
    lemma_built_owned(c.p0, c.root, c.m, c.foot, c.q);
    let (a, b) = (among(c.new_ids()), inset(c.tf));
    assert forall|x: u64| #[trigger] c.old_ids().contains(x) implies chained(c.m, c.q.cs, x) by {
        assert(c.m.contains_key(c.k) && c.q.cs[c.k].contains(x));
    }
    assert forall|x: u64| #[trigger] c.new_ids().contains(x) implies !c.p0.contains_key(x) && !c.tf.contains(x) && same(c.p1, c.p3, x) by {
        assert(a(x));
        assert(!c.foot.contains(x));
        assert(c.p1.contains_key(x) && !inset(c.q.tf)(x));
        assert(same(c.p1, c.p2, x));
        assert(b(x) == c.tf.contains(x));
        assert(!among(c.old_ids())(x));
        assert(same(c.p2, c.p3, x));
    }
    assert forall|x: u64| #[trigger] chained(c.m, c.q.cs, x) implies c.p0.contains_key(x) && !c.tf.contains(x) && !c.q.tf.contains(x) && (
    !c.old_ids().contains(x) ==> same(c.p0, c.p3, x)) by {
        assert(c.foot.contains(x));
        assert(!nothing()(x) && same(c.p0, c.p1, x));
        let k = choose|k: Bytes| c.m.contains_key(k) && #[trigger] c.q.cs[k].contains(x);
        assert(!inset(c.q.tf)(x) && same(c.p1, c.p2, x));
        assert(b(x) == c.tf.contains(x));
        if !c.old_ids().contains(x) {
            assert(!among(c.old_ids())(x) && same(c.p2, c.p3, x));
        }
    }
    assert forall|x: u64| #[trigger] c.tf.contains(x) implies same(c.p2, c.p3, x) && (c.q.tf.contains(x) || !c.p0.contains_key(x)) by {
        assert(b(x));
        assert(inset(c.q.tf)(x) == c.q.tf.contains(x));
        if c.old_ids().contains(x) {
            assert(chained(c.m, c.q.cs, x));
        }
        assert(!among(c.old_ids())(x) && same(c.p2, c.p3, x));
        if c.p0.contains_key(x) {
            assert(!nothing()(x) && same(c.p0, c.p1, x));
        }
    }
}

proof fn lemma_change_built(c: Change)
    requires
        c.ok(),
    ensures
        built(c.p3, c.root, c.m2(), c.foot2(), Parts { tm: c.tm2(), tf: c.tf, cs: c.cs2() }),
{
    let (k, tm2, m2, cs2) = (c.k, c.tm2(), c.m2(), c.cs2());
    let m1 = c.m.remove(k);
    lemma_change_pages(c);
    crate::btree::lemma_frame(c.p2, c.p3, c.root, tm2, c.tf);
    lemma_owns_remove(c.p0, c.q.tf, c.q.tm, c.m, c.q.cs, k);
    assert forall|j: Bytes| #[trigger] m1.contains_key(j) implies tm2.contains_key(j) && tm2[j] == c.q.tm[j] by {
        assert(c.m.contains_key(j));
    }
    lemma_owns_move(c.p0, c.p3, c.q.tf, c.tf, c.q.tm, tm2, m1, c.q.cs);
    if let Some(n) = c.val {
        lemma_entry_frame(c.p1, c.p3, n.1, n.0, n.2);
        assert forall|x: u64| #[trigger] n.2.contains(x) implies !c.tf.contains(x) && !chained(m1, c.q.cs, x) by {
            assert(c.new_ids().contains(x));
        }
        lemma_owns_insert(c.p3, c.tf, tm2, m1, c.q.cs, k, n.0, n.2);
        assert(m1.insert(k, n.0) =~= m2);
    }
    assert forall|x: u64| #[trigger] c.foot2().contains(x) <==> c.tf.contains(x) || chained(m2, cs2, x) by {
        assert(c.foot.contains(x) <==> c.q.tf.contains(x) || chained(c.m, c.q.cs, x));
        assert(c.old_ids().to_set().contains(x) <==> c.old_ids().contains(x));
        assert(c.new_ids().to_set().contains(x) <==> c.new_ids().contains(x));
        assert(chained(m1, c.q.cs, x) <==> chained(c.m, c.q.cs, x) && !c.old_ids().contains(x));
    }
    assert forall|j: Bytes| #[trigger] tm2.contains_key(j) implies m2.contains_key(j) by {
        if j != k {
            assert(c.q.tm.contains_key(j));
        }
    }
}

proof fn lemma_change_step(c: Change)
    requires
        c.ok(),
    ensures
        step(c.p0, c.p3, inset(c.foot), inset(c.foot2())),
{
    lemma_change_pages(c);
    let (a, b) = (inset(c.foot), inset(c.foot2()));
    let (new, old) = (c.new_ids(), c.old_ids());
    assert forall|x: u64| #[trigger] c.foot2().contains(x) <==> c.tf.contains(x) || new.contains(x) || (c.foot.contains(x) && !c.q.tf.contains(x)
        && !old.contains(x)) by {}
    assert forall|x: u64| #[trigger] c.p0.contains_key(x) && !a(x) implies same(c.p0, c.p3, x) by {
        assert(!nothing()(x) && same(c.p0, c.p1, x));
        assert(!c.foot.contains(x));
        assert(!inset(c.q.tf)(x) && same(c.p1, c.p2, x));
        assert(!among(old)(x) && same(c.p2, c.p3, x));
    }
    assert forall|x: u64| #[trigger] b(x) implies c.p3.contains_key(x) && (a(x) || !c.p0.contains_key(x)) by {
        assert(c.foot2().contains(x));
        assert(c.foot.contains(x) <==> c.q.tf.contains(x) || chained(c.m, c.q.cs, x));
    }
    assert forall|x: u64| #[trigger] c.p3.contains_key(x) implies b(x) || (c.p0.contains_key(x) && !a(x)) by {
        assert(c.foot2().contains(x) == b(x));
        assert(nothing()(x) || (c.p2.contains_key(x) && !among(old)(x)));
        assert(inset(c.tf)(x) || (c.p1.contains_key(x) && !inset(c.q.tf)(x)));
        assert(c.p1.contains_key(x) ==> among(new)(x) || c.p0.contains_key(x));
        assert(c.foot.contains(x) <==> c.q.tf.contains(x) || chained(c.m, c.q.cs, x));
    }
}

/// A scan of the tree is one of the map, value by value.
/// The first `n` entries of a scan are the scan up to the next.
proof fn lemma_scan_start(s: Seq<(Bytes, Bytes)>, m: KvMap, lo: Bytes, hi: Option<Bytes>, n: int)
    requires
        is_scan(s, m, lo, hi),
        0 < n < s.len(),
    ensures
        is_scan(s.take(n), m, lo, Some(s[n].0)),
        lex_lt(lo, s[n].0),
        in_range(s[n].0, lo, hi),
{
    broadcast use order;

    let (t, k) = (s.take(n), s[n].0);
    assert(in_range(s[n].0, lo, hi) && in_range(s[0].0, lo, hi));
    assert(lex_lt(s[0].0, k));
    assert forall|x: Bytes| #[trigger] m.contains_key(x) && in_range(x, lo, Some(k)) implies exists|i: int| 0 <= i < t.len() && (#[trigger] t[i]).0 == x by {
        let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == x;
        assert(i > n ==> lex_lt(k, s[i].0));
        assert(t[i].0 == x);
    }
}

pub proof fn lemma_scan_of(s: Seq<(Bytes, Bytes)>, t: Seq<(Bytes, Bytes)>, tm: KvMap, m: KvMap, lo: Bytes, hi: Option<Bytes>)
    requires
        is_scan(s, tm, lo, hi),
        t.len() == s.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] t[i]).0 == s[i].0 && m.contains_pair(t[i].0, t[i].1),
        forall|k: Bytes| #[trigger] m.contains_key(k) ==> tm.contains_key(k),
    ensures
        is_scan(t, m, lo, hi),
{
    assert forall|i: int, j: int| #![trigger t[i], t[j]] 0 <= i < j < t.len() implies lex_lt(t[i].0, t[j].0) by {
        assert(lex_lt(s[i].0, s[j].0));
    }
    assert forall|i: int| 0 <= i < t.len() implies in_range((#[trigger] t[i]).0, lo, hi) by {
        assert(in_range(s[i].0, lo, hi));
    }
    assert forall|k: Bytes| #[trigger] m.contains_key(k) && in_range(k, lo, hi) implies exists|i: int|
        0 <= i < t.len() && (#[trigger] t[i]).0 == k by {
        assert(tm.contains_key(k));
        let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k;
        assert(t[i].0 == k);
    }
}

/// What stands for a value is hardly longer than it.
proof fn lemma_entry_len(p: Pages, s: Bytes, v: Bytes, ids: Seq<u64>)
    requires
        entry(p, s, v, ids),
    ensures
        s.len() <= v.len() + 17,
{
    if s[0] != 0 {
        lemma_le_len(v.len(), 8);
        lemma_le_len(ids[0] as nat, 8);
    }
}

// --- entries in bytes ---

enum Held {
    Here,
    Chain(u64, usize),
}

/// What kind of entry is it?
fn held(s: &Vec<u8>) -> (r: Option<Held>)
    ensures
        r matches Some(Held::Here) ==> s@.len() > 0 && s@[0] == 0,
        r matches Some(Held::Chain(at, len)) ==> s@.len() > 0 && s@[0] != 0 && LONG < len <= MAX_VALUE && s@ == stub(len as nat, at),
        r is None ==> s@.len() == 0 || s@[0] != 0,
        r is None ==> forall|len: nat, at: u64| LONG < len <= MAX_VALUE ==> s@ != #[trigger] stub(len, at),
{
    proof {
        lemma_p256();
        assert forall|len: nat, at: u64| #[trigger] stub(len, at).len() == 17 && stub(len, at)[0] == 1 && stub(len, at).subrange(1, 9)
            == le_bytes(len, 8) by {
            lemma_le_len(len, 8);
            lemma_le_len(at as nat, 8);
            assert(stub(len, at).subrange(1, 9) =~= le_bytes(len, 8));
        }
    }
    if s.len() == 0 {
        return None;
    }
    if s[0] == 0 {
        return Some(Held::Here);
    }
    if s[0] != 1 || s.len() != 17 {
        return None;
    }
    let len = get_num(s, 1, 8).0;
    let at = get_num(s, 9, 8).0;
    if len <= LONG as u64 || len > MAX_VALUE as u64 {
        proof {
            assert forall|l: nat, x: u64| LONG < l <= MAX_VALUE implies s@ != #[trigger] stub(l, x) by {
                if s@ == stub(l, x) {
                    lemma_le_inj(l, len as nat, 8);
                }
            }
        }
        return None;
    }
    proof {
        lemma_le_len(len as nat, 8);
        lemma_le_len(at as nat, 8);
        assert(s@ =~= seq![1u8] + s@.subrange(1, 9) + s@.subrange(9, 17));
    }
    Some(Held::Chain(at, len as usize))
}

/// The value that `s` stands for.
fn load<S: PageStore>(store: &mut S, s: &Vec<u8>, Ghost(v): Ghost<Bytes>, Ghost(ids): Ghost<Seq<u64>>) -> (r: Result<Vec<u8>, S::Err>)
    requires
        old(store).wf(),
        entry(old(store).pages(), s@, v, ids),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).pages() == old(store).pages(),
        final(store).reads() <= old(store).reads() + pages_for(v.len()),
        final(store).writes() == old(store).writes(),
        r matches Ok(b) ==> b@ == v,
        r is Err ==> S::faulty(old(store).base()),
{
    match held(s) {
        Some(Held::Chain(at, len)) => {
            proof {
                lemma_stub(v.len(), ids[0], len as nat, at);
            }
            read_chain(store, at, len, Ghost(ids), Ghost(v))
        },
        Some(Held::Here) => {
            let b = slice(s, 1, s.len() - 1);
            assert(b@ =~= v);
            Ok(b)
        },
        None => {
            assert(false);
            Ok(Vec::new())
        },
    }
}

/// Frees what the value that `s` stands for has to itself, and gives back the value.
fn release<S: PageStore>(store: &mut S, s: &Vec<u8>, Ghost(v): Ghost<Bytes>, Ghost(ids): Ghost<Seq<u64>>) -> (r: Result<Vec<u8>, S::Err>)
    requires
        old(store).wf(),
        entry(old(store).pages(), s@, v, ids),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() <= old(store).reads() + pages_for(v.len()),
        final(store).writes() <= old(store).writes() + pages_for(v.len()),
        kept(old(store).pages(), final(store).pages(), among(ids)),
        r matches Ok(b) ==> b@ == v && step(old(store).pages(), final(store).pages(), among(ids), nothing()),
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    match held(s) {
        Some(Held::Chain(at, len)) => {
            proof {
                lemma_stub(v.len(), ids[0], len as nat, at);
            }
            free_chain(store, at, len, Ghost(ids), Ghost(v))
        },
        _ => {
            let b = slice(s, 1, s.len() - 1);
            assert(b@ =~= v);
            Ok(b)
        },
    }
}

/// Stores `v` for a key of `k` bytes: what the tree is to hold, and the pages written.
fn pack<S: PageStore>(store: &mut S, k: usize, v: &Vec<u8>) -> (r: Result<(Vec<u8>, Ghost<Seq<u64>>), S::Err>)
    requires
        old(store).wf(),
        k <= MAX_KEY,
        v@.len() <= MAX_VALUE,
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() == old(store).reads(),
        final(store).writes() <= old(store).writes() + 2 * pages_for(v@.len()),
        kept(old(store).pages(), final(store).pages(), nothing()),
        r matches Ok((s, ids)) ==> {
            &&& entry(final(store).pages(), s@, v@, ids@)
            &&& k + s@.len() <= MAX_ENTRY
            &&& step(old(store).pages(), final(store).pages(), nothing(), among(ids@))
        },
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    if v.len() < MAX_ENTRY - k {
        let mut s: Vec<u8> = Vec::with_capacity(v.len() + 1);
        s.push(0);
        let mut i: usize = 0;
        while i < v.len()
            invariant
                i <= v@.len(),
                s@ == seq![0u8] + v@.take(i as int),
            decreases v@.len() - i,
        {
            s.push(v[i]);
            i += 1;
            assert(s@ =~= seq![0u8] + v@.take(i as int));
        }
        assert(s@.skip(1) =~= v@);
        return Ok((s, Ghost(Seq::empty())));
    }
    let (at, ids) = write_chain(store, v)?;
    let mut s: Vec<u8> = Vec::with_capacity(17);
    s.push(1);
    let mut l = ptr_of(v.len() as u64);
    let mut a = ptr_of(at);
    s.append(&mut l);
    s.append(&mut a);
    proof {
        lemma_le_len(v@.len(), 8);
        lemma_le_len(at as nat, 8);
        assert(s@ =~= stub(v@.len(), at));
    }
    Ok((s, ids))
}

// --- the map ---

/// A `BTree` whose values may be long. Its `root` never changes.
pub struct BigTree {
    pub t: BTree,
    /// The entries.
    pub m: Ghost<KvMap>,
    /// The pages it owns.
    pub foot: Ghost<Set<u64>>,
    /// The pages of each entry's value.
    pub cs: Ghost<Map<Bytes, Seq<u64>>>,
}

/// A batch has no more entries than there are.
pub proof fn lemma_batch_len(s: Seq<(Bytes, Bytes)>, m: KvMap, lo: Bytes, hi: Option<Bytes>)
    requires
        is_scan(s, m, lo, hi),
    ensures
        s.len() <= m.len(),
{
    let ks = s.map_values(|e: (Bytes, Bytes)| e.0);
    assert forall|i: int, j: int| 0 <= i < ks.len() && 0 <= j < ks.len() && i != j implies ks[i] != ks[j] by {
        lemma_lex_irrefl(ks[i]);
        if i < j {
            assert(lex_lt(s[i].0, s[j].0));
        } else {
            assert(lex_lt(s[j].0, s[i].0));
        }
    }
    assert(ks.no_duplicates());
    ks.unique_seq_to_set();
    assert forall|k: Bytes| ks.to_set().contains(k) implies m.dom().contains(k) by {
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == k;
        assert(m.contains_pair(s[j].0, s[j].1));
    }
    vstd::set_lib::lemma_len_subset(ks.to_set(), m.dom());
}

impl BigTree {
    pub open spec fn parts(&self) -> Parts {
        Parts { tm: self.t.m@, tf: self.t.foot@, cs: self.cs@ }
    }

    pub open spec fn root(&self) -> u64 {
        self.t.root
    }

    pub open spec fn inv(&self, p: Pages) -> bool {
        built(p, self.t.root, self.m@, self.foot@, self.parts())
    }

    pub open spec fn view(&self) -> KvMap {
        self.m@
    }

    proof fn lemma_len(&self, p: Pages)
        requires
            self.inv(p),
        ensures
            self.t@.len() == self@.len(),
            self.t@.dom() == self@.dom(),
    {
        assert forall|k: Bytes| self.t@.dom().contains(k) <==> self@.dom().contains(k) by {
            assert(self@.contains_key(k) ==> self.t@.contains_key(k));
            assert(self.t@.contains_key(k) ==> self@.contains_key(k));
        }
        assert(self.t@.dom() =~= self@.dom());
    }

    /// An empty map on a fresh page.
    pub fn create<S: PageStore>(store: &mut S) -> (r: Result<BigTree, S::Err>)
        requires
            old(store).wf(),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).reads() == old(store).reads(),
            final(store).writes() <= old(store).writes() + 2,
            r matches Ok(t) ==> {
                &&& t.inv(final(store).pages())
                &&& t@ == KvMap::empty()
                &&& step(old(store).pages(), final(store).pages(), nothing(), inset(t.foot@))
            },
            r is Err ==> S::faulty(old(store).base()) || final(store).full(),
    {
        let t = BTree::create(store)?;
        let ghost cs: Map<Bytes, Seq<u64>> = Map::empty();
        let b = BigTree { t, m: Ghost(KvMap::empty()), foot: Ghost(t.foot@), cs: Ghost(cs) };
        Ok(b)
    }

    /// The handle to what `holds` at `root`, e.g. after recovery.
    pub fn open(root: u64, Ghost(p): Ghost<Pages>, Ghost(m): Ghost<KvMap>, Ghost(foot): Ghost<Set<u64>>) -> (b: BigTree)
        requires
            holds(p, root, m, foot),
        ensures
            b.inv(p),
            b.root() == root,
            b@ == m,
            b.foot@ == foot,
    {
        let ghost q = choose|q: Parts| #[trigger] built(p, root, m, foot, q);
        BigTree { t: BTree::open(root, Ghost(p), Ghost(q.tm), Ghost(q.tf)), m: Ghost(m), foot: Ghost(foot), cs: Ghost(q.cs) }
    }

    /// See `BTree::save`.
    pub fn save(&self) -> (b: BigTree)
        ensures
            b == *self,
    {
        BigTree { t: self.t.save(), m: Ghost(self.m@), foot: Ghost(self.foot@), cs: Ghost(self.cs@) }
    }

    /// `space::lemma_space` of this tree.
    pub proof fn lemma_space(&self, p: Pages, s: Seq<(Bytes, Bytes)>)
        requires
            self.inv(p),
            is_scan(s, self@, Seq::empty(), None),
        ensures
            crate::space::WORTH * self.foot@.len() <= crate::space::mass(s) + crate::space::WORTH,
    {
        crate::space::lemma_space(p, self.root(), self@, self.foot@, s);
    }

    pub fn get<S: PageStore>(&self, store: &mut S, key: &[u8]) -> (r: Result<Option<Vec<u8>>, S::Err>)
        requires
            old(store).wf(),
            self.inv(old(store).pages()),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).pages() == old(store).pages(),
            final(store).reads() <= old(store).reads() + lg(self@.len()) + 1 + pages_for(len_at(self@, key@)),
            final(store).writes() == old(store).writes(),
            r matches Ok(v) ==> hiv(v) == lookup(self@, key@),
            r is Err ==> S::faulty(old(store).base()),
    {
        proof {
            self.lemma_len(store.pages());
        }
        match self.t.get(store, key)? {
            None => {
                proof {
                    assert(!self.t@.contains_key(key@));
                    assert(!self@.contains_key(key@));
                }
                Ok(None)
            },
            Some(s) => {
                proof {
                    assert(self.t@.contains_key(key@));
                    assert(self@.contains_key(key@));
                }
                let v = load(store, &s, Ghost(self@[key@]), Ghost(self.cs@[key@]))?;
                Ok(Some(v))
            },
        }
    }

    /// The first entries of `[from, to)`, as `BTree::scan` finds them, but none after a long value: at most one is loaded.
    pub fn scan<S: PageStore>(&self, store: &mut S, from: &[u8], to: Option<&[u8]>) -> (r: Result<Batch, S::Err>)
        requires
            old(store).wf(),
            self.inv(old(store).pages()),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).pages() == old(store).pages(),
            final(store).writes() == old(store).writes(),
            r matches Ok(b) ==> {
                &&& is_scan(pairs_view(b.entries@), self@, from@, upto(b.next, opt_view(to)))
                &&& b.next matches Some(n) ==> {
                    &&& b.entries@.len() > 0
                    &&& lex_lt(from@, n@)
                    &&& opt_view(to) matches Some(t) ==> lex_lt(n@, t)
                }
                &&& final(store).reads() <= old(store).reads() + 2 * lg(self@.len()) + 2 + heavy(pairs_view(b.entries@))
            },
            r is Err ==> S::faulty(old(store).base()),
            r is Err ==> forall|c: nat| #[trigger] small(self@, c) ==> final(store).reads() <= old(store).reads() + 2 * lg(self@.len()) + 2 + self@.len()
                * c,
    {
        let ghost p = store.pages();
        let ghost r0 = store.reads();
        proof {
            self.lemma_len(p);
        }
        proof {
            assert forall|c: nat| #[trigger] small(self@, c) implies self@.len() * c >= 0 by {
                assert(self@.len() * c >= 0) by (nonlinear_arith);
            }
        }
        let b = self.t.scan(store, from, to)?;
        let n = b.entries.len();
        let ghost s = pairs_view(b.entries@);
        let ghost hi = upto(b.next, opt_view(to));
        let mut out: Vec<(Vec<u8>, Vec<u8>)> = Vec::with_capacity(n);
        let mut i: usize = 0;
        proof {
            assert(pairs_view(out@) =~= Seq::empty());
            lemma_batch_len(s, self.t@, from@, hi);
        }
        let mut long = false;
        while i < n && !long
            invariant
                i <= n == b.entries@.len(),
                long ==> i > 0,
                s == pairs_view(b.entries@),
                is_scan(s, self.t@, from@, hi),
                n <= self@.len(),
                r0 == old(store).reads(),
                self.inv(p),
                store.wf(),
                store.base() == old(store).base(),
                store.pages() == p,
                p == old(store).pages(),
                store.writes() == old(store).writes(),
                store.reads() <= r0 + 2 * lg(self@.len()) + 2 + heavy(pairs_view(out@)),
                out@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] pairs_view(out@)[j]).0 == s[j].0 && self@.contains_pair(s[j].0, pairs_view(out@)[j].1),
            decreases n - i,
        {
            let e = &b.entries[i];
            let ghost k = e.0@;
            proof {
                assert(s[i as int] == (e.0@, e.1@));
                assert(self.t@.contains_pair(s[i as int].0, s[i as int].1));
                assert(self@.contains_key(k));
                lemma_heavy_err(pairs_view(out@), k, self@, self@.len());
            }
            long = matches!(held(&e.1), Some(Held::Chain(..)));
            let v = load(store, &e.1, Ghost(self@[k]), Ghost(self.cs@[k]))?;
            let ghost o = pairs_view(out@);
            out.push((copy(e.0.as_slice()), v));
            i += 1;
            proof {
                let o2 = pairs_view(out@);
                assert(o2 =~= o.push((k, self@[k])));
                assert(o2.drop_last() =~= o);
            }
        }
        if i < n {
            let next = copy(b.entries[i].0.as_slice());
            proof {
                assert(next@ == s[i as int].0 && next@ == pairs_view(b.entries@)[i as int].0);
                lemma_scan_start(s, self.t@, from@, hi, i as int);
                if let (Some(m), Some(t)) = (b.next, opt_view(to)) {
                    lemma_lex_trans(next@, m@, t);
                }
                assert forall|k: Bytes| #[trigger] self@.contains_key(k) implies self.t@.contains_key(k) by {}
                lemma_scan_of(s.take(i as int), pairs_view(out@), self.t@, self@, from@, Some(next@));
            }
            return Ok(Batch { entries: out, next: Some(next) });
        }
        proof {
            assert forall|k: Bytes| #[trigger] self@.contains_key(k) implies self.t@.contains_key(k) by {}
            lemma_scan_of(s, pairs_view(out@), self.t@, self@, from@, hi);
        }
        Ok(Batch { entries: out, next: b.next })
    }

    /// A leaf of the tree begins at `k`.
    pub open spec fn edge(&self, p: Pages, k: Bytes) -> bool {
        leaf_at(p, self.t.root, self.t.m@, self.t.foot@, k)
    }

    /// The first entries of `[from, to)`, as `BTree::span` finds them, but `most` at most, and long values left out: so it reads
    /// no page for a value, and copies nothing else out of the leaf.
    pub fn outline<S: PageStore>(&self, store: &mut S, from: &[u8], to: Option<&[u8]>, most: usize) -> (r: Result<
        (Vec<(Vec<u8>, Slot)>, Option<Vec<u8>>),
        S::Err,
    >)
        requires
            old(store).wf(),
            self.inv(old(store).pages()),
            most > 0,
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).pages() == old(store).pages(),
            final(store).writes() == old(store).writes(),
            final(store).reads() <= old(store).reads() + 2 * lg(self@.len()) + 2,
            r matches Ok((rows, next)) ==> {
                &&& is_rows(rows@, self@, from@, ends(next, opt_view(to)))
                &&& goes_on(next, from@, opt_view(to))
                &&& next is Some ==> rows@.len() > 0
                &&& rows@.len() <= most
                &&& next is Some && rows@.len() < most ==> self.edge(old(store).pages(), next->0@) && (self.edge(
                    old(store).pages(),
                    from@,
                ) ==> heft(filled(rows@, self@)) >= FILL)
            },
            r is Err ==> S::faulty(old(store).base()),
    {
        let ghost p = store.pages();
        proof {
            self.lemma_len(p);
        }
        let b = self.t.span(store, from, to)?;
        let ghost s = b@;
        let ghost hi = upto(b.next, opt_view(to));
        let all = b.end - b.i;
        let n = if all <= most {
            all
        } else {
            most
        };
        let mut out: Vec<(Vec<u8>, Slot)> = Vec::with_capacity(n);
        let mut i: usize = 0;
        let mut at = b.at;
        while i < n
            invariant
                i <= n <= all,
                b.ok(),
                all == b.end - b.i,
                s == b@,
                is_scan(s, self.t@, from@, hi),
                self.inv(p),
                lies(b.node.c@, b.i + i, at as int),
                out@.len() == i,
                forall|j: int| 0 <= j < i ==> {
                    &&& (#[trigger] out@[j]).0@ == s[j].0
                    &&& self@.contains_key(s[j].0)
                    &&& out@[j].1.shows(self@[s[j].0])
                },
                heft(filled(out@, self@)) >= bulk(s.take(i as int)),
            decreases n - i,
        {
            let ghost o = out@;
            let ghost m = b.i + i;
            let (kl, vl) = b.node.lens(at, Ghost(m));
            let k = copy(b.node.key(at, kl, Ghost(m)));
            let e = b.node.val(at, kl, vl, Ghost(m));
            proof {
                assert(s[i as int] == (k@, e@));
                assert(self.t@.contains_pair(s[i as int].0, s[i as int].1));
                assert(self@.contains_key(k@));
                assert(entry(p, e@, self@[k@], self.cs@[k@]));
                lemma_entry_len(p, e@, self@[k@], self.cs@[k@]);
            }
            let v = if e[0] == 0 {
                let v = copy(vstd::slice::slice_subrange(e, 1, e.len()));
                assert(v@ =~= e@.skip(1));
                Slot::Here(v)
            } else {
                Slot::Long
            };
            let ghost kv = k@;
            out.push((k, v));
            proof {
                let (f, f2) = (filled(o, self@), filled(out@, self@));
                assert(f2 =~= f.push((kv, self@[kv])));
                assert(f2.drop_last() =~= f);
                let (t, t2) = (s.take(i as int), s.take(i + 1));
                assert(t2.drop_last() =~= t);
                assert(t2.last() == s[i as int]);
            }
            at = at + 4 + kl + vl;
            i += 1;
        }
        proof {
            assert forall|k: Bytes| #[trigger] self@.contains_key(k) implies self.t@.contains_key(k) by {}
        }
        if n < all {
            let (kl, _) = b.node.lens(at, Ghost(b.i + n));
            let next = copy(b.node.key(at, kl, Ghost(b.i + n)));
            proof {
                assert(next@ == s[n as int].0);
                lemma_scan_start(s, self.t@, from@, hi, n as int);
                if let (Some(m), Some(t)) = (b.next, opt_view(to)) {
                    lemma_lex_trans(next@, m@, t);
                }
                lemma_scan_of(s.take(n as int), filled(out@, self@), self.t@, self@, from@, Some(next@));
            }
            return Ok((out, Some(next)));
        }
        proof {
            assert(s.take(n as int) =~= s);
            lemma_scan_of(s, filled(out@, self@), self.t@, self@, from@, hi);
        }
        Ok((out, b.next))
    }

    /// Sets `key` to `val`, or removes it, and gives back what it held.
    fn modify<S: PageStore>(&mut self, store: &mut S, key: &[u8], val: Option<&Vec<u8>>) -> (r: Result<Option<Vec<u8>>, S::Err>)
        requires
            old(store).wf(),
            old(self).inv(old(store).pages()),
            val matches Some(v) ==> fits(key@, v@),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).reads() <= old(store).reads() + 2 * lg(old(self)@.len()) + 2 + pages_for(len_at(old(self)@, key@)),
            final(store).writes() <= old(store).writes() + 5 * lg(old(self)@.len()) + 6 + pages_for(len_at(old(self)@, key@)) + 2 * (
            if val is Some { pages_for(val->0@.len()) } else { 0 }),
            r matches Ok(was) ==> {
                &&& hiv(was) == lookup(old(self)@, key@)
                &&& final(self).inv(final(store).pages())
                &&& final(self)@ == match val {
                    Some(v) => old(self)@.insert(key@, v@),
                    None => old(self)@.remove(key@),
                }
                &&& final(self).root() == old(self).root()
                &&& step(old(store).pages(), final(store).pages(), inset(old(self).foot@), inset(final(self).foot@))
            },
            r is Err ==> *final(self) == *old(self) && kept(old(store).pages(), final(store).pages(), inset(old(self).foot@)),
            r is Err ==> S::faulty(old(store).base()) || final(store).full(),
    {
        let ghost o = *self;
        let ghost p0 = store.pages();
        proof {
            self.lemma_len(p0);
            lemma_built_owned(p0, o.t.root, o.m@, o.foot@, o.parts());
        }
        let ghost mut new: Option<(Bytes, Bytes, Seq<u64>)> = None;
        let s = match val {
            Some(v) => {
                let (s, ids) = match pack(store, key.len(), v) {
                    Ok(x) => x,
                    Err(e) => {
                        assert(kept(p0, store.pages(), inset(o.foot@))) by {
                            assert forall|x: u64| #[trigger] p0.contains_key(x) implies same(p0, store.pages(), x) by {
                                assert(!nothing()(x));
                            }
                        }
                        return Err(e);
                    },
                };
                proof {
                    new = Some((v@, s@, ids@));
                }
                Some(s)
            },
            None => {
                assert(step(p0, p0, nothing(), among(Seq::empty())));
                None
            },
        };
        let ghost p1 = store.pages();
        let mut t = self.t.save();
        proof {
            assert forall|x: u64| #[trigger] o.t.foot@.contains(x) implies same(p0, p1, x) by {
                assert(o.foot@.contains(x));
                assert(!nothing()(x));
            }
            crate::btree::lemma_frame(p0, p1, o.t.root, o.t.m@, o.t.foot@);
        }
        let was = match s {
            Some(s) => t.put(store, key, s),
            None => match t.delete(store, key) {
                Ok(x) => Ok(x),
                Err(e) => Err(Error::Store(e)),
            },
        };
        let ghost p2 = store.pages();
        let ghost c = Change { root: o.t.root, k: key@, m: o.m@, foot: o.foot@, q: o.parts(), val: new, tf: t.foot@, p0, p1, p2, p3: p2 };
        proof {
            assert(step(p0, p1, nothing(), among(c.new_ids())));
        }
        let was = match was {
            Ok(x) => x,
            Err(Error::Store(e)) => {
                proof {
                    lemma_kept2(c);
                }
                return Err(e);
            },
            Err(Error::TooBig) => {
                assert(false);
                return Ok(None);
            },
        };
        let was = if let Some(b) = was {
            let ghost ids = o.cs@[key@];
            proof {
                assert(o.t@.contains_key(key@));
                assert(o@.contains_key(key@));
                lemma_old_there(c);
            }
            let f = release(store, &b, Ghost(o@[key@]), Ghost(ids));
            proof {
                lemma_kept3(c, store.pages());
            }
            Some(f?)
        } else {
            proof {
                assert(!o@.contains_key(key@));
                assert(step(p2, p2, among(Seq::empty()), nothing()));
            }
            None
        };
        proof {
            let c = Change { p3: store.pages(), ..c };
            assert(c.ok());
            lemma_change_built(c);
            lemma_change_step(c);
        }
        self.t = t;
        self.m = Ghost(c.m2());
        self.foot = Ghost(c.foot2());
        self.cs = Ghost(c.cs2());
        Ok(was)
    }

    /// Sets `key` to `val`. Gives back what `key` held.
    pub fn put<S: PageStore>(&mut self, store: &mut S, key: &[u8], val: &Vec<u8>) -> (r: Result<Option<Vec<u8>>, Error<S::Err>>)
        requires
            old(store).wf(),
            old(self).inv(old(store).pages()),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).reads() <= old(store).reads() + 2 * lg(old(self)@.len()) + 2 + pages_for(len_at(old(self)@, key@)),
            final(store).writes() <= old(store).writes() + 5 * lg(old(self)@.len()) + 6 + pages_for(len_at(old(self)@, key@)) + 2 * pages_for(
                val@.len(),
            ),
            r matches Ok(was) ==> {
                &&& hiv(was) == lookup(old(self)@, key@)
                &&& final(self).inv(final(store).pages())
                &&& final(self)@ == old(self)@.insert(key@, val@)
                &&& final(self).root() == old(self).root()
                &&& step(old(store).pages(), final(store).pages(), inset(old(self).foot@), inset(final(self).foot@))
            },
            r is Err ==> *final(self) == *old(self) && kept(old(store).pages(), final(store).pages(), inset(old(self).foot@)),
            r matches Err(Error::TooBig) ==> !fits(key@, val@) && *final(store) == *old(store),
            !fits(key@, val@) ==> r matches Err(Error::TooBig),
            r matches Err(Error::Store(_)) ==> S::faulty(old(store).base()) || final(store).full(),
    {
        if key.len() > MAX_KEY || val.len() > MAX_VALUE {
            return Err(Error::TooBig);
        }
        match self.modify(store, key, Some(val)) {
            Ok(v) => Ok(v),
            Err(e) => Err(Error::Store(e)),
        }
    }

    /// Removes `key`, and gives back what it held.
    pub fn delete<S: PageStore>(&mut self, store: &mut S, key: &[u8]) -> (r: Result<Option<Vec<u8>>, S::Err>)
        requires
            old(store).wf(),
            old(self).inv(old(store).pages()),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).reads() <= old(store).reads() + 2 * lg(old(self)@.len()) + 2 + pages_for(len_at(old(self)@, key@)),
            final(store).writes() <= old(store).writes() + 5 * lg(old(self)@.len()) + 6 + pages_for(len_at(old(self)@, key@)),
            r matches Ok(was) ==> {
                &&& hiv(was) == lookup(old(self)@, key@)
                &&& final(self).inv(final(store).pages())
                &&& final(self)@ == old(self)@.remove(key@)
                &&& final(self).root() == old(self).root()
                &&& step(old(store).pages(), final(store).pages(), inset(old(self).foot@), inset(final(self).foot@))
            },
            r is Err ==> *final(self) == *old(self) && kept(old(store).pages(), final(store).pages(), inset(old(self).foot@)),
            r is Err ==> S::faulty(old(store).base()) || final(store).full(),
    {
        self.modify(store, key, None)
    }
}

/// Pages of others are untouched when the tree's change fails.
proof fn lemma_kept2(c: Change)
    requires
        built(c.p0, c.root, c.m, c.foot, c.q),
        step(c.p0, c.p1, nothing(), among(c.new_ids())),
        kept(c.p1, c.p2, inset(c.q.tf)),
    ensures
        kept(c.p0, c.p2, inset(c.foot)),
{
    assert forall|x: u64| #[trigger] c.p0.contains_key(x) && !inset(c.foot)(x) implies same(c.p0, c.p2, x) by {
        assert(!nothing()(x) && same(c.p0, c.p1, x));
        assert(!c.foot.contains(x));
        assert(!inset(c.q.tf)(x));
    }
}

/// The same when freeing the old value fails.
proof fn lemma_kept3(c: Change, p3: Pages)
    requires
        built(c.p0, c.root, c.m, c.foot, c.q),
        step(c.p0, c.p1, nothing(), among(c.new_ids())),
        kept(c.p1, c.p2, inset(c.q.tf)),
        kept(c.p2, p3, among(c.old_ids())),
    ensures
        kept(c.p0, p3, inset(c.foot)),
{
    lemma_kept2(c);
    assert forall|x: u64| #[trigger] c.p0.contains_key(x) && !inset(c.foot)(x) implies same(c.p0, p3, x) by {
        assert(same(c.p0, c.p2, x));
        assert(!c.foot.contains(x));
        if c.old_ids().contains(x) {
            assert(c.m.contains_key(c.k) && c.q.cs[c.k].contains(x));
            assert(chained(c.m, c.q.cs, x));
        }
        assert(!among(c.old_ids())(x));
    }
}

/// The old value is still there when the tree has changed.
proof fn lemma_old_there(c: Change)
    requires
        built(c.p0, c.root, c.m, c.foot, c.q),
        step(c.p0, c.p1, nothing(), among(c.new_ids())),
        step(c.p1, c.p2, inset(c.q.tf), inset(c.tf)),
        c.m.contains_key(c.k),
    ensures
        entry(c.p2, c.q.tm[c.k], c.m[c.k], c.q.cs[c.k]),
{
    let ids = c.q.cs[c.k];
    lemma_entry_owned(c.p0, c.q.tm[c.k], c.m[c.k], ids);
    assert forall|x: u64| #[trigger] ids.contains(x) implies same(c.p0, c.p2, x) by {
        assert(!nothing()(x) && same(c.p0, c.p1, x));
        assert(!inset(c.q.tf)(x) && same(c.p1, c.p2, x));
    }
    lemma_entry_frame(c.p0, c.p2, c.q.tm[c.k], c.m[c.k], ids);
}

// --- the check ---

/// A map that is there, on pages `a` offers, over the tree `(tm, tf)`; for the proof that it is found.
ghost struct There {
    m: KvMap,
    foot: Set<u64>,
    q: Parts,
}

spec fn is_there(w: There, p: Pages, a: Seq<bool>, root: u64, tm: KvMap, tf: Set<u64>) -> bool {
    &&& built(p, root, w.m, w.foot, w.q)
    &&& w.q.tm == tm
    &&& w.q.tf == tf
    &&& forall|x: u64| #[trigger] w.foot.contains(x) ==> yes(a, x)
}

/// The entries `m` were checked; `b` is what `a` offered less their pages and the tree's.
spec fn sofar(p: Pages, a: Seq<bool>, b: Seq<bool>, tm: KvMap, tf: Set<u64>, m: KvMap, cs: Map<Bytes, Seq<u64>>) -> bool {
    &&& owns(p, tf, tm, m, cs)
    &&& taken(a, b, |x: u64| tf.contains(x) || chained(m, cs, x))
}

spec fn agrees(w: There, m: KvMap, cs: Map<Bytes, Seq<u64>>) -> bool {
    forall|k: Bytes| #[trigger] m.contains_key(k) ==> cs[k] == w.q.cs[k]
}

proof fn lemma_sofar(p: Pages, a: Seq<bool>, b: Seq<bool>, c: Seq<bool>, tm: KvMap, tf: Set<u64>, m: KvMap, cs: Map<Bytes, Seq<u64>>, k: Bytes, v: Bytes, ids: Seq<u64>)
    requires
        sofar(p, a, b, tm, tf, m, cs),
        !m.contains_key(k),
        tm.contains_key(k),
        entry(p, tm[k], v, ids),
        taken(b, c, among(ids)),
    ensures
        sofar(p, a, c, tm, tf, m.insert(k, v), cs.insert(k, ids)),
{
    let own = |x: u64| tf.contains(x) || chained(m, cs, x);
    let (m2, cs2) = (m.insert(k, v), cs.insert(k, ids));
    let own2 = |x: u64| tf.contains(x) || chained(m2, cs2, x);
    assert forall|x: u64| #[trigger] ids.contains(x) implies !tf.contains(x) && !chained(m, cs, x) by {
        assert(among(ids)(x));
        assert(yes(b, x));
        assert(!own(x));
    }
    lemma_owns_insert(p, tf, tm, m, cs, k, v, ids);
    assert forall|x: u64| own2(x) implies #[trigger] yes(a, x) by {
        if ids.contains(x) {
            assert(among(ids)(x));
            assert(yes(b, x));
        } else {
            assert(own(x));
        }
    }
    assert forall|x: u64| #[trigger] yes(c, x) <==> yes(a, x) && !own2(x) by {
        assert(yes(c, x) <==> yes(b, x) && !among(ids)(x));
        assert(yes(b, x) <==> yes(a, x) && !own(x));
    }
}

/// The pages of an entry that is there were not taken by others.
proof fn lemma_there_left(w: There, p: Pages, a: Seq<bool>, b: Seq<bool>, root: u64, tm: KvMap, tf: Set<u64>, m: KvMap, cs: Map<Bytes, Seq<u64>>, k: Bytes)
    requires
        is_there(w, p, a, root, tm, tf),
        sofar(p, a, b, tm, tf, m, cs),
        agrees(w, m, cs),
        tm.contains_key(k),
        !m.contains_key(k),
    ensures
        entry(p, tm[k], w.m[k], w.q.cs[k]),
        forall|x: u64| #[trigger] w.q.cs[k].contains(x) ==> yes(b, x),
{
    let own = |x: u64| tf.contains(x) || chained(m, cs, x);
    assert(w.m.contains_key(k));
    assert forall|x: u64| #[trigger] w.q.cs[k].contains(x) implies yes(b, x) by {
        assert(chained(w.m, w.q.cs, x));
        assert(w.foot.contains(x));
        if chained(m, cs, x) {
            let j = choose|j: Bytes| m.contains_key(j) && #[trigger] cs[j].contains(x);
            assert(tm.contains_key(j) && w.m.contains_key(j));
            assert(w.q.cs[j].contains(x));
        }
        assert(!own(x));
        assert(yes(a, x));
    }
}

/// Checks the entry `k` of the tree, `s`: does it stand for a value?
fn check_entry<S: PageStore>(
    store: &mut S,
    s: &Vec<u8>,
    av: &mut Vec<bool>,
    Ghost(a): Ghost<Seq<bool>>,
    Ghost(root): Ghost<u64>,
    Ghost(tm): Ghost<KvMap>,
    Ghost(tf): Ghost<Set<u64>>,
    Ghost(m): Ghost<KvMap>,
    Ghost(cs): Ghost<Map<Bytes, Seq<u64>>>,
    Ghost(k): Ghost<Bytes>,
    Ghost(w): Ghost<There>,
) -> (r: Result<Option<(Ghost<Bytes>, Ghost<Seq<u64>>)>, S::Err>)
    requires
        old(store).wf(),
        sofar(old(store).pages(), a, old(av)@, tm, tf, m, cs),
        forall|x: u64| #[trigger] yes(a, x) ==> old(store).pages().contains_key(x),
        tm.contains_key(k),
        !m.contains_key(k),
        s@ == tm[k],
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).pages() == old(store).pages(),
        final(store).writes() == old(store).writes(),
        final(av)@.len() == old(av)@.len(),
        r matches Ok(Some((v, ids))) ==> sofar(old(store).pages(), a, final(av)@, tm, tf, m.insert(k, v@), cs.insert(k, ids@)),
        r is Ok && is_there(w, old(store).pages(), a, root, tm, tf) && agrees(w, m, cs) ==> {
            r->Ok_0 matches Some((v, ids)) && ids@ == w.q.cs[k]
        },
        r is Err ==> S::faulty(old(store).base()),
{
    let ghost p = store.pages();
    let ghost b0 = av@;
    let ghost th = is_there(w, p, a, root, tm, tf) && agrees(w, m, cs);
    proof {
        if th {
            lemma_there_left(w, p, a, b0, root, tm, tf, m, cs, k);
        }
        let own = |x: u64| tf.contains(x) || chained(m, cs, x);
        assert forall|x: u64| #[trigger] yes(b0, x) implies p.contains_key(x) by {
            assert(yes(a, x));
        }
    }
    let (v, ids) = match held(s) {
        None => {
            assert(!th) by {
                if th && s@[0] != 0 {
                    assert(s@ == stub(w.m[k].len(), w.q.cs[k][0]));
                }
            }
            return Ok(None);
        },
        Some(Held::Here) => {
            let ghost none: Seq<u64> = Seq::empty();
            assert forall|x: u64| #[trigger] yes(b0, x) <==> yes(b0, x) && !among(none)(x) by {}
            (Ghost(s@.skip(1)), Ghost(none))
        },
        Some(Held::Chain(at, len)) => {
            proof {
                if th {
                    lemma_stub(w.m[k].len(), w.q.cs[k][0], len as nat, at);
                }
            }
            match check_chain(store, at, len, av, Ghost(w.q.cs[k]), Ghost(w.m[k]))? {
                None => return Ok(None),
                Some((ids, v)) => (v, ids),
            }
        },
    };
    proof {
        assert(entry(p, tm[k], v@, ids@));
        lemma_sofar(p, a, b0, av@, tm, tf, m, cs, k, v@, ids@);
        if th {
            lemma_entry_unique(p, tm[k], v@, w.m[k], ids@, w.q.cs[k]);
        }
    }
    Ok(Some((v, ids)))
}

/// `k` is under `from`, or one of the first `i` keys of `s`.
spec fn seen(from: Bytes, s: Seq<(Bytes, Bytes)>, i: int, k: Bytes) -> bool {
    lex_lt(k, from) || exists|j: int| 0 <= j < i && (#[trigger] s[j]).0 == k
}

/// A batch done: everything under where the next one starts was seen.
proof fn lemma_seen(s: Seq<(Bytes, Bytes)>, tm: KvMap, from: Bytes, hi: Option<Bytes>, k: Bytes)
    requires
        is_scan(s, tm, from, hi),
        hi matches Some(h) ==> lex_lt(from, h),
        tm.contains_key(k),
    ensures
        seen(from, s, s.len() as int, k) <==> (hi matches Some(h) ==> lex_lt(k, h)),
{
    lemma_lex_total(k, from);
    if let Some(h) = hi {
        if lex_lt(k, from) {
            lemma_lex_trans(k, from, h);
        }
    }
    if seen(from, s, s.len() as int, k) && !lex_lt(k, from) {
        let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == k;
        assert(in_range(s[j].0, from, hi));
    }
    if (hi matches Some(h) ==> lex_lt(k, h)) && !lex_lt(k, from) {
        assert(in_range(k, from, hi));
    }
}

proof fn lemma_fewer(m: KvMap, tm: KvMap)
    requires
        forall|k: Bytes| #[trigger] m.contains_key(k) ==> tm.contains_key(k),
    ensures
        m.len() <= tm.len(),
{
    assert forall|k: Bytes| #[trigger] m.dom().contains(k) implies tm.dom().contains(k) by {
        assert(m.contains_key(k));
    }
    vstd::set_lib::lemma_len_subset(m.dom(), tm.dom());
}

/// `check::tree` for a map with long values: the map at `root`, if there is one on pages `av` offers. Its pages are taken out of
/// `av`. Reads each page of a value once, and holds one page of one in memory at a time.
pub fn check<S: PageStore>(store: &mut S, root: u64, av: &mut Vec<bool>) -> (r: Result<Option<BigTree>, S::Err>)
    requires
        old(store).wf(),
        forall|x: u64| #[trigger] yes(old(av)@, x) ==> old(store).pages().contains_key(x),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).pages() == old(store).pages(),
        final(store).writes() == old(store).writes(),
        final(av)@.len() == old(av)@.len(),
        r matches Ok(Some(t)) ==> {
            &&& t.root() == root
            &&& t.inv(old(store).pages())
            &&& taken(old(av)@, final(av)@, inset(t.foot@))
        },
        r matches Ok(None) ==> forall|m: KvMap, foot: Set<u64>| #[trigger]
            holds(old(store).pages(), root, m, foot) ==> exists|x: u64| #[trigger] foot.contains(x) && !yes(old(av)@, x),
        r is Err ==> S::faulty(old(store).base()),
{
    let ghost p = store.pages();
    let ghost a = av@;
    let len = av.len();
    assert(a.len() == len);
    let ghost on = |m: KvMap, foot: Set<u64>| holds(p, root, m, foot) && forall|x: u64| #[trigger] foot.contains(x) ==> yes(a, x);
    let ghost (wm, wf) = choose|m: KvMap, foot: Set<u64>| #[trigger] on(m, foot);
    let ghost w = There { m: wm, foot: wf, q: choose|q: Parts| #[trigger] built(p, root, wm, wf, q) };
    proof {
        assert forall|m: KvMap, foot: Set<u64>| #[trigger] holds(p, root, m, foot) && (forall|x: u64| #[trigger] foot.contains(x) ==> yes(a, x)) implies on(
            wm,
            wf,
        ) by {
            assert(on(m, foot));
        }
        if on(wm, wf) {
            assert(built(p, root, wm, wf, w.q));
            assert forall|x: u64| #[trigger] w.q.tf.contains(x) implies yes(a, x) by {
                assert(wf.contains(x));
            }
        }
    }
    let t = match tree(store, root, av)? {
        None => {
            assert(!on(wm, wf)) by {
                if on(wm, wf) {
                    assert(crate::btree::holds(p, root, w.q.tm, w.q.tf));
                }
            }
            return Ok(None);
        },
        Some(t) => t,
    };
    let ghost (tm, tf) = (t.m@, t.foot@);
    let ghost th = is_there(w, p, a, root, tm, tf);
    let ghost mut m: KvMap = KvMap::empty();
    let ghost mut cs: Map<Bytes, Seq<u64>> = Map::empty();
    let least: Vec<u8> = Vec::new();
    let mut next = Some(least);
    proof {
        if on(wm, wf) {
            crate::btree::lemma_unique(p, root, w.q.tm, w.q.tf, tm, tf);
        }
        let own = |x: u64| tf.contains(x) || chained(m, cs, x);
        assert forall|x: u64| #[trigger] yes(av@, x) <==> yes(a, x) && !own(x) by {
            assert(inset(tf)(x) == tf.contains(x));
        }
        assert forall|x: u64| own(x) implies #[trigger] yes(a, x) by {
            assert(inset(tf)(x));
        }
        lemma_fewer(m, tm);
    }
    while let Some(from) = next
        invariant
            store.wf(),
            store.base() == old(store).base(),
            store.pages() == p,
            p == old(store).pages(),
            store.writes() == old(store).writes(),
            av@.len() == a.len(),
            t.inv(p),
            t.root == root,
            tm == t.m@,
            tf == t.foot@,
            forall|x: u64| #[trigger] yes(a, x) ==> p.contains_key(x),
            on(wm, wf) ==> th,
            forall|m: KvMap, foot: Set<u64>| #[trigger] holds(p, root, m, foot) && (forall|x: u64| #[trigger] foot.contains(x) ==> yes(a, x)) ==> on(
                wm,
                wf,
            ),
            a == old(av)@,
            th == is_there(w, p, a, root, tm, tf),
            sofar(p, a, av@, tm, tf, m, cs),
            th ==> agrees(w, m, cs),
            forall|k: Bytes| #[trigger] m.contains_key(k) <==> tm.contains_key(k) && (next matches Some(n) ==> lex_lt(k, n@)),
            m.len() <= tm.len(),
        ensures
            sofar(p, a, av@, tm, tf, m, cs),
            forall|k: Bytes| #[trigger] m.contains_key(k) <==> tm.contains_key(k),
        decreases tm.len() - m.len() + if next is Some { 1int } else { 0 },
    {
        let b = t.scan(store, from.as_slice(), None)?;
        let n = b.entries.len();
        let ghost s = pairs_view(b.entries@);
        let ghost hi = upto(b.next, None);
        let ghost m0 = m;
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n == b.entries@.len(),
                s == pairs_view(b.entries@),
                is_scan(s, tm, from@, hi),
                store.wf(),
                store.base() == old(store).base(),
                store.pages() == p,
                p == old(store).pages(),
                store.writes() == old(store).writes(),
                av@.len() == a.len(),
                a == old(av)@,
                forall|x: u64| #[trigger] yes(a, x) ==> p.contains_key(x),
                on(wm, wf) ==> th,
                forall|m: KvMap, foot: Set<u64>| #[trigger] holds(p, root, m, foot) && (forall|x: u64| #[trigger] foot.contains(x) ==> yes(a, x))
                    ==> on(wm, wf),
                th == is_there(w, p, a, root, tm, tf),
                sofar(p, a, av@, tm, tf, m, cs),
                th ==> agrees(w, m, cs),
                forall|k: Bytes| #[trigger] m.contains_key(k) <==> tm.contains_key(k) && seen(from@, s, i as int, k),
                m.len() == m0.len() + i,
            decreases n - i,
        {
            let e = &b.entries[i];
            let ghost k = e.0@;
            proof {
                assert(s[i as int] == (e.0@, e.1@));
                assert(tm.contains_pair(s[i as int].0, s[i as int].1));
                assert(in_range(s[i as int].0, from@, hi));
                assert(!seen(from@, s, i as int, k)) by {
                    lemma_lex_irrefl(k);
                    if lex_lt(k, from@) {
                        lemma_lex_trans(k, from@, k);
                    }
                    if exists|j: int| 0 <= j < i && (#[trigger] s[j]).0 == k {
                        let j = choose|j: int| 0 <= j < i && (#[trigger] s[j]).0 == k;
                        assert(lex_lt(s[j].0, s[i as int].0));
                    }
                }
            }
            match check_entry(store, &e.1, av, Ghost(a), Ghost(root), Ghost(tm), Ghost(tf), Ghost(m), Ghost(cs), Ghost(k), Ghost(w))? {
                None => {
                    return Ok(None);
                },
                Some((v, ids)) => {
                    proof {
                        let m1 = m;
                        m = m.insert(k, v@);
                        cs = cs.insert(k, ids@);
                        assert forall|j: Bytes| #[trigger] m.contains_key(j) <==> tm.contains_key(j) && seen(from@, s, i + 1, j) by {
                            assert(m1.contains_key(j) <==> tm.contains_key(j) && seen(from@, s, i as int, j));
                            if j == k {
                                assert(s[i as int].0 == j);
                            }
                            if seen(from@, s, i + 1, j) && !lex_lt(j, from@) {
                                let q = choose|q: int| 0 <= q < i + 1 && (#[trigger] s[q]).0 == j;
                                assert(q < i || j == k);
                            }
                        }
                    }
                },
            }
            i += 1;
        }
        next = b.next;
        proof {
            assert forall|k: Bytes| #[trigger] m.contains_key(k) <==> tm.contains_key(k) && (next matches Some(n) ==> lex_lt(k, n@)) by {
                if tm.contains_key(k) {
                    lemma_seen(s, tm, from@, hi, k);
                }
            }
            lemma_fewer(m, tm);
        }
    }
    let ghost foot = below(a.len()).filter(|x: u64| tf.contains(x) || chained(m, cs, x));
    proof {
        let own = |x: u64| tf.contains(x) || chained(m, cs, x);
        assert forall|x: u64| #[trigger] foot.contains(x) <==> own(x) by {
            lemma_below(a.len(), x);
            if own(x) {
                assert(yes(a, x));
            }
        }
        assert forall|x: u64| inset(foot)(x) implies #[trigger] yes(a, x) by {
            assert(own(x));
        }
        assert forall|x: u64| #[trigger] yes(av@, x) <==> yes(a, x) && !inset(foot)(x) by {
            assert(own(x) == inset(foot)(x));
        }
    }
    Ok(Some(BigTree { t, m: Ghost(m), foot: Ghost(foot), cs: Ghost(cs) }))
}

} // verus!
