//! How many pages a map takes: at most one for each `WORTH` bytes of its entries, and one. So a page given back is given back for good, and a store
//! that says it is full has that much in it.
use crate::big::*;
use crate::btree::{bulk, cut, lemma_bulk_cut, rooted};
use crate::chain::*;
use crate::node::*;
use crate::order::*;
use crate::tree::*;
use dbspec::bytes::*;
use vstd::prelude::*;

verus! {

/// A page more takes at least so many bytes more, headers included. The worst are values just too long for a leaf, each with a page of its own.
pub const WORTH: usize = 490;

/// Bytes of the entries `s`, with 5 more for each.
pub open spec fn mass(s: Seq<(Bytes, Bytes)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        mass(s.drop_last()) + 5 + s.last().0.len() + s.last().1.len()
    }
}

// --- the tree alone ---

/// The entries of a tree, leaf by leaf.
spec fn flat(t: Tree) -> Seq<(Bytes, Bytes)>
    decreases t, 0nat,
{
    if t.leaf {
        cut(t.cells, 0, t.cells.len() as int)
    } else {
        flat_to(t.kids, t.kids.len())
    }
}

/// Those of the first `n` children.
spec fn flat_to(kids: Seq<Tree>, n: nat) -> Seq<(Bytes, Bytes)>
    decreases kids, n,
{
    if n == 0 || n > kids.len() {
        Seq::empty()
    } else {
        flat_to(kids, (n - 1) as nat) + flat(kids[n - 1])
    }
}

/// The pages of a tree, node by node.
spec fn ids(t: Tree) -> Seq<u64>
    decreases t, 0nat,
{
    ids_to(t.kids, t.kids.len()).push(t.id)
}

spec fn ids_to(kids: Seq<Tree>, n: nat) -> Seq<u64>
    decreases kids, n,
{
    if n == 0 || n > kids.len() {
        Seq::empty()
    } else {
        ids_to(kids, (n - 1) as nat) + ids(kids[n - 1])
    }
}

/// `s` lists what `has` says, in order, in `[lo, hi)`.
spec fn lists(s: Seq<(Bytes, Bytes)>, has: spec_fn(Bytes, Bytes) -> bool, lo: Bytes, hi: Option<Bytes>) -> bool {
    &&& forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() ==> lex_lt(s[i].0, s[j].0)
    &&& forall|i: int| 0 <= i < s.len() ==> in_range((#[trigger] s[i]).0, lo, hi) && has(s[i].0, s[i].1)
    &&& forall|k: Bytes, v: Bytes| #[trigger] has(k, v) ==> s.contains((k, v))
}

spec fn has_to(kids: Seq<Tree>, n: nat) -> spec_fn(Bytes, Bytes) -> bool {
    |k: Bytes, v: Bytes| exists|i: int| 0 <= i < n && i < kids.len() && has_kv(#[trigger] kids[i], k, v)
}

proof fn lemma_bulk_add(a: Seq<(Bytes, Bytes)>, b: Seq<(Bytes, Bytes)>)
    ensures
        bulk(a + b) == bulk(a) + bulk(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_bulk_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

proof fn lemma_kids(c: Seq<CellV>, kids: Seq<Tree>, h: nat, lo: Bytes, hi: Option<Bytes>, n: nat)
    requires
        fwf(c, kids, h, lo, hi),
        n <= kids.len(),
    ensures
        n > 0 ==> lists(flat_to(kids, n), has_to(kids, n), lo, end(c, n - 1, hi)),
        n == 0 ==> flat_to(kids, n).len() == 0,
        511 * (ids_to(kids, n).len() + n) <= bulk(flat_to(kids, n)),
        forall|i: int, x: u64| 0 <= i < n && #[trigger] has(kids[i], x) ==> ids_to(kids, n).contains(x),
    decreases kids, n,
{
    broadcast use order;

    if n > 0 {
        let m = (n - 1) as nat;
        let t = kids[m as int];
        let (a, b) = (flat_to(kids, m), flat(t));
        assert(kid_ok(c, kids, m as int, h, hi));
        lemma_kids(c, kids, h, lo, hi, m);
        lemma_tree(t, h, c[m as int].k, end(c, m as int, hi), true);
        lemma_bulk_add(a, b);
        let (p, q) = (ids_to(kids, m), ids(t));
        assert forall|i: int, x: u64| 0 <= i < n && #[trigger] has(kids[i], x) implies (p + q).contains(x) by {
            if i < m {
                let j = choose|j: int| 0 <= j < p.len() && p[j] == x;
                assert((p + q)[j] == x);
            } else {
                let j = choose|j: int| 0 <= j < q.len() && q[j] == x;
                assert((p + q)[p.len() + j] == x);
            }
        }
        let s = a + b;
        let e = end(c, m as int, hi);
        assert(in_range(c[m as int].k, lo, hi));
        assert forall|i: int| 0 <= i < s.len() implies in_range((#[trigger] s[i]).0, lo, e) && has_to(kids, n)(s[i].0, s[i].1) by {
            if i < a.len() {
                assert(s[i] == a[i]);
                assert(in_range(a[i].0, lo, Some(c[m as int].k)));
                let g = choose|g: int| 0 <= g < m && g < kids.len() && has_kv(#[trigger] kids[g], a[i].0, a[i].1);
                assert(has_kv(kids[g], s[i].0, s[i].1));
                if m + 1 < c.len() {
                    assert(lex_lt(c[m as int].k, c[(m + 1) as int].k));
                }
            } else {
                assert(s[i] == b[i - a.len()]);
                assert(in_range(b[i - a.len()].0, c[m as int].k, e));
                assert(has_kv(kids[m as int], s[i].0, s[i].1));
            }
        }
        assert forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() implies lex_lt(s[i].0, s[j].0) by {
            if i < a.len() && j >= a.len() {
                assert(in_range(a[i].0, lo, Some(c[m as int].k)));
                assert(in_range(b[j - a.len()].0, c[m as int].k, e));
            }
        }
        assert forall|k: Bytes, v: Bytes| #[trigger] has_to(kids, n)(k, v) implies s.contains((k, v)) by {
            let g = choose|g: int| 0 <= g < n && g < kids.len() && has_kv(#[trigger] kids[g], k, v);
            if g < m {
                assert(has_to(kids, m)(k, v));
                let j = choose|j: int| 0 <= j < a.len() && a[j] == (k, v);
                assert(s[j] == (k, v));
            } else {
                assert((|k: Bytes, v: Bytes| has_kv(t, k, v))(k, v));
                let j = choose|j: int| 0 <= j < b.len() && b[j] == (k, v);
                assert(s[a.len() + j] == (k, v));
            }
        }
    }
}

proof fn lemma_tree(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool)
    requires
        wf(t, h, lo, hi, full),
    ensures
        lists(flat(t), |k: Bytes, v: Bytes| has_kv(t, k, v), lo, hi),
        full || !t.leaf && t.cells.len() >= 2 ==> 511 * (ids(t).len() + 1) <= bulk(flat(t)),
        t.leaf ==> ids(t).len() == 1,
        forall|x: u64| #[trigger] has(t, x) ==> ids(t).contains(x),
    decreases t, 0nat,
{
    lemma_wf(t, h, lo, hi, full);
    let (c, s) = (t.cells, flat(t));
    let y = |k: Bytes, v: Bytes| has_kv(t, k, v);
    let r = ids_to(t.kids, t.kids.len());
    if t.leaf {
        lemma_bulk_cut(c, 0, c.len() as int);
        assert(c.take(c.len() as int) =~= c);
        assert(c.take(0) =~= Seq::empty());
        assert forall|i: int| 0 <= i < s.len() implies in_range((#[trigger] s[i]).0, lo, hi) && y(s[i].0, s[i].1) by {
            assert(c[i] == (CellV { k: s[i].0, v: s[i].1 }));
        }
        assert forall|k: Bytes, v: Bytes| #[trigger] y(k, v) implies s.contains((k, v)) by {
            let i = choose|i: int| 0 <= i < c.len() && #[trigger] c[i] == (CellV { k, v });
            assert(s[i] == (k, v));
        }
        assert(r.len() == 0);
    } else {
        let n = t.kids.len();
        lemma_kids(c, t.kids, (h - 1) as nat, lo, hi, n);
        assert forall|k: Bytes, v: Bytes| #[trigger] y(k, v) == has_to(t.kids, n)(k, v) by {}
        assert forall|i: int| 0 <= i < s.len() implies in_range((#[trigger] s[i]).0, lo, hi) && y(s[i].0, s[i].1) by {
            assert(has_to(t.kids, n)(s[i].0, s[i].1));
        }
        assert forall|k: Bytes, v: Bytes| #[trigger] y(k, v) implies s.contains((k, v)) by {
            assert(has_to(t.kids, n)(k, v));
        }
        if full && c.len() == 1 {
            assert(cell_ok(false, c[0]));
            assert(c =~= seq![c[0]]);
            lemma_size_one(c[0]);
        }
    }
    assert forall|x: u64| #[trigger] has(t, x) implies ids(t).contains(x) by {
        if x == t.id {
            assert(ids(t)[r.len() as int] == x);
        } else {
            let i = choose|i: int| 0 <= i < t.kids.len() && has(#[trigger] t.kids[i], x);
            assert(!t.leaf);
            assert(r.contains(x));
            let j = choose|j: int| 0 <= j < r.len() && r[j] == x;
            assert(ids(t)[j] == x);
        }
    }
}

/// There is one list of a map's entries.
proof fn lemma_one_scan(a: Seq<(Bytes, Bytes)>, b: Seq<(Bytes, Bytes)>, m: KvMap)
    requires
        is_scan(a, m, Seq::empty(), None),
        is_scan(b, m, Seq::empty(), None),
    ensures
        a == b,
{
    lemma_scan_in(a, b, m);
    lemma_scan_in(b, a, m);
    assert(a =~= b) by {
        if a.len() == b.len() {
            lemma_scan_at(a, b, m, a.len() as int);
        }
    }
}

/// `b` has as many entries.
proof fn lemma_scan_in(a: Seq<(Bytes, Bytes)>, b: Seq<(Bytes, Bytes)>, m: KvMap)
    requires
        is_scan(a, m, Seq::empty(), None),
        is_scan(b, m, Seq::empty(), None),
    ensures
        a.len() <= b.len(),
{
    broadcast use order;

    let (x, y) = (a.map_values(|e: (Bytes, Bytes)| e.0), b.map_values(|e: (Bytes, Bytes)| e.0));
    assert(x.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < x.len() && 0 <= j < x.len() && i != j implies x[i] != x[j] by {
            if i < j {
                assert(lex_lt(a[i].0, a[j].0));
            } else {
                assert(lex_lt(a[j].0, a[i].0));
            }
        }
    }
    x.unique_seq_to_set();
    y.lemma_cardinality_of_set();
    assert forall|k: Bytes| x.to_set().contains(k) implies y.to_set().contains(k) by {
        let i = choose|i: int| 0 <= i < x.len() && x[i] == k;
        assert(m.contains_pair(a[i].0, a[i].1));
        assert(in_range(a[i].0, Seq::empty(), None));
        let j = choose|j: int| 0 <= j < b.len() && (#[trigger] b[j]).0 == k;
        assert(y[j] == k);
    }
    vstd::set_lib::lemma_len_subset(x.to_set(), y.to_set());
}

proof fn lemma_scan_at(a: Seq<(Bytes, Bytes)>, b: Seq<(Bytes, Bytes)>, m: KvMap, n: int)
    requires
        is_scan(a, m, Seq::empty(), None),
        is_scan(b, m, Seq::empty(), None),
        a.len() == b.len(),
        0 <= n <= a.len(),
    ensures
        forall|i: int| 0 <= i < n ==> a[i] == b[i],
    decreases n,
{
    broadcast use order;

    if n > 0 {
        let p = n - 1;
        lemma_scan_at(a, b, m, p);
        assert(m.contains_pair(a[p].0, a[p].1) && in_range(a[p].0, Seq::empty(), None));
        assert(m.contains_pair(b[p].0, b[p].1) && in_range(b[p].0, Seq::empty(), None));
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).0 == a[p].0;
        let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]).0 == b[p].0;
        if i < p {
            assert(a[i] == b[i]);
            assert(lex_lt(a[i].0, a[p].0));
        }
        if j < p {
            assert(a[j] == b[j]);
            assert(lex_lt(b[j].0, b[p].0));
        }
        if i > p && j > p {
            assert(lex_lt(b[p].0, b[i].0));
            assert(lex_lt(a[p].0, a[j].0));
        }
    }
}

/// The pages of the tree, by what is in its leaves.
proof fn lemma_foot(p: Pages, root: u64, m: KvMap, foot: Set<u64>, s: Seq<(Bytes, Bytes)>)
    requires
        crate::btree::holds(p, root, m, foot),
        is_scan(s, m, Seq::empty(), None),
    ensures
        511 * foot.len() <= bulk(s) + 511,
{
    let (t, h) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, p, root, m, foot);
    lemma_tree(t, h, Seq::empty(), None, false);
    let f = flat(t);
    let y = |k: Bytes, v: Bytes| has_kv(t, k, v);
    assert(is_scan(f, m, Seq::empty(), None)) by {
        assert forall|i: int| 0 <= i < f.len() implies m.contains_pair((#[trigger] f[i]).0, f[i].1) by {
            assert(y(f[i].0, f[i].1));
            assert(has_kv(t, f[i].0, f[i].1));
        }
        assert forall|k: Bytes| #[trigger] m.contains_key(k) && in_range(k, Seq::empty(), None) implies exists|i: int|
            0 <= i < f.len() && (#[trigger] f[i]).0 == k by {
            assert(m.contains_pair(k, m[k]));
            assert(has_kv(t, k, m[k]));
            assert(y(k, m[k]));
            let i = choose|i: int| 0 <= i < f.len() && f[i] == (k, m[k]);
            assert(f[i].0 == k);
        }
    }
    lemma_one_scan(f, s, m);
    let l = ids(t);
    assert forall|x: u64| foot.contains(x) implies l.to_set().contains(x) by {
        assert(has(t, x));
    }
    l.lemma_cardinality_of_set();
    vstd::set_lib::lemma_len_subset(foot, l.to_set());
}

} // verus!
