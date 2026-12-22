//! The pages say which tree they hold: one page number and one set of pages leave no choice of the entries. Recovery reads
//! the map out of the pages by `choose`, and `lemma_unique` makes that choice the right one.
use crate::btree::*;
use crate::node::*;
use crate::store::PAGE;
use crate::tree::*;
use dbspec::bytes::*;
use vstd::prelude::*;

verus! {

/// Two pages' cells agree one further cell.
proof fn lemma_same_cell(l: bool, a: Seq<CellV>, b: Seq<CellV>, i: int)
    requires
        size(a) <= CAP,
        size(b) <= CAP,
        enc(l, a) == enc(l, b),
        0 <= i < a.len(),
        i < b.len(),
        a.take(i) == b.take(i),
    ensures
        a[i] == b[i],
{
    lemma_enc_cell_at(l, a, i);
    lemma_enc_cell_at(l, b, i);
    lemma_p256();
    lemma_le_inj(a[i].k.len(), b[i].k.len(), 2);
    lemma_le_inj(a[i].v.len(), b[i].v.len(), 2);
}

proof fn lemma_same_cells(l: bool, a: Seq<CellV>, b: Seq<CellV>, i: int)
    requires
        size(a) <= CAP,
        size(b) <= CAP,
        enc(l, a) == enc(l, b),
        0 <= i <= a.len(),
        i <= b.len(),
    ensures
        a.take(i) == b.take(i),
    decreases i,
{
    if i > 0 {
        lemma_same_cells(l, a, b, i - 1);
        lemma_same_cell(l, a, b, i - 1);
        assert(a.take(i) =~= a.take(i - 1).push(a[i - 1]));
        assert(b.take(i) =~= b.take(i - 1).push(b[i - 1]));
    } else {
        assert(a.take(i) =~= b.take(i));
    }
}

/// A page holds one node.
pub proof fn lemma_enc_inj(l: bool, a: Seq<CellV>, m: bool, b: Seq<CellV>)
    requires
        size(a) <= CAP,
        size(b) <= CAP,
        enc(l, a) == enc(m, b),
    ensures
        l == m,
        a == b,
{
    lemma_enc(l, a);
    lemma_enc(m, b);
    lemma_p256();
    lemma_size_len(a);
    lemma_size_len(b);
    lemma_le_inj(a.len(), b.len(), 2);
    lemma_same_cells(l, a, b, a.len() as int);
    assert(a.take(a.len() as int) =~= a);
    assert(b.take(b.len() as int) =~= b);
}

/// One root, one tree.
proof fn lemma_same_tree(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, f: bool, u: Tree, g: nat, lp: Bytes, hp: Option<Bytes>, e: bool, p: Pages)
    requires
        t.id == u.id,
        stored(t, p),
        stored(u, p),
        wf(t, h, lo, hi, f),
        wf(u, g, lp, hp, e),
    ensures
        t == u,
    decreases h,
{
    lemma_enc_inj(t.leaf, t.cells, u.leaf, u.cells);
    if h > 0 {
        assert(t.kids.len() == u.kids.len());
        assert forall|i: int| 0 <= i < t.kids.len() implies t.kids[i] == u.kids[i] by {
            let (a, b) = (t.kids[i], u.kids[i]);
            assert(t.cells[i].v == ptr(a.id) && u.cells[i].v == ptr(b.id));
            lemma_p256();
            lemma_le_inj(a.id as nat, b.id as nat, 8);
            lemma_same_tree(a, (h - 1) as nat, t.cells[i].k, end(t.cells, i, hi), true, b, (g - 1) as nat, u.cells[i].k, end(u.cells, i, hp), true, p);
        }
    }
    assert(t.kids =~= u.kids);
}

/// The entries and the pages of the tree at `root` are a function of the pages.
pub proof fn lemma_unique(p: Pages, root: u64, m: KvMap, foot: Set<u64>, n: KvMap, goot: Set<u64>)
    requires
        holds(p, root, m, foot),
        holds(p, root, n, goot),
    ensures
        m == n,
        foot == goot,
{
    let (t, h) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, p, root, m, foot);
    let (u, g) = choose|u: Tree, g: nat| #[trigger] rooted(u, g, p, root, n, goot);
    lemma_same_tree(t, h, Seq::empty(), None, false, u, g, Seq::empty(), None, false, p);
    assert forall|x: u64| foot.contains(x) <==> goot.contains(x) by {
        assert(has(t, x) <==> foot.contains(x));
        assert(has(u, x) <==> goot.contains(x));
    }
    assert(foot =~= goot);
    assert forall|k: Bytes, v: Bytes| m.contains_pair(k, v) <==> n.contains_pair(k, v) by {
        assert(has_kv(t, k, v) <==> m.contains_pair(k, v));
        assert(has_kv(u, k, v) <==> n.contains_pair(k, v));
    }
    assert forall|k: Bytes| m.contains_key(k) <==> n.contains_key(k) by {
        assert(m.contains_pair(k, m[k]) <==> n.contains_pair(k, m[k]));
        assert(m.contains_pair(k, n[k]) <==> n.contains_pair(k, n[k]));
    }
    assert forall|k: Bytes| m.contains_key(k) implies m[k] == n[k] by {
        assert(m.contains_pair(k, m[k]));
    }
    assert(m =~= n);
}

/// The tree reads its own pages only.
pub proof fn lemma_holds_frame(p: Pages, q: Pages, root: u64, m: KvMap, foot: Set<u64>)
    requires
        holds(p, root, m, foot),
        forall|x: u64| #[trigger] foot.contains(x) ==> same(p, q, x),
    ensures
        holds(q, root, m, foot),
{
    let (t, h) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, p, root, m, foot);
    assert forall|x: u64| #[trigger] has(t, x) implies same(p, q, x) by {
        assert(foot.contains(x));
    }
    lemma_stored_frame(t, p, q);
    assert(rooted(t, h, q, root, m, foot));
}

} // verus!
