//! The tree as a mathematical object. A `Tree` is the ghost image of the pages; `wf` is the B+-tree invariant, `stored` ties
//! it to page contents, `has_kv` is what it means. A node's children are a "forest" (`fwf`): a list of trees with adjoining
//! key ranges. Every structural change (a split, a join, a new child list) replaces a window of a forest by another forest
//! over the same range, so one set of splice lemmas covers them all.
use crate::node::*;
#[allow(unused_imports)]
use crate::order::*;
#[allow(unused_imports)]
use dbspec::bytes::*;
use vstd::prelude::*;

verus! {

pub ghost struct Tree {
    pub id: u64,
    pub leaf: bool,
    pub cells: Seq<CellV>,
    pub kids: Seq<Tree>,
}

/// The end of cell `i`'s range in a node whose range ends at `hi`.
pub open spec fn end(c: Seq<CellV>, i: int, hi: Option<Bytes>) -> Option<Bytes> {
    if i + 1 < c.len() {
        Some(c[i + 1].k)
    } else {
        hi
    }
}

pub open spec fn cell_ok(leaf: bool, c: CellV) -> bool {
    &&& c.k.len() <= MAX_KEY
    &&& if leaf {
        csz(c) <= MAX_CELL
    } else {
        c.v.len() == 8
    }
}

/// The cells alone: sorted, in range, legal; an inner node's first key is the start of its range.
pub open spec fn cells_ok(leaf: bool, c: Seq<CellV>, lo: Bytes, hi: Option<Bytes>) -> bool {
    &&& sorted(c)
    &&& forall|i: int| 0 <= i < c.len() ==> in_range((#[trigger] c[i]).k, lo, hi)
    &&& forall|i: int| 0 <= i < c.len() ==> cell_ok(leaf, #[trigger] c[i])
    &&& !leaf ==> c.len() > 0 && c[0].k == lo
}

/// A tree of height `h` whose keys lie in `[lo, hi)`. `full`: at least `MIN_FILL` bytes used (every node but the root).
/// `lemma_wf` restates it as the sizes and `nwf`.
pub open spec fn wf(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool) -> bool
    decreases h,
{
    &&& size(t.cells) <= CAP
    &&& full ==> size(t.cells) >= MIN_FILL
    &&& t.leaf <==> h == 0
    &&& cells_ok(t.leaf, t.cells, lo, hi)
    &&& t.leaf ==> t.kids.len() == 0
    &&& h > 0 ==> {
        &&& t.kids.len() == t.cells.len()
        &&& forall|i: int|
            0 <= i < t.cells.len() ==> t.cells[i].v == ptr((#[trigger] t.kids[i]).id) && wf(
                t.kids[i],
                (h - 1) as nat,
                t.cells[i].k,
                end(t.cells, i, hi),
                true,
            )
    }
}

/// Child `i` belongs to cell `i`.
pub open spec fn kid_ok(c: Seq<CellV>, kids: Seq<Tree>, i: int, h: nat, hi: Option<Bytes>) -> bool {
    c[i].v == ptr(kids[i].id) && wf(kids[i], h, c[i].k, end(c, i, hi), true)
}

pub open spec fn fwf(c: Seq<CellV>, kids: Seq<Tree>, h: nat, lo: Bytes, hi: Option<Bytes>) -> bool {
    &&& cells_ok(false, c, lo, hi)
    &&& kids.len() == c.len()
    &&& forall|i: int| 0 <= i < c.len() ==> #[trigger] kid_ok(c, kids, i, h, hi)
}

/// A node's contents, its size aside.
pub open spec fn nwf(leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, h: nat, lo: Bytes, hi: Option<Bytes>) -> bool {
    &&& leaf <==> h == 0
    &&& cells_ok(leaf, c, lo, hi)
    &&& leaf ==> kids.len() == 0
    &&& h > 0 ==> fwf(c, kids, (h - 1) as nat, lo, hi)
}

pub proof fn lemma_wf(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool)
    ensures
        wf(t, h, lo, hi, full) <==> size(t.cells) <= CAP && (full ==> size(t.cells) >= MIN_FILL) && nwf(
            t.leaf,
            t.cells,
            t.kids,
            h,
            lo,
            hi,
        ),
{
    if h > 0 {
        let g = (h - 1) as nat;
        if wf(t, h, lo, hi, full) {
            assert forall|i: int| 0 <= i < t.cells.len() implies #[trigger] kid_ok(t.cells, t.kids, i, g, hi) by {
                assert(t.cells[i].v == ptr(t.kids[i].id));
            }
        }
        if nwf(t.leaf, t.cells, t.kids, h, lo, hi) {
            assert forall|i: int| 0 <= i < t.cells.len() implies t.cells[i].v == ptr((#[trigger] t.kids[i]).id) && wf(
                t.kids[i],
                g,
                t.cells[i].k,
                end(t.cells, i, hi),
                true,
            ) by {
                assert(kid_ok(t.cells, t.kids, i, g, hi));
            }
        }
    }
}

pub open spec fn has_cell(c: Seq<CellV>, k: Bytes, v: Bytes) -> bool {
    exists|i: int| 0 <= i < c.len() && #[trigger] c[i] == (CellV { k, v })
}

/// The tree holds the entry (k, v).
pub open spec fn has_kv(t: Tree, k: Bytes, v: Bytes) -> bool
    decreases t,
{
    if t.leaf {
        has_cell(t.cells, k, v)
    } else {
        exists|i: int| 0 <= i < t.kids.len() && has_kv(#[trigger] t.kids[i], k, v)
    }
}

pub open spec fn fhas_kv(kids: Seq<Tree>, k: Bytes, v: Bytes) -> bool {
    exists|i: int| 0 <= i < kids.len() && has_kv(#[trigger] kids[i], k, v)
}

pub open spec fn nhas_kv(leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, k: Bytes, v: Bytes) -> bool {
    if leaf {
        has_cell(c, k, v)
    } else {
        fhas_kv(kids, k, v)
    }
}

/// Page `x` is one of the tree's.
pub open spec fn has(t: Tree, x: u64) -> bool
    decreases t,
{
    t.id == x || exists|i: int| 0 <= i < t.kids.len() && has(#[trigger] t.kids[i], x)
}

pub open spec fn fhas(kids: Seq<Tree>, x: u64) -> bool {
    exists|i: int| 0 <= i < kids.len() && has(#[trigger] kids[i], x)
}

pub type Pages = Map<u64, Seq<u8>>;

/// The pages hold the tree, each node on a page of its own.
pub open spec fn stored(t: Tree, p: Pages) -> bool
    decreases t, 0nat,
{
    &&& p.contains_key(t.id)
    &&& p[t.id] == enc(t.leaf, t.cells)
    &&& !fhas(t.kids, t.id)
    &&& disjoint(t.kids)
    &&& forall|i: int| 0 <= i < t.kids.len() ==> stored(#[trigger] t.kids[i], p)
}

pub open spec fn disjoint(kids: Seq<Tree>) -> bool {
    forall|i: int, j: int, x: u64| #![trigger has(kids[i], x), has(kids[j], x)]
        0 <= i < j < kids.len() ==> !(has(kids[i], x) && has(kids[j], x))
}

pub open spec fn fstored(kids: Seq<Tree>, p: Pages) -> bool {
    &&& disjoint(kids)
    &&& forall|i: int| 0 <= i < kids.len() ==> stored(#[trigger] kids[i], p)
}

pub open spec fn one(x: u64) -> spec_fn(u64) -> bool {
    |y: u64| y == x
}

pub open spec fn same(p0: Pages, p1: Pages, x: u64) -> bool {
    p0.contains_key(x) && p1.contains_key(x) && p1[x] == p0[x]
}

/// Pages outside `a` are as they were.
pub open spec fn kept(p0: Pages, p1: Pages, a: spec_fn(u64) -> bool) -> bool {
    forall|x: u64| #[trigger] p0.contains_key(x) && !a(x) ==> same(p0, p1, x)
}

/// From `p0` to `p1` the owner of the pages `a` came to own `b` instead: other pages are as they were, a page new to `b` was
/// free, and no page leaked.
pub open spec fn step(p0: Pages, p1: Pages, a: spec_fn(u64) -> bool, b: spec_fn(u64) -> bool) -> bool {
    &&& kept(p0, p1, a)
    &&& forall|x: u64| #[trigger] b(x) ==> p1.contains_key(x) && (a(x) || !p0.contains_key(x))
    &&& forall|x: u64| #[trigger] p1.contains_key(x) ==> b(x) || (p0.contains_key(x) && !a(x))
}

pub open spec fn of(t: Tree) -> spec_fn(u64) -> bool {
    |x: u64| has(t, x)
}

pub open spec fn fof(kids: Seq<Tree>) -> spec_fn(u64) -> bool {
    |x: u64| fhas(kids, x)
}

/// `s` with `i..j` replaced by `g`.
pub open spec fn splice<A>(s: Seq<A>, i: int, j: int, g: Seq<A>) -> Seq<A> {
    s.take(i) + g + s.skip(j)
}

// Pages.

pub proof fn lemma_owned(t: Tree, p: Pages, x: u64)
    requires
        stored(t, p),
        has(t, x),
    ensures
        p.contains_key(x),
    decreases t,
{
    if t.id != x {
        let i = choose|i: int| 0 <= i < t.kids.len() && has(#[trigger] t.kids[i], x);
        assert(stored(t.kids[i], p));
        lemma_owned(t.kids[i], p, x);
    }
}

/// A tree whose pages did not change is still stored.
pub proof fn lemma_stored_frame(t: Tree, p0: Pages, p1: Pages)
    requires
        stored(t, p0),
        forall|x: u64| #[trigger] has(t, x) ==> same(p0, p1, x),
    ensures
        stored(t, p1),
    decreases t,
{
    assert(has(t, t.id));
    assert forall|i: int| 0 <= i < t.kids.len() implies stored(#[trigger] t.kids[i], p1) by {
        assert(stored(t.kids[i], p0));
        assert forall|x: u64| #[trigger] has(t.kids[i], x) implies same(p0, p1, x) by {
            assert(has(t, x));
        }
        lemma_stored_frame(t.kids[i], p0, p1);
    }
}

pub proof fn lemma_step_trans(
    p0: Pages,
    p1: Pages,
    p2: Pages,
    a: spec_fn(u64) -> bool,
    b: spec_fn(u64) -> bool,
    c: spec_fn(u64) -> bool,
)
    requires
        step(p0, p1, a, b),
        step(p1, p2, b, c),
    ensures
        step(p0, p2, a, c),
{
    assert forall|x: u64| #[trigger] p0.contains_key(x) && !a(x) implies same(p0, p2, x) by {
        assert(same(p0, p1, x));
        assert(!b(x));
        assert(same(p1, p2, x));
    }
    assert forall|x: u64| #[trigger] c(x) implies p2.contains_key(x) && (a(x) || !p0.contains_key(x)) by {
        if p0.contains_key(x) && !a(x) {
            assert(same(p0, p1, x));
            assert(b(x));
        }
    }
    assert forall|x: u64| #[trigger] p2.contains_key(x) implies c(x) || (p0.contains_key(x) && !a(x)) by {
        if !c(x) {
            assert(p1.contains_key(x) && !b(x));
        }
    }
}

/// Members of a spliced list come from the list outside the window, or from the new part.
pub proof fn lemma_splice_index<A>(s: Seq<A>, i: int, j: int, g: Seq<A>)
    requires
        0 <= i <= j <= s.len(),
    ensures
        splice(s, i, j, g).len() == s.len() - (j - i) + g.len(),
        forall|m: int| 0 <= m < i ==> #[trigger] splice(s, i, j, g)[m] == s[m],
        forall|m: int| i <= m < i + g.len() ==> #[trigger] splice(s, i, j, g)[m] == g[m - i],
        forall|m: int| i + g.len() <= m < splice(s, i, j, g).len() ==> #[trigger] splice(s, i, j, g)[m] == s[m - g.len() + j - i],
{
}

/// Where a member of the old list outside the window went.
pub open spec fn moved(m: int, i: int, j: int, n: int) -> int {
    if m < i {
        m
    } else {
        m + n - (j - i)
    }
}

/// The children `i..j` were replaced by `g` (their pages went through `step`): the new list is stored, the rest untouched.
pub proof fn lemma_splice_stored(kids: Seq<Tree>, i: int, j: int, g: Seq<Tree>, p0: Pages, p1: Pages)
    requires
        0 <= i <= j <= kids.len(),
        fstored(kids, p0),
        fstored(g, p1),
        step(p0, p1, fof(kids.subrange(i, j)), fof(g)),
    ensures
        fstored(splice(kids, i, j, g), p1),
        step(p0, p1, fof(kids), fof(splice(kids, i, j, g))),
{
    let w = kids.subrange(i, j);
    let s = splice(kids, i, j, g);
    let n = g.len() as int;
    let (aw, bg) = (fof(w), fof(g));
    lemma_splice_index(kids, i, j, g);
    // a kid outside the window owns only kept pages
    assert forall|m: int, x: u64| 0 <= m < kids.len() && !(i <= m < j) && #[trigger] has(kids[m], x) implies same(p0, p1, x)
        && !bg(x) by {
        assert(stored(kids[m], p0));
        lemma_owned(kids[m], p0, x);
        if aw(x) {
            let q = choose|q: int| 0 <= q < w.len() && has(#[trigger] w[q], x);
            assert(has(kids[q + i], x));
            assert(false);
        }
    }
    assert forall|m: int| 0 <= m < s.len() implies stored(#[trigger] s[m], p1) by {
        if i <= m < i + n {
            assert(stored(g[m - i], p1));
        } else {
            let q = if m < i { m } else { m - n + j - i };
            assert(s[m] == kids[q]);
            assert(stored(kids[q], p0));
            lemma_stored_frame(kids[q], p0, p1);
        }
    }
    assert forall|a: int, b: int, x: u64| #![trigger has(s[a], x), has(s[b], x)] 0 <= a < b < s.len() implies !(has(s[a], x)
        && has(s[b], x)) by {
        if has(s[a], x) && has(s[b], x) {
            let ia = i <= a < i + n;
            let ib = i <= b < i + n;
            let qa = if a < i { a } else { a - n + j - i };
            let qb = if b < i { b } else { b - n + j - i };
            if ia && ib {
                assert(has(g[a - i], x) && has(g[b - i], x));
            } else if ia {
                assert(has(g[a - i], x));
                assert(has(kids[qb], x));
                assert(bg(x));
            } else if ib {
                assert(has(g[b - i], x));
                assert(has(kids[qa], x));
                assert(bg(x));
            } else {
                assert(has(kids[qa], x) && has(kids[qb], x));
            }
        }
    }
    let (ak, bs) = (fof(kids), fof(s));
    assert forall|x: u64| #[trigger] p0.contains_key(x) && !ak(x) implies same(p0, p1, x) by {
        if aw(x) {
            let q = choose|q: int| 0 <= q < w.len() && has(#[trigger] w[q], x);
            assert(has(kids[q + i], x));
        }
    }
    assert forall|x: u64| #[trigger] bs(x) implies p1.contains_key(x) && (ak(x) || !p0.contains_key(x)) by {
        let m = choose|m: int| 0 <= m < s.len() && has(#[trigger] s[m], x);
        if i <= m < i + n {
            assert(has(g[m - i], x));
            assert(bg(x));
            if aw(x) {
                let q = choose|q: int| 0 <= q < w.len() && has(#[trigger] w[q], x);
                assert(has(kids[q + i], x));
            }
        } else {
            let q = if m < i { m } else { m - n + j - i };
            assert(has(kids[q], x));
        }
    }
    assert forall|x: u64| #[trigger] p1.contains_key(x) implies bs(x) || (p0.contains_key(x) && !ak(x)) by {
        if bg(x) {
            let q = choose|q: int| 0 <= q < g.len() && has(#[trigger] g[q], x);
            assert(has(s[q + i], x));
        } else if ak(x) {
            let m = choose|m: int| 0 <= m < kids.len() && has(#[trigger] kids[m], x);
            if i <= m < j {
                assert(has(w[m - i], x));
                assert(aw(x));
            } else {
                assert(has(s[moved(m, i, j, n)], x));
            }
        }
    }
}

// Meaning.

pub proof fn lemma_splice_kv(kids: Seq<Tree>, i: int, j: int, g: Seq<Tree>, k: Bytes, v: Bytes)
    requires
        0 <= i <= j <= kids.len(),
    ensures
        fhas_kv(splice(kids, i, j, g), k, v) <==> fhas_kv(g, k, v) || exists|m: int|
            0 <= m < kids.len() && !(i <= m < j) && has_kv(#[trigger] kids[m], k, v),
{
    let s = splice(kids, i, j, g);
    let n = g.len() as int;
    lemma_splice_index(kids, i, j, g);
    if fhas_kv(s, k, v) {
        let m = choose|m: int| 0 <= m < s.len() && has_kv(#[trigger] s[m], k, v);
        if i <= m < i + n {
            assert(has_kv(g[m - i], k, v));
        } else {
            let q = if m < i { m } else { m - n + j - i };
            assert(has_kv(kids[q], k, v));
        }
    }
    if fhas_kv(g, k, v) {
        let q = choose|q: int| 0 <= q < g.len() && has_kv(#[trigger] g[q], k, v);
        assert(has_kv(s[q + i], k, v));
    }
    if exists|m: int| 0 <= m < kids.len() && !(i <= m < j) && has_kv(#[trigger] kids[m], k, v) {
        let m = choose|m: int| 0 <= m < kids.len() && !(i <= m < j) && has_kv(#[trigger] kids[m], k, v);
        assert(has_kv(s[moved(m, i, j, n)], k, v));
    }
}

/// Entries lie in the node's range.
pub proof fn lemma_kv_range(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool, k: Bytes, v: Bytes)
    requires
        wf(t, h, lo, hi, full),
        has_kv(t, k, v),
    ensures
        in_range(k, lo, hi),
    decreases h,
{
    broadcast use order;

    lemma_wf(t, h, lo, hi, full);
    if h > 0 {
        let i = choose|i: int| 0 <= i < t.kids.len() && has_kv(#[trigger] t.kids[i], k, v);
        assert(kid_ok(t.cells, t.kids, i, (h - 1) as nat, hi));
        lemma_kv_range(t.kids[i], (h - 1) as nat, t.cells[i].k, end(t.cells, i, hi), true, k, v);
        assert(in_range(t.cells[i].k, lo, hi));
        if i + 1 < t.cells.len() {
            assert(in_range(t.cells[i + 1].k, lo, hi));
        }
    }
}

/// A key of child `i`'s range is in no other child.
pub proof fn lemma_kid_only(c: Seq<CellV>, kids: Seq<Tree>, h: nat, lo: Bytes, hi: Option<Bytes>, i: int, m: int, k: Bytes, v: Bytes)
    requires
        fwf(c, kids, h, lo, hi),
        0 <= i < c.len(),
        0 <= m < c.len(),
        in_range(k, c[i].k, end(c, i, hi)),
        has_kv(kids[m], k, v),
    ensures
        m == i,
{
    broadcast use order;

    assert(kid_ok(c, kids, m, h, hi));
    lemma_kv_range(kids[m], h, c[m].k, end(c, m, hi), true, k, v);
    if m < i {
        assert(m + 1 == i || lex_lt(c[m + 1].k, c[i].k));
    } else if i < m {
        assert(i + 1 == m || lex_lt(c[i + 1].k, c[m].k));
    }
}

/// An entry's key has one value.
pub proof fn lemma_kv_unique(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool, k: Bytes, v: Bytes, w: Bytes)
    requires
        wf(t, h, lo, hi, full),
        has_kv(t, k, v),
        has_kv(t, k, w),
    ensures
        v == w,
    decreases h,
{
    broadcast use order;

    lemma_wf(t, h, lo, hi, full);
    if h == 0 {
        let i = choose|i: int| 0 <= i < t.cells.len() && #[trigger] t.cells[i] == (CellV { k, v });
        let j = choose|j: int| 0 <= j < t.cells.len() && #[trigger] t.cells[j] == (CellV { k, v: w });
        if i < j {
            assert(lex_lt(t.cells[i].k, t.cells[j].k));
        } else if j < i {
            assert(lex_lt(t.cells[j].k, t.cells[i].k));
        }
    } else {
        let g = (h - 1) as nat;
        let i = choose|i: int| 0 <= i < t.kids.len() && has_kv(#[trigger] t.kids[i], k, v);
        let j = choose|j: int| 0 <= j < t.kids.len() && has_kv(#[trigger] t.kids[j], k, w);
        assert(kid_ok(t.cells, t.kids, i, g, hi));
        lemma_kv_range(t.kids[i], g, t.cells[i].k, end(t.cells, i, hi), true, k, v);
        lemma_kid_only(t.cells, t.kids, g, lo, hi, i, j, k, w);
        lemma_kv_unique(t.kids[i], g, t.cells[i].k, end(t.cells, i, hi), true, k, v, w);
    }
}

// Shape.

/// Cells `i..j` replaced by cells `g` over the same range.
pub proof fn lemma_splice_cells(c: Seq<CellV>, i: int, j: int, g: Seq<CellV>, lo: Bytes, hi: Option<Bytes>)
    requires
        0 <= i < j <= c.len(),
        cells_ok(false, c, lo, hi),
        cells_ok(false, g, c[i].k, end(c, j - 1, hi)),
    ensures
        cells_ok(false, splice(c, i, j, g), lo, hi),
{
    broadcast use order;

    let s = splice(c, i, j, g);
    let n = g.len() as int;
    lemma_splice_index(c, i, j, g);
    assert(in_range(c[i].k, lo, hi));
    assert(j < c.len() ==> in_range(c[j].k, lo, hi));
    assert forall|m: int| 0 <= m < s.len() implies in_range((#[trigger] s[m]).k, lo, hi) && cell_ok(false, s[m]) by {
        if i <= m < i + n {
            assert(in_range(g[m - i].k, c[i].k, end(c, j - 1, hi)));
            assert(cell_ok(false, g[m - i]));
        } else {
            let q = if m < i { m } else { m - n + j - i };
            assert(in_range(c[q].k, lo, hi) && cell_ok(false, c[q]));
        }
    }
    assert forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a < b < s.len() implies lex_lt(s[a].k, s[b].k) by {
        let ia = i <= a < i + n;
        let ib = i <= b < i + n;
        let qa = if a < i { a } else { a - n + j - i };
        let qb = if b < i { b } else { b - n + j - i };
        if ia && ib {
            assert(lex_lt(g[a - i].k, g[b - i].k));
        } else if ia {
            assert(in_range(g[a - i].k, c[i].k, end(c, j - 1, hi)));
            assert(qb >= j);
            assert(qb == j || lex_lt(c[j].k, c[qb].k));
        } else if ib {
            assert(in_range(g[b - i].k, c[i].k, end(c, j - 1, hi)));
            assert(lex_lt(c[qa].k, c[i].k));
        } else {
            assert(lex_lt(c[qa].k, c[qb].k));
        }
    }
    if i > 0 {
        assert(s[0] == c[0]);
    } else {
        assert(s[0] == g[0]);
    }
}

pub proof fn lemma_splice_fwf(
    c: Seq<CellV>,
    kids: Seq<Tree>,
    i: int,
    j: int,
    gc: Seq<CellV>,
    g: Seq<Tree>,
    h: nat,
    lo: Bytes,
    hi: Option<Bytes>,
)
    requires
        0 <= i < j <= c.len(),
        fwf(c, kids, h, lo, hi),
        fwf(gc, g, h, c[i].k, end(c, j - 1, hi)),
    ensures
        fwf(splice(c, i, j, gc), splice(kids, i, j, g), h, lo, hi),
{
    let s = splice(c, i, j, gc);
    let sk = splice(kids, i, j, g);
    let n = g.len() as int;
    lemma_splice_cells(c, i, j, gc, lo, hi);
    lemma_splice_index(c, i, j, gc);
    lemma_splice_index(kids, i, j, g);
    assert forall|m: int| 0 <= m < s.len() implies #[trigger] kid_ok(s, sk, m, h, hi) by {
        if i <= m < i + n {
            assert(kid_ok(gc, g, m - i, h, end(c, j - 1, hi)));
            assert(end(s, m, hi) == end(gc, m - i, end(c, j - 1, hi)));
        } else {
            let q = if m < i { m } else { m - n + j - i };
            assert(kid_ok(c, kids, q, h, hi));
            assert(end(s, m, hi) == end(c, q, hi));
        }
    }
}

/// Two neighbours' contents joined.
pub proof fn lemma_join(
    leaf: bool,
    a: Seq<CellV>,
    ak: Seq<Tree>,
    b: Seq<CellV>,
    bk: Seq<Tree>,
    h: nat,
    lo: Bytes,
    mid: Bytes,
    hi: Option<Bytes>,
)
    requires
        nwf(leaf, a, ak, h, lo, Some(mid)),
        nwf(leaf, b, bk, h, mid, hi),
        lex_lt(lo, mid),
        hi matches Some(x) ==> lex_lt(mid, x),
    ensures
        nwf(leaf, a + b, ak + bk, h, lo, hi),
{
    broadcast use order;

    let c = a + b;
    let k = ak + bk;
    let n = a.len() as int;
    assert forall|i: int| 0 <= i < c.len() implies in_range((#[trigger] c[i]).k, lo, hi) && cell_ok(leaf, c[i]) by {
        if i < n {
            assert(in_range(a[i].k, lo, Some(mid)) && cell_ok(leaf, a[i]));
        } else {
            assert(in_range(b[i - n].k, mid, hi) && cell_ok(leaf, b[i - n]));
        }
    }
    assert forall|i: int, j: int| #![trigger c[i], c[j]] 0 <= i < j < c.len() implies lex_lt(c[i].k, c[j].k) by {
        if j < n {
            assert(lex_lt(a[i].k, a[j].k));
        } else if i >= n {
            assert(lex_lt(b[i - n].k, b[j - n].k));
        } else {
            assert(in_range(a[i].k, lo, Some(mid)));
            assert(in_range(b[j - n].k, mid, hi));
        }
    }
    if h > 0 {
        let g = (h - 1) as nat;
        assert(c[0] == a[0]);
        assert forall|i: int| 0 <= i < c.len() implies #[trigger] kid_ok(c, k, i, g, hi) by {
            if i < n {
                assert(kid_ok(a, ak, i, g, Some(mid)));
                assert(b[0].k == mid);
                assert(end(c, i, hi) == end(a, i, Some(mid)));
            } else {
                assert(kid_ok(b, bk, i - n, g, hi));
                assert(end(c, i, hi) == end(b, i - n, hi));
            }
        }
    }
}

/// A node's contents cut at cell `m`.
pub proof fn lemma_cut(leaf: bool, c: Seq<CellV>, kids: Seq<Tree>, h: nat, lo: Bytes, hi: Option<Bytes>, m: int)
    requires
        nwf(leaf, c, kids, h, lo, hi),
        0 < m < c.len(),
    ensures
        lex_lt(lo, c[m].k),
        hi matches Some(x) ==> lex_lt(c[m].k, x),
        c[m].k.len() <= MAX_KEY,
        nwf(leaf, c.take(m), if leaf { kids } else { kids.take(m) }, h, lo, Some(c[m].k)),
        nwf(leaf, c.skip(m), if leaf { kids } else { kids.skip(m) }, h, c[m].k, hi),
{
    broadcast use order;

    let (a, b) = (c.take(m), c.skip(m));
    let mid = c[m].k;
    assert(in_range(c[0].k, lo, hi));
    assert(lex_lt(c[0].k, c[m].k));
    assert(in_range(c[m].k, lo, hi) && cell_ok(leaf, c[m]));
    assert forall|i: int| 0 <= i < a.len() implies in_range((#[trigger] a[i]).k, lo, Some(mid)) && cell_ok(leaf, a[i]) by {
        assert(in_range(c[i].k, lo, hi) && cell_ok(leaf, c[i]));
        assert(lex_lt(c[i].k, c[m].k));
    }
    assert forall|i: int| 0 <= i < b.len() implies in_range((#[trigger] b[i]).k, mid, hi) && cell_ok(leaf, b[i]) by {
        assert(in_range(c[i + m].k, lo, hi) && cell_ok(leaf, c[i + m]));
        assert(i == 0 || lex_lt(c[m].k, c[i + m].k));
    }
    assert(sorted(a));
    assert(sorted(b)) by {
        assert forall|i: int, j: int| #![trigger b[i], b[j]] 0 <= i < j < b.len() implies lex_lt(b[i].k, b[j].k) by {
            assert(lex_lt(c[i + m].k, c[j + m].k));
        }
    }
    if h > 0 {
        let g = (h - 1) as nat;
        let (ak, bk) = (kids.take(m), kids.skip(m));
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] kid_ok(a, ak, i, g, Some(mid)) by {
            assert(kid_ok(c, kids, i, g, hi));
            assert(end(a, i, Some(mid)) == end(c, i, hi));
        }
        assert forall|i: int| 0 <= i < b.len() implies #[trigger] kid_ok(b, bk, i, g, hi) by {
            assert(kid_ok(c, kids, i + m, g, hi));
            assert(end(b, i, hi) == end(c, i + m, hi));
        }
    }
}

// Height.

/// A full tree of height `h` has at least `2^h` keys.
pub proof fn lemma_many(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>) -> (s: Set<Bytes>)
    requires
        wf(t, h, lo, hi, true),
    ensures
        s.len() >= vstd::arithmetic::power2::pow2(h),
        forall|k: Bytes| #[trigger] s.contains(k) ==> exists|v: Bytes| has_kv(t, k, v),
    decreases h, 1nat,
{
    lemma_wf(t, h, lo, hi, true);
    if h == 0 {
        assert(t.cells.len() > 0) by {
            assert(size(Seq::<CellV>::empty()) == 0);
        }
        let c = t.cells[0];
        let s = Set::<Bytes>::empty().insert(c.k);
        assert(t.cells[0] == (CellV { k: c.k, v: c.v }));
        assert(has_kv(t, c.k, c.v));
        vstd::arithmetic::power2::lemma2_to64();
        s
    } else {
        assert(t.cells.len() >= 2) by {
            if t.cells.len() == 1 {
                assert(cell_ok(false, t.cells[0]));
                assert(t.cells =~= seq![t.cells[0]]);
                lemma_size_one(t.cells[0]);
            }
        }
        lemma_many2(t, h, lo, hi)
    }
}

/// The same with two children in place of `full`.
pub proof fn lemma_many2(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>) -> (s: Set<Bytes>)
    requires
        h > 0,
        wf(t, h, lo, hi, false),
        t.cells.len() >= 2,
    ensures
        s.len() >= vstd::arithmetic::power2::pow2(h),
        forall|k: Bytes| #[trigger] s.contains(k) ==> exists|v: Bytes| has_kv(t, k, v),
    decreases h, 0nat,
{
    lemma_wf(t, h, lo, hi, false);
    let g = (h - 1) as nat;
    assert(kid_ok(t.cells, t.kids, 0, g, hi));
    assert(kid_ok(t.cells, t.kids, 1, g, hi));
    let a = lemma_many(t.kids[0], g, t.cells[0].k, end(t.cells, 0, hi));
    let b = lemma_many(t.kids[1], g, t.cells[1].k, end(t.cells, 1, hi));
    assert forall|k: Bytes| a.contains(k) implies !b.contains(k) by {
        if b.contains(k) {
            let v = choose|v: Bytes| has_kv(t.kids[0], k, v);
            let w = choose|w: Bytes| has_kv(t.kids[1], k, w);
            lemma_kv_range(t.kids[0], g, t.cells[0].k, end(t.cells, 0, hi), true, k, v);
            lemma_kid_only(t.cells, t.kids, g, lo, hi, 0, 1, k, w);
        }
    }
    vstd::set_lib::lemma_set_disjoint_lens(a, b);
    vstd::arithmetic::power2::lemma_pow2_unfold(h);
    let s = a + b;
    assert forall|k: Bytes| #[trigger] s.contains(k) implies exists|v: Bytes| has_kv(t, k, v) by {
        let i = if a.contains(k) { 0int } else { 1int };
        let v = choose|v: Bytes| has_kv(t.kids[i], k, v);
        assert(has_kv(t, k, v));
    }
    s
}

} // verus!
