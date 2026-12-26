//! Is there a tree at a root? For pages that may hold anything: what is accepted is a tree, and a tree is accepted. Each page
//! is read at most once, so the check ends on pages that point in circles.
use crate::btree::*;
use crate::node::*;
use crate::order::*;
use crate::store::*;
use crate::tree::*;
use dbspec::bytes::*;
#[allow(unused_imports)]
use dbspec::seams::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// `av` says yes to `x`.
pub open spec fn yes(av: Seq<bool>, x: u64) -> bool {
    x < av.len() && av[x as int]
}

/// How many times `av` says yes.
pub open spec fn count(av: Seq<bool>) -> nat
    decreases av.len(),
{
    if av.len() == 0 {
        0
    } else {
        count(av.drop_last()) + if av.last() { 1nat } else { 0 }
    }
}

pub proof fn lemma_count(av: Seq<bool>, i: int)
    requires
        0 <= i < av.len(),
        av[i],
    ensures
        count(av) == count(av.update(i, false)) + 1,
    decreases av.len(),
{
    let b = av.update(i, false);
    if i < av.len() - 1 {
        lemma_count(av.drop_last(), i);
        assert(b.drop_last() =~= av.drop_last().update(i, false));
    } else {
        assert(b.drop_last() =~= av.drop_last());
    }
}

/// The first yes in `av`.
pub fn first(av: &Vec<bool>) -> (r: Option<u64>)
    ensures
        r matches Some(x) ==> yes(av@, x),
        r is None ==> forall|x: u64| !#[trigger] yes(av@, x),
{
    let mut i: usize = 0;
    while i < av.len()
        invariant
            i <= av@.len(),
            forall|j: int| 0 <= j < i ==> !av@[j],
        decreases av@.len() - i,
    {
        if av[i] {
            return Some(i as u64);
        }
        i += 1;
    }
    None
}

/// The ids below `n`.
pub open spec fn below(n: nat) -> Set<u64> {
    Seq::new(n, |i: int| i as u64).to_set()
}

pub proof fn lemma_below(n: nat, x: u64)
    requires
        n <= u64::MAX,
    ensures
        below(n).contains(x) <==> x < n,
        below(n).len() <= n,
{
    let s = Seq::new(n, |i: int| i as u64);
    s.lemma_cardinality_of_set();
    if x < n {
        assert(s[x as int] == x);
    }
}

// --- what is found ---

/// A tree no deeper than this has room for its nodes among 2^64 pages.
pub const DEPTH: u8 = 64;

/// The pages of `t` were free to take in `a`, and `b` is `a` without them.
pub open spec fn taken(a: Seq<bool>, b: Seq<bool>, own: spec_fn(u64) -> bool) -> bool {
    &&& a.len() == b.len()
    &&& forall|x: u64| own(x) ==> #[trigger] yes(a, x)
    &&& forall|x: u64| #[trigger] yes(b, x) <==> yes(a, x) && !own(x)
}

/// `t` is a tree at page `id`, on pages `a` offers.
spec fn is_at(t: Tree, h: nat, id: u64, lo: Bytes, hi: Option<Bytes>, full: bool, p: Pages, a: Seq<bool>) -> bool {
    &&& t.id == id
    &&& wf(t, h, lo, hi, full)
    &&& !t.leaf ==> t.cells.len() >= 2
    &&& stored(t, p)
    &&& forall|x: u64| #[trigger] has(t, x) ==> yes(a, x)
}

/// The first children of node `t`, checked.
spec fn part(id: u64, c: Seq<CellV>, kids: Seq<Tree>, h: nat, hi: Option<Bytes>, p: Pages, a: Seq<bool>, b: Seq<bool>) -> bool {
    &&& kids.len() <= c.len()
    &&& forall|i: int| 0 <= i < kids.len() ==> #[trigger] kid_ok(c, kids, i, h, hi)
    &&& fstored(kids, p)
    &&& !fhas(kids, id)
    &&& yes(a, id)
    &&& taken(a, b, |x: u64| x == id || fhas(kids, x))
}

proof fn lemma_part(id: u64, c: Seq<CellV>, kids: Seq<Tree>, t: Tree, h: nat, hi: Option<Bytes>, p: Pages, a: Seq<bool>, b: Seq<bool>, d: Seq<bool>)
    requires
        part(id, c, kids, h, hi, p, a, b),
        kids.len() < c.len(),
        ({
            let i = kids.len() as int;
            &&& c[i].v == ptr(t.id)
            &&& is_at(t, h, t.id, c[i].k, end(c, i, hi), true, p, b)
        }),
        taken(b, d, of(t)),
    ensures
        part(id, c, kids.push(t), h, hi, p, a, d),
{
    let k2 = kids.push(t);
    let n = kids.len() as int;
    assert forall|i: int| 0 <= i < k2.len() implies #[trigger] kid_ok(c, k2, i, h, hi) && stored(k2[i], p) by {
        if i < n {
            assert(kid_ok(c, kids, i, h, hi));
            assert(k2[i] == kids[i]);
        }
    }
    assert forall|x: u64| #[trigger] fhas(k2, x) <==> fhas(kids, x) || has(t, x) by {
        if fhas(kids, x) {
            let i = choose|i: int| 0 <= i < kids.len() && has(#[trigger] kids[i], x);
            assert(has(k2[i], x));
        }
        if has(t, x) {
            assert(has(k2[n], x));
        }
        if fhas(k2, x) {
            let i = choose|i: int| 0 <= i < k2.len() && has(#[trigger] k2[i], x);
            if i < n {
                assert(has(kids[i], x));
            }
        }
    }
    let own = |x: u64| x == id || fhas(kids, x);
    let own2 = |x: u64| x == id || fhas(k2, x);
    assert forall|x: u64| has(t, x) implies !own(x) by {
        assert(yes(b, x));
    }
    assert(!yes(b, id)) by {
        assert(own(id));
    }
    assert(disjoint(k2)) by {
        assert forall|i: int, j: int, x: u64| #![trigger has(k2[i], x), has(k2[j], x)] 0 <= i < j < k2.len() implies !(has(
            k2[i],
            x,
        ) && has(k2[j], x)) by {
            if has(k2[i], x) && has(k2[j], x) {
                assert(has(kids[i], x));
                if j < n {
                    assert(has(kids[j], x));
                } else {
                    assert(own(x));
                }
            }
        }
    }
    assert forall|x: u64| own2(x) implies #[trigger] yes(a, x) by {
        if has(t, x) {
            assert(yes(b, x));
        } else {
            assert(own(x));
        }
    }
    assert forall|x: u64| #[trigger] yes(d, x) <==> yes(a, x) && !own2(x) by {
        assert(yes(d, x) <==> yes(b, x) && !of(t)(x));
    }
}

/// All children checked: the node is.
proof fn lemma_node(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool, p: Pages, a: Seq<bool>, b: Seq<bool>)
    requires
        h > 0,
        !t.leaf,
        size(t.cells) <= CAP,
        full ==> size(t.cells) >= MIN_FILL,
        cells_ok(false, t.cells, lo, hi),
        t.cells.len() >= 2,
        part(t.id, t.cells, t.kids, (h - 1) as nat, hi, p, a, b),
        t.kids.len() == t.cells.len(),
        p.contains_key(t.id),
        p[t.id] == enc(t.leaf, t.cells),
    ensures
        is_at(t, h, t.id, lo, hi, full, p, a),
        taken(a, b, of(t)),
{
    lemma_wf(t, h, lo, hi, full);
    let own = |x: u64| x == t.id || fhas(t.kids, x);
    assert forall|x: u64| #[trigger] has(t, x) <==> own(x) by {}
    assert forall|x: u64| of(t)(x) implies #[trigger] yes(a, x) by {
        assert(own(x));
    }
    assert forall|x: u64| #[trigger] yes(b, x) <==> yes(a, x) && !of(t)(x) by {
        assert(own(x) <==> of(t)(x));
    }
}

/// Child `i` of the tree that is there, when the children before it have been found.
proof fn lemma_next(w: Tree, g: nat, id: u64, lo: Bytes, hi: Option<Bytes>, full: bool, p: Pages, a: Seq<bool>, b: Seq<bool>, i: int)
    requires
        is_at(w, g, id, lo, hi, full, p, a),
        g > 0,
        0 <= i < w.kids.len(),
        taken(a, b, |x: u64| x == id || fhas(w.kids.take(i), x)),
    ensures
        is_at(w.kids[i], (g - 1) as nat, w.kids[i].id, w.cells[i].k, end(w.cells, i, hi), true, p, b),
        w.cells[i].v == ptr(w.kids[i].id),
{
    lemma_wf(w, g, lo, hi, full);
    let u = w.kids[i];
    let h = (g - 1) as nat;
    assert(kid_ok(w.cells, w.kids, i, h, hi));
    assert(stored(u, p));
    let own = |x: u64| x == id || fhas(w.kids.take(i), x);
    assert forall|x: u64| #[trigger] has(u, x) implies yes(b, x) by {
        assert(has(w, x));
        if fhas(w.kids.take(i), x) {
            let j = choose|j: int| 0 <= j < i && has(#[trigger] w.kids.take(i)[j], x);
            assert(has(w.kids[j], x));
            assert(false);
        }
        assert(fhas(w.kids, x));
        assert(!own(x));
        assert(yes(a, x));
    }
    lemma_wf(u, h, w.cells[i].k, end(w.cells, i, hi), true);
    if !u.leaf && u.cells.len() < 2 {
        assert(cell_ok(false, u.cells[0]));
        assert(u.cells =~= seq![u.cells[0]]);
        lemma_size_one(u.cells[0]);
    }
}

/// Every node has a page of its own, so a tree's height is under the logarithm of the pages.
proof fn lemma_pages(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool, p: Pages) -> (s: Set<u64>)
    requires
        wf(t, h, lo, hi, full),
        !t.leaf ==> t.cells.len() >= 2,
        stored(t, p),
    ensures
        s.len() >= pow2(h),
        forall|x: u64| #[trigger] s.contains(x) ==> has(t, x),
    decreases h,
{
    lemma_wf(t, h, lo, hi, full);
    if h == 0 {
        lemma2_to64();
        Set::empty().insert(t.id)
    } else {
        let g = (h - 1) as nat;
        let c = t.cells;
        assert forall|i: int| 0 <= i < c.len() implies wf(t.kids[i], g, c[i].k, end(c, i, hi), true) && stored(t.kids[i], p) && (
        !(#[trigger] t.kids[i]).leaf ==> t.kids[i].cells.len() >= 2) by {
            assert(kid_ok(c, t.kids, i, g, hi));
            let u = t.kids[i];
            lemma_wf(u, g, c[i].k, end(c, i, hi), true);
            if !u.leaf && u.cells.len() < 2 {
                assert(cell_ok(false, u.cells[0]));
                assert(u.cells =~= seq![u.cells[0]]);
                lemma_size_one(u.cells[0]);
            }
        }
        let a = lemma_pages(t.kids[0], g, c[0].k, end(c, 0, hi), true, p);
        let b = lemma_pages(t.kids[1], g, c[1].k, end(c, 1, hi), true, p);
        assert forall|x: u64| a.contains(x) implies !b.contains(x) by {
            if b.contains(x) {
                assert(has(t.kids[0], x) && has(t.kids[1], x));
            }
        }
        vstd::set_lib::lemma_set_disjoint_lens(a, b);
        lemma_pow2_unfold(h);
        a + b
    }
}

proof fn lemma_depth(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool, p: Pages, a: Seq<bool>)
    requires
        is_at(t, h, t.id, lo, hi, full, p, a),
        a.len() <= u64::MAX,
    ensures
        h < DEPTH,
{
    let s = lemma_pages(t, h, lo, hi, full, p);
    let n = a.len();
    assert forall|x: u64| #[trigger] s.contains(x) implies below(n).contains(x) by {
        lemma_below(n, x);
        assert(yes(a, x));
    }
    lemma_below(n, 0);
    vstd::set_lib::lemma_len_subset(s, below(n));
    if h >= DEPTH {
        if h > DEPTH {
            lemma_pow2_strictly_increases(DEPTH as nat, h);
        }
        lemma2_to64();
        lemma2_to64_rest();
        assert(false);
    }
}

// --- what it holds ---

proof fn lemma_leaf_keys(c: Seq<CellV>) -> (s: Set<Bytes>)
    ensures
        forall|k: Bytes| #[trigger] s.contains(k) <==> exists|v: Bytes| has_cell(c, k, v),
{
    let ks = c.map_values(|x: CellV| x.k);
    let s = ks.to_set();
    assert forall|k: Bytes| #[trigger] s.contains(k) <==> exists|v: Bytes| has_cell(c, k, v) by {
        if s.contains(k) {
            let i = choose|i: int| 0 <= i < ks.len() && ks[i] == k;
            assert(c[i] == (CellV { k, v: c[i].v }));
            assert(has_cell(c, k, c[i].v));
        }
        if exists|v: Bytes| has_cell(c, k, v) {
            let v = choose|v: Bytes| has_cell(c, k, v);
            let i = choose|i: int| 0 <= i < c.len() && #[trigger] c[i] == (CellV { k, v });
            assert(ks[i] == k);
        }
    }
    s
}

proof fn lemma_kid_keys(t: Tree, n: int) -> (s: Set<Bytes>)
    requires
        !t.leaf,
        0 <= n <= t.kids.len(),
    ensures
        forall|k: Bytes| #[trigger] s.contains(k) <==> exists|v: Bytes| fhas_kv(t.kids.take(n), k, v),
    decreases t, n,
{
    let ks = t.kids.take(n);
    if n == 0 {
        Set::empty()
    } else {
        let a = lemma_kid_keys(t, n - 1);
        let last = t.kids[n - 1];
        let b = lemma_keys(last);
        let before = t.kids.take(n - 1);
        let s = a + b;
        assert forall|k: Bytes| #[trigger] s.contains(k) <==> exists|v: Bytes| fhas_kv(ks, k, v) by {
            if a.contains(k) {
                let v = choose|v: Bytes| fhas_kv(before, k, v);
                let i = choose|i: int| 0 <= i < before.len() && has_kv(#[trigger] before[i], k, v);
                assert(has_kv(ks[i], k, v));
                assert(fhas_kv(ks, k, v));
            }
            if b.contains(k) {
                let v = choose|v: Bytes| has_kv(last, k, v);
                assert(has_kv(ks[n - 1], k, v));
                assert(fhas_kv(ks, k, v));
            }
            if exists|v: Bytes| fhas_kv(ks, k, v) {
                let v = choose|v: Bytes| fhas_kv(ks, k, v);
                let i = choose|i: int| 0 <= i < ks.len() && has_kv(#[trigger] ks[i], k, v);
                if i < n - 1 {
                    assert(has_kv(before[i], k, v));
                    assert(fhas_kv(before, k, v));
                }
            }
        }
        s
    }
}

/// The keys of a tree, a finite set.
proof fn lemma_keys(t: Tree) -> (s: Set<Bytes>)
    ensures
        forall|k: Bytes| #[trigger] s.contains(k) <==> exists|v: Bytes| has_kv(t, k, v),
    decreases t, t.kids.len() + 1,
{
    if t.leaf {
        let s = lemma_leaf_keys(t.cells);
        assert forall|k: Bytes| #[trigger] s.contains(k) <==> exists|v: Bytes| has_kv(t, k, v) by {
            if s.contains(k) {
                let v = choose|v: Bytes| has_cell(t.cells, k, v);
                assert(has_kv(t, k, v));
            }
            if exists|v: Bytes| has_kv(t, k, v) {
                let v = choose|v: Bytes| has_kv(t, k, v);
                assert(has_cell(t.cells, k, v));
            }
        }
        s
    } else {
        let s = lemma_kid_keys(t, t.kids.len() as int);
        assert(t.kids.take(t.kids.len() as int) =~= t.kids);
        assert forall|k: Bytes| #[trigger] s.contains(k) <==> exists|v: Bytes| has_kv(t, k, v) by {
            if s.contains(k) {
                let v = choose|v: Bytes| fhas_kv(t.kids, k, v);
                assert(has_kv(t, k, v));
            }
            if exists|v: Bytes| has_kv(t, k, v) {
                let v = choose|v: Bytes| has_kv(t, k, v);
                assert(fhas_kv(t.kids, k, v));
            }
        }
        s
    }
}

/// A tree is a map and the pages it owns.
proof fn lemma_holds(t: Tree, h: nat, p: Pages, a: Seq<bool>) -> (r: (KvMap, Set<u64>))
    requires
        is_at(t, h, t.id, Seq::empty(), None, false, p, a),
        a.len() <= u64::MAX,
    ensures
        holds(p, t.id, r.0, r.1),
        forall|x: u64| #[trigger] r.1.contains(x) <==> has(t, x),
{
    let ks = lemma_keys(t);
    let m = Map::new(ks, |k: Bytes| choose|v: Bytes| has_kv(t, k, v));
    let foot = below(a.len()).filter(|x: u64| has(t, x));
    assert forall|x: u64| #[trigger] foot.contains(x) <==> has(t, x) by {
        lemma_below(a.len(), x);
        if has(t, x) {
            assert(yes(a, x));
        }
    }
    assert forall|k: Bytes, v: Bytes| #[trigger] has_kv(t, k, v) <==> m.contains_pair(k, v) by {
        if ks.contains(k) {
            let w = m[k];
            assert(has_kv(t, k, w));
            if has_kv(t, k, v) {
                lemma_kv_unique(t, h, Seq::empty(), None, false, k, v, w);
            }
        }
    }
    assert(rooted(t, h, p, t.id, m, foot));
    (m, foot)
}

// --- the check ---

fn eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    broadcast use order;

    let r = !less(a, b) && !less(b, a);
    proof {
        lemma_lex_irrefl(a@);
        lemma_lex_total(a@, b@);
    }
    r
}

/// Is this what a node over `[lo, hi)` may hold?
fn legal(leaf: bool, c: &Cells, lo: &[u8], hi: Option<&[u8]>) -> (r: bool)
    ensures
        r == cells_ok(leaf, c@, lo@, opt_view(hi)),
{
    let n = c.v.len();
    if !leaf {
        if n == 0 || !eq(c.v[0].k.as_slice(), lo) {
            return false;
        }
    }
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == c@.len(),
            n == c.v@.len(),
            !leaf ==> n > 0 && c@[0].k == lo@,
            forall|a: int, b: int| #![trigger c@[a], c@[b]] 0 <= a < b < i ==> lex_lt(c@[a].k, c@[b].k),
            forall|a: int| 0 <= a < i ==> in_range((#[trigger] c@[a]).k, lo@, opt_view(hi)) && cell_ok(leaf, c@[a]),
        decreases n - i,
    {
        broadcast use order;

        let k = c.v[i].k.as_slice();
        let (kl, vl) = (c.v[i].k.len(), c.v[i].v.len());
        let ghost x = c@[i as int];
        assert(x.k == k@);
        proof {
            lemma_lex_irrefl(k@);
        }
        if kl > MAX_KEY || if leaf { vl > MAX_CELL - 4 - kl } else { vl != 8 } {
            assert(!cell_ok(leaf, x));
            return false;
        }
        if less(k, lo) {
            assert(!in_range(x.k, lo@, opt_view(hi)));
            return false;
        }
        assert(lex_le(lo@, k@)) by {
            lemma_lex_total(lo@, k@);
        }
        if let Some(h) = hi {
            if !less(k, h) {
                assert(!in_range(x.k, lo@, opt_view(hi)));
                return false;
            }
        }
        if i > 0 {
            if !less(c.v[i - 1].k.as_slice(), k) {
                assert(!lex_lt(c@[i - 1].k, c@[i as int].k));
                return false;
            }
        }
        i += 1;
    }
    true
}

/// Finds the tree at page `id` and takes its pages out of `av`. `w` of height `g` is the tree, if there is one.
fn walk<S: PageStore>(
    store: &mut S,
    id: u64,
    fuel: u8,
    lo: &[u8],
    hi: Option<&[u8]>,
    full: bool,
    av: &mut Vec<bool>,
    Ghost(w): Ghost<Tree>,
    Ghost(g): Ghost<nat>,
) -> (r: Result<Option<(u8, Ghost<Tree>)>, S::Err>)
    requires
        old(store).wf(),
        forall|x: u64| #[trigger] yes(old(av)@, x) ==> old(store).pages().contains_key(x),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).pages() == old(store).pages(),
        final(store).writes() == old(store).writes(),
        final(av)@.len() == old(av)@.len(),
        r matches Ok(Some((h, t))) ==> {
            &&& h < fuel
            &&& is_at(t@, h as nat, id, lo@, opt_view(hi), full, old(store).pages(), old(av)@)
            &&& taken(old(av)@, final(av)@, of(t@))
        },
        r is Ok && g < fuel && is_at(w, g, id, lo@, opt_view(hi), full, old(store).pages(), old(av)@) ==> {
            &&& r matches Ok(Some((h, t))) && t@ == w && h == g
        },
        r is Err ==> S::faulty(old(store).base()),
    decreases fuel,
{
    let ghost p = store.pages();
    let ghost a = av@;
    let ghost hv = opt_view(hi);
    let ghost there = g < fuel && is_at(w, g, id, lo@, hv, full, p, a);
    proof {
        if there {
            assert(has(w, w.id));
            lemma_wf(w, g, lo@, hv, full);
        }
    }
    if fuel == 0 || id >= av.len() as u64 {
        return Ok(None);
    }
    if !av[id as usize] {
        return Ok(None);
    }
    assert(yes(a, id));
    let b = store.read(id)?;
    av.set(id as usize, false);
    let (leaf, c) = match parse(&b) {
        Some(x) => x,
        None => {
            assert(!there);
            return Ok(None);
        },
    };
    proof {
        if there {
            lemma_enc_inj(leaf, c@, w.leaf, w.cells);
        }
    }
    if full && c.total() < MIN_FILL {
        return Ok(None);
    }
    if !legal(leaf, &c, lo, hi) {
        return Ok(None);
    }
    if leaf {
        let ghost t = Tree { id, leaf, cells: c@, kids: Seq::empty() };
        proof {
            lemma_wf(t, 0, lo@, hv, full);
            assert forall|x: u64| #[trigger] has(t, x) <==> x == id by {}
            if there {
                assert(w.kids =~= t.kids);
            }
        }
        return Ok(Some((0, Ghost(t))));
    }
    let n = c.v.len();
    if n < 2 {
        return Ok(None);
    }
    let mut h: u8 = 0;
    let ghost mut kids: Seq<Tree> = Seq::empty();
    let mut i: usize = 0;
    proof {
        assert forall|x: u64| #[trigger] yes(av@, x) <==> yes(a, x) && x != id by {}
        assert(w.kids.take(0) =~= kids);
    }
    while i < n
        invariant
            i <= n,
            n >= 2,
            n == c@.len(),
            n == c.v@.len(),
            fuel > 0,
            !leaf,
            p == old(store).pages(),
            a == old(av)@,
            size(c@) <= CAP,
            full ==> size(c@) >= MIN_FILL,
            cells_ok(false, c@, lo@, hv),
            p.contains_key(id),
            p[id] == enc(leaf, c@),
            store.wf(),
            store.base() == old(store).base(),
            store.pages() == p,
            store.writes() == old(store).writes(),
            hv == opt_view(hi),
            forall|x: u64| #[trigger] yes(a, x) ==> p.contains_key(x),
            i > 0 ==> h < fuel - 1,
            kids.len() == i,
            part(id, c@, kids, h as nat, hv, p, a, av@),
            there == (g < fuel && is_at(w, g, id, lo@, hv, full, p, a)),
            there ==> g > 0 && w.cells == c@ && w.kids.len() == n && kids == w.kids.take(i as int) && (i > 0 ==> h == g - 1),
        decreases n - i,
    {
        let ghost b0 = av@;
        let kid = {
            assert(cell_ok(false, c@[i as int]));
            get_ptr(&c.v[i].v)
        };
        let khi = if i + 1 < n {
            Some(c.v[i + 1].k.as_slice())
        } else {
            hi
        };
        assert(opt_view(khi) == end(c@, i as int, hv));
        proof {
            if there {
                lemma_next(w, g, id, lo@, hv, full, p, a, b0, i as int);
                lemma_p256();
                lemma_le_inj(kid as nat, w.kids[i as int].id as nat, 8);
            }
        }
        match walk(store, kid, fuel - 1, c.v[i].k.as_slice(), khi, true, av, Ghost(w.kids[i as int]), Ghost((g - 1) as nat))? {
            None => {
                return Ok(None);
            },
            Some((h1, t)) => {
                if i > 0 && h1 != h {
                    return Ok(None);
                }
                proof {
                    if i == 0 {
                        assert(part(id, c@, kids, h1 as nat, hv, p, a, b0));
                    }
                    lemma_part(id, c@, kids, t@, h1 as nat, hv, p, a, b0, av@);
                    kids = kids.push(t@);
                    if there {
                        assert(kids =~= w.kids.take(i + 1));
                    }
                }
                h = h1;
            },
        }
        i += 1;
    }
    let ghost t = Tree { id, leaf, cells: c@, kids };
    proof {
        lemma_node(t, (h + 1) as nat, lo@, hv, full, p, a, av@);
        if there {
            assert(w.kids.take(n as int) =~= w.kids);
        }
    }
    Ok(Some((h + 1, Ghost(t))))
}

/// The tree at `root`, if there is one on pages `av` offers. Its pages are taken out of `av`.
pub fn tree<S: PageStore>(store: &mut S, root: u64, av: &mut Vec<bool>) -> (r: Result<Option<BTree>, S::Err>)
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
            &&& t.root == root
            &&& t.inv(old(store).pages())
            &&& taken(old(av)@, final(av)@, inset(t.foot@))
        },
        r matches Ok(None) ==> forall|m: KvMap, foot: Set<u64>| #[trigger]
            holds(old(store).pages(), root, m, foot) ==> exists|x: u64| #[trigger] foot.contains(x) && !yes(old(av)@, x),
        r is Err ==> S::faulty(old(store).base()),
{
    let ghost p = store.pages();
    let n = av.len();
    let ghost a = av@;
    assert(a.len() == n);
    let ghost on = |m: KvMap, foot: Set<u64>| holds(p, root, m, foot) && forall|x: u64| #[trigger] foot.contains(x) ==> yes(a, x);
    let ghost (m, foot) = choose|m: KvMap, foot: Set<u64>| #[trigger] on(m, foot);
    let ghost (w, g) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, p, root, m, foot);
    let least: Vec<u8> = Vec::new();
    assert(least@ =~= Seq::empty());
    proof {
        if on(m, foot) {
            assert(rooted(w, g, p, root, m, foot));
            assert forall|x: u64| #[trigger] has(w, x) implies yes(a, x) by {
                assert(foot.contains(x));
            }
            lemma_depth(w, g, Seq::empty(), None, false, p, a);
        }
    }
    let r = walk(store, root, DEPTH, least.as_slice(), None, false, av, Ghost(w), Ghost(g))?;
    match r {
        None => {
            proof {
                assert forall|m1: KvMap, f1: Set<u64>| #[trigger] holds(p, root, m1, f1) implies exists|x: u64| #[trigger]
                    f1.contains(x) && !yes(a, x) by {
                    if forall|x: u64| #[trigger] f1.contains(x) ==> yes(a, x) {
                        assert(on(m1, f1));
                        assert(on(m, foot));
                    }
                }
            }
            Ok(None)
        },
        Some((h, t)) => {
            let ghost mut q = (Map::empty(), Set::empty());
            proof {
                let z = lemma_holds(t@, h as nat, p, a);
                q = z;
                assert forall|x: u64| inset(q.1)(x) implies #[trigger] yes(a, x) by {
                    assert(of(t@)(x));
                }
                assert forall|x: u64| #[trigger] yes(av@, x) <==> yes(a, x) && !inset(q.1)(x) by {
                    assert(of(t@)(x) <==> inset(q.1)(x));
                }
            }
            Ok(Some(BTree::open(root, Ghost(p), Ghost(q.0), Ghost(q.1))))
        },
    }
}

} // verus!
