//! The index: an ordered map from keys to values on the pages of a store.
use crate::node::*;
use crate::order::*;
use crate::page::*;
use crate::store::*;
use crate::tree::*;
use crate::update::*;
use dbspec::bytes::*;
#[allow(unused_imports)]
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

pub enum Error<E> {
    /// Key over `MAX_KEY` bytes, or key and value over `MAX_ENTRY`. Nothing happened.
    TooBig,
    /// The store failed. The handle is as before the call, and valid again once the store's pages are. A store that can only
    /// go back to the start of a batch needs the handle of that moment too: `BTree::save`.
    Store(E),
}

/// A tree whose root is page `root`, for good: a catalog can hold it.
pub struct BTree {
    pub root: u64,
    /// The entries.
    pub m: Ghost<KvMap>,
    /// The pages it owns.
    pub foot: Ghost<Set<u64>>,
}

/// Entries of a range in key order, and where the next batch starts (`None`: the range is done).
pub struct Batch {
    pub entries: Vec<(Vec<u8>, Vec<u8>)>,
    pub next: Option<Vec<u8>>,
}

pub open spec fn rooted(t: Tree, h: nat, p: Pages, root: u64, m: KvMap, foot: Set<u64>) -> bool {
    &&& t.id == root
    &&& wf(t, h, Seq::empty(), None, false)
    &&& !t.leaf ==> t.cells.len() >= 2
    &&& stored(t, p)
    &&& forall|k: Bytes, v: Bytes| #[trigger] has_kv(t, k, v) <==> m.contains_pair(k, v)
    &&& forall|x: u64| #[trigger] has(t, x) <==> foot.contains(x)
}

/// The pages `foot`, all of them, hold a tree at `root` whose entries are exactly `m`.
pub open spec fn holds(p: Pages, root: u64, m: KvMap, foot: Set<u64>) -> bool {
    exists|t: Tree, h: nat| #[trigger] rooted(t, h, p, root, m, foot)
}

pub open spec fn inset(s: Set<u64>) -> spec_fn(u64) -> bool {
    |x: u64| s.contains(x)
}

/// floor(log2 n), and 0 for 0.
pub open spec fn lg(n: nat) -> nat {
    if n == 0 {
        0
    } else {
        vstd::arithmetic::logarithm::log(2, n as int) as nat
    }
}

pub open spec fn fits(k: Bytes, v: Bytes) -> bool {
    k.len() <= MAX_KEY && k.len() + v.len() <= MAX_ENTRY
}

/// The upper end of what a batch covers.
pub open spec fn upto(next: Option<Vec<u8>>, to: Option<Bytes>) -> Option<Bytes> {
    match next {
        Some(n) => Some(n@),
        None => to,
    }
}

/// The height is logarithmic in the number of entries.
proof fn lemma_height(t: Tree, h: nat, p: Pages, root: u64, m: KvMap, foot: Set<u64>)
    requires
        rooted(t, h, p, root, m, foot),
    ensures
        h <= lg(m.len()),
{
    if h > 0 {
        lemma_wf(t, h, Seq::empty(), None, false);
        let s = lemma_many2(t, h, Seq::empty(), None);
        assert forall|k: Bytes| #[trigger] s.contains(k) implies m.dom().contains(k) by {
            let v = choose|v: Bytes| has_kv(t, k, v);
            assert(m.contains_pair(k, v));
        }
        vstd::set_lib::lemma_len_subset(s, m.dom());
        vstd::arithmetic::power2::lemma_pow2_pos(h);
        vstd::arithmetic::power2::lemma_pow2(h);
        vstd::arithmetic::logarithm::lemma_log_pow(2, h);
        vstd::arithmetic::logarithm::lemma_log_is_ordered(2, vstd::arithmetic::power::pow(2, h), m.len() as int);
    }
}

/// `t`'s entries with keys in `[lo, hi)` are those of `u`.
pub open spec fn agree(t: Tree, u: Tree, lo: Bytes, hi: Option<Bytes>) -> bool {
    forall|k: Bytes, v: Bytes| in_range(k, lo, hi) ==> (#[trigger] has_kv(t, k, v) <==> has_kv(u, k, v))
}

pub open spec fn hiv(o: Option<Vec<u8>>) -> Option<Bytes> {
    match o {
        Some(b) => Some(b@),
        None => None,
    }
}

/// A leaf found, and its right neighbour subtree.
pub struct Down {
    pub node: Node,
    pub hi: Option<Vec<u8>>,
    /// The page of the subtree whose range starts at `hi`, and the end of that range.
    pub sib: Option<(u64, Option<Vec<u8>>)>,
    pub lo: Ghost<Bytes>,
    pub leaf: Ghost<Tree>,
    pub nt: Ghost<Tree>,
    pub nh: Ghost<nat>,
}

/// `sib` is a stored subtree of height below `h` that continues at `hi`; without one, `hi` is the end `top` of all.
pub open spec fn sib_ok(p: Pages, t: Tree, h: nat, top: Option<Bytes>, hi: Option<Bytes>, sib: Option<(u64, Option<Vec<u8>>)>, nt: Tree, nh: nat) -> bool {
    match sib {
        None => hi == top,
        Some((id, e)) => {
            &&& hi is Some
            &&& nt.id == id
            &&& stored(nt, p)
            &&& nh < h
            &&& wf(nt, nh, hi->0, hiv(e), true)
            &&& agree(t, nt, hi->0, hiv(e))
            &&& hiv(e) matches Some(x) ==> lex_lt(hi->0, x)
            &&& hiv(e) is None ==> top is None
            &&& top matches Some(z) ==> lex_lt(hi->0, z) && lex_le(hiv(e)->0, z)
            &&& forall|k: Bytes| #[trigger] starts(nt, k) ==> starts(t, k)
            &&& hiv(e) == top || hiv(e) is Some && starts(t, hiv(e)->0)
        },
    }
}

/// A leaf other than the first starts at `k`.
pub open spec fn starts(t: Tree, k: Bytes) -> bool
    decreases t,
{
    !t.leaf && ((exists|i: int| 0 <= i < t.cells.len() && #[trigger] t.cells[i].k == k) || exists|i: int|
        0 <= i < t.kids.len() && starts(#[trigger] t.kids[i], k))
}

/// In the tree at `root`, a leaf starts at `k`: where a `scan` that found all of a leaf goes on.
pub open spec fn leaf_at(p: Pages, root: u64, m: KvMap, foot: Set<u64>, k: Bytes) -> bool {
    exists|t: Tree, h: nat| #[trigger] rooted(t, h, p, root, m, foot) && starts(t, k)
}

/// Bytes the entries take in a leaf.
pub open spec fn bulk(s: Seq<(Bytes, Bytes)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        bulk(s.drop_last()) + 4 + s.last().0.len() + s.last().1.len()
    }
}

proof fn lemma_starts_range(t: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool, k: Bytes)
    requires
        wf(t, h, lo, hi, full),
        starts(t, k),
    ensures
        in_range(k, lo, hi),
    decreases h,
{
    broadcast use order;

    lemma_wf(t, h, lo, hi, full);
    let c = t.cells;
    if exists|i: int| 0 <= i < c.len() && #[trigger] c[i].k == k {
        let i = choose|i: int| 0 <= i < c.len() && #[trigger] c[i].k == k;
        assert(in_range(c[i].k, lo, hi));
    } else {
        let i = choose|i: int| 0 <= i < t.kids.len() && starts(#[trigger] t.kids[i], k);
        assert(kid_ok(c, t.kids, i, (h - 1) as nat, hi));
        lemma_starts_range(t.kids[i], (h - 1) as nat, c[i].k, end(c, i, hi), true, k);
        assert(in_range(c[i].k, lo, hi));
        if i + 1 < c.len() {
            assert(in_range(c[i + 1].k, lo, hi));
        }
    }
}

/// If a leaf starts at `k`, child `i`, in whose range `k` is, starts there or has a leaf that does.
proof fn lemma_starts_down(u: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool, i: int, k: Bytes)
    requires
        wf(u, h, lo, hi, full),
        starts(u, k),
        0 <= i < u.cells.len(),
        in_range(k, u.cells[i].k, end(u.cells, i, hi)),
    ensures
        u.cells[i].k == k || starts(u.kids[i], k),
{
    broadcast use order;

    lemma_wf(u, h, lo, hi, full);
    let c = u.cells;
    let j;
    if exists|j: int| 0 <= j < c.len() && #[trigger] c[j].k == k {
        j = choose|j: int| 0 <= j < c.len() && #[trigger] c[j].k == k;
    } else {
        j = choose|j: int| 0 <= j < u.kids.len() && starts(#[trigger] u.kids[j], k);
        assert(kid_ok(c, u.kids, j, (h - 1) as nat, hi));
        lemma_starts_range(u.kids[j], (h - 1) as nat, c[j].k, end(c, j, hi), true, k);
    }
    if j < i {
        assert(j + 1 == i || lex_lt(c[j + 1].k, c[i].k));
        assert(lex_lt(c[j].k, c[i].k));
    } else if i < j {
        assert(i + 1 == j || lex_lt(c[i + 1].k, c[j].k));
    }
}

/// Where nodes start, one level down on the way to `key`.
proof fn lemma_starts_step(t: Tree, u: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool, i: int, key: Bytes)
    requires
        wf(u, h, lo, hi, full),
        h > 0,
        0 <= i < u.cells.len(),
        in_range(key, u.cells[i].k, end(u.cells, i, hi)),
        forall|k: Bytes| #[trigger] starts(u, k) ==> starts(t, k),
    ensures
        lo == key || starts(u, key) ==> u.cells[i].k == key || starts(u.kids[i], key),
        forall|x: int| 0 <= x < u.cells.len() ==> starts(t, #[trigger] u.cells[x].k),
        forall|x: int, k: Bytes| 0 <= x < u.kids.len() && #[trigger] starts(u.kids[x], k) ==> starts(t, k),
{
    lemma_wf(u, h, lo, hi, full);
    if lo == key {
        assert(u.cells[0].k == lo);
        assert(starts(u, key));
    }
    if starts(u, key) {
        lemma_starts_down(u, h, lo, hi, full, i, key);
    }
    assert forall|x: int| 0 <= x < u.cells.len() implies starts(t, #[trigger] u.cells[x].k) by {
        assert(starts(u, u.cells[x].k));
    }
    assert forall|x: int, k: Bytes| 0 <= x < u.kids.len() && #[trigger] starts(u.kids[x], k) implies starts(t, k) by {
        assert(starts(u, k));
    }
}

/// Going down to child `i`.
proof fn lemma_down(t: Tree, u: Tree, h: nat, lo: Bytes, hi: Option<Bytes>, full: bool, i: int)
    requires
        wf(u, h, lo, hi, full),
        h > 0,
        0 <= i < u.cells.len(),
        agree(t, u, lo, hi),
    ensures
        i < u.kids.len(),
        wf(u.kids[i], (h - 1) as nat, u.cells[i].k, end(u.cells, i, hi), true),
        u.cells[i].v == ptr(u.kids[i].id),
        agree(t, u.kids[i], u.cells[i].k, end(u.cells, i, hi)),
        in_range(u.cells[i].k, lo, hi),
        end(u.cells, i, hi) matches Some(x) ==> lex_lt(u.cells[i].k, x),
{
    broadcast use order;

    let g = (h - 1) as nat;
    let c = u.cells;
    let (l, e) = (c[i].k, end(c, i, hi));
    lemma_wf(u, h, lo, hi, full);
    assert(kid_ok(c, u.kids, i, g, hi));
    assert(in_range(c[i].k, lo, hi));
    if i + 1 < c.len() {
        assert(in_range(c[i + 1].k, lo, hi));
        assert(lex_lt(c[i].k, c[i + 1].k));
    }
    assert forall|k: Bytes, v: Bytes| in_range(k, l, e) implies (#[trigger] has_kv(t, k, v) <==> has_kv(u.kids[i], k, v)) by {
        assert(in_range(k, lo, hi));
        assert(has_kv(t, k, v) <==> has_kv(u, k, v));
        if has_kv(u, k, v) {
            let m = choose|m: int| 0 <= m < u.kids.len() && has_kv(#[trigger] u.kids[m], k, v);
            lemma_kid_only(c, u.kids, g, lo, hi, i, m, k, v);
        }
    }
}

/// A neighbour range `[s, e)` below `hi` is below `top`.
proof fn lemma_top(top: Option<Bytes>, hi: Option<Bytes>, s: Bytes, e: Option<Bytes>)
    requires
        hi is None ==> top is None,
        top matches Some(z) ==> lex_le(hi->0, z),
        hi matches Some(x) ==> lex_lt(s, x),
        e == hi || (e is Some && (hi matches Some(x) ==> lex_lt(e->0, x))),
    ensures
        e is None ==> top is None,
        top matches Some(z) ==> lex_lt(s, z) && lex_le(e->0, z),
{
    broadcast use order;

}

/// Finds the leaf whose range holds `key`.
fn descend<S: PageStore>(store: &mut S, id: u64, key: &[u8], top: Option<Vec<u8>>, Ghost(t): Ghost<Tree>, Ghost(h): Ghost<nat>, Ghost(lo): Ghost<Bytes>, Ghost(full): Ghost<bool>) -> (r:
    Result<Down, S::Err>)
    requires
        old(store).wf(),
        id == t.id,
        stored(t, old(store).pages()),
        wf(t, h, lo, hiv(top), full),
        in_range(key@, lo, hiv(top)),
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).pages() == old(store).pages(),
        final(store).reads() <= old(store).reads() + h + 1,
        final(store).writes() == old(store).writes(),
        r matches Ok(d) ==> {
            &&& d.leaf@.leaf
            &&& d.node.ok()
            &&& d.node.c@ == d.leaf@.cells
            &&& cells_ok(true, d.node.c@, d.lo@, hiv(d.hi))
            &&& in_range(key@, d.lo@, hiv(d.hi))
            &&& agree(t, d.leaf@, d.lo@, hiv(d.hi))
            &&& sib_ok(old(store).pages(), t, h, hiv(top), hiv(d.hi), d.sib, d.nt@, d.nh@)
            &&& lo == key@ || starts(t, key@) ==> d.lo@ == key@
            &&& full || d.sib is Some ==> size(d.node.c@) >= MIN_FILL
            &&& size(d.node.c@) <= CAP
            &&& hiv(d.hi) == hiv(top) || d.hi is Some && starts(t, d.hi->0@)
        },
        r is Err ==> S::faulty(old(store).base()),
{
    let ghost p = store.pages();
    let ghost r0 = store.reads();
    let ghost top0 = hiv(top);
    let mut cur = id;
    let mut hi = top;
    let mut sib: Option<(u64, Option<Vec<u8>>)> = None;
    let ghost mut u = t;
    let ghost mut g = h;
    let ghost mut l = lo;
    let ghost mut f = full;
    let ghost mut nt = t;
    let ghost mut nh: nat = 0;
    loop
        invariant
            store.wf(),
            store.base() == old(store).base(),
            store.pages() == p,
            store.writes() == old(store).writes(),
            store.reads() + g <= r0 + h,
            g <= h,
            cur == u.id,
            stored(u, p),
            wf(u, g, l, hiv(hi), f),
            in_range(key@, l, hiv(hi)),
            agree(t, u, l, hiv(hi)),
            sib_ok(p, t, h, top0, hiv(hi), sib, nt, nh),
            lo == key@ || starts(t, key@) ==> l == key@ || starts(u, key@),
            forall|k: Bytes| #[trigger] starts(u, k) ==> starts(t, k),
            hiv(hi) == top0 || hi is Some && starts(t, hi->0@),
            full || sib is Some ==> f,
            r0 == old(store).reads(),
            p == old(store).pages(),
            top0 == hiv(top),
        decreases g,
    {
        proof {
            lemma_wf(u, g, l, hiv(hi), f);
        }
        let page = store.read(cur)?;
        let c = Node::new(page, Ghost(u.leaf), Ghost(u.cells));
        if c.leaf {
            return Ok(Down { node: c, hi, sib, lo: Ghost(l), leaf: Ghost(u), nt: Ghost(nt), nh: Ghost(nh) });
        }
        let (n, at, after) = c.find(key);
        let ghost c0 = c.c@;
        proof {
            assert(c0[0].k == l);
            if n == 0 {
                lemma_lex_irrefl(key@);
                if l != key@ {
                    lemma_lex_trans(key@, l, key@);
                }
            }
        }
        let i = n - 1;
        let ghost hi0 = hiv(hi);
        proof {
            lemma_down(t, u, g, l, hi0, f, i as int);
            lemma_starts_step(t, u, g, l, hi0, f, i as int, key@);
            if i + 1 < c0.len() {
                lemma_down(t, u, g, l, hi0, f, i + 1);
            }
        }
        if n < c.n {
            let (k, v) = c.lens(after, Ghost(n as int));
            let e = if n + 1 < c.n {
                let at2 = after + 4 + k + v;
                let (k2, _) = c.lens(at2, Ghost(n + 1));
                Some(copy(c.key(at2, k2, Ghost(n + 1))))
            } else {
                hi
            };
            let next = c.kid(after, Ghost(n as int), Ghost(u.kids[n as int].id));
            proof {
                nt = u.kids[n as int];
                nh = (g - 1) as nat;
                assert(stored(u.kids[n as int], p));
                assert(hiv(e) == end(c0, n as int, hi0));
                assert(in_range(c0[n as int].k, l, hi0));
                if n + 1 < c0.len() {
                    lemma_down(t, u, g, l, hi0, f, n + 1);
                }
                lemma_top(top0, hi0, c0[n as int].k, hiv(e));
            }
            sib = Some((next, e));
            hi = Some(copy(c.key(after, k, Ghost(n as int))));
        }
        cur = c.kid(at, Ghost(i as int), Ghost(u.kids[i as int].id));
        proof {
            assert(stored(u.kids[i as int], p));
            l = c0[i as int].k;
            u = u.kids[i as int];
            g = (g - 1) as nat;
            f = true;
        }
    }
}

// Entries of one leaf.

/// `s` is exactly the cells with keys in `[from, to)`, in order.
pub open spec fn taken(s: Seq<(Bytes, Bytes)>, c: Seq<CellV>, from: Bytes, to: Option<Bytes>) -> bool {
    &&& forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() ==> lex_lt(s[i].0, s[j].0)
    &&& forall|i: int| 0 <= i < s.len() ==> in_range((#[trigger] s[i]).0, from, to) && has_cell(c, s[i].0, s[i].1)
    &&& forall|m: int| 0 <= m < c.len() && in_range((#[trigger] c[m]).k, from, to) ==> exists|i: int|
        0 <= i < s.len() && (#[trigger] s[i]).0 == c[m].k
}

/// The entries `a .. b`.
pub open spec fn cut(c: Seq<CellV>, a: int, b: int) -> Seq<(Bytes, Bytes)> {
    Seq::new((b - a) as nat, |m: int| (c[a + m].k, c[a + m].v))
}

/// Which entries are in `[from, to)`: the first, where it lies, and the end. `all`: every key is before `to`.
fn range(c: &Node, from: &[u8], to: Option<&[u8]>, all: bool) -> (r: (usize, usize, usize))
    requires
        c.ok(),
        sorted(c.c@),
        all ==> to is Some && forall|m: int| 0 <= m < c.c@.len() ==> lex_lt((#[trigger] c.c@[m]).k, to->0@),
    ensures
        r.0 <= r.2 <= c.c@.len(),
        lies(c.c@, r.0 as int, r.1 as int),
        taken(cut(c.c@, r.0 as int, r.2 as int), c.c@, from@, opt_view(to)),
        bulk(cut(c.c@, r.0 as int, r.2 as int)) <= size(c.c@),
        (forall|m: int| 0 <= m < c.c@.len() ==> in_range((#[trigger] c.c@[m]).k, from@, opt_view(to))) ==> bulk(
            cut(c.c@, r.0 as int, r.2 as int),
        ) == size(c.c@),
{
    let ghost s = c.c@;
    assert(s.take(0) =~= Seq::empty());
    let (a, at) = c.low(from, 0, 4);
    let b = match to {
        Some(_) if all => c.n,
        Some(t) => if less(from, t) {
            proof {
                broadcast use lt_trans;

                assert(forall|j: int| 0 <= j < a ==> lex_lt((#[trigger] s[j]).k, t@));
            }
            c.low(t, a, at).0
        } else {
            a
        },
        None => c.n,
    };
    proof {
        broadcast use order;

        let e = opt_view(to);
        assert forall|m: int| 0 <= m < s.len() && in_range((#[trigger] s[m]).k, from@, e) implies a <= m < b by {
            if m < a {
                assert(lex_lt(s[m].k, from@));
            }
            if m >= b && to is Some && lex_lt(from@, to->0@) {
                assert(lex_le(to->0@, s[m].k));
            }
        }
        assert forall|m: int| a <= m < b implies in_range((#[trigger] s[m]).k, from@, e) by {}
        lemma_taken(cut(s, a as int, b as int), s, a as int, b as int, from@, e);
        lemma_bulk_cut(s, a as int, b as int);
        lemma_part(s, a as int, b as int, bulk(cut(s, a as int, b as int)));
        if forall|m: int| 0 <= m < s.len() ==> in_range((#[trigger] s[m]).k, from@, e) {
            if a > 0 {
                assert(in_range(s[0].k, from@, e));
            }
            if b < s.len() {
                assert(in_range(s[b as int].k, from@, e));
            }
        }
        if s.len() == 0 {
            assert(cut(s, a as int, b as int) =~= Seq::empty());
        }
    }
    (a, at, b)
}

pub proof fn lemma_bulk_cut(c: Seq<CellV>, a: int, b: int)
    requires
        0 <= a <= b <= c.len(),
    ensures
        size(c.take(a)) + bulk(cut(c, a, b)) == size(c.take(b)),
    decreases b - a,
{
    if a < b {
        lemma_bulk_cut(c, a, b - 1);
        assert(cut(c, a, b).drop_last() =~= cut(c, a, b - 1));
        lemma_size_take(c, b - 1);
    }
}

/// Entries `a .. e` have size `n`: no more than all of them, and as much if they are all.
proof fn lemma_part(c: Seq<CellV>, a: int, e: int, n: nat)
    requires
        0 <= a <= e <= c.len(),
        size(c.take(a)) + n == size(c.take(e)),
    ensures
        n <= size(c),
        a == 0 && e == c.len() ==> n == size(c),
{
    lemma_size_add(c.take(e), c.skip(e));
    assert(c =~= c.take(e) + c.skip(e));
    assert(c.take(0) =~= Seq::empty());
    assert(c.take(c.len() as int) =~= c);
}

proof fn lemma_taken(s: Seq<(Bytes, Bytes)>, c: Seq<CellV>, a: int, b: int, from: Bytes, to: Option<Bytes>)
    requires
        sorted(c),
        0 <= a <= b <= c.len(),
        s == cut(c, a, b),
        forall|m: int| a <= m < b ==> in_range((#[trigger] c[m]).k, from, to),
        forall|m: int| 0 <= m < c.len() && in_range((#[trigger] c[m]).k, from, to) ==> a <= m < b,
    ensures
        taken(s, c, from, to),
{
    assert forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() implies lex_lt(s[i].0, s[j].0) by {
        assert(lex_lt(c[a + i].k, c[a + j].k));
    }
    assert forall|i: int| 0 <= i < s.len() implies in_range((#[trigger] s[i]).0, from, to) && has_cell(c, s[i].0, s[i].1) by {
        assert(c[a + i] == (CellV { k: s[i].0, v: s[i].1 }));
    }
    assert forall|m: int| 0 <= m < c.len() && in_range((#[trigger] c[m]).k, from, to) implies exists|i: int|
        0 <= i < s.len() && (#[trigger] s[i]).0 == c[m].k by {
        assert(s[m - a].0 == c[m].k);
    }
}

/// A leaf's part of the range is the map's, as far as the leaf's range goes.
proof fn lemma_scan(s: Seq<(Bytes, Bytes)>, t: Tree, leaf: Tree, m: KvMap, lo: Bytes, hi: Option<Bytes>, from: Bytes, to: Option<Bytes>)
    requires
        leaf.leaf,
        taken(s, leaf.cells, from, to),
        agree(t, leaf, lo, hi),
        forall|k: Bytes, v: Bytes| #[trigger] has_kv(t, k, v) <==> m.contains_pair(k, v),
        lex_le(lo, from),
        hi matches Some(h) ==> to is Some && lex_le(to->0, h),
    ensures
        is_scan(s, m, from, to),
{
    broadcast use order;

    assert forall|k: Bytes| in_range(k, from, to) implies in_range(k, lo, hi) by {}
    assert forall|i: int| 0 <= i < s.len() implies in_range((#[trigger] s[i]).0, from, to) && m.contains_pair(s[i].0, s[i].1) by {
        assert(in_range(s[i].0, lo, hi));
        assert(has_kv(leaf, s[i].0, s[i].1));
        assert(has_kv(t, s[i].0, s[i].1));
    }
    assert forall|k: Bytes| #[trigger] m.contains_key(k) && in_range(k, from, to) implies exists|i: int|
        0 <= i < s.len() && (#[trigger] s[i]).0 == k by {
        assert(m.contains_pair(k, m[k]));
        assert(has_kv(t, k, m[k]));
        assert(in_range(k, lo, hi));
        assert(has_kv(leaf, k, m[k]));
        let j = choose|j: int| 0 <= j < leaf.cells.len() && #[trigger] leaf.cells[j] == (CellV { k, v: m[k] });
        assert(in_range(leaf.cells[j].k, from, to));
    }
}

/// Whether the leaf's end `hi` is before the range's end, so that there is more to read.
fn more(hi: &Option<Vec<u8>>, to: Option<&[u8]>) -> (r: bool)
    ensures
        r ==> hi is Some && (to matches Some(t) ==> lex_lt(hi->0@, t@)),
        !r ==> (hi matches Some(h) ==> to is Some && lex_le(to->0@, h@)),
{
    match hi {
        None => false,
        Some(h) => match to {
            None => true,
            Some(t) => less(h.as_slice(), t),
        },
    }
}

fn as_opt(o: &Option<Vec<u8>>) -> (r: Option<&[u8]>)
    ensures
        opt_view(r) == hiv(*o),
{
    match o {
        Some(b) => Some(b.as_slice()),
        None => None,
    }
}

proof fn lemma_agree_trans(t: Tree, u: Tree, w: Tree, lo: Bytes, hi: Option<Bytes>, hi2: Option<Bytes>)
    requires
        agree(t, u, lo, hi),
        agree(u, w, lo, hi2),
        hi matches Some(z) ==> hi2 is Some && lex_le(hi2->0, z),
    ensures
        agree(t, w, lo, hi2),
{
    broadcast use order;

    assert forall|k: Bytes, v: Bytes| in_range(k, lo, hi2) implies (#[trigger] has_kv(t, k, v) <==> has_kv(w, k, v)) by {
        assert(in_range(k, lo, hi));
        assert(has_kv(t, k, v) <==> has_kv(u, k, v));
    }
}

/// Nothing in `[from, u)`, then `s`.
proof fn lemma_scan_from(s: Seq<(Bytes, Bytes)>, m: KvMap, from: Bytes, u: Bytes, to: Option<Bytes>)
    requires
        is_scan(Seq::empty(), m, from, Some(u)),
        is_scan(s, m, u, to),
        lex_lt(from, u),
    ensures
        is_scan(s, m, from, to),
{
    broadcast use order;

    let none = Seq::<(Bytes, Bytes)>::empty();
    assert forall|i: int| 0 <= i < s.len() implies in_range((#[trigger] s[i]).0, from, to) by {
        assert(in_range(s[i].0, u, to));
    }
    assert forall|k: Bytes| #[trigger] m.contains_key(k) && in_range(k, from, to) implies exists|i: int|
        0 <= i < s.len() && (#[trigger] s[i]).0 == k by {
        if lex_lt(k, u) {
            assert(in_range(k, from, Some(u)));
            let i = choose|i: int| 0 <= i < none.len() && (#[trigger] none[i]).0 == k;
            assert(false);
        }
        lemma_lex_total(k, u);
        assert(in_range(k, u, to));
    }
}

/// Entries of one leaf, still in its page: from the `i`-th, which lies at `at`, to the `end`-th. `next` as in `Batch`.
pub struct Span {
    pub node: Node,
    pub i: usize,
    pub at: usize,
    pub end: usize,
    pub next: Option<Vec<u8>>,
}

impl Span {
    pub open spec fn ok(&self) -> bool {
        &&& self.node.ok()
        &&& self.i <= self.end <= self.node.c@.len()
        &&& lies(self.node.c@, self.i as int, self.at as int)
    }

    /// The entries.
    pub open spec fn view(&self) -> Seq<(Bytes, Bytes)> {
        cut(self.node.c@, self.i as int, self.end as int)
    }

    /// Copies of the entries, all of them.
    fn copies(self) -> (r: Batch)
        requires
            self.ok(),
        ensures
            pairs_view(r.entries@) == self@,
            r.next == self.next,
    {
        let mut out: Vec<(Vec<u8>, Vec<u8>)> = Vec::with_capacity(self.end - self.i);
        let mut i = self.i;
        let mut at = self.at;
        while i < self.end
            invariant
                self.ok(),
                self.i <= i <= self.end,
                lies(self.node.c@, i as int, at as int),
                pairs_view(out@) =~= cut(self.node.c@, self.i as int, i as int),
            decreases self.end - i,
        {
            let ghost o = out@;
            let (k, v) = self.node.lens(at, Ghost(i as int));
            out.push((copy(self.node.key(at, k, Ghost(i as int))), copy(self.node.val(at, k, v, Ghost(i as int)))));
            proof {
                assert(pairs_view(out@) =~= pairs_view(o).push((self.node.c@[i as int].k, self.node.c@[i as int].v)));
            }
            at = at + 4 + k + v;
            i += 1;
        }
        Batch { entries: out, next: self.next }
    }
}

/// The first leaf's part of a scan from `from`; also whether the leaf ends before `to`.
fn start(d: &Down, from: &[u8], to: Option<&[u8]>, Ghost(t): Ghost<Tree>, Ghost(m): Ghost<KvMap>) -> (r: ((usize, usize, usize), bool))
    requires
        d.leaf@.leaf,
        d.node.ok(),
        d.node.c@ == d.leaf@.cells,
        size(d.node.c@) <= CAP,
        cells_ok(true, d.node.c@, d.lo@, hiv(d.hi)),
        in_range(from@, d.lo@, hiv(d.hi)),
        agree(t, d.leaf@, d.lo@, hiv(d.hi)),
        forall|k: Bytes, v: Bytes| #[trigger] has_kv(t, k, v) <==> m.contains_pair(k, v),
    ensures
        (r.0).0 <= (r.0).2 <= d.node.c@.len(),
        lies(d.node.c@, (r.0).0 as int, (r.0).1 as int),
        bulk(cut(d.node.c@, (r.0).0 as int, (r.0).2 as int)) <= CAP,
        !r.1 ==> is_scan(cut(d.node.c@, (r.0).0 as int, (r.0).2 as int), m, from@, opt_view(to)),
        r.1 ==> {
            &&& d.hi is Some
            &&& opt_view(to) matches Some(t) ==> lex_lt(d.hi->0@, t)
            &&& is_scan(cut(d.node.c@, (r.0).0 as int, (r.0).2 as int), m, from@, hiv(d.hi))
            &&& d.lo@ == from@ ==> bulk(cut(d.node.c@, (r.0).0 as int, (r.0).2 as int)) == size(d.node.c@)
        },
{
    if !more(&d.hi, to) {
        let e = range(&d.node, from, to, false);
        proof {
            lemma_scan(cut(d.node.c@, e.0 as int, e.2 as int), t, d.leaf@, m, d.lo@, hiv(d.hi), from@, opt_view(to));
        }
        return (e, false);
    }
    let e = range(&d.node, from, as_opt(&d.hi), true);
    proof {
        lemma_scan(cut(d.node.c@, e.0 as int, e.2 as int), t, d.leaf@, m, d.lo@, hiv(d.hi), from@, hiv(d.hi));
    }
    (e, true)
}

/// The batch from the leaf at `u`, when `[from, u)` holds nothing.
fn rest(d: Down, u: &[u8], Ghost(from): Ghost<Bytes>, to: Option<&[u8]>, Ghost(t): Ghost<Tree>, Ghost(m): Ghost<KvMap>) -> (b: Span)
    requires
        d.leaf@.leaf,
        d.node.ok(),
        d.node.c@ == d.leaf@.cells,
        MIN_FILL <= size(d.node.c@) <= CAP,
        cells_ok(true, d.node.c@, u@, hiv(d.hi)),
        d.lo@ == u@,
        in_range(u@, u@, hiv(d.hi)),
        agree(t, d.leaf@, u@, hiv(d.hi)),
        forall|k: Bytes, v: Bytes| #[trigger] has_kv(t, k, v) <==> m.contains_pair(k, v),
        is_scan(Seq::empty(), m, from, Some(u@)),
        lex_lt(from, u@),
    ensures
        b.ok(),
        is_scan(b@, m, from, upto(b.next, opt_view(to))),
        b.next matches Some(n) ==> {
            &&& b@.len() > 0
            &&& lex_lt(from, n@)
            &&& opt_view(to) matches Some(t) ==> lex_lt(n@, t)
            &&& Some(n@) == hiv(d.hi)
            &&& bulk(b@) >= MIN_FILL
        },
        bulk(b@) <= CAP,
{
    if more(&d.hi, to) {
        let e = range(&d.node, u, as_opt(&d.hi), true);
        proof {
            lemma_scan(cut(d.node.c@, e.0 as int, e.2 as int), t, d.leaf@, m, u@, hiv(d.hi), u@, hiv(d.hi));
            lemma_scan_from(cut(d.node.c@, e.0 as int, e.2 as int), m, from, u@, hiv(d.hi));
            lemma_lex_trans(from, u@, d.hi->0@);
            assert(bulk(Seq::<(Bytes, Bytes)>::empty()) == 0);
        }
        Span { node: d.node, i: e.0, at: e.1, end: e.2, next: d.hi }
    } else {
        let e = range(&d.node, u, to, false);
        proof {
            lemma_scan(cut(d.node.c@, e.0 as int, e.2 as int), t, d.leaf@, m, u@, hiv(d.hi), u@, opt_view(to));
            lemma_scan_from(cut(d.node.c@, e.0 as int, e.2 as int), m, from, u@, opt_view(to));
        }
        Span { node: d.node, i: e.0, at: e.1, end: e.2, next: None }
    }
}

// The root.

proof fn lemma_grow_kv(ts: Seq<Tree>, n: u64, t: Tree, k: Bytes, v: Bytes)
    requires
        ts.len() == 2,
        !t.leaf,
        t.kids == seq![Tree { id: n, ..ts[0] }, ts[1]],
    ensures
        has_kv(t, k, v) <==> fhas_kv(ts, k, v),
{
    let (a, b) = (t.kids[0], ts[0]);
    assert(a.leaf == b.leaf && a.cells == b.cells && a.kids == b.kids);
    assert(has_kv(a, k, v) <==> nhas_kv(a.leaf, a.cells, a.kids, k, v));
    assert(has_kv(b, k, v) <==> nhas_kv(b.leaf, b.cells, b.kids, k, v));
    if has_kv(t, k, v) {
        let i = choose|i: int| 0 <= i < t.kids.len() && has_kv(#[trigger] t.kids[i], k, v);
        assert(has_kv(ts[i], k, v));
    }
    if fhas_kv(ts, k, v) {
        let i = choose|i: int| 0 <= i < ts.len() && has_kv(#[trigger] ts[i], k, v);
        assert(has_kv(t.kids[i], k, v));
    }
}

/// `t`'s own page copied to a fresh page `n`.
proof fn lemma_moved(t: Tree, n: u64, p0: Pages, p1: Pages)
    requires
        stored(t, p0),
        !p0.contains_key(n),
        p1.contains_key(n),
        p1[n] == p0[t.id],
        forall|x: u64| #[trigger] p0.contains_key(x) && x != t.id ==> same(p0, p1, x),
    ensures
        stored(Tree { id: n, ..t }, p1),
{
    assert forall|x: u64| #[trigger] fhas(t.kids, x) implies same(p0, p1, x) && x != n by {
        lemma_fowned(t.kids, p0, x);
    }
    lemma_part_stored(t.kids, 0, t.kids.len() as int, p0, p1);
    assert(t.kids.subrange(0, t.kids.len() as int) =~= t.kids);
}

/// `t` moved to page `n`, its content copied there.
proof fn lemma_grow(ts: Seq<Tree>, k: Bytes, n: u64, p0: Pages, p1: Pages, h: nat) -> (t: Tree)
    requires
        ts.len() == 2,
        fstored(ts, p0),
        !p0.contains_key(n),
        wf(ts[0], h, Seq::empty(), Some(k), true),
        wf(ts[1], h, k, None, true),
        lex_lt(Seq::empty(), k),
        k.len() <= MAX_KEY,
        ({
            let c = seq![CellV { k: Seq::empty(), v: ptr(n) }, CellV { k, v: ptr(ts[1].id) }];
            p1 == p0.insert(n, p0[ts[0].id]).insert(ts[0].id, enc(false, c))
        }),
    ensures
        t.id == ts[0].id,
        !t.leaf,
        t.cells.len() == 2,
        wf(t, h + 1, Seq::empty(), None, false),
        stored(t, p1),
        step(p0, p1, fof(ts), of(t)),
        forall|k: Bytes, v: Bytes| #[trigger] has_kv(t, k, v) <==> fhas_kv(ts, k, v),
{
    let c = seq![CellV { k: Seq::empty(), v: ptr(n) }, CellV { k, v: ptr(ts[1].id) }];
    let a = Tree { id: n, ..ts[0] };
    let kids = seq![a, ts[1]];
    let t = Tree { id: ts[0].id, leaf: false, cells: c, kids };
    assert(a == (Tree { id: n, ..ts[0] }));
    assert(t.kids =~= seq![Tree { id: n, ..ts[0] }, ts[1]]);
    lemma_grow_wf(ts, k, n, h, t);
    assert(stored(ts[0], p0) && stored(ts[1], p0));
    let root = t.id;
    assert forall|x: u64| #[trigger] has(ts[1], x) implies same(p0, p1, x) && x != n && x != root by {
        lemma_owned(ts[1], p0, x);
        assert(has(ts[0], root));
        assert(!(has(ts[0], x) && has(ts[1], x)));
    }
    lemma_moved(ts[0], n, p0, p1);
    assert(has(ts[0], root));
    lemma_owned(ts[0], p0, root);
    lemma_stored_frame(ts[1], p0, p1);
    assert forall|x: u64| #[trigger] has(a, x) <==> x == n || fhas(ts[0].kids, x) by {
        lemma_has(a, x);
    }
    assert(disjoint(kids)) by {
        assert forall|i: int, j: int, x: u64| #![trigger has(kids[i], x), has(kids[j], x)] 0 <= i < j < kids.len()
            implies !(has(kids[i], x) && has(kids[j], x)) by {
            assert(i == 0 && j == 1);
            if has(a, x) && has(ts[1], x) {
                assert(fhas(ts[0].kids, x));
                lemma_has(ts[0], x);
                assert(has(ts[0], x) && has(ts[1], x));
            }
        }
    }
    assert forall|i: int| 0 <= i < kids.len() implies stored(#[trigger] kids[i], p1) by {
        assert(i == 0 || i == 1);
    }
    lemma_fhas2(kids, root);
    assert(stored(t, p1));
    let (f, g) = (fof(ts), of(t));
    assert forall|x: u64| #[trigger] g(x) <==> x == n || f(x) by {
        lemma_has(t, x);
        lemma_fhas2(kids, x);
        lemma_fhas2(ts, x);
        lemma_has(ts[0], x);
        assert(has(a, x) <==> x == n || fhas(ts[0].kids, x));
    }
    assert forall|x: u64| #[trigger] f(x) implies p0.contains_key(x) by {
        lemma_fowned(ts, p0, x);
    }
    assert(f(root)) by {
        assert(has(ts[0], root));
    }
    assert forall|k: Bytes, v: Bytes| #[trigger] has_kv(t, k, v) <==> fhas_kv(ts, k, v) by {
        lemma_grow_kv(ts, n, t, k, v);
    }
    t
}

proof fn lemma_grow_wf(ts: Seq<Tree>, k: Bytes, n: u64, h: nat, t: Tree)
    requires
        ts.len() == 2,
        wf(ts[0], h, Seq::empty(), Some(k), true),
        wf(ts[1], h, k, None, true),
        lex_lt(Seq::empty(), k),
        k.len() <= MAX_KEY,
        t.cells == seq![CellV { k: Seq::empty(), v: ptr(n) }, CellV { k, v: ptr(ts[1].id) }],
        t.kids == seq![Tree { id: n, ..ts[0] }, ts[1]],
        !t.leaf,
    ensures
        wf(t, h + 1, Seq::empty(), None, false),
        size(t.cells) <= CAP,
{
    let c = t.cells;
    lemma_le_len(n as nat, 8);
    lemma_le_len(ts[1].id as nat, 8);
    assert(c =~= seq![c[0]] + seq![c[1]]);
    lemma_size_add(seq![c[0]], seq![c[1]]);
    lemma_size_one(c[0]);
    lemma_size_one(c[1]);
    lemma_wf(ts[0], h, Seq::empty(), Some(k), true);
    lemma_wf(t.kids[0], h, Seq::empty(), Some(k), true);
    assert(kid_ok(c, t.kids, 0, h, None));
    assert(kid_ok(c, t.kids, 1, h, None));
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] kid_ok(c, t.kids, i, h, None) by {
        assert(i == 0 || i == 1);
    }
    lemma_wf(t, h + 1, Seq::empty(), None, false);
}

/// The root was cut in two: its left part moves to a fresh page, and a new root above both takes its page.
fn grow<S: PageStore>(store: &mut S, root: u64, k: Vec<u8>, id2: u64, Ghost(ts): Ghost<Seq<Tree>>, Ghost(h): Ghost<nat>) -> (r: Result<Ghost<Tree>, S::Err>)
    requires
        old(store).wf(),
        ts.len() == 2,
        fstored(ts, old(store).pages()),
        ts[0].id == root,
        ts[1].id == id2,
        wf(ts[0], h, Seq::empty(), Some(k@), true),
        wf(ts[1], h, k@, None, true),
        lex_lt(Seq::empty(), k@),
        k@.len() <= MAX_KEY,
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() <= old(store).reads() + 1,
        final(store).writes() <= old(store).writes() + 3,
        r is Err ==> kept(old(store).pages(), final(store).pages(), fof(ts)),
        r matches Ok(t) ==> {
            &&& t@.id == root
            &&& !t@.leaf
            &&& t@.cells.len() == 2
            &&& wf(t@, h + 1, Seq::empty(), None, false)
            &&& stored(t@, final(store).pages())
            &&& step(old(store).pages(), final(store).pages(), fof(ts), of(t@))
            &&& forall|k: Bytes, v: Bytes| #[trigger] has_kv(t@, k, v) <==> fhas_kv(ts, k, v)
        },
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    let ghost p0 = store.pages();
    proof {
        assert(stored(ts[0], p0));
        assert(has(ts[0], root));
        lemma_wf(ts[0], h, Seq::empty(), Some(k@), true);
        lemma_enc(ts[0].leaf, ts[0].cells);
    }
    let page = store.read(root)?;
    let n = store.alloc()?;
    let ghost p1 = store.pages();
    let ghost a = |x: u64| x == root || x == n;
    match store.write(n, copy(page.as_slice())) {
        Err(e) => {
            proof {
                lemma_kept_but(p1, store.pages(), n, a);
                lemma_kept_via(p0, p1, store.pages(), fof(ts), a);
            }
            return Err(e);
        },
        Ok(_) => {},
    }
    let ghost p2 = store.pages();
    let ghost k0 = k@;
    let mut c = Cells::new();
    c.push(Cell { k: Vec::new(), v: ptr_of(n) });
    c.push(Cell { k, v: ptr_of(id2) });
    let ghost cv = seq![CellV { k: Seq::empty(), v: ptr(n) }, CellV { k: k0, v: ptr(id2) }];
    let ghost nt = Tree { id: root, leaf: false, cells: cv, kids: seq![Tree { id: n, ..ts[0] }, ts[1]] };
    proof {
        assert(c@ =~= cv);
        lemma_grow_wf(ts, k0, n, h, nt);
    }
    let b = encode(false, &c);
    match store.write(root, b) {
        Err(e) => {
            proof {
                assert(p2.remove(n) =~= p1.remove(n));
                lemma_kept_but2(p1, p2, store.pages(), n, root, a);
                lemma_kept_via(p0, p1, store.pages(), fof(ts), a);
            }
            return Err(e);
        },
        Ok(_) => {},
    }
    let ghost t;
    proof {
        assert(store.pages() =~= p0.insert(n, p0[root]).insert(root, enc(false, cv)));
        t = lemma_grow(ts, k0, n, p0, store.pages(), h);
    }
    Ok(Ghost(t))
}

/// `u`, the only child of the root `t`, takes the root's page.
proof fn lemma_shrink(t: Tree, u: Tree, p0: Pages, p1: Pages) -> (r: Tree)
    requires
        stored(t, p0),
        t.kids.len() == 1,
        t.kids[0] == u,
        !t.leaf,
        p1 == p0.insert(t.id, p0[u.id]).remove(u.id),
    ensures
        r == (Tree { id: t.id, ..u }),
        stored(r, p1),
        step(p0, p1, of(t), of(r)),
        forall|k: Bytes, v: Bytes| #[trigger] has_kv(r, k, v) <==> has_kv(t, k, v),
{
    let r = Tree { id: t.id, ..u };
    assert(stored(t.kids[0], p0));
    assert(has(t.kids[0], u.id));
    assert(t.id != u.id);
    assert forall|x: u64| #[trigger] fhas(t.kids, x) <==> has(u, x) by {
        if has(u, x) {
            assert(has(t.kids[0], x));
        }
    }
    assert(!fhas(t.kids, t.id));
    assert(has(u, t.id) == false);
    lemma_has(u, t.id);
    assert forall|x: u64| #[trigger] fhas(u.kids, x) implies same(p0, p1, x) by {
        lemma_fowned(u.kids, p0, x);
        lemma_has(u, x);
    }
    lemma_part_stored(u.kids, 0, u.kids.len() as int, p0, p1);
    assert(u.kids.subrange(0, u.kids.len() as int) =~= u.kids);
    assert(stored(r, p1));
    let (a, b) = (of(t), of(r));
    assert forall|x: u64| #[trigger] a(x) <==> x == t.id || x == u.id || fhas(u.kids, x) by {
        lemma_has(t, x);
        lemma_has(u, x);
        assert(fhas(t.kids, x) <==> has(u, x));
    }
    assert forall|x: u64| #[trigger] b(x) <==> x == t.id || fhas(u.kids, x) by {
        lemma_has(r, x);
    }
    assert forall|x: u64| #[trigger] b(x) implies p1.contains_key(x) && a(x) by {}
    assert forall|k: Bytes, v: Bytes| #[trigger] has_kv(r, k, v) <==> has_kv(t, k, v) by {
        assert(has_kv(r, k, v) <==> has_kv(u, k, v));
        if has_kv(u, k, v) {
            assert(has_kv(t.kids[0], k, v));
        }
    }
    r
}

/// The root has one child left: the child takes the root's page.
fn shrink<S: PageStore>(store: &mut S, root: u64, c: &Cells, Ghost(t): Ghost<Tree>, Ghost(h): Ghost<nat>) -> (r: Result<Ghost<Tree>, S::Err>)
    requires
        old(store).wf(),
        stored(t, old(store).pages()),
        wf(t, h, Seq::empty(), None, false),
        !t.leaf,
        root == t.id,
        c@ == t.cells,
        c@.len() == 1,
    ensures
        final(store).wf(),
        final(store).base() == old(store).base(),
        final(store).reads() <= old(store).reads() + 1,
        final(store).writes() <= old(store).writes() + 2,
        r is Err ==> kept(old(store).pages(), final(store).pages(), of(t)),
        r matches Ok(u) ==> {
            &&& h > 0
            &&& u@.id == t.id
            &&& !u@.leaf ==> u@.cells.len() >= 2
            &&& wf(u@, (h - 1) as nat, Seq::empty(), None, false)
            &&& stored(u@, final(store).pages())
            &&& step(old(store).pages(), final(store).pages(), of(t), of(u@))
            &&& forall|k: Bytes, v: Bytes| #[trigger] has_kv(u@, k, v) <==> has_kv(t, k, v)
        },
        r is Err ==> S::faulty(old(store).base()) || final(store).full(),
{
    let ghost p0 = store.pages();
    let ghost u = t.kids[0];
    let ghost g = (h - 1) as nat;
    proof {
        lemma_wf(t, h, Seq::empty(), None, false);
        assert(kid_ok(t.cells, t.kids, 0, g, None));
        assert(c.v@[0]@ == t.cells[0]);
        assert(stored(t.kids[0], p0));
        assert(has(t.kids[0], u.id));
        assert(has(t, u.id));
        assert(fhas(t.kids, u.id));
        lemma_wf(u, g, Seq::empty(), None, true);
        lemma_wf(Tree { id: t.id, ..u }, g, Seq::empty(), None, false);
        lemma_enc(u.leaf, u.cells);
        if !u.leaf && u.cells.len() < 2 {
            assert(cell_ok(false, u.cells[0]));
            assert(u.cells =~= seq![u.cells[0]]);
            lemma_size_one(u.cells[0]);
        }
    }
    let kid = ptr_get(&c.v[0].v, Ghost(u.id));
    let page = store.read(kid)?;
    match store.write(root, copy(page.as_slice())) {
        Err(e) => {
            proof {
                lemma_kept_but(p0, store.pages(), root, of(t));
            }
            return Err(e);
        },
        Ok(_) => {},
    }
    let ghost p1 = store.pages();
    match store.free(kid) {
        Err(e) => {
            proof {
                assert(p1.remove(root) =~= p0.remove(root));
                lemma_kept_but2(p0, p1, store.pages(), root, kid, of(t));
            }
            return Err(e);
        },
        Ok(_) => {},
    }
    let ghost r;
    proof {
        r = lemma_shrink(t, u, p0, store.pages());
    }
    Ok(Ghost(r))
}

/// The new tree is the handle's new state.
proof fn lemma_install(x: Job, p1: Pages, p2: Pages, ts: Seq<Tree>, t: Tree, h: nat, m: KvMap, foot: Set<u64>) -> (foot2: Set<u64>)
    requires
        rooted(x.t, x.h, x.p, x.t.id, m, foot),
        step(x.p, p1, of(x.t), fof(ts)),
        step(p1, p2, fof(ts), of(t)),
        forall|k: Bytes, v: Bytes| #[trigger] fhas_kv(ts, k, v) <==> x.after(k, v),
        forall|k: Bytes, v: Bytes| #[trigger] has_kv(t, k, v) <==> fhas_kv(ts, k, v),
        t.id == x.t.id,
        wf(t, h, Seq::empty(), None, false),
        !t.leaf ==> t.cells.len() >= 2,
        stored(t, p2),
    ensures
        foot2 == p2.dom().difference(x.p.dom().difference(foot)),
        holds(p2, x.t.id, apply1(m, (x.key, x.val)), foot2),
        step(x.p, p2, inset(foot), inset(foot2)),
{
    let foot2 = p2.dom().difference(x.p.dom().difference(foot));
    let m2 = apply1(m, (x.key, x.val));
    lemma_step_trans(x.p, p1, p2, of(x.t), fof(ts), of(t));
    let (a, b) = (of(x.t), of(t));
    assert forall|q: u64| #[trigger] has(t, q) <==> foot2.contains(q) by {
        assert(has(x.t, q) <==> foot.contains(q));
        assert(b(q) == has(t, q));
        assert(p2.contains_key(q) ==> b(q) || (x.p.contains_key(q) && !a(q)));
    }
    let (a2, b2) = (inset(foot), inset(foot2));
    assert forall|q: u64| #[trigger] a2(q) <==> a(q) by {
        assert(has(x.t, q) <==> foot.contains(q));
    }
    assert forall|q: u64| #[trigger] b2(q) <==> b(q) by {
        assert(has(t, q) <==> foot2.contains(q));
    }
    lemma_step_ext(x.p, p2, a, b, a2, b2);
    assert forall|k: Bytes, v: Bytes| #[trigger] has_kv(t, k, v) <==> m2.contains_pair(k, v) by {
        assert(has_kv(t, k, v) <==> fhas_kv(ts, k, v));
        assert(fhas_kv(ts, k, v) <==> x.after(k, v));
        assert(has_kv(x.t, k, v) <==> m.contains_pair(k, v));
    }
    assert(rooted(t, h, p2, x.t.id, m2, foot2));
    foot2
}

/// `m[k]`, if any.
pub open spec fn lookup(m: KvMap, k: Bytes) -> Option<Bytes> {
    if m.contains_key(k) {
        Some(m[k])
    } else {
        None
    }
}

/// A tree none of whose pages changed is as it was: trees with disjoint `foot`s share a store.
pub proof fn lemma_frame(p0: Pages, p1: Pages, root: u64, m: KvMap, foot: Set<u64>)
    requires
        holds(p0, root, m, foot),
        forall|x: u64| #[trigger] foot.contains(x) ==> same(p0, p1, x),
    ensures
        holds(p1, root, m, foot),
{
    let (t, h) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, p0, root, m, foot);
    assert forall|x: u64| #[trigger] has(t, x) implies same(p0, p1, x) by {
        assert(foot.contains(x));
    }
    lemma_stored_frame(t, p0, p1);
    assert(rooted(t, h, p1, root, m, foot));
}

/// The pages a tree owns are there.
pub proof fn lemma_foot(p: Pages, root: u64, m: KvMap, foot: Set<u64>)
    requires
        holds(p, root, m, foot),
    ensures
        forall|x: u64| #[trigger] foot.contains(x) ==> p.contains_key(x),
{
    let (t, h) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, p, root, m, foot);
    assert forall|x: u64| #[trigger] foot.contains(x) implies p.contains_key(x) by {
        assert(has(t, x));
        lemma_owned(t, p, x);
    }
}

proof fn lemma_leaf_at(t: Tree, h: nat, p: Pages, root: u64, m: KvMap, foot: Set<u64>, k: Bytes)
    requires
        rooted(t, h, p, root, m, foot),
        leaf_at(p, root, m, foot, k),
    ensures
        starts(t, k),
{
    let (t1, h1) = choose|t1: Tree, h1: nat| #[trigger] rooted(t1, h1, p, root, m, foot) && starts(t1, k);
    lemma_same_tree(t, t1, h, h1, Seq::empty(), Seq::empty(), None, None, false, p);
}

/// The same pages hold the same tree.
proof fn lemma_same_tree(a: Tree, b: Tree, ha: nat, hb: nat, la: Bytes, lb: Bytes, ea: Option<Bytes>, eb: Option<Bytes>, full: bool, p: Pages)
    requires
        a.id == b.id,
        stored(a, p),
        stored(b, p),
        wf(a, ha, la, ea, full),
        wf(b, hb, lb, eb, full),
    ensures
        a == b,
    decreases ha,
{
    lemma_wf(a, ha, la, ea, full);
    lemma_wf(b, hb, lb, eb, full);
    lemma_enc_inj(a.leaf, a.cells, b.leaf, b.cells);
    let c = a.cells;
    if ha > 0 {
        let (ga, gb) = ((ha - 1) as nat, (hb - 1) as nat);
        assert forall|i: int| 0 <= i < c.len() implies a.kids[i] == b.kids[i] by {
            assert(kid_ok(c, a.kids, i, ga, ea));
            assert(kid_ok(c, b.kids, i, gb, eb));
            let (x, y) = (a.kids[i], b.kids[i]);
            lemma_p256();
            lemma_le_inj(x.id as nat, y.id as nat, 8);
            assert(stored(a.kids[i], p) && stored(b.kids[i], p));
            lemma_same_tree(x, y, ga, gb, c[i].k, c[i].k, end(c, i, ea), end(c, i, eb), true, p);
        }
    }
    assert(a.kids =~= b.kids);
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
    let (a, ha) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, p, root, m1, foot1);
    let (b, hb) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, p, root, m2, foot2);
    lemma_same_tree(a, b, ha, hb, Seq::empty(), Seq::empty(), None, None, false, p);
    assert forall|x: u64| foot1.contains(x) <==> foot2.contains(x) by {
        assert(has(a, x) <==> foot1.contains(x));
        assert(has(b, x) <==> foot2.contains(x));
    }
    assert(foot1 =~= foot2);
    assert forall|k: Bytes, v: Bytes| #[trigger] m1.contains_pair(k, v) <==> m2.contains_pair(k, v) by {
        assert(has_kv(a, k, v) <==> m1.contains_pair(k, v));
        assert(has_kv(b, k, v) <==> m2.contains_pair(k, v));
    }
    assert forall|k: Bytes| m1.contains_key(k) <==> m2.contains_key(k) by {
        if m1.contains_key(k) {
            assert(m1.contains_pair(k, m1[k]));
            assert(m2.contains_pair(k, m1[k]));
        }
        if m2.contains_key(k) {
            assert(m2.contains_pair(k, m2[k]));
            assert(m1.contains_pair(k, m2[k]));
        }
    }
    assert forall|k: Bytes| #[trigger] m1.contains_key(k) implies m1[k] == m2[k] by {
        assert(m1.contains_pair(k, m1[k]));
        assert(m2.contains_pair(k, m1[k]));
    }
    assert(m1 =~= m2);
}

impl BTree {
    pub open spec fn inv(&self, p: Pages) -> bool {
        holds(p, self.root, self.m@, self.foot@)
    }

    /// The entries.
    pub open spec fn view(&self) -> KvMap {
        self.m@
    }

    /// An empty tree on a fresh page.
    pub fn create<S: PageStore>(store: &mut S) -> (r: Result<BTree, S::Err>)
        requires
            old(store).wf(),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).reads() == old(store).reads(),
            final(store).writes() <= old(store).writes() + 2,
            r matches Ok(b) ==> {
                &&& b.inv(final(store).pages())
                &&& b@ == KvMap::empty()
                &&& step(old(store).pages(), final(store).pages(), |x: u64| false, inset(b.foot@))
            },
            r is Err ==> kept(old(store).pages(), final(store).pages(), |x: u64| false),
            r is Err ==> S::faulty(old(store).base()) || final(store).full(),
    {
        let ghost p0 = store.pages();
        let root = store.alloc()?;
        let ghost p1 = store.pages();
        let c = Cells::new();
        assert(size(c@) == 0);
        let b = encode(true, &c);
        match store.write(root, b) {
            Err(e) => {
                proof {
                    let a = |x: u64| x == root;
                    lemma_kept_but(p1, store.pages(), root, a);
                    lemma_kept_via(p0, p1, store.pages(), |x: u64| false, a);
                }
                return Err(e);
            },
            Ok(_) => {},
        }
        let ghost foot = Set::<u64>::empty().insert(root);
        proof {
            let t = Tree { id: root, leaf: true, cells: c@, kids: Seq::empty() };
            assert(rooted(t, 0, store.pages(), root, KvMap::empty(), foot));
        }
        Ok(BTree { root, m: Ghost(KvMap::empty()), foot: Ghost(foot) })
    }

    /// The handle of a tree known to be there, e.g. after recovery.
    pub fn open(root: u64, Ghost(p): Ghost<Pages>, Ghost(m): Ghost<KvMap>, Ghost(foot): Ghost<Set<u64>>) -> (b: BTree)
        requires
            holds(p, root, m, foot),
        ensures
            b.inv(p),
            b.root == root,
            b@ == m,
            b.foot@ == foot,
    {
        BTree { root, m: Ghost(m), foot: Ghost(foot) }
    }

    /// A copy, taken when a batch begins. If the batch is dropped later (a call failed, or the commit was refused), its pages are
    /// those of the start again, and so this handle is valid while the current one, which has seen the batch's earlier
    /// calls, is not. At run time the two are equal: the root never moves.
    pub fn save(&self) -> (b: BTree)
        ensures
            b == *self,
    {
        BTree { root: self.root, m: Ghost(self.m@), foot: Ghost(self.foot@) }
    }

    pub fn get<S: PageStore>(&self, store: &mut S, key: &[u8]) -> (r: Result<Option<Vec<u8>>, S::Err>)
        requires
            old(store).wf(),
            self.inv(old(store).pages()),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).pages() == old(store).pages(),
            final(store).reads() <= old(store).reads() + lg(self@.len()) + 1,
            final(store).writes() == old(store).writes(),
            r matches Ok(v) ==> hiv(v) == lookup(self@, key@),
            r is Err ==> S::faulty(old(store).base()),
    {
        let ghost (t, h) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, store.pages(), self.root, self.m@, self.foot@);
        proof {
            lemma_height(t, h, store.pages(), self.root, self.m@, self.foot@);
            lemma_empty_least(key@);
        }
        let d = descend(store, self.root, key, None, Ghost(t), Ghost(h), Ghost(Seq::empty()), Ghost(false))?;
        let ghost c = d.node.c@;
        if let Some((at, i)) = d.node.hit(key) {
            let ghost i = i@;
            let (k, n) = d.node.lens(at, Ghost(i));
            let v = copy(d.node.val(at, k, n, Ghost(i)));
            proof {
                assert(c[i] == (CellV { k: key@, v: v@ }));
                assert(has_kv(d.leaf@, key@, v@));
                assert(has_kv(t, key@, v@));
            }
            Ok(Some(v))
        } else {
            proof {
                if self@.contains_key(key@) {
                    let v = self@[key@];
                    assert(self@.contains_pair(key@, v));
                    assert(has_kv(t, key@, v));
                    assert(has_kv(d.leaf@, key@, v));
                    let m = choose|m: int| 0 <= m < c.len() && #[trigger] c[m] == (CellV { k: key@, v });
                    assert(c[m].k == key@);
                }
            }
            Ok(None)
        }
    }

    /// The first entries of `[from, to)`, at most a page of them. Where a batch with a `next` starts at a leaf's start, as every
    /// one after the first of a scan does, it has all of that leaf, at least `MIN_FILL` bytes: a scan of `b` bytes of
    /// entries takes at most `b / MIN_FILL + 2` batches.
    pub fn span<S: PageStore>(&self, store: &mut S, from: &[u8], to: Option<&[u8]>) -> (r: Result<Span, S::Err>)
        requires
            old(store).wf(),
            self.inv(old(store).pages()),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).pages() == old(store).pages(),
            final(store).reads() <= old(store).reads() + 2 * lg(self@.len()) + 2,
            final(store).writes() == old(store).writes(),
            r matches Ok(b) ==> {
                &&& b.ok()
                &&& is_scan(b@, self@, from@, upto(b.next, opt_view(to)))
                &&& b.next matches Some(n) ==> {
                    &&& b@.len() > 0
                    &&& lex_lt(from@, n@)
                    &&& opt_view(to) matches Some(t) ==> lex_lt(n@, t)
                    &&& leaf_at(old(store).pages(), self.root, self.m@, self.foot@, n@)
                    &&& leaf_at(old(store).pages(), self.root, self.m@, self.foot@, from@) ==> bulk(b@) >= MIN_FILL
                }
                &&& bulk(b@) <= CAP
            },
            r is Err ==> S::faulty(old(store).base()),
    {
        let ghost p = store.pages();
        let ghost (t, h) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, p, self.root, self.m@, self.foot@);
        proof {
            lemma_height(t, h, p, self.root, self.m@, self.foot@);
            lemma_empty_least(from@);
            assert(bulk(Seq::<(Bytes, Bytes)>::empty()) == 0);
            if leaf_at(p, self.root, self.m@, self.foot@, from@) {
                lemma_leaf_at(t, h, p, self.root, self.m@, self.foot@, from@);
            }
        }
        let d = descend(store, self.root, from, None, Ghost(t), Ghost(h), Ghost(Seq::empty()), Ghost(false))?;
        let ((i, at, end), on) = start(&d, from, to, Ghost(t), Ghost(self@));
        if !on {
            return Ok(Span { node: d.node, i, at, end, next: None });
        }
        proof {
            assert(leaf_at(p, self.root, self.m@, self.foot@, d.hi->0@));
        }
        if i < end {
            return Ok(Span { node: d.node, i, at, end, next: d.hi });
        }
        let ghost none = cut(d.node.c@, i as int, end as int);
        let (node, hi, sib, nt, nh) = (d.node, d.hi, d.sib, d.nt, d.nh);
        match (hi, sib) {
            (Some(u), Some((nid, e))) => {
                let d2 = descend(store, nid, u.as_slice(), e, nt, nh, Ghost(u@), Ghost(true))?;
                proof {
                    lemma_agree_trans(t, nt@, d2.leaf@, u@, hiv(e), hiv(d2.hi));
                    assert(none =~= Seq::empty());
                }
                Ok(rest(d2, u.as_slice(), Ghost(from@), to, Ghost(t), Ghost(self@)))
            },
            _ => Ok(Span { node, i, at, end, next: None }),
        }
    }

    /// `span`, copied out.
    pub fn scan<S: PageStore>(&self, store: &mut S, from: &[u8], to: Option<&[u8]>) -> (r: Result<Batch, S::Err>)
        requires
            old(store).wf(),
            self.inv(old(store).pages()),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).pages() == old(store).pages(),
            final(store).reads() <= old(store).reads() + 2 * lg(self@.len()) + 2,
            final(store).writes() == old(store).writes(),
            r matches Ok(b) ==> {
                &&& is_scan(pairs_view(b.entries@), self@, from@, upto(b.next, opt_view(to)))
                &&& b.next matches Some(n) ==> {
                    &&& b.entries@.len() > 0
                    &&& lex_lt(from@, n@)
                    &&& opt_view(to) matches Some(t) ==> lex_lt(n@, t)
                    &&& leaf_at(old(store).pages(), self.root, self.m@, self.foot@, n@)
                    &&& leaf_at(old(store).pages(), self.root, self.m@, self.foot@, from@) ==> bulk(pairs_view(b.entries@)) >= MIN_FILL
                }
                &&& bulk(pairs_view(b.entries@)) <= CAP
            },
            r is Err ==> S::faulty(old(store).base()),
    {
        Ok(self.span(store, from, to)?.copies())
    }

    #[allow(unused_variables)]
    fn modify<S: PageStore>(&mut self, store: &mut S, key: &[u8], val: Option<Vec<u8>>) -> (r: Result<Option<Vec<u8>>, S::Err>)
        requires
            old(store).wf(),
            old(self).inv(old(store).pages()),
            opt(val) matches Some(v) ==> fits(key@, v),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).reads() <= old(store).reads() + 2 * lg(old(self)@.len()) + 2,
            final(store).writes() <= old(store).writes() + 5 * lg(old(self)@.len()) + 6,
            r matches Ok(v) ==> {
                &&& hiv(v) == lookup(old(self)@, key@)
                &&& final(self).inv(final(store).pages())
                &&& final(self)@ == apply1(old(self)@, (key@, opt(val)))
                &&& final(self).root == old(self).root
                &&& step(old(store).pages(), final(store).pages(), inset(old(self).foot@), inset(final(self).foot@))
            },
            r is Err ==> *final(self) == *old(self) && kept(old(store).pages(), final(store).pages(), inset(old(self).foot@)),
            r is Err ==> S::faulty(old(store).base()) || final(store).full(),
    {
        let root = self.root;
        let ghost p0 = store.pages();
        let ghost (t, h) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, p0, root, self.m@, self.foot@);
        let ghost x = Job { t, h, lo: Seq::empty(), hi: None, p: p0, key: key@, val: opt(val) };
        let ghost (a, a2) = (of(t), inset(self.foot@));
        proof {
            lemma_height(t, h, p0, root, self.m@, self.foot@);
            lemma_empty_least(key@);
            assert forall|q: u64| #[trigger] a2(q) <==> a(q) by {
                assert(has(t, q) <==> self.foot@.contains(q));
            }
        }
        let up = match update(store, root, key, val, Ghost(x)) {
            Err(e) => {
                assert(kept(p0, store.pages(), a2));
                return Err(e);
            },
            Ok(up) => up,
        };
        let ghost p1 = store.pages();
        let (prev, leaf, out, ts) = (up.prev, up.leaf, up.out, up.ts);
        proof {
            lemma_prev(x, prev, self.m@);
        }
        let ghost nt: Tree;
        let ghost nh: nat;
        match out {
            Out::Two { k, id: id2, m: _ } => {
                match grow(store, root, k, id2, ts, Ghost(h)) {
                    Err(e) => {
                        proof {
                            lemma_kept_trans(p0, p1, store.pages(), a, fof(ts@), fof(ts@));
                            assert(kept(p0, store.pages(), a2));
                        }
                        return Err(e);
                    },
                    Ok(t2) => {
                        proof {
                            nt = t2@;
                            nh = h + 1;
                        }
                    },
                }
            },
            Out::One(u) => {
                let ghost one = ts@[0];
                proof {
                    lemma_single(ts@);
                    lemma_wf(one, h, Seq::empty(), None, false);
                    lemma_wf(t, h, Seq::empty(), None, false);
                    if !one.leaf && one.cells.len() < 2 && size(one.cells) >= MIN_FILL {
                        assert(cell_ok(false, one.cells[0]));
                        assert(one.cells =~= seq![one.cells[0]]);
                        lemma_size_one(one.cells[0]);
                    }
                }
                let small = match &u {
                    Some(c) => !leaf && c.len() == 1,
                    None => false,
                };
                if small {
                    if let Some(c) = u {
                        match shrink(store, root, &c, Ghost(one), Ghost(h)) {
                            Err(e) => {
                                proof {
                                    lemma_kept_trans(p0, p1, store.pages(), a, fof(ts@), of(one));
                                    assert(kept(p0, store.pages(), a2));
                                }
                                return Err(e);
                            },
                            Ok(t2) => {
                                proof {
                                    nt = t2@;
                                    nh = (h - 1) as nat;
                                    lemma_step_ext(p1, store.pages(), of(one), of(nt), fof(ts@), of(nt));
                                }
                            },
                        }
                    } else {
                        proof {
                            assert(false);
                            nt = one;
                            nh = h;
                        }
                    }
                } else {
                    proof {
                        nt = one;
                        nh = h;
                        lemma_step_self(ts@, one, p1);
                    }
                }
            },
        }
        let ghost foot2;
        proof {
            foot2 = lemma_install(x, p1, store.pages(), ts@, nt, nh, self.m@, self.foot@);
        }
        self.m = Ghost(apply1(self.m@, (key@, x.val)));
        self.foot = Ghost(foot2);
        Ok(prev)
    }

    /// Sets `key` to `val`; returns the value it had.
    pub fn put<S: PageStore>(&mut self, store: &mut S, key: &[u8], val: Vec<u8>) -> (r: Result<Option<Vec<u8>>, Error<S::Err>>)
        requires
            old(store).wf(),
            old(self).inv(old(store).pages()),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).reads() <= old(store).reads() + 2 * lg(old(self)@.len()) + 2,
            final(store).writes() <= old(store).writes() + 5 * lg(old(self)@.len()) + 6,
            r matches Ok(v) ==> {
                &&& hiv(v) == lookup(old(self)@, key@)
                &&& final(self).inv(final(store).pages())
                &&& final(self)@ == old(self)@.insert(key@, val@)
                &&& final(self).root == old(self).root
                &&& step(old(store).pages(), final(store).pages(), inset(old(self).foot@), inset(final(self).foot@))
            },
            r is Err ==> *final(self) == *old(self) && kept(old(store).pages(), final(store).pages(), inset(old(self).foot@)),
            r matches Err(Error::TooBig) ==> !fits(key@, val@) && *final(store) == *old(store),
            !fits(key@, val@) ==> r matches Err(Error::TooBig),
            r matches Err(Error::Store(_)) ==> S::faulty(old(store).base()) || final(store).full(),
    {
        if key.len() > MAX_KEY || val.len() > MAX_ENTRY - key.len() {
            return Err(Error::TooBig);
        }
        match self.modify(store, key, Some(val)) {
            Ok(v) => Ok(v),
            Err(e) => Err(Error::Store(e)),
        }
    }

    /// Removes `key`; returns the value it had.
    pub fn delete<S: PageStore>(&mut self, store: &mut S, key: &[u8]) -> (r: Result<Option<Vec<u8>>, S::Err>)
        requires
            old(store).wf(),
            old(self).inv(old(store).pages()),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).reads() <= old(store).reads() + 2 * lg(old(self)@.len()) + 2,
            final(store).writes() <= old(store).writes() + 5 * lg(old(self)@.len()) + 6,
            r matches Ok(v) ==> {
                &&& hiv(v) == lookup(old(self)@, key@)
                &&& final(self).inv(final(store).pages())
                &&& final(self)@ == old(self)@.remove(key@)
                &&& final(self).root == old(self).root
                &&& step(old(store).pages(), final(store).pages(), inset(old(self).foot@), inset(final(self).foot@))
            },
            r is Err ==> *final(self) == *old(self) && kept(old(store).pages(), final(store).pages(), inset(old(self).foot@)),
            r is Err ==> S::faulty(old(store).base()) || final(store).full(),
    {
        self.modify(store, key, None)
    }

    /// Frees an empty tree's one page; the handle is then of no use. A tree with entries is emptied first, by `scan` and
    /// `delete`, each a bounded call; in one batch that writes every page of the tree, so a caller whose batches are bounded
    /// (the pager's log) spreads it over several.
    pub fn destroy<S: PageStore>(&self, store: &mut S) -> (r: Result<(), S::Err>)
        requires
            old(store).wf(),
            self.inv(old(store).pages()),
            self@ == KvMap::empty(),
        ensures
            final(store).wf(),
            final(store).base() == old(store).base(),
            final(store).reads() == old(store).reads(),
            final(store).writes() == old(store).writes() + 1,
            r is Ok ==> step(old(store).pages(), final(store).pages(), inset(self.foot@), |x: u64| false),
            r is Err ==> kept(old(store).pages(), final(store).pages(), inset(self.foot@)),
            r is Err ==> S::faulty(old(store).base()) || final(store).full(),
    {
        let ghost p0 = store.pages();
        proof {
            let (t, h) = choose|t: Tree, h: nat| #[trigger] rooted(t, h, p0, self.root, self.m@, self.foot@);
            lemma_height(t, h, p0, self.root, self.m@, self.foot@);
            lemma_wf(t, h, Seq::empty(), None, false);
            assert forall|q: u64| #[trigger] self.foot@.contains(q) <==> q == self.root by {
                lemma_has(t, q);
                assert(has(t, q) <==> self.foot@.contains(q));
            }
            assert(self.foot@.contains(self.root));
        }
        match store.free(self.root) {
            Ok(_) => Ok(()),
            Err(e) => {
                proof {
                    lemma_kept_but(p0, store.pages(), self.root, inset(self.foot@));
                }
                Err(e)
            },
        }
    }
}

proof fn lemma_prev(x: Job, prev: Option<Vec<u8>>, m: KvMap)
    requires
        x.was(prev),
        forall|k: Bytes, v: Bytes| #[trigger] has_kv(x.t, k, v) <==> m.contains_pair(k, v),
    ensures
        hiv(prev) == lookup(m, x.key),
{
    if m.contains_key(x.key) {
        assert(m.contains_pair(x.key, m[x.key]));
        assert(has_kv(x.t, x.key, m[x.key]));
    }
}

proof fn lemma_single(ts: Seq<Tree>)
    requires
        ts.len() == 1,
    ensures
        forall|x: u64| #[trigger] fof(ts)(x) <==> of(ts[0])(x),
        forall|x: u64| #[trigger] of(ts[0])(x) <==> fof(ts)(x),
        forall|k: Bytes, v: Bytes| #[trigger] fhas_kv(ts, k, v) <==> has_kv(ts[0], k, v),
        forall|k: Bytes, v: Bytes| #[trigger] has_kv(ts[0], k, v) <==> fhas_kv(ts, k, v),
{
}

proof fn lemma_step_self(ts: Seq<Tree>, t: Tree, p: Pages)
    requires
        ts.len() == 1,
        ts[0] == t,
        fstored(ts, p),
    ensures
        step(p, p, fof(ts), of(t)),
{
    lemma_single(ts);
    assert(stored(ts[0], p));
    let b = of(t);
    assert forall|x: u64| #[trigger] b(x) implies p.contains_key(x) by {
        lemma_owned(t, p, x);
    }
}

} // verus!
