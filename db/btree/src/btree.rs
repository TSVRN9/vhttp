//! The index: an ordered map from keys to values on the pages of a store.
use crate::node::*;
use crate::order::*;
use crate::store::*;
use crate::tree::*;
use crate::update::*;
use dbspec::bytes::*;
#[allow(unused_imports)]
#[cfg(verus_only)]
use dbspec::seams::{opt_view, pairs_view};
use vstd::prelude::*;

verus! {

pub enum Error<E> {
    /// Key over `MAX_KEY` bytes, or key and value over `MAX_ENTRY`. Nothing happened.
    TooBig,
    /// The store failed. The handle is as before, and valid again once the store's pages are (roll the batch back).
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
    pub cells: Cells,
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
        },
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
fn descend<S: PageTxn>(store: &mut S, id: u64, key: &[u8], top: Option<Vec<u8>>, Ghost(t): Ghost<Tree>, Ghost(h): Ghost<nat>, Ghost(lo): Ghost<Bytes>, Ghost(full): Ghost<bool>) -> (r:
    Result<Down, S::Err>)
    requires
        old(store).wf(),
        id == t.id,
        stored(t, old(store).pages()),
        wf(t, h, lo, hiv(top), full),
        in_range(key@, lo, hiv(top)),
    ensures
        final(store).wf(),
        final(store).pages() == old(store).pages(),
        final(store).reads() <= old(store).reads() + h + 1,
        final(store).writes() == old(store).writes(),
        r matches Ok(d) ==> {
            &&& d.leaf@.leaf
            &&& d.cells@ == d.leaf@.cells
            &&& cells_ok(true, d.cells@, d.lo@, hiv(d.hi))
            &&& in_range(key@, d.lo@, hiv(d.hi))
            &&& agree(t, d.leaf@, d.lo@, hiv(d.hi))
            &&& sib_ok(old(store).pages(), t, h, hiv(top), hiv(d.hi), d.sib, d.nt@, d.nh@)
            &&& lo == key@ ==> d.lo@ == key@
            &&& full ==> d.cells@.len() > 0
        },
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
            lo == key@ ==> l == key@,
            full ==> f,
            r0 == old(store).reads(),
            p == old(store).pages(),
        decreases g,
    {
        proof {
            lemma_wf(u, g, l, hiv(hi), f);
        }
        let page = store.read(cur)?;
        let (leaf, mut c) = decode(&page, Ghost(u.leaf), Ghost(u.cells));
        if leaf {
            proof {
                if f && c@.len() == 0 {
                    assert(size(c@) == 0);
                }
            }
            return Ok(Down { cells: c, hi, sib, lo: Ghost(l), leaf: Ghost(u), nt: Ghost(nt), nh: Ghost(nh) });
        }
        let n = c.find(key);
        let ghost c0 = c@;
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
            if l == key@ && i > 0 {
                assert(lex_lt(c0[0].k, c0[i as int].k));
                lemma_lex_trans(l, c0[i as int].k, l);
                lemma_lex_irrefl(l);
            }
            if i + 1 < c0.len() {
                lemma_down(t, u, g, l, hi0, f, i + 1);
            }
        }
        if n < c.v.len() {
            let e = if n + 1 < c.v.len() {
                assert(c0[n + 1] == c.v@[n + 1]@);
                Some(c.v.remove(n + 1).k)
            } else {
                hi
            };
            assert(c.v@[n as int]@ == c0[n as int]);
            let next = ptr_get(&c.v[n].v, Ghost(u.kids[n as int].id));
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
            hi = Some(c.v.remove(n).k);
        }
        assert(c.v@[i as int]@ == c0[i as int]);
        cur = ptr_get(&c.v[i].v, Ghost(u.kids[i as int].id));
        proof {
            assert(stored(u.kids[i as int], p));
            l = c0[i as int].k;
            u = u.kids[i as int];
            g = (g - 1) as nat;
            f = true;
        }
    }
}

} // verus!
