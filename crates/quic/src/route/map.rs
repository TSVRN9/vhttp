//! The route table's maps (QR-1, QR-2): `byteq::avl` trees keyed by `u64`, viewed as maps, every one holding at most
//! `cap()` entries, so of height at most 21 and each operation of constant cost. The take/put/join forms keep the
//! sequence view, which the tries' entry counts (`trie.rs`) are sums over.
use vstd::prelude::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;

use byteq::avl::*;
use byteq::budget::{tick, Budget};

verus! {

/// The most entries any one tree of the route table holds (its tables are capped at `MAX_TOKENS` = 816 and below).
pub open spec fn cap() -> nat {
    2046
}

/// The map view of a sorted entry sequence, the later of two entries with one key winning (a search tree has none).
pub open spec fn mview<V>(s: Seq<(u64, V)>) -> Map<u64, V>
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        mview(s.drop_last()).insert(s.last().0, s.last().1)
    }
}

pub open spec fn tv<V>(t: Tree<V>) -> Map<u64, V> {
    mview(seq(t))
}

/// The entry under `k`, if any.
pub open spec fn mget<V>(t: Tree<V>, k: u64) -> Option<V> {
    if tv(t).contains_key(k) {
        Some(tv(t)[k])
    } else {
        None
    }
}

/// A well-formed tree within the cap.
pub open spec fn small<V>(t: Tree<V>) -> bool {
    &&& wf(t)
    &&& seq(t).len() <= cap()
}

/// The entry `(k, v)` when `r` is `Some(v)`, else nothing.
pub open spec fn opt<V>(k: u64, r: Option<V>) -> Seq<(u64, V)> {
    match r {
        Some(v) => seq![(k, v)],
        None => Seq::empty(),
    }
}

pub proof fn lemma_mview_one<V>(k: u64, v: V)
    ensures
        mview(seq![(k, v)]) == Map::<u64, V>::empty().insert(k, v),
{
    let e = seq![(k, v)];
    assert(e.drop_last() =~= Seq::<(u64, V)>::empty());
    assert(mview(Seq::<(u64, V)>::empty()) == Map::<u64, V>::empty());
    assert(e.last() == (k, v));
    assert(mview(e) =~= Map::<u64, V>::empty().insert(k, v));
}

pub proof fn lemma_mview_app<V>(x: Seq<(u64, V)>, y: Seq<(u64, V)>)
    ensures
        mview(x + y) == mview(x).union_prefer_right(mview(y)),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
        assert(mview(x).union_prefer_right(mview(y)) =~= mview(x));
    } else {
        assert((x + y).drop_last() =~= x + y.drop_last());
        lemma_mview_app(x, y.drop_last());
        assert(mview(x + y) =~= mview(x).union_prefer_right(mview(y)));
    }
}

pub proof fn lemma_mview_has<V>(s: Seq<(u64, V)>, k: u64)
    ensures
        mview(s).contains_key(k) <==> exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_mview_has(s.drop_last(), k);
        if exists|i: int| 0 <= i < s.drop_last().len() && (#[trigger] s.drop_last()[i]).0 == k {
            let i = choose|i: int| 0 <= i < s.drop_last().len() && (#[trigger] s.drop_last()[i]).0 == k;
            assert(s[i] == s.drop_last()[i]);
        }
        if exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k;
            if i < s.len() - 1 {
                assert(s.drop_last()[i] == s[i]);
            }
        }
    }
}

/// In a sorted sequence, the map view holds each entry under its key.
pub proof fn lemma_mview_at<V>(s: Seq<(u64, V)>, i: int)
    requires
        sorted(s),
        0 <= i < s.len(),
    ensures
        mview(s).contains_key(s[i].0),
        mview(s)[s[i].0] == s[i].1,
    decreases s.len(),
{
    if i < s.len() - 1 {
        let d = s.drop_last();
        assert(d[i] == s[i]);
        assert(s[i].0 < s[s.len() - 1].0);
        assert(sorted(d)) by {
            assert forall|a: int, b: int| 0 <= a < b < d.len() implies #[trigger] d[a].0 < #[trigger] d[b].0 by {
                assert(d[a] == s[a] && d[b] == s[b]);
            }
        }
        lemma_mview_at(d, i);
    }
}

/// A tree's `i`-th entry is its map's entry under that key.
pub proof fn lemma_mget_at<V>(t: Tree<V>, i: int)
    requires
        wf(t),
        0 <= i < seq(t).len(),
    ensures
        mget(t, seq(t)[i].0) == Some(seq(t)[i].1),
{
    lemma_wf_sorted(t);
    lemma_mview_at(seq(t), i);
}

/// A present key is some entry's.
pub proof fn lemma_mget_some<V>(t: Tree<V>, k: u64)
    requires
        wf(t),
        mget(t, k) is Some,
    ensures
        exists|i: int| 0 <= i < seq(t).len() && #[trigger] seq(t)[i] == (k, mget(t, k)->0),
{
    lemma_mview_has(seq(t), k);
    let i = choose|i: int| 0 <= i < seq(t).len() && (#[trigger] seq(t)[i]).0 == k;
    lemma_mget_at(t, i);
    assert(seq(t)[i] == (k, mget(t, k)->0));
}

/// The empty tree's map is empty.
pub proof fn lemma_mget_none<V>(k: u64)
    ensures
        mget(None::<Box<Node<V>>>, k) is None,
{
    assert(seq(None::<Box<Node<V>>>) =~= Seq::<(u64, V)>::empty());
}

/// A tree of at most `cap()` entries has height at most 21.
pub proof fn lemma_small_ht<V>(t: Tree<V>)
    requires
        small(t),
    ensures
        ht(t) <= 21,
{
    lemma_height(t);
    if ht(t) >= 22 {
        lemma2_to64();
        lemma2_to64_rest();
        if ht(t) / 2 > 11 {
            lemma_pow2_strictly_increases(11, ht(t) / 2);
        }
        assert(pow2(11) == 2048);
    }
}

/// The view of `lo`, then the entry `opt(k, w)`, then `hi`, compared with `t` laid out the same way around `k`
/// with `opt(k, r)`: every key but `k` reads the same, `k` reads `w`; and `r` is `t`'s entry under `k`.
pub proof fn lemma_put_view<V>(t: Tree<V>, lo: Tree<V>, r: Option<V>, hi: Tree<V>, k: u64, j: Tree<V>, w: Option<V>)
    requires
        wf(lo),
        wf(hi),
        keys_lt(lo, k),
        keys_gt(hi, k),
        seq(t) == seq(lo) + opt(k, r) + seq(hi),
        seq(j) == seq(lo) + opt(k, w) + seq(hi),
    ensures
        mget(t, k) == r,
        forall|x: u64| #[trigger] mget(j, x) == if x == k { w } else { mget(t, x) },
{
    let (sl, sh) = (seq(lo), seq(hi));
    lemma_mview_app(sl + opt(k, r), sh);
    lemma_mview_app(sl, opt(k, r));
    lemma_mview_app(sl + opt(k, w), sh);
    lemma_mview_app(sl, opt(k, w));
    lemma_mview_has(sl, k);
    lemma_mview_has(sh, k);
    assert(!mview(sl).contains_key(k)) by {
        if mview(sl).contains_key(k) {
            let i = choose|i: int| 0 <= i < sl.len() && (#[trigger] sl[i]).0 == k;
        }
    }
    assert(!mview(sh).contains_key(k)) by {
        if mview(sh).contains_key(k) {
            let i = choose|i: int| 0 <= i < sh.len() && (#[trigger] sh[i]).0 == k;
        }
    }
    match r {
        Some(v) => lemma_mview_one(k, v),
        None => assert(opt(k, r) =~= Seq::<(u64, V)>::empty()),
    }
    match w {
        Some(v) => lemma_mview_one(k, v),
        None => assert(opt(k, w) =~= Seq::<(u64, V)>::empty()),
    }
    assert forall|x: u64| #[trigger] mget(j, x) == if x == k { w } else { mget(t, x) } by {
        if x != k {
            match r {
                Some(v) => assert(!mview(opt(k, r)).contains_key(x)),
                None => {},
            }
            match w {
                Some(v) => assert(!mview(opt(k, w)).contains_key(x)),
                None => {},
            }
        }
    }
}

/// The cost of `m_take_b`: `split`, `first` and `pop_min` at height at most 21.
pub open spec fn c_mtake() -> nat {
    968
}

/// The cost of `m_put_b` (`join`).
pub open spec fn c_mput() -> nat {
    132
}

/// The cost of `m_join_b` (`join2`).
pub open spec fn c_mjoin() -> nat {
    286
}

/// The cost of `m_get_b`.
pub open spec fn c_mget() -> nat {
    23
}

/// The cost of `m_pop_b` (`pop_min`).
pub open spec fn c_mpop() -> nat {
    132
}

/// The entry under `k`, if any: `get_le`, then its key compared.
pub fn m_get_b<'a, V>(t: &'a Tree<V>, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<&'a V>)
    requires
        small(*t),
        old(bud).n() >= c_mget(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        r is Some <==> mget(*t, k) is Some,
        r matches Some(v) ==> mget(*t, k) == Some(*v),
        old(bud).n() - final(bud).n() <= c_mget(),
{
    proof {
        lemma_small_ht(*t);
    }
    tick(Tracked(bud), 1);
    let g = get_le_b(t, k, Tracked(bud));
    proof {
        lemma_wf_sorted(*t);
        lemma_mview_has(seq(*t), k);
    }
    match g {
        Some((key, v)) => {
            let ghost i = choose|i: int| #[trigger] last_le(seq(*t), k, i, key, *v);
            if key == k {
                proof {
                    lemma_mview_at(seq(*t), i);
                }
                Some(v)
            } else {
                proof {
                    let s = seq(*t);
                    assert forall|j: int| 0 <= j < s.len() implies (#[trigger] s[j]).0 != k by {
                        if j < i {
                            assert(s[j].0 < s[i].0);
                        }
                    }
                }
                None
            }
        },
        None => {
            proof {
                let s = seq(*t);
                assert forall|j: int| 0 <= j < s.len() implies (#[trigger] s[j]).0 != k by {
                    assert(s[j].0 > k);
                }
            }
            None
        },
    }
}

/// Takes `k`'s entry, if any, out of `t`: the entries below `k`, the entry, the entries above `k`.
// The popped key is read only by the proof.
#[allow(unused_variables)]
pub fn m_take_b<V>(t: Tree<V>, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Tree<V>, Option<V>, Tree<V>))
    requires
        small(t),
        old(bud).n() >= c_mtake(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        small(r.0),
        small(r.2),
        keys_lt(r.0, k),
        keys_gt(r.2, k),
        seq(t) == seq(r.0) + opt(k, r.1) + seq(r.2),
        r.1 == mget(t, k),
        old(bud).n() - final(bud).n() <= c_mtake(),
{
    let ghost t0 = t;
    let ghost b0 = bud.n();
    proof {
        lemma_small_ht(t0);
        lemma2_to64();
        lemma2_to64_rest();
    }
    let (a, b) = split_b(t, k, Tracked(bud));
    proof {
        let c1: nat = if b0 - bud.n() > 0 { (b0 - bud.n()) as nat } else { 0 };
        lemma_split_cost(t0, a, b, c1);
    }
    let f = first_b(&b, Tracked(bud));
    let hit = match f {
        Some((x, _)) => x == k,
        None => false,
    };
    proof {
        lemma_wf_sorted(b);
    }
    if hit {
        let ghost bb = b;
        let (b2, k2, v) = pop_min_b(b, Tracked(bud));
        proof {
            assert(seq(bb)[0].0 == k);
            assert(seq(bb)[0] == (k2, v));
            assert(opt(k, Some(v)) == seq![(k, v)]);
            assert(seq(t0) =~= seq(a) + opt(k, Some(v)) + seq(b2));
            assert forall|i: int| 0 <= i < seq(b2).len() implies #[trigger] seq(b2)[i].0 > k by {
                assert(seq(b2)[i] == seq(bb)[i + 1]);
            }
            lemma_put_view(t0, a, Some(v), b2, k, t0, Some(v));
        }
        (a, Some(v), b2)
    } else {
        proof {
            assert forall|i: int| 0 <= i < seq(b).len() implies #[trigger] seq(b)[i].0 > k by {
                assert(seq(b)[i].0 >= k);
                if i > 0 {
                    assert(seq(b)[0].0 < seq(b)[i].0);
                }
            }
            assert(seq(t0) =~= seq(a) + opt(k, None::<V>) + seq(b));
            lemma_put_view(t0, a, None, b, k, t0, None);
        }
        (a, None, b)
    }
}

/// Puts `(k, v)` between `lo` (keys below `k`) and `hi` (keys above).
pub fn m_put_b<V>(lo: Tree<V>, k: u64, v: V, hi: Tree<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<V>)
    requires
        small(lo),
        small(hi),
        keys_lt(lo, k),
        keys_gt(hi, k),
        seq(lo).len() + seq(hi).len() + 1 <= cap(),
        old(bud).n() >= c_mput(),
    ensures
        final(bud).asked() <= old(bud).asked() + node_bytes::<V>(),
        small(r),
        seq(r) == seq(lo) + seq![(k, v)] + seq(hi),
        old(bud).n() - final(bud).n() <= c_mput(),
{
    proof {
        lemma_small_ht(lo);
        lemma_small_ht(hi);
        lemma2_to64();
        lemma2_to64_rest();
    }
    join_b(lo, k, v, hi, Tracked(bud))
}

/// Joins `lo` and `hi`, all of whose keys lie below and above some `k`.
pub fn m_join_b<V>(lo: Tree<V>, hi: Tree<V>, Ghost(k): Ghost<u64>, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<V>)
    requires
        small(lo),
        small(hi),
        keys_lt(lo, k),
        keys_gt(hi, k),
        seq(lo).len() + seq(hi).len() <= cap(),
        old(bud).n() >= c_mjoin(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        small(r),
        seq(r) == seq(lo) + seq(hi),
        old(bud).n() - final(bud).n() <= c_mjoin(),
{
    proof {
        lemma_small_ht(lo);
        lemma_small_ht(hi);
        lemma2_to64();
        lemma2_to64_rest();
        assert forall|i: int, j: int| 0 <= i < seq(lo).len() && 0 <= j < seq(hi).len() implies #[trigger] seq(lo)[i].0
            < #[trigger] seq(hi)[j].0 by {
            assert(seq(lo)[i].0 < k && seq(hi)[j].0 > k);
        }
    }
    join2_b(lo, hi, Tracked(bud))
}

/// Pops `t`'s first entry.
pub fn m_pop_b<V>(t: Tree<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: (Tree<V>, u64, V))
    requires
        small(t),
        seq(t).len() > 0,
        old(bud).n() >= c_mpop(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        small(r.0),
        keys_gt(r.0, r.1),
        seq(t) == seq![(r.1, r.2)] + seq(r.0),
        old(bud).n() - final(bud).n() <= c_mpop(),
{
    proof {
        lemma_small_ht(t);
    }
    pop_min_b(t, Tracked(bud))
}

} // verus!
