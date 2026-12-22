//! Write sets as maps, and what one does to the contents. Pure definitions and their algebra.
use dbspec::bytes::*;
use dbspec::seams::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

/// A write set, the last write to each key only: `Some(v)` stores `v`, `None` deletes.
pub type Writes = Map<Bytes, Option<Bytes>>;

/// `s` after every write of `w`.
pub open spec fn over(s: KvMap, w: Writes) -> KvMap {
    Map::new(
        s.dom().union(w.dom()).filter(|k: Bytes| w.dom().contains(k) ==> w[k] is Some),
        |k: Bytes|
            if w.dom().contains(k) {
                w[k]->0
            } else {
                s[k]
            },
    )
}

/// `s` after the write sets `ws`, first to last.
pub open spec fn over_all(s: KvMap, ws: Seq<Writes>) -> KvMap
    decreases ws.len(),
{
    if ws.len() == 0 {
        s
    } else {
        over(over_all(s, ws.drop_last()), ws.last())
    }
}

/// The last write to each key of a list of writes.
pub open spec fn last_writes(ws: Seq<Write>) -> Writes
    decreases ws.len(),
{
    if ws.len() == 0 {
        Map::empty()
    } else {
        last_writes(ws.drop_last()).insert(ws.last().0, ws.last().1)
    }
}

/// Two maps that answer every lookup in `r` alike.
pub open spec fn agree(a: KvMap, b: KvMap, r: ISet<Bytes>) -> bool {
    forall|k: Bytes| #[trigger] r.contains(k) ==> lookup(a, k) == lookup(b, k)
}

pub proof fn lemma_over(s: KvMap, w: Writes, k: Bytes)
    ensures
        lookup(over(s, w), k) == (if w.dom().contains(k) {
            w[k]
        } else {
            lookup(s, k)
        }),
{
}

/// Maps that answer every lookup alike are equal.
pub proof fn lemma_map_ext(a: KvMap, b: KvMap)
    requires
        forall|k: Bytes| #[trigger] lookup(a, k) == lookup(b, k),
    ensures
        a == b,
{
    assert forall|k: Bytes| a.dom().contains(k) <==> b.dom().contains(k) by {
        assert(lookup(a, k) == lookup(b, k));
    }
    assert forall|k: Bytes| a.dom().contains(k) implies #[trigger] a[k] == b[k] by {
        assert(lookup(a, k) == lookup(b, k));
    }
    assert(a =~= b);
}

pub proof fn lemma_over_empty(s: KvMap)
    ensures
        over(s, Map::empty()) == s,
{
    assert(over(s, Map::empty()) =~= s);
}

/// One more write.
pub proof fn lemma_over_insert(s: KvMap, w: Writes, k: Bytes, v: Option<Bytes>)
    ensures
        over(s, w.insert(k, v)) == apply1(over(s, w), (k, v)),
{
    assert(over(s, w.insert(k, v)) =~= apply1(over(s, w), (k, v)));
}

/// A list of writes does what its last writes do.
pub proof fn lemma_apply_last(s: KvMap, ws: Seq<Write>)
    ensures
        apply(s, ws) == over(s, last_writes(ws)),
    decreases ws.len(),
{
    if ws.len() == 0 {
        lemma_over_empty(s);
    } else {
        lemma_apply_last(s, ws.drop_last());
        lemma_over_insert(s, last_writes(ws.drop_last()), ws.last().0, ws.last().1);
    }
}

pub proof fn lemma_over_all_push(s: KvMap, ws: Seq<Writes>, w: Writes)
    ensures
        over_all(s, ws.push(w)) == over(over_all(s, ws), w),
{
    assert(ws.push(w).drop_last() =~= ws);
}

pub proof fn lemma_over_all_split(s: KvMap, a: Seq<Writes>, b: Seq<Writes>)
    ensures
        over_all(s, a + b) == over_all(over_all(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_over_all_split(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// A key no write set mentions keeps its value.
pub proof fn lemma_over_all_untouched(s: KvMap, ws: Seq<Writes>, k: Bytes)
    requires
        forall|i: int| 0 <= i < ws.len() ==> !(#[trigger] ws[i]).dom().contains(k),
    ensures
        lookup(over_all(s, ws), k) == lookup(s, k),
    decreases ws.len(),
{
    if ws.len() > 0 {
        let p = ws.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies !(#[trigger] p[i]).dom().contains(k) by {
            assert(p[i] == ws[i]);
        }
        lemma_over_all_untouched(s, p, k);
        assert(!ws[ws.len() - 1].dom().contains(k));
        lemma_over(over_all(s, p), ws.last(), k);
    }
}

/// A scan reads nothing outside its range.
pub proof fn lemma_scan_agree(s: Seq<(Bytes, Bytes)>, a: KvMap, b: KvMap, lo: Bytes, hi: Option<Bytes>)
    requires
        is_scan(s, a, lo, hi),
        forall|k: Bytes| in_range(k, lo, hi) ==> #[trigger] lookup(a, k) == lookup(b, k),
    ensures
        is_scan(s, b, lo, hi),
{
    assert forall|i: int| 0 <= i < s.len() implies in_range((#[trigger] s[i]).0, lo, hi) && b.contains_pair(
        s[i].0,
        s[i].1,
    ) by {
        assert(lookup(a, s[i].0) == lookup(b, s[i].0));
    }
    assert forall|k: Bytes| #[trigger] b.contains_key(k) && in_range(k, lo, hi) implies exists|i: int|
        0 <= i < s.len() && (#[trigger] s[i]).0 == k by {
        assert(lookup(a, k) == lookup(b, k));
        assert(a.contains_key(k));
    }
}

/// The view of a list of pairs, entry by entry.
pub open spec fn row(p: (Vec<u8>, Vec<u8>)) -> (Bytes, Bytes) {
    (p.0@, p.1@)
}

} // verus!
