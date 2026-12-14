//! Facts about the table view's lists (`find_key`, `count_of`, `drop_conn`, `drop_id`) that `RouteTable` needs beyond
//! the old `CidTable`'s.
use vstd::prelude::*;

use super::*;

verus! {

/// The admitted connections are distinct.
pub open spec fn ids_distinct(s: Seq<ConnId>) -> bool
    decreases s.len(),
{
    s.len() == 0 || (!member(s.skip(1), s[0]) && ids_distinct(s.skip(1)))
}

/// The first index holding key `k`.
pub proof fn find_index(s: Seq<(Seq<u8>, ConnId)>, k: Seq<u8>) -> (i: int)
    requires
        find_key(s, k) is Some,
    ensures
        0 <= i < s.len(),
        s[i].0 == k,
        s[i].1 == find_key(s, k)->0,
        forall|j: int| 0 <= j < i ==> (#[trigger] s[j]).0 != k,
    decreases s.len(),
{
    if s[0].0 == k {
        0
    } else {
        let t = s.skip(1);
        let j = find_index(t, k);
        assert(t[j] == s[j + 1]);
        assert forall|j2: int| 0 <= j2 < j + 1 implies (#[trigger] s[j2]).0 != k by {
            if j2 > 0 {
                assert(s[j2] == t[j2 - 1]);
            }
        }
        j + 1
    }
}

/// An owner of a key owns an entry.
pub proof fn lemma_owned_count(s: Seq<(Seq<u8>, ConnId)>, k: Seq<u8>, c: ConnId)
    requires
        find_key(s, k) == Some(c),
    ensures
        count_of(s, c) > 0,
{
    let i = find_index(s, k);
    lemma_count_remove(s, i, c);
}

/// A present key is one of the list's keys, so as short as they are.
pub proof fn lemma_owned_short(s: Seq<(Seq<u8>, ConnId)>, k: Seq<u8>)
    requires
        keys_short(s),
        find_key(s, k) is Some,
    ensures
        k.len() <= MAX_CID_LEN,
{
    let i = find_index(s, k);
    assert(s[i].0.len() <= MAX_CID_LEN);
}

/// Removing one of `c`'s entries does not change the list without `c`.
pub proof fn lemma_drop_remove(s: Seq<(Seq<u8>, ConnId)>, i: int, c: ConnId)
    requires
        0 <= i < s.len(),
        s[i].1 == c,
    ensures
        drop_conn(s.remove(i), c) == drop_conn(s, c),
    decreases i,
{
    let r = s.remove(i);
    if i == 0 {
        assert(r =~= s.skip(1));
    } else {
        lemma_drop_remove(s.skip(1), i - 1, c);
        assert(r[0] == s[0]);
        assert(r.skip(1) =~= s.skip(1).remove(i - 1));
        assert(s.skip(1)[i - 1] == s[i]);
    }
}

pub proof fn lemma_count_le(s: Seq<(Seq<u8>, ConnId)>, c: ConnId)
    ensures
        count_of(s, c) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_le(s.skip(1), c);
    }
}

/// Without entries of `c`, dropping `c` changes nothing.
pub proof fn lemma_drop_zero(s: Seq<(Seq<u8>, ConnId)>, c: ConnId)
    requires
        count_of(s, c) == 0,
    ensures
        drop_conn(s, c) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_drop_zero(s.skip(1), c);
        assert(seq![s[0]] + s.skip(1) =~= s);
    }
}

pub proof fn lemma_drop_id_none(s: Seq<ConnId>, c: ConnId)
    requires
        !member(s, c),
    ensures
        drop_id(s, c) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_drop_id_none(s.skip(1), c);
        assert(seq![s[0]] + s.skip(1) =~= s);
    }
}

pub proof fn lemma_distinct_push(s: Seq<ConnId>, e: ConnId)
    requires
        ids_distinct(s),
        !member(s, e),
    ensures
        ids_distinct(s.push(e)),
    decreases s.len(),
{
    let u = s.push(e);
    if s.len() == 0 {
        assert(u.skip(1) =~= Seq::<ConnId>::empty());
        assert(!member(u.skip(1), u[0]));
        assert(ids_distinct(u.skip(1)));
    } else {
        assert(u[0] == s[0]);
        assert(s[0] != e);
        assert(u.skip(1) =~= s.skip(1).push(e));
        lemma_member_push(s.skip(1), e, s[0]);
        lemma_distinct_push(s.skip(1), e);
    }
}

pub proof fn lemma_distinct_drop(s: Seq<ConnId>, c: ConnId)
    requires
        ids_distinct(s),
    ensures
        ids_distinct(drop_id(s, c)),
        drop_id(s, c).len() + (if member(s, c) { 1int } else { 0 }) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.skip(1);
        lemma_distinct_drop(t, c);
        if s[0] == c {
            lemma_drop_id_none(t, c);
        } else {
            let d = seq![s[0]] + drop_id(t, c);
            assert(d[0] == s[0]);
            assert(d.skip(1) =~= drop_id(t, c));
            lemma_member_drop(t, c, s[0]);
        }
    }
}

} // verus!
