//! `seek` through write sets: the first entry at or after a key, without reading the rest of the range.
use crate::batch::*;
use crate::key::*;
use crate::model::*;
use crate::store::*;
use dbspec::bytes::*;
use dbspec::seams::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

/// Nothing of `m` lies in `[from, cur)`, so a seek may go on at `cur`.
pub open spec fn skipped(m: KvMap, from: Bytes, cur: Bytes) -> bool {
    lex_le(from, cur) && forall|k: Bytes| #[trigger] m.contains_key(k) && lex_le(from, k) ==> lex_le(cur, k)
}

/// The key of a seek's answer is `k` or above it, if there is one.
pub open spec fn at_least(r: Option<(Bytes, Bytes)>, k: Bytes) -> bool {
    r matches Some(e) ==> lex_le(k, e.0)
}

/// Going on after `k`, which `m` does not hold.
pub proof fn lemma_skip(m: KvMap, from: Bytes, cur: Bytes, k: Bytes)
    requires
        skipped(m, from, cur),
        lex_le(cur, k),
        !m.contains_key(k),
        forall|j: Bytes| #[trigger] m.contains_key(j) && lex_le(cur, j) ==> lex_le(k, j),
    ensures
        skipped(m, from, succ(k)),
{
    broadcast use group_key;

    lemma_succ(k, k);
    assert forall|j: Bytes| #[trigger] m.contains_key(j) && lex_le(from, j) implies lex_le(succ(k), j) by {
        assert(lex_le(k, j) && j != k);
        lemma_succ(j, k);
        lemma_lex_total(j, succ(k));
    }
}

/// An answer from `cur` is the answer from any later point up to it.
pub proof fn lemma_seek_on(r: Option<(Bytes, Bytes)>, m: KvMap, cur: Bytes, next: Bytes)
    requires
        is_seek(r, m, cur),
        lex_le(cur, next),
        at_least(r, next),
    ensures
        is_seek(r, m, next),
{
    broadcast use group_key;

}

/// What a scan that stops right after the first entry returns.
pub proof fn lemma_seek_scan(r: Option<(Bytes, Bytes)>, m: KvMap, from: Bytes)
    requires
        is_seek(r, m, from),
    ensures
        r matches Some(e) ==> is_scan(seq![e], m, from, Some(succ(e.0))),
        r is None ==> is_scan(Seq::empty(), m, from, None),
{
    broadcast use group_key;

    if let Some((k, v)) = r {
        let s = seq![(k, v)];
        lemma_succ(k, k);
        assert forall|j: Bytes| #[trigger] m.contains_key(j) && in_range(j, from, Some(succ(k))) implies exists|i: int|
            0 <= i < s.len() && (#[trigger] s[i]).0 == j by {
            lemma_succ(j, k);
            assert(s[0].0 == j);
        }
    }
}

/// The first entry at or after `from` of version `ver` of `s` under the writes `w`.
pub fn seek_over<S: VersionedStore>(s: &S, ver: u64, w: &Batch, from: &[u8]) -> (r: Result<
    Option<(Vec<u8>, Vec<u8>)>,
    DbError,
>)
    requires
        s.inv(),
        !s.view().dead,
        s.view().holds(ver as int),
        w.inv(),
    ensures
        r matches Ok(o) ==> is_seek(pair_view(o), over(s.view().at(ver as int), w@), from@),
        r is Err ==> s.faulty(),
{
    let ghost b = s.view().at(ver as int);
    let ghost m = over(b, w@);
    let ghost e = w.ents@;
    let mut cur = copy(from);
    let mut j = w.lower(from);
    let mut a = match s.seek(from, ver) {
        Ok(a) => a,
        Err(x) => return Err(x),
    };
    proof {
        lemma_set_of(e);
    }
    while j < w.ents.len()
        invariant
            s.inv(),
            !s.view().dead,
            s.view().holds(ver as int),
            b == s.view().at(ver as int),
            m == over(b, w@),
            w.inv(),
            e == w.ents@,
            j <= e.len(),
            skipped(m, from@, cur@),
            is_seek(pair_view(a), b, cur@),
            forall|i: int| 0 <= i < j ==> lex_lt(#[trigger] e[i].0@, cur@),
            forall|i: int| j <= i < e.len() ==> lex_le(cur@, #[trigger] e[i].0@),
        ensures
            j < e.len() ==> (pair_view(a) matches Some(y) && lex_lt(y.0, e[j as int].0@)),
        decreases e.len() - j,
    {
        broadcast use group_key;

        let ghost k = e[j as int].0@;
        let side = match &a {
            Some(x) => cmp(&w.ents[j].0, &x.0),
            None => Ord3::Less,
        };
        proof {
            lemma_set_of(e);
        }
        if matches!(side, Ord3::More) {
            break;
        }
        // the write is the first candidate, and it hides an entry of the store with its key
        proof {
            assert forall|x: Bytes| #[trigger] m.contains_key(x) && lex_le(cur@, x) implies lex_le(k, x) by {
                if w@.dom().contains(x) {
                    let i = choose|i: int| 0 <= i < e.len() && #[trigger] e[i].0@ == x;
                    assert(i > j ==> lex_lt(e[j as int].0@, e[i].0@));
                } else {
                    assert(b.contains_key(x));
                }
            }
        }
        if let Some(v) = &w.ents[j].1 {
            return Ok(Some((copy(&w.ents[j].0), copy(v))));
        }
        let next = succ_of(&w.ents[j].0);
        proof {
            assert(!m.contains_key(k));
            lemma_skip(m, from@, cur@, k);
            lemma_succ(k, k);
            assert forall|i: int| 0 <= i < j + 1 implies lex_lt(#[trigger] e[i].0@, next@) by {
                assert(i < j ==> lex_lt(e[i].0@, e[j as int].0@));
            }
            assert forall|i: int| j + 1 <= i < e.len() implies lex_le(next@, #[trigger] e[i].0@) by {
                assert(lex_lt(e[j as int].0@, e[i].0@));
                lemma_succ(e[i].0@, k);
                lemma_lex_total(e[i].0@, next@);
            }
        }
        if matches!(side, Ord3::Same) {
            a = match s.seek(&next, ver) {
                Ok(a) => a,
                Err(x) => return Err(x),
            };
        } else {
            proof {
                if let Some(x) = pair_view(a) {
                    lemma_succ(x.0, k);
                    lemma_lex_total(x.0, next@);
                }
                lemma_seek_on(pair_view(a), b, cur@, next@);
            }
        }
        cur = next;
        j += 1;
    }
    proof {
        broadcast use group_key;

        lemma_set_of(e);
        // no write is at or below the store's answer
        assert forall|x: Bytes| w@.dom().contains(x) && lex_le(cur@, x) implies (pair_view(a) matches Some(y) && lex_lt(
            y.0,
            x,
        )) by {
            let i = choose|i: int| 0 <= i < e.len() && #[trigger] e[i].0@ == x;
            assert(i > j ==> lex_lt(e[j as int].0@, e[i].0@));
        }
        assert forall|x: Bytes| #[trigger] m.contains_key(x) && lex_le(cur@, x) && !w@.dom().contains(x) implies b.contains_key(
            x,
        ) by {}
        if let Some(y) = pair_view(a) {
            assert(!w@.dom().contains(y.0));
            assert(m.contains_pair(y.0, y.1));
        }
    }
    Ok(a)
}

} // verus!
