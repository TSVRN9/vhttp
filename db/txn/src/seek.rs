//! Reading a range through a write set, a batch at a time: past what is hidden without a look at its values, and with the
//! long values that are asked for.
use crate::batch::*;
use crate::key::*;
use crate::merge::*;
use crate::model::*;
use crate::range::copy_opt;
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

/// Nothing in `[cur, next)` either.
proof fn lemma_skip_to(m: KvMap, from: Bytes, cur: Bytes, next: Bytes)
    requires
        skipped(m, from, cur),
        lex_lt(cur, next),
        is_scan(Seq::empty(), m, cur, Some(next)),
    ensures
        skipped(m, from, next),
{
    broadcast use group_key;

    assert forall|k: Bytes| #[trigger] m.contains_key(k) && lex_le(from, k) implies lex_le(next, k) by {
        assert(!in_range(k, cur, Some(next)));
        lemma_lex_total(k, next);
    }
}

/// The first row of a scan is what a seek finds, from wherever nothing was skipped.
pub proof fn lemma_first(s: Seq<(Bytes, Bytes)>, m: KvMap, from: Bytes, cur: Bytes, hi: Option<Bytes>)
    requires
        skipped(m, from, cur),
        is_scan(s, m, cur, hi),
        s.len() > 0 || hi is None,
    ensures
        is_seek(if s.len() > 0 { Some(s[0]) } else { None }, m, from),
{
    broadcast use group_key;

    if s.len() > 0 {
        assert(in_range(s[0].0, cur, hi));
        assert forall|j: Bytes| #[trigger] m.contains_key(j) && lex_le(from, j) implies lex_le(s[0].0, j) by {
            if in_range(j, cur, hi) {
                let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == j;
                assert(i > 0 ==> lex_lt(s[0].0, s[i].0));
            } else {
                lemma_lex_total(j, hi->0);
            }
        }
    }
}

/// The rows from `cur` on are those from `from` on.
proof fn lemma_rows_from<V: Shown>(rows: Seq<(Vec<u8>, V)>, m: KvMap, from: Bytes, cur: Bytes, hi: Option<Bytes>)
    requires
        skipped(m, from, cur),
        is_rows(rows, m, cur, hi),
    ensures
        is_rows(rows, m, from, hi),
{
    broadcast use group_key;

    let s = filled(rows, m);
    assert forall|k: Bytes| #[trigger] m.contains_key(k) && in_range(k, from, hi) implies in_range(k, cur, hi) by {}
    assert forall|i: int| 0 <= i < s.len() implies in_range((#[trigger] s[i]).0, from, hi) by {
        assert(in_range(s[i].0, cur, hi));
    }
}

/// The most rows asked for at once while all that is found is hidden.
const LARGEST: usize = 1024;

/// The first entries of `[from, to)` in version `ver` of `s` under the writes `w`, at most `most`: at least one if there is one.
/// One search of the store, and one more for as long as it finds only what is hidden.
pub fn read_over<S: VersionedStore>(s: &S, ver: u64, w: &Batch, from: &[u8], to: Option<&[u8]>, most: usize) -> (r: Result<
    Outline,
    DbError,
>)
    requires
        s.inv(),
        !s.view().dead,
        s.vers().contains(ver as nat),
        w.inv(),
        most > 0,
    ensures
        r matches Ok(c) ==> {
            &&& is_rows(c.rows@, over(s.view().at(ver as int), w@), from@, ends(c.next, opt_view(to)))
            &&& goes_on(c.next, from@, opt_view(to))
            &&& c.next is Some ==> c.rows@.len() > 0
            &&& c.rows@.len() <= most
            &&& c.pages@ <= s.deep() * (1 + s.left(from@))
            &&& w.ents@.len() == 0 && ver == s.view().latest() ==> c.pages@ <= s.deep()
        },
        r is Err ==> s.faulty() || s.lent() is Some,
{
    let ghost b = s.view().at(ver as int);
    let ghost m = over(b, w@);
    let mut cur = copy(from);
    let mut ask = most;
    let ghost mut pages: nat = 0;
    let ghost mut n: nat = 0;
    loop
        invariant
            s.inv(),
            !s.view().dead,
            s.vers().contains(ver as nat),
            w.inv(),
            b == s.view().at(ver as int),
            m == over(b, w@),
            skipped(m, from@, cur@),
            cur@ == from@ || goes_on(Some(cur), from@, opt_view(to)),
            ask > 0,
            most > 0,
            n + s.left(cur@) <= s.left(from@),
            pages <= s.deep() * n,
            w.ents@.len() == 0 && ver == s.view().latest() ==> n == 0,
        decreases s.left(cur@),
    {
        broadcast use group_key;

        let c = s.chunk(&cur, to, ask, ver)?;
        let next = c.next;
        let hi = match &next {
            Some(n) => Some(n.as_slice()),
            None => to,
        };
        let ghost found = c.rows@;
        let mut rows = merge(c.rows, w, &cur, hi, Ghost(b));
        proof {
            assert(s.deep() * (n + 1) == s.deep() * n + s.deep()) by (nonlinear_arith);
            n = n + 1;
            pages = pages + c.pages@;
            if let Some(x) = val_view(next) {
                assert(goes_on(next, from@, opt_view(to)));
            }
        }
        match next {
            Some(x) if rows.len() == 0 => {
                proof {
                    assert(filled(rows@, m) =~= Seq::empty());
                    lemma_skip_to(m, from@, cur@, x@);
                    if w.ents@.len() == 0 && ver == s.view().latest() {
                        lemma_nothing(b, w);
                        let k = filled(found, b)[0].0;
                        assert(m.contains_key(k) && in_range(k, cur@, Some(x@)));
                        assert(false);
                    }
                }
                cur = x;
                if ask <= LARGEST / 2 {
                    ask = ask * 2;
                }
            },
            _ => {
                proof {
                    lemma_rows_from(rows@, m, from@, cur@, ends(next, opt_view(to)));
                    assert(s.deep() * n <= s.deep() * (1 + s.left(from@))) by (nonlinear_arith)
                        requires
                            n <= 1 + s.left(from@),
                    ;
                }
                let next = cut(&mut rows, next, most, from, to, Ghost(m));
                return Ok(Outline { rows, next, pages: Ghost(pages) });
            },
        }
    }
}

/// An empty write set hides nothing.
proof fn lemma_nothing(b: KvMap, w: &Batch)
    requires
        w.ents@.len() == 0,
        w.inv(),
    ensures
        over(b, w@) == b,
{
    lemma_set_of(w.ents@);
    assert(w@ =~= Map::empty());
    lemma_over_empty(b);
}

/// What `k` holds in version `ver` of `s` under the writes `w`.
pub fn get_over<S: VersionedStore>(s: &S, ver: u64, w: &Batch, k: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>)
    requires
        s.inv(),
        !s.view().dead,
        s.vers().contains(ver as nat),
        w.inv(),
    ensures
        r matches Ok(o) ==> val_view(o) == lookup(over(s.view().at(ver as int), w@), k@),
        r is Err ==> s.faulty() || s.lent() is Some,
{
    proof {
        lemma_over(s.view().at(ver as int), w@, k@);
    }
    match w.find(k) {
        Some(e) => Ok(copy_opt(&e.1)),
        None => s.get(k, ver),
    }
}

/// The entries `c` of `read_over` with their values. It reads one long value at most and ends after it.
pub fn with_values<S: VersionedStore>(s: &S, ver: u64, w: &Batch, c: Outline, Ghost(from): Ghost<Bytes>, Ghost(to): Ghost<Option<Bytes>>) -> (r: Result<Chunk, DbError>)
    requires
        s.inv(),
        !s.view().dead,
        s.vers().contains(ver as nat),
        w.inv(),
        is_rows(c.rows@, over(s.view().at(ver as int), w@), from, ends(c.next, to)),
        goes_on(c.next, from, to),
        c.next is Some ==> c.rows@.len() > 0,
    ensures
        r matches Ok(d) ==> {
            &&& is_scan(pairs_view(d.rows@), over(s.view().at(ver as int), w@), from, ends(d.next, to))
            &&& goes_on(d.next, from, to)
            &&& d.next is Some ==> d.rows@.len() > 0
            &&& d.rows@.len() <= c.rows@.len()
            &&& c.rows@.len() > 0 ==> d.rows@.len() > 0
            &&& d.pages@ == c.pages@
        },
        r is Err ==> s.faulty() || s.lent() is Some,
{
    let ghost m = over(s.view().at(ver as int), w@);
    let ghost all = c.rows@;
    let ghost e = ends(c.next, to);
    let n = c.rows.len();
    let ghost pages = c.pages@;
    let mut left = reversed(c.rows);
    let mut out: Vec<(Vec<u8>, Vec<u8>)> = Vec::with_capacity(n);
    let mut long = false;
    while left.len() > 0 && !long
        invariant
            s.inv(),
            !s.view().dead,
            s.vers().contains(ver as nat),
            w.inv(),
            m == over(s.view().at(ver as int), w@),
            is_rows(all, m, from, e),
            n == all.len(),
            out@.len() + left@.len() == n,
            long ==> out@.len() > 0,
            forall|i: int| 0 <= i < left@.len() ==> #[trigger] left@[i] == all[n - 1 - i],
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] pairs_view(out@)[i] == filled(all, m)[i],
        decreases left@.len(),
    {
        let ghost j = out@.len() as int;
        let ghost o = pairs_view(out@);
        if let Some((k, v)) = left.pop() {
            assert((k, v) == all[j]);
            assert(all[j].1.shows(m[k@]));
            assert(m.contains_pair(filled(all, m)[j].0, filled(all, m)[j].1));
            let v = match v {
                Slot::Here(v) => v,
                Slot::Long => {
                    long = true;
                    match get_over(s, ver, w, &k)? {
                        Some(v) => v,
                        None => {
                            assert(false);
                            Vec::new()
                        },
                    }
                },
            };
            out.push((k, v));
            assert(pairs_view(out@) =~= o.push((k@, m[k@])));
        }
    }
    let ghost l = out@.len() as int;
    if left.len() == 0 {
        assert(pairs_view(out@) =~= filled(all, m));
        return Ok(Chunk { rows: out, next: c.next, pages: Ghost(pages) });
    }
    let next = copy(&left[left.len() - 1].0);
    proof {
        broadcast use group_key;

        lemma_rows_cut(all, m, from, e, l);
        assert(next@ == all[l].0@);
        assert(filled(all.take(l), m) =~= pairs_view(out@));
    }
    Ok(Chunk { rows: out, next: Some(next), pages: Ghost(pages) })
}

} // verus!
