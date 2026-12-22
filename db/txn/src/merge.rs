//! Laying a write set over a scan, without reading the store again. It gives a transaction its own writes, and `mvcc` the
//! older versions. The merge runs from the last key to the first, so rows move out of the vector and are never copied.
use crate::batch::*;
use crate::key::*;
use crate::model::*;
use dbspec::bytes::*;
use dbspec::seams::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

/// The merge with rows `r[..i]` and writes `e[j0..j]` still to do; `out` holds the result above them, last key first.
spec fn merging(
    r: Seq<(Bytes, Bytes)>,
    m: KvMap,
    e: Seq<WriteV>,
    lo: Bytes,
    hi: Option<Bytes>,
    j0: int,
    j1: int,
    i: int,
    j: int,
    out: Seq<(Bytes, Bytes)>,
) -> bool {
    &&& 0 <= i <= r.len()
    &&& 0 <= j0 <= j <= j1 <= e.len()
    &&& is_scan(r, m, lo, hi)
    &&& sorted(e)
    &&& forall|x: int| 0 <= x < e.len() ==> (j0 <= x < j1 <==> in_range(#[trigger] e[x].0@, lo, hi))
    &&& i < r.len() && j > j0 ==> lex_lt(e[j - 1].0@, r[i].0)
    &&& j < j1 && i > 0 ==> lex_lt(r[i - 1].0, e[j].0@)
    &&& forall|p: int, q: int| 0 <= p < q < out.len() ==> lex_lt(#[trigger] out[q].0, #[trigger] out[p].0)
    &&& forall|p: int|
        0 <= p < out.len() ==> {
            &&& i > 0 ==> lex_lt(r[i - 1].0, (#[trigger] out[p]).0)
            &&& j > j0 ==> lex_lt(e[j - 1].0@, out[p].0)
            &&& in_range(out[p].0, lo, hi)
            &&& over(m, set_of(e)).contains_pair(out[p].0, out[p].1)
        }
    &&& forall|k: Bytes| #[trigger]
        over(m, set_of(e)).contains_key(k) && in_range(k, lo, hi) ==> {
            ||| exists|p: int| 0 <= p < out.len() && (#[trigger] out[p]).0 == k
            ||| i > 0 && lex_le(k, r[i - 1].0)
            ||| j > j0 && lex_le(k, e[j - 1].0@)
        }
}

/// One step: the larger of the last row and the last write goes; at a tie the write wins.
proof fn lemma_merge_step(
    r: Seq<(Bytes, Bytes)>,
    m: KvMap,
    e: Seq<WriteV>,
    lo: Bytes,
    hi: Option<Bytes>,
    j0: int,
    j1: int,
    i: int,
    j: int,
    out: Seq<(Bytes, Bytes)>,
    row: bool,
    write: bool,
    next: Seq<(Bytes, Bytes)>,
)
    requires
        merging(r, m, e, lo, hi, j0, j1, i, j, out),
        row || write,
        row ==> i > 0,
        write ==> j > j0,
        row && write ==> r[i - 1].0 == e[j - 1].0@,
        row && !write && j > j0 ==> lex_lt(e[j - 1].0@, r[i - 1].0),
        write && !row && i > 0 ==> lex_lt(r[i - 1].0, e[j - 1].0@),
        next == (if write {
            match val_view(e[j - 1].1) {
                Some(v) => out.push((e[j - 1].0@, v)),
                None => out,
            }
        } else {
            out.push(r[i - 1])
        }),
    ensures
        merging(
            r,
            m,
            e,
            lo,
            hi,
            j0,
            j1,
            if row {
                i - 1
            } else {
                i
            },
            if write {
                j - 1
            } else {
                j
            },
            next,
        ),
{
    broadcast use group_key;

    lemma_set_of(e);
    let w = set_of(e);
    let t = over(m, w);
    let i2 = if row {
        i - 1
    } else {
        i
    };
    let j2 = if write {
        j - 1
    } else {
        j
    };
    let top = if write {
        e[j - 1].0@
    } else {
        r[i - 1].0
    };
    // the key that goes is above everything left
    assert(i2 > 0 ==> lex_lt(r[i2 - 1].0, top)) by {
        if row && i2 > 0 {
            assert(lex_lt(r[i2 - 1].0, r[i2].0));
        }
    }
    assert(j2 > j0 ==> lex_lt(e[j2 - 1].0@, top)) by {
        if write && j2 > j0 {
            assert(lex_lt(e[j2 - 1].0@, e[j2].0@));
        }
    }
    // a row that goes alone has no write
    if !write {
        if w.dom().contains(top) {
            let x = choose|x: int| 0 <= x < e.len() && #[trigger] e[x].0@ == top;
            assert(in_range(r[i - 1].0, lo, hi));
            assert(j0 <= x < j1);
            if x < j - 1 {
                assert(lex_lt(e[x].0@, e[j - 1].0@));
            }
            if x > j {
                assert(lex_lt(e[j].0@, e[x].0@));
            }
        }
        assert(m.contains_pair(r[i - 1].0, r[i - 1].1));
        assert(t.contains_pair(top, r[i - 1].1));
    } else {
        assert(w.dom().contains(e[j - 1].0@));
        assert(in_range(e[j - 1].0@, lo, hi));
    }
    assert forall|p: int, q: int| 0 <= p < q < next.len() implies lex_lt(#[trigger] next[q].0, #[trigger] next[p].0) by {
        if q < out.len() {
            assert(lex_lt(out[q].0, out[p].0));
        } else {
            assert(next[p] == out[p]);
        }
    }
    assert forall|p: int| 0 <= p < next.len() implies {
        &&& i2 > 0 ==> lex_lt(r[i2 - 1].0, (#[trigger] next[p]).0)
        &&& j2 > j0 ==> lex_lt(e[j2 - 1].0@, next[p].0)
        &&& in_range(next[p].0, lo, hi)
        &&& t.contains_pair(next[p].0, next[p].1)
    } by {
        if p < out.len() {
            assert(next[p] == out[p]);
            assert(lex_lt(top, out[p].0));
        }
    }
    assert forall|k: Bytes| #[trigger] t.contains_key(k) && in_range(k, lo, hi) implies {
        ||| exists|p: int| 0 <= p < next.len() && (#[trigger] next[p]).0 == k
        ||| i2 > 0 && lex_le(k, r[i2 - 1].0)
        ||| j2 > j0 && lex_le(k, e[j2 - 1].0@)
    } by {
        if exists|p: int| 0 <= p < out.len() && (#[trigger] out[p]).0 == k {
            let p = choose|p: int| 0 <= p < out.len() && (#[trigger] out[p]).0 == k;
            assert(next[p].0 == k);
        } else if k == top {
            assert(next[out.len() as int].0 == k);
        } else {
            assert(lex_lt(k, top));
            if w.dom().contains(k) {
                let x = choose|x: int| 0 <= x < e.len() && #[trigger] e[x].0@ == k;
                assert(j0 <= x < j1);
                if x >= j2 {
                    if write {
                        assert(x > j2 ==> lex_lt(e[j2].0@, e[x].0@));
                    } else {
                        assert(lex_lt(r[i - 1].0, e[j].0@));
                        assert(x > j ==> lex_lt(e[j].0@, e[x].0@));
                    }
                }
                assert(x < j2 - 1 ==> lex_lt(e[x].0@, e[j2 - 1].0@));
            } else {
                assert(m.contains_key(k));
                let x = choose|x: int| 0 <= x < r.len() && (#[trigger] r[x]).0 == k;
                if x >= i2 {
                    if row {
                        assert(x > i2 ==> lex_lt(r[i2].0, r[x].0));
                    } else {
                        assert(lex_lt(e[j - 1].0@, r[i].0));
                        assert(x > i ==> lex_lt(r[i].0, r[x].0));
                    }
                }
                assert(x < i2 - 1 ==> lex_lt(r[x].0, r[i2 - 1].0));
            }
        }
    }
    if i2 < r.len() && j2 > j0 {
        if write && j < e.len() {
        }
        if !row {
            assert(lex_lt(e[j2 - 1].0@, r[i].0));
        }
    }
    if j2 < j1 && i2 > 0 && !write {
        assert(lex_lt(r[i2 - 1].0, e[j].0@));
    }
}

pub fn reversed<T>(v: Vec<T>) -> (r: Vec<T>)
    ensures
        r@.len() == v@.len(),
        forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] == v@[v@.len() - 1 - i],
{
    let mut v = v;
    let ghost v0 = v@;
    let mut r: Vec<T> = Vec::with_capacity(v.len());
    while v.len() > 0
        invariant
            r@.len() + v@.len() == v0.len(),
            forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i] == v0[i],
            forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] == v0[v0.len() - 1 - i],
        decreases v@.len(),
    {
        if let Some(x) = v.pop() {
            r.push(x);
        }
    }
    r
}

/// The entries of `m` in `[lo, hi)`, turned into those of `over(m, w)`. A value that is left out stays so.
pub fn merge<V: Shown>(rows: Vec<(Vec<u8>, V)>, w: &Batch, lo: &[u8], hi: Option<&[u8]>, Ghost(m): Ghost<KvMap>) -> (out:
    Vec<(Vec<u8>, V)>)
    requires
        w.inv(),
        is_rows(rows@, m, lo@, opt_view(hi)),
    ensures
        is_rows(out@, over(m, w@), lo@, opt_view(hi)),
{
    broadcast use group_key;

    let j0 = w.lower(lo);
    let mut j1 = match hi {
        Some(h) => w.lower(h),
        None => w.ents.len(),
    };
    if j1 < j0 {
        j1 = j0;
    }
    let ghost r = filled(rows@, m);
    let ghost e = w.ents@;
    let ghost t = over(m, set_of(e));
    let ghost (l, h) = (lo@, opt_view(hi));
    let mut rows = rows;
    let mut j = j1;
    let mut out: Vec<(Vec<u8>, V)> = Vec::new();
    let ghost mut o: Seq<(Bytes, Bytes)> = Seq::empty();
    proof {
        lemma_merge_start(r, m, e, l, h, j0 as int, j1 as int);
    }
    while rows.len() > 0 || j > j0
        invariant
            w.ents.wf(),
            w.ents@ == e,
            rows@.len() <= r.len(),
            forall|x: int| 0 <= x < rows@.len() ==> (#[trigger] rows@[x]).0@ == r[x].0 && rows@[x].1.shows(r[x].1),
            merging(r, m, e, l, h, j0 as int, j1 as int, rows@.len() as int, j as int, o),
            out@.len() == o.len(),
            forall|x: int| 0 <= x < o.len() ==> (#[trigger] out@[x]).0@ == o[x].0 && out@[x].1.shows(o[x].1),
        decreases rows@.len() + j,
    {
        let n = rows.len();
        let ghost o0 = o;
        let side = if n == 0 {
            Ord3::Less
        } else if j == j0 {
            Ord3::More
        } else {
            cmp(&rows[n - 1].0, &w.ents.at(j - 1).0)
        };
        match side {
            Ord3::More => {
                if let Some(x) = rows.pop() {
                    out.push(x);
                    proof {
                        o = o0.push(r[n - 1]);
                        lemma_merge_step(r, m, e, l, h, j0 as int, j1 as int, n as int, j as int, o0, true, false, o);
                    }
                }
            },
            _ => {
                let tie = matches!(side, Ord3::Same);
                if tie {
                    let _ = rows.pop();
                }
                if let Some(v) = &w.ents.at(j - 1).1 {
                    out.push((copy(&w.ents.at(j - 1).0), V::of(copy(v))));
                    proof {
                        o = o0.push((e[j - 1].0@, v@));
                    }
                }
                proof {
                    lemma_merge_step(r, m, e, l, h, j0 as int, j1 as int, n as int, j as int, o0, tie, true, o);
                }
                j -= 1;
            },
        }
    }
    let ghost up = out@;
    let out = reversed(out);
    proof {
        let p = filled(out@, t);
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == o[o.len() - 1 - i] && out@[i].1.shows(t[out@[i].0@]) by {
            assert(out@[i] == up[o.len() - 1 - i]);
            assert(t.contains_pair(o[o.len() - 1 - i].0, o[o.len() - 1 - i].1));
        }
        lemma_merge_end(r, m, e, l, h, j0 as int, j1 as int, o, p);
    }
    out
}

/// `merge` where all values are there.
pub fn merge_scan(rows: Vec<(Vec<u8>, Vec<u8>)>, w: &Batch, lo: &[u8], hi: Option<&[u8]>, Ghost(m): Ghost<KvMap>) -> (out:
    Vec<(Vec<u8>, Vec<u8>)>)
    requires
        w.inv(),
        is_scan(pairs_view(rows@), m, lo@, opt_view(hi)),
    ensures
        is_scan(pairs_view(out@), over(m, w@), lo@, opt_view(hi)),
{
    proof {
        lemma_rows_scan(rows@, m, lo@, opt_view(hi));
    }
    let out = merge(rows, w, lo, hi, Ghost(m));
    proof {
        lemma_rows_scan(out@, over(m, w@), lo@, opt_view(hi));
    }
    out
}

/// Keeps `most` rows; the key where the others began.
pub fn cut<V: Shown>(rows: &mut Vec<(Vec<u8>, V)>, next: Option<Vec<u8>>, most: usize, from: &[u8], to: Option<&[u8]>, Ghost(m): Ghost<
    KvMap,
>) -> (r: Option<Vec<u8>>)
    requires
        most > 0,
        is_rows(old(rows)@, m, from@, ends(next, opt_view(to))),
        goes_on(next, from@, opt_view(to)),
        next is Some ==> old(rows)@.len() > 0,
    ensures
        is_rows(final(rows)@, m, from@, ends(r, opt_view(to))),
        goes_on(r, from@, opt_view(to)),
        r is Some ==> final(rows)@.len() > 0,
        final(rows)@.len() <= most,
        final(rows)@.len() == if old(rows)@.len() > most { most as nat } else { old(rows)@.len() },
        old(rows)@.len() <= most ==> r == next,
        old(rows)@.len() > most ==> val_view(r) == Some(old(rows)@[most as int].0@),
{
    if rows.len() <= most {
        return next;
    }
    let n = copy(&rows[most].0);
    proof {
        broadcast use group_key;

        lemma_rows_cut(rows@, m, from@, ends(next, opt_view(to)), most as int);
        assert(goes_on(Some(n), from@, opt_view(to))) by {
            if let (Some(x), Some(t)) = (val_view(next), opt_view(to)) {
                lemma_lex_trans(n@, x, t);
            }
        }
    }
    rows.truncate(most);
    Some(n)
}

proof fn lemma_merge_start(r: Seq<(Bytes, Bytes)>, m: KvMap, e: Seq<WriteV>, lo: Bytes, hi: Option<Bytes>, j0: int, j1: int)
    requires
        is_scan(r, m, lo, hi),
        sorted(e),
        0 <= j0 <= j1 <= e.len(),
        forall|x: int| 0 <= x < e.len() ==> (j0 <= x < j1 <==> in_range(#[trigger] e[x].0@, lo, hi)),
    ensures
        merging(r, m, e, lo, hi, j0, j1, r.len() as int, j1, Seq::empty()),
{
    broadcast use group_key;

    lemma_set_of(e);
    let out = Seq::<(Bytes, Bytes)>::empty();
    assert forall|k: Bytes| #[trigger] over(m, set_of(e)).contains_key(k) && in_range(k, lo, hi) implies {
        ||| exists|p: int| 0 <= p < out.len() && (#[trigger] out[p]).0 == k
        ||| r.len() > 0 && lex_le(k, r[r.len() - 1].0)
        ||| j1 > j0 && lex_le(k, e[j1 - 1].0@)
    } by {
        if set_of(e).dom().contains(k) {
            let x = choose|x: int| 0 <= x < e.len() && #[trigger] e[x].0@ == k;
            assert(x < j1 - 1 ==> lex_lt(e[x].0@, e[j1 - 1].0@));
        } else {
            assert(m.contains_key(k));
            let x = choose|x: int| 0 <= x < r.len() && (#[trigger] r[x]).0 == k;
            assert(x < r.len() - 1 ==> lex_lt(r[x].0, r[r.len() - 1].0));
        }
    }
}

proof fn lemma_merge_end(
    r: Seq<(Bytes, Bytes)>,
    m: KvMap,
    e: Seq<WriteV>,
    lo: Bytes,
    hi: Option<Bytes>,
    j0: int,
    j1: int,
    out: Seq<(Bytes, Bytes)>,
    p: Seq<(Bytes, Bytes)>,
)
    requires
        merging(r, m, e, lo, hi, j0, j1, 0, j0, out),
        p.len() == out.len(),
        forall|i: int| 0 <= i < p.len() ==> #[trigger] p[i] == out[out.len() - 1 - i],
    ensures
        is_scan(p, over(m, set_of(e)), lo, hi),
{
    let t = over(m, set_of(e));
    assert forall|k: Bytes| #[trigger] t.contains_key(k) && in_range(k, lo, hi) implies exists|i: int|
        0 <= i < p.len() && (#[trigger] p[i]).0 == k by {
        let q = choose|q: int| 0 <= q < out.len() && (#[trigger] out[q]).0 == k;
        assert(p[out.len() - 1 - q].0 == k);
    }
}

} // verus!
