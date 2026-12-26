//! A walk over a range of an `OrderedMap` in order, one search for each batch of entries instead of one for each entry.
#[cfg(verus_only)]
use crate::codec::*;
#[cfg(verus_only)]
use crate::layout::lemma_next_key;
use crate::map::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::plan::past;
#[cfg(verus_only)]
use crate::sem::*;
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// The first batch: a search for one key by its range reads no more than it must.
const FIRST: usize = 4;

/// A batch is at most twice the one before, and `LARGEST`. So what is read ahead, and with it what another transaction can
/// conflict with, is at most as much as was asked for.
const LARGEST: usize = 256;

/// The entries from `at` up to `to`. Those up to `hi` are read and kept; what is written there from now on is not seen, so a
/// caller may write only before `at` (`lemma_written`).
pub struct Cursor {
    #[allow(dead_code)]
    at: Ghost<Bytes>,
    /// Read and not yet given out, the last first.
    rows: Vec<(Vec<u8>, Vec<u8>)>,
    /// Where to read on; `None` when all up to `to` is read.
    next: Option<Vec<u8>>,
    to: Option<Vec<u8>>,
    most: usize,
}

fn reversed(v: Vec<(Vec<u8>, Vec<u8>)>) -> (r: Vec<(Vec<u8>, Vec<u8>)>)
    ensures
        r@ == v@.reverse(),
{
    let mut v = v;
    let ghost v0 = v@;
    let mut r: Vec<(Vec<u8>, Vec<u8>)> = Vec::with_capacity(v.len());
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
    assert(r@ =~= v0.reverse());
    r
}

/// The first of a run, and what is left of it.
proof fn lemma_run_first(s: Seq<(Vec<u8>, Vec<u8>)>, m: Map<Bytes, Bytes>, lo: Bytes, hi: Option<Bytes>)
    requires
        is_run(s, m, lo, hi),
        s.len() > 0,
    ensures
        is_least_from(m, lo, s[0].0@),
        is_run(s.skip(1), m, s[0].0@ + seq![0u8], hi),
{
    let k = s[0].0@;
    let t = s.skip(1);
    assert(between(k, lo, hi));
    lemma_bytes_flip(k, k);
    assert forall|j: Bytes| #[trigger] m.dom().contains(j) && bytes_cmp(lo, j) != Ordering::Greater implies bytes_cmp(k, j)
        != Ordering::Greater by {
        if between(j, lo, hi) {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0@ == j;
            assert(i > 0 ==> bytes_lt(s[0].0@, s[i].0@));
            lemma_bytes_eq(k, k);
        } else {
            lemma_bytes_flip(j, hi->0);
            lemma_bytes_trans(k, hi->0, j);
        }
    }
    assert forall|i: int| 0 <= i < t.len() implies between((#[trigger] t[i]).0@, k + seq![0u8], hi) && m.dom().contains(t[i].0@)
        && m[t[i].0@] == t[i].1@ by {
        assert(t[i] == s[i + 1]);
        assert(bytes_lt(s[0].0@, s[i + 1].0@));
        lemma_next_key(k, t[i].0@);
    }
    assert forall|j: Bytes| #[trigger] m.dom().contains(j) && between(j, k + seq![0u8], hi) implies exists|i: int|
        0 <= i < t.len() && (#[trigger] t[i]).0@ == j by {
        lemma_next_key(k, j);
        lemma_bytes_trans(lo, k, j);
        let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0@ == j;
        lemma_bytes_eq(k, j);
        assert(t[i - 1] == s[i]);
    }
}

/// A run after an empty stretch.
proof fn lemma_run_after(s: Seq<(Vec<u8>, Vec<u8>)>, m: Map<Bytes, Bytes>, lo: Bytes, mid: Bytes, hi: Option<Bytes>)
    requires
        is_run(Seq::empty(), m, lo, Some(mid)),
        bytes_cmp(lo, mid) != Ordering::Greater,
        is_run(s, m, mid, hi),
    ensures
        is_run(s, m, lo, hi),
{
    assert forall|i: int| 0 <= i < s.len() implies between((#[trigger] s[i]).0@, lo, hi) by {
        lemma_bytes_trans(lo, mid, s[i].0@);
    }
    assert forall|k: Bytes| #[trigger] m.dom().contains(k) && between(k, lo, hi) implies between(k, mid, hi) by {
        assert(!between(k, lo, Some(mid)));
        lemma_bytes_flip(k, mid);
    }
}

impl Cursor {
    pub closed spec fn at(&self) -> Bytes {
        self.at@
    }

    pub closed spec fn to(&self) -> Option<Bytes> {
        opt_view(self.to)
    }

    spec fn hi(&self) -> Option<Bytes> {
        match self.next {
            Some(n) => Some(n@),
            None => self.to(),
        }
    }

    /// What is kept is what `m` holds.
    pub closed spec fn good(&self, m: Map<Bytes, Bytes>) -> bool {
        &&& self.most > 0
        &&& is_run(self.rows@.reverse(), m, self.at(), self.hi())
        &&& self.next matches Some(n) ==> bytes_cmp(self.at(), n@) != Ordering::Greater && (self.to() matches Some(t) ==> self.at()
            == n@ || bytes_lt(n@, t))
    }

    /// A walk of `[from, to)`. It has read nothing.
    pub fn new(from: Vec<u8>, to: Option<Vec<u8>>) -> (r: Self)
        ensures
            r.at() == from@,
            r.to() == opt_view(to),
            forall|m: Map<Bytes, Bytes>| #[trigger] r.good(m),
    {
        let r = Cursor { at: Ghost(from@), rows: Vec::new(), next: Some(from), to, most: FIRST };
        proof {
            lemma_bytes_eq(from@, from@);
            assert(r.rows@.reverse() =~= Seq::empty());
            assert forall|m: Map<Bytes, Bytes>| #[trigger] r.good(m) by {
                assert forall|k: Bytes| #[trigger] m.dom().contains(k) implies !between(k, r.at(), r.hi()) by {
                    lemma_bytes_flip(k, from@);
                }
            }
        }
        r
    }

    /// Writes before `at` leave the cursor good.
    pub proof fn lemma_written(&self, m: Map<Bytes, Bytes>, w: Map<Bytes, Bytes>)
        requires
            self.good(m),
            forall|k: Bytes| bytes_cmp(self.at(), k) != Ordering::Greater ==> (#[trigger] m.dom().contains(k) <==> w.dom().contains(k)),
            forall|k: Bytes|
                bytes_cmp(self.at(), k) != Ordering::Greater && #[trigger] w.dom().contains(k) ==> m.dom().contains(k) && m[k] == w[k],
        ensures
            self.good(w),
    {
        let s = self.rows@.reverse();
        assert forall|i: int| 0 <= i < s.len() implies between((#[trigger] s[i]).0@, self.at(), self.hi()) && w.dom().contains(
            s[i].0@,
        ) && w[s[i].0@] == s[i].1@ by {
            assert(m.dom().contains(s[i].0@));
        }
        assert forall|k: Bytes| #[trigger] w.dom().contains(k) && between(k, self.at(), self.hi()) implies exists|i: int|
            0 <= i < s.len() && (#[trigger] s[i]).0@ == k by {
            assert(m.dom().contains(k));
        }
    }

    /// The first entry at or after `at`, if it is before `to`. At most one `chunk`, and none while entries are at hand.
    pub fn next<M: OrderedMap>(&mut self, m: &mut Meter<M>) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, M::Error>)
        requires
            old(m).inv(),
            !old(m).failed(),
            old(self).good(old(m).view()),
        ensures
            final(m).inv(),
            final(m).work() == (Work { reads: old(m).work().reads + 1, ..old(m).work() }),
            final(m).base() == old(m).base(),
            final(m).failed() <==> r is Err,
            final(self).to() == old(self).to(),
            r matches Ok(o) ==> {
                &&& final(m).view() == old(m).view()
                &&& final(self).good(final(m).view())
                &&& match o {
                    Some((k, v)) => {
                        &&& is_least_from(old(m).view(), old(self).at(), k@)
                        &&& between(k@, old(self).at(), old(self).to())
                        &&& old(m).view()[k@] == v@
                        &&& final(self).at() == k@ + seq![0u8]
                    },
                    None => {
                        &&& forall|j: Bytes| #[trigger] old(m).view().dom().contains(j) ==> !between(j, old(self).at(), old(self).to())
                        &&& final(self).at() == old(self).at()
                    },
                }
            },
    {
        if self.rows.len() == 0 {
            self.fill(m)?;
        } else {
            m.asked();
        }
        proof {
            self.lemma_next(m.view());
        }
        let ghost s = self.rows@.reverse();
        match self.rows.pop() {
            None => {
                assert(self.rows@.reverse() =~= s);
                Ok(None)
            },
            Some((k, x)) => {
                proof {
                    self.at@ = k@ + seq![0u8];
                    assert(s[0] == (k, x));
                    assert(self.rows@.reverse() =~= s.skip(1));
                }
                Ok(Some((k, x)))
            },
        }
    }

    /// What the entries at hand say.
    proof fn lemma_next(&self, m: Map<Bytes, Bytes>)
        requires
            self.good(m),
            self.rows@.len() > 0 || self.next is None,
        ensures
            ({
                let s = self.rows@.reverse();
                let k = s.first().0@;
                let at = k + seq![0u8];
                if s.len() > 0 {
                    &&& is_least_from(m, self.at(), k)
                    &&& between(k, self.at(), self.to())
                    &&& m[k] == s[0].1@
                    &&& is_run(s.skip(1), m, at, self.hi())
                    &&& self.next matches Some(n) ==> bytes_cmp(at, n@) != Ordering::Greater && (self.to() matches Some(t) ==> bytes_lt(n@, t))
                } else {
                    forall|j: Bytes| #[trigger] m.dom().contains(j) ==> !between(j, self.at(), self.to())
                }
            }),
    {
        let s = self.rows@.reverse();
        if s.len() > 0 {
            lemma_run_first(s, m, self.at(), self.hi());
            let k = s[0].0@;
            assert(between(k, self.at(), self.hi()));
            if let Some(n) = opt_view(self.next) {
                lemma_next_key(k, n);
                lemma_bytes_flip(k, n);
                if let Some(t) = self.to() {
                    lemma_bytes_trans(k, n, t);
                }
            }
        }
    }

    /// Reads the next batch.
    fn fill<M: OrderedMap>(&mut self, m: &mut Meter<M>) -> (r: Result<(), M::Error>)
        requires
            old(m).inv(),
            !old(m).failed(),
            old(self).good(old(m).view()),
            old(self).rows@.len() == 0,
        ensures
            final(m).inv(),
            final(m).work() == (Work { reads: old(m).work().reads + 1, ..old(m).work() }),
            final(m).base() == old(m).base(),
            final(m).failed() <==> r is Err,
            final(self).to() == old(self).to(),
            final(self).at() == old(self).at(),
            r is Ok ==> {
                &&& final(m).view() == old(m).view()
                &&& final(self).good(final(m).view())
                &&& final(self).rows@.len() > 0 || final(self).next is None
            },
    {
        hide(is_run);
        let ghost at = self.at@;
        assert(self.rows@.reverse() =~= Seq::empty());
        let c = match &self.next {
            None => {
                m.asked();
                return Ok(());
            },
            Some(n) => {
                let to = match &self.to {
                    Some(t) => Some(t.as_slice()),
                    None => None,
                };
                m.chunk(n.as_slice(), to, self.most)?
            },
        };
        proof {
            lemma_run_after(c.rows@, m.view(), at, self.next->0@, c.end(self.to()));
            if let Some(n) = opt_view(c.next) {
                lemma_bytes_trans(at, self.next->0@, n);
            }
            assert(c.rows@.reverse().reverse() =~= c.rows@);
        }
        self.rows = reversed(c.rows);
        self.next = c.next;
        if self.most <= LARGEST / 2 {
            self.most = self.most * 2;
        }
        Ok(())
    }
}

// ---- the end of a prefix ----

/// The least string after all that begin with `p`; `None` when there is none.
pub open spec fn cap(p: Bytes) -> Option<Bytes>
    decreases p.len(),
{
    if p.len() == 0 {
        None
    } else {
        match cap(p.skip(1)) {
            Some(t) => Some(seq![p[0]] + t),
            None => if p[0] < 255 {
                Some(seq![(p[0] + 1) as u8])
            } else {
                None
            },
        }
    }
}

/// `[p, cap(p))` is what begins with `p`.
pub proof fn lemma_cap(p: Bytes, k: Bytes)
    ensures
        between(k, p, cap(p)) <==> exists|s: Bytes| k == #[trigger] (p + s),
    decreases p.len(),
{
    let hit = exists|s: Bytes| k == #[trigger] (p + s);
    if p.len() == 0 {
        assert(k =~= p + k);
    } else {
        let q = p.skip(1);
        let l = k.skip(1);
        lemma_cap(q, l);
        if k.len() == 0 {
            assert(!hit);
        } else if k[0] == p[0] {
            if let Some(t) = cap(q) {
                assert((seq![p[0]] + t).skip(1) =~= t);
            }
            assert(between(k, p, cap(p)) == between(l, q, cap(q)));
            assert(hit == exists|s: Bytes| l == #[trigger] (q + s)) by {
                if hit {
                    let s = choose|s: Bytes| k == #[trigger] (p + s);
                    assert(l =~= q + s);
                }
                if exists|s: Bytes| l == #[trigger] (q + s) {
                    let s = choose|s: Bytes| l == #[trigger] (q + s);
                    assert(k =~= seq![p[0]] + l);
                    assert(p =~= seq![p[0]] + q);
                    assert(seq![p[0]] + q + s =~= seq![p[0]] + (q + s));
                    assert(k == p + s);
                }
            }
        } else {
            if hit {
                let s = choose|s: Bytes| k == #[trigger] (p + s);
                assert((p + s)[0] == p[0]);
            }
            reveal_with_fuel(bytes_cmp, 2);
            if cap(p) is Some && k[0] == cap(p)->0[0] {
                assert(cap(p)->0.skip(1) =~= Seq::<u8>::empty());
            }
            assert(!between(k, p, cap(p)));
        }
    }
}

/// `cap` from its end.
proof fn lemma_cap_at(p: Bytes, j: int)
    requires
        -1 <= j < p.len(),
        forall|i: int| j < i < p.len() ==> p[i] == 255,
        j >= 0 ==> p[j] < 255,
    ensures
        cap(p) == if j < 0 {
            None
        } else {
            Some(p.take(j).push((p[j] + 1) as u8))
        },
    decreases p.len(),
{
    if p.len() > 0 {
        let q = p.skip(1);
        if j >= 1 {
            lemma_cap_at(q, j - 1);
            assert(seq![p[0]] + q.take(j - 1).push((q[j - 1] + 1) as u8) =~= p.take(j).push((p[j] + 1) as u8));
        } else {
            lemma_cap_at(q, -1);
            if j == 0 {
                assert(seq![(p[0] + 1) as u8] =~= p.take(0).push((p[0] + 1) as u8));
            }
        }
    }
}

/// `b` is less than `k` and does not begin it, so `k` is past the bounds `b`.
proof fn lemma_past_or_begins(b: SRow, k: SRow)
    requires
        row_cmp(b, k) == Ordering::Less,
        !past(b, k),
    ensures
        b.len() <= k.len(),
        k == b + k.skip(b.len() as int),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(k =~= b + k.skip(0));
    } else {
        lemma_val_eq(b[0], k[0]);
        lemma_past_or_begins(b.skip(1), k.skip(1));
        assert(k =~= b + k.skip(b.len() as int)) by {
            assert(k.skip(1).skip(b.len() - 1) =~= k.skip(b.len() as int));
            assert(b =~= seq![b[0]] + b.skip(1));
            assert(k =~= seq![k[0]] + k.skip(1));
        }
    }
}

/// A key (under any head `h`) that is not before the `cap` of the upper bounds `b` is past them: a scan that ends there misses
/// no row.
pub proof fn lemma_cap_past(h: Bytes, b: SRow, k: SRow)
    requires
        cap(h + enc_vals(b)) matches Some(t) && !bytes_lt(h + enc_vals(k), t),
    ensures
        past(b, k),
{
    let p = h + enc_vals(b);
    let e = h + enc_vals(k);
    let t = cap(p)->0;
    lemma_cap(p, p);
    assert(p =~= p + Seq::<u8>::empty());
    lemma_cap(p, e);
    lemma_bytes_flip(e, t);
    lemma_bytes_trans(p, t, e);
    lemma_prefix(h, enc_vals(b), enc_vals(k));
    lemma_enc_cmp(b, k);
    if !past(b, k) {
        lemma_past_or_begins(b, k);
        lemma_enc_vals_add(b, k.skip(b.len() as int));
        assert(e =~= p + enc_vals(k.skip(b.len() as int)));
    }
}

pub fn cap_exec(p: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        opt_view(r) == cap(p@),
{
    let mut j = p.len();
    while j > 0 && p[j - 1] == 255
        invariant
            j <= p@.len(),
            forall|i: int| j <= i < p@.len() ==> p@[i] == 255,
        decreases j,
    {
        j -= 1;
    }
    proof {
        lemma_cap_at(p@, j - 1);
    }
    if j == 0 {
        return None;
    }
    let mut out = copy_bytes(vstd::slice::slice_subrange(p, 0, j - 1));
    out.push(p[j - 1] + 1);
    assert(out@ =~= p@.take(j - 1).push((p@[j - 1] + 1) as u8));
    Some(out)
}

} // verus!
