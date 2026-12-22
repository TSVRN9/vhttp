//! Executable key intervals, and the set of keys a transaction has observed.
use crate::batch::*;
use crate::key::*;
use crate::runs::*;
use dbspec::bytes::*;
use vstd::prelude::*;

verus! {

/// `[lo, hi)`, unbounded above when `hi` is `None`. A `hi` at or below `lo` makes it empty.
pub struct KeyRange {
    pub lo: Vec<u8>,
    pub hi: Option<Vec<u8>>,
}

impl KeyRange {
    pub open spec fn has(&self, k: Bytes) -> bool {
        in_range(k, self.lo@, val_view(self.hi))
    }
}

pub fn copy_opt(a: &Option<Vec<u8>>) -> (r: Option<Vec<u8>>)
    ensures
        val_view(r) == val_view(*a),
{
    match a {
        Some(v) => Some(copy(v)),
        None => None,
    }
}

impl KeyRange {
    /// The interval holding `k` alone.
    pub fn point(k: &[u8]) -> (r: KeyRange)
        ensures
            forall|x: Bytes| #[trigger] r.has(x) <==> x == k@,
    {
        let r = KeyRange { lo: copy(k), hi: Some(succ_of(k)) };
        proof {
            broadcast use group_key;

            assert forall|x: Bytes| #[trigger] r.has(x) <==> x == k@ by {
                lemma_succ(x, k@);
            }
        }
        r
    }

    /// Whether `k` lies below the upper end.
    pub fn below(&self, k: &[u8]) -> (b: bool)
        ensures
            b == (val_view(self.hi) matches Some(h) ==> lex_lt(k@, h)),
    {
        match &self.hi {
            Some(h) => matches!(cmp(k, h), Ord3::Less),
            None => true,
        }
    }
}

/// Some range of `s` holds `k`.
pub open spec fn held(s: Seq<KeyRange>, k: Bytes) -> bool {
    exists|i: int| 0 <= i < s.len() && #[trigger] s[i].has(k)
}

/// `h`, the upper end of a range, lies below `k`.
pub open spec fn ends_below(h: Option<Bytes>, k: Bytes) -> bool {
    h matches Some(e) && lex_lt(e, k)
}

/// In key order, none empty, and with keys between any two: the shortest list of the keys it holds.
pub open spec fn spread(s: Seq<KeyRange>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> !ends_below(val_view((#[trigger] s[i]).hi), s[i].lo@) && val_view(s[i].hi) != Some(s[i].lo@)
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> ends_below(val_view((#[trigger] s[i]).hi), (#[trigger] s[j]).lo@)
}

fn is_below(h: &Option<Vec<u8>>, k: &[u8]) -> (b: bool)
    ensures
        b == ends_below(val_view(*h), k@),
{
    match h {
        Some(e) => matches!(cmp(e, k), Ord3::Less),
        None => false,
    }
}

/// Whether the upper end `a` is at or below the upper end `b`.
fn no_higher(a: &Option<Vec<u8>>, b: &Option<Vec<u8>>) -> (r: bool)
    ensures
        r == (val_view(*b) matches Some(y) ==> (val_view(*a) matches Some(x) && lex_le(x, y))),
{
    match b {
        None => true,
        Some(y) => match a {
            None => false,
            Some(x) => {
                let c = cmp(x, y);
                proof {
                    broadcast use group_key;

                    lemma_lex_total(x@, y@);
                }
                !matches!(c, Ord3::More)
            },
        },
    }
}

/// The observed keys, as intervals. Its size is that of what was observed, however often: ranges that touch are one.
pub struct ReadSet {
    pub spans: Runs<KeyRange>,
}

impl ReadSet {
    pub open spec fn has(&self, k: Bytes) -> bool {
        held(self.spans@, k)
    }

    pub open spec fn view(&self) -> ISet<Bytes> {
        ISet::new(|k: Bytes| self.has(k))
    }

    pub open spec fn inv(&self) -> bool {
        &&& self.spans.wf()
        &&& spread(self.spans@)
    }

    pub fn new() -> (r: ReadSet)
        ensures
            r.inv(),
            r.view() == ISet::<Bytes>::empty(),
    {
        let r = ReadSet { spans: Runs::new() };
        proof {
            assert(r.view() =~= ISet::<Bytes>::empty());
        }
        r
    }

    /// The first span that does not end below `k`.
    fn first(&self, k: &[u8]) -> (n: usize)
        requires
            self.inv(),
        ensures
            n <= self.spans@.len(),
            forall|i: int| 0 <= i < n ==> ends_below(val_view((#[trigger] self.spans@[i]).hi), k@),
            forall|i: int| n <= i < self.spans@.len() ==> !ends_below(val_view((#[trigger] self.spans@[i]).hi), k@),
    {
        broadcast use group_key;

        let s = &self.spans;
        let n = s.len();
        // observing in key order is the common case
        if n == 0 || is_below(&s.at(n - 1).hi, k) {
            proof {
                assert forall|i: int| 0 <= i < n implies ends_below(val_view((#[trigger] s@[i]).hi), k@) by {
                    if i < n - 1 {
                        lemma_ends(s@, i, n - 1);
                    }
                }
            }
            return n;
        }
        let mut lo = 0usize;
        let mut hi = n - 1;
        while lo < hi
            invariant
                s.wf(),
                spread(s@),
                s@ == self.spans@,
                lo <= hi < n == s@.len(),
                forall|i: int| 0 <= i < lo ==> ends_below(val_view((#[trigger] s@[i]).hi), k@),
                forall|i: int| hi <= i < n ==> !ends_below(val_view((#[trigger] s@[i]).hi), k@),
            decreases hi - lo,
        {
            broadcast use group_key;

            let mid = lo + (hi - lo) / 2;
            if is_below(&s.at(mid).hi, k) {
                assert forall|i: int| 0 <= i < mid + 1 implies ends_below(val_view((#[trigger] s@[i]).hi), k@) by {
                    if i < mid {
                        lemma_ends(s@, i, mid as int);
                    }
                }
                lo = mid + 1;
            } else {
                assert forall|i: int| mid <= i < n implies !ends_below(val_view((#[trigger] s@[i]).hi), k@) by {
                    if i > mid {
                        lemma_ends(s@, mid as int, i);
                    }
                }
                hi = mid;
            }
        }
        lo
    }

    /// Adds `[lo, hi)`.
    pub fn add(&mut self, r: KeyRange)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            forall|k: Bytes| #[trigger] final(self).view().contains(k) <==> old(self).view().contains(k) || r.has(k),
    {
        let ghost s0 = self.spans@;
        let ghost r0 = r;
        if no_higher(&r.hi, &Some(copy(&r.lo))) {
            proof {
                lemma_empty(r0);
            }
            return;
        }
        let i = self.first(&r.lo);
        let n = self.spans.len();
        if i < n && !matches!(cmp(&r.lo, &self.spans.at(i).lo), Ord3::Less) && no_higher(&r.hi, &self.spans.at(i).hi) {
            proof {
                lemma_inside(s0[i as int], r0);
            }
            return;
        }
        // spans `i .. j` touch `r`: all become one
        let mut j = i;
        while j < n && !is_below(&r.hi, &self.spans.at(j).lo)
            invariant
                i <= j <= n == self.spans@.len(),
                self.spans.wf(),
                self.spans@ == s0,
                forall|x: int| i <= x < j ==> !ends_below(val_view(r.hi), (#[trigger] s0[x]).lo@),
            ensures
                j < n ==> ends_below(val_view(r.hi), s0[j as int].lo@),
            decreases n - j,
        {
            j += 1;
        }
        let mut lo = r.lo;
        let mut hi = r.hi;
        if i < j {
            if matches!(cmp(&self.spans.at(i).lo, &lo), Ord3::Less) {
                lo = copy(&self.spans.at(i).lo);
            }
            if !no_higher(&self.spans.at(j - 1).hi, &hi) {
                hi = copy_opt(&self.spans.at(j - 1).hi);
            }
        }
        let m = KeyRange { lo, hi };
        self.spans.insert(j, m);
        let mut x = j;
        while x > i
            invariant
                i <= x <= j <= s0.len(),
                self.spans.wf(),
                self.spans@ =~= s0.take(x as int).push(m) + s0.skip(j as int),
            decreases x,
        {
            x -= 1;
            self.spans.remove(x);
        }
        proof {
            broadcast use group_key;

            if i < n {
                lemma_lex_total(r0.lo@, s0[i as int].lo@);
            }
            if let Some(h) = val_view(r0.hi) {
                lemma_lex_total(r0.lo@, h);
            }
            let s1 = self.spans@;
            assert(s1 =~= s0.take(i as int).push(m) + s0.skip(j as int));
            lemma_joined(s0, r0, m, i as int, j as int);
            lemma_replaced_spread(s0, s1, r0, m, i as int, j as int);
            lemma_replaced(s0, s1, r0, m, i as int, j as int);
            assert forall|k: Bytes| #[trigger] self.view().contains(k) <==> old(self).view().contains(k) || r0.has(k) by {
                assert(held(s1, k) <==> r0.has(k) || held(s0, k));
            }
        }
    }

    /// Adds what `o` holds.
    pub fn join(&mut self, o: ReadSet)
        requires
            old(self).inv(),
            o.inv(),
        ensures
            final(self).inv(),
            final(self).view() == old(self).view().union(o.view()),
    {
        let ghost a = self.view();
        let ghost s = o.spans@;
        if self.spans.len() == 0 {
            proof {
                assert(a.union(o.view()) =~= o.view());
            }
            *self = o;
            return;
        }
        let n = o.spans.len();
        let mut i: usize = 0;
        while i < n
            invariant
                o.inv(),
                o.spans@ == s,
                n == s.len(),
                i <= n,
                self.inv(),
                forall|k: Bytes| #[trigger] self.view().contains(k) <==> a.contains(k) || held(s.take(i as int), k),
            decreases n - i,
        {
            let r = o.spans.at(i);
            self.add(KeyRange { lo: copy(&r.lo), hi: copy_opt(&r.hi) });
            proof {
                assert forall|k: Bytes| #[trigger] self.view().contains(k) <==> a.contains(k) || held(s.take(i + 1), k) by {
                    lemma_held_next(s, i as int, k);
                }
            }
            i += 1;
        }
        proof {
            assert(s.take(s.len() as int) =~= s);
            assert(self.view() =~= a.union(o.view()));
        }
    }
}

proof fn lemma_held_next(s: Seq<KeyRange>, j: int, k: Bytes)
    requires
        0 <= j < s.len(),
    ensures
        held(s.take(j + 1), k) <==> held(s.take(j), k) || s[j].has(k),
{
    let (p, q) = (s.take(j), s.take(j + 1));
    if held(p, k) {
        let i = choose|i: int| 0 <= i < p.len() && #[trigger] p[i].has(k);
        assert(q[i].has(k));
    }
    if held(q, k) {
        let i = choose|i: int| 0 <= i < q.len() && #[trigger] q[i].has(k);
        if i < j {
            assert(p[i].has(k));
        }
    }
    if s[j].has(k) {
        assert(q[j].has(k));
    }
}

/// Upper ends climb.
proof fn lemma_ends(s: Seq<KeyRange>, i: int, j: int)
    requires
        spread(s),
        0 <= i < j < s.len(),
    ensures
        val_view(s[i].hi) is Some,
        val_view(s[j].hi) matches Some(e) ==> lex_lt(val_view(s[i].hi)->0, e),
{
    broadcast use group_key;

    assert(ends_below(val_view(s[i].hi), s[j].lo@));
    if let Some(e) = val_view(s[j].hi) {
        lemma_lex_total(e, s[j].lo@);
    }
}

proof fn lemma_empty(r: KeyRange)
    requires
        val_view(r.hi) matches Some(h) && lex_le(h, r.lo@),
    ensures
        forall|k: Bytes| !#[trigger] r.has(k),
{
    broadcast use group_key;

}

proof fn lemma_inside(a: KeyRange, r: KeyRange)
    requires
        lex_le(a.lo@, r.lo@) || !lex_lt(r.lo@, a.lo@),
        val_view(a.hi) matches Some(y) ==> (val_view(r.hi) matches Some(x) && lex_le(x, y)),
    ensures
        forall|k: Bytes| #[trigger] r.has(k) ==> a.has(k),
{
    broadcast use group_key;

    lemma_lex_total(a.lo@, r.lo@);
}

/// `m` spans `r` and the spans `i .. j` of `s`, each of which touches `r`.
spec fn joins(s: Seq<KeyRange>, r: KeyRange, m: KeyRange, i: int, j: int) -> bool {
    &&& 0 <= i <= j <= s.len()
    &&& spread(s)
    &&& val_view(r.hi) matches Some(h) ==> lex_lt(r.lo@, h)
    &&& forall|x: int| 0 <= x < i ==> ends_below(val_view((#[trigger] s[x]).hi), r.lo@)
    &&& forall|x: int| i <= x < s.len() ==> !ends_below(val_view((#[trigger] s[x]).hi), r.lo@)
    &&& forall|x: int| i <= x < j ==> !ends_below(val_view(r.hi), (#[trigger] s[x]).lo@)
    &&& j < s.len() ==> ends_below(val_view(r.hi), s[j].lo@)
    &&& m.lo@ == (if i < j && lex_lt(s[i].lo@, r.lo@) {
        s[i].lo@
    } else {
        r.lo@
    })
    &&& val_view(m.hi) == (if i < j && !(val_view(r.hi) matches Some(y) ==> (val_view(s[j - 1].hi) matches Some(x) && lex_le(x, y))) {
        val_view(s[j - 1].hi)
    } else {
        val_view(r.hi)
    })
}

/// `m` holds the keys of `r` and of the spans it replaces, and no others.
proof fn lemma_joined(s: Seq<KeyRange>, r: KeyRange, m: KeyRange, i: int, j: int)
    requires
        joins(s, r, m, i, j),
    ensures
        forall|k: Bytes| #[trigger] m.has(k) <==> r.has(k) || exists|x: int| i <= x < j && #[trigger] s[x].has(k),
        val_view(m.hi) matches Some(h) ==> lex_lt(m.lo@, h),
{
    broadcast use group_key;

    let (rl, rh, ml, mh) = (r.lo@, val_view(r.hi), m.lo@, val_view(m.hi));
    if i < j {
        assert(s[i].lo@ == s[i].lo@ && s[j - 1].lo@ == s[j - 1].lo@);
        lemma_lex_total(s[i].lo@, rl);
        if let (Some(a), Some(b)) = (val_view(s[j - 1].hi), rh) {
            lemma_lex_total(a, b);
        }
        if let Some(a) = val_view(s[j - 1].hi) {
            lemma_lex_total(rl, a);
        }
    }
    assert forall|k: Bytes| #[trigger] m.has(k) implies r.has(k) || exists|x: int| i <= x < j && #[trigger] s[x].has(k) by {
        lemma_lex_total(k, rl);
        if let Some(h) = rh {
            lemma_lex_total(k, h);
        }
        if !r.has(k) {
            if lex_lt(k, rl) {
                // below `r`: in the first span, which does not end below `r`
                if let Some(e) = val_view(s[i].hi) {
                    lemma_lex_total(e, rl);
                }
                assert(s[i].has(k));
            } else {
                // above `r`: in the last, which does not begin above it
                lemma_lex_total(s[j - 1].lo@, rh->0);
                assert(s[j - 1].has(k));
            }
        }
    }
    assert forall|k: Bytes, x: int| i <= x < j && #[trigger] s[x].has(k) implies #[trigger] m.has(k) by {
        if x > i {
            lemma_starts(s, i, x);
        }
        if x < j - 1 {
            lemma_ends(s, x, j - 1);
        }
    }
    assert forall|k: Bytes| #[trigger] r.has(k) implies m.has(k) by {}
}

/// Lower ends climb.
proof fn lemma_starts(s: Seq<KeyRange>, i: int, j: int)
    requires
        spread(s),
        0 <= i < j < s.len(),
    ensures
        lex_lt(s[i].lo@, s[j].lo@),
{
    broadcast use group_key;

    assert(ends_below(val_view(s[i].hi), s[j].lo@));
    lemma_lex_total(val_view(s[i].hi)->0, s[i].lo@);
}

/// The list with `m` in place of the spans `i .. j`.
proof fn lemma_replaced_spread(s: Seq<KeyRange>, t: Seq<KeyRange>, r: KeyRange, m: KeyRange, i: int, j: int)
    requires
        joins(s, r, m, i, j),
        t == s.take(i).push(m) + s.skip(j),
        val_view(m.hi) matches Some(h) ==> lex_lt(m.lo@, h),
    ensures
        spread(t),
{
    broadcast use group_key;

    let n = s.len() as int;
    let d = i + 1 - j;
    assert forall|x: int| 0 <= x < t.len() implies #[trigger] t[x] == (if x < i {
        s[x]
    } else if x == i {
        m
    } else {
        s[x - d]
    }) by {}
    assert forall|x: int| 0 <= x < t.len() implies !ends_below(val_view((#[trigger] t[x]).hi), t[x].lo@) && val_view(t[x].hi)
        != Some(t[x].lo@) by {
        if x == i {
        } else if x < i {
            assert(t[x] == s[x]);
        } else {
            assert(t[x] == s[x - d]);
        }
    }
    // the spans before `m` end below it, those after begin above it
    assert forall|x: int| 0 <= x < i implies ends_below(val_view((#[trigger] s[x]).hi), m.lo@) by {
        if i < j {
            assert(ends_below(val_view(s[x].hi), s[i].lo@));
        }
    }
    assert forall|y: int| j <= y < n implies ends_below(val_view(m.hi), (#[trigger] s[y]).lo@) by {
        if y > j {
            lemma_starts(s, j, y);
        }
        if i < j {
            assert(ends_below(val_view(s[j - 1].hi), s[y].lo@));
        }
    }
    assert forall|x: int, y: int| 0 <= x < y < t.len() implies ends_below(val_view((#[trigger] t[x]).hi), (#[trigger] t[y]).lo@) by {
        let a = if x < i { x } else { x - d };
        let b = if y < i { y } else { y - d };
        if x == i {
            assert(t[y] == s[b]);
        } else if y == i {
            assert(t[x] == s[a]);
        } else {
            assert(t[x] == s[a] && t[y] == s[b]);
        }
    }
}

/// And what it holds.
proof fn lemma_replaced(s: Seq<KeyRange>, t: Seq<KeyRange>, r: KeyRange, m: KeyRange, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
        t == s.take(i).push(m) + s.skip(j),
        forall|k: Bytes| #[trigger] m.has(k) <==> r.has(k) || exists|x: int| i <= x < j && #[trigger] s[x].has(k),
    ensures
        forall|k: Bytes| #[trigger] held(t, k) <==> r.has(k) || held(s, k),
{
    let d = i + 1 - j;
    assert forall|x: int| 0 <= x < t.len() implies #[trigger] t[x] == (if x < i {
        s[x]
    } else if x == i {
        m
    } else {
        s[x - d]
    }) by {}
    assert forall|k: Bytes| #[trigger] held(t, k) <==> r.has(k) || held(s, k) by {
        assert(t[i] == m);
        if held(t, k) {
            let x = choose|x: int| 0 <= x < t.len() && #[trigger] t[x].has(k);
            if x < i {
                assert(s[x].has(k));
            } else if x > i {
                assert(s[x - d].has(k));
            } else {
                assert(m.has(k));
            }
        }
        if held(s, k) {
            let x = choose|x: int| 0 <= x < s.len() && #[trigger] s[x].has(k);
            if x < i {
                assert(t[x].has(k));
            } else if x < j {
                assert(m.has(k));
                assert(t[i].has(k));
            } else {
                assert(t[x + d].has(k));
            }
        }
        if r.has(k) {
            assert(m.has(k));
            assert(t[i].has(k));
        }
    }
}

} // verus!
