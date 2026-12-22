//! `VersionedStore` on `dbspec::seams::Kv`. The `Kv` holds the newest version and its atomic batch is the commit log, and a version
//! is durable when the `Kv` has synced its batch (`dur`). The older versions that open snapshots still read are kept in memory
//! as undo records: what each key that was written since such a version held then (as InnoDB does; a crash needs none of them).
//! There is one record from a version that is read to the next one that is; the versions between them are gone (`merge`). So
//! an old snapshot costs a read one search for each version still open, however many commits there were.
use crate::batch::*;
use crate::key::*;
use crate::merge::*;
use crate::model::*;
use crate::range::*;
use crate::runs::*;
use crate::store::*;
use dbspec::bytes::*;
use dbspec::seams::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

pub struct Mvcc<K: Kv> {
    kv: K,
    base: u64,
    /// The versions before the newest that can still be read, oldest first.
    marks: Vec<u64>,
    /// `undo[i]` leads back to version `marks[i]` from the one after it, `marks[i + 1]` or `top`.
    undo: Vec<Batch>,
    /// The newest version.
    top: u64,
    dead: bool,
    /// The newest durable version, at most: exactly, while the store is in use.
    dur: u64,
    v: Ghost<StoreView>,
}

/// The keys of `m` at and after `from`.
spec fn from_on(m: KvMap, from: Bytes) -> Set<Bytes> {
    m.dom().filter(|k: Bytes| lex_le(from, k))
}

/// They are fewer beyond one of them.
proof fn lemma_from_on(m: KvMap, from: Bytes, k: Bytes, next: Bytes)
    requires
        m.contains_key(k),
        in_range(k, from, Some(next)),
        lex_lt(from, next),
    ensures
        from_on(m, next).len() < from_on(m, from).len(),
{
    broadcast use group_key;

    let (a, b) = (from_on(m, next), from_on(m, from));
    assert forall|x: Bytes| #[trigger] a.contains(x) implies b.remove(k).contains(x) by {}
    assert(b.contains(k));
    vstd::set_lib::lemma_len_subset(a, b.remove(k));
}

/// Writing back what each written key held restores the contents.
proof fn lemma_undo(s: KvMap, e: Seq<WriteV>, u: Seq<WriteV>)
    requires
        sorted(e),
        u.len() == e.len(),
        forall|i: int|
            0 <= i < e.len() ==> (#[trigger] u[i]).0@ == e[i].0@ && val_view(u[i].1) == lookup(s, e[i].0@),
    ensures
        sorted(u),
        set_of(u).dom() == set_of(e).dom(),
        over(over(s, set_of(e)), set_of(u)) == s,
{
    assert forall|i: int, j: int| 0 <= i < j < u.len() implies lex_lt(#[trigger] u[i].0@, #[trigger] u[j].0@) by {
        assert(lex_lt(e[i].0@, e[j].0@));
    }
    lemma_set_of(e);
    lemma_set_of(u);
    let (a, b) = (set_of(e), set_of(u));
    assert forall|k: Bytes| a.dom().contains(k) <==> b.dom().contains(k) by {
        if a.dom().contains(k) {
            let i = choose|i: int| 0 <= i < e.len() && #[trigger] e[i].0@ == k;
            assert(u[i].0@ == k);
        }
        if b.dom().contains(k) {
            let i = choose|i: int| 0 <= i < u.len() && #[trigger] u[i].0@ == k;
            assert(e[i].0@ == k);
        }
    }
    assert(a.dom() =~= b.dom());
    let t = over(over(s, a), b);
    assert forall|k: Bytes| #[trigger] lookup(t, k) == lookup(s, k) by {
        lemma_over(over(s, a), b, k);
        lemma_over(s, a, k);
        if b.dom().contains(k) {
            let i = choose|i: int| 0 <= i < u.len() && #[trigger] u[i].0@ == k;
            assert(b[k] == val_view(u[i].1));
        }
    }
    lemma_map_ext(t, s);
}

/// Some version from `a` up to `b` changed `k`.
spec fn written(v: StoreView, a: int, b: int, k: Bytes) -> bool {
    exists|j: int| a <= j < b && #[trigger] v.writes[j - v.base].dom().contains(k)
}

/// What was written in two spans.
proof fn lemma_written_split(v: StoreView, p: int, q: int, z: int, k: Bytes)
    requires
        p <= q <= z,
    ensures
        written(v, p, z, k) <==> written(v, p, q, k) || written(v, q, z, k),
{
    if written(v, p, z, k) {
        let w = choose|w: int| p <= w < z && #[trigger] v.writes[w - v.base].dom().contains(k);
        assert(w < q ==> written(v, p, q, k));
        assert(w >= q ==> written(v, q, z, k));
    }
}

proof fn lemma_written(v: StoreView, w: StoreView, a: int, b: int, k: Bytes)
    requires
        v.base <= a,
        w.base <= a,
        forall|j: int| a <= j < b ==> #[trigger] v.writes[j - v.base] == w.writes[j - w.base],
    ensures
        written(v, a, b, k) == written(w, a, b, k),
{
    if written(v, a, b, k) {
        let j = choose|j: int| a <= j < b && #[trigger] v.writes[j - v.base].dom().contains(k);
        assert(w.writes[j - w.base].dom().contains(k));
    }
    if written(w, a, b, k) {
        let j = choose|j: int| a <= j < b && #[trigger] w.writes[j - w.base].dom().contains(k);
        assert(v.writes[j - v.base] == w.writes[j - w.base]);
    }
}

/// Back from `s` by `b` and then by `a` is back by both as one.
proof fn lemma_fold(s: KvMap, a: Writes, b: Writes, u: Writes)
    requires
        is_fold(u, a, b),
    ensures
        over(s, u) == over(over(s, b), a),
{
    let (x, y) = (over(s, u), over(over(s, b), a));
    assert forall|k: Bytes| #[trigger] lookup(x, k) == lookup(y, k) by {
        lemma_over(s, u, k);
        lemma_over(s, b, k);
        lemma_over(over(s, b), a, k);
        assert(u.dom().contains(k) <==> a.dom().contains(k) || b.dom().contains(k));
    }
    lemma_map_ext(x, y);
}

impl<K: Kv> Mvcc<K> {
    /// The version with the number `i` of those that can be read.
    spec fn mark(&self, i: int) -> int {
        if i < self.marks@.len() {
            self.marks@[i] as int
        } else {
            self.top as int
        }
    }

    spec fn undoes(&self, i: int) -> bool {
        let v = self.v@;
        &&& self.undo@[i].inv()
        &&& over(v.at(self.mark(i + 1)), self.undo@[i]@) == v.at(self.mark(i))
        &&& forall|k: Bytes| #[trigger] self.undo@[i]@.dom().contains(k) <==> written(v, self.mark(i), self.mark(i + 1), k)
    }

    spec fn ok(&self) -> bool {
        let v = self.v@;
        &&& self.kv.wf()
        &&& v.ok()
        &&& v.base == self.base
        &&& v.dead == self.dead
        &&& v.durable == self.dur
        &&& v.latest() == self.top
        &&& self.marked()
        &&& settled(self.kv.hist(), v)
        &&& v.dead ==> self.kv.lent() is None
        &&& !v.dead ==> !self.kv.dead() && v.at(v.latest() as int) == self.kv.view() && v.at(v.durable as int) == self.kv.synced()
        &&& forall|i: int| 0 <= i < self.undo@.len() ==> #[trigger] self.undoes(i)
    }

    spec fn marked(&self) -> bool {
        &&& self.undo@.len() == self.marks@.len()
        &&& self.mark(0) == self.base
        &&& forall|i: int, j: int| 0 <= i < j <= self.marks@.len() ==> #[trigger] self.mark(i) < #[trigger] self.mark(j)
    }

    /// The newest version that can be read and is not above `ver`.
    fn place(&self, ver: u64) -> (i: usize)
        requires
            self.marked(),
            self.base <= ver,
        ensures
            i <= self.marks@.len(),
            self.mark(i as int) <= ver,
            i < self.marks@.len() ==> ver < self.mark(i + 1),
            self.vers().contains(ver as nat) ==> self.mark(i as int) == ver,
    {
        let n = self.marks.len();
        let i = if ver >= self.top {
            n
        } else {
            let (mut lo, mut hi) = (0, n);
            assert(self.mark(n as int) == self.top);
            while hi - lo > 1
                invariant
                    self.marked(),
                    n == self.marks@.len(),
                    lo < hi <= n,
                    self.mark(lo as int) <= ver < self.mark(hi as int),
                decreases hi - lo,
            {
                let mid = lo + (hi - lo) / 2;
                assert(self.mark(mid as int) == self.marks@[mid as int]);
                if self.marks[mid] <= ver {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            lo
        };
        proof {
            if self.vers().contains(ver as nat) {
                let j = choose|j: int| 0 <= j < self.vers().len() && self.vers()[j] == ver;
                assert(self.mark(j) == ver);
                if j < i {
                    assert(self.mark(j) < self.mark(i as int));
                } else if j > i {
                    assert(j == i + 1 || self.mark(i + 1) < self.mark(j));
                }
            }
        }
        i
    }

    proof fn lemma_kept(&self, ver: nat)
        requires
            self.ok(),
            self.vers().contains(ver),
        ensures
            self.v@.holds(ver as int),
    {
        let j = choose|j: int| 0 <= j < self.vers().len() && self.vers()[j] == ver;
        assert(self.mark(j) == ver);
        assert(j > 0 ==> self.mark(0) < self.mark(j));
        assert(j < self.marks@.len() ==> self.mark(j) < self.mark(self.marks@.len() as int));
    }

    /// The same versions.
    proof fn lemma_marked_as(&self, b: &Self)
        requires
            self.marked(),
            b.undo == self.undo,
            b.marks == self.marks,
            b.top == self.top,
            b.base == self.base,
        ensures
            b.marked(),
            b.vers() == self.vers(),
    {
        assert forall|i: int| #[trigger] b.mark(i) == self.mark(i) by {}
        assert(b.vers() =~= self.vers());
    }

    /// Record `i` is as good for `b`, with the same versions and records.
    proof fn lemma_undoes_as(&self, b: &Self, i: int)
        requires
            self.undoes(i),
            0 <= i < self.undo@.len(),
            b.undo == self.undo,
            b.marks == self.marks,
            b.top == self.top,
            b.v@.base == self.v@.base,
            b.v@.state == self.v@.state,
            b.v@.writes == self.v@.writes,
        ensures
            b.undoes(i),
    {
        assert forall|k: Bytes| #[trigger] b.undo@[i]@.dom().contains(k) <==> written(b.v@, b.mark(i), b.mark(i + 1), k) by {
            assert(self.undo@[i]@.dom().contains(k) <==> written(self.v@, self.mark(i), self.mark(i + 1), k));
            assert(written(b.v@, b.mark(i), b.mark(i + 1), k) == written(self.v@, self.mark(i), self.mark(i + 1), k));
        }
    }

    /// One more version, and the record that leads back from it.
    proof fn lemma_grown(&self, a: &Self, w: Writes)
        requires
            a.ok(),
            self.undo@.len() == a.undo@.len() + 1,
            forall|i: int| 0 <= i < a.undo@.len() ==> self.undo@[i] == a.undo@[i],
            self.marks@ == a.marks@.push(a.top),
            self.top == a.top + 1,
            self.base == a.base,
            self.v@ == (StoreView { durable: self.v@.durable, ..a.v@.appended(w) }),
            self.undo@.last().inv(),
            self.undo@.last()@.dom() == w.dom(),
            over(self.v@.at(self.top as int), self.undo@.last()@) == a.v@.at(a.top as int),
        ensures
            self.marked(),
            forall|i: int| 0 <= i < self.undo@.len() ==> #[trigger] self.undoes(i),
            forall|v: nat| #[trigger] self.vers().contains(v) <==> a.vers().contains(v) || v == a.v@.latest() + 1,
    {
        let (v, n) = (a.v@, self.v@);
        let l = a.undo@.len() as int;
        lemma_at_appended(v, w);
        assert forall|x: int| #[trigger] n.at(x) == v.appended(w).at(x) by {}
        assert forall|i: int| 0 <= i <= l implies #[trigger] self.mark(i) == a.mark(i) by {}
        assert(self.mark(l + 1) == a.top + 1);
        assert forall|i: int, j: int| 0 <= i < j <= self.marks@.len() implies #[trigger] self.mark(i) < #[trigger] self.mark(j) by {
            assert(i < l ==> a.mark(i) < a.mark(l));
            assert(j <= l ==> a.mark(i) < a.mark(j));
        }
        assert forall|i: int| 0 <= i < self.undo@.len() implies #[trigger] self.undoes(i) by {
            let (p, q) = (self.mark(i), self.mark(i + 1));
            assert(i > 0 ==> a.mark(0) < a.mark(i));
            assert(v.holds(p));
            assert(n.at(p) == v.at(p));
            if i < l {
                assert(a.undoes(i));
                assert(a.mark(i) < a.mark(i + 1));
                assert(i + 1 < l ==> a.mark(i + 1) < a.mark(l));
                assert(v.holds(q));
                assert(n.at(q) == v.at(q));
                assert forall|k: Bytes| #[trigger] self.undo@[i]@.dom().contains(k) <==> written(n, p, q, k) by {
                    assert(a.undo@[i]@.dom().contains(k) <==> written(v, p, q, k));
                    lemma_written(v, n, p, q, k);
                }
            } else {
                assert(n.writes[a.top - n.base] == w);
                assert forall|k: Bytes| #[trigger] self.undo@[i]@.dom().contains(k) <==> written(n, p, q, k) by {
                    if w.dom().contains(k) {
                        assert(n.writes[p - n.base].dom().contains(k));
                    }
                }
            }
        }
        assert forall|x: nat| #[trigger] self.vers().contains(x) <==> a.vers().contains(x) || x == v.latest() + 1 by {
            if a.vers().contains(x) {
                let j = choose|j: int| 0 <= j < a.vers().len() && a.vers()[j] == x;
                assert(self.mark(j) == a.mark(j));
                assert(self.vers()[j] == x);
            }
            assert(self.vers()[l + 1] == a.top + 1);
            if self.vers().contains(x) {
                let j = choose|j: int| 0 <= j < self.vers().len() && self.vers()[j] == x;
                if j <= l {
                    assert(self.mark(j) == a.mark(j));
                    assert(a.vers()[j] == x);
                }
            }
        }
    }

    /// Version `mark(i)` is gone, and records `i - 1` and `i` are one.
    proof fn lemma_merged(&self, a: &Self, i: int, x: Writes, y: Writes)
        requires
            a.ok(),
            0 < i < a.marks@.len(),
            x == a.undo@[i - 1]@,
            y == a.undo@[i]@,
            self.marks@ == a.marks@.remove(i),
            self.undo@.len() == a.undo@.len() - 1,
            forall|j: int| 0 <= j < i - 1 ==> self.undo@[j] == a.undo@[j],
            forall|j: int| i <= j < self.undo@.len() ==> self.undo@[j] == a.undo@[j + 1],
            self.undo@[i - 1].inv(),
            is_fold(self.undo@[i - 1]@, x, y),
            over(a.v@.at(a.mark(i + 1)), self.undo@[i - 1]@) == over(over(a.v@.at(a.mark(i + 1)), y), x),
            self.top == a.top,
            self.base == a.base,
            self.v == a.v,
        ensures
            self.marked(),
            forall|j: int| 0 <= j < self.undo@.len() ==> #[trigger] self.undoes(j),
            forall|v: nat| #[trigger] self.vers().contains(v) <==> a.vers().contains(v) && v != a.mark(i),
    {
        hide(Mvcc::undoes);
        hide(is_fold);
        hide(settled);
        self.lemma_merged_vers(a, i);
        assert(self.v@ == a.v@);
        assert forall|j: int| 0 <= j < self.undo@.len() implies #[trigger] self.undoes(j) by {
            if j == i - 1 {
                assert(a.undoes(i - 1));
                assert(a.undoes(i));
                self.lemma_merged_one(a, i);
            } else {
                let o = if j < i {
                    j
                } else {
                    j + 1
                };
                assert(a.undoes(o));
                self.lemma_moved(a, j, o);
            }
        }
    }

    /// A record that moved says the same.
    proof fn lemma_moved(&self, a: &Self, j: int, o: int)
        requires
            a.undoes(o),
            self.undo@[j] == a.undo@[o],
            self.mark(j) == a.mark(o),
            self.mark(j + 1) == a.mark(o + 1),
            self.v@ == a.v@,
        ensures
            self.undoes(j),
    {
        let (v, p, q) = (a.v@, a.mark(o), a.mark(o + 1));
        assert forall|k: Bytes| #[trigger] self.undo@[j]@.dom().contains(k) <==> written(v, p, q, k) by {
            assert(a.undo@[o]@.dom().contains(k) <==> written(v, p, q, k));
        }
    }

    /// The record made of two says what both said.
    proof fn lemma_merged_one(&self, a: &Self, i: int)
        requires
            a.marked(),
            0 < i < a.marks@.len(),
            a.undoes(i - 1),
            a.undoes(i),
            self.mark(i - 1) == a.mark(i - 1),
            self.mark(i) == a.mark(i + 1),
            self.undo@[i - 1].inv(),
            is_fold(self.undo@[i - 1]@, a.undo@[i - 1]@, a.undo@[i]@),
            over(a.v@.at(a.mark(i + 1)), self.undo@[i - 1]@) == over(over(a.v@.at(a.mark(i + 1)), a.undo@[i]@), a.undo@[i - 1]@),
            self.v@ == a.v@,
        ensures
            self.undoes(i - 1),
    {
        let v = a.v@;
        let (p, q, z) = (a.mark(i - 1), a.mark(i), a.mark(i + 1));
        assert(p < q && q < z);
        let (u, x, y) = (self.undo@[i - 1]@, a.undo@[i - 1]@, a.undo@[i]@);
        assert forall|k: Bytes| #[trigger] u.dom().contains(k) <==> written(v, p, z, k) by {
            assert(x.dom().contains(k) <==> written(v, p, q, k));
            assert(y.dom().contains(k) <==> written(v, q, z, k));
            lemma_written_split(v, p, q, z, k);
        }
    }

    proof fn lemma_merged_vers(&self, a: &Self, i: int)
        requires
            a.marked(),
            0 < i < a.marks@.len(),
            self.marks@ == a.marks@.remove(i),
            self.undo@.len() == a.undo@.len() - 1,
            self.top == a.top,
            self.base == a.base,
        ensures
            self.marked(),
            forall|j: int| 0 <= j <= self.marks@.len() ==> #[trigger] self.mark(j) == a.mark(if j < i { j } else { j + 1 }),
            forall|v: nat| #[trigger] self.vers().contains(v) <==> a.vers().contains(v) && v != a.mark(i),
    {
        let l = self.marks@.len() as int;
        assert forall|j: int| 0 <= j <= l implies #[trigger] self.mark(j) == a.mark(if j < i { j } else { j + 1 }) by {}
        assert forall|j: int, k: int| 0 <= j < k <= l implies #[trigger] self.mark(j) < #[trigger] self.mark(k) by {
            assert(a.mark(if j < i { j } else { j + 1 }) < a.mark(if k < i { k } else { k + 1 }));
        }
        assert forall|x: nat| #[trigger] self.vers().contains(x) <==> a.vers().contains(x) && x != a.mark(i) by {
            if self.vers().contains(x) {
                let j = choose|j: int| 0 <= j < self.vers().len() && self.vers()[j] == x;
                let o = if j < i {
                    j
                } else {
                    j + 1
                };
                assert(self.mark(j) == a.mark(o));
                assert(a.vers()[o] == x);
                assert(o < i ==> a.mark(o) < a.mark(i));
                assert(o > i ==> a.mark(i) < a.mark(o));
            }
            if a.vers().contains(x) && x != a.mark(i) {
                let o = choose|o: int| 0 <= o < a.vers().len() && a.vers()[o] == x;
                let j = if o < i {
                    o
                } else {
                    o - 1
                };
                assert(self.mark(j) == a.mark(o));
                assert(self.vers()[j] == x);
            }
        }
    }

    /// The first `n` versions are gone.
    proof fn lemma_forgot(&self, a: &Self, n: int)
        requires
            a.ok(),
            self.marked(),
            0 <= n <= a.marks@.len(),
            self.marks@ == a.marks@.skip(n),
            self.undo@ == a.undo@.skip(n),
            self.top == a.top,
            self.base == a.mark(n),
            self.v@ == a.v@.forgot(a.mark(n)),
        ensures
            forall|j: int| 0 <= j < self.undo@.len() ==> #[trigger] self.undoes(j),
    {
        hide(Mvcc::undoes);
        hide(settled);
        let m = a.mark(n);
        assert(n > 0 ==> a.mark(0) < a.mark(n));
        assert(n < a.marks@.len() ==> a.mark(n) < a.mark(a.marks@.len() as int));
        assert forall|j: int| 0 <= j < self.undo@.len() implies #[trigger] self.undoes(j) by {
            assert(a.undoes(n + j));
            self.lemma_forgot_one(a, n, j);
        }
    }

    /// One undo record says the same after it.
    proof fn lemma_forgot_one(&self, a: &Self, n: int, j: int)
        requires
            a.v@.ok(),
            a.v@.base <= a.mark(n) <= a.v@.latest(),
            a.v@.latest() == a.top,
            a.marked(),
            a.undoes(n + j),
            0 <= n <= a.marks@.len(),
            0 <= j < self.undo@.len(),
            self.marks@.len() == self.undo@.len(),
            self.marks@ == a.marks@.skip(n),
            self.undo@ == a.undo@.skip(n),
            self.top == a.top,
            self.v@ == a.v@.forgot(a.mark(n)),
        ensures
            self.undoes(j),
    {
        hide(StoreView::ok);
        let (v, f) = (a.v@, self.v@);
        let (p, q) = (a.mark(n + j), a.mark(n + j + 1));
        assert(self.mark(j) == p && self.mark(j + 1) == q);
        assert(p < q);
        assert(j > 0 ==> a.mark(n) < p);
        assert(n + j + 1 < a.marks@.len() ==> q < a.mark(a.marks@.len() as int));
        lemma_at_forgot(v, a.mark(n));
        assert(f.at(p) == v.at(p) && f.at(q) == v.at(q));
        assert(self.undo@[j] == a.undo@[n + j]);
        assert forall|k: Bytes| #[trigger] self.undo@[j]@.dom().contains(k) <==> written(f, p, q, k) by {
            assert(a.undo@[n + j]@.dom().contains(k) <==> written(v, p, q, k));
            lemma_written(v, f, p, q, k);
        }
    }

    proof fn lemma_forgot_vers(&self, a: &Self, n: int)
        requires
            a.marked(),
            0 <= n <= a.marks@.len(),
            self.marks@ == a.marks@.skip(n),
            self.undo@ == a.undo@.skip(n),
            self.top == a.top,
            self.base == a.mark(n),
        ensures
            self.marked(),
            forall|v: nat| #[trigger] self.vers().contains(v) <==> a.vers().contains(v) && a.mark(n) <= v,
    {
        let m = a.mark(n);
        assert forall|j: int| 0 <= j <= self.marks@.len() implies #[trigger] self.mark(j) == a.mark(n + j) by {}
        assert forall|j: int, k: int| 0 <= j < k <= self.marks@.len() implies #[trigger] self.mark(j) < #[trigger] self.mark(k) by {
            assert(a.mark(n + j) < a.mark(n + k));
        }
        assert forall|x: nat| #[trigger] self.vers().contains(x) <==> a.vers().contains(x) && m <= x by {
            if self.vers().contains(x) {
                let j = choose|j: int| 0 <= j < self.vers().len() && self.vers()[j] == x;
                assert(self.mark(j) == a.mark(n + j));
                assert(a.vers()[n + j] == x);
                assert(j > 0 ==> a.mark(n) < a.mark(n + j));
            }
            if a.vers().contains(x) && m <= x {
                let o = choose|o: int| 0 <= o < a.vers().len() && a.vers()[o] == x;
                assert(o < n ==> a.mark(o) < a.mark(n));
                assert(self.mark(o - n) == a.mark(o));
                assert(self.vers()[o - n] == x);
            }
        }
    }

    /// The layer below, for whoever must tie `hist` to the devices.
    pub closed spec fn kv(&self) -> K {
        self.kv
    }

    pub fn kv_ref(&self) -> (r: &K)
        ensures
            *r == self.kv(),
    {
        &self.kv
    }

    /// What the `Kv` is known to be while this store is in use.
    pub proof fn lemma_kv(&self)
        requires
            self.inv(),
        ensures
            self.kv().wf(),
            self.kv().hist() == self.hist(),
            !self.view().dead ==> {
                &&& !self.kv().dead()
                &&& self.kv().view() == self.view().at(self.view().latest() as int)
                &&& self.kv().synced() == self.view().at(self.view().durable as int)
            },
    {
    }

    /// The versioned store of what `kv` holds, as version 0.
    pub fn open(kv: K) -> (r: Self)
        requires
            kv.wf(),
            !kv.dead(),
            kv.synced() == kv.view(),
        ensures
            r.inv(),
            !r.view().dead,
            r.view().durable == r.view().latest(),
            r.view().base == r.view().latest(),
            r.view().at(r.view().latest() as int) == kv.view(),
            r.kv() == kv,
            r.hist() == kv.hist(),
    {
        let ghost v = StoreView {
            base: 0,
            state: kv.view(),
            writes: Seq::empty(),
            durable: 0,
            dead: false,
            doubt: None,
        };
        proof {
            kv.lemma_wf();
            assert(v.writes.take(0) =~= Seq::empty());
            assert(v.at(0) == kv.view());
            lemma_settled(kv.hist(), v);
        }
        Mvcc { kv, base: 0, marks: Vec::new(), undo: Vec::new(), top: 0, dead: false, dur: 0, v: Ghost(v) }
    }
}

/// The keys of `ws`, each with what it held before.
fn undo_of(ws: Vec<WriteV>, olds: Vec<Option<Vec<u8>>>) -> (u: Batch)
    requires
        olds@.len() == ws@.len(),
    ensures
        u.ents.wf(),
        u.ents@.len() == ws@.len(),
        forall|i: int| 0 <= i < ws@.len() ==> (#[trigger] u.ents@[i]).0 == ws@[i].0 && u.ents@[i].1 == olds@[i],
{
    let ghost (w0, o0) = (ws@, olds@);
    let n = ws.len();
    let mut ws = reversed(ws);
    let mut olds = reversed(olds);
    let mut ents: Runs<WriteV> = Runs::new();
    let mut j: usize = 0;
    while ws.len() > 0
        invariant
            ents.wf(),
            ents@.len() == j,
            j + ws@.len() == w0.len(),
            olds@.len() == ws@.len(),
            o0.len() == w0.len(),
            w0.len() == n,
            forall|i: int| 0 <= i < ws@.len() ==> #[trigger] ws@[i] == w0[w0.len() - 1 - i],
            forall|i: int| 0 <= i < olds@.len() ==> #[trigger] olds@[i] == o0[w0.len() - 1 - i],
            forall|i: int| 0 <= i < j ==> (#[trigger] ents@[i]).0 == w0[i].0 && ents@[i].1 == o0[i],
        decreases ws@.len(),
    {
        if let (Some(w), Some(o)) = (ws.pop(), olds.pop()) {
            ents.insert(j, (w.0, o));
            j += 1;
        }
    }
    Batch { ents }
}

/// The keys of a sorted batch differ, so what a write replaced is what was there before the batch.
proof fn lemma_olds(s: KvMap, e: Seq<WriteV>, olds: Seq<Option<Vec<u8>>>, u: Seq<WriteV>)
    requires
        sorted(e),
        replaced(olds, s, writes_view(e)),
        u.len() == e.len(),
        forall|i: int| 0 <= i < e.len() ==> (#[trigger] u[i]).0 == e[i].0 && u[i].1 == olds[i],
    ensures
        forall|i: int| 0 <= i < e.len() ==> (#[trigger] u[i]).0@ == e[i].0@ && val_view(u[i].1) == lookup(s, e[i].0@),
{
    let ws = writes_view(e);
    assert forall|i: int| 0 <= i < e.len() implies (#[trigger] u[i]).0@ == e[i].0@ && val_view(u[i].1) == lookup(s, e[i].0@) by {
        assert(was(olds[i]) == lookup(apply(s, ws.take(i)), ws[i].0));
        assert forall|j: int| 0 <= j < i implies (#[trigger] ws.take(i)[j]).0 != e[i].0@ by {
            assert(lex_lt(e[j].0@, e[i].0@));
            lemma_lex_irrefl(e[i].0@);
        }
        lemma_apart(s, ws.take(i), e[i].0@);
    }
}

/// Writes of other keys leave `k` alone.
proof fn lemma_apart(s: KvMap, ws: Seq<Write>, k: Bytes)
    requires
        forall|j: int| 0 <= j < ws.len() ==> (#[trigger] ws[j]).0 != k,
    ensures
        lookup(apply(s, ws), k) == lookup(s, k),
    decreases ws.len(),
{
    if ws.len() > 0 {
        let t = ws.drop_last();
        assert forall|j: int| 0 <= j < t.len() implies (#[trigger] t[j]).0 != k by {
            assert(t[j] == ws[j]);
        }
        lemma_apart(s, t, k);
        assert(ws[ws.len() - 1].0 != k);
    }
}

/// A `Kv` between calls recovers its newest durable version.
proof fn lemma_settled(h: History<KvMap>, v: StoreView)
    requires
        durable(h, v.at(v.durable as int)),
        v.durable <= v.latest(),
    ensures
        settled(h, v),
{
    assert forall|r: Option<KvMap>| #[trigger] h.last().contains(r) implies r is Some && v.may_leave(r->0) by {
        assert(iset![Some(v.at(v.durable as int))].contains(r));
    }
}

/// Forgetting versions that are durable takes nothing from what a crash can leave.
proof fn lemma_settled_forgot(h: History<KvMap>, v: StoreView, ver: int)
    requires
        settled(h, v),
        v.ok(),
        v.base <= ver <= v.durable,
    ensures
        settled(h, v.forgot(ver)),
{
    let f = v.forgot(ver);
    lemma_at_forgot(v, ver);
    assert forall|r: Option<KvMap>| #[trigger] h.last().contains(r) implies r is Some && f.may_leave(r->0) by {
        assert(v.may_leave(r->0));
        if exists|u: int| v.durable <= u <= v.latest() && r->0 == #[trigger] v.at(u) {
            let u = choose|u: int| v.durable <= u <= v.latest() && r->0 == #[trigger] v.at(u);
            assert(f.at(u) == v.at(u));
        }
    }
}

/// An atomic flush is covered by the versions before and after it.
proof fn lemma_covered(h0: History<KvMap>, h1: History<KvMap>, a: StoreView, b: StoreView, s: KvMap, t: KvMap)
    requires
        atomic(h0, h1, s, t),
        a.may_leave(s),
        a.may_leave(t) || b.may_leave(t),
    ensures
        covered(h0, h1, a, b),
{
    assert forall|k: int, r: Option<KvMap>| h0.len() <= k < h1.len() && #[trigger] h1[k].contains(r) implies r is Some && (
    a.may_leave(r->0) || b.may_leave(r->0)) by {
        assert(r == Some(s) || r == Some(t));
    }
}

/// After a covered call that left `a`'s possibilities open, `b` is settled.
proof fn lemma_still_settled(h0: History<KvMap>, h1: History<KvMap>, a: StoreView, b: StoreView)
    requires
        settled(h0, a),
        covered(h0, h1, a, b),
        forall|s: KvMap| #[trigger] a.may_leave(s) ==> b.may_leave(s),
    ensures
        settled(h1, b),
{
    assert forall|r: Option<KvMap>| #[trigger] h1.last().contains(r) implies r is Some && b.may_leave(r->0) by {
        if h1.len() == h0.len() {
            assert(h1[h0.len() - 1] == h0[h0.len() - 1]);
            assert(h0.last().contains(r));
        } else {
            assert(h1[h1.len() - 1].contains(r));
        }
    }
}

impl<K: Kv> Mvcc<K> {
    /// What is known here follows the map below, which was made durable in state `o`, or failed.
    fn settle(&mut self, Ghost(o): Ghost<Self>, ok: bool)
        requires
            o.ok(),
            !o.v@.dead,
            *old(self) == (Mvcc { kv: old(self).kv, ..o }),
            old(self).kv.wf(),
            old(self).kv.lent() is None,
            old(self).kv.faulty() == o.kv.faulty(),
            old(self).kv.made() == o.kv.made(),
            forall|b: Seq<Write>| #[trigger] old(self).kv.fits(b) == o.kv.fits(b),
            old(self).kv.spare() == o.kv.spare(),
            atomic(o.kv.hist(), old(self).kv.hist(), o.kv.synced(), o.kv.view()),
            ok ==> !old(self).kv.dead() && old(self).kv.view() == o.kv.view() && old(self).kv.synced() == o.kv.view(),
            !ok ==> old(self).kv.dead() && o.kv.faulty(),
        ensures
            final(self).ok(),
            final(self).kv == old(self).kv,
            final(self).marks == o.marks,
            final(self).base == o.base,
            final(self).top == o.top,
            covered(o.kv.hist(), final(self).kv.hist(), o.v@, final(self).v@),
            ok ==> final(self).v@ == (StoreView { durable: o.v@.latest(), ..o.v@ }),
            !ok ==> final(self).v@ == (StoreView { dead: true, ..o.v@ }),
    {
        let ghost v = self.v@;
        let ghost (s0, s) = (o.kv.synced(), o.kv.view());
        if ok {
            self.dur = self.top;
        } else {
            self.dead = true;
        }
        let ghost n = StoreView { durable: self.dur as nat, dead: self.dead, ..v };
        self.v = Ghost(n);
        proof {
            o.lemma_marked_as(self);
            assert forall|x: int| #[trigger] n.at(x) == v.at(x) by {}
            assert(v.may_leave(s0) && v.may_leave(s)) by {
                assert(v.at(v.durable as int) == s0 && v.at(v.latest() as int) == s);
            }
            lemma_covered(o.kv.hist(), self.kv.hist(), v, n, s0, s);
            if ok {
                self.kv.lemma_wf();
                lemma_settled(self.kv.hist(), n);
            } else {
                assert forall|x: KvMap| #[trigger] v.may_leave(x) implies n.may_leave(x) by {
                    let u = choose|u: int| v.durable <= u <= v.latest() && x == #[trigger] v.at(u);
                    assert(n.at(u) == v.at(u));
                }
                lemma_still_settled(o.kv.hist(), self.kv.hist(), v, n);
            }
            assert forall|i: int| 0 <= i < self.undo@.len() implies #[trigger] self.undoes(i) by {
                assert(o.undoes(i));
                o.lemma_undoes_as(self, i);
            }
        }
    }
}

impl<K: Kv> VersionedStore for Mvcc<K> {
    closed spec fn view(&self) -> StoreView {
        self.v@
    }

    closed spec fn inv(&self) -> bool {
        self.ok()
    }

    open spec fn hist(&self) -> History<KvMap> {
        self.kv().hist()
    }

    open spec fn faulty(&self) -> bool {
        self.kv().faulty()
    }

    type Made = K::Made;

    open spec fn made(&self) -> K::Made {
        self.kv().made()
    }

    type Loan = K::Loan;

    open spec fn lent(&self) -> Option<K::Loan> {
        self.kv().lent()
    }

    open spec fn ready(l: K::Loan) -> bool {
        K::ready(l)
    }

    open spec fn flushed(a: K::Loan, b: K::Loan, ok: bool) -> bool {
        K::flushed(a, b, ok)
    }

    open spec fn fits(&self, ws: Seq<Write>) -> bool {
        self.kv().fits(ws)
    }

    open spec fn spare(&self) -> int {
        self.kv().spare()
    }

    open spec fn needs(m: KvMap, ws: Seq<Write>) -> nat {
        K::needs(m, ws)
    }

    closed spec fn vers(&self) -> Seq<nat> {
        Seq::new(self.marks@.len() + 1, |i: int| self.mark(i) as nat)
    }

    proof fn lemma_ok(&self) {
        assert(self.vers()[0] == self.mark(0));
        assert(self.vers().last() == self.mark(self.marks@.len() as int));
        assert forall|i: int, j: int| 0 <= i < j < self.vers().len() implies #[trigger] self.vers()[i] < #[trigger] self.vers()[j] by {
            assert(self.mark(i) < self.mark(j));
        }
    }

    fn base(&self) -> (r: u64) {
        self.base
    }

    fn latest(&self) -> (r: u64) {
        self.top
    }

    fn durable(&self) -> (r: u64) {
        self.dur
    }

    fn is_dead(&self) -> (r: bool) {
        self.dead
    }

    fn get(&self, key: &[u8], ver: u64) -> (r: Result<Option<Vec<u8>>, DbError>) {
        let ghost v = self.v@;
        let n = self.undo.len();
        proof {
            self.lemma_kept(ver as nat);
        }
        let mut i = self.place(ver);
        while i < n
            invariant
                self.ok(),
                v == self.v@,
                n == self.undo@.len(),
                i <= n,
                lookup(v.at(ver as int), key@) == lookup(v.at(self.mark(i as int)), key@),
            decreases n - i,
        {
            proof {
                assert(self.undoes(i as int));
                lemma_over(v.at(self.mark(i + 1)), self.undo@[i as int]@, key@);
            }
            if let Some(e) = self.undo[i].find(key) {
                return Ok(copy_opt(&e.1));
            }
            i += 1;
        }
        self.kv.get(key)
    }

    fn scan(&self, lo: &[u8], hi: Option<&[u8]>, ver: u64) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>) {
        let ghost v = self.v@;
        let mut rows = match self.kv.scan(lo, hi) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        proof {
            self.lemma_kept(ver as nat);
        }
        let i0 = self.place(ver);
        let mut i = self.undo.len();
        while i > i0
            invariant
                self.ok(),
                v == self.v@,
                i0 <= i <= self.undo@.len(),
                is_scan(pairs_view(rows@), v.at(self.mark(i as int)), lo@, opt_view(hi)),
            decreases i,
        {
            i -= 1;
            proof {
                assert(self.undoes(i as int));
            }
            rows = merge_scan(rows, &self.undo[i], lo, hi, Ghost(v.at(self.mark(i + 1))));
        }
        Ok(rows)
    }

    closed spec fn deep(&self) -> nat {
        self.kv.deep()
    }

    closed spec fn left(&self, from: Bytes) -> nat {
        from_on(self.kv.view(), from).len()
    }

    fn chunk(&self, from: &[u8], to: Option<&[u8]>, most: usize, ver: u64) -> (r: Result<Outline, DbError>) {
        let ghost v = self.v@;
        let c = self.kv.chunk(from, to, most)?;
        let next = c.next;
        let mut rows = c.rows;
        let ghost e = ends(next, opt_view(to));
        proof {
            if let Some(n) = val_view(next) {
                let k = filled(rows@, self.kv.view())[0].0;
                lemma_from_on(self.kv.view(), from@, k, n);
            }
        }
        proof {
            self.lemma_kept(ver as nat);
        }
        let i0 = self.place(ver);
        let mut i = self.undo.len();
        while i > i0
            invariant
                self.ok(),
                v == self.v@,
                i0 <= i <= self.undo@.len(),
                e == ends(next, opt_view(to)),
                is_rows(rows@, v.at(self.mark(i as int)), from@, e),
                i == self.undo@.len() && next is Some ==> rows@.len() > 0,
            decreases i,
        {
            i -= 1;
            proof {
                assert(self.undoes(i as int));
            }
            let hi = match &next {
                Some(n) => Some(n.as_slice()),
                None => to,
            };
            rows = merge(rows, &self.undo[i], from, hi, Ghost(v.at(self.mark(i + 1))));
        }
        Ok(Outline { rows, next, pages: c.pages })
    }

    fn touched(&self, r: &KeyRange, since: u64) -> (b: bool) {
        let ghost v = self.v@;
        proof {
            self.lemma_kept(since as nat);
        }
        let n = self.undo.len();
        let mut i = self.place(since);
        while i < n
            invariant
                self.ok(),
                v == self.v@,
                n == self.undo@.len(),
                i <= n,
                since <= self.mark(i as int),
                forall|w: int, k: Bytes|
                    since <= w < self.mark(i as int) && #[trigger] v.writes[w - v.base].dom().contains(k) ==> !#[trigger] in_range(
                        k,
                        r.lo@,
                        val_view(r.hi),
                    ),
            decreases n - i,
        {
            proof {
                assert(self.undoes(i as int));
                assert(self.mark(i as int) < self.mark(i + 1));
            }
            if self.undo[i].touches(r) {
                proof {
                    let k = choose|k: Bytes| #[trigger] self.undo@[i as int]@.dom().contains(k) && r.has(k);
                    assert(written(v, self.mark(i as int), self.mark(i + 1), k));
                    let w = choose|w: int|
                        self.mark(i as int) <= w < self.mark(i + 1) && #[trigger] v.writes[w - v.base].dom().contains(k);
                    assert(self.mark(i + 1) <= self.mark(n as int)) by {
                        assert(i + 1 < n ==> self.mark(i + 1) < self.mark(n as int));
                    }
                    assert(v.writes[w - v.base].dom().contains(k) && in_range(k, r.lo@, val_view(r.hi)));
                }
                return true;
            }
            proof {
                assert forall|w: int, k: Bytes|
                    since <= w < self.mark(i + 1) && #[trigger] v.writes[w - v.base].dom().contains(k) implies !#[trigger] in_range(
                    k,
                    r.lo@,
                    val_view(r.hi),
                ) by {
                    if w >= self.mark(i as int) {
                        assert(written(v, self.mark(i as int), self.mark(i + 1), k));
                        assert(self.undo@[i as int]@.dom().contains(k));
                        assert(!r.has(k));
                    }
                }
            }
            i += 1;
        }
        false
    }

    fn append(&mut self, w: Batch) -> (r: Result<(), DbError>) {
        let ghost v = self.v@;
        let ghost s = self.kv.view();
        let ghost s0 = self.kv.synced();
        let ghost dead = StoreView { dead: true, doubt: Some(w@), ..v };
        proof {
            self.kv.lemma_wf();
            assert(v.at(v.latest() as int) == s);
            assert(v.may_leave(s));
            assert(v.at(v.durable as int) == s0);
            assert(v.may_leave(s0));
            assert forall|x: KvMap| #[trigger] v.may_leave(x) implies dead.may_leave(x) by {
                let u = choose|u: int| v.durable <= u <= v.latest() && x == #[trigger] v.at(u);
                assert(dead.at(u) == v.at(u));
            }
            assert(dead.at(v.latest() as int) == s);
            assert(dead.at(v.durable as int) == s0);
        }
        let ghost t = over(s, w@);
        let ghost next = v.appended(w@);
        proof {
            lemma_last_writes(w.ents@);
            lemma_apply_last(s, writes_view(w.ents@));
            lemma_at_appended(v, w@);
            assert(next.at(v.latest() as int + 1) == t);
            assert(v.holds(v.latest() as int) && v.holds(v.durable as int));
            assert(next.at(v.latest() as int) == s && next.at(v.durable as int) == s0);
        }
        let ws = w.ents.into_vec();
        match self.kv.append(&ws) {
            Ok(a) => {
                let ghost olds = a.olds@;
                let u = undo_of(ws, a.olds);
                proof {
                    lemma_olds(s, w.ents@, olds, u.ents@);
                    lemma_undo(s, w.ents@, u.ents@);
                }
                if a.flushed {
                    self.dur = self.top;
                }
                let ghost next = StoreView { durable: self.dur as nat, ..next };
                self.undo.push(u);
                self.marks.push(self.top);
                self.top = self.top + 1;
                self.v = Ghost(next);
                proof {
                    self.kv.lemma_wf();
                    assert forall|x: int| #[trigger] next.at(x) == v.appended(w@).at(x) by {}
                    lemma_settled(self.kv.hist(), next);
                    lemma_covered(old(self).kv.hist(), self.kv.hist(), v, next, s0, s);
                    self.lemma_grown(old(self), w@);
                }
                Ok(())
            },
            Err(e) => {
                proof {
                    old(self).lemma_marked_as(self);
                }
                if matches!(e, DbError::Io) {
                    self.dead = true;
                    self.v = Ghost(dead);
                    proof {
                        old(self).lemma_marked_as(self);
                        lemma_covered(old(self).kv.hist(), self.kv.hist(), v, dead, s0, s);
                        lemma_still_settled(old(self).kv.hist(), self.kv.hist(), v, dead);
                        assert forall|i: int| 0 <= i < self.undo@.len() implies #[trigger] self.undoes(i) by {
                            assert(old(self).undoes(i));
                            assert forall|x: int| #[trigger] dead.at(x) == v.at(x) by {}
                            old(self).lemma_undoes_as(self, i);
                        }
                    }
                } else {
                    proof {
                        assert forall|i: int| 0 <= i < self.undo@.len() implies #[trigger] self.undoes(i) by {
                            assert(old(self).undoes(i));
                            old(self).lemma_undoes_as(self, i);
                        }
                    }
                }
                Err(e)
            },
        }
    }

    fn sync(&mut self) -> (r: Result<(), DbError>) {
        let ghost o = *self;
        let r = self.kv.sync();
        self.settle(Ghost(o), r.is_ok());
        r
    }

    closed spec fn scrubbed(&self, from: u64, s: Scrub) -> bool {
        self.kv.scrubbed(from, s)
    }

    fn check(&self, from: u64, n: u64) -> (r: Scrub) {
        self.kv.check(from, n)
    }

    fn keep(&self, pages: usize) {
        self.kv.keep(pages)
    }

    fn is_lent(&self) -> (r: bool) {
        self.kv.is_lent()
    }

    fn lend(&mut self) -> (r: Option<K::Loan>) {
        let r = self.kv.lend();
        proof {
            old(self).lemma_marked_as(self);
            assert forall|i: int| 0 <= i < self.undo@.len() implies #[trigger] self.undoes(i) by {
                assert(old(self).undoes(i));
                old(self).lemma_undoes_as(self, i);
            }
        }
        r
    }

    fn flush(l: &mut K::Loan) -> (r: Result<(), DbError>) {
        K::flush(l)
    }

    fn land(&mut self, l: K::Loan, r: Result<(), DbError>, from: Ghost<K::Loan>) {
        let ghost o = *self;
        let ok = r.is_ok();
        self.kv.land(l, r, from);
        self.settle(Ghost(o), ok);
    }

    fn merge(&mut self, ver: u64) {
        let ghost v = self.v@;
        proof {
            self.lemma_kept(ver as nat);
        }
        let i = self.place(ver);
        assert(0 < i < self.marks@.len());
        let b = self.undo.remove(i);
        let _gone = self.marks.remove(i);
        let mut a = Batch::new();
        self.undo.set_and_swap(i - 1, &mut a);
        proof {
            assert(old(self).undoes(i - 1));
            assert(old(self).undoes(i as int));
        }
        let u = fold(a, b);
        self.undo.set(i - 1, u);
        proof {
            lemma_fold(v.at(old(self).mark(i + 1)), a@, b@, u@);
            self.lemma_merged(old(self), i as int, a@, b@);
        }
    }

    fn forget(&mut self, ver: u64) -> (b: Ghost<nat>) {
        let ghost v = self.v@;
        let n = self.place(ver);
        let ghost to = self.mark(n as int);
        self.base = if n < self.marks.len() {
            self.marks[n]
        } else {
            self.top
        };
        self.undo = self.undo.split_off(n);
        self.marks = self.marks.split_off(n);
        self.v = Ghost(v.forgot(to));
        proof {
            old(self).lemma_ok();
            assert(old(self).vers()[n as int] == to);
            assert(n > 0 ==> old(self).mark(0) < old(self).mark(n as int));
            self.lemma_forgot_vers(old(self), n as int);
            self.lemma_forgot(old(self), n as int);
            let f = self.v@;
            lemma_at_forgot(v, to);
            lemma_settled_forgot(self.kv.hist(), v, to);
        }
        Ghost(to as nat)
    }
}

} // verus!
