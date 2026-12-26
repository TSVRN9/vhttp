//! What the concurrency control needs from storage: a versioned map and its commit log, as one trait. Version `v + 1` is
//! version `v` with one write set applied; a crash may take back the newest versions, but none that was synced.
//! `mvcc` implements it on `dbspec::seams::Kv`.
use crate::batch::*;
use crate::model::*;
use crate::range::*;
use dbspec::bytes::*;
use dbspec::seams::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

pub ghost struct StoreView {
    /// The oldest version still readable, and its contents.
    pub base: nat,
    pub state: KvMap,
    /// `writes[i]` leads from version `base + i` to `base + i + 1`.
    pub writes: Seq<Writes>,
    /// The newest version that no crash can take back.
    pub durable: nat,
    /// A mutating call failed with `Io`: nothing may be called until the database is opened again.
    pub dead: bool,
    /// The write set of an `append` that failed so: a crash may keep it as version `latest() + 1`.
    pub doubt: Option<Writes>,
}

impl StoreView {
    pub open spec fn latest(self) -> nat {
        self.base + self.writes.len()
    }

    pub open spec fn holds(self, v: int) -> bool {
        self.base <= v <= self.latest()
    }

    /// The contents at version `v`.
    pub open spec fn at(self, v: int) -> KvMap {
        over_all(self.state, self.writes.take(v - self.base))
    }

    pub open spec fn ok(self) -> bool {
        &&& self.base <= self.durable <= self.latest() <= u64::MAX
        &&& self.doubt is Some ==> self.dead
    }

    /// A crash while no call runs may recover `s`: one version, whole, none older than `durable`.
    pub open spec fn may_leave(self, s: KvMap) -> bool {
        ||| exists|v: int| self.durable <= v <= self.latest() && s == #[trigger] self.at(v)
        ||| self.doubt is Some && s == over(self.at(self.latest() as int), self.doubt->0)
    }

    pub open spec fn appended(self, w: Writes) -> StoreView {
        StoreView { writes: self.writes.push(w), ..self }
    }

    /// Some write newer than version `since` is to a key in `[lo, hi)`.
    pub open spec fn touched(self, lo: Bytes, hi: Option<Bytes>, since: int) -> bool {
        exists|v: int, k: Bytes|
            since <= v < self.latest() && #[trigger] self.writes[v - self.base].dom().contains(k) && #[trigger] in_range(
                k,
                lo,
                hi,
            )
    }

    /// The versions below `v` are gone, nothing else.
    pub open spec fn forgot(self, v: int) -> StoreView {
        StoreView { base: v as nat, state: self.at(v), writes: self.writes.skip(v - self.base), ..self }
    }
}

/// Every crash from here on, up to the next call, recovers a state `v` may leave.
pub open spec fn settled(h: History<KvMap>, v: StoreView) -> bool {
    h.len() > 0 && possible(h.last()) && forall|r: Option<KvMap>| #[trigger] h.last().contains(r) ==> r is Some && v.may_leave(r->0)
}

/// A crash at any moment of a call from (`h0`, `a`) to (`h1`, `b`) recovers a state the store may leave at rest before the
/// call or after it. The history only grows, so no moment can be left out.
pub open spec fn covered(h0: History<KvMap>, h1: History<KvMap>, a: StoreView, b: StoreView) -> bool {
    &&& h0.len() <= h1.len()
    &&& forall|k: int| 0 <= k < h0.len() ==> #[trigger] h1[k] == h0[k]
    &&& forall|k: int| h0.len() <= k < h1.len() ==> possible(#[trigger] h1[k])
    &&& forall|k: int, r: Option<KvMap>| h0.len() <= k < h1.len() && #[trigger] h1[k].contains(r) ==> r is Some && (
    a.may_leave(r->0) || b.may_leave(r->0))
}

/// One more version leaves the older ones alone.
pub proof fn lemma_at_appended(s: StoreView, w: Writes)
    ensures
        forall|v: int| s.holds(v) ==> #[trigger] s.appended(w).at(v) == s.at(v),
        s.appended(w).at(s.latest() as int + 1) == over(s.at(s.latest() as int), w),
{
    let t = s.appended(w);
    assert forall|v: int| s.holds(v) implies #[trigger] t.at(v) == s.at(v) by {
        assert(t.writes.take(v - s.base) =~= s.writes.take(v - s.base));
    }
    assert(t.writes.take(s.writes.len() as int + 1) =~= s.writes.push(w));
    assert(s.writes.take(s.writes.len() as int) =~= s.writes);
    lemma_over_all_push(s.state, s.writes, w);
}

/// Forgetting old versions leaves the newer ones alone.
pub proof fn lemma_at_forgot(s: StoreView, v: int)
    requires
        s.holds(v),
    ensures
        s.forgot(v).latest() == s.latest(),
        forall|u: int| v <= u <= s.latest() ==> #[trigger] s.forgot(v).at(u) == s.at(u),
{
    let t = s.forgot(v);
    assert forall|u: int| v <= u <= s.latest() implies #[trigger] t.at(u) == s.at(u) by {
        let (a, b) = (s.writes.take(v - s.base), t.writes.take(u - v));
        lemma_over_all_split(s.state, a, b);
        assert(a + b =~= s.writes.take(u - s.base));
    }
}

/// A key not written since version `v` reads the same at the newest one.
pub proof fn lemma_untouched(s: StoreView, lo: Bytes, hi: Option<Bytes>, v: int, k: Bytes)
    requires
        s.holds(v),
        !s.touched(lo, hi, v),
        in_range(k, lo, hi),
    ensures
        lookup(s.at(s.latest() as int), k) == lookup(s.at(v), k),
{
    let (a, b) = (s.writes.take(v - s.base), s.writes.skip(v - s.base));
    assert(a + b =~= s.writes.take(s.latest() - s.base));
    lemma_over_all_split(s.state, a, b);
    assert forall|i: int| 0 <= i < b.len() implies !(#[trigger] b[i]).dom().contains(k) by {
        assert(b[i] == s.writes[(v + i) - s.base]);
    }
    lemma_over_all_untouched(s.at(v), b, k);
}

/// `b` is the store `a` after every version was made durable, or that failed: a failed flush cannot be retried, so the store is dead.
pub open spec fn made_durable<S: VersionedStore>(a: &S, b: &S, ok: bool) -> bool {
    &&& b.inv()
    &&& b.lent() is None
    &&& b.faulty() == a.faulty()
    &&& b.made() == a.made()
    &&& forall|w: Seq<Write>| #[trigger] b.fits(w) == a.fits(w)
    &&& b.spare() == a.spare()
    &&& covered(a.hist(), b.hist(), a.view(), b.view())
    &&& ok ==> b.view() == (StoreView { durable: a.view().latest(), ..a.view() })
    &&& b.vers() == a.vers()
    &&& !ok ==> a.faulty()
    &&& !ok ==> b.view() == (StoreView { dead: true, ..a.view() })
}

pub trait VersionedStore: Sized {
    spec fn view(&self) -> StoreView;

    spec fn inv(&self) -> bool;

    /// The devices below may fail. They are the only reason for a read to.
    spec fn faulty(&self) -> bool;

    /// What no call changes (`dbspec::seams::Kv::Made`).
    type Made;

    spec fn made(&self) -> Self::Made;

    /// The device while it is out for a flush (`dbspec::seams::Kv::Loan`), and with it what is lent, what can be flushed, and what a flush makes.
    type Loan;

    spec fn lent(&self) -> Option<Self::Loan>;

    spec fn ready(l: Self::Loan) -> bool;

    spec fn flushed(a: Self::Loan, b: Self::Loan, ok: bool) -> bool;

    /// There is room for the batch `ws` now.
    spec fn fits(&self, ws: Seq<Write>) -> bool;

    /// Pages that nothing committed uses.
    spec fn spare(&self) -> int;

    /// The most pages that the batch `ws` changes in the map `m`.
    spec fn needs(m: KvMap, ws: Seq<Write>) -> nat;

    /// The versions that can be read, from `base` to `latest`, rising. A read of one goes through a list of old values for each version
    /// here that is newer, so what a read costs grows with this and not with the commits in between.
    spec fn vers(&self) -> Seq<nat>;

    /// What a crash recovers, for every moment so far (`dbspec::seams::History`).
    spec fn hist(&self) -> History<KvMap>;

    proof fn lemma_ok(&self)
        requires
            self.inv(),
        ensures
            self.view().ok(),
            settled(self.hist(), self.view()),
            self.vers().len() > 0,
            self.vers()[0] == self.view().base,
            self.vers().last() == self.view().latest(),
            forall|i: int, j: int| 0 <= i < j < self.vers().len() ==> #[trigger] self.vers()[i] < #[trigger] self.vers()[j],
    ;

    fn base(&self) -> (r: u64)
        requires
            self.inv(),
        ensures
            r == self.view().base,
    ;

    fn latest(&self) -> (r: u64)
        requires
            self.inv(),
        ensures
            r == self.view().latest(),
    ;

    fn durable(&self) -> (r: u64)
        requires
            self.inv(),
        ensures
            r == self.view().durable,
    ;

    fn is_dead(&self) -> (r: bool)
        requires
            self.inv(),
        ensures
            r == self.view().dead,
    ;

    fn get(&self, key: &[u8], ver: u64) -> (r: Result<Option<Vec<u8>>, DbError>)
        requires
            self.inv(),
            !self.view().dead,
            self.vers().contains(ver as nat),
        ensures
            r matches Ok(o) ==> val_view(o) == lookup(self.view().at(ver as int), key@),
            r is Err ==> self.faulty() || self.lent() is Some,
    ;

    fn scan(&self, lo: &[u8], hi: Option<&[u8]>, ver: u64) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>)
        requires
            self.inv(),
            !self.view().dead,
            self.vers().contains(ver as nat),
        ensures
            r matches Ok(s) ==> is_scan(pairs_view(s@), self.view().at(ver as int), lo@, opt_view(hi)),
            r is Err ==> self.faulty() || self.lent() is Some,
    ;

    /// The most pages that a `chunk` reads.
    spec fn deep(&self) -> nat;

    /// What a walk by `chunk` from `from` on has still before it.
    spec fn left(&self, from: Bytes) -> nat;

    /// The entries from `from` up to `to`, as many as one search for `most` finds, and what was deleted since `ver` with them; so
    /// there may be more than `most`, or none though more follow. No page is read for a long value.
    fn chunk(&self, from: &[u8], to: Option<&[u8]>, most: usize, ver: u64) -> (r: Result<Outline, DbError>)
        requires
            self.inv(),
            !self.view().dead,
            self.vers().contains(ver as nat),
            most > 0,
        ensures
            r matches Ok(c) ==> {
                &&& is_rows(c.rows@, self.view().at(ver as int), from@, ends(c.next, opt_view(to)))
                &&& goes_on(c.next, from@, opt_view(to))
                &&& c.next matches Some(n) ==> self.left(n@) < self.left(from@)
                &&& c.next is Some && ver == self.view().latest() ==> c.rows@.len() > 0
                &&& c.pages@ <= self.deep()
            },
            r is Err ==> self.faulty() || self.lent() is Some,
    ;

    /// Whether a write newer than `since` is to a key in `r` (a rewrite of the same value counts).
    fn touched(&self, r: &KeyRange, since: u64) -> (b: bool)
        requires
            self.inv(),
            self.vers().contains(since as nat),
        ensures
            b == self.view().touched(r.lo@, val_view(r.hi), since as int),
    ;

    /// Commits `w` as the next version, all of it or none. A crash may still lose it until `sync`.
    fn append(&mut self, w: Batch) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            w.inv(),
            !old(self).view().dead,
            old(self).view().latest() < u64::MAX,
            old(self).lent() is None,
        ensures
            final(self).inv(),
            final(self).lent() is None,
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            covered(old(self).hist(), final(self).hist(), old(self).view(), final(self).view()),
            // what a crash leaves changes only if everything before this version was made durable
            r is Ok ==> final(self).hist() == old(self).hist() || final(self).view().durable == old(self).view().latest(),
            r is Ok ==> final(self).view().durable >= old(self).view().durable && final(self).view() == (StoreView {
                durable: final(self).view().durable,
                ..old(self).view().appended(w@)
            }) && forall|v: nat| #[trigger] final(self).vers().contains(v) <==> old(self).vers().contains(v) || v
                == old(self).view().latest() + 1,
            r is Err ==> final(self).vers() == old(self).vers(),
            // `Full` and `TooBig` are true whatever the device does, and every other error is the device's
            r matches Err(e) ==> {
                &&& e is Full ==> old(self).spare() <= Self::needs(
                    old(self).view().at(old(self).view().latest() as int),
                    writes_view(w.ents@),
                )
                &&& if e is Full || e is TooBig {
                    !old(self).fits(writes_view(w.ents@))
                } else {
                    old(self).faulty()
                }
            },
            r matches Err(e) ==> {
                ||| e is Io && final(self).view() == (StoreView { dead: true, doubt: Some(w@), ..old(self).view() })
                ||| !(e is Io) && final(self).view() == old(self).view() && final(self).hist() == old(self).hist()
                    && final(self).spare() == old(self).spare() && forall|ws: Seq<Write>| #[trigger]
                    final(self).fits(ws) == old(self).fits(ws)
            },
    ;

    /// Makes every version durable.
    fn sync(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).view().dead,
            old(self).lent() is None,
        ensures
            final(self).inv(),
            final(self).lent() is None,
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            forall|w: Seq<Write>| #[trigger] final(self).fits(w) == old(self).fits(w),
            final(self).spare() == old(self).spare(),
            covered(old(self).hist(), final(self).hist(), old(self).view(), final(self).view()),
            r is Ok ==> final(self).view() == (StoreView { durable: old(self).view().latest(), ..old(self).view() }),
            final(self).vers() == old(self).vers(),
            r is Err ==> old(self).faulty(),
            r is Err ==> final(self).view() == (StoreView { dead: true, ..old(self).view() }),
    ;

    /// What a step of a scrub from `from` on says of what is committed: each page it covers is in the list, or was read as it should be.
    spec fn scrubbed(&self, from: u64, s: Scrub) -> bool;

    /// The next `n` pages in use from `from` on, read from the device and not from memory. Begin with 0, and go on with `next`; between two steps
    /// anything else may be done. A list that is not empty is only of a device that may fail.
    fn check(&self, from: u64, n: u64) -> (r: Scrub)
        requires
            self.inv(),
            !self.view().dead,
            self.lent() is None,
        ensures
            self.scrubbed(from, r),
            r.bad@.len() > 0 ==> self.faulty(),
    ;

    /// `Kv::keep`.
    fn keep(&self, pages: usize);

    fn is_lent(&self) -> (r: bool)
        ensures
            r == (self.lent() is Some),
    ;

    /// `sync` in three parts, so that others can read while the drive flushes. `None`: nothing is lent, and `sync` does it.
    fn lend(&mut self) -> (r: Option<Self::Loan>)
        requires
            old(self).inv(),
            !old(self).view().dead,
            old(self).lent() is None,
        ensures
            final(self).inv(),
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            final(self).view() == old(self).view(),
            final(self).vers() == old(self).vers(),
            final(self).hist() == old(self).hist(),
            final(self).spare() == old(self).spare(),
            forall|b: Seq<Write>| #[trigger] final(self).fits(b) == old(self).fits(b),
            final(self).lent() == r,
            r matches Some(l) ==> Self::ready(l),
    ;

    fn flush(l: &mut Self::Loan) -> (r: Result<(), DbError>)
        requires
            Self::ready(*old(l)),
        ensures
            Self::flushed(*old(l), *final(l), r is Ok),
            r matches Err(e) ==> e is Io,
    ;

    /// What `sync` promises, from here.
    fn land(&mut self, l: Self::Loan, r: Result<(), DbError>, from: Ghost<Self::Loan>)
        requires
            old(self).inv(),
            old(self).lent() == Some(from@),
            Self::flushed(from@, l, r is Ok),
            r matches Err(e) ==> e is Io,
        ensures
            !old(self).view().dead,
            final(self).inv(),
            final(self).lent() is None,
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            forall|w: Seq<Write>| #[trigger] final(self).fits(w) == old(self).fits(w),
            final(self).spare() == old(self).spare(),
            covered(old(self).hist(), final(self).hist(), old(self).view(), final(self).view()),
            r is Ok ==> final(self).view() == (StoreView { durable: old(self).view().latest(), ..old(self).view() }),
            final(self).vers() == old(self).vers(),
            r is Err ==> old(self).faulty(),
            r is Err ==> final(self).view() == (StoreView { dead: true, ..old(self).view() }),
    ;

    /// Nobody will read version `ver` again, though older ones are still read: what leads back to it and what leads back from it
    /// become one list.
    fn merge(&mut self, ver: u64)
        requires
            old(self).inv(),
            old(self).vers().contains(ver as nat),
            old(self).view().base < ver < old(self).view().latest(),
        ensures
            final(self).inv(),
            final(self).lent() == old(self).lent(),
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            final(self).hist() == old(self).hist(),
            final(self).view() == old(self).view(),
            forall|v: nat| #[trigger] final(self).vers().contains(v) <==> old(self).vers().contains(v) && v != ver,
            forall|ws: Seq<Write>| #[trigger] final(self).fits(ws) == old(self).fits(ws),
            final(self).spare() == old(self).spare(),
    ;

    /// Frees what only the versions below `b` need, the newest that can be read and is not above `ver`.
    fn forget(&mut self, ver: u64) -> (b: Ghost<nat>)
        requires
            old(self).inv(),
            !old(self).view().dead,
            old(self).view().base <= ver <= old(self).view().durable,
        ensures
            final(self).inv(),
            final(self).lent() == old(self).lent(),
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            final(self).hist() == old(self).hist(),
            old(self).view().base <= b@ <= ver,
            old(self).vers().contains(b@),
            old(self).vers().contains(ver as nat) ==> b@ == ver,
            final(self).view() == old(self).view().forgot(b@ as int),
            forall|v: nat| #[trigger] final(self).vers().contains(v) <==> old(self).vers().contains(v) && b@ <= v,
            forall|ws: Seq<Write>| #[trigger] final(self).fits(ws) == old(self).fits(ws),
            final(self).spare() == old(self).spare(),
    ;
}

} // verus!
