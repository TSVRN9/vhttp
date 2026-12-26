//! The transactional database over any `VersionedStore`: multi-version reads, optimistic validation at commit.
//!
//! Every call appends to `history()` exactly what it returned; `TxnDb::theorem` says the history is strictly serializable
//! and that a crash at rest is consistent with it, and `crash_safe` in the ensures of a call says the same of a crash in
//! the middle of it. Any number of transactions may be open; their calls may come in any order.
use crate::batch::*;
use crate::heard::*;
use crate::history::*;
use crate::key::*;
use crate::merge::*;
use crate::model::*;
use crate::range::*;
use crate::seek::*;
use crate::serial::*;
use crate::store::*;
use crate::why::*;
use dbspec::bytes::*;
use dbspec::seams::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

struct Txn {
    id: u64,
    /// The version it reads.
    snap: u64,
    reads: ReadSet,
    writes: Batch,
    /// The savepoint, if there is one.
    saved: Option<Saved>,
}

/// A savepoint: how many calls came before it, and what every write since replaced.
struct Saved {
    #[allow(dead_code)]
    n: Ghost<nat>,
    undo: Vec<Before>,
}

/// What the model keeps of an open transaction.
spec fn act_of(x: Txn) -> Act {
    Act {
        reads: x.reads.view(),
        writes: x.writes@,
        mark: match x.saved {
            Some(q) => Some(Mark { n: q.n@, writes: undo(x.writes@, q.undo@) }),
            None => None,
        },
    }
}

pub struct TxnDb<S: VersionedStore> {
    store: S,
    /// The next transaction id; ids are never reused.
    next: u64,
    /// The open transactions, oldest first.
    txns: Vec<Txn>,
    m: Ghost<Model>,
    /// The store's version number of the contents at open.
    #[allow(dead_code)]
    v0: Ghost<nat>,
    /// Which transaction wrote each version since.
    #[allow(dead_code)]
    who: Ghost<Seq<nat>>,
}

/// A crash at any moment of a call from `a` to `b` leaves a state consistent with the call not having happened or
/// having completed.
pub open spec fn crash_safe<S: VersionedStore>(a: &TxnDb<S>, b: &TxnDb<S>) -> bool {
    &&& a.hist().len() <= b.hist().len()
    &&& forall|k: int| 0 <= k < a.hist().len() ==> #[trigger] b.hist()[k] == a.hist()[k]
    &&& forall|k: int| a.hist().len() <= k < b.hist().len() ==> possible(#[trigger] b.hist()[k])
    &&& forall|k: int, r: Option<KvMap>|
        a.hist().len() <= k < b.hist().len() && #[trigger] b.hist()[k].contains(r) ==> r is Some && (crash_consistent(
            a.history(),
            a.init(),
            a.state(),
            r->0,
        ) || crash_consistent(b.history(), b.init(), b.state(), r->0))
}

/// `crash_safe` for a commit that also syncs: a crash may fall between the two.
pub open spec fn crash_safe_commit<S: VersionedStore>(a: &TxnDb<S>, b: &TxnDb<S>, t: nat) -> bool {
    &&& a.hist().len() <= b.hist().len()
    &&& forall|k: int| 0 <= k < a.hist().len() ==> #[trigger] b.hist()[k] == a.hist()[k]
    &&& forall|k: int| a.hist().len() <= k < b.hist().len() ==> possible(#[trigger] b.hist()[k])
    &&& forall|k: int, r: Option<KvMap>|
        a.hist().len() <= k < b.hist().len() && #[trigger] b.hist()[k].contains(r) ==> r is Some && (crash_consistent(
            a.history(),
            a.init(),
            a.state(),
            r->0,
        ) || crash_consistent(a.history().push(Event::Commit { t }), a.init(), b.state(), r->0) || crash_consistent(
            b.history(),
            b.init(),
            b.state(),
            r->0,
        ))
}

/// A call that commits `t`: a crash at any moment of it, or after it, leaves what a crash before it could leave, or the
/// committed state with all of `t` in it, whether the call returns `Ok` or not.
pub open spec fn whole<S: VersionedStore>(a: &TxnDb<S>, b: &TxnDb<S>, t: nat) -> bool {
    let s1 = after(a.state(), calls(a.history(), t));
    &&& forall|k: int, r: Option<KvMap>|
        a.hist().len() <= k < b.hist().len() && #[trigger] b.hist()[k].contains(r) ==> r is Some && (a.leaves(r->0) || r->0 == s1)
    &&& forall|s: KvMap| #[trigger] b.leaves(s) ==> a.leaves(s) || s == s1
}

/// A seek as an event: the scan that stops right after the entry found, or finds none to the end.
pub open spec fn seek_event(from: Bytes, r: Option<(Bytes, Bytes)>) -> TxEv {
    match r {
        Some(e) => TxEv::Scan(from, Some(succ(e.0)), seq![e]),
        None => TxEv::Scan(from, None, Seq::empty()),
    }
}

/// `t` has begun, and may have ended.
pub open spec fn born(h: Seq<Event>, t: nat) -> bool {
    !(status(h, t) is Unborn)
}

/// What a call leaves alone whatever it returns: the starting point, whether the devices may fail, whether the one below is lent, and the
/// snapshot of every transaction.
pub open spec fn frame<S: VersionedStore>(a: &TxnDb<S>, b: &TxnDb<S>) -> bool {
    &&& b.init() == a.init()
    &&& b.faulty() == a.faulty()
    &&& b.made() == a.made()
    &&& b.lent() == a.lent()
    &&& forall|t: nat| #[trigger] born(a.history(), t) ==> born(b.history(), t) && b.snapshot(t) == a.snapshot(t)
}

/// The store has room for the same writes as before, and as many pages.
pub open spec fn same_room<S: VersionedStore>(a: &TxnDb<S>, b: &TxnDb<S>) -> bool {
    &&& forall|ws: Seq<Write>| #[trigger] b.takes(ws) == a.takes(ws)
    &&& b.spare() == a.spare()
    &&& b.worn() == a.worn()
}

/// A crash can take back the same commits as before, and leave the same.
pub open spec fn same_risk<S: VersionedStore>(a: &TxnDb<S>, b: &TxnDb<S>) -> bool {
    &&& b.waiting() == a.waiting()
    &&& forall|s: KvMap| #[trigger] b.leaves(s) == a.leaves(s)
}

impl<S: VersionedStore> TxnDb<S> {
    /// What clients asked and were answered since open.
    pub closed spec fn history(&self) -> Seq<Event> {
        self.m@.h
    }

    /// The contents at open.
    pub closed spec fn init(&self) -> KvMap {
        self.m@.vers[0]
    }

    /// The committed contents now.
    pub closed spec fn state(&self) -> KvMap {
        self.m@.vers.last()
    }

    /// The layer below, for whoever must tie `hist` to the devices.
    pub closed spec fn store(&self) -> S {
        self.store
    }

    pub fn store_ref(&self) -> (r: &S)
        ensures
            *r == self.store(),
    {
        &self.store
    }

    /// What a crash recovers, for every moment so far: the store's own record.
    pub open spec fn hist(&self) -> History<KvMap> {
        self.store().hist()
    }

    pub proof fn lemma_store(&self)
        ensures
            self.hist() == self.store().hist(),
            self.dead() == self.store().view().dead,
            self.inv() ==> self.store().inv(),
    {
    }

    /// The committed contents are the store's newest version.
    pub proof fn lemma_state(&self)
        requires
            self.inv(),
        ensures
            self.state() == self.store().view().at(self.store().view().latest() as int),
    {
        self.store.lemma_ok();
        assert(self.store.view().holds(self.store.view().latest() as int));
    }

    /// The store failed: only `abort` may be called, until the database is opened again.
    pub closed spec fn dead(&self) -> bool {
        self.store.view().dead
    }

    /// The open transaction `t` has written nothing; its commit changes nothing.
    pub closed spec fn reads_only(&self, t: nat) -> bool {
        self.m@.acts[t].writes == Map::<Bytes, Option<Bytes>>::empty()
    }

    /// Commits that a crash can still take back, those that changed something: 0 after a `sync`.
    pub closed spec fn waiting(&self) -> nat {
        (self.store.view().latest() - self.store.view().durable) as nat
    }

    /// `waiting`, for whoever decides when to `sync`.
    pub fn count_waiting(&self) -> (r: u64)
        requires
            self.inv(),
        ensures
            r == self.waiting(),
    {
        proof {
            self.store.lemma_ok();
        }
        self.store.latest() - self.store.durable()
    }

    /// The history tells: nothing waits when every commit was followed by a `sync`.
    pub proof fn lemma_none_waits(&self)
        requires
            self.inv(),
            all_synced(self.history()),
        ensures
            self.waiting() == 0,
    {
        let m = self.m@;
        self.store.lemma_ok();
        if m.order.len() > 0 {
            let t = m.order.last();
            assert(m.order.contains(t));
            assert(committed(m.h, t));
            assert(synced(m.h, t));
            assert(m.pos[t] <= m.dur);
        }
        assert(m.upto(m.order.len() as int) == m.last());
        assert(m.last() <= m.dur) by {
            reveal(Model::upto);
        }
        assert(self.v0@ + m.dur <= self.store.view().durable);
    }

    /// A crash before the next call may leave `s`.
    pub closed spec fn leaves(&self, s: KvMap) -> bool {
        self.store.view().may_leave(s)
    }

    /// A crash now leaves one of `leaves`, and when nothing committed waits for a `sync`, that is the committed state.
    pub proof fn lemma_leaves(&self)
        requires
            self.inv(),
        ensures
            self.hist().len() > 0,
            forall|r: Option<KvMap>| #[trigger] self.hist().last().contains(r) ==> r is Some && self.leaves(r->0),
            !self.dead() && self.waiting() == 0 ==> forall|s: KvMap| #[trigger]
                self.leaves(s) ==> s == self.state(),
    {
        self.store.lemma_ok();
        self.lemma_state();
    }

    /// The devices below may fail.
    pub open spec fn faulty(&self) -> bool {
        self.store().faulty()
    }

    /// What no call changes, for whoever knows the devices (`dbspec::seams::Kv::Made`).
    pub open spec fn made(&self) -> S::Made {
        self.store().made()
    }

    /// The device, while it is lent for a flush. Until it is back the flush has not happened here: nothing is durable that was not.
    pub open spec fn lent(&self) -> Option<S::Loan> {
        self.store().lent()
    }

    spec fn spot(&self, t: nat) -> int {
        choose|i: int| 0 <= i < self.txns@.len() && (#[trigger] self.txns@[i]).id == t
    }

    /// What the open transaction `t` would hand to the store now, in key order: see `lemma_buffer`.
    pub closed spec fn buffer(&self, t: nat) -> Seq<Write> {
        writes_view(self.txns@[self.spot(t)].writes.ents@)
    }

    /// The store has room for the writes `ws`, and for one more version.
    pub open spec fn takes(&self, ws: Seq<Write>) -> bool {
        self.store().fits(ws) && self.store().view().latest() < u64::MAX
    }

    /// `t` can commit as far as the store goes: there is room for what it wrote, and for one more version.
    pub open spec fn has_room(&self, t: nat) -> bool {
        self.takes(self.buffer(t))
    }

    /// The most pages that one search of the store reads.
    pub open spec fn deep(&self) -> nat {
        self.store().deep()
    }

    /// The entries of the store at `from` and after it.
    pub open spec fn left(&self, from: Bytes) -> nat {
        self.store().left(from)
    }

    /// Pages that nothing committed uses.
    pub open spec fn spare(&self) -> int {
        self.store().spare()
    }

    /// The most pages that the writes `ws` change in the map `m`.
    pub open spec fn needs(m: KvMap, ws: Seq<Write>) -> nat {
        S::needs(m, ws)
    }

    /// 2^64 transactions have written, and there is no number for one more version.
    pub open spec fn worn(&self) -> bool {
        self.store().view().latest() == u64::MAX
    }

    /// The one meaning of `Full` at a commit: the pages left are no more than the writes of `t` can change, or no number is left.
    pub open spec fn crowded(&self, t: nat) -> bool {
        self.crowds(self.buffer(t))
    }

    pub open spec fn crowds(&self, ws: Seq<Write>) -> bool {
        self.worn() || self.spare() <= Self::needs(self.state(), ws)
    }

    /// Nothing was committed since the open transaction `t` began.
    pub closed spec fn newest(&self, t: nat) -> bool {
        self.m@.snap[t] == self.m@.last()
    }

    /// The buffer has only what `t` wrote, once for each key, and does what those writes do.
    pub proof fn lemma_buffer(&self, t: nat)
        requires
            self.inv(),
            self.active(t),
        ensures
            self.seen(t) == apply(self.snapshot(t), self.buffer(t)),
            forall|i: int, j: int|
                0 <= i < j < self.buffer(t).len() ==> lex_lt((#[trigger] self.buffer(t)[i]).0, (#[trigger] self.buffer(t)[j]).0),
            forall|i: int| 0 <= i < self.buffer(t).len() ==> wrote(calls(self.history(), t), (#[trigger] self.buffer(t)[i]).0),
    {
        let i = self.spot(t);
        assert(self.m@.acts.contains_key(t));
        assert(self.txn_ok(self.txns@[i]));
        self.lemma_seen(i);
        let e = self.txns@[i].writes.ents@;
        lemma_last_writes(e);
        lemma_set_of(e);
        lemma_apply_last(self.snapshot(t), writes_view(e));
        assert(traced(calls(self.m@.h, t), self.m@.acts[t]));
        assert forall|j: int| 0 <= j < e.len() implies wrote(calls(self.history(), t), (#[trigger] self.buffer(t)[j]).0) by {
            assert(self.m@.acts[t].writes.dom().contains(e[j].0@));
        }
    }

    pub open spec fn active(&self, t: nat) -> bool {
        status(self.history(), t) is Active
    }

    /// The committed contents when `t` began.
    pub closed spec fn snapshot(&self, t: nat) -> KvMap {
        self.m@.vers[self.m@.snap[t] as int]
    }

    /// What the open transaction `t` sees: its snapshot under its own writes.
    pub open spec fn seen(&self, t: nat) -> KvMap {
        after(self.snapshot(t), calls(self.history(), t))
    }

    /// What `undo` takes `t` back to: what it saw at its last `savepoint`.
    pub closed spec fn saved(&self, t: nat) -> Option<KvMap> {
        match self.m@.acts[t].mark {
            Some(q) => Some(over(self.snapshot(t), q.writes)),
            None => None,
        }
    }

    spec fn txn_ok(&self, x: Txn) -> bool {
        let t = x.id as nat;
        &&& self.m@.acts.contains_key(t)
        &&& self.m@.acts[t] == act_of(x)
        &&& x.reads.inv()
        &&& x.writes.inv()
        &&& x.snap == self.v0@ + self.m@.snap[t]
        &&& self.store.view().base <= x.snap <= self.store.view().latest()
        &&& self.store.vers().contains(x.snap as nat)
    }

    spec fn inv_txns(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.txns@.len() ==> self.txn_ok(#[trigger] self.txns@[i])
        &&& forall|i: int, j: int|
            0 <= i < j < self.txns@.len() ==> (#[trigger] self.txns@[i]).id < (#[trigger] self.txns@[j]).id && self.txns@[i].snap
                <= self.txns@[j].snap
        &&& forall|t: nat| #[trigger]
            self.m@.acts.contains_key(t) ==> exists|i: int| 0 <= i < self.txns@.len() && (#[trigger] self.txns@[i]).id == t
        &&& forall|t: nat| #[trigger] self.m@.snap.contains_key(t) <==> t < self.next
    }

    spec fn inv_store(&self) -> bool {
        let s = self.store.view();
        let m = self.m@;
        &&& self.store.inv()
        &&& self.v0@ <= s.base
        &&& self.v0@ + m.last() == s.latest()
        &&& self.v0@ + m.dur <= s.durable
        &&& forall|v: int| s.holds(v) ==> #[trigger] s.at(v) == m.vers[v - self.v0@]
        &&& m.doubt is Some == s.doubt is Some
        &&& s.doubt is Some ==> m.doubtful() == over(m.vers.last(), s.doubt->0)
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.core()
        &&& !self.dead() ==> forall|v: nat| !#[trigger] self.loose(v)
    }

    spec fn core(&self) -> bool {
        &&& self.m@.inv()
        &&& self.inv_store()
        &&& self.inv_txns()
        &&& self.inv_why()
    }

    /// An open transaction reads version `v`.
    spec fn used(&self, v: nat) -> bool {
        exists|i: int| 0 <= i < self.txns@.len() && (#[trigger] self.txns@[i]).snap == v
    }

    /// The store still keeps version `v` apart, and nobody needs it.
    spec fn loose(&self, v: nat) -> bool {
        self.store.vers().contains(v) && v != self.store.view().base && v != self.store.view().latest() && !self.used(v)
    }

    /// How many versions the store keeps apart: a read goes through one list for each of them at most.
    pub closed spec fn layers(&self) -> nat {
        self.store.vers().len()
    }

    /// How many transactions are open.
    pub closed spec fn open_count(&self) -> nat {
        self.txns@.len()
    }

    /// One for each open transaction, the newest, and the oldest that is not known to be durable: whatever was committed since
    /// the oldest transaction began.
    pub proof fn lemma_layers(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            self.layers() <= self.open_count() + 2,
    {
        self.store.lemma_ok();
        let vs = self.store.vers();
        let snaps = Seq::new(self.txns@.len(), |i: int| self.txns@[i].snap as nat);
        let all = snaps.push(self.store.view().base).push(self.store.view().latest());
        assert forall|v: nat| #[trigger] vs.to_set().contains(v) implies all.to_set().contains(v) by {
            assert(vs.contains(v));
            assert(!self.loose(v));
            let n = self.txns@.len() as int;
            if v == self.store.view().base {
                assert(all[n] == v);
            } else if v == self.store.view().latest() {
                assert(all[n + 1] == v);
            } else {
                let i = choose|i: int| 0 <= i < self.txns@.len() && (#[trigger] self.txns@[i]).snap == v;
                assert(all[i] == v);
            }
        }
        assert(vs.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < vs.len() && 0 <= j < vs.len() && i != j implies vs[i] != vs[j] by {
                if i < j {
                    assert(vs[i] < vs[j]);
                } else {
                    assert(vs[j] < vs[i]);
                }
            }
        }
        vs.unique_seq_to_set();
        all.lemma_cardinality_of_set();
        vstd::set_lib::lemma_len_subset(vs.to_set(), all.to_set());
    }

    /// The transactions read the same versions, and the store keeps the same.
    proof fn lemma_loose_as(a: &Self, b: &Self)
        requires
            !a.dead() ==> forall|v: nat| !#[trigger] a.loose(v),
            b.dead() || !a.dead(),
            b.store.vers() == a.store.vers(),
            b.store.view().base == a.store.view().base,
            b.store.view().latest() == a.store.view().latest(),
            b.txns@.len() >= a.txns@.len(),
            forall|i: int| 0 <= i < a.txns@.len() ==> (#[trigger] a.txns@[i]).snap == b.txns@[i].snap,
        ensures
            !b.dead() ==> forall|v: nat| !#[trigger] b.loose(v),
    {
        if !b.dead() {
            assert forall|v: nat| !#[trigger] b.loose(v) by {
                assert(!a.loose(v));
                if a.used(v) {
                    let i = choose|i: int| 0 <= i < a.txns@.len() && (#[trigger] a.txns@[i]).snap == v;
                    assert(b.txns@[i].snap == v);
                }
            }
        }
    }

    /// Without entry `i`, only the version it read may have nobody left, and after a commit the one that was the newest.
    proof fn lemma_loose_ended(a: &Self, b: &Self, i: int)
        requires
            a.inv(),
            !a.dead(),
            0 <= i < a.txns@.len(),
            b.txns@ == a.txns@.remove(i),
            b.store.view().base == a.store.view().base,
            ({
                ||| b.store.vers() == a.store.vers() && b.store.view().latest() == a.store.view().latest()
                ||| b.store.view().latest() == a.store.view().latest() + 1 && forall|v: nat| #[trigger]
                    b.store.vers().contains(v) <==> a.store.vers().contains(v) || v == a.store.view().latest() + 1
            }),
        ensures
            forall|v: nat| #[trigger] b.loose(v) ==> v == a.txns@[i].snap || v == a.store.view().latest(),
            b.store.view().latest() == a.store.view().latest() ==> forall|v: nat| #[trigger] b.loose(v) ==> v == a.txns@[i].snap,
    {
        assert forall|v: nat| #[trigger] b.loose(v) implies v == a.txns@[i].snap || v == a.store.view().latest() by {
            assert(!a.loose(v));
            if a.used(v) && v != a.txns@[i].snap {
                let j = choose|j: int| 0 <= j < a.txns@.len() && (#[trigger] a.txns@[j]).snap == v;
                let k = if j < i {
                    j
                } else {
                    j - 1
                };
                assert(b.txns@[k] == a.txns@[j]);
            }
        }
    }

    /// Whether an open transaction reads version `v`.
    fn is_used(&self, v: u64) -> (r: bool)
        requires
            self.inv_txns(),
        ensures
            r == self.used(v as nat),
    {
        let (mut lo, mut hi) = (0, self.txns.len());
        while lo < hi
            invariant
                self.inv_txns(),
                lo <= hi <= self.txns@.len(),
                forall|j: int| 0 <= j < lo ==> (#[trigger] self.txns@[j]).snap < v,
                forall|j: int| hi <= j < self.txns@.len() ==> (#[trigger] self.txns@[j]).snap > v,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let s = self.txns[mid].snap;
            if s == v {
                return true;
            }
            if s < v {
                assert forall|j: int| 0 <= j < mid + 1 implies (#[trigger] self.txns@[j]).snap < v by {
                    assert(j < mid ==> self.txns@[j].id < self.txns@[mid as int].id);
                }
                lo = mid + 1;
            } else {
                assert forall|j: int| mid <= j < self.txns@.len() implies (#[trigger] self.txns@[j]).snap > v by {
                    assert(mid < j ==> self.txns@[mid as int].id < self.txns@[j].id);
                }
                hi = mid;
            }
        }
        false
    }

    /// Version `v` need not be kept apart any more if nobody reads it.
    fn release(&mut self, v: u64)
        requires
            old(self).core(),
            !old(self).dead(),
            old(self).store.vers().contains(v as nat),
        ensures
            final(self).core(),
            !final(self).dead(),
            !final(self).loose(v as nat),
            forall|u: nat| #[trigger] final(self).loose(u) ==> old(self).loose(u),
            forall|u: nat| u != v ==> #[trigger] final(self).store.vers().contains(u) == old(self).store.vers().contains(u),
            final(self).store.view() == old(self).store.view(),
            final(self).txns == old(self).txns,
            final(self).m == old(self).m,
            final(self).who == old(self).who,
            final(self).v0 == old(self).v0,
            final(self).next == old(self).next,
            final(self).store.hist() == old(self).store.hist(),
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            final(self).lent() == old(self).lent(),
            same_room(old(self), final(self)),
    {
        proof {
            self.store.lemma_ok();
            let j = choose|j: int| 0 <= j < self.store.vers().len() && self.store.vers()[j] == v;
            assert(j > 0 ==> self.store.vers()[0] < self.store.vers()[j]);
            assert(j < self.store.vers().len() - 1 ==> self.store.vers()[j] < self.store.vers()[self.store.vers().len() - 1]);
        }
        if v == self.store.base() || v == self.store.latest() || self.is_used(v) {
            return;
        }
        self.store.merge(v);
        proof {
            assert forall|i: int| 0 <= i < self.txns@.len() implies self.txn_ok(#[trigger] self.txns@[i]) by {
                assert(old(self).txn_ok(old(self).txns@[i]));
                assert(old(self).txns@[i].snap != v);
            }
            assert forall|u: nat| #[trigger] self.loose(u) implies old(self).loose(u) by {
                assert(self.used(u) == old(self).used(u));
            }
        }
    }

    /// Every write set still in the store is that of the calls of the transaction that committed it.
    spec fn inv_why(&self) -> bool {
        let s = self.store.view();
        &&& why(self.m@, self.who@)
        &&& forall|i: int, k: Bytes|
            0 <= i < s.writes.len() && #[trigger] s.writes[i].dom().contains(k) ==> #[trigger] wrote(
                calls(self.m@.h, self.who@[s.base + i - self.v0@]),
                k,
            )
    }

    /// `inv_why` after event `e`, when the store and its versions are as they were.
    proof fn lemma_why(a: &Self, b: &Self, e: Event)
        requires
            a.inv(),
            b.m@.inv(),
            b.v0 == a.v0,
            b.who == a.who,
            b.store.view().base == a.store.view().base,
            b.store.view().writes == a.store.view().writes,
            why(b.m@, b.who@),
            b.m@.h == a.m@.h.push(e),
        ensures
            b.inv_why(),
    {
        let s = a.store.view();
        assert(may_follow(a.m@.h, e)) by {
            lemma_push(a.m@.h, e, 0);
        }
        assert forall|i: int, k: Bytes|
            0 <= i < s.writes.len() && #[trigger] s.writes[i].dom().contains(k) implies #[trigger] wrote(
            calls(b.m@.h, b.who@[s.base + i - b.v0@]),
            k,
        ) by {
            let u = a.who@[s.base + i - a.v0@];
            assert(committed(a.m@.h, u));
            lemma_calls_fixed(a.m@, e, u);
            assert(wrote(calls(a.m@.h, u), k));
        }
    }

    /// Whatever the store may leave at rest is consistent with the history.
    proof fn lemma_leave(&self, s: KvMap)
        requires
            self.core(),
            self.store.view().may_leave(s),
        ensures
            crash_consistent(self.history(), self.init(), self.state(), s),
    {
        let w = self.store.view();
        self.store.lemma_ok();
        if exists|v: int| w.durable <= v <= w.latest() && s == #[trigger] w.at(v) {
            let v = choose|v: int| w.durable <= v <= w.latest() && s == #[trigger] w.at(v);
            assert(w.holds(v));
            lemma_crash(self.m@, v - self.v0@);
        } else {
            assert(w.holds(w.latest() as int));
            assert(w.at(w.latest() as int) == self.m@.vers.last());
            lemma_crash_doubt(self.m@);
        }
    }

    /// A store call that was `covered` is crash safe.
    proof fn lemma_crash_safe(&self, b: &Self)
        requires
            self.inv(),
            b.core(),
            covered(self.store.hist(), b.store.hist(), self.store.view(), b.store.view()),
        ensures
            crash_safe(self, b),
    {
        assert forall|k: int, r: Option<KvMap>|
            self.hist().len() <= k < b.hist().len() && #[trigger] b.hist()[k].contains(r) implies r is Some && (
        crash_consistent(self.history(), self.init(), self.state(), r->0) || crash_consistent(b.history(), b.init(), b.state(), r->0)) by {
            assert(b.store.hist()[k].contains(r));
            if self.store.view().may_leave(r->0) {
                self.lemma_leave(r->0);
            } else {
                b.lemma_leave(r->0);
            }
        }
    }

    /// The claim, of any database at any moment between two calls.
    pub proof fn theorem(&self)
        requires
            self.inv(),
        ensures
            well_formed(self.history()),
            strictly_serializable(self.history(), self.init(), self.state()),
            self.store().inv(),
            self.hist().len() > 0,
            possible(self.hist().last()),
            forall|r: Option<KvMap>| #[trigger]
                self.hist().last().contains(r) ==> r is Some && crash_consistent(self.history(), self.init(), self.state(), r->0),
    {
        lemma_serializable(self.m@);
        self.store.lemma_ok();
        assert forall|r: Option<KvMap>| #[trigger] self.hist().last().contains(r) implies r is Some && crash_consistent(
            self.history(),
            self.init(),
            self.state(),
            r->0,
        ) by {
            self.lemma_leave(r->0);
        }
    }

    /// Starts from a store whose contents are all durable (what recovery returns).
    pub fn open(store: S) -> (r: Self)
        requires
            store.inv(),
            !store.view().dead,
            store.view().durable == store.view().latest(),
        ensures
            r.inv(),
            !r.dead(),
            r.history() == Seq::<Event>::empty(),
            r.init() == store.view().at(store.view().latest() as int),
            r.state() == r.init(),
            r.hist() == store.hist(),
            r.waiting() == 0,
            r.store().inv(),
    {
        let mut store = store;
        proof {
            store.lemma_ok();
            lemma_at_forgot(store.view(), store.view().latest() as int);
        }
        let v = store.latest();
        store.forget(v);
        Self::start(store)
    }

    /// `open` of a store with no version but the newest, which it takes as it is.
    pub fn start(store: S) -> (r: Self)
        requires
            store.inv(),
            !store.view().dead,
            store.view().durable == store.view().latest(),
            store.view().base == store.view().latest(),
        ensures
            r.inv(),
            !r.dead(),
            r.history() == Seq::<Event>::empty(),
            r.init() == store.view().at(store.view().latest() as int),
            r.state() == r.init(),
            r.waiting() == 0,
            r.store() == store,
    {
        let v = store.latest();
        let ghost s = store.view().at(v as int);
        proof {
            store.lemma_ok();
            lemma_fresh(s);
        }
        let r = TxnDb { store, next: 0, txns: Vec::new(), m: Ghost(Model::fresh(s)), v0: Ghost(v as nat), who: Ghost(Seq::empty()) };
        proof {
            assert forall|u: nat| !#[trigger] r.loose(u) by {
                let vs = r.store.vers();
                if vs.contains(u) {
                    let j = choose|j: int| 0 <= j < vs.len() && vs[j] == u;
                    assert(j > 0 ==> vs[0] < vs[j]);
                    assert(j < vs.len() - 1 ==> vs[j] < vs[vs.len() - 1]);
                }
            }
        }
        r
    }

    pub fn is_dead(&self) -> (r: bool)
        requires
            self.inv(),
        ensures
            r == self.dead(),
    {
        self.store.is_dead()
    }

    pub fn is_active(&self, t: u64) -> (r: bool)
        requires
            self.inv(),
        ensures
            r == self.active(t as nat),
    {
        let r = self.find(t);
        proof {
            assert(self.m@.acts.contains_key(t as nat) <==> self.active(t as nat));
            if r is None && self.active(t as nat) {
                let i = choose|i: int| 0 <= i < self.txns@.len() && (#[trigger] self.txns@[i]).id == t;
            }
        }
        r.is_some()
    }

    /// Where the open transaction `t` is in the table.
    fn find(&self, t: u64) -> (r: Option<usize>)
        requires
            self.inv(),
        ensures
            r matches Some(i) ==> i < self.txns@.len() && self.txns@[i as int].id == t && self.txn_ok(self.txns@[i as int]),
            r is None ==> forall|i: int| 0 <= i < self.txns@.len() ==> (#[trigger] self.txns@[i]).id != t,
    {
        let (mut lo, mut hi) = (0, self.txns.len());
        while lo < hi
            invariant
                self.inv(),
                lo <= hi <= self.txns@.len(),
                forall|j: int| 0 <= j < lo ==> (#[trigger] self.txns@[j]).id < t,
                forall|j: int| hi <= j < self.txns@.len() ==> (#[trigger] self.txns@[j]).id > t,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let u = self.txns[mid].id;
            if u == t {
                return Some(mid);
            }
            if u < t {
                assert forall|j: int| 0 <= j < mid + 1 implies (#[trigger] self.txns@[j]).id < t by {
                    assert(j < mid ==> self.txns@[j].id < self.txns@[mid as int].id);
                }
                lo = mid + 1;
            } else {
                assert forall|j: int| mid <= j < self.txns@.len() implies (#[trigger] self.txns@[j]).id > t by {
                    assert(mid < j ==> self.txns@[mid as int].id < self.txns@[j].id);
                }
                hi = mid;
            }
        }
        None
    }

    fn index(&self, t: u64) -> (i: usize)
        requires
            self.inv(),
            self.active(t as nat),
        ensures
            i < self.txns@.len(),
            self.txns@[i as int].id == t,
            self.txn_ok(self.txns@[i as int]),
    {
        proof {
            assert(self.m@.acts.contains_key(t as nat));
            let i = choose|i: int| 0 <= i < self.txns@.len() && (#[trigger] self.txns@[i]).id == t;
        }
        match self.find(t) {
            Some(i) => i,
            None => 0,
        }
    }

    pub proof fn lemma_newest(&self, t: nat)
        requires
            self.inv(),
            self.newest(t),
        ensures
            self.snapshot(t) == self.state(),
    {
    }

    /// Whether nothing was committed since `t` began; if something was, then by whom.
    pub fn is_newest(&self, t: u64) -> (r: bool)
        requires
            self.inv(),
            self.active(t as nat),
        ensures
            r == self.newest(t as nat),
            r ==> self.snapshot(t as nat) == self.state(),
            !r ==> exists|u: nat| #[trigger] overlaps(self.history(), t as nat, u),
    {
        let i = self.index(t);
        proof {
            self.store.lemma_ok();
            assert(self.txn_ok(self.txns@[i as int]));
            assert(self.m@.snap.contains_key(t as nat));
            let v = self.m@.snap[t as nat] as int;
            if v < self.who@.len() {
                assert(overlaps(self.m@.h, t as nat, self.who@[v]));
            }
        }
        self.txns[i].snap == self.store.latest()
    }

    /// Whether `t` has written nothing: what it sees is what it began with.
    pub fn is_reader(&self, t: u64) -> (r: bool)
        requires
            self.inv(),
            self.active(t as nat),
        ensures
            r == self.reads_only(t as nat),
            r ==> self.seen(t as nat) == self.snapshot(t as nat),
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
            assert(self.txn_ok(self.txns@[i as int]));
            lemma_over_empty(self.snapshot(t as nat));
        }
        self.txns[i].writes.is_empty()
    }

    /// Opens a transaction on the committed contents. `Full`: 2^64 transactions were opened.
    pub fn begin(&mut self) -> (r: Result<u64, DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            !final(self).dead(),
            frame(old(self), final(self)),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            final(self).state() == old(self).state(),
            r matches Ok(t) ==> {
                &&& status(old(self).history(), t as nat) is Unborn
                &&& final(self).history() == old(self).history().push(Event::Begin { t: t as nat })
                &&& final(self).active(t as nat)
                &&& final(self).snapshot(t as nat) == old(self).state()
                &&& final(self).seen(t as nat) == old(self).state()
                &&& final(self).newest(t as nat)
            },
            same_room(old(self), final(self)),
            r matches Err(e) ==> e is Full && final(self).history() == old(self).history(),
            r is Err ==> forall|t: nat| t < u64::MAX ==> #[trigger] born(old(self).history(), t),
    {
        if self.next == u64::MAX {
            proof {
                assert forall|t: nat| t < u64::MAX implies #[trigger] born(old(self).history(), t) by {
                    assert(self.m@.snap.contains_key(t));
                }
            }
            return Err(DbError::Full);
        }
        let t = self.next;
        let ghost m = self.m@;
        proof {
            self.store.lemma_ok();
            assert(!m.snap.contains_key(t as nat));
            assert(!m.acts.contains_key(t as nat));
            lemma_begin(m, t as nat);
            lemma_push(m.h, Event::Begin { t: t as nat }, t as nat);
            lemma_unborn_calls(m.h, t as nat);
            assert(calls(m.begin(t as nat).h, t as nat) == Seq::<TxEv>::empty());
        }
        let snap = self.store.latest();
        let x = Txn { id: t, snap, reads: ReadSet::new(), writes: Batch::new(), saved: None };
        self.next = self.next + 1;
        self.m = Ghost(m.begin(t as nat));
        self.txns.push(x);
        proof {
            let n = self.m@;
            let (a, b) = (old(self).txns@, self.txns@);
            assert(b == a.push(x));
            assert forall|i: int| 0 <= i < b.len() implies self.txn_ok(#[trigger] b[i]) by {
                if i < a.len() {
                    assert(old(self).txn_ok(a[i]));
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < b.len() implies (#[trigger] b[i]).id < (#[trigger] b[j]).id
                && b[i].snap <= b[j].snap by {
                assert(old(self).txn_ok(a[i]));
                assert(m.snap.contains_key(a[i].id as nat)) by {
                    assert(m.acts.contains_key(a[i].id as nat));
                }
            }
            assert forall|u: nat| #[trigger] n.acts.contains_key(u) implies exists|i: int|
                0 <= i < b.len() && (#[trigger] b[i]).id == u by {
                if u == t {
                    assert(b[a.len() as int].id == u);
                } else {
                    assert(m.acts.contains_key(u));
                    let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).id == u;
                    assert(b[i].id == u);
                }
            }
            assert forall|u: nat| #[trigger] born(m.h, u) implies born(n.h, u) && self.snapshot(u) == old(self).snapshot(u) by {
                assert(m.snap.contains_key(u));
                assert(n.snap.contains_key(u));
            }
        }
        proof {
            assert forall|u: nat| #[trigger] self.m@.acts.contains_key(u) && u != t implies calls(self.m@.h, u) == calls(m.h, u) by {
                lemma_push(m.h, Event::Begin { t: t as nat }, u);
            }
            lemma_why_step(m, self.m@, self.who@, Event::Begin { t: t as nat });
            Self::lemma_why(old(self), self, Event::Begin { t: t as nat });
            Self::lemma_loose_as(old(self), self);
        }
        Ok(t)
    }

    /// The table after entry `i` changed its read or write set and the model followed.
    proof fn lemma_called(a: &Self, b: &Self, i: int, ev: TxEv, act: Act)
        requires
            a.inv(),
            !a.dead(),
            0 <= i < a.txns@.len(),
            b.store == a.store,
            b.v0 == a.v0,
            b.who == a.who,
            b.next == a.next,
            traced(calls(a.m@.h, a.txns@[i].id as nat).push(ev), act),
            b.txns@.len() == a.txns@.len(),
            forall|j: int| 0 <= j < a.txns@.len() && j != i ==> b.txns@[j] == a.txns@[j],
            b.txns@[i].id == a.txns@[i].id,
            b.txns@[i].snap == a.txns@[i].snap,
            b.txns@[i].reads.inv(),
            b.txns@[i].writes.inv(),
            act == act_of(b.txns@[i]),
            b.m@ == a.m@.call(a.txns@[i].id as nat, ev, act),
            footprint(
                calls(a.m@.h, a.txns@[i].id as nat).push(ev),
                a.m@.vers[a.m@.snap[a.txns@[i].id as nat] as int],
                act,
            ),
        ensures
            b.inv(),
            frame(a, b),
            b.active(a.txns@[i].id as nat),
            calls(b.history(), a.txns@[i].id as nat) == calls(a.history(), a.txns@[i].id as nat).push(ev),
    {
        let t = a.txns@[i].id as nat;
        assert(a.txn_ok(a.txns@[i]));
        a.store.lemma_ok();
        lemma_call(a.m@, t, ev, act);
        lemma_push(a.m@.h, Event::Call { t, ev }, t);
        Self::lemma_frame(a, b);
        assert forall|u: nat| #[trigger] b.m@.acts.contains_key(u) && u != t implies calls(b.m@.h, u) == calls(a.m@.h, u) by {
            lemma_push(a.m@.h, Event::Call { t, ev }, u);
        }
        lemma_why_step(a.m@, b.m@, a.who@, Event::Call { t, ev });
        Self::lemma_why(a, b, Event::Call { t, ev });
        Self::lemma_loose_as(a, b);
        assert forall|j: int| 0 <= j < b.txns@.len() implies b.txn_ok(#[trigger] b.txns@[j]) by {
            assert(a.txn_ok(a.txns@[j]));
            if j < i {
                assert(a.txns@[j].id < a.txns@[i].id);
            } else if j > i {
                assert(a.txns@[i].id < a.txns@[j].id);
            }
        }
        assert forall|j: int, k: int| 0 <= j < k < b.txns@.len() implies (#[trigger] b.txns@[j]).id < (
        #[trigger] b.txns@[k]).id && b.txns@[j].snap <= b.txns@[k].snap by {
            assert(a.txns@[j].id < a.txns@[k].id && a.txns@[j].snap <= a.txns@[k].snap);
        }
        assert forall|u: nat| #[trigger] b.m@.acts.contains_key(u) implies exists|j: int|
            0 <= j < b.txns@.len() && (#[trigger] b.txns@[j]).id == u by {
            assert(a.m@.acts.contains_key(u));
            let j = choose|j: int| 0 <= j < a.txns@.len() && (#[trigger] a.txns@[j]).id == u;
            assert(b.txns@[j].id == u);
        }
    }

    /// What `t` sees, in the terms of the table.
    proof fn lemma_seen(&self, i: int)
        requires
            self.inv(),
            0 <= i < self.txns@.len(),
        ensures
            self.active(self.txns@[i].id as nat),
            self.seen(self.txns@[i].id as nat) == over(
                self.store.view().at(self.txns@[i].snap as int),
                self.txns@[i].writes@,
            ),
            self.store.view().at(self.txns@[i].snap as int) == self.snapshot(self.txns@[i].id as nat),
            footprint(
                calls(self.m@.h, self.txns@[i].id as nat),
                self.snapshot(self.txns@[i].id as nat),
                act_of(self.txns@[i]),
            ),
    {
        let x = self.txns@[i];
        let t = x.id as nat;
        assert(self.txn_ok(x));
        assert(self.m@.acts.contains_key(t));
        assert(self.store.view().holds(x.snap as int));
        let s = self.snapshot(t);
        assert(agree(s, s, self.m@.acts[t].reads));
    }

    /// Reads `k` in `t`. An `Err` read nothing and the transaction goes on.
    pub fn get(&mut self, t: u64, k: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).active(t as nat),
        ensures
            final(self).inv(),
            !final(self).dead(),
            frame(old(self), final(self)),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            final(self).state() == old(self).state(),
            same_room(old(self), final(self)),
            final(self).newest(t as nat) == old(self).newest(t as nat),
            final(self).active(t as nat),
            final(self).saved(t as nat) == old(self).saved(t as nat),
            final(self).seen(t as nat) == old(self).seen(t as nat),
            r matches Ok(o) ==> {
                &&& val_view(o) == lookup(old(self).seen(t as nat), k@)
                &&& final(self).history() == old(self).history().push(
                    Event::Call { t: t as nat, ev: TxEv::Get(k@, val_view(o)) },
                )
            },
            r is Err ==> final(self).history() == old(self).history() && (old(self).faulty() || old(self).lent() is Some),
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
        }
        let ghost x = self.txns@[i as int];
        let ghost s = self.snapshot(t as nat);
        let ghost a = act_of(x);
        let ghost c = calls(self.m@.h, t as nat);
        proof {
            lemma_over(s, a.writes, k@);
        }
        let own = match self.txns[i].writes.find(k) {
            Some(e) => Some(copy_opt(&e.1)),
            None => None,
        };
        let out = match own {
            Some(v) => v,
            None => {
                let v = match self.store.get(k, self.txns[i].snap) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                let mut x = Txn { id: 0, snap: 0, reads: ReadSet::new(), writes: Batch::new(), saved: None };
        self.txns.set_and_swap(i, &mut x);
                x.reads.add(KeyRange::point(k));
                self.txns.set(i, x);
                v
            },
        };
        let ghost ev = TxEv::Get(k@, val_view(out));
        let ghost b = act_of(self.txns@[i as int]);
        self.m = Ghost(self.m@.call(t as nat, ev, b));
        proof {
            lemma_foot_get(c, s, a, b, k@, val_view(out));
            assert(traced(c, a)) by {
                assert(old(self).txn_ok(old(self).txns@[i as int]));
            }
            lemma_traced(c, a, b, ev);
            Self::lemma_called(old(self), self, i as int, ev, b);
            lemma_calls_push(s, c, ev);
        }
        Ok(out)
    }

    /// What `t` sees under `k`, without telling anybody that it looked: a shared reference is enough, so many can look at once. Whoever
    /// answers a client with it keeps that in a `Heard` and gives it to `tell`. `own`: `t` wrote it itself.
    pub fn look(&self, t: u64, k: &[u8]) -> (r: Result<(Option<Vec<u8>>, bool), DbError>)
        requires
            self.inv(),
            !self.dead(),
            self.active(t as nat),
        ensures
            r matches Ok(o) ==> val_view(o.0) == lookup(self.seen(t as nat), k@) && (o.1 ==> wrote(calls(self.history(), t as nat), k@)),
            r is Err ==> self.faulty() || self.lent() is Some,
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
            lemma_over(self.snapshot(t as nat), self.txns@[i as int].writes@, k@);
            assert(traced(calls(self.m@.h, t as nat), self.m@.acts[t as nat]));
        }
        match self.txns[i].writes.find(k) {
            Some(e) => {
                assert(self.m@.acts[t as nat].writes.dom().contains(k@));
                Ok((copy_opt(&e.1), true))
            },
            None => match self.store.get(k, self.txns[i].snap) {
                Ok(v) => Ok((v, false)),
                Err(e) => Err(e),
            },
        }
    }

    /// The same for the entries of `[lo, hi)`.
    pub fn look_scan(&self, t: u64, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>)
        requires
            self.inv(),
            !self.dead(),
            self.active(t as nat),
        ensures
            r matches Ok(s) ==> is_scan(pairs_view(s@), self.seen(t as nat), lo@, opt_view(hi)),
            r is Err ==> self.faulty() || self.lent() is Some,
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
        }
        let rows = match self.store.scan(lo, hi, self.txns[i].snap) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        Ok(merge_scan(rows, &self.txns[i].writes, lo, hi, Ghost(self.snapshot(t as nat))))
    }

    /// The same for what `chunk` gives.
    pub fn look_chunk(&self, t: u64, from: &[u8], to: Option<&[u8]>, most: usize) -> (r: Result<Chunk, DbError>)
        requires
            self.inv(),
            !self.dead(),
            self.active(t as nat),
            most > 0,
        ensures
            r matches Ok(c) ==> {
                &&& is_scan(pairs_view(c.rows@), self.seen(t as nat), from@, ends(c.next, opt_view(to)))
                &&& goes_on(c.next, from@, opt_view(to))
                &&& c.next is Some ==> c.rows@.len() > 0
                &&& c.rows@.len() <= most
            },
            r is Err ==> self.faulty() || self.lent() is Some,
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
        }
        let x = &self.txns[i];
        let c = match read_over(&self.store, x.snap, &x.writes, from, to, most) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        with_values(&self.store, x.snap, &x.writes, c, Ghost(from@), Ghost(opt_view(to)))
    }

    /// The same for the first entry at or after `from`.
    pub fn look_seek(&self, t: u64, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>)
        requires
            self.inv(),
            !self.dead(),
            self.active(t as nat),
        ensures
            r matches Ok(o) ==> is_seek(pair_view(o), self.seen(t as nat), from@),
            r is Err ==> self.faulty() || self.lent() is Some,
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
        }
        let ghost m = self.seen(t as nat);
        let x = &self.txns[i];
        let c = match read_over(&self.store, x.snap, &x.writes, from, None, 1) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        let mut c = match with_values(&self.store, x.snap, &x.writes, c, Ghost(from@), Ghost(None)) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        let ghost v = pairs_view(c.rows@);
        proof {
            broadcast use group_key;

            lemma_first(v, m, from@, from@, val_view(c.next));
        }
        if c.rows.len() > 0 {
            let e = c.rows.remove(0);
            assert(v[0] == (e.0@, e.1@));
            Ok(Some(e))
        } else {
            Ok(None)
        }
    }

    /// `t` made the reads `h`: from here on the history has them, and a commit of `t` answers for them.
    pub fn tell(&mut self, t: u64, h: Heard)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).active(t as nat),
            h.of(old(self).snapshot(t as nat), calls(old(self).history(), t as nat)),
        ensures
            final(self).inv(),
            !final(self).dead(),
            frame(old(self), final(self)),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            final(self).state() == old(self).state(),
            same_room(old(self), final(self)),
            final(self).newest(t as nat) == old(self).newest(t as nat),
            final(self).active(t as nat),
            final(self).saved(t as nat) == old(self).saved(t as nat),
            final(self).seen(t as nat) == old(self).seen(t as nat),
            final(self).history() == old(self).history() + events(t as nat, h@),
            calls(final(self).history(), t as nat) == calls(old(self).history(), t as nat) + h@,
    {
        let i = self.index(t);
        let ghost evs = h@;
        let ghost keys = h.keys();
        let ghost x0 = self.txns@[i as int];
        let more = h.into_reads();
        let mut x = Txn { id: 0, snap: 0, reads: ReadSet::new(), writes: Batch::new(), saved: None };
        self.txns.set_and_swap(i, &mut x);
        x.reads.join(more);
        self.txns.set(i, x);
        self.m = Ghost(told(self.m@, t as nat, evs, keys));
        proof {
            let a = old(self);
            assert(a.txn_ok(x0));
            h.lemma_of(a.snapshot(t as nat), calls(a.history(), t as nat));
            assert(part_of(keys, evs) =~= keys);
            assert(act_of(self.txns@[i as int]).reads =~= with_reads(act_of(x0), keys).reads);
            assert(act_of(self.txns@[i as int]) == with_reads(act_of(x0), keys));
            Self::lemma_told_db(a, self, i as int, evs, keys);
            lemma_after_reads(a.snapshot(t as nat), calls(a.history(), t as nat), evs);
        }
    }

    /// What the committed transactions wrote is in their calls after `tell` too.
    proof fn lemma_told_writes(a: &Self, b: &Self, i: int, evs: Seq<TxEv>, r: ISet<Bytes>)
        requires
            a.inv(),
            !a.dead(),
            0 <= i < a.txns@.len(),
            b.v0 == a.v0,
            b.who == a.who,
            b.m@ == told(a.m@, a.txns@[i].id as nat, evs, r),
            forall|j: int| #![trigger evs[j]] 0 <= j < evs.len() ==> heard1(
                after(a.snapshot(a.txns@[i].id as nat), calls(a.history(), a.txns@[i].id as nat)),
                calls(a.history(), a.txns@[i].id as nat),
                r,
                evs[j],
            ),
        ensures
            forall|j: int, k: Bytes| 0 <= j < a.store.view().writes.len() && #[trigger] a.store.view().writes[j].dom().contains(k) ==> #[trigger] wrote(
                calls(b.m@.h, b.who@[a.store.view().base + j - b.v0@]),
                k,
            ),
    {
        let t = a.txns@[i].id as nat;
        assert(a.txn_ok(a.txns@[i]));
        a.store.lemma_ok();
        lemma_told(a.m@, a.who@, t, evs, r);
        let s = a.store.view();
        assert forall|j: int, k: Bytes| 0 <= j < s.writes.len() && #[trigger] s.writes[j].dom().contains(k) implies #[trigger] wrote(
            calls(b.m@.h, b.who@[s.base + j - b.v0@]),
            k,
        ) by {
            let u = a.who@[s.base + j - a.v0@];
            assert(committed(a.m@.h, u));
            assert(status(a.m@.h, u) is Done) by {
                lemma_born(a.m@.h, u, Event::Commit { t: u });
            }
            assert(wrote(calls(a.m@.h, u), k));
            assert(calls(b.m@.h, u) == calls(a.m@.h, u));
        }
    }

    /// The table after `tell`.
    proof fn lemma_told_db(a: &Self, b: &Self, i: int, evs: Seq<TxEv>, r: ISet<Bytes>)
        requires
            a.inv(),
            !a.dead(),
            0 <= i < a.txns@.len(),
            b.store == a.store,
            b.v0 == a.v0,
            b.who == a.who,
            b.next == a.next,
            b.txns@.len() == a.txns@.len(),
            forall|j: int| 0 <= j < a.txns@.len() && j != i ==> b.txns@[j] == a.txns@[j],
            b.txns@[i].id == a.txns@[i].id,
            b.txns@[i].snap == a.txns@[i].snap,
            b.txns@[i].reads.inv(),
            b.txns@[i].writes.inv(),
            b.m@ == told(a.m@, a.txns@[i].id as nat, evs, r),
            act_of(b.txns@[i]) == b.m@.acts[a.txns@[i].id as nat],
            forall|j: int| #![trigger evs[j]] 0 <= j < evs.len() ==> heard1(
                after(a.snapshot(a.txns@[i].id as nat), calls(a.history(), a.txns@[i].id as nat)),
                calls(a.history(), a.txns@[i].id as nat),
                r,
                evs[j],
            ),
        ensures
            b.inv(),
            frame(a, b),
            b.active(a.txns@[i].id as nat),
            calls(b.history(), a.txns@[i].id as nat) == calls(a.history(), a.txns@[i].id as nat) + evs,
    {
        let t = a.txns@[i].id as nat;
        assert(a.txn_ok(a.txns@[i]));
        a.store.lemma_ok();
        lemma_told(a.m@, a.who@, t, evs, r);
        assert(status(b.m@.h, t) == status(a.m@.h, t));
        Self::lemma_frame(a, b);
        Self::lemma_loose_as(a, b);
        Self::lemma_told_writes(a, b, i, evs, r);
        assert forall|j: int| 0 <= j < b.txns@.len() implies b.txn_ok(#[trigger] b.txns@[j]) by {
            assert(a.txn_ok(a.txns@[j]));
            if j < i {
                assert(a.txns@[j].id < a.txns@[i].id);
            } else if j > i {
                assert(a.txns@[i].id < a.txns@[j].id);
            }
        }
        assert forall|j: int, k: int| 0 <= j < k < b.txns@.len() implies (#[trigger] b.txns@[j]).id < (
        #[trigger] b.txns@[k]).id && b.txns@[j].snap <= b.txns@[k].snap by {
            assert(a.txns@[j].id < a.txns@[k].id && a.txns@[j].snap <= a.txns@[k].snap);
        }
        assert forall|u: nat| #[trigger] b.m@.acts.contains_key(u) implies exists|j: int|
            0 <= j < b.txns@.len() && (#[trigger] b.txns@[j]).id == u by {
            assert(a.m@.acts.contains_key(u));
            let j = choose|j: int| 0 <= j < a.txns@.len() && (#[trigger] a.txns@[j]).id == u;
            assert(b.txns@[j].id == u);
        }
    }

    /// The entries of `[lo, hi)` as `t` sees them, in key order.
    pub fn scan(&mut self, t: u64, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).active(t as nat),
        ensures
            final(self).inv(),
            !final(self).dead(),
            frame(old(self), final(self)),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            final(self).state() == old(self).state(),
            same_room(old(self), final(self)),
            final(self).newest(t as nat) == old(self).newest(t as nat),
            final(self).active(t as nat),
            final(self).saved(t as nat) == old(self).saved(t as nat),
            final(self).seen(t as nat) == old(self).seen(t as nat),
            r matches Ok(s) ==> {
                &&& is_scan(pairs_view(s@), old(self).seen(t as nat), lo@, opt_view(hi))
                &&& final(self).history() == old(self).history().push(
                    Event::Call { t: t as nat, ev: TxEv::Scan(lo@, opt_view(hi), pairs_view(s@)) },
                )
            },
            r is Err ==> final(self).history() == old(self).history() && (old(self).faulty() || old(self).lent() is Some),
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
        }
        let ghost s = self.snapshot(t as nat);
        let rows = match self.store.scan(lo, hi, self.txns[i].snap) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let out = merge_scan(rows, &self.txns[i].writes, lo, hi, Ghost(s));
        let top = match hi {
            Some(h) => Some(copy(h)),
            None => None,
        };
        self.note(i, t, copy(lo), top, Ghost(pairs_view(out@)));
        Ok(out)
    }

    /// `t`, the `i`-th, has read `[lo, hi)` and found `rows`.
    fn note(&mut self, i: usize, t: u64, lo: Vec<u8>, hi: Option<Vec<u8>>, Ghost(rows): Ghost<Seq<(Bytes, Bytes)>>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).active(t as nat),
            i < old(self).txns@.len(),
            old(self).txns@[i as int].id == t,
            is_scan(rows, old(self).seen(t as nat), lo@, val_view(hi)),
        ensures
            final(self).inv(),
            !final(self).dead(),
            frame(old(self), final(self)),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            final(self).state() == old(self).state(),
            same_room(old(self), final(self)),
            final(self).newest(t as nat) == old(self).newest(t as nat),
            final(self).saved(t as nat) == old(self).saved(t as nat),
            final(self).active(t as nat),
            final(self).seen(t as nat) == old(self).seen(t as nat),
            final(self).history() == old(self).history().push(
                Event::Call { t: t as nat, ev: TxEv::Scan(lo@, val_view(hi), rows) },
            ),
    {
        proof {
            assert(self.txn_ok(self.txns@[i as int]));
            self.lemma_seen(i as int);
        }
        let ghost x = self.txns@[i as int];
        let ghost s = self.snapshot(t as nat);
        let ghost a = act_of(x);
        let ghost c = calls(self.m@.h, t as nat);
        let ghost ev = TxEv::Scan(lo@, val_view(hi), rows);
        let ghost (l, h) = (lo@, val_view(hi));
        let mut x = Txn { id: 0, snap: 0, reads: ReadSet::new(), writes: Batch::new(), saved: None };
        self.txns.set_and_swap(i, &mut x);
        x.reads.add(KeyRange { lo, hi });
        self.txns.set(i, x);
        let ghost b = act_of(self.txns@[i as int]);
        self.m = Ghost(self.m@.call(t as nat, ev, b));
        proof {
            lemma_foot_scan(c, s, a, b, l, h, rows);
            assert(traced(c, a)) by {
                assert(old(self).txn_ok(old(self).txns@[i as int]));
            }
            lemma_traced(c, a, b, ev);
            Self::lemma_called(old(self), self, i as int, ev, b);
            lemma_calls_push(s, c, ev);
        }
    }

    /// The entries from `from` up to `to` as `t` sees them, at most `most`, and where to read on: at least one if there is one,
    /// and none after a long value, so that at most one is loaded. It observes `[from, next)`, or `[from, to)` at the end.
    /// Nothing is kept between two calls, so `t` may write in between.
    pub fn chunk(&mut self, t: u64, from: &[u8], to: Option<&[u8]>, most: usize) -> (r: Result<Chunk, DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).active(t as nat),
            most > 0,
        ensures
            final(self).inv(),
            !final(self).dead(),
            frame(old(self), final(self)),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            final(self).state() == old(self).state(),
            same_room(old(self), final(self)),
            final(self).newest(t as nat) == old(self).newest(t as nat),
            final(self).saved(t as nat) == old(self).saved(t as nat),
            final(self).active(t as nat),
            final(self).seen(t as nat) == old(self).seen(t as nat),
            r matches Ok(c) ==> {
                &&& is_scan(pairs_view(c.rows@), old(self).seen(t as nat), from@, ends(c.next, opt_view(to)))
                &&& goes_on(c.next, from@, opt_view(to))
                &&& c.next is Some ==> c.rows@.len() > 0
                &&& c.rows@.len() <= most
                // one search of the store, and at most one more for each entry that is hidden
                &&& c.pages@ <= old(self).deep() * (1 + old(self).left(from@))
                &&& old(self).reads_only(t as nat) && old(self).newest(t as nat) ==> c.pages@ <= old(self).deep()
                &&& final(self).history() == old(self).history().push(
                    Event::Call { t: t as nat, ev: TxEv::Scan(from@, ends(c.next, opt_view(to)), pairs_view(c.rows@)) },
                )
            },
            r is Err ==> final(self).history() == old(self).history() && (old(self).faulty() || old(self).lent() is Some),
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
        }
        let x = &self.txns[i];
        proof {
            if self.reads_only(t as nat) && self.newest(t as nat) {
                lemma_set_of(x.writes.ents@);
                assert(x.writes@ == self.m@.acts[t as nat].writes);
                assert(x.writes.ents@.len() == 0) by {
                    if x.writes.ents@.len() > 0 {
                        assert(x.writes@.dom().contains(x.writes.ents@[0].0@));
                    }
                }
                assert(x.snap == self.store.view().latest());
            }
        }
        let c = match read_over(&self.store, x.snap, &x.writes, from, to, most) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        let c = match with_values(&self.store, x.snap, &x.writes, c, Ghost(from@), Ghost(opt_view(to))) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        let hi = match (&c.next, to) {
            (Some(n), _) => Some(copy(n)),
            (None, Some(t)) => Some(copy(t)),
            (None, None) => None,
        };
        self.note(i, t, copy(from), hi, Ghost(pairs_view(c.rows@)));
        Ok(c)
    }

    /// The first entry at or after `from` as `t` sees it. It observes the keys up to that entry, not beyond.
    pub fn seek(&mut self, t: u64, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).active(t as nat),
        ensures
            final(self).inv(),
            !final(self).dead(),
            frame(old(self), final(self)),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            final(self).state() == old(self).state(),
            same_room(old(self), final(self)),
            final(self).newest(t as nat) == old(self).newest(t as nat),
            final(self).active(t as nat),
            final(self).saved(t as nat) == old(self).saved(t as nat),
            final(self).seen(t as nat) == old(self).seen(t as nat),
            r matches Ok(o) ==> {
                &&& is_seek(pair_view(o), old(self).seen(t as nat), from@)
                &&& final(self).history() == old(self).history().push(
                    Event::Call { t: t as nat, ev: seek_event(from@, pair_view(o)) },
                )
            },
            r is Err ==> final(self).history() == old(self).history() && (old(self).faulty() || old(self).lent() is Some),
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
        }
        let ghost m = self.seen(t as nat);
        let x = &self.txns[i];
        let c = match read_over(&self.store, x.snap, &x.writes, from, None, 1) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        let mut c = match with_values(&self.store, x.snap, &x.writes, c, Ghost(from@), Ghost(None)) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        let ghost v = pairs_view(c.rows@);
        proof {
            broadcast use group_key;

            lemma_first(v, m, from@, from@, val_view(c.next));
        }
        let out = if c.rows.len() > 0 {
            let e = c.rows.remove(0);
            assert(v[0] == (e.0@, e.1@));
            Some(e)
        } else {
            None
        };
        let hi = match &out {
            Some(e) => Some(succ_of(&e.0)),
            None => None,
        };
        proof {
            lemma_seek_scan(pair_view(out), m, from@);
        }
        let ghost rows = match pair_view(out) {
            Some(e) => seq![e],
            None => Seq::empty(),
        };
        self.note(i, t, copy(from), hi, Ghost(rows));
        Ok(out)
    }

    /// Stores `v` under `k` in `t`, or deletes `k` when `v` is `None`. No other transaction sees it before `t` commits.
    pub fn write(&mut self, t: u64, k: Vec<u8>, v: Option<Vec<u8>>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).active(t as nat),
        ensures
            final(self).inv(),
            !final(self).dead(),
            frame(old(self), final(self)),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            final(self).state() == old(self).state(),
            same_room(old(self), final(self)),
            final(self).newest(t as nat) == old(self).newest(t as nat),
            final(self).active(t as nat),
            final(self).saved(t as nat) == old(self).saved(t as nat),
            final(self).seen(t as nat) == apply1(old(self).seen(t as nat), (k@, val_view(v))),
            final(self).history() == old(self).history().push(
                Event::Call { t: t as nat, ev: TxEv::Write((k@, val_view(v))) },
            ),
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
        }
        let ghost x = self.txns@[i as int];
        let ghost s = self.snapshot(t as nat);
        let ghost a = act_of(x);
        let ghost c = calls(self.m@.h, t as nat);
        let ghost ev = TxEv::Write((k@, val_view(v)));
        let ghost w = (k@, val_view(v));
        let mut x = Txn { id: 0, snap: 0, reads: ReadSet::new(), writes: Batch::new(), saved: None };
        self.txns.set_and_swap(i, &mut x);
        match x.saved.take() {
            Some(q) => {
                let mut q = q;
                x.writes.put_noting(k, v, &mut q.undo);
                x.saved = Some(q);
            },
            None => x.writes.put(k, v),
        }
        self.txns.set(i, x);
        let ghost b = act_of(self.txns@[i as int]);
        self.m = Ghost(self.m@.call(t as nat, ev, b));
        proof {
            lemma_foot_write(c, s, a, b, w.0, w.1);
            assert(traced(c, a)) by {
                assert(old(self).txn_ok(old(self).txns@[i as int]));
            }
            lemma_traced(c, a, b, ev);
            Self::lemma_called(old(self), self, i as int, ev, b);
            lemma_calls_push(s, c, ev);
        }
    }

    /// Sets a savepoint in `t`, in place of the one before.
    pub fn savepoint(&mut self, t: u64)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).active(t as nat),
        ensures
            final(self).inv(),
            !final(self).dead(),
            frame(old(self), final(self)),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            final(self).state() == old(self).state(),
            same_room(old(self), final(self)),
            final(self).newest(t as nat) == old(self).newest(t as nat),
            final(self).active(t as nat),
            final(self).saved(t as nat) == Some(old(self).seen(t as nat)),
            final(self).seen(t as nat) == old(self).seen(t as nat),
            final(self).history() == old(self).history(),
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
        }
        let mut x = Txn { id: 0, snap: 0, reads: ReadSet::new(), writes: Batch::new(), saved: None };
        self.txns.set_and_swap(i, &mut x);
        x.saved = Some(Saved { n: Ghost(calls(self.m@.h, t as nat).len()), undo: Vec::new() });
        self.txns.set(i, x);
        self.m = Ghost(self.m@.save(t as nat));
        proof {
            lemma_save(old(self).m@, t as nat);
            Self::lemma_saved(old(self), self, i as int);
        }
    }

    /// The table after entry `i` set a savepoint.
    proof fn lemma_saved(a: &Self, b: &Self, i: int)
        requires
            a.inv(),
            0 <= i < a.txns@.len(),
            b.store == a.store,
            b.v0 == a.v0,
            b.who == a.who,
            b.next == a.next,
            b.txns@.len() == a.txns@.len(),
            forall|j: int| 0 <= j < a.txns@.len() && j != i ==> b.txns@[j] == a.txns@[j],
            b.txns@[i] == (Txn { saved: b.txns@[i].saved, ..a.txns@[i] }),
            b.m@ == a.m@.save(a.txns@[i].id as nat),
            b.m@.acts[a.txns@[i].id as nat] == act_of(b.txns@[i]),
            b.m@.inv(),
        ensures
            b.inv(),
            frame(a, b),
    {
        let t = a.txns@[i].id as nat;
        assert(a.txn_ok(a.txns@[i]));
        Self::lemma_frame(a, b);
        assert forall|j: int| 0 <= j < b.txns@.len() implies b.txn_ok(#[trigger] b.txns@[j]) by {
            assert(a.txn_ok(a.txns@[j]));
            if j < i {
                assert(a.txns@[j].id < a.txns@[i].id);
            } else if j > i {
                assert(a.txns@[i].id < a.txns@[j].id);
            }
        }
        assert forall|j: int, k: int| 0 <= j < k < b.txns@.len() implies (#[trigger] b.txns@[j]).id < (
        #[trigger] b.txns@[k]).id && b.txns@[j].snap <= b.txns@[k].snap by {
            assert(a.txns@[j].id < a.txns@[k].id && a.txns@[j].snap <= a.txns@[k].snap);
        }
        assert forall|u: nat| #[trigger] b.m@.acts.contains_key(u) implies exists|j: int|
            0 <= j < b.txns@.len() && (#[trigger] b.txns@[j]).id == u by {
            assert(a.m@.acts.contains_key(u));
            let j = choose|j: int| 0 <= j < a.txns@.len() && (#[trigger] a.txns@[j]).id == u;
            assert(b.txns@[j].id == u);
        }
        Self::lemma_saved_why(a, b, t);
        Self::lemma_loose_as(a, b);
    }

    /// `inv_why` after `t` set a savepoint.
    proof fn lemma_saved_why(a: &Self, b: &Self, t: nat)
        requires
            a.inv(),
            a.m@.acts.contains_key(t),
            b.store == a.store,
            b.v0 == a.v0,
            b.who == a.who,
            b.m@ == a.m@.save(t),
        ensures
            b.inv_why(),
    {
        assert forall|u: nat| #[trigger] b.m@.acts.contains_key(u) implies traced(calls(b.m@.h, u), b.m@.acts[u]) by {
            assert(a.m@.acts.contains_key(u));
            assert(traced(calls(a.m@.h, u), a.m@.acts[u]));
            let c = calls(a.m@.h, u);
            assert(c.take(c.len() as int) =~= c);
        }
    }

    /// Takes back every write of `t` since its savepoint, which stays set. What `t` read since stays read: an answer was given.
    pub fn undo(&mut self, t: u64)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).active(t as nat),
            old(self).saved(t as nat) is Some,
        ensures
            final(self).inv(),
            !final(self).dead(),
            frame(old(self), final(self)),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            final(self).state() == old(self).state(),
            same_room(old(self), final(self)),
            final(self).newest(t as nat) == old(self).newest(t as nat),
            final(self).active(t as nat),
            final(self).saved(t as nat) == old(self).saved(t as nat),
            Some(final(self).seen(t as nat)) == old(self).saved(t as nat),
            exists|n: nat| final(self).history() == #[trigger] old(self).history().push(
                Event::Call { t: t as nat, ev: TxEv::Undo(n) },
            ),
    {
        let i = self.index(t);
        proof {
            self.lemma_seen(i as int);
        }
        let ghost x = self.txns@[i as int];
        let ghost s = self.snapshot(t as nat);
        let ghost a = act_of(x);
        let ghost q = a.mark->0;
        let ghost c = calls(self.m@.h, t as nat);
        let ghost ev = TxEv::Undo(q.n);
        let mut x = Txn { id: 0, snap: 0, reads: ReadSet::new(), writes: Batch::new(), saved: None };
        self.txns.set_and_swap(i, &mut x);
        if let Some(p) = x.saved.take() {
            x.writes.restore(p.undo);
            x.saved = Some(Saved { n: p.n, undo: Vec::new() });
        }
        self.txns.set(i, x);
        let ghost b = act_of(self.txns@[i as int]);
        self.m = Ghost(self.m@.call(t as nat, ev, b));
        proof {
            assert(b == (Act { writes: q.writes, ..a }));
            lemma_foot_undo(c, s, a, q);
            assert(traced(c, a)) by {
                assert(old(self).txn_ok(old(self).txns@[i as int]));
            }
            lemma_traced(c, a, b, ev);
            Self::lemma_called(old(self), self, i as int, ev, b);
            lemma_calls_push(s, c, ev);
            assert(agree(s, s, a.reads));
            assert(undone(c, q.n) =~= c.take(q.n as int));
        }
    }

    /// Snapshots stay when no version changes and no transaction is born.
    proof fn lemma_frame(a: &Self, b: &Self)
        requires
            a.m@.inv(),
            b.m@.inv(),
            b.faulty() == a.faulty(),
            b.made() == a.made(),
            b.lent() == a.lent(),
            b.m@.snap == a.m@.snap,
            b.m@.vers.len() >= a.m@.vers.len(),
            forall|v: int| 0 <= v < a.m@.vers.len() ==> #[trigger] b.m@.vers[v] == a.m@.vers[v],
        ensures
            frame(a, b),
    {
        assert forall|u: nat| #[trigger] born(a.history(), u) implies born(b.history(), u) && b.snapshot(u) == a.snapshot(u) by {
            assert(a.m@.snap.contains_key(u));
            assert(b.m@.snap.contains_key(u));
        }
        assert(b.init() == a.init());
    }

    /// Entry `i` out of the table: the others stay good.
    proof fn lemma_ended_ok(a: &Self, b: &Self, i: int)
        requires
            a.inv_txns(),
            0 <= i < a.txns@.len(),
            b.txns@ == a.txns@.remove(i),
            b.next == a.next,
            b.v0 == a.v0,
            b.m@.snap == a.m@.snap,
            b.m@.acts == a.m@.acts.remove(a.txns@[i].id as nat),
            b.m@.vers.len() >= a.m@.vers.len(),
            forall|v: int| 0 <= v < a.m@.vers.len() ==> #[trigger] b.m@.vers[v] == a.m@.vers[v],
            b.store.view().base == a.store.view().base,
            b.store.view().latest() >= a.store.view().latest(),
            forall|v: nat| #[trigger] a.store.vers().contains(v) ==> b.store.vers().contains(v),
        ensures
            forall|j: int| 0 <= j < b.txns@.len() ==> b.txn_ok(#[trigger] b.txns@[j]),
    {
        let t = a.txns@[i].id as nat;
        let (p, q) = (a.txns@, b.txns@);
        assert forall|j: int| 0 <= j < q.len() implies b.txn_ok(#[trigger] q[j]) && q[j].id != t by {
            let k = if j < i {
                j
            } else {
                j + 1
            };
            assert(q[j] == p[k]);
            assert(a.txn_ok(p[k]));
            if k < i {
                assert(p[k].id < p[i].id);
            } else {
                assert(p[i].id < p[k].id);
            }
        }
    }

    /// They stay in order.
    proof fn lemma_ended_sorted(a: &Self, b: &Self, i: int)
        requires
            a.inv_txns(),
            0 <= i < a.txns@.len(),
            b.txns@ == a.txns@.remove(i),
        ensures
            forall|j: int, k: int|
                0 <= j < k < b.txns@.len() ==> (#[trigger] b.txns@[j]).id < (#[trigger] b.txns@[k]).id && b.txns@[j].snap
                    <= b.txns@[k].snap,
    {
        let (p, q) = (a.txns@, b.txns@);
        assert forall|j: int, k: int| 0 <= j < k < q.len() implies (#[trigger] q[j]).id < (#[trigger] q[k]).id
            && q[j].snap <= q[k].snap by {
            let j2 = if j < i {
                j
            } else {
                j + 1
            };
            let k2 = if k < i {
                k
            } else {
                k + 1
            };
            assert(q[j] == p[j2] && q[k] == p[k2]);
        }
    }

    /// And none is missing.
    proof fn lemma_ended_all(a: &Self, b: &Self, i: int)
        requires
            0 <= i < a.txns@.len(),
            b.txns@ == a.txns@.remove(i),
            b.m@.acts == a.m@.acts.remove(a.txns@[i].id as nat),
            forall|t: nat| #[trigger]
                a.m@.acts.contains_key(t) ==> exists|i: int| 0 <= i < a.txns@.len() && (#[trigger] a.txns@[i]).id == t,
        ensures
            forall|u: nat| #[trigger]
                b.m@.acts.contains_key(u) ==> exists|j: int| 0 <= j < b.txns@.len() && (#[trigger] b.txns@[j]).id == u,
    {
        let (p, q) = (a.txns@, b.txns@);
        assert forall|u: nat| #[trigger] b.m@.acts.contains_key(u) implies exists|j: int|
            0 <= j < q.len() && (#[trigger] q[j]).id == u by {
            assert(a.m@.acts.contains_key(u));
            let j = choose|j: int| 0 <= j < p.len() && (#[trigger] p[j]).id == u;
            let k = if j < i {
                j
            } else {
                j - 1
            };
            assert(j != i);
            assert(q[k] == p[j]);
        }
    }

    /// The table without entry `i`: what every end of a transaction does to it, before old versions are dropped.
    proof fn lemma_ended(a: &Self, b: &Self, i: int)
        requires
            a.inv(),
            0 <= i < a.txns@.len(),
            b.txns@ == a.txns@.remove(i),
            b.next == a.next,
            b.v0 == a.v0,
            b.m@.snap == a.m@.snap,
            b.m@.acts == a.m@.acts.remove(a.txns@[i].id as nat),
            b.m@.vers.len() >= a.m@.vers.len(),
            forall|v: int| 0 <= v < a.m@.vers.len() ==> #[trigger] b.m@.vers[v] == a.m@.vers[v],
            b.store.view().base == a.store.view().base,
            b.store.view().latest() >= a.store.view().latest(),
            forall|v: nat| #[trigger] a.store.vers().contains(v) ==> b.store.vers().contains(v),
            b.faulty() == a.faulty(),
            b.made() == a.made(),
            b.lent() == a.lent(),
            b.m@.inv(),
        ensures
            b.inv_txns(),
            frame(a, b),
    {
        Self::lemma_ended_ok(a, b, i);
        Self::lemma_ended_sorted(a, b, i);
        Self::lemma_ended_all(a, b, i);
        Self::lemma_frame(a, b);
    }

    /// `inv_why` after `t` ended without a new version.
    proof fn lemma_ended_why(a: &Self, b: &Self, t: nat, e: Event)
        requires
            a.inv(),
            b.m@.inv(),
            b.m@.h == a.m@.h.push(e),
            of(e, t),
            !(e is Call),
            b.m@.vers.len() == a.m@.vers.len(),
            b.m@.snap == a.m@.snap,
            b.m@.acts == a.m@.acts.remove(t),
            b.v0 == a.v0,
            b.who == a.who,
            b.store.view().base == a.store.view().base,
            b.store.view().writes == a.store.view().writes,
        ensures
            b.inv_why(),
    {
        assert forall|u: nat| #[trigger] b.m@.acts.contains_key(u) implies a.m@.acts.contains_key(u) && b.m@.acts[u]
            == a.m@.acts[u] && calls(b.m@.h, u) == calls(a.m@.h, u) by {
            assert(a.m@.acts.contains_key(u));
            lemma_push(a.m@.h, e, u);
        }
        lemma_why_step(a.m@, b.m@, a.who@, e);
        Self::lemma_why(a, b, e);
    }

    /// `inv_why` after `t` committed as the next version with the write set it tracked.
    proof fn lemma_commit_why(a: &Self, b: &Self, t: nat, w: Writes)
        requires
            a.inv(),
            b.m@.inv(),
            a.m@.acts.contains_key(t),
            a.m@.acts[t].writes == w,
            b.m@.h == a.m@.h.push(Event::Commit { t }),
            b.m@.vers.len() == a.m@.vers.len() + 1,
            b.m@.snap == a.m@.snap,
            b.m@.acts == a.m@.acts.remove(t),
            b.v0 == a.v0,
            b.who@ == a.who@.push(t),
            b.store.view().base == a.store.view().base,
            b.store.view().writes == a.store.view().writes.push(w),
        ensures
            b.inv_why(),
    {
        let e = Event::Commit { t };
        let (p, q) = (a.store.view(), b.store.view());
        lemma_why_commit(a.m@, b.m@, a.who@, t);
        assert(may_follow(a.m@.h, e)) by {
            lemma_push(a.m@.h, e, 0);
        }
        assert forall|i: int, k: Bytes|
            0 <= i < q.writes.len() && #[trigger] q.writes[i].dom().contains(k) implies #[trigger] wrote(
            calls(b.m@.h, b.who@[q.base + i - b.v0@]),
            k,
        ) by {
            if i < p.writes.len() {
                assert(p.writes[i].dom().contains(k));
                let u = a.who@[p.base + i - a.v0@];
                assert(b.who@[q.base + i - b.v0@] == u);
                assert(committed(a.m@.h, u));
                lemma_calls_fixed(a.m@, e, u);
                assert(wrote(calls(a.m@.h, u), k));
            } else {
                assert(b.who@[q.base + i - b.v0@] == t);
                assert(traced(calls(a.m@.h, t), a.m@.acts[t]));
                lemma_push(a.m@.h, e, t);
            }
        }
    }

    /// What an append leaves behind: what the store could leave before it, or its newest version under the writes.
    proof fn lemma_append_leaves(a: StoreView, b: StoreView, w: Writes)
        requires
            a.ok(),
            a.doubt is None,
            ({
                ||| b == (StoreView { dead: true, doubt: Some(w), ..a })
                ||| b.durable >= a.durable && b == (StoreView { durable: b.durable, ..a.appended(w) })
            }),
        ensures
            forall|s: KvMap| #[trigger] b.may_leave(s) ==> a.may_leave(s) || s == over(a.at(a.latest() as int), w),
    {
        lemma_at_appended(a, w);
        assert forall|s: KvMap| #[trigger] b.may_leave(s) implies a.may_leave(s) || s == over(a.at(a.latest() as int), w) by {
            if exists|v: int| b.durable <= v <= b.latest() && s == #[trigger] b.at(v) {
                let v = choose|v: int| b.durable <= v <= b.latest() && s == #[trigger] b.at(v);
                if v <= a.latest() {
                    assert(a.holds(v));
                    assert(a.appended(w).at(v) == a.at(v));
                    assert(b.writes == a.writes ==> b.at(v) == a.at(v));
                    assert(b.writes == a.appended(w).writes ==> b.at(v) == a.appended(w).at(v));
                } else {
                    assert(b.at(v) == a.appended(w).at(v));
                }
            } else {
                assert(b.at(b.latest() as int) == a.at(a.latest() as int));
            }
        }
    }

    /// Forgetting versions that are not needed after a crash changes nothing about crashes.
    proof fn lemma_forgot_leaves(a: StoreView, v: int)
        requires
            a.ok(),
            a.base <= v <= a.durable,
        ensures
            forall|s: KvMap| #[trigger] a.forgot(v).may_leave(s) == a.may_leave(s),
    {
        let b = a.forgot(v);
        lemma_at_forgot(a, v);
        assert forall|s: KvMap| #[trigger] b.may_leave(s) implies a.may_leave(s) by {
            if exists|u: int| b.durable <= u <= b.latest() && s == #[trigger] b.at(u) {
                let u = choose|u: int| b.durable <= u <= b.latest() && s == #[trigger] b.at(u);
                assert(b.at(u) == a.at(u));
            } else {
                assert(b.at(b.latest() as int) == a.at(b.latest() as int));
            }
        }
        assert forall|s: KvMap| a.may_leave(s) implies #[trigger] b.may_leave(s) by {
            if exists|u: int| a.durable <= u <= a.latest() && s == #[trigger] a.at(u) {
                let u = choose|u: int| a.durable <= u <= a.latest() && s == #[trigger] a.at(u);
                assert(b.at(u) == a.at(u));
            } else {
                assert(b.at(b.latest() as int) == a.at(b.latest() as int));
            }
        }
    }

    /// After a transaction that read `s` ended, and perhaps made a version after `last`: drops what nobody reads any more.
    fn settle(&mut self, s: u64, last: u64)
        requires
            old(self).core(),
            !old(self).dead(),
            old(self).store.vers().contains(s as nat),
            old(self).store.vers().contains(last as nat),
            forall|v: nat| #[trigger] old(self).loose(v) ==> v == s || v == last,
        ensures
            final(self).inv(),
            !final(self).dead(),
            final(self).m == old(self).m,
            final(self).who == old(self).who,
            final(self).store.hist() == old(self).store.hist(),
            same_risk(old(self), final(self)),
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            final(self).lent() == old(self).lent(),
            same_room(old(self), final(self)),
            forall|s: KvMap| #[trigger] final(self).leaves(s) ==> old(self).leaves(s),
    {
        self.release(s);
        if last != s {
            self.release(last);
        }
        self.collect();
    }

    /// Drops the versions no open transaction reads.
    fn collect(&mut self)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            !final(self).dead(),
            final(self).m == old(self).m,
            final(self).who == old(self).who,
            final(self).store.hist() == old(self).store.hist(),
            same_risk(old(self), final(self)),
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            final(self).lent() == old(self).lent(),
            same_room(old(self), final(self)),
            forall|s: KvMap| #[trigger] final(self).leaves(s) ==> old(self).leaves(s),
    {
        proof {
            self.store.lemma_ok();
        }
        let d = self.store.durable();
        let mut v = d;
        if self.txns.len() > 0 && self.txns[0].snap < v {
            v = self.txns[0].snap;
        }
        proof {
            if self.txns@.len() > 0 {
                assert(self.txn_ok(self.txns@[0]));
            }
        }
        if v > self.store.base() {
            proof {
                assert forall|b: int| self.store.view().base <= b <= v implies #[trigger] self.store.view().forgot(b).latest() == self.store.view().latest() && forall|s: KvMap| #[trigger] self.store.view().forgot(b).may_leave(s) == self.store.view().may_leave(s) by {
                    lemma_at_forgot(self.store.view(), b);
                    Self::lemma_forgot_leaves(self.store.view(), b);
                }
            }
            let b = self.store.forget(v);
            proof {
                old(self).store.lemma_ok();
                assert(b@ == v || self.txns@.len() == 0 || v < self.txns@[0].snap);
                let (a, b) = (old(self).store.view(), self.store.view());
                lemma_at_forgot(a, b.base as int);
                assert forall|u: int| b.holds(u) implies #[trigger] b.at(u) == self.m@.vers[u - self.v0@] by {
                    assert(a.holds(u));
                    assert(a.at(u) == self.m@.vers[u - self.v0@]);
                }
                assert forall|i: int| 0 <= i < self.txns@.len() implies self.txn_ok(#[trigger] self.txns@[i]) by {
                    assert(old(self).txn_ok(old(self).txns@[i]));
                    assert(self.txns@[0].snap <= self.txns@[i].snap);
                }
                assert forall|u: nat| !#[trigger] self.loose(u) by {
                    assert(!old(self).loose(u));
                    assert(self.used(u) == old(self).used(u));
                }
                assert forall|i: int, k: Bytes|
                    0 <= i < b.writes.len() && #[trigger] b.writes[i].dom().contains(k) implies #[trigger] wrote(
                    calls(self.m@.h, self.who@[b.base + i - self.v0@]),
                    k,
                ) by {
                    let j = i + (b.base - a.base);
                    assert(a.writes[j].dom().contains(k));
                    assert(a.base + j - self.v0@ == b.base + i - self.v0@);
                }
            }
        }
    }

    /// Ends `t` and forgets its writes: nothing of it was ever visible to another transaction.
    pub fn abort(&mut self, t: u64)
        requires
            old(self).inv(),
            old(self).active(t as nat),
        ensures
            final(self).inv(),
            final(self).dead() == old(self).dead(),
            frame(old(self), final(self)),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            final(self).state() == old(self).state(),
            same_room(old(self), final(self)),
            forall|u: nat| #[trigger] final(self).newest(u) == old(self).newest(u),
            final(self).history() == old(self).history().push(Event::Abort { t: t as nat }),
            forall|s: KvMap| #[trigger] final(self).leaves(s) ==> old(self).leaves(s),
    {
        let i = self.index(t);
        let s = self.txns.remove(i).snap;
        self.m = Ghost(self.m@.abort(t as nat));
        proof {
            lemma_abort(old(self).m@, t as nat);
            Self::lemma_ended(old(self), self, i as int);
            Self::lemma_ended_why(old(self), self, t as nat, Event::Abort { t: t as nat });
            assert(calls(self.m@.h, self.m@.doubt->0) == calls(old(self).m@.h, self.m@.doubt->0)) by {
                lemma_push(old(self).m@.h, Event::Abort { t: t as nat }, self.m@.doubt->0);
            }
        }
        if !self.store.is_dead() {
            proof {
                Self::lemma_loose_ended(old(self), self, i as int);
            }
            self.settle(s, s);
        }
    }

    /// A newer write in a range `x` tracks: the transaction that made it is the reason for the conflict.
    proof fn lemma_overtaken(&self, x: Txn, j: int)
        requires
            self.inv(),
            self.txn_ok(x),
            0 <= j < x.reads.spans@.len(),
            self.store.view().touched(x.reads.spans@[j].lo@, val_view(x.reads.spans@[j].hi), x.snap as int),
        ensures
            overtaken(self.history(), x.id as nat),
    {
        let s = self.store.view();
        let m = self.m@;
        let r = x.reads.spans@[j];
        let t = x.id as nat;
        let (v, k) = choose|v: int, k: Bytes|
            x.snap <= v < s.latest() && #[trigger] s.writes[v - s.base].dom().contains(k) && #[trigger] in_range(
                k,
                r.lo@,
                val_view(r.hi),
            );
        let i = v - s.base;
        let u = self.who@[s.base + i - self.v0@];
        assert(wrote(calls(m.h, u), k));
        assert(m.snap.contains_key(t));
        assert(overlaps(m.h, t, u));
        assert(x.reads.has(k)) by {
            assert(x.reads.spans@[j].has(k));
        }
        assert(m.acts[t].reads.contains(k));
        assert(traced(calls(m.h, t), m.acts[t]));
    }

    /// Whether a read of the open transaction at `i` is out of date.
    fn stale(&self, i: usize) -> (r: bool)
        requires
            self.inv(),
            i < self.txns@.len(),
        ensures
            r ==> overtaken(self.history(), self.txns@[i as int].id as nat) && !self.newest(self.txns@[i as int].id as nat),
            !r ==> valid(self.m@, self.txns@[i as int].id as nat),
    {
        let ghost x = self.txns@[i as int];
        let ghost v = self.store.view();
        proof {
            assert(self.txn_ok(x));
            self.store.lemma_ok();
        }
        if self.txns[i].snap == self.store.latest() {
            return false;
        }
        let n = self.txns[i].reads.spans.len();
        let mut j = 0;
        while j < n
            invariant
                self.inv(),
                i < self.txns@.len(),
                x == self.txns@[i as int],
                v == self.store.view(),
                n == x.reads.spans@.len(),
                v.holds(x.snap as int),
                forall|k: int|
                    0 <= k < j ==> !v.touched(
                        (#[trigger] x.reads.spans@[k]).lo@,
                        val_view(x.reads.spans@[k].hi),
                        x.snap as int,
                    ),
            decreases n - j,
        {
            if self.store.touched(self.txns[i].reads.spans.at(j), self.txns[i].snap) {
                proof {
                    self.lemma_overtaken(x, j as int);
                }
                return true;
            }
            j += 1;
        }
        proof {
            let m = self.m@;
            let t = x.id as nat;
            assert forall|k: Bytes| #[trigger] m.acts[t].reads.contains(k) implies lookup(m.vers.last(), k) == lookup(
                m.vers[m.snap[t] as int],
                k,
            ) by {
                assert(x.reads.has(k));
                let j = choose|j: int| 0 <= j < x.reads.spans@.len() && #[trigger] x.reads.spans@[j].has(k);
                let r = x.reads.spans@[j];
                lemma_untouched(v, r.lo@, val_view(r.hi), x.snap as int, k);
                assert(v.holds(v.latest() as int));
                assert(v.at(v.latest() as int) == m.vers.last());
                assert(v.at(x.snap as int) == m.vers[m.snap[t] as int]);
            }
        }
        false
    }

    /// Commits `t`, visible to every transaction that begins from here on and durable from the next `sync` that returns.
    ///
    /// * `Ok`: `t` is in the serial order: if it wrote, right now, else (it always commits) when it began.
    /// * `Conflict`: something `t` read has been overwritten since. It is gone without a trace; run it again.
    /// * `Io`: the store died. `t` is gone from this process; after a reopen it is there whole, or not at all.
    /// * any other error: the store refused the writes and changed nothing; `t` is gone without a trace.
    pub fn commit_lazy(&mut self, t: u64) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).active(t as nat),
            old(self).lent() is None,
        ensures
            final(self).inv(),
            frame(old(self), final(self)),
            crash_safe(old(self), final(self)),
            whole(old(self), final(self), t as nat),
            old(self).reads_only(t as nat) ==> r is Ok && final(self).state() == old(self).state() && final(self).hist()
                == old(self).hist() && same_risk(old(self), final(self)),
            r is Ok ==> final(self).waiting() <= old(self).waiting() + 1,
            // the device was not written, or every commit before this one is durable now
            r is Ok ==> final(self).hist() == old(self).hist() || final(self).waiting() <= 1,
            r is Ok ==> {
                let c = calls(old(self).history(), t as nat);
                &&& !final(self).dead()
                &&& final(self).history() == old(self).history().push(Event::Commit { t: t as nat })
                &&& {
                    ||| legal(old(self).state(), c) && final(self).state() == after(old(self).state(), c)
                    ||| final(self).state() == old(self).state() && legal(old(self).snapshot(t as nat), c) && after(
                        old(self).snapshot(t as nat),
                        c,
                    ) == old(self).snapshot(t as nat)
                }
            },
            r matches Err(e) ==> {
                &&& final(self).state() == old(self).state()
                &&& e is Io <==> final(self).dead()
                &&& !(e is Io) ==> final(self).hist() == old(self).hist() && same_risk(old(self), final(self)) && same_room(old(self), final(self))
                &&& e is Conflict ==> overtaken(old(self).history(), t as nat) && !old(self).newest(t as nat)
                &&& e is Io ==> old(self).faulty()
                &&& !(e is Conflict || e is Full || e is TooBig) ==> old(self).faulty()
                &&& e is Full ==> old(self).crowded(t as nat)
                &&& e is Full || e is TooBig ==> !old(self).has_room(t as nat)
                &&& final(self).history() == old(self).history().push(
                    if e is Io {
                        Event::InDoubt { t: t as nat }
                    } else {
                        Event::Abort { t: t as nat }
                    },
                )
            },
    {
        let i = self.index(t);
        let ghost m = self.m@;
        let ghost x = self.txns@[i as int];
        proof {
            self.store.lemma_ok();
            self.lemma_seen(i as int);
            assert(m.snap.contains_key(t as nat));
        }
        if self.txns[i].writes.is_empty() {
            proof {
                lemma_over_empty(self.snapshot(t as nat));
            }
            let s = self.txns.remove(i).snap;
            proof {
                let n = lemma_commit_reader(m, t as nat);
                self.m@ = m.commit(t as nat, n, m.snap[t as nat], m.vers);
                Self::lemma_ended(old(self), self, i as int);
                Self::lemma_ended_why(old(self), self, t as nat, Event::Commit { t: t as nat });
                Self::lemma_loose_ended(old(self), self, i as int);
            }
            self.settle(s, s);
            return Ok(());
        }
        if self.stale(i) {
            self.abort(t);
            return Err(DbError::Conflict);
        }
        if self.store.latest() == u64::MAX {
            self.abort(t);
            return Err(DbError::Full);
        }
        let last = self.store.latest();
        let txn = self.txns.remove(i);
        let s = txn.snap;
        let ghost w = txn.writes@;
        let ghost v0 = self.store.view();
        proof {
            // the reads are as they were, so the calls do to the newest version what their write set does
            lemma_commit_writer(m, t as nat);
            assert(v0.at(v0.latest() as int) == m.vers.last()) by {
                assert(v0.holds(v0.latest() as int));
            }
        }
        match self.store.append(txn.writes) {
            Ok(()) => {
                proof {
                    Self::lemma_append_leaves(v0, self.store.view(), w);
                    let v = m.vers.push(over(m.vers.last(), w));
                    self.m@ = m.commit(t as nat, m.order.len() as int, m.vers.len(), v);
                    self.who@ = self.who@.push(t as nat);
                    self.lemma_appended(old(self), w);
                    Self::lemma_ended(old(self), self, i as int);
                    Self::lemma_commit_why(old(self), self, t as nat, w);
                    old(self).lemma_crash_safe(self);
                    old(self).store.lemma_ok();
                    self.store.lemma_ok();
                    assert(self.store.view().writes == old(self).store.view().writes.push(w));
                    assert(self.waiting() <= old(self).waiting() + 1);
                    Self::lemma_loose_ended(old(self), self, i as int);
                }
                self.settle(s, last);
                Ok(())
            },
            Err(e) => {
                match e {
                    DbError::Io => {
                        proof {
                            Self::lemma_append_leaves(v0, self.store.view(), w);
                            lemma_in_doubt(m, t as nat);
                            self.m@ = m.in_doubt(t as nat);
                            Self::lemma_ended(old(self), self, i as int);
                            Self::lemma_ended_why(old(self), self, t as nat, Event::InDoubt { t: t as nat });
                            self.lemma_same_at(old(self));
                            old(self).lemma_crash_safe(self);
                        }
                    },
                    _ => {
                        proof {
                            lemma_abort(m, t as nat);
                            self.m@ = m.abort(t as nat);
                            Self::lemma_ended(old(self), self, i as int);
                            Self::lemma_ended_why(old(self), self, t as nat, Event::Abort { t: t as nat });
                            Self::lemma_loose_ended(old(self), self, i as int);
                        }
                        self.settle(s, s);
                        // the store refused; `Conflict` is reserved for overtaken reads
                        if matches!(e, DbError::Conflict) {
                            return Err(DbError::Corrupt(Place::Unsaid));
                        }
                    },
                }
                Err(e)
            },
        }
    }

    /// The versions after a successful append.
    proof fn lemma_appended(&self, a: &Self, w: Writes)
        requires
            a.inv(),
            a.m@.doubt is None,
            self.store.inv(),
            self.v0 == a.v0,
            self.m@.doubt is None,
            self.m@.dur == a.m@.dur,
            self.m@.vers == a.m@.vers.push(over(a.m@.vers.last(), w)),
            self.store.view().durable >= a.store.view().durable,
            self.store.view() == (StoreView { durable: self.store.view().durable, ..a.store.view().appended(w) }),
            !a.dead(),
        ensures
            self.inv_store(),
    {
        a.store.lemma_ok();
        let (p, q) = (a.store.view(), self.store.view());
        lemma_at_appended(p, w);
        assert(p.holds(p.latest() as int));
        assert(p.at(p.latest() as int) == a.m@.vers.last());
        assert forall|v: int| q.holds(v) implies #[trigger] q.at(v) == self.m@.vers[v - self.v0@] by {
            assert(q.at(v) == p.appended(w).at(v));
            if v <= p.latest() {
                assert(p.holds(v));
                assert(p.at(v) == a.m@.vers[v - a.v0@]);
            }
        }
    }

    /// Only the flags of the store changed.
    proof fn lemma_same_at(&self, a: &Self)
        requires
            a.inv(),
            self.v0 == a.v0,
            self.m@.vers == a.m@.vers,
            self.store.view().base == a.store.view().base,
            self.store.view().state == a.store.view().state,
            self.store.view().writes == a.store.view().writes,
        ensures
            forall|v: int|
                self.store.view().holds(v) ==> #[trigger] self.store.view().at(v) == self.m@.vers[v - self.v0@],
    {
        assert forall|v: int| self.store.view().holds(v) implies #[trigger] self.store.view().at(v) == self.m@.vers[v
            - self.v0@] by {
            assert(a.store.view().holds(v));
            assert(a.store.view().at(v) == a.m@.vers[v - a.v0@]);
        }
    }

    /// A `sync` adds no state a crash could leave.
    proof fn lemma_sync_leaves(&self, a: &Self, ok: bool)
        requires
            a.inv(),
            !a.dead(),
            self.store.inv(),
            ok ==> self.store.view() == (StoreView { durable: a.store.view().latest(), ..a.store.view() }),
            !ok ==> self.store.view() == (StoreView { dead: true, ..a.store.view() }),
        ensures
            forall|s: KvMap| #[trigger] self.store.view().may_leave(s) ==> a.store.view().may_leave(s),
            ok ==> forall|s: KvMap| #[trigger] self.store.view().may_leave(s) ==> s == a.state(),
    {
        a.store.lemma_ok();
        a.lemma_state();
        let (p, q) = (a.store.view(), self.store.view());
        assert forall|s: KvMap| #[trigger] q.may_leave(s) implies p.may_leave(s) && (ok ==> s == a.state()) by {
            let v = choose|v: int| q.durable <= v <= q.latest() && s == #[trigger] q.at(v);
            assert(q.at(v) == p.at(v));
        }
    }

    /// Returns `Ok` when every commit so far, and all it depends on, will survive any crash.
    pub fn sync(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).lent() is None,
        ensures
            final(self).inv(),
            frame(old(self), final(self)),
            crash_safe(old(self), final(self)),
            final(self).state() == old(self).state(),
            forall|k: int, r: Option<KvMap>|
                old(self).hist().len() <= k < final(self).hist().len() && #[trigger] final(self).hist()[k].contains(r) ==> r is Some
                    && old(self).leaves(r->0),
            forall|s: KvMap| #[trigger] final(self).leaves(s) ==> old(self).leaves(s),
            r is Ok ==> forall|s: KvMap| #[trigger] final(self).leaves(s) ==> s == final(self).state(),
            r is Ok ==> !final(self).dead() && final(self).history() == old(self).history().push(Event::Sync),
            r is Ok ==> final(self).waiting() == 0,
            same_room(old(self), final(self)),
            r is Err ==> final(self).dead() && final(self).history() == old(self).history() && old(self).faulty(),
    {
        let ghost o = *self;
        let r = self.store.sync();
        self.synced(Ghost(o), r.is_ok());
        r
    }

    /// `Kv::keep`.
    pub fn keep(&self, pages: usize) {
        self.store.keep(pages)
    }

    /// `Kv::scrubbed`.
    pub open spec fn scrubbed(&self, from: u64, s: Scrub) -> bool {
        self.store().scrubbed(from, s)
    }

    /// `Kv::check`.
    pub fn check(&self, from: u64, n: u64) -> (r: Scrub)
        requires
            self.inv(),
            !self.dead(),
            self.lent() is None,
        ensures
            self.scrubbed(from, r),
            r.bad@.len() > 0 ==> self.faulty(),
    {
        self.store.check(from, n)
    }

    pub fn is_lent(&self) -> (r: bool)
        ensures
            r == (self.lent() is Some),
    {
        self.store.is_lent()
    }

    /// Lets go of the device for a flush: others can go on meanwhile, but not commit. `None`: nothing is lent, and `sync` does it.
    pub fn lend(&mut self) -> (r: Option<S::Loan>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).lent() is None,
        ensures
            final(self).inv(),
            !final(self).dead(),
            final(self).lent() == r,
            r matches Some(l) ==> S::ready(l),
            final(self).init() == old(self).init(),
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            final(self).history() == old(self).history(),
            final(self).state() == old(self).state(),
            final(self).hist() == old(self).hist(),
            same_risk(old(self), final(self)),
            forall|t: nat| #[trigger] final(self).snapshot(t) == old(self).snapshot(t),
            forall|t: nat| #[trigger] final(self).active(t) == old(self).active(t),
            forall|s: KvMap| #[trigger] final(self).leaves(s) == old(self).leaves(s),
            same_room(old(self), final(self)),
    {
        let r = self.store.lend();
        proof {
            self.store.lemma_ok();
            self.lemma_same_at(old(self));
            assert forall|i: int| 0 <= i < self.txns@.len() implies self.txn_ok(#[trigger] self.txns@[i]) by {
                assert(old(self).txn_ok(old(self).txns@[i]));
            }
            Self::lemma_loose_as(old(self), self);
        }
        r
    }

    /// The device is back: this is `sync`, from here.
    pub fn land(&mut self, l: S::Loan, r: Result<(), DbError>, from: Ghost<S::Loan>)
        requires
            old(self).inv(),
            old(self).lent() == Some(from@),
            S::flushed(from@, l, r is Ok),
            r matches Err(e) ==> e is Io,
        ensures
            !old(self).dead(),
            final(self).inv(),
            final(self).lent() is None,
            final(self).init() == old(self).init(),
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            forall|t: nat| #[trigger] born(old(self).history(), t) ==> born(final(self).history(), t) && final(self).snapshot(t) == old(self).snapshot(t),
            crash_safe(old(self), final(self)),
            final(self).state() == old(self).state(),
            forall|k: int, r: Option<KvMap>|
                old(self).hist().len() <= k < final(self).hist().len() && #[trigger] final(self).hist()[k].contains(r) ==> r is Some
                    && old(self).leaves(r->0),
            forall|s: KvMap| #[trigger] final(self).leaves(s) ==> old(self).leaves(s),
            r is Ok ==> forall|s: KvMap| #[trigger] final(self).leaves(s) ==> s == final(self).state(),
            r is Ok ==> !final(self).dead() && final(self).history() == old(self).history().push(Event::Sync),
            r is Ok ==> final(self).waiting() == 0,
            same_room(old(self), final(self)),
            r is Err ==> final(self).dead() && final(self).history() == old(self).history() && old(self).faulty(),
    {
        let ghost o = *self;
        let ok = r.is_ok();
        self.store.land(l, r, from);
        self.synced(Ghost(o), ok);
    }

    /// What is known here follows the store, which was made durable in state `o`, or failed.
    fn synced(&mut self, Ghost(o): Ghost<Self>, ok: bool)
        requires
            o.inv(),
            !o.dead(),
            *old(self) == (TxnDb { store: old(self).store, ..o }),
            made_durable(&o.store, &old(self).store, ok),
        ensures
            final(self).inv(),
            final(self).lent() is None,
            final(self).init() == o.init(),
            final(self).faulty() == o.faulty(),
            final(self).made() == o.made(),
            forall|t: nat| #[trigger] born(o.history(), t) ==> born(final(self).history(), t) && final(self).snapshot(t) == o.snapshot(t),
            crash_safe(&o, final(self)),
            final(self).state() == o.state(),
            forall|k: int, r: Option<KvMap>|
                o.hist().len() <= k < final(self).hist().len() && #[trigger] final(self).hist()[k].contains(r) ==> r is Some
                    && o.leaves(r->0),
            forall|s: KvMap| #[trigger] final(self).leaves(s) ==> o.leaves(s),
            ok ==> forall|s: KvMap| #[trigger] final(self).leaves(s) ==> s == final(self).state(),
            ok ==> !final(self).dead() && final(self).history() == o.history().push(Event::Sync),
            ok ==> final(self).waiting() == 0,
            same_room(&o, final(self)),
            !ok ==> final(self).dead() && final(self).history() == o.history() && o.faulty(),
    {
        proof {
            o.store.lemma_ok();
            self.lemma_sync_leaves(&o, ok);
        }
        if ok {
            self.m = Ghost(self.m@.sync());
        }
        proof {
            if ok {
                lemma_sync(o.m@);
                assert forall|u: nat| #[trigger] self.m@.acts.contains_key(u) implies calls(self.m@.h, u) == calls(
                    o.m@.h,
                    u,
                ) by {
                    lemma_push(o.m@.h, Event::Sync, u);
                }
                lemma_why_step(o.m@, self.m@, self.who@, Event::Sync);
                Self::lemma_why(&o, self, Event::Sync);
            }
            self.store.lemma_ok();
            self.lemma_same_at(&o);
            assert forall|i: int| 0 <= i < self.txns@.len() implies self.txn_ok(#[trigger] self.txns@[i]) by {
                assert(o.txn_ok(o.txns@[i]));
            }
            assert forall|u: nat| #[trigger] born(o.history(), u) implies born(self.history(), u) && self.snapshot(u) == o.snapshot(u) by {
                assert(o.m@.snap.contains_key(u));
                assert(self.m@.snap.contains_key(u));
            }
            Self::lemma_loose_as(&o, self);
            o.lemma_crash_safe(self);
        }
        if ok {
            self.collect();
        }
    }

    /// Commits `t` durably: `commit_lazy`, then `sync`. `Err(Io)`: `t` survives whole or not at all, reopen to see.
    pub fn commit(&mut self, t: u64) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).active(t as nat),
            old(self).lent() is None,
        ensures
            final(self).inv(),
            frame(old(self), final(self)),
            crash_safe_commit(old(self), final(self), t as nat),
            whole(old(self), final(self), t as nat),
            old(self).reads_only(t as nat) ==> final(self).state() == old(self).state(),
            r is Ok ==> final(self).waiting() == 0 && forall|s: KvMap| #[trigger] final(self).leaves(s) ==> s == final(self).state(),
            r is Ok ==> {
                let c = calls(old(self).history(), t as nat);
                &&& !final(self).dead()
                &&& final(self).history() == old(self).history().push(Event::Commit { t: t as nat }).push(Event::Sync)
                &&& {
                    ||| legal(old(self).state(), c) && final(self).state() == after(old(self).state(), c)
                    ||| final(self).state() == old(self).state() && legal(old(self).snapshot(t as nat), c) && after(
                        old(self).snapshot(t as nat),
                        c,
                    ) == old(self).snapshot(t as nat)
                }
            },
            r matches Err(e) ==> {
                &&& e is Io <==> final(self).dead()
                &&& e is Conflict ==> overtaken(old(self).history(), t as nat)
                &&& e is Io ==> old(self).faulty()
                &&& !(e is Conflict || e is Full || e is TooBig) ==> old(self).faulty()
                &&& e is Full ==> old(self).crowded(t as nat)
                &&& e is Full || e is TooBig ==> !old(self).has_room(t as nat)
                &&& e is Io ==> {
                    // the store failed in the commit, or in the flush after it
                    ||| final(self).state() == old(self).state() && final(self).history() == old(self).history().push(
                        Event::InDoubt { t: t as nat },
                    )
                    ||| {
                        let c = calls(old(self).history(), t as nat);
                        &&& final(self).history() == old(self).history().push(Event::Commit { t: t as nat })
                        &&& {
                            ||| legal(old(self).state(), c) && final(self).state() == after(old(self).state(), c)
                            ||| final(self).state() == old(self).state() && legal(old(self).snapshot(t as nat), c) && after(
                                old(self).snapshot(t as nat),
                                c,
                            ) == old(self).snapshot(t as nat)
                        }
                    }
                }
                &&& !(e is Io) ==> final(self).state() == old(self).state() && final(self).history()
                    == old(self).history().push(Event::Abort { t: t as nat })
                &&& !(e is Io) ==> same_room(old(self), final(self))
            },
    {
        match self.commit_lazy(t) {
            Ok(()) => {},
            Err(e) => return Err(e),
        }
        match self.sync() {
            Ok(()) => Ok(()),
            Err(_) => Err(DbError::Io),
        }
    }
}

} // verus!
