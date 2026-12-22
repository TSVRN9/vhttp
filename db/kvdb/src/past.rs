//! What a client of a database shared between threads can know for good. The database is behind a lock, so between two of
//! its calls a client knows nothing of its state; but the past only grows. A `Past` is a piece of ghost evidence that some
//! part of the one history of that database has happened. Clients on any threads can hold them, copy them and put them side
//! by side: of two, one is the beginning of the other (`lemma_one`). So all answers all clients ever got stand in one
//! history, and that one is strictly serializable (`theorem`); and what a crash leaves later keeps it (`lemma_power`).
#[cfg(verus_only)]
use crate::db::reopens;
#[allow(unused_imports)]
use db_disk::disk::Media;
#[allow(unused_imports)]
use db_txn::history::*;
#[allow(unused_imports)]
#[cfg(verus_only)]
use dbpager::kv::{lemma_restart, recovers_to};
#[allow(unused_imports)]
use dbspec::bytes::*;
#[allow(unused_imports)]
use dbspec::seams::History;
#[allow(unused_imports)]
use dbspec::serial::*;
use vstd::prelude::*;
use vstd::resource::map::*;
#[allow(unused_imports)]
use vstd::resource::Loc;

verus! {

/// One thing that happened to the database since it was shared.
pub ghost enum Step {
    /// A client was answered.
    Said(Event),
    /// The device entered a state that recovers to one of these.
    Went(ISet<Option<KvMap>>),
}

/// What tells one shared database from another, and how it began.
pub ghost struct Names {
    pub log: Loc,
    pub txns: Loc,
    pub init: KvMap,
    /// The history when it was shared, and what the device's states so far recover to.
    pub before: Seq<Event>,
    pub hist: History<KvMap>,
}

pub open spec fn said(j: Seq<Step>) -> Seq<Event>
    decreases j.len(),
{
    if j.len() == 0 {
        Seq::empty()
    } else {
        match j.last() {
            Step::Said(e) => said(j.drop_last()).push(e),
            Step::Went(_) => said(j.drop_last()),
        }
    }
}

pub open spec fn went(j: Seq<Step>) -> History<KvMap>
    decreases j.len(),
{
    if j.len() == 0 {
        Seq::empty()
    } else {
        match j.last() {
            Step::Said(_) => went(j.drop_last()),
            Step::Went(s) => went(j.drop_last()).push(s),
        }
    }
}

/// What the one call that runs can add to the history while it moves the device.
pub open spec fn in_flight(es: Seq<Event>) -> bool {
    ||| es.len() == 0
    ||| es.len() == 1 && !(es[0] is Begin) && !(es[0] is Call)
    ||| es.len() == 2 && es[0] is Commit && es[1] is Sync
}

/// `s` is what a crash may leave of the history `h`, with or without the call in flight.
pub open spec fn left_by(h: Seq<Event>, init: KvMap, s: KvMap) -> bool {
    exists|es: Seq<Event>, now: KvMap| in_flight(es) && #[trigger] crash_consistent(h + es, init, now, s)
}

pub open spec fn all_left_by(r: ISet<Option<KvMap>>, h: Seq<Event>, init: KvMap) -> bool {
    forall|x: Option<KvMap>| #[trigger] r.contains(x) ==> x is Some && left_by(h, init, x->0)
}

/// A crash at each step leaves what the history up to that step, and the call in flight, allow.
pub open spec fn sound(n: Names, j: Seq<Step>) -> bool
    decreases j.len(),
{
    j.len() == 0 || {
        &&& sound(n, j.drop_last())
        &&& j.last() matches Step::Went(r) ==> all_left_by(r, n.before + said(j.drop_last()), n.init)
    }
}

/// `s` is what a crash may leave of some history between `p` and `q`, both included, with the call in flight then.
pub open spec fn left_between(p: Seq<Event>, q: Seq<Event>, init: KvMap, s: KvMap) -> bool {
    exists|h: Seq<Event>| p.is_prefix_of(h) && h.is_prefix_of(q) && #[trigger] left_by(h, init, s)
}

pub proof fn lemma_push_step(n: Names, j: Seq<Step>, x: Step)
    ensures
        said(j.push(x)) == (match x {
            Step::Said(e) => said(j).push(e),
            Step::Went(_) => said(j),
        }),
        went(j.push(x)) == (match x {
            Step::Said(_) => went(j),
            Step::Went(s) => went(j).push(s),
        }),
        sound(n, j.push(x)) <==> sound(n, j) && (x matches Step::Went(r) ==> all_left_by(r, n.before + said(j), n.init)),
{
    assert(j.push(x).drop_last() =~= j);
}

/// The beginning of a run is the beginning of its history.
pub proof fn lemma_prefix(p: Seq<Step>, q: Seq<Step>)
    requires
        p.is_prefix_of(q),
    ensures
        said(p).is_prefix_of(said(q)),
        went(p).is_prefix_of(went(q)),
    decreases q.len(),
{
    if p.len() == q.len() {
        assert(p =~= q);
    } else {
        assert(p.is_prefix_of(q.drop_last()));
        lemma_prefix(p, q.drop_last());
    }
}

proof fn lemma_left(n: Names, p: Seq<Step>, q: Seq<Step>, k: int)
    requires
        p.is_prefix_of(q),
        sound(n, q),
        went(p).len() <= k < went(q).len(),
    ensures
        forall|r: Option<KvMap>| #[trigger]
            went(q)[k].contains(r) ==> r is Some && left_between(n.before + said(p), n.before + said(q), n.init, r->0),
    decreases q.len(),
{
    lemma_prefix(p, q);
    if p.len() == q.len() {
        assert(p =~= q);
    } else {
        let o = q.drop_last();
        assert(p.is_prefix_of(o));
        lemma_prefix(p, o);
        assert(o.is_prefix_of(q));
        lemma_prefix(o, q);
        let (hp, ho, hq) = (n.before + said(p), n.before + said(o), n.before + said(q));
        assert(hp.is_prefix_of(ho) && ho.is_prefix_of(hq));
        if k < went(o).len() {
            lemma_left(n, p, o, k);
            assert forall|r: Option<KvMap>| #[trigger] went(q)[k].contains(r) implies r is Some && left_between(hp, hq, n.init, r->0) by {
                assert(went(o)[k].contains(r));
                let h = choose|h: Seq<Event>| hp.is_prefix_of(h) && h.is_prefix_of(ho) && #[trigger] left_by(h, n.init, r->0);
                assert(h.is_prefix_of(hq));
            }
        } else {
            assert forall|r: Option<KvMap>| #[trigger] went(q)[k].contains(r) implies r is Some && left_between(hp, hq, n.init, r->0) by {
                assert(left_by(ho, n.init, r->0));
            }
        }
    }
}

/// Every step of `j`, by its number.
pub open spec fn steps_of(j: Seq<Step>, m: Map<int, Step>) -> bool {
    &&& forall|i: int| #[trigger] m.contains_key(i) <==> 0 <= i < j.len()
    &&& forall|i: int| 0 <= i < j.len() ==> #[trigger] m[i] == j[i]
}

/// A crash with no call running leaves what `h` allows, `now` being the committed state; if `live` and every commit was synced, just `now`.
pub open spec fn rests(hist: History<KvMap>, h: Seq<Event>, init: KvMap, now: KvMap, live: bool) -> bool {
    &&& hist.len() > 0
    &&& live && all_synced(h) ==> forall|r: Option<KvMap>| #[trigger] hist.last().contains(r) ==> r == Some(now)
    &&& forall|r: Option<KvMap>| #[trigger] hist.last().contains(r) ==> r is Some && crash_consistent(h, init, now, r->0)
}

/// Evidence that the database `names()` has a history that begins with `history()`.
pub tracked struct Past {
    ghost names: Names,
    ghost log: Seq<Step>,
    ghost state: KvMap,
    ghost moments: Seq<Media>,
    ghost live: bool,
    tracked held: GhostPersistentSubmap<int, Step>,
}

impl Past {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.held.id() == self.names.log
        &&& steps_of(self.log, self.held@)
        &&& sound(self.names, self.log)
        &&& well_formed(self.history())
        &&& strictly_serializable(self.history(), self.names.init, self.state)
        &&& self.moments.map_values(|m: Media| recovers_to(m)) == self.hist()
        &&& rests(self.hist(), self.history(), self.names.init, self.state, self.live)
    }

    pub closed spec fn names(self) -> Names {
        self.names
    }

    /// Everything that had happened since the database was shared.
    pub closed spec fn log(self) -> Seq<Step> {
        self.log
    }

    /// The committed state then.
    pub closed spec fn state(self) -> KvMap {
        self.state
    }

    /// Every state the device had been in then, oldest first (`db::past`).
    pub closed spec fn moments(self) -> Seq<Media> {
        self.moments
    }

    /// No call had failed with `Io` then.
    pub closed spec fn live(self) -> bool {
        self.live
    }

    /// What all clients had asked and been answered.
    pub open spec fn history(self) -> Seq<Event> {
        self.names().before + said(self.log())
    }

    pub open spec fn init(self) -> KvMap {
        self.names().init
    }

    spec fn hist(self) -> History<KvMap> {
        self.names.hist + went(self.log)
    }

    /// `self` is of the same database as `p`, and no earlier.
    pub open spec fn follows(self, p: Past) -> bool {
        &&& self.names() == p.names()
        &&& p.log().is_prefix_of(self.log())
    }

    /// The claim: the history is strictly serializable, and if the machine had stopped then, the device would have been
    /// found to hold every synced transaction, each transaction whole or not at all; exactly the committed state, if `live` and
    /// every commit was synced, as when `history` ends in `Sync` (`lemma_all_synced`).
    pub proof fn theorem(tracked &self)
        ensures
            well_formed(self.history()),
            strictly_serializable(self.history(), self.init(), self.state()),
            self.moments().len() > 0,
            forall|n: Media| #[trigger]
                self.moments().last().crashes_to(n) ==> reopens(
                    n,
                    |s: KvMap| crash_consistent(self.history(), self.init(), self.state(), s),
                ),
            self.live() && all_synced(self.history()) ==> forall|n: Media| #[trigger]
                self.moments().last().crashes_to(n) ==> reopens(n, |s: KvMap| s == self.state()),
    {
        use_type_invariant(self);
        let f = |m: Media| recovers_to(m);
        let ms = self.moments;
        assert(ms.map_values(f).len() == ms.len());
        assert forall|n: Media| #[trigger] ms.last().crashes_to(n) implies reopens(
            n,
            |s: KvMap| crash_consistent(self.history(), self.init(), self.state(), s),
        ) by {
            lemma_restart(ms.last(), n);
            assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && crash_consistent(
                self.history(),
                self.init(),
                self.state(),
                r->0,
            ) by {
                assert(ms.map_values(f).last() == recovers_to(ms.last()));
                assert(self.hist().last().contains(r));
            }
        }
        if self.live && all_synced(self.history()) {
            assert forall|n: Media| #[trigger] ms.last().crashes_to(n) implies reopens(n, |s: KvMap| s == self.state()) by {
                lemma_restart(ms.last(), n);
                assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && r->0 == self.state() by {
                    assert(ms.map_values(f).last() == recovers_to(ms.last()));
                    assert(self.hist().last().contains(r));
                }
            }
        }
    }

    /// Any two clients speak of one history: of two pasts of one database, one is the beginning of the other.
    pub proof fn lemma_one(tracked &self, tracked q: &Past)
        requires
            self.names() == q.names(),
        ensures
            self.follows(*q) || q.follows(*self),
    {
        use_type_invariant(self);
        use_type_invariant(q);
        let tracked mut a = self.held.duplicate();
        a.intersection_agrees(&q.held);
        let (x, y) = (self.log, q.log);
        assert forall|i: int| 0 <= i < x.len() && i < y.len() implies x[i] == y[i] by {
            assert(a@.contains_key(i) && q.held@.contains_key(i));
            assert(a@[i] == x[i] && q.held@[i] == y[i]);
        }
        if x.len() <= y.len() {
            assert(x.is_prefix_of(y));
        } else {
            assert(y.is_prefix_of(x));
        }
    }

    /// What follows from the log being longer.
    pub proof fn lemma_follows(tracked &self, p: Past)
        requires
            self.follows(p),
        ensures
            p.history().is_prefix_of(self.history()),
            forall|t: nat| #[trigger] synced(p.history(), t) ==> synced(self.history(), t),
    {
        lemma_prefix(p.log(), self.log());
        lemma_synced(p.history(), self.history());
    }

    /// If the machine stops while some call of any thread runs, after `p` was known and before `self` was, the device hold
    /// what a history no shorter than `p`'s allows, with the call in flight then done, half done or not done. With
    /// `lemma_kept`: every transaction whose sync some client had heard of is there.
    pub proof fn lemma_power(tracked &self, tracked p: &Past, k: int, n: Media)
        requires
            self.follows(*p),
            p.moments().len() <= k < self.moments().len(),
            self.moments()[k].crashes_to(n),
        ensures
            reopens(n, |s: KvMap| left_between(p.history(), self.history(), self.init(), s)),
    {
        use_type_invariant(self);
        use_type_invariant(p);
        let f = |m: Media| recovers_to(m);
        let c = self.names.hist.len();
        lemma_restart(self.moments[k], n);
        assert(self.moments.map_values(f).len() == self.moments.len());
        assert(p.moments.map_values(f).len() == p.moments.len());
        assert(self.moments.map_values(f)[k] == recovers_to(self.moments[k]));
        lemma_left(self.names, p.log, self.log, k - c);
        assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && left_between(
            p.history(),
            self.history(),
            self.init(),
            r->0,
        ) by {
            assert(went(self.log)[k - c].contains(r));
        }
    }

    /// `r` says what `self` says.
    pub open spec fn same(self, r: Past) -> bool {
        &&& r.names() == self.names()
        &&& r.log() == self.log()
        &&& r.state() == self.state()
        &&& r.moments() == self.moments()
        &&& r.live() == self.live()
    }

    pub proof fn dup(tracked &self) -> (tracked r: Past)
        ensures
            self.same(r),
    {
        use_type_invariant(self);
        let tracked held = self.held.duplicate();
        let tracked r = Past { names: self.names, log: self.log, state: self.state, moments: self.moments, live: self.live, held };
        r
    }
}

/// What was synced stays synced.
pub proof fn lemma_synced(p: Seq<Event>, q: Seq<Event>)
    requires
        p.is_prefix_of(q),
    ensures
        forall|t: nat| #[trigger] synced(p, t) ==> synced(q, t),
{
    assert forall|t: nat| #[trigger] synced(p, t) implies synced(q, t) by {
        let (i, j) = choose|i: int, j: int|
            0 <= i < j < p.len() && #[trigger] p[i] == (Event::Commit { t }) && #[trigger] p[j] == Event::Sync;
        assert(q[i] == p[i] && q[j] == p[j]);
    }
}

/// Real time: a transaction that begins after `p` was known (`Shared::begin_after`) comes after every commit in `p`, so in the
/// serial order too, and sees it.
pub proof fn lemma_begun_after(p: Seq<Event>, q: Seq<Event>, u: nat, t: nat)
    requires
        p.is_prefix_of(q),
        committed(p, u),
        q.len() > 0,
        q.last() == (Event::Begin { t }),
    ensures
        precedes(q, u, t),
{
    let i = choose|i: int| 0 <= i < p.len() && p[i] == (Event::Commit { t: u });
    assert(q[i] == p[i]);
    assert(q[q.len() - 1] == (Event::Begin { t }));
}

/// What `left_between` is good for: the state is that after some whole transactions of a serial order, `t`, synced in `p`,
/// among them.
pub proof fn lemma_kept(p: Seq<Event>, q: Seq<Event>, init: KvMap, s: KvMap, t: nat)
    requires
        left_between(p, q, init, s),
        synced(p, t),
    ensures
        exists|h: Seq<Event>, now: KvMap| p.is_prefix_of(h) && synced(h, t) && #[trigger] crash_consistent(h, init, now, s),
{
    let h = choose|h: Seq<Event>| p.is_prefix_of(h) && h.is_prefix_of(q) && #[trigger] left_by(h, init, s);
    let (es, now) = choose|es: Seq<Event>, now: KvMap| in_flight(es) && #[trigger] crash_consistent(h + es, init, now, s);
    assert(p.is_prefix_of(h + es));
    lemma_synced(p, h + es);
}

// --- the books behind the lock ---

/// What an open transaction has seen: the committed state when it began, and its calls.
pub ghost struct Local {
    pub snap: KvMap,
    pub calls: Seq<TxEv>,
}

/// The authority over the log and over what each handle knows of its transaction.
pub tracked struct Books {
    pub ghost j: Seq<Step>,
    pub tracked log: GhostMapAuth<int, Step>,
    /// All of `j`, for new `Past`s.
    pub tracked known: GhostPersistentSubmap<int, Step>,
    pub tracked txns: GhostMapAuth<nat, Local>,
}

impl Books {
    /// The books have `h` as the history and `hist` as what each device state recovers to.
    pub open spec fn say(self, n: Names, h: Seq<Event>, hist: History<KvMap>) -> bool {
        &&& self.log.id() == n.log
        &&& self.known.id() == n.log
        &&& self.txns.id() == n.txns
        &&& steps_of(self.j, self.log@)
        &&& steps_of(self.j, self.known@)
        &&& sound(n, self.j)
        &&& h == n.before + said(self.j)
        &&& hist == n.hist + went(self.j)
    }

    /// The books of a database that is shared now.
    pub proof fn new(init: KvMap, h: Seq<Event>, hist: History<KvMap>) -> (tracked r: (Books, Ghost<Names>))
        ensures
            r.0.say(r.1@, h, hist),
            r.0.j.len() == 0,
            r.0.txns@ == Map::<nat, Local>::empty(),
            r.1@.init == init,
            r.1@.before == h,
            r.1@.hist == hist,
    {
        let tracked (log, sub) = GhostMapAuth::<int, Step>::new(Map::empty());
        let tracked (txns, _t) = GhostMapAuth::<nat, Local>::new(Map::empty());
        let tracked known = sub.persist();
        let n = Names { log: log.id(), txns: txns.id(), init, before: h, hist };
        let j = Seq::<Step>::empty();
        assert(h + said(j) =~= h);
        assert(hist + went(j) =~= hist);
        let tracked b = Books { j, log, known, txns };
        (b, Ghost(n))
    }

    /// One more step in the log.
    proof fn step(tracked &mut self, n: Names, h: Seq<Event>, hist: History<KvMap>, x: Step)
        requires
            old(self).say(n, h, hist),
            x matches Step::Went(r) ==> all_left_by(r, h, n.init),
        ensures
            final(self).j == old(self).j.push(x),
            final(self).txns == old(self).txns,
            final(self).say(
                n,
                if let Step::Said(e) = x {
                    h.push(e)
                } else {
                    h
                },
                if let Step::Went(r) = x {
                    hist.push(r)
                } else {
                    hist
                },
            ),
    {
        let j = self.j;
        lemma_push_step(n, j, x);
        let tracked p = self.log.insert(j.len() as int, x);
        let tracked q = p.persist();
        self.known.combine_points_to(q);
        self.j = j.push(x);
        match x {
            Step::Said(e) => assert(n.before + said(j).push(e) =~= h.push(e)),
            Step::Went(r) => assert(n.hist + went(j).push(r) =~= hist.push(r)),
        }
    }

    /// The history grew by one event.
    pub proof fn say_one(tracked &mut self, n: Names, h: Seq<Event>, hist: History<KvMap>, e: Event)
        requires
            old(self).say(n, h, hist),
        ensures
            final(self).say(n, h.push(e), hist),
            final(self).txns == old(self).txns,
            old(self).j.is_prefix_of(final(self).j),
    {
        self.step(n, h, hist, Step::Said(e));
    }

    /// The device moved on to `new`, before the history grew.
    pub proof fn move_to(tracked &mut self, n: Names, h: Seq<Event>, hist: History<KvMap>, new: History<KvMap>)
        requires
            old(self).say(n, h, hist),
            hist.len() <= new.len(),
            forall|k: int| 0 <= k < hist.len() ==> #[trigger] new[k] == hist[k],
            forall|k: int| hist.len() <= k < new.len() ==> all_left_by(#[trigger] new[k], h, n.init),
        ensures
            final(self).say(n, h, new),
            final(self).txns == old(self).txns,
            old(self).j.is_prefix_of(final(self).j),
        decreases new.len() - hist.len(),
    {
        if hist.len() == new.len() {
            assert(hist =~= new);
        } else {
            let r = new[hist.len() as int];
            self.step(n, h, hist, Step::Went(r));
            self.move_to(n, h, hist.push(r), new);
        }
    }

    /// What anyone knows is in the books.
    pub proof fn lemma_knows(tracked &self, tracked p: &Past, n: Names, h: Seq<Event>, hist: History<KvMap>)
        requires
            self.say(n, h, hist),
            p.names() == n,
        ensures
            p.log().is_prefix_of(self.j),
    {
        use_type_invariant(p);
        p.held.agree(&self.log);
        let (x, y) = (p.log, self.j);
        assert(p.held@ <= self.log@);
        assert forall|i: int| 0 <= i < x.len() implies i < y.len() && x[i] == #[trigger] y[i] by {
            assert(p.held@.contains_key(i));
            assert(p.held@.dom().contains(i));
            assert(self.log@.dom().contains(i));
            assert(self.log@.contains_key(i));
            assert(self.log@[i] == p.held@[i]);
        }
        if x.len() > y.len() {
            let i = y.len() as int;
            assert(p.held@.dom().contains(i));
            assert(self.log@.dom().contains(i));
            assert(self.log@.contains_key(i));
        }
        assert(x =~= y.take(x.len() as int));
    }

    /// The evidence of all there is.
    pub proof fn past(tracked &self, n: Names, h: Seq<Event>, state: KvMap, ms: Seq<Media>, live: bool) -> (tracked r: Past)
        requires
            self.say(n, h, ms.map_values(|m: Media| recovers_to(m))),
            well_formed(h),
            strictly_serializable(h, n.init, state),
            rests(ms.map_values(|m: Media| recovers_to(m)), h, n.init, state, live),
        ensures
            r.names() == n,
            r.log() == self.j,
            r.history() == h,
            r.state() == state,
            r.moments() == ms,
            r.live() == live,
    {
        let tracked held = self.known.duplicate();
        let tracked r = Past { names: n, log: self.j, state, moments: ms, live, held };
        r
    }
}

} // verus!
