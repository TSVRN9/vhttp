//! What a client of a database shared between threads can know for good. The database is behind a lock, so between two of
//! its calls a client knows nothing of its state; but the past only grows. A `Past` is a piece of ghost evidence that some
//! part of the one history of that database has happened. Clients on any threads can hold them, copy them and put them side
//! by side: of two, one is the beginning of the other (`lemma_one`). So all answers all clients ever got stand in one
//! history, and that one is strictly serializable (`theorem`); and what a crash leaves later keeps it (`lemma_power`).
#[allow(unused_imports)]
use crate::api::Error;
#[cfg(verus_only)]
use crate::db::reopens;
#[allow(unused_imports)]
use db_txn::history::*;
#[allow(unused_imports)]
use db_disk::disk::Media;
#[cfg(verus_only)]
use dbpager::kv::{lemma_restart, recovers_to, work};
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

/// The committed state at some moment, and the room there was then for more.
pub ghost struct Now {
    pub map: KvMap,
    /// Pages that nothing committed used.
    pub spare: int,
    /// No number was left for one more version (`TxnDb::worn`).
    pub worn: bool,
    /// The writes there was room for, in the file and in the log (`TxnDb::takes`).
    pub takes: ISet<Seq<Write>>,
}

impl Now {
    /// The pages left were no more than the writes `ws` can change.
    pub open spec fn crowds(self, ws: Seq<Write>) -> bool {
        self.worn || self.spare <= work(self.map, ws)
    }
}

/// `ws` is what the calls `c` on the state `snap` wrote, each key once, in order.
pub open spec fn is_batch(snap: KvMap, c: Seq<TxEv>, ws: Seq<Write>) -> bool {
    &&& apply(snap, ws) == after(snap, c)
    &&& forall|i: int, j: int| 0 <= i < j < ws.len() ==> lex_lt((#[trigger] ws[i]).0, (#[trigger] ws[j]).0)
    &&& forall|i: int| 0 <= i < ws.len() ==> wrote(c, (#[trigger] ws[i]).0)
}

/// A commit of what the calls `c` wrote, refused for `why` in the state `now`: if it said that there is no room, there was none,
/// whether or not the device may fail. `Full`: the pages left were no more than its writes can change. `TooBig`: it does not fit the log.
pub open spec fn short(why: Error, snap: KvMap, c: Seq<TxEv>, now: Now) -> bool {
    &&& why is Full ==> exists|ws: Seq<Write>| #[trigger] is_batch(snap, c, ws) && now.crowds(ws)
    &&& why is TooBig ==> exists|ws: Seq<Write>| #[trigger] is_batch(snap, c, ws) && !now.takes.contains(ws)
}

/// One thing that happened to the database since it was shared.
pub ghost enum Step {
    /// A client was answered, and this was the committed state then.
    Said(Event, Now),
    /// The device entered a state that recovers to one of these.
    Went(ISet<Option<KvMap>>),
}

/// What tells one shared database from another, and how it began.
pub ghost struct Names {
    pub log: Loc,
    pub txns: Loc,
    /// Of the device, while it is out for a flush.
    pub air: Loc,
    pub init: KvMap,
    /// The committed state and the history when it was shared, and what the device's states so far recover to.
    pub now: Now,
    pub before: Seq<Event>,
    pub hist: History<KvMap>,
    /// The device may fail.
    pub faulty: bool,
}

pub open spec fn said(j: Seq<Step>) -> Seq<Event>
    decreases j.len(),
{
    if j.len() == 0 {
        Seq::empty()
    } else {
        match j.last() {
            Step::Said(e, _) => said(j.drop_last()).push(e),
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
            Step::Said(..) => went(j.drop_last()),
            Step::Went(s) => went(j.drop_last()).push(s),
        }
    }
}

/// The committed state after `j`.
pub open spec fn now_at(n: Names, j: Seq<Step>) -> Now
    decreases j.len(),
{
    if j.len() == 0 {
        n.now
    } else {
        match j.last() {
            Step::Said(_, s) => s,
            Step::Went(_) => now_at(n, j.drop_last()),
        }
    }
}

/// What the one call that runs can add to the history while it moves the device.
pub open spec fn in_flight(es: Seq<Event>) -> bool {
    ||| es.len() == 0
    ||| es.len() == 1 && !(es[0] is Begin) && !(es[0] is Call)
    ||| es.len() == 2 && es[0] is Commit && es[1] is Sync
}

/// Where a call that says `es` after `h` takes the committed state: it stays, or gets what the transaction that commits wrote.
pub open spec fn leads(h: Seq<Event>, es: Seq<Event>, now: KvMap, to: KvMap) -> bool {
    to == now || es.len() > 0 && (es[0] matches Event::Commit { t } && to == after(now, calls(h, t)))
}

/// `s` is what a crash may leave of the history `h`, which led to the state `now`, with or without the call in flight.
pub open spec fn left_by(h: Seq<Event>, init: KvMap, now: KvMap, s: KvMap) -> bool {
    exists|es: Seq<Event>, to: KvMap| in_flight(es) && leads(h, es, now, to) && #[trigger] crash_consistent(h + es, init, to, s)
}

pub open spec fn all_left_by(r: ISet<Option<KvMap>>, h: Seq<Event>, init: KvMap, now: KvMap) -> bool {
    forall|x: Option<KvMap>| #[trigger] r.contains(x) ==> x is Some && left_by(h, init, now, x->0)
}

/// A crash at each step leaves what the history up to that step, and the call in flight, allow.
pub open spec fn sound(n: Names, j: Seq<Step>) -> bool
    decreases j.len(),
{
    j.len() == 0 || {
        &&& sound(n, j.drop_last())
        &&& j.last() matches Step::Went(r) ==> all_left_by(r, n.before + said(j.drop_last()), n.init, now_at(n, j.drop_last()).map)
    }
}

/// `s` is what a crash may leave when the log is somewhere between `p` and `q`, both included, with the call in flight then.
pub open spec fn left_between(n: Names, p: Seq<Step>, q: Seq<Step>, s: KvMap) -> bool {
    exists|j: Seq<Step>|
        p.is_prefix_of(j) && j.is_prefix_of(q) && #[trigger] left_by(n.before + said(j), n.init, now_at(n, j).map, s)
}

pub proof fn lemma_push_step(n: Names, j: Seq<Step>, x: Step)
    ensures
        said(j.push(x)) == (match x {
            Step::Said(e, _) => said(j).push(e),
            Step::Went(_) => said(j),
        }),
        now_at(n, j.push(x)) == (match x {
            Step::Said(_, s) => s,
            Step::Went(_) => now_at(n, j),
        }),
        went(j.push(x)) == (match x {
            Step::Said(..) => went(j),
            Step::Went(s) => went(j).push(s),
        }),
        sound(n, j.push(x)) <==> sound(n, j) && (x matches Step::Went(r) ==> all_left_by(r, n.before + said(j), n.init, now_at(n, j).map)),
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
        forall|r: Option<KvMap>| #[trigger] went(q)[k].contains(r) ==> r is Some && left_between(n, p, q, r->0),
    decreases q.len(),
{
    if p.len() == q.len() {
        assert(p =~= q);
    } else {
        let o = q.drop_last();
        assert(p.is_prefix_of(o) && o.is_prefix_of(q));
        lemma_prefix(o, q);
        if k < went(o).len() {
            lemma_left(n, p, o, k);
            assert forall|r: Option<KvMap>| #[trigger] went(q)[k].contains(r) implies r is Some && left_between(n, p, q, r->0) by {
                assert(went(o)[k].contains(r));
                let j = choose|j: Seq<Step>|
                    p.is_prefix_of(j) && j.is_prefix_of(o) && #[trigger] left_by(n.before + said(j), n.init, now_at(n, j).map, r->0);
                assert(j.is_prefix_of(q));
            }
        } else {
            assert forall|r: Option<KvMap>| #[trigger] went(q)[k].contains(r) implies r is Some && left_between(n, p, q, r->0) by {
                assert(left_by(n.before + said(o), n.init, now_at(n, o).map, r->0));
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
    ghost now: Now,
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
        &&& self.now == now_at(self.names, self.log)
        &&& well_formed(self.history())
        &&& strictly_serializable(self.history(), self.names.init, self.now.map)
        &&& self.moments.map_values(|m: Media| recovers_to(m)) == self.hist()
        &&& rests(self.hist(), self.history(), self.names.init, self.now.map, self.live)
    }

    pub closed spec fn names(self) -> Names {
        self.names
    }

    /// Everything that had happened since the database was shared.
    pub closed spec fn log(self) -> Seq<Step> {
        self.log
    }

    /// The committed state then, and the room there was.
    pub closed spec fn now(self) -> Now {
        self.now
    }

    pub open spec fn state(self) -> KvMap {
        self.now().map
    }

    /// Every state the device had been in then, oldest first (`db::past`), but for those of a flush that runs beside other calls
    /// (`Shared::depart`): the database is told of these when it lands.
    pub closed spec fn moments(self) -> Seq<Media> {
        self.moments
    }

    /// No call had failed with `Io` then. A flush that is out counts only once it has landed.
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

    /// The log has the committed state.
    pub proof fn lemma_state(tracked &self)
        ensures
            self.now() == now_at(self.names(), self.log()),
    {
        use_type_invariant(self);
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
    /// every commit was synced, as when `history` ends in `Sync` (`lemma_all_synced`). While a flight was out (`Shared::depart`) this is the
    /// device as it was when it left: a `Past` never knows what the flight did since.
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

    /// If the machine stops while some call of any thread runs, after `p` was known and before `self` was, the device holds
    /// what a history no shorter than `p`'s allows, with the call in flight then done, half done or not done: what `lemma_kept`
    /// says.
    pub proof fn lemma_power(tracked &self, tracked p: &Past, k: int, n: Media)
        requires
            self.follows(*p),
            p.moments().len() <= k < self.moments().len(),
            self.moments()[k].crashes_to(n),
        ensures
            reopens(n, |s: KvMap| left_between(self.names(), p.log(), self.log(), s)),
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
            self.names(),
            p.log(),
            self.log(),
            r->0,
        ) by {
            assert(went(self.log)[k - c].contains(r));
        }
    }

    /// `r` says what `self` says.
    pub open spec fn same(self, r: Past) -> bool {
        &&& r.names() == self.names()
        &&& r.log() == self.log()
        &&& r.now() == self.now()
        &&& r.moments() == self.moments()
        &&& r.live() == self.live()
    }

    pub proof fn dup(tracked &self) -> (tracked r: Past)
        ensures
            self.same(r),
    {
        use_type_invariant(self);
        let tracked held = self.held.duplicate();
        let tracked r = Past { names: self.names, log: self.log, now: self.now, moments: self.moments, live: self.live, held };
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
/// among them; and the order is one that leads to the committed state there was, or to the one there would have been after the
/// commit in flight.
pub proof fn lemma_kept(n: Names, p: Seq<Step>, q: Seq<Step>, s: KvMap, t: nat)
    requires
        left_between(n, p, q, s),
        synced(n.before + said(p), t),
    ensures
        exists|j: Seq<Step>, es: Seq<Event>, to: KvMap|
            p.is_prefix_of(j) && j.is_prefix_of(q) && in_flight(es) && leads(n.before + said(j), es, now_at(n, j).map, to) && synced(
                n.before + said(j) + es,
                t,
            ) && #[trigger] crash_consistent(n.before + said(j) + es, n.init, to, s),
{
    let j = choose|j: Seq<Step>|
        p.is_prefix_of(j) && j.is_prefix_of(q) && #[trigger] left_by(n.before + said(j), n.init, now_at(n, j).map, s);
    let h = n.before + said(j);
    let (es, to) = choose|es: Seq<Event>, to: KvMap|
        in_flight(es) && leads(h, es, now_at(n, j).map, to) && #[trigger] crash_consistent(h + es, n.init, to, s);
    lemma_prefix(p, j);
    assert((n.before + said(p)).is_prefix_of(h + es));
    lemma_synced(n.before + said(p), h + es);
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
    /// The books have `h` as the history, `now` as the committed state and `hist` as what each device state recovers to.
    pub open spec fn say(self, n: Names, h: Seq<Event>, now: Now, hist: History<KvMap>) -> bool {
        &&& self.log.id() == n.log
        &&& self.known.id() == n.log
        &&& self.txns.id() == n.txns
        &&& steps_of(self.j, self.log@)
        &&& steps_of(self.j, self.known@)
        &&& sound(n, self.j)
        &&& h == n.before + said(self.j)
        &&& now == now_at(n, self.j)
        &&& hist == n.hist + went(self.j)
    }

    /// The books of a database that is shared now.
    pub proof fn new(init: KvMap, h: Seq<Event>, now: Now, hist: History<KvMap>, faulty: bool, air: Loc) -> (tracked r: (Books, Ghost<Names>))
        ensures
            r.0.say(r.1@, h, now, hist),
            r.0.j.len() == 0,
            r.0.txns@ == Map::<nat, Local>::empty(),
            r.1@.init == init,
            r.1@.before == h,
            r.1@.now == now,
            r.1@.hist == hist,
            r.1@.faulty == faulty,
            r.1@.air == air,
    {
        let tracked (log, sub) = GhostMapAuth::<int, Step>::new(Map::empty());
        let tracked (txns, _t) = GhostMapAuth::<nat, Local>::new(Map::empty());
        let tracked known = sub.persist();
        let n = Names { log: log.id(), txns: txns.id(), air, init, now, before: h, hist, faulty };
        let j = Seq::<Step>::empty();
        assert(h + said(j) =~= h);
        assert(hist + went(j) =~= hist);
        let tracked b = Books { j, log, known, txns };
        (b, Ghost(n))
    }

    /// One more step in the log.
    proof fn step(tracked &mut self, n: Names, h: Seq<Event>, now: Now, hist: History<KvMap>, x: Step)
        requires
            old(self).say(n, h, now, hist),
            x matches Step::Went(r) ==> all_left_by(r, h, n.init, now.map),
        ensures
            final(self).j == old(self).j.push(x),
            final(self).txns == old(self).txns,
            final(self).say(
                n,
                if let Step::Said(e, _) = x {
                    h.push(e)
                } else {
                    h
                },
                if let Step::Said(_, to) = x {
                    to
                } else {
                    now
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
            Step::Said(e, _) => assert(n.before + said(j).push(e) =~= h.push(e)),
            Step::Went(r) => assert(n.hist + went(j).push(r) =~= hist.push(r)),
        }
    }

    /// The history grew by one event, which led to the state `to`.
    pub proof fn say_one(tracked &mut self, n: Names, h: Seq<Event>, now: Now, hist: History<KvMap>, e: Event, to: Now)
        requires
            old(self).say(n, h, now, hist),
        ensures
            final(self).say(n, h.push(e), to, hist),
            final(self).txns == old(self).txns,
            old(self).j.is_prefix_of(final(self).j),
    {
        self.step(n, h, now, hist, Step::Said(e, to));
    }

    /// The device moved on to `new`, before the history grew.
    pub proof fn move_to(tracked &mut self, n: Names, h: Seq<Event>, now: Now, hist: History<KvMap>, new: History<KvMap>)
        requires
            old(self).say(n, h, now, hist),
            hist.len() <= new.len(),
            forall|k: int| 0 <= k < hist.len() ==> #[trigger] new[k] == hist[k],
            forall|k: int| hist.len() <= k < new.len() ==> all_left_by(#[trigger] new[k], h, n.init, now.map),
        ensures
            final(self).say(n, h, now, new),
            final(self).txns == old(self).txns,
            old(self).j.is_prefix_of(final(self).j),
        decreases new.len() - hist.len(),
    {
        if hist.len() == new.len() {
            assert(hist =~= new);
        } else {
            let r = new[hist.len() as int];
            self.step(n, h, now, hist, Step::Went(r));
            self.move_to(n, h, now, hist.push(r), new);
        }
    }

    /// What anyone knows is in the books.
    pub proof fn lemma_knows(tracked &self, tracked p: &Past, n: Names, h: Seq<Event>, now: Now, hist: History<KvMap>)
        requires
            self.say(n, h, now, hist),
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
    pub proof fn past(tracked &self, n: Names, h: Seq<Event>, now: Now, ms: Seq<Media>, live: bool) -> (tracked r: Past)
        requires
            self.say(n, h, now, ms.map_values(|m: Media| recovers_to(m))),
            well_formed(h),
            strictly_serializable(h, n.init, now.map),
            rests(ms.map_values(|m: Media| recovers_to(m)), h, n.init, now.map, live),
        ensures
            r.names() == n,
            r.log() == self.j,
            r.history() == h,
            r.now() == now,
            r.moments() == ms,
            r.live() == live,
    {
        let tracked held = self.known.duplicate();
        let tracked r = Past { names: n, log: self.j, now, moments: ms, live, held };
        r
    }
}

} // verus!
