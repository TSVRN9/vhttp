//! The database for many threads: `Shared` can be copied and sent, and each transaction is a handle, `Txn`, that one thread
//! at a time uses. One lock (`vstd`'s, which is verified) lets one call run at a time, or any number of reads (`Txn::read`), so the history is
//! in the order in which calls took it. A flush may run beside other calls (`Shared::depart`).
//!
//! What a handle answers is a function of the handle: `view()` is the committed state when it began under its own writes, and no
//! other thread's call changes it. What holds across handles and threads is in the `Past`s that calls give: see `past`.
//!
//! Dropping a `Txn` without `commit` or `abort` leaves the transaction open in the database, which then keeps old versions
//! for it. Verus allows no lock in `Drop`; the crate `db-guard` has the wrapper that aborts on drop.
// much of what is imported or bound here is ghost, which a plain build erases
#![allow(unused_imports, unused_variables)]
pub mod copy;

use crate::api::*;
use crate::db::Db;
#[cfg(verus_only)]
use crate::db::{device, flushes, lemma_past};
use crate::past::*;
use db_disk::disk::Disk;
use db_disk::either::Flushes;
use dbpager::vol::Loan;
#[cfg(verus_only)]
use db_txn::batch::val_view;
#[cfg(verus_only)]
use db_txn::db::{born, crash_safe, crash_safe_commit, frame, same_room, seek_event};
use db_txn::heard::*;
#[allow(unused_imports)]
use db_txn::history::*;
#[cfg(verus_only)]
use db_txn::serial::lemma_push;
#[allow(unused_imports)]
use dbspec::bytes::*;
#[allow(unused_imports)]
use dbpager::kv::*;
#[allow(unused_imports)]
use dbspec::seams::*;
#[allow(unused_imports)]
use dbspec::serial::*;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::resource::map::*;
use vstd::rwlock::*;

verus! {

// --- behind the lock ---

pub struct Core<D: Disk> {
    db: Database<D>,
    books: Tracked<Books>,
    /// What is out for a flush, under 0. Who has it out holds the other half.
    air: Tracked<GhostMapAuth<int, Loan<D>>>,
}

/// What `Core::air` says when `l` is lent.
spec fn aloft<D: Disk>(l: Option<Loan<D>>) -> Map<int, Loan<D>> {
    match l {
        Some(l) => Map::empty().insert(0, l),
        None => Map::empty(),
    }
}

/// The committed state of `d`, and the room in it.
pub open spec fn now_of<D: Disk>(d: Db<D>) -> Now {
    Now { map: d.state(), spare: d.spare(), worn: d.worn(), takes: ISet::new(|ws: Seq<Write>| d.takes(ws)) }
}

proof fn lemma_now<D: Disk>(a: Db<D>, b: Db<D>)
    requires
        same_room(&a, &b),
        b.state() == a.state(),
    ensures
        now_of(b) == now_of(a),
{
    assert(now_of(b).takes =~= now_of(a).takes);
}

/// `l` is what there is to know of the open transaction `t`.
spec fn owned<D: Disk>(d: Db<D>, t: nat, l: Local) -> bool {
    &&& d.active(t)
    &&& d.snapshot(t) == l.snap
    &&& calls(d.history(), t) == l.calls
}

/// A commit refused in `b` that said there is no room was right.
proof fn lemma_short<D: Disk>(a: Db<D>, b: Db<D>, t: nat, l: Local, why: Error)
    requires
        a.inv(),
        owned(a, t, l),
        same_room(&a, &b),
        b.state() == a.state(),
        why is Full ==> a.crowded(t),
        why is TooBig ==> !a.has_room(t),
    ensures
        short(why, l.snap, l.calls, now_of(b)),
{
    a.lemma_buffer(t);
    lemma_now(a, b);
    let ws = a.buffer(t);
    assert(is_batch(l.snap, l.calls, ws));
    assert(why is Full ==> now_of(a).crowds(ws));
    assert(why is TooBig ==> !now_of(a).takes.contains(ws));
}

/// The books `b` are right about `d`.
spec fn right<D: Disk>(n: Names, d: Db<D>, b: Books) -> bool {
    &&& d.init() == n.init
    &&& d.faulty() == n.faulty
    &&& b.say(n, d.history(), now_of(d), d.hist())
    &&& forall|t: nat| #[trigger] b.txns@.contains_key(t) ==> owned(d, t, b.txns@[t])
}

/// `close` leaves the lock without a database: every call finds that and is refused.
impl<D: Disk> RwLockPredicate<Core<D>> for Names {
    closed spec fn inv(self, c: Core<D>) -> bool {
        c.db.whole() ==> right(self, c.db.db(), c.books@) && c.air@.id() == self.air && c.air@@ == aloft(c.db.db().lent())
    }
}

/// From `a` to `b` one call ran, which said `es`.
spec fn ran<D: Disk>(a: Db<D>, b: Db<D>, es: Seq<Event>) -> bool {
    &&& but_lent(&a, &b)
    &&& b.history() == a.history() + es
    &&& es.len() <= 2
    &&& es.len() == 0 ==> now_of(b) == now_of(a)
    &&& a.hist().len() <= b.hist().len()
    &&& forall|k: int| 0 <= k < a.hist().len() ==> #[trigger] b.hist()[k] == a.hist()[k]
    &&& forall|k: int| a.hist().len() <= k < b.hist().len() ==> all_left_by(#[trigger] b.hist()[k], a.history(), a.init(), a.state())
}

/// Events of others change nothing for `u`.
proof fn lemma_others(h: Seq<Event>, es: Seq<Event>, u: nat)
    requires
        forall|i: int| 0 <= i < es.len() ==> !of(#[trigger] es[i], u),
    ensures
        status(h + es, u) == status(h, u),
        calls(h + es, u) == calls(h, u),
    decreases es.len(),
{
    if es.len() == 0 {
        assert(h + es =~= h);
    } else {
        lemma_others(h, es.drop_last(), u);
        assert(h + es =~= (h + es.drop_last()).push(es.last()));
        lemma_push(h + es.drop_last(), es.last(), u);
    }
}

proof fn lemma_still_owned<D: Disk>(a: Db<D>, b: Db<D>, es: Seq<Event>, u: nat, l: Local)
    requires
        ran(a, b, es),
        owned(a, u, l),
        forall|i: int| 0 <= i < es.len() ==> !of(#[trigger] es[i], u),
    ensures
        owned(b, u, l),
{
    lemma_others(a.history(), es, u);
    assert(born(a.history(), u));
}

proof fn lemma_quiet<D: Disk>(a: Db<D>, b: Db<D>, es: Seq<Event>)
    requires
        quiet(&a, &b),
        b.history() == a.history() + es,
        es.len() <= 2,
    ensures
        ran(a, b, es),
        now_of(b) == now_of(a),
{
    lemma_now(a, b);
}

proof fn lemma_ran<D: Disk>(a: Db<D>, b: Db<D>, es: Seq<Event>)
    requires
        but_lent(&a, &b),
        crash_safe(&a, &b),
        leads(a.history(), es, a.state(), b.state()),
        b.history() == a.history() + es,
        in_flight(es),
        es.len() == 0 ==> same_room(&a, &b),
    ensures
        ran(a, b, es),
{
    let none = Seq::<Event>::empty();
    if es.len() == 0 {
        lemma_now(a, b);
    }
    assert(a.history() + none =~= a.history());
    assert forall|k: int| a.hist().len() <= k < b.hist().len() implies all_left_by(#[trigger] b.hist()[k], a.history(), a.init(), a.state()) by {
        assert forall|r: Option<KvMap>| #[trigger] b.hist()[k].contains(r) implies r is Some && left_by(a.history(), a.init(), a.state(), r->0) by {
            if crash_consistent(a.history(), a.init(), a.state(), r->0) {
                assert(crash_consistent(a.history() + none, a.init(), a.state(), r->0));
            } else {
                assert(crash_consistent(a.history() + es, a.init(), b.state(), r->0));
            }
        }
    }
}

proof fn lemma_ran_commit<D: Disk>(a: Db<D>, b: Db<D>, t: nat, es: Seq<Event>)
    requires
        frame(&a, &b),
        crash_safe_commit(&a, &b, t),
        leads(a.history(), es, a.state(), b.state()),
        b.state() == a.state() || es[0] == (Event::Commit { t }),
        b.history() == a.history() + es,
        in_flight(es),
        es.len() > 0,
    ensures
        ran(a, b, es),
{
    let none = Seq::<Event>::empty();
    let one = seq![Event::Commit { t }];
    assert(a.history() + none =~= a.history());
    assert(a.history() + one =~= a.history().push(Event::Commit { t }));
    assert(in_flight(one));
    assert forall|k: int| a.hist().len() <= k < b.hist().len() implies all_left_by(#[trigger] b.hist()[k], a.history(), a.init(), a.state()) by {
        assert forall|r: Option<KvMap>| #[trigger] b.hist()[k].contains(r) implies r is Some && left_by(a.history(), a.init(), a.state(), r->0) by {
            if crash_consistent(a.history(), a.init(), a.state(), r->0) {
                assert(crash_consistent(a.history() + none, a.init(), a.state(), r->0));
            } else if crash_consistent(b.history(), b.init(), b.state(), r->0) {
                assert(crash_consistent(a.history() + es, a.init(), b.state(), r->0));
            } else {
                assert(crash_consistent(a.history() + one, a.init(), b.state(), r->0));
            }
        }
    }
}

/// What `commit(t)` adds to the history when it returns `r`.
spec fn ending<D: Disk>(a: Db<D>, b: Db<D>, t: nat, r: Result<(), Error>) -> Seq<Event> {
    match r {
        Ok(_) => seq![Event::Commit { t }, Event::Sync],
        Err(Error::Io) => if b.history() == a.history().push(Event::InDoubt { t }) {
            seq![Event::InDoubt { t }]
        } else {
            seq![Event::Commit { t }]
        },
        Err(_) => seq![Event::Abort { t }],
    }
}

/// So one call ran, and it says why if it refused; `l` is what the handle knows of `t`.
proof fn lemma_said<D: Disk>(a: Db<D>, b: Db<D>, t: nat, r: Result<(), Error>, l: Local)
    requires
        a.inv(),
        owned(a, t, l),
        committed_now(&a, &b, t, r),
        strictly_serializable(a.history(), a.init(), a.state()),
    ensures
        ran(a, b, ending(a, b, t, r)),
        r is Ok ==> {
            let h = a.history().push(Event::Commit { t });
            b.history() == h.push(Event::Sync) && synced(b.history(), t)
        },
        r matches Err(e) ==> !(e is Io) ==> short(e, l.snap, l.calls, now_of(b)),
{
    let es = ending(a, b, t, r);
    assert(a.history() + es =~= b.history());
    let (d, c) = (Event::InDoubt { t }, Event::Commit { t });
    assert(a.history().push(d).last() == d && a.history().push(c).last() == c);
    assert(leads(a.history(), es, a.state(), b.state()));
    assert(in_flight(es));
    lemma_ran_commit(a, b, t, es);
    if r is Ok {
        let h = a.history();
        lemma_push(h, Event::Commit { t }, t);
        lemma_push(h.push(Event::Commit { t }), Event::Sync, t);
    }
    if r is Err && !(r->Err_0 is Io) {
        lemma_short(a, b, t, l, r->Err_0);
    }
}

/// The evidence of all that happened to `d`.
proof fn witness<D: Disk>(tracked bk: &Books, n: Names, d: Db<D>) -> (tracked r: Past)
    requires
        d.inv(),
        right(n, d, *bk),
    ensures
        r.names() == n,
        r.log() == bk.j,
        r.history() == d.history(),
        r.now() == now_of(d),
        r.moments() == device(&d).trace,
        r.live() == !d.dead(),
{
    d.theorem();
    lemma_past(&d);
    if !d.dead() && all_synced(d.history()) {
        d.lemma_none_waits();
        d.lemma_leaves();
    }
    bk.past(n, d.history(), now_of(d), device(&d).trace, !d.dead())
}

/// Books what a call did, but for the handles.
proof fn book<D: Disk>(tracked bk: &mut Books, n: Names, a: Db<D>, b: Db<D>, es: Seq<Event>)
    requires
        right(n, a, *old(bk)),
        ran(a, b, es),
    ensures
        final(bk).say(n, b.history(), now_of(b), b.hist()),
        final(bk).txns == old(bk).txns,
        old(bk).j.is_prefix_of(final(bk).j),
{
    let h = a.history();
    bk.move_to(n, h, now_of(a), a.hist(), b.hist());
    if es.len() == 0 {
        assert(h + es =~= h);
    } else if es.len() == 1 {
        bk.say_one(n, h, now_of(a), b.hist(), es[0], now_of(b));
        assert(h + es =~= h.push(es[0]));
    } else {
        bk.say_one(n, h, now_of(a), b.hist(), es[0], now_of(b));
        bk.say_one(n, h.push(es[0]), now_of(b), b.hist(), es[1], now_of(b));
        assert(h + es =~= h.push(es[0]).push(es[1]));
    }
}

/// A call that is no transaction's.
proof fn booked<D: Disk>(tracked bk: &mut Books, n: Names, a: Db<D>, b: Db<D>, es: Seq<Event>) -> (tracked r: Past)
    requires
        b.inv(),
        right(n, a, *old(bk)),
        ran(a, b, es),
        forall|i: int| 0 <= i < es.len() ==> #[trigger] es[i] is Sync,
    ensures
        right(n, b, *final(bk)),
        old(bk).j.is_prefix_of(final(bk).j),
        r.names() == n,
        r.log() == final(bk).j,
        r.history() == b.history(),
        r.now() == now_of(b),
        r.moments() == device(&b).trace,
        r.live() == !b.dead(),
{
    book(bk, n, a, b, es);
    assert forall|u: nat| #[trigger] bk.txns@.contains_key(u) implies owned(b, u, bk.txns@[u]) by {
        assert(owned(a, u, bk.txns@[u]));
        lemma_still_owned(a, b, es, u, bk.txns@[u]);
    }
    witness(bk, n, b)
}

/// `begin` returned `t`.
proof fn booked_begin<D: Disk>(tracked bk: &mut Books, n: Names, a: Db<D>, b: Db<D>, t: nat) -> (tracked r: (
    GhostPointsTo<nat, Local>,
    Past,
))
    requires
        b.inv(),
        right(n, a, *old(bk)),
        quiet(&a, &b),
        status(a.history(), t) is Unborn,
        b.history() == a.history().push(Event::Begin { t }),
        b.snapshot(t) == a.state(),
        b.active(t),
    ensures
        right(n, b, *final(bk)),
        old(bk).j.is_prefix_of(final(bk).j),
        r.0.id() == n.txns,
        r.0.key() == t,
        r.0.value() == (Local { snap: a.state(), calls: Seq::empty() }),
        r.1.names() == n,
        r.1.log() == final(bk).j,
        r.1.history() == b.history(),
        r.1.now() == now_of(a),
        r.1.moments() == device(&b).trace,
{
    let es = seq![Event::Begin { t }];
    assert(a.history() + es =~= a.history().push(es[0]));
    lemma_quiet(a, b, es);
    book(bk, n, a, b, es);
    if bk.txns@.contains_key(t) {
        assert(owned(a, t, bk.txns@[t]));
    }
    db_txn::serial::lemma_unborn_calls(a.history(), t);
    lemma_push(a.history(), es[0], t);
    let ghost l = Local { snap: a.state(), calls: Seq::empty() };
    let ghost before = bk.txns@;
    let tracked p = bk.txns.insert(t, l);
    assert(p@ == (t, l));
    assert forall|u: nat| #[trigger] bk.txns@.contains_key(u) implies owned(b, u, bk.txns@[u]) by {
        if u != t {
            assert(before.contains_key(u) && bk.txns@[u] == before[u]);
            assert(owned(a, u, before[u]));
            lemma_still_owned(a, b, es, u, before[u]);
        }
    }
    let tracked w = witness(bk, n, b);
    (p, w)
}

/// A read or a write of the handle `p`; `ev` is `None` when it failed.
proof fn booked_call<D: Disk>(
    tracked bk: &mut Books,
    tracked p: &mut GhostPointsTo<nat, Local>,
    n: Names,
    a: Db<D>,
    b: Db<D>,
    ev: Option<TxEv>,
) -> (tracked r: Past)
    requires
        b.inv(),
        right(n, a, *old(bk)),
        old(p).id() == n.txns,
        quiet(&a, &b),
        b.active(old(p).key()),
        b.history() == (match ev {
            Some(ev) => a.history().push(Event::Call { t: old(p).key(), ev }),
            None => a.history(),
        }),
    ensures
        right(n, b, *final(bk)),
        old(bk).j.is_prefix_of(final(bk).j),
        final(p).id() == n.txns,
        final(p).key() == old(p).key(),
        final(p).value() == (Local {
            snap: old(p).value().snap,
            calls: match ev {
                Some(ev) => old(p).value().calls.push(ev),
                None => old(p).value().calls,
            },
        }),
        r.names() == n,
        r.log() == final(bk).j,
        r.history() == b.history(),
{
    let t = p.key();
    let l = p.value();
    p.agree(&bk.txns);
    assert(owned(a, t, l));
    match ev {
        None => {
            assert(a.history() + Seq::<Event>::empty() =~= a.history());
            lemma_quiet(a, b, Seq::empty());
            booked(bk, n, a, b, Seq::empty())
        },
        Some(ev) => {
            let es = seq![Event::Call { t, ev }];
            assert(a.history() + es =~= a.history().push(es[0]));
            lemma_quiet(a, b, es);
            book(bk, n, a, b, es);
            lemma_push(a.history(), es[0], t);
            assert(born(a.history(), t));
            let m = Local { snap: l.snap, calls: l.calls.push(ev) };
            let before = bk.txns@;
            p.update(&mut bk.txns, m);
            assert forall|u: nat| #[trigger] bk.txns@.contains_key(u) implies owned(b, u, bk.txns@[u]) by {
                if u != t {
                    assert(before.contains_key(u) && bk.txns@[u] == before[u]);
                    assert(owned(a, u, before[u]));
                    lemma_still_owned(a, b, es, u, before[u]);
                }
            }
            witness(bk, n, b)
        },
    }
}

/// Books the events `es`, which touched no device and left the committed state alone.
proof fn say_all(tracked bk: &mut Books, n: Names, h: Seq<Event>, now: Now, hist: History<KvMap>, es: Seq<Event>)
    requires
        old(bk).say(n, h, now, hist),
    ensures
        final(bk).say(n, h + es, now, hist),
        final(bk).txns == old(bk).txns,
        old(bk).j.is_prefix_of(final(bk).j),
    decreases es.len(),
{
    if es.len() == 0 {
        assert(h + es =~= h);
    } else {
        say_all(bk, n, h, now, hist, es.drop_last());
        bk.say_one(n, h + es.drop_last(), now, hist, es.last(), now);
        assert(h + es =~= (h + es.drop_last()).push(es.last()));
    }
}

/// The handle `p` told the database of the reads `evs`.
proof fn booked_heard<D: Disk>(
    tracked bk: &mut Books,
    tracked p: &mut GhostPointsTo<nat, Local>,
    n: Names,
    a: Db<D>,
    b: Db<D>,
    evs: Seq<TxEv>,
) -> (tracked r: Past)
    requires
        b.inv(),
        right(n, a, *old(bk)),
        old(p).id() == n.txns,
        quiet(&a, &b),
        b.active(old(p).key()),
        b.history() == a.history() + events(old(p).key(), evs),
        calls(b.history(), old(p).key()) == calls(a.history(), old(p).key()) + evs,
    ensures
        right(n, b, *final(bk)),
        old(bk).j.is_prefix_of(final(bk).j),
        final(p).id() == n.txns,
        final(p).key() == old(p).key(),
        final(p).value() == (Local { snap: old(p).value().snap, calls: old(p).value().calls + evs }),
        r.names() == n,
        r.log() == final(bk).j,
        r.history() == b.history(),
{
    let t = p.key();
    let l = p.value();
    p.agree(&bk.txns);
    assert(owned(a, t, l));
    let es = events(t, evs);
    lemma_now(a, b);
    say_all(bk, n, a.history(), now_of(a), a.hist(), es);
    assert(born(a.history(), t));
    let before = bk.txns@;
    p.update(&mut bk.txns, Local { snap: l.snap, calls: l.calls + evs });
    assert forall|u: nat| #[trigger] bk.txns@.contains_key(u) implies owned(b, u, bk.txns@[u]) by {
        if u != t {
            assert(before.contains_key(u) && bk.txns@[u] == before[u]);
            assert(owned(a, u, before[u]));
            lemma_others(a.history(), es, u);
            assert(born(a.history(), u));
        }
    }
    witness(bk, n, b)
}

/// The transaction of the handle `p` ended.
proof fn booked_end<D: Disk>(
    tracked bk: &mut Books,
    tracked p: GhostPointsTo<nat, Local>,
    n: Names,
    a: Db<D>,
    b: Db<D>,
    es: Seq<Event>,
) -> (tracked r: Past)
    requires
        b.inv(),
        right(n, a, *old(bk)),
        p.id() == n.txns,
        ran(a, b, es),
        forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i] is Sync || of(es[i], p.key())) && !(es[i] is Call),
    ensures
        right(n, b, *final(bk)),
        old(bk).j.is_prefix_of(final(bk).j),
        r.names() == n,
        r.log() == final(bk).j,
        r.history() == b.history(),
        r.live() == !b.dead(),
        r.now() == now_of(b),
        calls(r.history(), p.key()) == p.value().calls,
{
    let t = p.key();
    let l = p.value();
    p.agree(&bk.txns);
    assert(owned(a, t, l));
    lemma_calls(a.history(), es, t);
    book(bk, n, a, b, es);
    let before = bk.txns@;
    bk.txns.delete_points_to(p);
    assert forall|u: nat| #[trigger] bk.txns@.contains_key(u) implies owned(b, u, bk.txns@[u]) by {
        assert(u != t && before.contains_key(u) && bk.txns@[u] == before[u]);
        assert(owned(a, u, before[u]));
        lemma_still_owned(a, b, es, u, before[u]);
    }
    witness(bk, n, b)
}

proof fn lemma_calls(h: Seq<Event>, es: Seq<Event>, t: nat)
    requires
        forall|i: int| 0 <= i < es.len() ==> !(#[trigger] es[i] is Call),
    ensures
        calls(h + es, t) == calls(h, t),
    decreases es.len(),
{
    if es.len() == 0 {
        assert(h + es =~= h);
    } else {
        lemma_calls(h, es.drop_last(), t);
        assert(h + es =~= (h + es.drop_last()).push(es.last()));
        lemma_push(h + es.drop_last(), es.last(), t);
    }
}

// --- the outside ---

/// A database that any number of threads use. A clone is the same database.
pub struct Shared<D: Disk> {
    lock: Arc<RwLock<Core<D>, Names>>,
    start: Tracked<Past>,
    flushes: Flushes,
}

impl<D: Disk> Clone for Shared<D> {
    fn clone(&self) -> (r: Self)
        ensures
            r.names() == self.names(),
            r.flushes() == self.flushes(),
            self.start().same(r.start()),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked start = self.start.borrow().dup();
        Shared { lock: Arc::clone(&self.lock), start: Tracked(start), flushes: self.flushes }
    }
}

impl<D: Disk> Shared<D> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.start@.names() == self.lock.pred()
    }

    /// Which database this is.
    pub closed spec fn names(&self) -> Names {
        self.lock.pred()
    }

    /// What had happened when it was shared.
    pub closed spec fn start(&self) -> Past {
        self.start@
    }

    /// How often a commit flushes: what the database was created with.
    pub closed spec fn flushes(&self) -> Flushes {
        self.flushes
    }

    /// Shares `db`. Transactions open in it can no longer be reached.
    pub fn new(db: Database<D>) -> (r: Result<Self, Error>)
        ensures
            db.closed() ==> r is Err && r->Err_0 is Closed,
            !db.closed() && db.db().lent() is None ==> r is Ok,
            r matches Ok(s) ==> {
                &&& s.names().init == db.db().init()
                &&& s.names().faulty == db.db().faulty()
                &&& s.flushes() == flushes(&db.db())
                &&& s.start().names() == s.names()
                &&& s.start().log() == Seq::<Step>::empty()
                &&& s.start().history() == db.db().history()
                &&& s.start().now() == now_of(db.db())
                &&& s.start().moments() == device(&db.db()).trace
            },
    {
        if db.is_closed() {
            return Err(Error::Closed);
        }
        if db.is_lent() {
            return Err(Error::Busy);
        }
        let flushes = match db.flushes() {
            Some(k) => k,
            None => return Err(Error::Closed),
        };
        let ghost d = db.db();
        let tracked bk;
        let tracked p;
        let tracked air;
        let ghost n: Names;
        proof {
            db.theorem();
            let tracked (g, _e) = GhostMapAuth::<int, Loan<D>>::new(Map::empty());
            air = g;
            let tracked (b, m) = Books::new(d.init(), d.history(), now_of(d), d.hist(), d.faulty(), air.id());
            n = m@;
            p = witness(&b, n, d);
            bk = b;
            assert(p.log() =~= Seq::<Step>::empty());
        }
        let lock = RwLock::new(Core { db, books: Tracked(bk), air: Tracked(air) }, Ghost(n));
        Ok(Shared { lock: Arc::new(lock), start: Tracked(p), flushes })
    }

    /// One step of a scrub (`Database::check`), beside whoever reads. `Busy` while a flush is out.
    pub fn check(&self, from: u64, n: u64) -> (r: Result<Scrub, Error>)
        ensures
            r matches Err(e) ==> e is Closed || e is Busy,
            r matches Ok(s) ==> (s.bad@.len() > 0 ==> self.names().faulty),
    {
        let h = self.lock.acquire_read();
        let r = h.borrow().db.check(from, n);
        h.release_read();
        r
    }

    /// Keeps about `pages` pages of 4 KiB in memory from now on, instead of the 8 MiB there are at the start. It changes no answer, only the time they take.
    pub fn set_cache(&self, pages: usize) {
        let h = self.lock.acquire_read();
        h.borrow().db.set_cache(pages);
        h.release_read();
    }

    /// Whether the device failed. It stays so.
    pub fn is_closed(&self) -> bool {
        let (c, h) = self.lock.acquire_write();
        let r = c.db.is_closed();
        h.release_write(c);
        r
    }

    /// Evidence of all that happened up to now; if `p` is of this database, it follows `p`. `None` after `close`.
    pub fn past_after(&self, p: &Tracked<Past>) -> (r: Option<Tracked<Past>>)
        ensures
            r matches Some(q) ==> q@.names() == self.names() && (p@.names() == self.names() ==> q@.follows(p@)),
    {
        let (c, h) = self.lock.acquire_write();
        if !c.db.is_whole() {
            h.release_write(c);
            return None;
        }
        let ghost n = self.names();
        let tracked w;
        proof {
            c.db.theorem();
            w = witness(c.books.borrow(), n, c.db.db());
            if p@.names() == n {
                c.books.borrow().lemma_knows(p.borrow(), n, c.db.db().history(), now_of(c.db.db()), c.db.db().hist());
            }
        }
        h.release_write(c);
        Some(Tracked(w))
    }

    /// Takes the database back, for one caller only, and not while a flush is out (`None`, and it stays open): from here on every call of a clone or a handle is refused as `Closed`.
    /// Without it the database is never dropped, nor its files closed, as `vstd`'s lock does not drop what it holds.
    ///
    /// The `Past` says what the database itself says, of the device too (`moments`), so every other `Past` does as well, up to
    /// where it ends (`Past::lemma_one`).
    pub fn close(&self) -> (r: Option<(Database<D>, Tracked<Past>)>)
        ensures
            r matches Some((d, p)) ==> {
                &&& d.whole()
                &&& d.db().lent() is None
                &&& p@.names() == self.names()
                &&& p@.init() == d.db().init()
                &&& p@.history() == d.db().history()
                &&& p@.now() == now_of(d.db())
                &&& p@.moments() == device(&d.db()).trace
            },
    {
        let (mut c, h) = self.lock.acquire_write();
        if c.db.is_whole() && c.db.is_lent() {
            h.release_write(c);
            return None;
        }
        let r = match c.db.take() {
            Some(d) => {
                let tracked w;
                proof {
                    w = witness(c.books.borrow(), self.names(), *d);
                }
                Some((Database::of(d), Tracked(w)))
            },
            None => None,
        };
        h.release_write(c);
        r
    }

    /// Opens a transaction on the committed contents. `Full`: 2^64 transactions were opened.
    pub fn begin(&self) -> (r: Result<Txn<D>, Failed>)
        ensures
            r matches Ok(x) ==> x.fresh(self.names()) && x.flushes() == self.flushes() && x.past().follows(self.start()),
            r matches Err(f) ==> f.why is Closed && f.past is None || f.why is Full && (f.past matches Some(q) && all_used(q@, self.names())),
    {
        proof {
            use_type_invariant(self);
        }
        self.begin_after(&self.start)
    }

    /// `begin`, for a caller that holds `p`: the transaction then begins after everything in `p`, so it sees every commit
    /// there (`past::lemma_begun_after`).
    pub fn begin_after(&self, p: &Tracked<Past>) -> (r: Result<Txn<D>, Failed>)
        ensures
            r matches Ok(x) ==> x.fresh(self.names()) && x.flushes() == self.flushes() && (p@.names() == self.names() ==> x.past().follows(p@)),
            r matches Err(f) ==> f.why is Closed && f.past is None || f.why is Full && (f.past matches Some(q) && all_used(q@, self.names())),
    {
        let (mut c, h) = self.lock.acquire_write();
        if !c.db.is_whole() {
            h.release_write(c);
            return Err(Failed { why: Error::Closed, past: None });
        }
        let ghost n = self.names();
        let ghost a = c.db.db();
        proof {
            if p@.names() == n {
                c.books.borrow().lemma_knows(p.borrow(), n, a.history(), now_of(a), a.hist());
            }
        }
        match c.db.begin() {
            Ok(t) => {
                let tracked tok;
                let tracked w;
                proof {
                    c.db.theorem();
                    let tracked (x, y) = booked_begin(c.books.borrow_mut(), n, a, c.db.db(), t as nat);
                    tok = x;
                    w = y;
                    lemma_push(a.history(), Event::Begin { t: t as nat }, t as nat);
                    db_txn::serial::lemma_unborn_calls(a.history(), t as nat);
                }
                h.release_write(c);
                Ok(Txn { open: Some(Open { db: self.clone(), t, tok: Tracked(tok), past: Tracked(w), heard: Heard::new() }) })
            },
            Err(e) => {
                if let Error::Closed = e {
                    h.release_write(c);
                    return Err(Failed { why: e, past: None });
                }
                let tracked w;
                proof {
                    c.db.theorem();
                    assert(a.history() + Seq::<Event>::empty() =~= a.history());
                    lemma_quiet(a, c.db.db(), Seq::empty());
                    w = booked(c.books.borrow_mut(), n, a, c.db.db(), Seq::empty());
                }
                h.release_write(c);
                Err(Failed { why: e, past: Some(Tracked(w)) })
            },
        }
    }

    /// Returns `Ok` when every commit so far will survive any crash: `r@.history()` ends in `Sync`, so every transaction
    /// committed in it is `synced`.
    pub fn sync(&self) -> (r: Result<Tracked<Past>, Error>)
        ensures
            r matches Ok(q) ==> {
                &&& q@.names() == self.names()
                &&& q@.history().len() > 0
                &&& q@.history().last() is Sync
                &&& q@.live()
            },
            r matches Err(e) ==> e is Closed || e is Busy || e is Io && self.names().faulty,
    {
        let (c, h) = self.lock.acquire_write();
        if !c.db.is_whole() {
            h.release_write(c);
            return Err(Error::Closed);
        }
        if c.db.is_lent() {
            h.release_write(c);
            return Err(Error::Busy);
        }
        self.sync_in(c, h)
    }

    /// `sync`, with the lock.
    fn sync_in(&self, c: Core<D>, h: WriteHandle<'_, Core<D>, Names>) -> (r: Result<Tracked<Past>, Error>)
        requires
            c.db.whole(),
            c.db.db().lent() is None,
            h.rwlock().pred() == self.names(),
            self.names().inv(c),
        ensures
            r matches Ok(q) ==> {
                &&& q@.names() == self.names()
                &&& q@.history().len() > 0
                &&& q@.history().last() is Sync
                &&& q@.live()
            },
            r matches Err(e) ==> e is Closed || e is Io && self.names().faulty,
    {
        let mut c = c;
        let ghost n = self.names();
        let ghost a = c.db.db();
        let r = c.db.sync();
        let tracked w;
        proof {
            c.db.theorem();
            let b = c.db.db();
            if r is Ok {
                let es = seq![Event::Sync];
                assert(a.history() + es =~= a.history().push(Event::Sync));
                lemma_ran(a, b, es);
                w = booked(c.books.borrow_mut(), n, a, b, es);
            } else if r->Err_0 is Io {
                assert(a.history() + Seq::<Event>::empty() =~= a.history());
                lemma_ran(a, b, Seq::empty());
                w = booked(c.books.borrow_mut(), n, a, b, Seq::empty());
            } else {
                w = witness(c.books.borrow(), n, b);
            }
        }
        h.release_write(c);
        match r {
            Ok(()) => Ok(Tracked(w)),
            Err(e) => Err(e),
        }
    }
}

/// What `Shared::depart` answers.
pub enum Departed<D: Disk> {
    /// Nothing waited for the drive.
    Done(Tracked<Past>),
    /// To be flushed, and then landed.
    Out(Flight<D>),
}

impl<D: Disk> Shared<D> {
    /// `sync` in three parts, and the lock is free during the one that takes long: this takes the device out of the database, `Flight::flush` runs
    /// the flush, `Flight::land` gives the device back. Meanwhile transactions begin, abort and write, and `read`, `read_scan` and `read_seek` answer what is
    /// in memory. The rest is refused as `Busy`: reads of other pages, `get`, `scan` and `seek`, and every commit and `sync`. `Busy` is also the answer while another flight is out.
    /// A flight that is dropped and not landed leaves the database so for ever.
    pub fn depart(&self) -> (r: Result<Departed<D>, Error>)
        ensures
            r matches Ok(Departed::Out(f)) ==> f.names() == self.names(),
            r matches Ok(Departed::Done(q)) ==> {
                &&& q@.names() == self.names()
                &&& q@.history().len() > 0
                &&& q@.history().last() is Sync
                &&& q@.live()
            },
            r matches Err(e) ==> e is Closed || e is Busy || e is Io && self.names().faulty,
    {
        let (mut c, h) = self.lock.acquire_write();
        if c.db.is_closed() {
            h.release_write(c);
            return Err(Error::Closed);
        }
        if c.db.is_lent() {
            h.release_write(c);
            return Err(Error::Busy);
        }
        let ghost a = c.db.db();
        let l = c.db.lend();
        proof {
            let b = c.db.db();
            lemma_now(a, b);
            assert forall|t: nat| #[trigger] c.books@.txns@.contains_key(t) implies owned(b, t, c.books@.txns@[t]) by {
                assert(owned(a, t, c.books@.txns@[t]));
            }
        }
        match l {
            Some(loan) => {
                let tracked tok;
                proof {
                    tok = c.air.borrow_mut().insert(0, loan);
                }
                h.release_write(c);
                Ok(Departed::Out(Flight { db: self.clone(), loan, from: Ghost(loan), tok: Tracked(tok), done: None }))
            },
            None => match self.sync_in(c, h) {
                Ok(p) => Ok(Departed::Done(p)),
                Err(e) => Err(e),
            },
        }
    }
}

/// The device, out of its database for a flush.
pub struct Flight<D: Disk> {
    db: Shared<D>,
    loan: Loan<D>,
    from: Ghost<Loan<D>>,
    tok: Tracked<GhostPointsTo<int, Loan<D>>>,
    /// How the flush went.
    done: Option<Result<(), DbError>>,
}

impl<D: Disk> Flight<D> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.tok@.id() == self.db.names().air
        &&& self.tok@.key() == 0
        &&& self.tok@.value() == self.from@
        &&& match self.done {
            None => self.loan == self.from@ && self.loan.inv(),
            Some(r) => self.from@.flushed(&self.loan, r is Ok) && (r matches Err(e) ==> e is Io),
        }
    }

    /// The database it is of.
    pub closed spec fn names(&self) -> Names {
        self.db.names()
    }

    /// Writes and flushes, without any lock. What came of it, `land` says: no `Past` knows of what is written here before.
    pub fn flush(self) -> (r: Self)
        ensures
            r.names() == self.names(),
    {
        proof {
            use_type_invariant(&self);
        }
        if self.done.is_some() {
            return self;
        }
        let mut loan = self.loan;
        let r = loan.flush();
        Flight { db: self.db, loan, from: self.from, tok: self.tok, done: Some(r) }
    }

    /// The device is back in its database. `Ok`: every commit so far will survive any crash, as after `Shared::sync`.
    pub fn land(self) -> (r: Result<Tracked<Past>, Error>)
        ensures
            r matches Ok(q) ==> {
                &&& q@.names() == self.names()
                &&& q@.history().len() > 0
                &&& q@.history().last() is Sync
                &&& q@.live()
            },
            r matches Err(e) ==> e is Closed || e is Io && self.names().faulty,
    {
        let me = self.flush();
        proof {
            use_type_invariant(&me);
        }
        let db = me.db;
        let loan = me.loan;
        let from = me.from;
        let tok = me.tok;
        let done = match me.done {
            Some(r) => r,
            None => return Err(Error::Closed),
        };
        let (mut c, h) = db.lock.acquire_write();
        if !c.db.is_whole() {
            h.release_write(c);
            return Err(Error::Closed);
        }
        let ghost n = db.names();
        let ghost a = c.db.db();
        proof {
            tok.borrow().agree(c.air.borrow());
            assert(aloft(a.lent())[0] == from@);
        }
        let ok = done.is_ok();
        c.db.land(loan, done, from);
        let tracked w;
        proof {
            let tracked mut air = c.air.borrow_mut();
            air.delete_points_to(tok.get());
            assert(c.air@@ =~= Map::empty());
            c.db.theorem();
            let b = c.db.db();
            let es = if ok { seq![Event::Sync] } else { Seq::empty() };
            assert(b.history() =~= a.history() + es);
            lemma_ran(a, b, es);
            w = booked(c.books.borrow_mut(), n, a, b, es);
        }
        h.release_write(c);
        if ok {
            Ok(Tracked(w))
        } else {
            Err(Error::Io)
        }
    }
}

/// What a `Txn` holds while it is open.
struct Open<D: Disk> {
    db: Shared<D>,
    t: u64,
    tok: Tracked<GhostPointsTo<nat, Local>>,
    past: Tracked<Past>,
    /// The reads made under a shared lock, which the database does not know of yet.
    heard: Heard,
}

impl<D: Disk> Open<D> {
    spec fn ok(&self) -> bool {
        &&& self.tok@.id() == self.db.names().txns
        &&& self.tok@.key() == self.t
        &&& self.past@.names() == self.db.names()
        &&& calls(self.past@.history(), self.t as nat) == self.tok@.value().calls
        &&& status(self.past@.history(), self.t as nat) is Active
        &&& self.heard.of(self.tok@.value().snap, self.tok@.value().calls)
    }

    /// Reads change nothing in what it sees.
    proof fn lemma_view(&self)
        requires
            self.ok(),
        ensures
            after(self.tok@.value().snap, self.tok@.value().calls + self.heard@) == after(self.tok@.value().snap, self.tok@.value().calls),
    {
        let l = self.tok@.value();
        self.heard.lemma_of(l.snap, l.calls);
        lemma_after_reads(l.snap, l.calls, self.heard@);
    }
}

/// Takes the lock for the transaction `t` of `tok`, and tells the database of the reads it does not know of, unless it is closed. The database
/// is out of the lock until `release_write`.
fn enter<'a, D: Disk>(
    db: &'a Shared<D>,
    t: u64,
    tok: &mut Tracked<GhostPointsTo<nat, Local>>,
    past: &mut Tracked<Past>,
    heard: &mut Heard,
) -> (r: (Core<D>, WriteHandle<'a, Core<D>, Names>))
    requires
        old(tok)@.id() == db.names().txns,
        old(tok)@.key() == t,
        old(past)@.names() == db.names(),
        calls(old(past)@.history(), t as nat) == old(tok)@.value().calls,
        status(old(past)@.history(), t as nat) is Active,
        old(heard).of(old(tok)@.value().snap, old(tok)@.value().calls),
    ensures
        r.0.db.whole() ==> {
            &&& right(db.names(), r.0.db.db(), r.0.books@)
            &&& owned(r.0.db.db(), t as nat, final(tok)@.value())
            &&& final(past)@.log().is_prefix_of(r.0.books@.j)
        },
        db.names().inv(r.0),
        r.1.rwlock().pred() == db.names(),
        r.0.db.closed() ==> *final(tok) == *old(tok) && *final(past) == *old(past) && *final(heard) == *old(heard),
        !r.0.db.closed() ==> {
            &&& final(heard)@.len() == 0
            &&& forall|s: KvMap, d: Seq<TxEv>| #[trigger] final(heard).of(s, d)
            &&& final(past)@.follows(old(past)@)
        },
        final(tok)@.id() == db.names().txns,
        final(tok)@.key() == t,
        final(tok)@.value().snap == old(tok)@.value().snap,
        final(tok)@.value().calls + final(heard)@ == old(tok)@.value().calls + old(heard)@,
        final(past)@.names() == db.names(),
        calls(final(past)@.history(), t as nat) == final(tok)@.value().calls,
        status(final(past)@.history(), t as nat) is Active,
        final(heard).of(final(tok)@.value().snap, final(tok)@.value().calls),
{
    let (mut c, h) = db.lock.acquire_write();
    proof {
        if c.db.whole() {
            let ghost d = c.db.db();
            tok.borrow().agree(&c.books.borrow().txns);
            c.books.borrow().lemma_knows(past.borrow(), db.names(), d.history(), now_of(d), d.hist());
        }
    }
    if c.db.is_closed() || heard.is_empty() {
        proof {
            if heard@.len() == 0 {
                heard.lemma_none(tok@.value().snap, tok@.value().calls);
            }
        }
        return (c, h);
    }
    let mut hs = Heard::new();
    core::mem::swap(heard, &mut hs);
    let ghost evs = hs@;
    let ghost a = c.db.db();
    let ghost p0 = past@;
    c.db.tell(t, hs);
    let tracked w;
    proof {
        c.db.theorem();
        w = booked_heard(c.books.borrow_mut(), tok.borrow_mut(), db.names(), a, c.db.db(), evs);
        tok.borrow().agree(&c.books.borrow().txns);
        assert(tok@.value().calls + heard@ =~= old(tok)@.value().calls + evs);
    }
    *past = Tracked(w);
    (c, h)
}

/// An open transaction. Only this handle can read, write or end it.
pub struct Txn<D: Disk> {
    /// `None`: a call panicked.
    open: Option<Open<D>>,
}

/// Evidence that there is no number left for one more transaction of the database `n`.
pub open spec fn all_used(p: Past, n: Names) -> bool {
    p.names() == n && forall|t: nat| t < u64::MAX ==> #[trigger] born(p.history(), t)
}

/// Why a commit or a BEGIN did not happen.
pub struct Failed {
    pub why: Error,
    /// Evidence of how the transaction ended, or why it could not begin; `None` when `why` is `Closed`.
    pub past: Option<Tracked<Past>>,
}

impl<D: Disk> Txn<D> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.open matches Some(o) ==> o.ok()
    }

    /// No call has panicked; every call that returns keeps it so.
    pub closed spec fn whole(&self) -> bool {
        self.open is Some
    }

    /// The database it is a transaction of.
    pub closed spec fn names(&self) -> Names {
        self.open->0.db.names()
    }

    /// How often a commit of that database flushes.
    pub closed spec fn flushes(&self) -> Flushes {
        self.open->0.db.flushes()
    }

    /// Its number in the history.
    pub closed spec fn id(&self) -> nat {
        self.open->0.t as nat
    }

    /// The committed state when it began.
    pub closed spec fn snap(&self) -> KvMap {
        self.open->0.tok@.value().snap
    }

    /// What it asked and was answered.
    pub closed spec fn calls(&self) -> Seq<TxEv> {
        self.open->0.tok@.value().calls + self.open->0.heard@
    }

    /// Its `Past` has all its calls: no `read` since the last other call.
    pub closed spec fn told(&self) -> bool {
        self.open->0.heard@.len() == 0
    }

    /// What it knows to have happened, its own calls included.
    pub closed spec fn past(&self) -> Past {
        self.open->0.past@
    }

    /// What it sees: the snapshot under its own writes.
    pub open spec fn view(&self) -> KvMap {
        after(self.snap(), self.calls())
    }

    /// Just begun, on the database `n`.
    pub open spec fn fresh(&self, n: Names) -> bool {
        &&& self.whole()
        &&& self.told()
        &&& self.names() == n
        &&& self.calls() == Seq::<TxEv>::empty()
        &&& self.view() == self.snap()
        &&& self.snap() == self.past().state()
        &&& self.past().names() == n
        &&& self.past().history().len() > 0
        &&& self.past().history().last() == (Event::Begin { t: self.id() })
    }

    /// `b` is `self` later, still open, having made the call `ev`; or a failed one.
    pub open spec fn went_on(&self, b: Self, ev: Option<TxEv>) -> bool {
        &&& b.whole()
        &&& b.names() == self.names()
        &&& b.id() == self.id()
        &&& b.snap() == self.snap()
        &&& b.past().follows(self.past())
        &&& b.calls() == (match ev {
            Some(ev) => self.calls().push(ev),
            None => self.calls(),
        })
        &&& ev matches Some(ev) ==> b.told() && b.past().history().last() == (Event::Call { t: self.id(), ev })
    }

    /// The same, but the call stays with the handle: `b.past()` does not have it before the next call that is no `read`.
    pub open spec fn read_on(&self, b: Self, ev: Option<TxEv>) -> bool {
        &&& b.whole()
        &&& b.names() == self.names()
        &&& b.id() == self.id()
        &&& b.snap() == self.snap()
        &&& b.past() == self.past()
        &&& b.view() == self.view()
        &&& b.calls() == (match ev {
            Some(ev) => self.calls().push(ev),
            None => self.calls(),
        })
    }

    /// `p` was known when `self` ended, and has all its calls.
    pub open spec fn ended(&self, p: Past) -> bool {
        &&& p.follows(self.past())
        &&& p.history().len() > 0
        &&& calls(p.history(), self.id()) == self.calls()
    }

    /// What the last event is when a commit failed for the reason `why`. `Io`: it may be found done when the database is
    /// opened again. `Busy`: a flush was out; the history does not show one, so this is what the code does and no evidence of it.
    pub open spec fn failed(&self, why: Error, p: Past) -> bool {
        let h = p.history();
        &&& self.ended(p)
        &&& !(why is Io) ==> short(why, self.snap(), self.calls(), p.now())
        &&& match why {
            Error::Io => self.names().faulty && (h.last() == (Event::InDoubt { t: self.id() }) || h.last() == (Event::Commit {
                t: self.id(),
            })),
            Error::Conflict => h.last() == (Event::Abort { t: self.id() }) && overtaken(h.drop_last(), self.id()),
            Error::Full | Error::TooBig | Error::Busy => h.last() == (Event::Abort { t: self.id() }),
            _ => self.names().faulty && h.last() == (Event::Abort { t: self.id() }),
        }
    }

    /// The handle and the history agree.
    pub proof fn lemma_agree(tracked &self)
        requires
            self.whole(),
        ensures
            self.past().names() == self.names(),
            self.told() ==> calls(self.past().history(), self.id()) == self.calls(),
            calls(self.past().history(), self.id()).is_prefix_of(self.calls()),
            status(self.past().history(), self.id()) is Active,
    {
        use_type_invariant(self);
    }

    fn of(o: Open<D>) -> (r: Self)
        requires
            o.ok(),
        ensures
            r.open == Some(o),
    {
        Txn { open: Some(o) }
    }

    /// Takes what is inside out; `of` puts it back.
    fn take(&mut self) -> (r: Option<Open<D>>)
        ensures
            r == old(self).open,
            r matches Some(o) ==> o.ok(),
            final(self).open is None,
    {
        let mut out = Txn { open: None };
        core::mem::swap(self, &mut out);
        proof {
            use_type_invariant(&out);
        }
        out.open
    }

    /// Reads `k`. After an error that is not `Closed` the transaction goes on.
    pub fn get(&mut self, k: &[u8]) -> (r: Result<Option<Vec<u8>>, Error>)
        ensures
            !old(self).whole() ==> r is Err && r->Err_0 is Closed && !final(self).whole(),
            old(self).whole() ==> match r {
                Ok(o) => {
                    &&& val_view(o) == lookup(old(self).view(), k@)
                    &&& old(self).went_on(*final(self), Some(TxEv::Get(k@, val_view(o))))
                },
                Err(e) => (e is Closed || e is Busy || (e is Read || e is Corrupt) && old(self).names().faulty) && old(self).went_on(*final(self), None),
            },
    {
        let mut o = match self.take() {
            Some(o) => o,
            None => return Err(Error::Closed),
        };
        let (mut c, h) = enter(&o.db, o.t, &mut o.tok, &mut o.past, &mut o.heard);
        if !c.db.is_whole() {
            h.release_write(c);
            *self = Self::of(o);
            return Err(Error::Closed);
        }
        let ghost a = c.db.db();
        let ghost n = o.db.names();
        let r = c.db.get(o.t, k);
        let tracked w;
        proof {
            c.db.theorem();
            let ev = if r is Ok {
                Some(TxEv::Get(k@, val_view(r->Ok_0)))
            } else {
                None
            };
            w = booked_call(c.books.borrow_mut(), o.tok.borrow_mut(), n, a, c.db.db(), ev);
        }
        h.release_write(c);
        o.past = Tracked(w);
        proof {
            lemma_push(a.history(), w.history().last(), o.t as nat);
        }
        *self = Self::of(o);
        r
    }

    /// The entries of `[lo, hi)`, in key order; no upper bound when `hi` is `None`.
    pub fn scan(&mut self, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, Error>)
        ensures
            !old(self).whole() ==> r is Err && r->Err_0 is Closed && !final(self).whole(),
            old(self).whole() ==> match r {
                Ok(s) => {
                    &&& is_scan(pairs_view(s@), old(self).view(), lo@, opt_view(hi))
                    &&& old(self).went_on(*final(self), Some(TxEv::Scan(lo@, opt_view(hi), pairs_view(s@))))
                },
                Err(e) => (e is Closed || e is Busy || (e is Read || e is Corrupt) && old(self).names().faulty) && old(self).went_on(*final(self), None),
            },
    {
        let mut o = match self.take() {
            Some(o) => o,
            None => return Err(Error::Closed),
        };
        let (mut c, h) = enter(&o.db, o.t, &mut o.tok, &mut o.past, &mut o.heard);
        if !c.db.is_whole() {
            h.release_write(c);
            *self = Self::of(o);
            return Err(Error::Closed);
        }
        let ghost a = c.db.db();
        let ghost n = o.db.names();
        let r = c.db.scan(o.t, lo, hi);
        let tracked w;
        proof {
            c.db.theorem();
            let ev = if r is Ok {
                Some(TxEv::Scan(lo@, opt_view(hi), pairs_view(r->Ok_0@)))
            } else {
                None
            };
            w = booked_call(c.books.borrow_mut(), o.tok.borrow_mut(), n, a, c.db.db(), ev);
        }
        h.release_write(c);
        o.past = Tracked(w);
        proof {
            lemma_push(a.history(), w.history().last(), o.t as nat);
        }
        *self = Self::of(o);
        r
    }

    /// The first entry at or after `from`.
    pub fn seek(&mut self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, Error>)
        ensures
            !old(self).whole() ==> r is Err && r->Err_0 is Closed && !final(self).whole(),
            old(self).whole() ==> match r {
                Ok(o) => {
                    &&& is_seek(pair_view(o), old(self).view(), from@)
                    &&& old(self).went_on(*final(self), Some(seek_event(from@, pair_view(o))))
                },
                Err(e) => (e is Closed || e is Busy || (e is Read || e is Corrupt) && old(self).names().faulty) && old(self).went_on(*final(self), None),
            },
    {
        let mut o = match self.take() {
            Some(o) => o,
            None => return Err(Error::Closed),
        };
        let (mut c, h) = enter(&o.db, o.t, &mut o.tok, &mut o.past, &mut o.heard);
        if !c.db.is_whole() {
            h.release_write(c);
            *self = Self::of(o);
            return Err(Error::Closed);
        }
        let ghost a = c.db.db();
        let ghost n = o.db.names();
        let r = c.db.seek(o.t, from);
        let tracked w;
        proof {
            c.db.theorem();
            let ev = if r is Ok {
                Some(seek_event(from@, pair_view(r->Ok_0)))
            } else {
                None
            };
            w = booked_call(c.books.borrow_mut(), o.tok.borrow_mut(), n, a, c.db.db(), ev);
        }
        h.release_write(c);
        o.past = Tracked(w);
        proof {
            lemma_push(a.history(), w.history().last(), o.t as nat);
        }
        *self = Self::of(o);
        r
    }

    /// `get` beside other threads: it takes the lock only for reading, so any number of reads run at once, and nobody else learns of it before
    /// this handle writes, ends or calls `tell`. The answer is the same.
    pub fn read(&mut self, k: &[u8]) -> (r: Result<Option<Vec<u8>>, Error>)
        ensures
            !old(self).whole() ==> r is Err && r->Err_0 is Closed && !final(self).whole(),
            old(self).whole() ==> match r {
                Ok(o) => {
                    &&& val_view(o) == lookup(old(self).view(), k@)
                    &&& old(self).read_on(*final(self), Some(TxEv::Get(k@, val_view(o))))
                },
                Err(e) => (e is Closed || e is Busy || (e is Read || e is Corrupt) && old(self).names().faulty) && old(self).read_on(*final(self), None),
            },
    {
        let mut o = match self.take() {
            Some(o) => o,
            None => return Err(Error::Closed),
        };
        let h = o.db.lock.acquire_read();
        let c = h.borrow();
        let ghost hs = o.heard@;
        proof {
            if c.db.whole() {
                o.tok.borrow().agree(&c.books.borrow().txns);
            }
        }
        let r = c.db.look(o.t, k, &mut o.heard);
        h.release_read();
        proof {
            old(self).open->0.lemma_view();
            o.lemma_view();
            if r is Ok {
                assert(o.tok@.value().calls + o.heard@ =~= (o.tok@.value().calls + hs).push(o.heard@.last()));
            }
        }
        *self = Self::of(o);
        r
    }

    /// `scan`, in the same way.
    pub fn read_scan(&mut self, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, Error>)
        ensures
            !old(self).whole() ==> r is Err && r->Err_0 is Closed && !final(self).whole(),
            old(self).whole() ==> match r {
                Ok(s) => {
                    &&& is_scan(pairs_view(s@), old(self).view(), lo@, opt_view(hi))
                    &&& old(self).read_on(*final(self), Some(TxEv::Scan(lo@, opt_view(hi), pairs_view(s@))))
                },
                Err(e) => (e is Closed || e is Busy || (e is Read || e is Corrupt) && old(self).names().faulty) && old(self).read_on(*final(self), None),
            },
    {
        let mut o = match self.take() {
            Some(o) => o,
            None => return Err(Error::Closed),
        };
        let h = o.db.lock.acquire_read();
        let c = h.borrow();
        let ghost hs = o.heard@;
        proof {
            if c.db.whole() {
                o.tok.borrow().agree(&c.books.borrow().txns);
            }
        }
        let r = c.db.look_scan(o.t, lo, hi, &mut o.heard);
        h.release_read();
        proof {
            old(self).open->0.lemma_view();
            o.lemma_view();
            if r is Ok {
                assert(o.tok@.value().calls + o.heard@ =~= (o.tok@.value().calls + hs).push(o.heard@.last()));
            }
        }
        *self = Self::of(o);
        r
    }

    /// The entries from `from` on, some of them, `most` at most and at least one if there is one, and where to read on; none after a long value. In the
    /// same way as `read`.
    pub fn read_chunk(&mut self, from: &[u8], most: usize) -> (r: Result<Chunk, Error>)
        ensures
            !old(self).whole() ==> r is Err && r->Err_0 is Closed && !final(self).whole(),
            old(self).whole() ==> match r {
                Ok(c) => {
                    &&& is_scan(pairs_view(c.rows@), old(self).view(), from@, ends(c.next, None))
                    &&& goes_on(c.next, from@, None)
                    &&& c.next is Some ==> c.rows@.len() > 0
                    &&& c.rows@.len() <= if most == 0 { 1 } else { most }
                    &&& old(self).read_on(*final(self), Some(TxEv::Scan(from@, ends(c.next, None), pairs_view(c.rows@))))
                },
                Err(e) => (e is Closed || e is Busy || (e is Read || e is Corrupt) && old(self).names().faulty) && old(self).read_on(*final(self), None),
            },
    {
        let mut o = match self.take() {
            Some(o) => o,
            None => return Err(Error::Closed),
        };
        let h = o.db.lock.acquire_read();
        let c = h.borrow();
        let ghost hs = o.heard@;
        proof {
            if c.db.whole() {
                o.tok.borrow().agree(&c.books.borrow().txns);
            }
        }
        let r = c.db.look_chunk(o.t, from, if most == 0 { 1 } else { most }, &mut o.heard);
        h.release_read();
        proof {
            old(self).open->0.lemma_view();
            o.lemma_view();
            if r is Ok {
                assert(o.tok@.value().calls + o.heard@ =~= (o.tok@.value().calls + hs).push(o.heard@.last()));
            }
        }
        *self = Self::of(o);
        r
    }

    /// `seek`, in the same way.
    pub fn read_seek(&mut self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, Error>)
        ensures
            !old(self).whole() ==> r is Err && r->Err_0 is Closed && !final(self).whole(),
            old(self).whole() ==> match r {
                Ok(o) => {
                    &&& is_seek(pair_view(o), old(self).view(), from@)
                    &&& old(self).read_on(*final(self), Some(seek_event(from@, pair_view(o))))
                },
                Err(e) => (e is Closed || e is Busy || (e is Read || e is Corrupt) && old(self).names().faulty) && old(self).read_on(*final(self), None),
            },
    {
        let mut o = match self.take() {
            Some(o) => o,
            None => return Err(Error::Closed),
        };
        let h = o.db.lock.acquire_read();
        let c = h.borrow();
        let ghost hs = o.heard@;
        proof {
            if c.db.whole() {
                o.tok.borrow().agree(&c.books.borrow().txns);
            }
        }
        let r = c.db.look_seek(o.t, from, &mut o.heard);
        h.release_read();
        proof {
            old(self).open->0.lemma_view();
            o.lemma_view();
            if r is Ok {
                assert(o.tok@.value().calls + o.heard@ =~= (o.tok@.value().calls + hs).push(o.heard@.last()));
            }
        }
        *self = Self::of(o);
        r
    }

    /// Books the reads made since the last other call: from here on `past()` has them.
    pub fn tell(&mut self) -> (r: Result<(), Error>)
        ensures
            !old(self).whole() ==> r is Err && !final(self).whole(),
            old(self).whole() ==> old(self).went_on(*final(self), None),
            old(self).whole() && r is Ok ==> final(self).told(),
            r matches Err(e) ==> e is Closed,
    {
        let mut o = match self.take() {
            Some(o) => o,
            None => return Err(Error::Closed),
        };
        let (c, h) = enter(&o.db, o.t, &mut o.tok, &mut o.past, &mut o.heard);
        let shut = c.db.is_closed();
        h.release_write(c);
        *self = Self::of(o);
        if shut {
            Err(Error::Closed)
        } else {
            Ok(())
        }
    }

    /// Stores `v` under `k`; no other transaction sees it before this one commits.
    pub fn put(&mut self, k: &[u8], v: &[u8]) -> (r: Result<(), Error>)
        ensures
            !old(self).whole() ==> r is Err && r->Err_0 is Closed && !final(self).whole(),
            old(self).whole() ==> match r {
                Ok(_) => fits(k@, v@) && old(self).went_on(*final(self), Some(TxEv::Write((k@, Some(v@))))) && final(self).view()
                    == apply1(old(self).view(), (k@, Some(v@))),
                Err(e) => (e is Closed || (e is TooBig && !fits(k@, v@))) && old(self).went_on(*final(self), None),
            },
    {
        let mut o = match self.take() {
            Some(o) => o,
            None => return Err(Error::Closed),
        };
        let (mut c, h) = enter(&o.db, o.t, &mut o.tok, &mut o.past, &mut o.heard);
        if !c.db.is_whole() {
            h.release_write(c);
            *self = Self::of(o);
            return Err(Error::Closed);
        }
        let ghost a = c.db.db();
        let ghost n = o.db.names();
        let r = c.db.put(o.t, k, v);
        let tracked w;
        proof {
            c.db.theorem();
            let ev = if r is Ok {
                Some(TxEv::Write((k@, Some(v@))))
            } else {
                None
            };
            w = booked_call(c.books.borrow_mut(), o.tok.borrow_mut(), n, a, c.db.db(), ev);
        }
        h.release_write(c);
        o.past = Tracked(w);
        proof {
            lemma_push(a.history(), w.history().last(), o.t as nat);
        }
        *self = Self::of(o);
        proof {
            assert(old(self).calls().push(TxEv::Write((k@, Some(v@)))).drop_last() =~= old(self).calls());
        }
        r
    }

    /// Deletes `k`, if it is there.
    pub fn delete(&mut self, k: &[u8]) -> (r: Result<(), Error>)
        ensures
            !old(self).whole() ==> r is Err && r->Err_0 is Closed && !final(self).whole(),
            old(self).whole() ==> match r {
                Ok(_) => old(self).went_on(*final(self), Some(TxEv::Write((k@, None)))) && final(self).view() == apply1(
                    old(self).view(),
                    (k@, None),
                ),
                Err(e) => e is Closed && old(self).went_on(*final(self), None),
            },
    {
        let mut o = match self.take() {
            Some(o) => o,
            None => return Err(Error::Closed),
        };
        let (mut c, h) = enter(&o.db, o.t, &mut o.tok, &mut o.past, &mut o.heard);
        if !c.db.is_whole() {
            h.release_write(c);
            *self = Self::of(o);
            return Err(Error::Closed);
        }
        let ghost a = c.db.db();
        let ghost n = o.db.names();
        let r = c.db.delete(o.t, k);
        let tracked w;
        proof {
            c.db.theorem();
            let ev = if r is Ok {
                Some(TxEv::Write((k@, None)))
            } else {
                None
            };
            w = booked_call(c.books.borrow_mut(), o.tok.borrow_mut(), n, a, c.db.db(), ev);
        }
        h.release_write(c);
        o.past = Tracked(w);
        proof {
            lemma_push(a.history(), w.history().last(), o.t as nat);
        }
        *self = Self::of(o);
        proof {
            assert(old(self).calls().push(TxEv::Write((k@, None))).drop_last() =~= old(self).calls());
        }
        r
    }

    /// Commits durably: every transaction committed in the history returned is `synced`, this one included. `Busy`, while a flight of
    /// `Shared::depart` is out: the transaction is gone, as after `abort`. Who uses flights keeps commits away from them, as `db-guard` does.
    pub fn commit(self) -> (r: Result<Tracked<Past>, Failed>)
        ensures
            !self.whole() ==> r is Err && r->Err_0.why is Closed,
            self.whole() ==> match r {
                Ok(p) => self.ended(p@) && p@.live() && {
                    let h = p@.history();
                    &&& h.last() is Sync
                    &&& h.len() >= 2
                    &&& h[h.len() - 2] == (Event::Commit { t: self.id() })
                    &&& synced(h, self.id())
                },
                Err(f) => {
                    &&& !(f.why is NoTxn)
                    &&& f.why is Closed <==> f.past is None
                    &&& f.past matches Some(p) ==> self.failed(f.why, p@)
                },
            },
    {
        let mut me = self;
        let mut o = match me.take() {
            Some(o) => o,
            None => return Err(Failed { why: Error::Closed, past: None }),
        };
        let (mut c, h) = enter(&o.db, o.t, &mut o.tok, &mut o.past, &mut o.heard);
        if !c.db.is_whole() {
            h.release_write(c);
            return Err(Failed { why: Error::Closed, past: None });
        }
        if !c.db.is_closed() && c.db.is_lent() {
            let ghost g = o;
            return Self::refused(Ghost(g), &o.db, o.t, o.tok, c, h);
        }
        let ghost a = c.db.db();
        let ghost n = o.db.names();
        proof {
            c.db.theorem();
        }
        let r = c.db.commit(o.t);
        if let Err(Error::Closed) = r {
            h.release_write(c);
            return Err(Failed { why: Error::Closed, past: None });
        }
        let ghost t = o.t;
        let tok = o.tok;
        let tracked w;
        proof {
            c.db.theorem();
            let b = c.db.db();
            let es = ending(a, b, t as nat, r);
            lemma_said(a, b, t as nat, r, tok@.value());
            w = booked_end(c.books.borrow_mut(), tok.get(), n, a, b, es);
            assert(w.history().drop_last() =~= a.history() || r is Ok);
        }
        h.release_write(c);
        match r {
            Ok(()) => Ok(Tracked(w)),
            Err(e) => Err(Failed { why: e, past: Some(Tracked(w)) }),
        }
    }

    /// The device is out, so `o` cannot commit: it ends as after `abort`.
    fn refused(
        Ghost(o): Ghost<Open<D>>,
        db: &Shared<D>,
        t: u64,
        tok: Tracked<GhostPointsTo<nat, Local>>,
        c: Core<D>,
        h: WriteHandle<'_, Core<D>, Names>,
    ) -> (r: Result<Tracked<Past>, Failed>)
        requires
            o.ok(),
            *db == o.db,
            t == o.t,
            tok == o.tok,
            c.db.whole(),
            !c.db.closed(),
            h.rwlock().pred() == o.db.names(),
            o.db.names().inv(c),
            o.heard@.len() == 0,
            o.past@.log().is_prefix_of(c.books@.j),
        ensures
            r matches Err(f) && f.why is Busy && (f.past matches Some(p) && (Txn { open: Some(o) }).failed(Error::Busy, p@)),
    {
        let mut c = c;
        let ghost a = c.db.db();
        let ghost n = o.db.names();
        proof {
            tok.borrow().agree(&c.books.borrow().txns);
        }
        let _ = c.db.abort(t);
        let tracked w;
        proof {
            c.db.theorem();
            let b = c.db.db();
            let es = seq![Event::Abort { t: t as nat }];
            assert(a.history() + es =~= b.history());
            lemma_quiet(a, b, es);
            w = booked_end(c.books.borrow_mut(), tok.get(), n, a, b, es);
        }
        h.release_write(c);
        Err(Failed { why: Error::Busy, past: Some(Tracked(w)) })
    }

    /// Commits, visible to every transaction that begins later and durable from the next `sync` or `commit` that returns `Ok`.
    /// Until then it is in this process's memory, and lost when that ends or the database is dropped, however orderly.
    pub fn commit_lazy(self) -> (r: Result<Tracked<Past>, Failed>)
        ensures
            !self.whole() ==> r is Err && r->Err_0.why is Closed,
            self.whole() ==> match r {
                Ok(p) => self.ended(p@) && p@.live() && p@.history().last() == (Event::Commit { t: self.id() }),
                Err(f) => {
                    &&& !(f.why is NoTxn)
                    &&& f.why is Closed <==> f.past is None
                    &&& f.past matches Some(p) ==> self.failed(f.why, p@)
                },
            },
    {
        let mut me = self;
        let mut o = match me.take() {
            Some(o) => o,
            None => return Err(Failed { why: Error::Closed, past: None }),
        };
        let (mut c, h) = enter(&o.db, o.t, &mut o.tok, &mut o.past, &mut o.heard);
        if !c.db.is_whole() {
            h.release_write(c);
            return Err(Failed { why: Error::Closed, past: None });
        }
        if !c.db.is_closed() && c.db.is_lent() {
            let ghost g = o;
            return Self::refused(Ghost(g), &o.db, o.t, o.tok, c, h);
        }
        let ghost a = c.db.db();
        let ghost n = o.db.names();
        proof {
            c.db.theorem();
        }
        let r = c.db.commit_lazy(o.t);
        if let Err(Error::Closed) = r {
            h.release_write(c);
            return Err(Failed { why: Error::Closed, past: None });
        }
        let ghost t = o.t;
        let tok = o.tok;
        let tracked w;
        proof {
            c.db.theorem();
            let b = c.db.db();
            let t = t as nat;
            let es = if r is Ok {
                seq![Event::Commit { t }]
            } else if r->Err_0 is Io {
                seq![Event::InDoubt { t }]
            } else {
                seq![Event::Abort { t }]
            };
            assert(a.history() + es =~= b.history());
            lemma_ran(a, b, es);
            if r is Err && !(r->Err_0 is Io) {
                lemma_short(a, b, t, tok@.value(), r->Err_0);
            }
            w = booked_end(c.books.borrow_mut(), tok.get(), n, a, b, es);
            assert(w.history().drop_last() =~= a.history() || r is Ok);
        }
        h.release_write(c);
        match r {
            Ok(()) => Ok(Tracked(w)),
            Err(e) => Err(Failed { why: e, past: Some(Tracked(w)) }),
        }
    }

    /// Ends it and forgets its writes, also after the device failed; but then there is no evidence of the `read`s it was not told of, and with
    /// such the answer is `Closed`.
    pub fn abort(self) -> (r: Result<Tracked<Past>, Error>)
        ensures
            !self.whole() ==> r is Err && r->Err_0 is Closed,
            self.whole() ==> match r {
                Ok(p) => self.ended(p@) && p@.history().last() == (Event::Abort { t: self.id() }),
                Err(e) => e is Closed,
            },
    {
        let mut me = self;
        let mut o = match me.take() {
            Some(o) => o,
            None => return Err(Error::Closed),
        };
        let (mut c, h) = enter(&o.db, o.t, &mut o.tok, &mut o.past, &mut o.heard);
        if !c.db.is_whole() || !o.heard.is_empty() {
            h.release_write(c);
            return Err(Error::Closed);
        }
        let ghost a = c.db.db();
        let ghost n = o.db.names();
        let _ = c.db.abort(o.t);
        let ghost t = o.t;
        let tok = o.tok;
        let tracked w;
        proof {
            c.db.theorem();
            let b = c.db.db();
            let es = seq![Event::Abort { t: t as nat }];
            assert(a.history() + es =~= b.history());
            lemma_quiet(a, b, es);
            w = booked_end(c.books.borrow_mut(), tok.get(), n, a, b, es);
        }
        h.release_write(c);
        Ok(Tracked(w))
    }
}

} // verus!
