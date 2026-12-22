//! Many lives: the database is opened, used, and cut off by a crash; opened again, perhaps cut off while opening or refused
//! by the device; and so on. `theorem_lives` says what is there in the end: what all the transactions kept from every
//! life do, run one by one, life after life, from the very first state; and those kept have every synced one of each life.
#[allow(unused_imports)]
use crate::db::*;
#[allow(unused_imports)]
use db_disk::disk::*;
#[cfg(verus_only)]
use db_txn::db::{crash_safe, crash_safe_commit};
#[allow(unused_imports)]
use db_txn::history::*;
#[allow(unused_imports)]
use dbpager::grow::*;
#[allow(unused_imports)]
use dbpager::kv::*;
#[allow(unused_imports)]
use dbspec::bytes::*;
#[allow(unused_imports)]
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

/// A history and the committed state at its end.
pub ghost struct Record {
    pub h: Seq<Event>,
    pub now: KvMap,
}

/// One run of a program on the device.
pub ghost struct Life {
    /// The device as given to `open`; `None` when this life created the database.
    pub start: Option<Media>,
    /// `None`: `open` did not get to return a database.
    pub used: Option<Used>,
    /// The device when the crash struck.
    pub end: Media,
}

pub ghost struct Used {
    /// What `open` found.
    pub init: KvMap,
    /// What clients asked and were told, up to the last call that returned.
    pub told: Seq<Event>,
    /// What the crash may count as the end of: that same history, or one that goes on with the call it cut off.
    pub ends: ISet<Record>,
}

/// The contracts of the calls hold of `l`: `lemma_at_rest`, `lemma_in_call`, `lemma_in_commit` and `lemma_in_open` give this for
/// a real one.
pub open spec fn lived(l: Life) -> bool {
    &&& l.used is None ==> l.start is Some && no_worse(l.start->0, l.end)
    &&& l.used matches Some(u) ==> {
        &&& began(l.start, u.init)
        &&& forall|e: Record| #[trigger] u.ends.contains(e) ==> well_formed(e.h) && u.told.is_prefix_of(e.h)
        &&& forall|n: Media| #[trigger] l.end.crashes_to(n) ==> reopens(n, left_by(u))
    }
}

pub open spec fn began(start: Option<Media>, init: KvMap) -> bool {
    match start {
        None => init == KvMap::empty(),
        Some(m) => recovers_to(m).contains(Some(init)),
    }
}

/// The states a crash at the end of `u` may leave.
pub open spec fn left_by(u: Used) -> spec_fn(KvMap) -> bool {
    |s: KvMap| exists|e: Record| #[trigger] u.ends.contains(e) && crash_consistent(e.h, u.init, e.now, s)
}

/// Life `i` found the device as the crash that ended the one before it left it, but that it may have been made longer since.
pub open spec fn follows(ls: Seq<Life>, i: int) -> bool {
    ls[i].start is Some && grows_to(ls[i - 1].end, ls[i].start->0)
}

/// Lives one after the other.
pub open spec fn chain(ls: Seq<Life>) -> bool {
    &&& forall|i: int| 0 <= i < ls.len() ==> lived(#[trigger] ls[i])
    &&& forall|i: int| 0 < i < ls.len() ==> #[trigger] follows(ls, i)
    &&& ls.len() > 0 && ls[0].start is Some ==> !recovers_to(ls[0].start->0).contains(None)
}

/// What is kept of one life: the transactions `order` of history `h`, leading from state `from` to state `to`.
pub ghost struct Kept {
    pub h: Seq<Event>,
    pub order: Seq<nat>,
    pub from: KvMap,
    pub to: KvMap,
}

/// `k` is a serial run of whole transactions of `l`, in real-time order, each with the answers it was given; it has every
/// synced one, with each all that had committed before it began, and none that failed or was dropped, except that one
/// whose commit was in doubt may be there.
pub open spec fn kept_of(l: Life, k: Kept) -> bool {
    match l.used {
        None => k.to == k.from,
        Some(u) => {
            &&& k.from == u.init
            &&& u.told.is_prefix_of(k.h)
            &&& serial_order(k.h, k.order, k.from, k.to)
            &&& forall|t: nat| #[trigger] synced(u.told, t) ==> k.order.contains(t)
            &&& forall|t: nat| #[trigger] k.order.contains(t) ==> committed(k.h, t) || k.h.contains(Event::InDoubt { t })
            &&& forall|a: nat, b: nat| #[trigger] precedes(k.h, a, b) && k.order.contains(b) ==> k.order.contains(a)
        },
    }
}

pub open spec fn goes_on(ks: Seq<Kept>, i: int) -> bool {
    ks[i].from == ks[i - 1].to
}

/// `ks` is what is kept of each life, each going on from the state the one before it left, and the last leads to `s`.
pub open spec fn leads_to(ls: Seq<Life>, ks: Seq<Kept>, s: KvMap) -> bool {
    &&& ks.len() == ls.len()
    &&& began(ls[0].start, ks[0].from)
    &&& forall|i: int| 0 <= i < ls.len() ==> kept_of(#[trigger] ls[i], ks[i])
    &&& forall|i: int| 0 < i < ls.len() ==> #[trigger] goes_on(ks, i)
    &&& ks.last().to == s
}

/// After any number of lives, whatever a crash at the end of the last leaves can be opened, and what is found there is what
/// the transactions kept from all of them lead to.
pub proof fn theorem_lives(ls: Seq<Life>, n: Media, r: Option<KvMap>)
    requires
        ls.len() > 0,
        chain(ls),
        ls.last().end.crashes_to(n),
        recovers_to(n).contains(r),
    ensures
        r is Some,
        exists|ks: Seq<Kept>| #[trigger] leads_to(ls, ks, r->0),
    decreases ls.len(),
{
    hide(lived);
    hide(kept_of);
    hide(recovers_to);
    let l = ls.last();
    assert(lived(ls[ls.len() - 1]));
    if ls.len() > 1 {
        assert(follows(ls, ls.len() - 1));
    }
    let x = lemma_last(l, n, r);
    let k = if l.start is Some {
        lemma_before(ls, if r is Some { Some(x.from) } else { None })
    } else {
        Seq::empty()
    };
    assert(k.push(x).drop_last() =~= k);
    lemma_longer(ls, k, k.push(x), r->0);
}

/// What is kept of one life.
proof fn lemma_last(l: Life, n: Media, r: Option<KvMap>) -> (x: Kept)
    requires
        lived(l),
        l.end.crashes_to(n),
        recovers_to(n).contains(r),
    ensures
        r is None ==> l.start is Some && recovers_to(l.start->0).contains(None),
        r is Some ==> kept_of(l, x) && x.to == r->0 && began(l.start, x.from),
{
    hide(crash_consistent);
    hide(recovers_to);
    match l.used {
        None => {
            lemma_restart(l.end, n);
            Kept { h: Seq::empty(), order: Seq::empty(), from: r->0, to: r->0 }
        },
        Some(u) => {
            assert(reopens(n, left_by(u)));
            let s = r->0;
            assert(left_by(u)(s));
            let e = choose|e: Record| #[trigger] u.ends.contains(e) && crash_consistent(e.h, u.init, e.now, s);
            let order = lemma_crash_serial(e.h, u.init, e.now, s);
            assert forall|t: nat| #[trigger] synced(u.told, t) implies order.contains(t) by {
                lemma_still_synced(u.told, e.h, t);
            }
            Kept { h: e.h, order, from: u.init, to: s }
        },
    }
}

/// What the lives before the last lead to, when the last one began with `r`.
proof fn lemma_before(ls: Seq<Life>, r: Option<KvMap>) -> (ks: Seq<Kept>)
    requires
        ls.len() > 0,
        chain(ls),
        ls.last().start is Some,
        recovers_to(ls.last().start->0).contains(r),
    ensures
        r is Some,
        ls.len() == 1 ==> ks.len() == 0,
        ls.len() > 1 ==> leads_to(ls.drop_last(), ks, r->0),
    decreases ls.len(), 0nat,
{
    hide(lived);
    hide(kept_of);
    hide(recovers_to);
    if ls.len() == 1 {
        Seq::empty()
    } else {
        let p = ls.drop_last();
        assert(chain(p)) by {
            assert forall|i: int| 0 <= i < p.len() implies lived(#[trigger] p[i]) by {
                assert(lived(ls[i]));
            }
            assert forall|i: int| 0 < i < p.len() implies #[trigger] follows(p, i) by {
                assert(follows(ls, i));
            }
        }
        assert(follows(ls, ls.len() - 1));
        let (m, n) = (p.last().end, ls.last().start->0);
        let c = cut_to(n, m.may.len());
        lemma_cut_to(m, n);
        if recovers_to(c).contains(None) {
            theorem_lives(p, c, None);
        }
        lemma_grown(c, n);
        theorem_lives(p, c, r);
        choose|ks: Seq<Kept>| #[trigger] leads_to(p, ks, r->0)
    }
}

/// One more life.
proof fn lemma_longer(ls: Seq<Life>, k: Seq<Kept>, ks: Seq<Kept>, s: KvMap)
    requires
        ls.len() > 0,
        ls.len() == 1 ==> k.len() == 0 && began(ls[0].start, ks.last().from),
        ls.len() > 1 ==> leads_to(ls.drop_last(), k, ks.last().from),
        ks.len() > 0,
        ks.drop_last() == k,
        kept_of(ls.last(), ks.last()),
        ks.last().to == s,
    ensures
        leads_to(ls, ks, s),
{
    hide(kept_of);
    let p = ls.drop_last();
    assert forall|i: int| 0 <= i < ls.len() implies kept_of(#[trigger] ls[i], ks[i]) by {
        if i < p.len() {
            assert(p[i] == ls[i] && k[i] == ks[i]);
        }
    }
    assert forall|i: int| 0 < i < ls.len() implies #[trigger] goes_on(ks, i) by {
        assert(k[i - 1] == ks[i - 1]);
        if i < p.len() {
            assert(goes_on(k, i));
            assert(k[i] == ks[i]);
        }
    }
}

proof fn lemma_still_synced(a: Seq<Event>, b: Seq<Event>, t: nat)
    requires
        a.is_prefix_of(b),
        synced(a, t),
    ensures
        synced(b, t),
{
    let (i, j) = choose|i: int, j: int|
        0 <= i < j < a.len() && #[trigger] a[i] == (Event::Commit { t }) && #[trigger] a[j] == Event::Sync;
    assert(b[i] == a[i] && b[j] == a[j]);
}

// --- real lives are such ---

/// `open` was cut off, or failed, with the device at `end`, one of the states it lists.
pub proof fn lemma_in_open(m: Media, end: Media)
    requires
        no_worse(m, end),
    ensures
        lived(Life { start: Some(m), used: None, end }),
{
}

/// The crash struck between two calls.
pub proof fn lemma_at_rest<D: Disk>(d: &Db<D>, start: Option<Media>) -> (l: Life)
    requires
        d.inv(),
        began(start, d.init()),
    ensures
        lived(l),
        l.start == start,
        l.end == device(d).media,
        l.used == Some(Used { init: d.init(), told: d.history(), ends: iset![Record { h: d.history(), now: d.state() }] }),
{
    hide(crash_consistent);
    hide(strictly_serializable);
    hide(recovers_to);
    hide(device);
    theorem(d);
    let e = Record { h: d.history(), now: d.state() };
    let u = Used { init: d.init(), told: d.history(), ends: iset![e] };
    let l = Life { start, used: Some(u), end: device(d).media };
    assert forall|n: Media| #[trigger] l.end.crashes_to(n) implies reopens(n, left_by(u)) by {
        let ok = |s: KvMap| crash_consistent(d.history(), d.init(), d.state(), s);
        assert(reopens(n, ok));
        assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && left_by(u)(r->0) by {
            assert(ok(r->0));
            assert(u.ends.contains(e));
        }
    }
    l
}

/// It struck inside a call that took the database from `a` to `b`, or would have.
pub proof fn lemma_in_call<D: Disk>(a: &Db<D>, b: &Db<D>, k: int, start: Option<Media>) -> (l: Life)
    requires
        a.inv(),
        b.inv(),
        crash_safe(a, b),
        b.init() == a.init(),
        a.history().is_prefix_of(b.history()),
        device(a).trace.len() <= k < device(b).trace.len(),
        began(start, a.init()),
    ensures
        lived(l),
        l.start == start,
        l.end == device(b).trace[k],
        l.used matches Some(u) && u.told == a.history() && u.init == a.init(),
{
    hide(crash_consistent);
    hide(strictly_serializable);
    hide(recovers_to);
    hide(device);
    theorem(a);
    theorem(b);
    let (x, y) = (Record { h: a.history(), now: a.state() }, Record { h: b.history(), now: b.state() });
    let u = Used { init: a.init(), told: a.history(), ends: iset![x, y] };
    let l = Life { start, used: Some(u), end: device(b).trace[k] };
    assert forall|n: Media| #[trigger] l.end.crashes_to(n) implies reopens(n, left_by(u)) by {
        lemma_power_in_call(a, b, k, n);
        let ok = |s: KvMap| crash_consistent(a.history(), a.init(), a.state(), s) || crash_consistent(b.history(), b.init(), b.state(), s);
        assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && left_by(u)(r->0) by {
            assert(ok(r->0));
            assert(u.ends.contains(x) && u.ends.contains(y));
        }
    }
    l
}

/// It struck inside `commit(t)`.
pub proof fn lemma_in_commit<D: Disk>(a: &Db<D>, b: &Db<D>, t: nat, k: int, start: Option<Media>) -> (l: Life)
    requires
        a.inv(),
        b.inv(),
        crash_safe_commit(a, b, t),
        b.init() == a.init(),
        a.active(t),
        a.history().is_prefix_of(b.history()),
        device(a).trace.len() <= k < device(b).trace.len(),
        began(start, a.init()),
    ensures
        lived(l),
        l.start == start,
        l.end == device(b).trace[k],
        l.used matches Some(u) && u.told == a.history() && u.init == a.init(),
{
    hide(crash_consistent);
    hide(strictly_serializable);
    hide(recovers_to);
    hide(device);
    theorem(a);
    theorem(b);
    let (x, y) = (Record { h: a.history(), now: a.state() }, Record { h: b.history(), now: b.state() });
    let z = Record { h: a.history().push(Event::Commit { t }), now: b.state() };
    assert(z.h.drop_last() =~= a.history());
    let u = Used { init: a.init(), told: a.history(), ends: iset![x, y, z] };
    let l = Life { start, used: Some(u), end: device(b).trace[k] };
    assert forall|n: Media| #[trigger] l.end.crashes_to(n) implies reopens(n, left_by(u)) by {
        lemma_power_in_commit(a, b, t, k, n);
        let ok = |s: KvMap|
            crash_consistent(a.history(), a.init(), a.state(), s) || crash_consistent(z.h, a.init(), b.state(), s) || crash_consistent(
                b.history(),
                b.init(),
                b.state(),
                s,
            );
        assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && left_by(u)(r->0) by {
            assert(ok(r->0));
            assert(u.ends.contains(x) && u.ends.contains(y) && u.ends.contains(z));
        }
    }
    l
}

} // verus!
