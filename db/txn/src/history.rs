//! The claim. A history records what the clients of a database asked and what they were answered, in the order the calls
//! returned. `strictly_serializable` and `crash_consistent` say what such a record may look like, in terms of
//! `dbspec::serial`'s sequential database; they mention no version, snapshot, lock or log. The API (`db`) appends to the
//! history exactly what each call returned.
use dbspec::bytes::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

pub ghost enum Event {
    Begin { t: nat },
    /// A read or a write inside `t`, with its answer.
    Call { t: nat, ev: TxEv },
    Commit { t: nat },
    /// The commit of `t` failed in the store: a crash keeps `t` or loses it, whole.
    InDoubt { t: nat },
    Abort { t: nat },
    /// Everything committed so far was reported to be on stable storage.
    Sync,
}

/// The event belongs to transaction `t`.
pub open spec fn of(e: Event, t: nat) -> bool {
    match e {
        Event::Begin { t: u } => u == t,
        Event::Call { t: u, .. } => u == t,
        Event::Commit { t: u } => u == t,
        Event::InDoubt { t: u } => u == t,
        Event::Abort { t: u } => u == t,
        Event::Sync => false,
    }
}

/// The calls of transaction `t`, in order.
pub open spec fn calls(h: Seq<Event>, t: nat) -> Seq<TxEv>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else {
        let p = calls(h.drop_last(), t);
        match h.last() {
            Event::Call { t: u, ev } => if u == t {
                p.push(ev)
            } else {
                p
            },
            _ => p,
        }
    }
}

/// The transactions `order` run whole, one after the other, from `s`: the end state, or `None` when some transaction
/// was given an answer it would not have got.
pub open spec fn replay(h: Seq<Event>, order: Seq<nat>, s: KvMap) -> Option<KvMap>
    decreases order.len(),
{
    if order.len() == 0 {
        Some(s)
    } else {
        match replay(h, order.drop_last(), s) {
            None => None,
            Some(m) => if legal(m, calls(h, order.last())) {
                Some(after(m, calls(h, order.last())))
            } else {
                None
            },
        }
    }
}

pub open spec fn committed(h: Seq<Event>, t: nat) -> bool {
    h.contains(Event::Commit { t })
}

/// `a` had committed when `b` began.
pub open spec fn precedes(h: Seq<Event>, a: nat, b: nat) -> bool {
    exists|i: int, j: int|
        0 <= i < j < h.len() && #[trigger] h[i] == (Event::Commit { t: a }) && #[trigger] h[j] == (Event::Begin { t: b })
}

/// `t` had committed when some `Sync` returned.
pub open spec fn synced(h: Seq<Event>, t: nat) -> bool {
    exists|i: int, j: int|
        0 <= i < j < h.len() && #[trigger] h[i] == (Event::Commit { t }) && #[trigger] h[j] == Event::Sync
}

/// `order` is a serial execution from `s0` to `s1` in which every transaction got the answers recorded in `h`, and
/// which keeps real time: a transaction that had committed when another began comes before it.
pub open spec fn serial_order(h: Seq<Event>, order: Seq<nat>, s0: KvMap, s1: KvMap) -> bool {
    &&& order.no_duplicates()
    &&& replay(h, order, s0) == Some(s1)
    &&& forall|a: int, b: int|
        0 <= a < order.len() && 0 <= b < order.len() && #[trigger] precedes(h, order[a], order[b]) ==> a < b
}

/// Transaction `t`, committed or not, saw the state after the first `n` of `order`, and those hold every transaction
/// committed when `t` began.
pub open spec fn saw_first(h: Seq<Event>, order: Seq<nat>, s0: KvMap, t: nat, n: int) -> bool {
    &&& 0 <= n <= order.len()
    &&& replay(h, order.take(n), s0) matches Some(s) && legal(s, calls(h, t))
    &&& forall|u: nat| #[trigger] precedes(h, u, t) ==> order.take(n).contains(u)
}

/// `order` is every committed transaction, and only those, in a serial order from `s0` to `s1` that explains every answer.
/// And every other transaction, open or aborted, also saw one state of that order: no client ever sees a torn state.
pub open spec fn explains(h: Seq<Event>, order: Seq<nat>, s0: KvMap, s1: KvMap) -> bool {
    &&& serial_order(h, order, s0, s1)
    &&& forall|t: nat| #[trigger] order.contains(t) <==> committed(h, t)
    &&& forall|t: nat| #[trigger] h.contains(Event::Begin { t }) ==> exists|n: int| #[trigger] saw_first(h, order, s0, t, n)
}

pub open spec fn strictly_serializable(h: Seq<Event>, s0: KvMap, s1: KvMap) -> bool {
    exists|order: Seq<nat>| #[trigger] explains(h, order, s0, s1)
}

/// `s` is the state after the first `n` of `order`, or after all of them and then a transaction whose commit was in doubt.
pub open spec fn kept(h: Seq<Event>, order: Seq<nat>, s0: KvMap, n: int, s: KvMap) -> bool {
    ||| replay(h, order.take(n), s0) == Some(s)
    ||| n == order.len() && exists|t: nat| #[trigger] h.contains(Event::InDoubt { t }) && !committed(h, t) && replay(
        h,
        order.push(t),
        s0,
    ) == Some(s)
}

/// What a crash at the end of `h` may leave, where `now` is the committed state: `s1` is what the first `n` transactions of
/// the serial order lead to, each whole (atomicity), and every synced one is among them (durability). It is the same
/// order that explains every answer and ends in `now`, so a crash cannot reorder what clients saw or could have seen.
/// A commit in doubt may be there too, after all the others.
pub open spec fn crash_consistent(h: Seq<Event>, s0: KvMap, now: KvMap, s1: KvMap) -> bool {
    exists|order: Seq<nat>, n: int|
        {
            &&& #[trigger] explains(h, order, s0, now)
            &&& 0 <= n <= order.len()
            &&& forall|t: nat| #[trigger] synced(h, t) ==> order.take(n).contains(t)
            &&& #[trigger] kept(h, order, s0, n, s1)
        }
}

/// Every commit was followed by a sync, as when only `commit` is used, which does both.
pub open spec fn all_synced(h: Seq<Event>) -> bool {
    forall|t: nat| #[trigger] committed(h, t) ==> synced(h, t)
}

/// A sync is for all commits before it.
pub proof fn lemma_all_synced(h: Seq<Event>)
    requires
        h.len() == 0 || h.last() == Event::Sync,
    ensures
        all_synced(h),
{
    assert forall|t: nat| #[trigger] committed(h, t) implies synced(h, t) by {
        let i = choose|i: int| 0 <= i < h.len() && h[i] == (Event::Commit { t });
        assert(h[i] == (Event::Commit { t }) && h[h.len() - 1] == Event::Sync);
    }
}

/// When every commit was synced and none is in doubt, a crash leaves exactly the committed state.
pub proof fn lemma_crash_exact(h: Seq<Event>, s0: KvMap, now: KvMap, s1: KvMap)
    requires
        crash_consistent(h, s0, now, s1),
        all_synced(h),
        forall|t: nat| !#[trigger] h.contains(Event::InDoubt { t }),
    ensures
        s1 == now,
{
    let (order, n) = choose|order: Seq<nat>, n: int|
        {
            &&& #[trigger] explains(h, order, s0, now)
            &&& 0 <= n <= order.len()
            &&& forall|t: nat| #[trigger] synced(h, t) ==> order.take(n).contains(t)
            &&& #[trigger] kept(h, order, s0, n, s1)
        };
    if n < order.len() {
        let t = order[n];
        assert(order.contains(t));
        assert(committed(h, t) && synced(h, t));
        assert(order.take(n).contains(t));
        let i = choose|i: int| 0 <= i < n && order.take(n)[i] == t;
        assert(order[i] == order[n]);
    }
    assert(order.take(n) =~= order);
}

/// In particular what is left is itself a serial run of whole transactions `q`: all synced ones, with each one all that had
/// committed before it began, and one that did not commit only if it was in doubt.
pub proof fn lemma_crash_serial(h: Seq<Event>, s0: KvMap, now: KvMap, s1: KvMap) -> (q: Seq<nat>)
    requires
        well_formed(h),
        crash_consistent(h, s0, now, s1),
    ensures
        serial_order(h, q, s0, s1),
        forall|t: nat| #[trigger] q.contains(t) ==> committed(h, t) || h.contains(Event::InDoubt { t }),
        forall|t: nat| #[trigger] synced(h, t) ==> q.contains(t),
        forall|a: nat, b: nat| #[trigger] precedes(h, a, b) && q.contains(b) ==> q.contains(a),
{
    let (order, n) = choose|order: Seq<nat>, n: int|
        {
            &&& #[trigger] explains(h, order, s0, now)
            &&& 0 <= n <= order.len()
            &&& forall|t: nat| #[trigger] synced(h, t) ==> order.take(n).contains(t)
            &&& #[trigger] kept(h, order, s0, n, s1)
        };
    let q = order.take(n);
    assert forall|t: nat| #[trigger] q.contains(t) implies order.contains(t) by {
        let i = choose|i: int| 0 <= i < n && q[i] == t;
        assert(order[i] == t);
    }
    assert forall|a: nat, b: nat| #[trigger] precedes(h, a, b) && q.contains(b) implies q.contains(a) by {
        assert(committed(h, a));
        assert(order.contains(a));
        let i = choose|i: int| 0 <= i < order.len() && order[i] == a;
        let j = choose|j: int| 0 <= j < n && q[j] == b;
        assert(order[j] == b);
        assert(precedes(h, order[i], order[j]));
        assert(q[i] == a);
    }
    if replay(h, q, s0) == Some(s1) {
        assert forall|a: int, b: int|
            0 <= a < q.len() && 0 <= b < q.len() && #[trigger] precedes(h, q[a], q[b]) implies a < b by {
            assert(q[a] == order[a] && q[b] == order[b]);
        }
        q
    } else {
        let t = choose|t: nat| #[trigger] h.contains(Event::InDoubt { t }) && !committed(h, t) && replay(h, order.push(t), s0) == Some(s1);
        let d = order.push(t);
        assert(q =~= order);
        assert forall|u: nat| #[trigger] d.contains(u) <==> order.contains(u) || u == t by {
            if d.contains(u) && u != t {
                let i = choose|i: int| 0 <= i < d.len() && d[i] == u;
                assert(order[i] == u);
            }
            if order.contains(u) {
                let i = choose|i: int| 0 <= i < order.len() && order[i] == u;
                assert(d[i] == u);
            }
            assert(d[order.len() as int] == t);
        }
        assert forall|i: int| 0 <= i < order.len() implies #[trigger] order[i] != t by {
            assert(order.contains(order[i]));
        }
        assert forall|a: nat, b: nat| #[trigger] precedes(h, a, b) implies order.contains(a) by {
            assert(committed(h, a));
        }
        assert forall|a: int, b: int|
            0 <= a < d.len() && 0 <= b < d.len() && #[trigger] precedes(h, d[a], d[b]) implies a < b by {
            assert(order.contains(d[a]));
            if b < order.len() && a < order.len() {
                assert(d[a] == order[a] && d[b] == order[b]);
            }
        }
        d
    }
}

/// The calls `c` read `k`, or a range `k` lies in.
pub open spec fn observes(c: Seq<TxEv>, k: Bytes) -> bool {
    exists|i: int|
        0 <= i < c.len() && match #[trigger] c[i] {
            TxEv::Get(j, _) => j == k,
            TxEv::Scan(lo, hi, _) => in_range(k, lo, hi),
            TxEv::Write(_) | TxEv::Undo(_) => false,
        }
}

/// The calls `c` stored or deleted `k`, and did not take that back.
pub open spec fn wrote(c: Seq<TxEv>, k: Bytes) -> bool
    decreases c.len(),
{
    c.len() > 0 && match c.last() {
        TxEv::Write(w) => w.0 == k || wrote(c.drop_last(), k),
        TxEv::Undo(n) => wrote(undone(c.drop_last(), n), k),
        _ => wrote(c.drop_last(), k),
    }
}

/// `u` committed after `t` began.
pub open spec fn overlaps(h: Seq<Event>, t: nat, u: nat) -> bool {
    exists|i: int, j: int|
        0 <= i < j < h.len() && #[trigger] h[i] == (Event::Begin { t }) && #[trigger] h[j] == (Event::Commit { t: u })
}

/// The one good reason for a conflict: a transaction that committed after `t` began wrote a key `t` observed.
pub open spec fn overtaken(h: Seq<Event>, t: nat) -> bool {
    exists|u: nat, k: Bytes|
        #[trigger] overlaps(h, t, u) && observes(calls(h, t), k) && #[trigger] wrote(calls(h, u), k)
}

pub ghost enum Status {
    Unborn,
    Active,
    Done,
}

/// Where `t` stands after `h`.
pub open spec fn status(h: Seq<Event>, t: nat) -> Status
    decreases h.len(),
{
    if h.len() == 0 {
        Status::Unborn
    } else if of(h.last(), t) {
        match h.last() {
            Event::Commit { .. } | Event::InDoubt { .. } | Event::Abort { .. } => Status::Done,
            _ => Status::Active,
        }
    } else {
        status(h.drop_last(), t)
    }
}

/// `e` may follow `h`: a transaction begins once, acts only while active, and ends once.
pub open spec fn may_follow(h: Seq<Event>, e: Event) -> bool {
    match e {
        Event::Begin { t } => status(h, t) is Unborn,
        Event::Call { t, .. } => status(h, t) is Active,
        Event::Commit { t } => status(h, t) is Active,
        Event::InDoubt { t } => status(h, t) is Active,
        Event::Abort { t } => status(h, t) is Active,
        Event::Sync => true,
    }
}

pub open spec fn well_formed(h: Seq<Event>) -> bool
    decreases h.len(),
{
    h.len() == 0 || (well_formed(h.drop_last()) && may_follow(h.drop_last(), h.last()))
}

} // verus!
