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

/// Every committed transaction, and only those, in one serial order that explains every answer and ends in `s1`. And
/// every other transaction, open or aborted, also saw one state of that order: no client ever sees a torn state.
pub open spec fn strictly_serializable(h: Seq<Event>, s0: KvMap, s1: KvMap) -> bool {
    exists|order: Seq<nat>|
        {
            &&& #[trigger] serial_order(h, order, s0, s1)
            &&& forall|t: nat| #[trigger] order.contains(t) <==> committed(h, t)
            &&& forall|t: nat| #[trigger] h.contains(Event::Begin { t }) ==> exists|n: int| #[trigger] saw_first(h, order, s0, t, n)
        }
}

/// What a crash at the end of `h` may leave: `s1` is the result of a serial order of some of the transactions, each
/// there whole or not at all (atomicity); every synced one is there (durability); none is there without the ones that
/// had committed when it began; and one that did not commit is there only if its commit was in doubt.
pub open spec fn crash_consistent(h: Seq<Event>, s0: KvMap, s1: KvMap) -> bool {
    exists|order: Seq<nat>|
        {
            &&& #[trigger] serial_order(h, order, s0, s1)
            &&& forall|t: nat| #[trigger] order.contains(t) ==> committed(h, t) || h.contains(Event::InDoubt { t })
            &&& forall|t: nat| #[trigger] synced(h, t) ==> order.contains(t)
            &&& forall|a: nat, b: nat| #[trigger] precedes(h, a, b) && order.contains(b) ==> order.contains(a)
        }
}

/// The calls `c` read `k`, or a range `k` lies in.
pub open spec fn observes(c: Seq<TxEv>, k: Bytes) -> bool {
    exists|i: int|
        0 <= i < c.len() && match #[trigger] c[i] {
            TxEv::Get(j, _) => j == k,
            TxEv::Scan(lo, hi, _) => in_range(k, lo, hi),
            TxEv::Write(_) => false,
        }
}

/// The calls `c` stored or deleted `k`.
pub open spec fn wrote(c: Seq<TxEv>, k: Bytes) -> bool {
    exists|i: int| 0 <= i < c.len() && (#[trigger] c[i] matches TxEv::Write(w) && w.0 == k)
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
