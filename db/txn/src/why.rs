//! Why a conflict is a real one: which transaction wrote each version, that it overlapped every open transaction that
//! reads an older one, and that the tracked reads and writes are those of the recorded calls. Only `Conflict`'s
//! justification needs this; serializability does not.
use crate::history::*;
use crate::model::*;
use crate::serial::*;
use dbspec::bytes::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

/// `who[v]` wrote version `v + 1`.
pub open spec fn why(m: Model, who: Seq<nat>) -> bool {
    &&& who.len() == m.last()
    &&& forall|v: int| 0 <= v < who.len() ==> committed(m.h, #[trigger] who[v])
    &&& forall|t: nat, v: int|
        #![trigger m.snap.contains_key(t), who[v]]
        m.snap.contains_key(t) && m.snap[t] <= v < who.len() ==> overlaps(m.h, t, who[v])
    &&& forall|t: nat| #[trigger] m.acts.contains_key(t) ==> traced(calls(m.h, t), m.acts[t])
}

/// Everything in the tracked sets is in the calls.
pub open spec fn traced(c: Seq<TxEv>, a: Act) -> bool {
    &&& forall|k: Bytes| #[trigger] a.reads.contains(k) ==> observes(c, k)
    &&& forall|k: Bytes| #[trigger] a.writes.dom().contains(k) ==> wrote(c, k)
    &&& a.mark matches Some(b) ==> b.n <= c.len() && forall|k: Bytes| #[trigger]
        b.writes.dom().contains(k) ==> wrote(c.take(b.n as int), k)
}

proof fn lemma_overlaps_push(h: Seq<Event>, e: Event, t: nat, u: nat)
    ensures
        overlaps(h, t, u) ==> overlaps(h.push(e), t, u),
        h.contains(Event::Begin { t }) && e == (Event::Commit { t: u }) ==> overlaps(h.push(e), t, u),
{
    let g = h.push(e);
    if overlaps(h, t, u) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < j < h.len() && #[trigger] h[i] == (Event::Begin { t }) && #[trigger] h[j] == (Event::Commit { t: u });
        assert(g[i] == h[i] && g[j] == h[j]);
    }
    if h.contains(Event::Begin { t }) && e == (Event::Commit { t: u }) {
        let i = choose|i: int| 0 <= i < h.len() && h[i] == (Event::Begin { t });
        assert(g[i] == (Event::Begin { t }) && g[h.len() as int] == e);
    }
}

/// A transaction that has begun has its `Begin` in the history.
proof fn lemma_begun(h: Seq<Event>, t: nat)
    requires
        well_formed(h),
        !(status(h, t) is Unborn),
    ensures
        h.contains(Event::Begin { t }),
    decreases h.len(),
{
    if h.len() > 0 {
        let (p, e) = (h.drop_last(), h.last());
        assert(p.push(e) =~= h);
        lemma_push_contains(p, e, Event::Begin { t });
        if !(status(p, t) is Unborn) {
            lemma_begun(p, t);
        }
    }
}

/// The calls of a transaction that has committed never change.
pub proof fn lemma_calls_fixed(m: Model, e: Event, u: nat)
    requires
        m.inv(),
        may_follow(m.h, e),
        committed(m.h, u),
    ensures
        calls(m.h.push(e), u) == calls(m.h, u),
        committed(m.h.push(e), u),
{
    lemma_born(m.h, u, Event::Commit { t: u });
    lemma_push(m.h, e, u);
}

/// Every step but a writer's commit: the versions stay.
pub proof fn lemma_why_step(m: Model, n: Model, who: Seq<nat>, e: Event)
    requires
        m.inv(),
        n.inv(),
        why(m, who),
        n.h == m.h.push(e),
        n.vers.len() == m.vers.len(),
        forall|t: nat| #[trigger]
            n.snap.contains_key(t) ==> n.snap[t] == m.last() || (m.snap.contains_key(t) && n.snap[t] == m.snap[t]),
        forall|t: nat| #[trigger]
            n.acts.contains_key(t) ==> (m.acts.contains_key(t) && n.acts[t] == m.acts[t] && calls(n.h, t) == calls(
                m.h,
                t,
            )) || traced(calls(n.h, t), n.acts[t]),
    ensures
        why(n, who),
{
    assert forall|v: int| 0 <= v < who.len() implies committed(n.h, #[trigger] who[v]) by {
        lemma_push(m.h, e, who[v]);
    }
    assert forall|t: nat, v: int|
        #![trigger n.snap.contains_key(t), who[v]]
        n.snap.contains_key(t) && n.snap[t] <= v < who.len() implies overlaps(n.h, t, who[v]) by {
        assert(m.snap.contains_key(t));
        lemma_overlaps_push(m.h, e, t, who[v]);
    }
    assert forall|t: nat| #[trigger] n.acts.contains_key(t) implies traced(calls(n.h, t), n.acts[t]) by {
        if m.acts.contains_key(t) {
            assert(traced(calls(m.h, t), m.acts[t]));
        }
    }
}

/// A writer's commit: `t` wrote the new version, and overlapped everything that has begun.
pub proof fn lemma_why_commit(m: Model, n: Model, who: Seq<nat>, t: nat)
    requires
        m.inv(),
        n.inv(),
        why(m, who),
        m.acts.contains_key(t),
        n.h == m.h.push(Event::Commit { t }),
        n.vers.len() == m.vers.len() + 1,
        n.snap == m.snap,
        n.acts == m.acts.remove(t),
    ensures
        why(n, who.push(t)),
{
    let e = Event::Commit { t };
    let w = who.push(t);
    assert forall|v: int| 0 <= v < w.len() implies committed(n.h, #[trigger] w[v]) by {
        lemma_push(m.h, e, w[v]);
        if v < who.len() {
            assert(w[v] == who[v]);
        }
    }
    assert forall|u: nat, v: int|
        #![trigger n.snap.contains_key(u), w[v]]
        n.snap.contains_key(u) && n.snap[u] <= v < w.len() implies overlaps(n.h, u, w[v]) by {
        assert(m.snap.contains_key(u));
        lemma_begun(m.h, u);
        lemma_overlaps_push(m.h, e, u, w[v]);
        if v < who.len() {
            assert(w[v] == who[v]);
        }
    }
    assert forall|u: nat| #[trigger] n.acts.contains_key(u) implies traced(calls(n.h, u), n.acts[u]) by {
        assert(m.acts.contains_key(u));
        lemma_push(m.h, e, u);
    }
}

/// One more call keeps the sets traced when what it adds to them is its own.
pub proof fn lemma_traced(c: Seq<TxEv>, a: Act, b: Act, ev: TxEv)
    requires
        traced(c, a),
        forall|k: Bytes| #[trigger] b.reads.contains(k) ==> a.reads.contains(k) || match ev {
            TxEv::Get(j, _) => j == k,
            TxEv::Scan(lo, hi, _) => in_range(k, lo, hi),
            TxEv::Write(_) | TxEv::Undo(_) => false,
        },
        forall|k: Bytes| #[trigger] b.writes.dom().contains(k) ==> (ev matches TxEv::Write(w) && w.0 == k) || if ev is Undo {
            a.mark matches Some(q) && ev == TxEv::Undo(q.n) && q.writes.dom().contains(k)
        } else {
            a.writes.dom().contains(k)
        },
        b.mark == a.mark,
    ensures
        traced(c.push(ev), b),
{
    let d = c.push(ev);
    let n = c.len() as int;
    assert(d[n] == ev);
    assert forall|k: Bytes| #[trigger] b.reads.contains(k) implies observes(d, k) by {
        if a.reads.contains(k) {
            assert(observes(c, k));
            let i = choose|i: int|
                0 <= i < c.len() && match #[trigger] c[i] {
                    TxEv::Get(j, _) => j == k,
                    TxEv::Scan(lo, hi, _) => in_range(k, lo, hi),
                    TxEv::Write(_) | TxEv::Undo(_) => false,
                };
            assert(d[i] == c[i]);
        }
    }
    assert forall|k: Bytes| #[trigger] b.writes.dom().contains(k) implies wrote(d, k) by {
        assert(d.last() == ev && d.drop_last() =~= c);
        if let TxEv::Undo(q) = ev {
            assert(undone(c, q) =~= c.take(q as int));
        }
    }
    if let Some(q) = b.mark {
        assert(d.take(q.n as int) =~= c.take(q.n as int));
    }
}

} // verus!
