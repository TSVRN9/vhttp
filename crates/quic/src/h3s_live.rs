//! Between calls no request's output waits in vain: each queued entry of a request stream has bytes left to hand over,
//! and its stream was not reset (`pend_live`). A pump tries `F_CALLS` entries, so a client that could queue dead ones faster
//! would hold every response up (docs/rca/2026-12-26-dead-entries-hold-replies.md). Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_rr::*;
use crate::api_spec::h3s_view::*;
use crate::conn::*;
use crate::h3s_g1::*;
use crate::h3s_pend::*;
use crate::h3s_queue::*;
use crate::h3s_tx::*;
use crate::recv_stream::*;
use crate::streams::*;
use h3::api_spec::h3_view::SpecH3;
use wire::varint::VARINT_MAX;

verus! {

/// Entry `e` is our control stream's, or has bytes left.
pub open spec fn pq_some(e: SpecPending) -> bool {
    e.id % 4 == 0 ==> e.off < e.data.len()
}

/// Every entry with nothing left (an application's empty last piece) is one of the first two, so a flush sends it.
#[verifier::opaque]
pub open spec fn pq_lag(p: Seq<SpecPending>) -> bool {
    forall|i: int| 2 <= i < p.len() ==> pq_some(#[trigger] p[i])
}

/// No new reset of a sending part but stream `rst`'s, unless the connection holds an event (a STOP_SENDING's, which h3
/// has yet to hear of).
#[verifier::opaque]
pub open spec fn resets_new(c0: SpecConn, c1: SpecConn, rst: Option<u64>) -> bool {
    c1.streams.events.len() == 0 ==> (c1.streams.streams matches Some(s1) ==> forall|x: u64| #[trigger] s1.send_reset(x) ==> rst == Some(x)
        || (c0.streams.events.len() == 0 && c0.streams.streams is Some && c0.streams.streams->0.send_reset(x)))
}

pub proof fn lemma_resets_new(c0: SpecConn, c1: SpecConn, s0: Streams, s1: Streams, fin: Option<u64>, rst: Option<u64>)
    requires
        ev_appended(c0.streams.events, c1.streams.events),
        send_step(s0, s1, ev_pushed(c0.streams.events, c1.streams.events), fin, rst),
        c1.streams.streams matches Some(s) ==> s == s1,
        match c0.streams.streams {
            Some(s) => s == s0,
            None => streams_fresh(s0),
        },
    ensures
        resets_new(c0, c1, rst),
{
    reveal(resets_new);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    if c1.streams.events.len() == 0 && c1.streams.streams is Some {
        assert(event_views(c1.streams.events).len() == 0);
        assert(event_views(c1.streams.events) == event_views(c0.streams.events) + n);
        assert(n.len() == 0 && event_views(c0.streams.events).len() == 0);
        assert(c0.streams.events.len() == 0);
        assert forall|x: u64| #[trigger] s1.send_reset(x) implies rst == Some(x) || (c0.streams.streams is Some && c0.streams.streams->0.send_reset(x)) by {
            assert(!stop_in(n, x));
            if c0.streams.streams is None && rst != Some(x) {
                assert(s0.send_reset(x));
                assert(!s0.send_ended(x));
            }
        }
    }
}

/// An op that leaves the streams alone.
pub proof fn lemma_resets_none(c0: SpecConn, c1: SpecConn)
    requires
        c1.streams == c0.streams,
    ensures
        resets_new(c0, c1, None),
{
    reveal(resets_new);
}

pub proof fn lemma_resets_freed(c0: SpecConn, c1: SpecConn, id: u64)
    requires
        conn_release_step(c0, c1, id),
        c1.streams.events == c0.streams.events,
    ensures
        resets_new(c0, c1, None),
{
    reveal(resets_new);
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        assert forall|x: u64| #[trigger] s1.send_reset(x) implies s0.send_reset(x) by {
            assert(!stop_in(Seq::<SpecStreamEvent>::empty(), x));
        }
    }
}

pub proof fn lemma_resets_trans(c0: SpecConn, c1: SpecConn, c2: SpecConn)
    requires
        resets_new(c0, c1, None),
        resets_new(c1, c2, None),
    ensures
        resets_new(c0, c2, None),
{
    reveal(resets_new);
}

/// Over ops that reset nothing but `rst`, on a queue with no new stream and no entry of `rst`.
pub proof fn lemma_live_on(c0: SpecConn, c1: SpecConn, p0: Seq<SpecPending>, p1: Seq<SpecPending>, rst: Option<u64>)
    requires
        pend_live(c0, p0),
        resets_new(c0, c1, rst),
        rst matches Some(x) ==> !pq_has(p1, x),
        forall|i: int| 0 <= i < p1.len() ==> pq_some(#[trigger] p1[i]) && (p1[i].id % 4 == 0 ==> pq_has(p0, p1[i].id)),
    ensures
        pend_live(c1, p1),
{
    reveal(resets_new);
    reveal(pend_live);
    if c1.streams.events.len() == 0 && c1.streams.streams is Some {
        let s1 = c1.streams.streams->0;
        assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id % 4 == 0 implies !s1.send_reset(p1[i].id) by {
            let x = p1[i].id;
            assert(pq_has(p1, x));
            let k = choose|k: int| 0 <= k < p0.len() && (#[trigger] p0[k]).id == x;
            assert(p0[k].id == x);
        }
    }
}

/// The same queue.
pub proof fn lemma_live_same(c0: SpecConn, c1: SpecConn, p: Seq<SpecPending>)
    requires
        resets_new(c0, c1, None),
    ensures
        pend_live(c0, p) ==> pend_live(c1, p),
{
    if pend_live(c0, p) {
        assert forall|i: int| 0 <= i < p.len() implies pq_some(#[trigger] p[i]) && (p[i].id % 4 == 0 ==> pq_has(p, p[i].id)) by {
            reveal(pend_live);
        }
        lemma_live_on(c0, c1, p, p, None);
    }
}

/// Our control stream's entry alone is always worth its place.
pub proof fn lemma_live_ctrl(c: SpecConn, p: Seq<SpecPending>)
    requires
        pq_ctrl(p),
    ensures
        pend_live(c, p),
{
    reveal(pend_live);
}

/// No entry before `n` is of a request stream reset already.
pub open spec fn swept_to(c: SpecConn, p: Seq<SpecPending>, n: int) -> bool {
    c.streams.streams matches Some(s) ==> forall|j: int| 0 <= j < n && j < p.len() && (#[trigger] p[j]).id % 4 == 0 ==> !s.send_reset(p[j].id)
}

/// A queue just swept, then flushed.
pub proof fn lemma_live_flushed(c0: SpecConn, c1: SpecConn, p0: Seq<SpecPending>, p1: Seq<SpecPending>)
    requires
        swept_to(c0, p0, p0.len() as int),
        resets_new(c0, c1, None),
        forall|i: int| 0 <= i < p1.len() ==> pq_some(#[trigger] p1[i]) && pq_has(p0, p1[i].id),
    ensures
        pend_live(c1, p1),
{
    reveal(resets_new);
    if c1.streams.events.len() == 0 && c1.streams.streams is Some {
        let s1 = c1.streams.streams->0;
        assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id % 4 == 0 implies !s1.send_reset(p1[i].id) by {
            let x = p1[i].id;
            let k = choose|k: int| 0 <= k < p0.len() && (#[trigger] p0[k]).id == x;
            assert(p0[k].id == x);
        }
    }
    lemma_live_is(c1, p1);
}

pub proof fn lemma_live_is(c: SpecConn, p: Seq<SpecPending>)
    requires
        forall|i: int| 0 <= i < p.len() ==> pq_some(#[trigger] p[i]),
        c.streams.events.len() == 0 ==> (c.streams.streams matches Some(s) ==> forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id % 4 == 0 ==> !s.send_reset(p[i].id)),
    ensures
        pend_live(c, p),
{
    reveal(pend_live);
    assert forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id % 4 == 0 implies p[i].off < p[i].data.len() by {
        assert(pq_some(p[i]));
    }
}

// =============================================================================
// `pq_lag` over the queue's ops
// =============================================================================

pub proof fn lemma_lag_short(p: Seq<SpecPending>)
    requires
        p.len() <= 2,
    ensures
        pq_lag(p),
{
    reveal(pq_lag);
}

pub proof fn lemma_lag_push(p: Seq<SpecPending>, e: SpecPending)
    requires
        pq_lag(p),
        pq_some(e) || p.len() < 2,
    ensures
        pq_lag(p.push(e)),
{
    reveal(pq_lag);
}

/// The application's piece joins a queue that holds at most our control stream's entry.
pub proof fn lemma_lag_ctrl(p: Seq<SpecPending>, e: SpecPending)
    requires
        pq_ids_distinct(p),
        pq_ctrl(p),
    ensures
        pq_lag(p.push(e)),
{
    if p.len() >= 2 {
        assert(pq_same(p, 0, 1));
    }
    lemma_lag_short(p.push(e));
}

pub proof fn lemma_lag_set(p: Seq<SpecPending>, i: int, e: SpecPending)
    requires
        pq_lag(p),
        0 <= i < p.len(),
        pq_some(e),
    ensures
        pq_lag(p.update(i, e)),
{
    reveal(pq_lag);
}

pub proof fn lemma_lag_pop(p: Seq<SpecPending>)
    requires
        pq_lag(p),
        p.len() > 0,
    ensures
        pq_lag(p.skip(1)),
{
    reveal(pq_lag);
}

pub proof fn lemma_lag_rotated(p: Seq<SpecPending>, off: nat)
    requires
        pq_lag(p),
        p.len() > 0,
        off < p[0].data.len(),
    ensures
        pq_lag(pq_rotated(p, off)),
{
    reveal(pq_lag);
    let q = pq_rotated(p, off);
    assert forall|i: int| 2 <= i < q.len() implies pq_some(#[trigger] q[i]) by {
        if i < p.len() - 1 {
            assert(q[i] == p[i + 1]);
        }
    }
}

pub proof fn lemma_lag_swapped(p: Seq<SpecPending>, q: Seq<SpecPending>, i: int)
    requires
        pq_lag(p),
        0 <= i < p.len(),
        pq_swapped(p, q, i),
    ensures
        pq_lag(q),
{
    reveal(pq_lag);
    assert forall|j: int| 2 <= j < q.len() implies pq_some(#[trigger] q[j]) by {
        assert(q[j] == p[pq_src(j, i, p.len() - 1)]);
    }
}

/// The queue `p` after `t` tries of a flush from `v`: its streams were queued before, and what has nothing left is ahead.
#[verifier::opaque]
pub open spec fn pq_tried(v: Seq<SpecPending>, p: Seq<SpecPending>, t: int) -> bool {
    &&& forall|i: int| 0 <= i < p.len() && i + t >= 2 ==> pq_some(#[trigger] p[i])
    &&& forall|i: int| 0 <= i < p.len() ==> pq_has(v, (#[trigger] p[i]).id)
}

pub proof fn lemma_tried_none(v: Seq<SpecPending>)
    requires
        pq_lag(v),
    ensures
        pq_tried(v, v, 0),
{
    reveal(pq_lag);
    reveal(pq_tried);
}

pub proof fn lemma_tried_next(v: Seq<SpecPending>, p: Seq<SpecPending>, q: Seq<SpecPending>, t: int, done: bool, off: nat)
    requires
        pq_tried(v, p, t),
        p.len() > 0,
        done ==> q == p.skip(1),
        !done ==> q == pq_rotated(p, off) && off < p[0].data.len(),
    ensures
        pq_tried(v, q, t + 1),
{
    reveal(pq_tried);
    assert forall|i: int| 0 <= i < q.len() implies (i + t + 1 >= 2 ==> pq_some(#[trigger] q[i])) && pq_has(v, q[i].id) by {
        if i < p.len() - 1 {
            assert(q[i] == p[i + 1]);
        } else {
            assert(q[i].id == p[0].id);
        }
    }
}

/// After two tries, or with nothing left to try, every entry has bytes left.
pub proof fn lemma_tried_all(v: Seq<SpecPending>, p: Seq<SpecPending>, t: int)
    requires
        pq_tried(v, p, t),
        t >= 2 || p.len() == 0,
    ensures
        forall|i: int| 0 <= i < p.len() ==> pq_some(#[trigger] p[i]) && pq_has(v, p[i].id),
{
    reveal(pq_tried);
}

// =============================================================================
// The sweep
// =============================================================================

/// Of any number of tries: the entries left are of streams queued before.
pub proof fn lemma_tried_ids(v: Seq<SpecPending>, p: Seq<SpecPending>, t: int)
    requires
        pq_tried(v, p, t),
    ensures
        forall|i: int| 0 <= i < p.len() ==> pq_has(v, (#[trigger] p[i]).id),
{
    reveal(pq_tried);
}

/// The entry of a stream reset already leaves the queue: nothing of it is owed (`tx_match`).
pub proof fn lemma_tx_swept(c: SpecConn, h: SpecH3, es: Option<Streams>, p0: Seq<SpecPending>, p1: Seq<SpecPending>, em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>, id: u64)
    requires
        id != 3,
        c.streams.streams matches Some(s) && s.send_reset(id),
        h3s_tx_all(c, h, es, p0, em, bt, ex),
        !pq_has(p1, id),
        forall|x: u64| x != id ==> #[trigger] pq_has(p1, x) == pq_has(p0, x),
        forall|x: u64| x != id && fin_waits(p0, x) ==> #[trigger] fin_waits(p1, x),
        forall|i: int| 0 <= i < p1.len() ==> p0.contains(#[trigger] p1[i]),
    ensures
        h3s_tx_all(c, h, es, p1, em, bt, ex),
{
    reveal(h3s_tx_all);
    let s = c.streams.streams->0;
    assert forall|x: u64| #[trigger] tx_one(c, h, es, p1, em, bt, ex, x) by {
        assert(tx_one(c, h, es, p0, em, bt, ex, x));
        if x != id {
            assert(pq_has(p1, x) == pq_has(p0, x));
        }
        assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x implies exists|j: int|
            0 <= j < p0.len() && p0[j] == p1[i] by {
            assert(p0.contains(p1[i]));
        }
        if em.at(x).len() <= VARINT_MAX {
            assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x implies tx_entry(s, em.at(x), p1[i]) by {
                let j = choose|j: int| 0 <= j < p0.len() && p0[j] == p1[i];
                assert(tx_entry(s, em.at(x), p0[j]));
            }
        }
    }
}

/// What the transport says of a queued request stream's sending part (`stream_was_reset`) is whether it was reset.
pub proof fn lemma_swept_ask(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, i: int)
    requires
        h3s_link(c, es),
        h3s_pend_ok(c, h, es, p),
        h3s_tx_all(c, h, es, p, em, Seq::empty(), None),
        0 <= i < p.len(),
        p[i].id % 4 == 0,
    ensures
        c.streams.streams matches Some(s) ==> s.part_reset(p[i].id) == s.send_reset(p[i].id),
{
    if let Some(s) = c.streams.streams {
        let id = p[i].id;
        assert(h3s_entry_ok(c, h, es, p[i].id, p[i].data.len()));
        reveal(h3s_tx_all);
        assert(tx_one(c, h, es, p, em, Seq::empty(), None, id));
        assert(pq_has(p, id));
        s.lemma_removed_released();
        crate::streams::lemma_reset_flag(s, id);
    }
}

} // verus!
