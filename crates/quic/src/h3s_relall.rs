//! Ruling H3W-R18a: the glue's release invariant (a `wf` conjunct). Every peer stream h3 has let go of, whose
//! receiving part ended with no event of it left (held by the connection, or in the batch `bt` being fed), and with
//! no write of it queued, has been handed back to the transport, so its stream credit returns (RFC 9000 §4.6). The
//! local catches (`release_fed`, `release_done`) are each one call's ensures; this states it across calls. `ex` is the
//! one stream whose release the current step still owes (the fed event's, or the entry `flush` just took out).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_view::SpecPending;
use crate::recv_stream::SpecStreamEvent;
use crate::streams::Streams;
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::api_spec::conn_ended::conn_ended;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_peer_inv, conn_poll_step, conn_release_step, streams_fresh};
#[cfg(verus_keep_ghost)]
use crate::h3s_g1::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_pend::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_tx::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_rxall::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_queue::*;
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{event_views, ends_stream, recv_events_ok};
#[cfg(verus_keep_ghost)]
use crate::streams::{ev_pushed, peer_rx, poll_steps, release_step, rx_event_id, rx_of, stop_id, stop_in};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_vocab::v_frame;

verus! {

/// Peer stream `x` is owed its release: the connection still has its streams, h3 no longer tracks `x`, its receiving
/// part ended with no event of it left, and no write of it is queued.
pub open spec fn h3s_owed(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    bt: Seq<SpecStreamEvent>,
    x: u64,
) -> bool {
    &&& x % 4 == 0 || x % 4 == 2
    &&& c.streams.streams is Some
    &&& h3s_drained(c, es, x)
    &&& rx_of(bt, x).len() == 0
    &&& !h3s_tracks(h, x)
    &&& !pq_has(p, x)
}

/// While h3 is open, a reset of our control stream (RFC 9000 §3.5: the client's STOP_SENDING is its only cause) is one h3 has yet to
/// be told of: its event is held, or in the batch `bt`. h3 closes when it is fed (RFC 9114 §6.2.1).
pub open spec fn stop_waits(c: SpecConn, h: SpecH3, bt: Seq<SpecStreamEvent>) -> bool {
    !h.v_closed() ==> (c.streams.streams matches Some(s) ==> (s.send_reset(3) ==> stop_in(bt, 3) || stop_in(event_views(c.streams.events), 3)))
}

/// While h3 is open, every stream owed its release but `ex` has it, and a stopped control stream is still to be told (`stop_waits`).
#[verifier::opaque]
pub open spec fn h3s_own_all(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    bt: Seq<SpecStreamEvent>,
    ex: Option<u64>,
) -> bool {
    &&& !h.v_closed() ==> forall|x: u64| #[trigger] h3s_owed(c, h, es, p, bt, x) && ex != Some(x) ==> es->0.is_released(x)
    &&& stop_waits(c, h, bt)
}

/// `stop_waits` read off the invariant.
pub proof fn lemma_stop_waits(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h3s_own_all(c, h, es, p, bt, ex),
    ensures
        stop_waits(c, h, bt),
{
    reveal(h3s_own_all);
}

/// Events pushed: those that waited wait on, and a reset of our control stream has its own.
proof fn lemma_stop_pushed(c0: SpecConn, c1: SpecConn, h: SpecH3, bt: Seq<SpecStreamEvent>)
    requires
        h3s_rx_step(c0, c1),
        stop_waits(c0, h, bt),
    ensures
        stop_waits(c1, h, bt),
{
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    let (v0, v1) = (event_views(c0.streams.events), event_views(c1.streams.events));
    assert(v1 == v0 + n);
    if stop_in(v0, 3) {
        let k = choose|k: int| 0 <= k < v0.len() && stop_id(#[trigger] v0[k]) == Some(3u64);
        assert(v1[k] == v0[k]);
    }
    if stop_in(n, 3) {
        let k = choose|k: int| 0 <= k < n.len() && stop_id(#[trigger] n[k]) == Some(3u64);
        assert(v1[v0.len() + k] == n[k]);
    }
}

/// Past the batch's first event, which is no `StopSending` of our control stream, or closed h3.
proof fn lemma_stop_skip(c: SpecConn, h: SpecH3, bt: Seq<SpecStreamEvent>)
    requires
        bt.len() > 0,
        stop_id(bt[0]) == Some(3u64) ==> h.v_closed(),
        stop_waits(c, h, bt),
    ensures
        stop_waits(c, h, bt.skip(1)),
{
    if !h.v_closed() && stop_in(bt, 3) {
        let k = choose|k: int| 0 <= k < bt.len() && stop_id(#[trigger] bt[k]) == Some(3u64);
        assert(bt.skip(1)[k - 1] == bt[k]);
    }
}

/// The glue's receive side: every stream owed its release has it, and h3 read the streams' bytes in order
/// (`h3s_rx_all`, master clause A).
pub open spec fn h3s_rel_all(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    bt: Seq<SpecStreamEvent>,
    ex: Option<u64>,
) -> bool {
    &&& h3s_own_all(c, h, es, p, bt, ex)
    &&& h3s_rx_all(c, h, es, bt, ex)
}

/// No streams yet: nothing owed, nothing read (`accept`).
proof fn lemma_ra_none(c: SpecConn, h: SpecH3, p: Seq<SpecPending>)
    requires
        h.v_highest_accepted() is None,
        c.streams.streams is None,
    ensures
        h3s_rel_all(c, h, None, p, Seq::empty(), None),
{
    reveal(h3s_own_all);
    lemma_rx_none(c, h, Seq::empty(), None);
}

/// An exemption only weakens it.
pub proof fn lemma_ra_ex(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_rel_all(c, h, es, p, bt, None),
    ensures
        h3s_own_all(c, h, es, p, bt, Some(id)),
        // Of the batch's first event, only once h3 took it (`lemma_rx_data`).
        h.v_closed() || bt.len() == 0 || rx_event_id(bt[0]) != Some(id) ==> h3s_rel_all(c, h, es, p, bt, Some(id)),
        forall|em: Emitted| h3s_tx_all(c, h, es, p, em, bt, None) ==> #[trigger] h3s_tx_all(c, h, es, p, em, bt, Some(id)),
{
    assert forall|em: Emitted| h3s_tx_all(c, h, es, p, em, bt, None) implies #[trigger] h3s_tx_all(c, h, es, p, em, bt, Some(id)) by {
        lemma_tx_ex(c, h, es, p, em, bt, id);
    }
    reveal(h3s_own_all);
    if h.v_closed() {
        lemma_rx_closed(c, h, es, bt, Some(id));
    } else if bt.len() == 0 || rx_event_id(bt[0]) != Some(id) {
        lemma_rx_ex(c, h, es, bt, id);
    }
}

/// The exempt stream is not owed, or released: no exemption.
pub proof fn lemma_ra_unex(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_own_all(c, h, es, p, bt, Some(id)),
        h3s_rx_all(c, h, es, bt, None) || (h3s_rx_all(c, h, es, bt, Some(id)) && (bt.len() == 0 || rx_event_id(bt[0]) != Some(id))),
        !h.v_closed() && h3s_owed(c, h, es, p, bt, id) ==> es->0.is_released(id),
    ensures
        h3s_rel_all(c, h, es, p, bt, None),
        tx_unex_ok(c, h, es, bt, id) ==> forall|em: Emitted| h3s_tx_all(c, h, es, p, em, bt, Some(id)) ==> #[trigger] h3s_tx_all(c, h, es, p, em, bt, None),
{
    if tx_unex_ok(c, h, es, bt, id) {
        assert forall|em: Emitted| h3s_tx_all(c, h, es, p, em, bt, Some(id)) implies #[trigger] h3s_tx_all(c, h, es, p, em, bt, None) by {
            lemma_tx_unex(c, h, es, p, em, bt, id);
        }
    }
    if !h3s_rx_all(c, h, es, bt, None) {
        lemma_rx_ex(c, h, es, bt, id);
    }
    reveal(h3s_own_all);
}

/// h3 let go only of streams still queued, or the exempt one.
pub proof fn lemma_ra_h3(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h3s_own_all(c, h0, es, p, bt, ex),
        h0.v_closed() ==> h1.v_closed(),
        forall|x: u64| #[trigger] h3s_tracks(h0, x) && !h3s_tracks(h1, x) && !h1.v_closed() ==> pq_has(p, x) || ex == Some(x),
    ensures
        h3s_own_all(c, h1, es, p, bt, ex),
{
    reveal(h3s_own_all);
    if !h1.v_closed() {
        assert forall|x: u64| #[trigger] h3s_owed(c, h1, es, p, bt, x) && ex != Some(x) implies es->0.is_released(x) by {
            if h3s_tracks(h0, x) {
            }
            assert(h3s_owed(c, h0, es, p, bt, x));
        }
    }
}

/// The queue lost only the exempt stream, or our own (not a peer's).
pub proof fn lemma_ra_pend(c: SpecConn, h: SpecH3, es: Option<Streams>, p0: Seq<SpecPending>, p1: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h3s_rel_all(c, h, es, p0, bt, ex),
        forall|x: u64| #[trigger] pq_has(p0, x) && !pq_has(p1, x) ==> ex == Some(x) || (x % 4 != 0 && x % 4 != 2),
    ensures
        h3s_rel_all(c, h, es, p1, bt, ex),
{
    reveal(h3s_own_all);
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] h3s_owed(c, h, es, p1, bt, x) && ex != Some(x) implies es->0.is_released(x) by {
            if pq_has(p0, x) {
            }
            assert(h3s_owed(c, h, es, p0, bt, x));
        }
    }
}

/// An op that leaves the streams alone.
pub proof fn lemma_ra_same(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        c1.streams == c0.streams,
        h3s_rel_all(c0, h, es, p, bt, ex),
    ensures
        h3s_rel_all(c1, h, es, p, bt, ex),
{
    lemma_rx_same(c0, c1, h, es, bt, ex);
    reveal(h3s_own_all);
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] h3s_owed(c1, h, es, p, bt, x) && ex != Some(x) implies es->0.is_released(x) by {
            assert(h3s_owed(c0, h, es, p, bt, x));
        }
    }
}

/// After a connection op (`h3s_rx_step`), a stream drained (with the streams still there) was drained before, and its
/// released bit is unchanged: its events only grow, and an event of it stays held until polled.
pub proof fn lemma_drained_back(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, x: u64)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        c1.streams.streams is Some,
        h3s_drained(c1, h3s_es_next(c0, c1, es), x),
    ensures
        c0.streams.streams is Some,
        h3s_drained(c0, es, x),
        es->0.is_released(x) == h3s_es_next(c0, c1, es)->0.is_released(x),
{
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    let v0 = event_views(c0.streams.events);
    let v1 = event_views(c1.streams.events);
    lemma_rx_of_add(v0, n, x);
    assert(v1 == v0 + n);
    assert(rx_of(v1, x).len() == 0);
    assert(rx_of(n, x).len() == 0 && rx_of(v0, x).len() == 0);
    let s1 = c1.streams.streams->0;
    s1.lemma_rx_history();
    match c0.streams.streams {
        Some(s0) => {
            assert(es == Some(s0));
            assert(peer_rx(s0, s1, n));
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x));
            assert(s1.rx_spec(x).events =~= s0.rx_spec(x).events);
            lemma_ended_same(s0, s1, x);
        },
        None => {
            if es is Some {
                assert(conn_ended(c0));
                assert(c0.v_phase_spec() is Open);
                assert(false);
            } else {
                let s = choose|s: Streams| streams_fresh(s) && #[trigger] peer_rx(s, s1, n);
                assert(s1.rx_spec(x).events == s.rx_spec(x).events + rx_of(n, x));
                assert(s1.rx_spec(x).events.len() == 0);
                assert(recv_events_ok(s1.rx_spec(x).events, x));
                assert(!s1.rx_ended(x));
            }
        },
    }
}

/// A connection op (`h3s_rx_step`) keeps it.
pub proof fn lemma_ra_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        h3s_rel_all(c0, h, es, p, bt, ex),
    ensures
        h3s_rel_all(c1, h, h3s_es_next(c0, c1, es), p, bt, ex),
{
    lemma_rx_step(c0, c1, h, es, bt, ex);
    reveal(h3s_own_all);
    lemma_stop_pushed(c0, c1, h, bt);
    let es1 = h3s_es_next(c0, c1, es);
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] h3s_owed(c1, h, es1, p, bt, x) && ex != Some(x) implies es1->0.is_released(x) by {
            lemma_drained_back(c0, c1, h, es, x);
            assert(h3s_owed(c0, h, es, p, bt, x));
        }
    }
}

/// `poll_stream_events` moves the held events into the batch `pump` feeds (`conn_poll_step`): a stream owed now, the
/// batch included, was owed before with no batch, and its released bit is unchanged.
pub proof fn lemma_ra_poll(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        h3s_link(c0, es),
        conn_poll_step(c0, c1),
        c1.streams.events.len() == 0,
        h3s_rel_all(c0, h, es, p, Seq::empty(), None),
    ensures
        h3s_rel_all(c1, h, h3s_es_next(c0, c1, es), p, event_views(c0.streams.events), None),
{
    lemma_rx_poll(c0, c1, h, es);
    reveal(h3s_own_all);
    let es1 = h3s_es_next(c0, c1, es);
    let v0 = event_views(c0.streams.events);
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        assert(poll_steps(s0, s1, v0));
        assert(s1.send_reset(3) ==> s0.send_reset(3));
    }
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] h3s_owed(c1, h, es1, p, v0, x) && None::<u64> != Some(x) implies es1->0.is_released(
            x,
        ) by {
            lemma_poll_same(c0, c1, es, x);
            assert(c0.streams.streams is Some);
            assert(rx_of(Seq::<SpecStreamEvent>::empty(), x) =~= Seq::<SpecStreamEvent>::empty());
            assert(h3s_owed(c0, h, es, p, Seq::empty(), x));
        }
    }
}

/// Past the batch's head event, which is the exempt stream's (or no receive event): others keep their events.
pub proof fn lemma_ra_skip(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, rk: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        rk.len() > 0,
        rx_event_id(rk[0]) is Some ==> rx_event_id(rk[0]) == ex,
        stop_id(rk[0]) == Some(3u64) ==> h.v_closed(),
        h3s_rel_all(c, h, es, p, rk, ex),
    ensures
        h3s_own_all(c, h, es, p, rk.skip(1), ex),
        h3s_rx_all(c, h, es, rk.skip(1), None),
        forall|em: Emitted| h3s_tx_all(c, h, es, p, em, rk, ex) ==> #[trigger] h3s_tx_all(c, h, es, p, em, rk.skip(1), ex),
{
    assert forall|em: Emitted| h3s_tx_all(c, h, es, p, em, rk, ex) implies #[trigger] h3s_tx_all(c, h, es, p, em, rk.skip(1), ex) by {
        lemma_tx_skip(c, h, es, p, em, rk, ex);
    }
    lemma_rx_skip(c, h, es, rk, ex);
    reveal(h3s_own_all);
    lemma_stop_skip(c, h, rk);
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] h3s_owed(c, h, es, p, rk.skip(1), x) && ex != Some(x) implies es->0.is_released(x) by {
            lemma_rx_of_skip(rk, x);
            assert(h3s_owed(c, h, es, p, rk, x));
        }
    }
}

/// A non-terminal receive event of `id` heads the batch: `id` is not drained past it (its terminal event, if it
/// ended, is later in the batch, the batch being a suffix of its history).
pub proof fn lemma_ra_nonterm(c: SpecConn, es: Option<Streams>, rk: Seq<SpecStreamEvent>, id: u64)
    requires
        rk.len() > 0,
        rx_event_id(rk[0]) == Some(id),
        !ends_stream(rk[0]),
        h3s_batch_ok(es, rk),
        es matches Some(s) ==> s.wf(),
    ensures
        !(h3s_drained(c, es, id) && rx_of(rk.skip(1), id).len() == 0),
{
    if h3s_drained(c, es, id) && rx_of(rk.skip(1), id).len() == 0 {
        let s = es->0;
        s.lemma_rx_history();
        let e = rk[0];
        assert(rk =~= seq![e] + rk.skip(1));
        lemma_rx_of_add(seq![e], rk.skip(1), id);
        reveal_with_fuel(rx_of, 2);
        assert(seq![e].drop_last() =~= Seq::<SpecStreamEvent>::empty());
        assert(rx_of(seq![e], id) =~= seq![e]);
        assert(rx_of(rk, id) =~= seq![e]);
        assert(h3s_suf_one(s, rk, id));
        let hh = s.rx_spec(id).events;
        assert(recv_events_ok(hh, id));
        assert(hh.subrange(hh.len() - 1, hh.len() as int) == seq![e]);
        assert(hh.last() == hh.subrange(hh.len() - 1, hh.len() as int)[0]);
        assert(ends_stream(hh.last()));
    }
}

/// The exempt stream released (its receiving part ended): no exemption left. Nothing else moves.
pub proof fn lemma_ra_release(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        conn_release_step(c0, c1, id),
        c1.streams.events == c0.streams.events,
        h3s_link(c0, es),
        conn_peer_inv(c1),
        h3s_own_all(c0, h, es, p, bt, Some(id)),
        h3s_rx_all(c0, h, es, bt, None) || (h3s_rx_all(c0, h, es, bt, Some(id)) && (bt.len() == 0 || rx_event_id(bt[0]) != Some(id))),
        c0.streams.streams is Some && (id % 4 == 0 || id % 4 == 2) ==> es->0.rx_ended(id),
    ensures
        h3s_rel_all(c1, h, h3s_es_next(c0, c1, es), p, bt, None),
        (id % 4 == 0 ==> h3s_drained(c0, es, id) && rx_of(bt, id).len() == 0) ==> forall|em: Emitted| h3s_tx_all(c0, h, es, p, em, bt, Some(id)) ==> #[trigger] h3s_tx_all(c1, h, h3s_es_next(c0, c1, es), p, em, bt, None),
{
    if (id % 4 == 0 ==> h3s_drained(c0, es, id) && rx_of(bt, id).len() == 0) {
        assert forall|em: Emitted| h3s_tx_all(c0, h, es, p, em, bt, Some(id)) implies #[trigger] h3s_tx_all(c1, h, h3s_es_next(c0, c1, es), p, em, bt, None) by {
            lemma_tx_release(c0, c1, h, es, p, em, bt, id);
        }
    }
    if !h3s_rx_all(c0, h, es, bt, None) {
        lemma_rx_ex(c0, h, es, bt, id);
    }
    lemma_rx_release(c0, c1, h, es, bt, id);
    reveal(h3s_own_all);
    let es1 = h3s_es_next(c0, c1, es);
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        assert(release_step(s0, s1, id));
        assert(s1.send_reset(3) ==> s0.send_reset(3));
    }
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] h3s_owed(c1, h, es1, p, bt, x) && None::<u64> != Some(x) implies es1->0.is_released(x) by {
            let s0 = c0.streams.streams->0;
            let s1 = c1.streams.streams->0;
            assert(release_step(s0, s1, id));
            assert(es1 == Some(s1));
            s0.lemma_rx_history();
            s1.lemma_rx_history();
            s0.lemma_removed_released();
            if x != id {
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
                lemma_ended_same(s0, s1, x);
                assert(h3s_owed(c0, h, es, p, bt, x));
            } else {
                assert(s1.is_released(id));
            }
        }
    }
}

/// `accept`: before the first op there are no streams (`es` None), so nothing is owed; the op keeps it.
pub proof fn lemma_ra_accept(c0: SpecConn, c1: SpecConn, h: SpecH3, p: Seq<SpecPending>)
    requires
        h3s_es_inv(c0, h, None),
        h.v_highest_accepted() is None,
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
    ensures
        h3s_es_inv(c1, h, h3s_es_next(c0, c1, None)),
        h3s_rel_all(c1, h, h3s_es_next(c0, c1, None), p, Seq::empty(), None),
{
    lemma_es_step(c0, c1, h, None);
    lemma_ra_none(c0, h, p);
    lemma_ra_step(c0, c1, h, None, p, Seq::empty(), None);
}

/// h3 moved only stream `id` (`v_frame`): the others it tracks, it still tracks.
pub proof fn lemma_ra_frame(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_own_all(c, h0, es, p, bt, Some(id)),
        v_frame(h0, h1, Some(id)),
        h0.v_closed() ==> h1.v_closed(),
    ensures
        h3s_own_all(c, h1, es, p, bt, Some(id)),
{
    assert forall|x: u64| #[trigger] h3s_tracks(h0, x) && !h3s_tracks(h1, x) && !h1.v_closed() implies pq_has(p, x) || Some(id) == Some(x) by {
        if x != id {
            assert(h1.v_req_state(x) == h0.v_req_state(x) && h1.v_uni_known(x) == h0.v_uni_known(x));
        }
    }
    lemma_ra_h3(c, h0, h1, es, p, bt, Some(id));
}

/// The queue moved its front entry to the back: the same streams are queued.
pub proof fn lemma_ra_rotated(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, off: nat, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        p.len() > 0,
        h3s_rel_all(c, h, es, p, bt, ex),
    ensures
        h3s_rel_all(c, h, es, pq_rotated(p, off), bt, ex),
{
    let q = pq_rotated(p, off);
    assert forall|x: u64| #[trigger] pq_has(p, x) && !pq_has(q, x) implies ex == Some(x) || (x % 4 != 0 && x % 4 != 2) by {
        let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == x;
        if k == 0 {
            assert(q[q.len() - 1].id == x);
        } else {
            assert(q[k - 1] == p[k]);
        }
    }
    lemma_ra_pend(c, h, es, p, q, bt, ex);
}

/// The queue took entry `i` out (`pq_swapped`): only its stream left.
pub proof fn lemma_ra_swapped(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, q: Seq<SpecPending>, i: int, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        0 <= i < p.len(),
        pq_swapped(p, q, i),
        ex == Some(p[i].id),
        h3s_rel_all(c, h, es, p, bt, ex),
    ensures
        h3s_rel_all(c, h, es, q, bt, ex),
{
    assert forall|x: u64| #[trigger] pq_has(p, x) && !pq_has(q, x) implies ex == Some(x) || (x % 4 != 0 && x % 4 != 2) by {
        let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == x;
        if k != i {
            let j = if k == p.len() - 1 { i } else { k };
            assert(q[j] == p[k]);
        }
    }
    lemma_ra_pend(c, h, es, p, q, bt, ex);
}

/// The stream an event is of.
pub open spec fn h3s_ev_id(e: SpecStreamEvent) -> u64 {
    match e {
        SpecStreamEvent::Data { id, .. } => id,
        SpecStreamEvent::Reset { id, .. } => id,
        SpecStreamEvent::StopSending { id, .. } => id,
    }
}

/// The queue's front entry taken out: only its stream left (it is the exempt one, or ours).
pub proof fn lemma_ra_pop(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        p.len() > 0,
        ex == Some(p[0].id) || (p[0].id % 4 != 0 && p[0].id % 4 != 2),
        h3s_rel_all(c, h, es, p, bt, ex),
    ensures
        h3s_rel_all(c, h, es, p.skip(1), bt, ex),
{
    let q = p.skip(1);
    assert forall|x: u64| #[trigger] pq_has(p, x) && !pq_has(q, x) implies ex == Some(x) || (x % 4 != 0 && x % 4 != 2) by {
        let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == x;
        if k > 0 {
            assert(q[k - 1] == p[k]);
        }
    }
    lemma_ra_pend(c, h, es, p, q, bt, ex);
}

/// A push: every stream queued stays queued.
pub proof fn lemma_ra_push(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, e: SpecPending, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h3s_rel_all(c, h, es, p, bt, ex),
    ensures
        h3s_rel_all(c, h, es, p.push(e), bt, ex),
{
    let q = p.push(e);
    assert forall|x: u64| #[trigger] pq_has(p, x) && !pq_has(q, x) implies ex == Some(x) || (x % 4 != 0 && x % 4 != 2) by {
        let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == x;
        assert(q[k] == p[k]);
    }
    lemma_ra_pend(c, h, es, p, q, bt, ex);
}

/// The exempt stream is queued: no exemption.
pub proof fn lemma_ra_queued(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_own_all(c, h, es, p, bt, Some(id)),
        h3s_rx_all(c, h, es, bt, None) || (h3s_rx_all(c, h, es, bt, Some(id)) && (bt.len() == 0 || rx_event_id(bt[0]) != Some(id))),
        pq_has(p, id),
    ensures
        h3s_rel_all(c, h, es, p, bt, None),
        tx_unex_ok(c, h, es, bt, id) ==> forall|em: Emitted| h3s_tx_all(c, h, es, p, em, bt, Some(id)) ==> #[trigger] h3s_tx_all(c, h, es, p, em, bt, None),
{
    if tx_unex_ok(c, h, es, bt, id) {
        assert forall|em: Emitted| h3s_tx_all(c, h, es, p, em, bt, Some(id)) implies #[trigger] h3s_tx_all(c, h, es, p, em, bt, None) by {
            lemma_tx_unex(c, h, es, p, em, bt, id);
        }
    }
    lemma_ra_unex(c, h, es, p, bt, id);
}

/// h3 moved only stream `id`, and if it tracked `id` it still does: as before the step, no exemption.
pub proof fn lemma_ra_keep_id(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_own_all(c, h0, es, p, bt, None),
        h3s_own_all(c, h1, es, p, bt, Some(id)),
        h3s_rx_all(c, h1, es, bt, None) || (h3s_rx_all(c, h1, es, bt, Some(id)) && (bt.len() == 0 || rx_event_id(bt[0]) != Some(id))),
        h0.v_closed() ==> h1.v_closed(),
        !h1.v_closed() && (id % 4 == 0 || id % 4 == 2) ==> (h3s_tracks(h0, id) ==> h3s_tracks(h1, id)),
    ensures
        h3s_rel_all(c, h1, es, p, bt, None),
{
    reveal(h3s_own_all);
    if !h1.v_closed() && h3s_owed(c, h1, es, p, bt, id) {
        assert(h3s_owed(c, h0, es, p, bt, id));
    }
    lemma_ra_unex(c, h1, es, p, bt, id);
}

/// Entry `i`'s data replaced, its stream kept: the same streams are queued.
pub proof fn lemma_ra_set(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, i: int, e: SpecPending, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        0 <= i < p.len(),
        e.id == p[i].id,
        h3s_rel_all(c, h, es, p, bt, ex),
    ensures
        h3s_rel_all(c, h, es, p.update(i, e), bt, ex),
{
    let q = p.update(i, e);
    assert forall|x: u64| #[trigger] pq_has(p, x) && !pq_has(q, x) implies ex == Some(x) || (x % 4 != 0 && x % 4 != 2) by {
        let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == x;
        assert(q[k].id == p[k].id);
    }
    lemma_ra_pend(c, h, es, p, q, bt, ex);
}

} // verus!
