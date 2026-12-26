//! A request leaves the application once: a request stream whose bytes carry a whole request (RFC 9114 §4.1) and that h3 does not
//! let the application answer is never answerable again (`h3s_once`), whatever the client sends: h3 lets go of a stream only at
//! its end, past which the connection hands it no byte. Proved from the pump's own trace of h3's calls (`h3s_run`). Proof only.
//!
//! The server's bound on the requests answered before one waiting (`Duty::Reply`, crates/shell soon.rs) counts with it: the
//! streams that can still be answered first only become fewer.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_rx::{conn_dropped, conn_rx};
use crate::conn::{conn_peer_inv, v_peer_room};
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_closes::*;
use crate::api_spec::h3s_ensures::*;
use crate::api_spec::h3s_view::SpecH3Server;
use crate::h3_server_api::{h3s_held_at, h3s_held_ok, h3s_shut_ok};
use crate::h3s_ans::{heard_after, lemma_talked_refl};
use crate::h3s_pend::*;
use crate::h3s_rxall::*;
use crate::recv_stream::{data_of, ends_stream, event_views, recv_event_ok, recv_events_ok, recv_inv, SpecStreamEvent};
use crate::streams::{local_streams_max, rx_event_id, rx_of, MAX_LOCAL_STREAMS};
use h3::api_spec::h3_glue::{h3_head_ok, h3_head_one};
use h3::api_spec::h3_silent::h3_unasked;
use h3::api_spec::h3_step::*;
use h3::api_spec::h3_view::SpecH3;
use h3::api_spec::h3_vocab::{v_frame, v_rejected_id, v_req_call, v_req_fed, v_state_before};
use h3::conn::Output;
use h3::req_head::{lemma_request_head_stays, rfc_request_head};

verus! {

/// The bytes of request stream `y` carry a request, and h3 does not let the application answer it (any more).
pub open spec fn h3s_gone(v: SpecH3Server, y: u64) -> bool {
    rfc_request_head(v.v_heard(y)) is Some && !v.h3.v_req_answerable(y)
}

/// The bytes of stream `y` carry a request.
pub open spec fn h3s_asks(v: SpecH3Server, y: u64) -> bool {
    rfc_request_head(v.v_heard(y)) is Some
}

/// Over calls that leave the connection open, a request that came stays, and one gone stays gone.
#[verifier::opaque]
pub open spec fn h3s_once(o: SpecH3Server, n: SpecH3Server) -> bool {
    n.conn.v_phase_spec() is Open ==> {
        &&& forall|y: u64| y % 4 == 0 && h3s_gone(o, y) ==> #[trigger] h3s_gone(n, y)
        &&& forall|y: u64| y % 4 == 0 && h3s_asks(o, y) ==> #[trigger] h3s_asks(n, y)
    }
}

/// h3 on request stream `y`, gone, once it was fed the receive events `f`.
spec fn once_at(h: SpecH3, f: Seq<SpecStreamEvent>, y: u64) -> bool {
    !h.v_closed() ==> {
        &&& !h.v_req_answerable(y)
        &&& h.v_req_receiving(y) ==> h.v_req_state(y)->0.head
        &&& h.v_req_known(y) && h.v_req_state(y)->0.fin_seen ==> rx_over(f)
        &&& !h.v_req_known(y) ==> rx_over(f) || v_rejected_id(h, y)
    }
}

/// One call of the pump's.
#[verifier::spinoff_prover]
proof fn lemma_once_call(h0: SpecH3, h1: SpecH3, e: SpecStreamEvent, o: Seq<Output>, f0: Seq<SpecStreamEvent>, f1: Seq<SpecStreamEvent>, y: u64)
    requires
        h3_call(h0, h1, e, o),
        y % 4 == 0,
        once_at(h0, f0, y),
        if rx_event_id(e) == Some(y) { f1 == f0.push(e) && !rx_over(f0) } else { f1 == f0 },
    ensures
        once_at(h1, f1, y),
{
    reveal(h3_call);
    reveal(h3s_let_go);
    if !h0.v_closed() && !h1.v_closed() {
        assert(v_rejected_id(h1, y) == v_rejected_id(h0, y));
        match e {
            SpecStreamEvent::Data { id, data, fin } => {
                if id == y {
                    assert(f1.last() == e);
                    let a = h3::conn::added(Seq::empty(), o);
                    assert(v_req_call(h0, h1, id, data, fin, a));
                    if h0.v_req_receiving(y) {
                        assert(v_req_fed(h0, h1, id, data, fin, a));
                    }
                } else {
                    assert(h1.v_req_state(y) == h0.v_req_state(y));
                }
            },
            SpecStreamEvent::Reset { id, .. } => {
                if id == y {
                    assert(f1.last() == e);
                } else {
                    assert(h1.v_req_state(y) == h0.v_req_state(y));
                }
            },
            SpecStreamEvent::StopSending { id, .. } => {
                if id != y {
                    assert(h1.v_req_state(y) == h0.v_req_state(y));
                }
            },
        }
    }
}

/// The first `k` of the pump's calls, of which `y`'s receive events are `ev`'s from `b` on.
proof fn lemma_once_calls(hs: Seq<SpecH3>, evs: Seq<SpecStreamEvent>, os: Seq<Seq<Output>>, ev: Seq<SpecStreamEvent>, b: int, y: u64, k: int)
    requires
        h3_calls(hs, evs, os),
        y % 4 == 0,
        recv_events_ok(ev, y),
        0 <= b <= ev.len(),
        ev.skip(b) == rx_of(evs, y),
        once_at(hs[0], ev.take(b), y),
        0 <= k <= evs.len(),
    ensures
        rx_of(evs.take(k), y).len() <= rx_of(evs, y).len(),
        once_at(hs[k], ev.take(b + rx_of(evs.take(k), y).len()), y),
    decreases k,
{
    if k == 0 {
        assert(evs.take(0) =~= Seq::<SpecStreamEvent>::empty());
        assert(rx_of(evs.take(0), y) =~= Seq::<SpecStreamEvent>::empty());
    } else {
        lemma_once_calls(hs, evs, os, ev, b, y, k - 1);
        let e = evs[k - 1];
        let (p, q) = (rx_of(evs.take(k - 1), y), rx_of(evs.take(k), y));
        assert(evs.take(k).drop_last() =~= evs.take(k - 1));
        assert(evs.take(k).last() == e);
        crate::h3s_g1::lemma_rx_of_add(evs.take(k), evs.skip(k), y);
        assert(evs.take(k) + evs.skip(k) =~= evs);
        let (f0, f1) = (ev.take(b + p.len()), ev.take(b + q.len()));
        assert(h3_call(hs[k - 1], hs[k - 1 + 1], evs[k - 1], os[k - 1]));
        if rx_event_id(e) == Some(y) {
            assert(q =~= p.push(e));
            assert(ev.skip(b)[p.len() as int] == q[p.len() as int]);
            assert(ev[b + p.len()] == e);
            assert(f1 =~= f0.push(e));
            if rx_over(f0) {
                assert(f0.last() == ev[b + p.len() - 1]);
                assert(recv_event_ok(ev[b + p.len() - 1], y, false));
            }
        } else {
            assert(q =~= p);
        }
        lemma_once_call(hs[k - 1], hs[k], e, os[k - 1], f0, f1, y);
    }
}

/// Before the pump: stream `y`, gone, as h3 has it and as the connection fed it.
#[verifier::spinoff_prover]
proof fn lemma_once_from(o: SpecH3Server, y: u64)
    requires
        o.conn.v_phase_spec() is Open,
        !o.h3.v_closed(),
        h3_head_ok(o.h3),
        h3s_rx_ok(o),
        h3s_held_on(o),
        y % 4 == 0,
        h3s_gone(o, y),
    ensures
        ({
            let ev = conn_rx(o.conn, y).events;
            let b = ev.len() - rx_of(event_views(o.conn.v_events_spec()), y).len();
            &&& recv_events_ok(ev, y)
            &&& 0 <= b
            &&& ev.skip(b) == rx_of(event_views(o.conn.v_events_spec()), y)
            &&& once_at(o.h3, ev.take(b), y)
        }),
{
    reveal(h3s_held_on);
    reveal(h3s_rx_ok);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(o.conn);
    assert(held_on(o, y));
    let ev = conn_rx(o.conn, y).events;
    let b = ev.len() - rx_of(event_views(o.conn.v_events_spec()), y).len();
    let f = ev.take(b);
    if f.len() == 0 {
        assert(o.v_heard(y) =~= Seq::<u8>::empty());
        reveal(rfc_request_head);
        assert(false);
    }
    let s = o.conn.streams.streams->0;
    assert(h3s_read_on(o, s, y));
    assert(rx_of(Seq::<SpecStreamEvent>::empty(), y) =~= Seq::<SpecStreamEvent>::empty());
    assert(rx_h3(o.h3, f, y));
    if o.h3.v_req_receiving(y) {
        assert(h3_head_one(o.h3, y));
    }
}

/// The pump: what it feeds h3 brings back no request gone.
#[verifier::spinoff_prover]
pub proof fn lemma_once_pump(o: SpecH3Server, n: SpecH3Server)
    requires
        h3_head_ok(o.h3),
        h3s_rx_ok(o),
        !(o.h3.v_closed() && o.conn.v_phase_spec() is Open),
        n.h3.v_closed() ==> !(n.conn.v_phase_spec() is Open),
        n.conn.v_phase_spec() is Open ==> o.conn.v_phase_spec() is Open,
        h3s_pump_closes(o, n),
        h3s_talked(o.emitted, o.heard, n.emitted, n.heard),
        !n.started ==> n.h3 == o.h3,
    ensures
        h3s_once(o, n),
{
    reveal(h3s_once);
    reveal(h3s_pump_closes);
    reveal(h3s_run);
    if n.conn.v_phase_spec() is Open {
        assert forall|y: u64| y % 4 == 0 && h3s_asks(o, y) implies #[trigger] h3s_asks(n, y) by {
            lemma_heard_stays(o, n, y);
        }
        assert forall|y: u64| y % 4 == 0 && h3s_gone(o, y) implies #[trigger] h3s_gone(n, y) by {
            lemma_heard_stays(o, n, y);
            if n.started {
                let evs = event_views(o.v_conn_spec().v_events_spec());
                let h = choose|h: SpecH3| #[trigger] h3s_pump_from(o, h) && h3s_run(h, evs, n.h3, o.conn, n.conn);
                let (hs, os) = choose|hs: Seq<SpecH3>, os: Seq<Seq<Output>>| #[trigger] h3s_run_by(h, evs, n.h3, o.conn, n.conn, hs, os);
                lemma_once_from(o, y);
                let ev = conn_rx(o.conn, y).events;
                let b = ev.len() - rx_of(evs, y).len();
                assert(once_at(h, ev.take(b), y)) by {
                    if !o.started {
                        let u = choose|u: Seq<Output>| #[trigger] h3_step_start(o.h3, h, Seq::empty(), u);
                        assert(h.v_req_state(y) == o.h3.v_req_state(y));
                    }
                }
                lemma_once_calls(hs, evs, os, ev, b, y, evs.len() as int);
                assert(hs.last() == hs[evs.len() as int]);
            }
        }
    }
}

/// The request a stream's bytes carry stays as more are heard.
pub proof fn lemma_heard_stays(o: SpecH3Server, n: SpecH3Server, y: u64)
    requires
        y % 4 == 0,
        h3s_talked(o.emitted, o.heard, n.emitted, n.heard),
        rfc_request_head(o.v_heard(y)) is Some,
    ensures
        rfc_request_head(n.v_heard(y)) == rfc_request_head(o.v_heard(y)),
{
    reveal(h3s_talked);
    let (a, b) = (o.v_heard(y), n.v_heard(y));
    assert(h3s_talk_one((o.emitted)(y), (o.heard)(y), (n.emitted)(y), (n.heard)(y)));
    lemma_request_head_stays(a, b.skip(a.len() as int));
    assert(a + b.skip(a.len() as int) =~= b);
}

/// Nothing heard, and no request made answerable.
pub proof fn lemma_once_same(o: SpecH3Server, n: SpecH3Server)
    requires
        n.heard == o.heard,
        n.conn.v_phase_spec() is Open ==> forall|y: u64| #[trigger] n.h3.v_req_answerable(y) ==> o.h3.v_req_answerable(y),
    ensures
        h3s_once(o, n),
{
    reveal(h3s_once);
    if n.conn.v_phase_spec() is Open {
        assert forall|y: u64| y % 4 == 0 && h3s_gone(o, y) implies #[trigger] h3s_gone(n, y) by {
            assert(n.v_heard(y) == o.v_heard(y));
        }
        assert forall|y: u64| y % 4 == 0 && h3s_asks(o, y) implies #[trigger] h3s_asks(n, y) by {
            assert(n.v_heard(y) == o.v_heard(y));
        }
    }
}

/// Nothing heard, and the requests held stay.
pub proof fn lemma_once_held(o: SpecH3Server, n: SpecH3Server)
    requires
        n.heard == o.heard,
        n.held == o.held,
        n.h3.v_closed() == o.h3.v_closed(),
        h3s_held_at(o.h3, o.held, None),
        h3s_held_at(n.h3, n.held, None),
        h3s_shut_ok(n),
    ensures
        h3s_once(o, n),
{
    reveal(h3s_held_at);
    if n.conn.v_phase_spec() is Open {
        assert forall|y: u64| #[trigger] n.h3.v_req_answerable(y) implies o.h3.v_req_answerable(y) by {
            assert(o.held.contains_key(y));
        }
    }
    lemma_once_same(o, n);
}

pub proof fn lemma_once_trans(a: SpecH3Server, b: SpecH3Server, c: SpecH3Server)
    requires
        h3s_once(a, b),
        h3s_once(b, c),
        c.conn.v_phase_spec() is Open ==> b.conn.v_phase_spec() is Open,
    ensures
        h3s_once(a, c),
{
    reveal(h3s_once);
    if c.conn.v_phase_spec() is Open {
        assert forall|y: u64| y % 4 == 0 && h3s_gone(a, y) implies #[trigger] h3s_gone(c, y) by {
            assert(h3s_gone(b, y));
        }
        assert forall|y: u64| y % 4 == 0 && h3s_asks(a, y) implies #[trigger] h3s_asks(c, y) by {
            assert(h3s_asks(b, y));
        }
    }
}

// =====================================================================================================================
// The requests that may be answered before one held
// =====================================================================================================================

/// An open connection still holds the streams of the requests held for the application, whose bytes carry them.
#[verifier::opaque]
pub open spec fn h3s_roomed(v: SpecH3Server) -> bool {
    !v.h3.v_closed() && v.conn.v_phase_spec() is Open ==> forall|x: u64| #[trigger] v.held.contains_key(x) ==> {
        &&& x % 4 == 0 && h3s_asks(v, x)
        &&& v.conn.streams.streams matches Some(s) && s.peer_room(true).contains(x)
    }
}

pub proof fn lemma_roomed_none(v: SpecH3Server)
    requires
        forall|x: u64| !#[trigger] v.held.contains_key(x),
    ensures
        h3s_roomed(v),
{
    reveal(h3s_roomed);
}

/// The request streams that may still be answered before request `id`, held: of a smaller ID, open or still to be opened, and
/// their request not gone.
pub open spec fn h3s_ahead(v: SpecH3Server, id: u64) -> Set<u64> {
    v_peer_room(v.conn, true).filter(|y: u64| y < id && !h3s_gone(v, y))
}

/// They are never more than the request streams a client may have open at once (RFC 9000 §4.6).
pub proof fn lemma_ahead_max(v: SpecH3Server, id: u64)
    requires
        conn_peer_inv(v.conn),
    ensures
        h3s_ahead(v, id).finite(),
        h3s_ahead(v, id).len() <= MAX_LOCAL_STREAMS,
{
    crate::conn::lemma_v_peer_open_le_limit(v.conn);
    let room = v_peer_room(v.conn, true);
    assert(room.len() <= local_streams_max(true));
    assert(h3s_ahead(v, id).subset_of(room));
    vstd::set_lib::lemma_len_subset(h3s_ahead(v, id), room);
}

/// A request held by an open connection: the application may answer it, and its stream was not dropped.
pub proof fn lemma_held_waits(v: SpecH3Server, y: u64)
    requires
        h3s_held_ok(v),
        v.conn.v_phase_spec() is Open,
        v.held.contains_key(y),
    ensures
        !v.h3.v_closed(),
        y % 4 == 0 && h3s_asks(v, y) && !h3s_gone(v, y),
        v.conn.streams.streams is Some && !conn_dropped(v.conn, y),
        v.started,
{
    reveal(h3s_roomed);
    reveal(h3s_held_at);
    let s = v.conn.streams.streams->0;
    s.lemma_room_kept(y);
    assert(v.h3.v_req_answerable(y));
    assert(v.h3.v_req_known(y));
}

/// A request that came and is not gone is held.
pub proof fn lemma_waits_held(v: SpecH3Server, y: u64)
    requires
        h3s_held_ok(v),
        v.conn.v_phase_spec() is Open,
        h3s_asks(v, y) && !h3s_gone(v, y),
    ensures
        v.held.contains_key(y),
{
    reveal(h3s_held_at);
}

/// Request `y`, of a smaller ID than `id`, could still be answered at `o`, and is gone at `n`.
pub open spec fn h3s_passed(o: SpecH3Server, n: SpecH3Server, id: u64, y: u64) -> bool {
    y < id && y % 4 == 0 && !h3s_gone(o, y) && !conn_dropped(o.conn, y) && h3s_gone(n, y)
}

/// Over calls that keep `id` held they only become fewer, and `y`, once gone, is none of them.
#[verifier::spinoff_prover]
pub proof fn lemma_ahead_fell(o: SpecH3Server, n: SpecH3Server, id: u64)
    requires
        conn_peer_inv(o.conn),
        conn_peer_inv(n.conn),
        h3s_roomed(o) && !o.h3.v_closed(),
        o.conn.v_phase_spec() is Open && n.conn.v_phase_spec() is Open,
        o.held.contains_key(id),
        h3s_once(o, n),
        forall|x: u64| #[trigger] conn_dropped(o.conn, x) ==> conn_dropped(n.conn, x),
    ensures
        h3s_ahead(n, id).len() <= h3s_ahead(o, id).len(),
        (exists|y: u64| #[trigger] h3s_passed(o, n, id, y)) ==> h3s_ahead(n, id).len() < h3s_ahead(o, id).len(),
{
    reveal(h3s_roomed);
    reveal(h3s_once);
    let a = o.conn.streams.streams->0;
    a.lemma_peer_room();
    lemma_ahead_max(o, id);
    lemma_ahead_max(n, id);
    let (p, q) = (h3s_ahead(o, id), h3s_ahead(n, id));
    assert(a.peer_room(true).contains(id));
    assert(n.conn.streams.streams matches Some(b) ==> q.subset_of(b.peer_room(true)));
    assert forall|x: u64| #[trigger] q.contains(x) implies p.contains(x) by {
        let b = n.conn.streams.streams->0;
        b.lemma_peer_room();
        assert(b.peer_room(true).contains(x));
        assert(!conn_dropped(n.conn, x));
        assert(!conn_dropped(o.conn, x));
        assert(a.peer_room(true).contains(x));
        if h3s_gone(o, x) {
            assert(h3s_gone(n, x));
        }
    }
    vstd::set_lib::lemma_len_subset(q, p);
    if exists|y: u64| #[trigger] h3s_passed(o, n, id, y) {
        let y = choose|y: u64| #[trigger] h3s_passed(o, n, id, y);
        assert(a.peer_room(true).contains(y));
        assert(p.contains(y) && !q.contains(y));
        assert(q.subset_of(p.remove(y)));
        vstd::set_lib::lemma_len_subset(q, p.remove(y));
    }
}

} // verus!
