//! No request stream is left silent: one that delivered something and holds nothing of ours is still h3's to answer (or
//! its bytes ask for no answer yet, `h3_silent`), or our sending part of it was reset. An invariant of the glue
//! (`quits_ok`, beside `h3s_ans::ans_ok`), and that every step keeps it. Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::api_spec::conn_ended::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::conn::conn_reset_queued;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_view::{SpecH3Server, SpecPending};
use crate::conn::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3s_ans::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::h3s_ans::ev_bytes;
use crate::h3s_g1::*;
use crate::h3s_pend::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3s_heard::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3s_cuts::fed_of;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3s_rxall::{rx_fin, rx_left};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3s_tx::{h3s_tx_all, tx_one};
use crate::recv_stream::*;
use crate::streams::*;
use h3::api::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use h3::api_spec::h3_glue::h3_send_step;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use h3::api_spec::h3_own::{lemma_writes_other, rfc_own_status};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use h3::api_spec::h3_silent::*;
use h3::api_spec::h3_step::*;
use h3::api_spec::h3_view::SpecH3;
use h3::api_spec::h3_vocab::*;
use h3::conn::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use h3::req_head::rfc_request_head;

verus! {

/// Each `StopSending` event of `n` names a stream whose sending part is reset (RFC 9000 §3.5).
pub open spec fn stops_told(c: SpecConn, n: Seq<SpecStreamEvent>) -> bool {
    c.streams.streams matches Some(s) ==> forall|k: int|
        0 <= k < n.len() ==> (stop_id(#[trigger] n[k]) matches Some(x) ==> s.send_reset(x))
}

/// Stream `x` has a receive event.
pub open spec fn had(es: Option<Streams>, x: u64) -> bool {
    es matches Some(s) && s.rx_spec(x).events.len() > 0
}

/// A sending part reset stays reset, and one ended stays ended.
pub open spec fn ends_kept(s0: Streams, s1: Streams) -> bool {
    &&& forall|x: u64| #[trigger] s0.send_reset(x) ==> s1.send_reset(x)
    &&& forall|x: u64| #[trigger] s0.send_ended(x) ==> s1.send_ended(x)
}

/// The sending parts over one connection op: each reset and each end stays, and each `StopSending` event pushed names a
/// stream reset.
#[verifier::opaque]
pub open spec fn resets_on(c0: SpecConn, c1: SpecConn) -> bool {
    c1.streams.streams matches Some(s1) ==> {
        &&& stops_told(c1, ev_pushed(c0.streams.events, c1.streams.events))
        &&& c0.streams.streams matches Some(s0) ==> ends_kept(s0, s1)
    }
}

pub proof fn lemma_resets_on(
    c0: SpecConn,
    c1: SpecConn,
    s0: Streams,
    s1: Streams,
    fin: Option<u64>,
    rst: Option<u64>,
)
    requires
        send_step(s0, s1, ev_pushed(c0.streams.events, c1.streams.events), fin, rst),
        c1.streams.streams matches Some(s) ==> s == s1,
        c0.streams.streams matches Some(s) ==> s == s0,
    ensures
        resets_on(c0, c1),
{
    reveal(resets_on);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    if c1.streams.streams is Some {
        assert forall|k: int| 0 <= k < n.len() implies (stop_id(#[trigger] n[k]) matches Some(x) ==> s1.send_reset(x)) by {
            if let Some(x) = stop_id(n[k]) {
                crate::streams::lemma_stop_count_has(n, k, x);
                assert(stop_count(n, x) <= 1);
            }
        }
        assert forall|x: u64| #[trigger] s0.send_ended(x) implies s1.send_ended(x) by {
            assert(s0.fin_sent(x) ==> s1.fin_sent(x));
            assert(s0.send_reset(x) ==> s1.send_reset(x));
        }
    }
}

/// `resets_on` over any run of the glue's steps, with its ghost streams.
#[verifier::opaque]
pub open spec fn sent_kept(c0: SpecConn, es0: Option<Streams>, c1: SpecConn, es1: Option<Streams>) -> bool {
    &&& es1 is None ==> es0 is None && (c0.streams.streams is Some ==> c1.streams.streams is Some)
    &&& c1.streams.streams matches Some(s1) ==> match c0.streams.streams {
        Some(s0) => ends_kept(s0, s1),
        None => es0 is None,
    }
    &&& stops_told(c0, event_views(c0.streams.events)) ==> stops_told(c1, event_views(c1.streams.events))
    &&& forall|x: u64| had(es0, x) ==> #[trigger] had(es1, x)
}

pub proof fn lemma_sends_same(c0: SpecConn, c1: SpecConn, es: Option<Streams>)
    requires
        c1.streams == c0.streams,
    ensures
        sent_kept(c0, es, c1, es),
{
    reveal(sent_kept);
}

pub proof fn lemma_sends_trans(
    c0: SpecConn,
    es0: Option<Streams>,
    c1: SpecConn,
    es1: Option<Streams>,
    c2: SpecConn,
    es2: Option<Streams>,
)
    requires
        sent_kept(c0, es0, c1, es1),
        sent_kept(c1, es1, c2, es2),
    ensures
        sent_kept(c0, es0, c2, es2),
{
    reveal(sent_kept);
    assert forall|x: u64| had(es0, x) implies #[trigger] had(es2, x) by {
        assert(had(es1, x));
    }
}

/// A connection op with `h3s_rx_step`.
pub proof fn lemma_sends_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
    ensures
        sent_kept(c0, es, c1, h3s_es_next(c0, c1, es)),
{
    reveal(sent_kept);
    reveal(resets_on);
    let es1 = h3s_es_next(c0, c1, es);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    let v0 = event_views(c0.streams.events);
    let v1 = event_views(c1.streams.events);
    assert(v1 =~= v0 + n);
    if c0.streams.streams is None && es is Some {
        lemma_ended_no_revival(c0, c1);
    }
    if stops_told(c0, v0) {
        if let Some(s1) = c1.streams.streams {
            assert forall|k: int| 0 <= k < v1.len() implies (stop_id(#[trigger] v1[k]) matches Some(x) ==> s1.send_reset(x)) by {
                if k < v0.len() {
                    assert(v1[k] == v0[k]);
                } else {
                    assert(v1[k] == n[k - v0.len()]);
                }
            }
        }
    }
    assert forall|x: u64| had(es, x) implies #[trigger] had(es1, x) by {
        if let Some(s0) = c0.streams.streams {
            let s1 = es1->0;
            assert(s1.wf() && peer_rx(s0, s1, n));
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x));
        }
    }
}

/// A stream's release.
pub proof fn lemma_sends_release(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, id: u64)
    requires
        h3s_es_inv(c0, h, es),
        conn_release_step(c0, c1, id),
        c1.streams.events == c0.streams.events,
    ensures
        sent_kept(c0, es, c1, h3s_es_next(c0, c1, es)),
{
    reveal(sent_kept);
    let es1 = h3s_es_next(c0, c1, es);
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        assert(release_step(s0, s1, id));
        assert forall|x: u64| had(es, x) implies #[trigger] had(es1, x) by {
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
        }
        lemma_sends_streams(s0, s1);
        assert forall|k: int| stops_told(c0, event_views(c0.streams.events)) && 0 <= k < event_views(c1.streams.events).len() implies (
        stop_id(#[trigger] event_views(c1.streams.events)[k]) matches Some(x) ==> s1.send_reset(x)) by {
            assert(event_views(c0.streams.events)[k] == event_views(c1.streams.events)[k]);
        }
    }
}

/// A quiet step of the streams keeps every reset and end.
proof fn lemma_sends_streams(s0: Streams, s1: Streams)
    requires
        send_step(s0, s1, Seq::<SpecStreamEvent>::empty(), None, None),
    ensures
        ends_kept(s0, s1),
{
    assert forall|x: u64| #[trigger] s0.send_ended(x) implies s1.send_ended(x) by {
        assert(s0.fin_sent(x) ==> s1.fin_sent(x));
        assert(s0.send_reset(x) ==> s1.send_reset(x));
    }
}

/// Request stream `x`, on which `em` was written and which delivered `hd`, and its FIN if `fin`: with something delivered
/// (or h3 tracking it) and nothing written, h3 still owes it or is owed (`h3_silent`), or its sending part was reset.
pub open spec fn quits_one(s: Streams, h: SpecH3, em: Seq<u8>, hd: Seq<u8>, x: u64, fin: bool) -> bool {
    (hd.len() > 0 || h.v_req_known(x) || fin) && em.len() == 0 ==> h3_silent(h, x) || s.send_reset(x)
}

/// While h3 is open and the connection has streams: `quits_one` of every request stream but `ex` (whose reset h3 just
/// asked for), and each `StopSending` event held or to be fed (`bt`) names a stream reset.
#[verifier::opaque]
pub open spec fn quits_ok(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    bt: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    ex: Option<u64>,
) -> bool {
    &&& es is None ==> bt.len() == 0
    &&& stops_told(c, bt)
    &&& stops_told(c, event_views(c.streams.events))
    &&& !h.v_closed() ==> (c.streams.streams matches Some(s) ==> forall|x: u64|
        x % 4 == 0 && ex != Some(x) ==> #[trigger] quits_one(s, h, em(x), hd(x), x, fin_heard(c, es, bt, x)))
}

/// `quits_ok` over a run of the glue's connection steps. A connection that never had streams delivered nothing.
pub proof fn lemma_quits_keep(
    c0: SpecConn,
    es0: Option<Streams>,
    c1: SpecConn,
    es1: Option<Streams>,
    h: SpecH3,
    bt: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    ex: Option<u64>,
)
    requires
        ans_kept(c0, es0, c1, es1),
        ans_ok(c0, h, es0, bt, em, hd),
        es0 is None ==> h3s_tracks_none(h) || h.v_closed(),
        quits_ok(c0, h, es0, bt, em, hd, ex),
    ensures
        quits_ok(c1, h, es1, bt, em, hd, ex),
{
    reveal(quits_ok);
    reveal(ans_ok);
    assert(sent_kept(c0, es0, c1, es1)) by {
        reveal(ans_kept);
    }
    reveal(sent_kept);
    assert(handed_kept(c0, es0, c1, es1)) by {
        reveal(ans_kept);
    }
    lemma_fin_keep(c0, es0, c1, es1, bt, hd);
    if let Some(s1) = c1.streams.streams {
        if c0.streams.streams is Some {
            let s0 = c0.streams.streams->0;
            assert forall|k: int| 0 <= k < bt.len() implies (stop_id(#[trigger] bt[k]) matches Some(x) ==> s1.send_reset(x)) by {
                if let Some(x) = stop_id(bt[k]) {
                    assert(s0.send_reset(x));
                }
            }
        }
        if !h.v_closed() {
            assert forall|x: u64| x % 4 == 0 && ex != Some(x) implies #[trigger] quits_one(s1, h, em(x), hd(x), x, fin_heard(c1, es1, bt, x)) by {
                assert(ans_one(c0, h, es0, bt, em(x), hd(x), x));
                assert(fin_heard(c1, es1, bt, x) == fin_heard(c0, es0, bt, x));
                if let Some(s0) = c0.streams.streams {
                    assert(quits_one(s0, h, em(x), hd(x), x, fin_heard(c0, es0, bt, x)));
                    assert(s0.send_reset(x) ==> s1.send_reset(x));
                } else {
                    assert(!h3s_tracks(h, x));
                    assert(!fin_heard(c1, es1, bt, x)) by {
                        reveal(fin_heard);
                        assert(es0 is None);
                        assert(heard_on(c0, es0, bt, hd(x), x)) by {
                            reveal(ans_ok);
                            reveal(heard_all);
                        }
                        assert(handed(c0, es0, x) =~= Seq::<SpecStreamEvent>::empty());
                    }
                }
            }
        }
    }
}

/// A freshly accepted connection.
pub proof fn lemma_quits_accept(c0: SpecConn, c1: SpecConn, h: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>)
    requires
        c0.streams.streams is None,
        c0.streams.events.len() == 0,
        h3s_rx_step(c0, c1),
        h3s_tracks_none(h),
        handed_kept(c0, None, c1, h3s_es_next(c0, c1, None)),
        forall|x: u64| #[trigger] hd(x) == Seq::<u8>::empty(),
    ensures
        quits_ok(c1, h, h3s_es_next(c0, c1, None), Seq::empty(), em, hd, None),
{
    reveal(quits_ok);
    reveal(resets_on);
    let es1 = h3s_es_next(c0, c1, None);
    lemma_fin_none(c0, c1, es1);
    if let Some(s1) = c1.streams.streams {
        let n = ev_pushed(c0.streams.events, c1.streams.events);
        assert(event_views(c1.streams.events) =~= n);
        if !h.v_closed() {
            assert forall|x: u64| x % 4 == 0 implies #[trigger] quits_one(s1, h, em(x), hd(x), x, fin_heard(c1, es1, Seq::empty(), x)) by {
                assert(!h3s_tracks(h, x));
                assert(hd(x).len() == 0);
            }
        }
    }
}

/// The poll hands the held events over: they are the batch to feed.
pub proof fn lemma_quits_poll(
    c0: SpecConn,
    c1: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
)
    requires
        h3s_es_inv(c0, h, es),
        conn_poll_step(c0, c1),
        c1.streams.events.len() == 0,
        c1.streams.streams matches Some(s1) ==> s1.wf(),
        ans_ok(c0, h, es, Seq::empty(), em, hd),
        quits_ok(c0, h, es, Seq::empty(), em, hd, None),
    ensures
        quits_ok(c1, h, h3s_es_next(c0, c1, es), event_views(c0.streams.events), em, hd, None),
{
    reveal(quits_ok);
    assert(heard_all(c0, es, Seq::empty(), hd)) by {
        reveal(ans_ok);
    }
    lemma_fin_poll(c0, c1, h, es, hd);
    let es1 = h3s_es_next(c0, c1, es);
    let bt = event_views(c0.streams.events);
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        lemma_sends_streams(s0, s1);
        assert forall|k: int| 0 <= k < bt.len() implies (stop_id(#[trigger] bt[k]) matches Some(x) ==> s1.send_reset(x)) by {
            if let Some(x) = stop_id(bt[k]) {
                assert(s0.send_reset(x));
            }
        }
        if !h.v_closed() {
            assert forall|x: u64| x % 4 == 0 implies #[trigger] quits_one(s1, h, em(x), hd(x), x, fin_heard(c1, es1, bt, x)) by {
                assert(fin_heard(c1, es1, bt, x) == fin_heard(c0, es, Seq::empty(), x));
                assert(quits_one(s0, h, em(x), hd(x), x, fin_heard(c0, es, Seq::empty(), x)));
                assert(s0.send_reset(x) ==> s1.send_reset(x));
            }
        }
    }
}

/// No streams, or a closed h3: nothing to say of a stream.
pub proof fn lemma_quits_ended(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
)
    requires
        c.streams.streams is None,
    ensures
        quits_ok(c, h, es, Seq::empty(), em, hd, None),
{
    reveal(quits_ok);
}

/// h3 closed.
pub proof fn lemma_quits_closed(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    bt: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
)
    requires
        quits_ok(c, h0, es, bt, em, hd, None),
        h1.v_closed(),
    ensures
        quits_ok(c, h1, es, bt, em, hd, None),
{
    reveal(quits_ok);
}

/// An h3 call that touches no request stream, with writes on none.
pub proof fn lemma_quits_frame(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    bt: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    o: Seq<SpecOutput>,
    id: u64,
)
    requires
        quits_ok(c, h0, es, bt, em, hd, None),
        v_frame(h0, h1, None),
        h0.v_closed() ==> h1.v_closed(),
        h3_writes_only(o, id),
        id % 4 != 0,
    ensures
        quits_ok(c, h1, es, bt, emitted_after(em, o), hd, None),
{
    reveal(quits_ok);
    let em1 = emitted_after(em, o);
    if c.streams.streams is Some && !h1.v_closed() {
        let s = c.streams.streams->0;
        assert forall|x: u64| x % 4 == 0 implies #[trigger] quits_one(s, h1, em1(x), hd(x), x, fin_heard(c, es, bt, x)) by {
            assert(quits_one(s, h0, em(x), hd(x), x, fin_heard(c, es, bt, x)));
            lemma_silent_frame(h0, h1, None, x);
        }
    }
}

/// `h3_silent` reads one stream's state and history.
proof fn lemma_silent_frame(h0: SpecH3, h1: SpecH3, y: Option<u64>, x: u64)
    requires
        v_frame(h0, h1, y),
        y != Some(x),
    ensures
        h3_silent(h1, x) == h3_silent(h0, x),
        h1.v_req_known(x) == h0.v_req_known(x),
{
    assert(h1.v_req_state(x) == h0.v_req_state(x) && h1.v_req_hist(x) == h0.v_req_hist(x));
}

/// An event a closed h3 (or one with no state for the stream) is not given.
pub proof fn lemma_quits_skip(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
)
    requires
        rest.len() > 0,
        c.streams.events.len() == 0,
        h.v_closed() || rest[0] is StopSending,
        quits_ok(c, h, es, rest, em, hd, None),
    ensures
        quits_ok(c, h, es, rest.skip(1), em, heard_after(hd, rest[0]), None),
{
    reveal(quits_ok);
    let hd1 = heard_after(hd, rest[0]);
    lemma_stops_rest(c, rest);
    if c.streams.streams is Some && !h.v_closed() {
        let s = c.streams.streams->0;
        lemma_fin_next(c, es, rest);
        assert forall|x: u64| x % 4 == 0 implies #[trigger] quits_one(s, h, em(x), hd1(x), x, fin_heard(c, es, rest.skip(1), x)) by {
            assert(fin_heard(c, es, rest.skip(1), x) == fin_heard(c, es, rest, x));
            assert(quits_one(s, h, em(x), hd(x), x, fin_heard(c, es, rest, x)));
        }
    }
}

proof fn lemma_stops_rest(c: SpecConn, rest: Seq<SpecStreamEvent>)
    requires
        rest.len() > 0,
        stops_told(c, rest),
    ensures
        stops_told(c, rest.skip(1)),
        c.streams.streams matches Some(s) ==> (stop_id(rest[0]) matches Some(x) ==> s.send_reset(x)),
{
    if let Some(s) = c.streams.streams {
        assert forall|k: int| 0 <= k < rest.skip(1).len() implies (stop_id(#[trigger] rest.skip(1)[k]) matches Some(x) ==> s.send_reset(x)) by {
            assert(rest.skip(1)[k] == rest[k + 1]);
        }
    }
}

/// An event h3 was fed on stream `id`, the outputs `o` not carried out yet: `id` waits for its reset, if `o` has one.
proof fn lemma_quits_call(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    o: Seq<SpecOutput>,
)
    requires
        rest.len() > 0,
        c.streams.events.len() == 0,
        rx_event_id(rest[0]) matches Some(x) ==> es is Some && h3s_suf_one(es->0, rest, x),
        !h0.v_closed(),
        v_frame(h0, h1, Some(id)),
        h3_writes_only(o, id),
        rx_event_id(rest[0]) matches Some(x) ==> x == id,
        c.streams.streams matches Some(s) ==> (id % 4 == 0 && !h1.v_closed() && !h3_resets(o, id) ==> quits_one(
            s,
            h1,
            em(id) + writes_on(o, id),
            hd(id) + ev_bytes(rest[0], id),
            id,
            fin_heard(c, es, rest.skip(1), id),
        )),
        quits_ok(c, h0, es, rest, em, hd, None),
    ensures
        quits_ok(c, h1, es, rest.skip(1), emitted_after(em, o), heard_after(hd, rest[0]), Some(id)),
        !h3_resets(o, id) ==> quits_ok(c, h1, es, rest.skip(1), emitted_after(em, o), heard_after(hd, rest[0]), None),
{
    reveal(quits_ok);
    let em1 = emitted_after(em, o);
    let hd1 = heard_after(hd, rest[0]);
    lemma_stops_rest(c, rest);
    if c.streams.streams is Some && !h1.v_closed() {
        let s = c.streams.streams->0;
        lemma_fin_next(c, es, rest);
        assert forall|x: u64| x % 4 == 0 && (x != id || !h3_resets(o, id)) implies #[trigger] quits_one(s, h1, em1(x), hd1(x), x, fin_heard(c, es, rest.skip(1), x)) by {
            if x != id {
                assert(fin_heard(c, es, rest.skip(1), x) == fin_heard(c, es, rest, x));
                assert(quits_one(s, h0, em(x), hd(x), x, fin_heard(c, es, rest, x)));
                lemma_silent_frame(h0, h1, Some(id), x);
                assert(hd(x) + ev_bytes(rest[0], x) =~= hd(x));
            }
        }
    }
}

/// `on_stream_data`.
pub proof fn lemma_quits_data(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<Output>,
)
    requires
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Data { id, data, fin }),
        c.streams.events.len() == 0,
        rx_event_id(rest[0]) matches Some(x) ==> es is Some && h3s_suf_one(es->0, rest, x),
        !h0.v_closed(),
        h3_inv(h0),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_writes_only(outs_view(o1), id),
        quits_ok(c, h0, es, rest, em, hd, None),
    ensures
        quits_ok(c, h1, es, rest.skip(1), emitted_after(em, outs_view(o1)), heard_after(hd, rest[0]), Some(id)),
        !h3_resets(outs_view(o1), id) ==> quits_ok(
            c,
            h1,
            es,
            rest.skip(1),
            emitted_after(em, outs_view(o1)),
            heard_after(hd, rest[0]),
            None,
        ),
{
    let o = outs_view(o1);
    if c.streams.streams is Some && id % 4 == 0 && !h1.v_closed() && !h3_resets(o, id) {
        let s = c.streams.streams->0;
        assert(quits_one(s, h0, em(id), hd(id), id, fin_heard(c, es, rest, id))) by {
            reveal(quits_ok);
        }
        if !s.send_reset(id) && (em(id) + writes_on(o, id)).len() == 0 {
            if h0.v_req_known(id) {
                assert(h3_silent(h0, id));
            }
            assert(h0.v_req_known(id) ==> !(h0.v_req_state(id)->0.fin_seen && !h0.v_req_state(id)->0.send_open));
            lemma_silent_data(h0, h1, id, data, fin, o1);
        }
    }
    assert(v_frame(h0, h1, Some(id)));
    lemma_quits_call(c, h0, h1, es, rest, em, hd, id, o);
}

/// `on_stream_reset`.
pub proof fn lemma_quits_reset(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    code: u64, unread: bool,
    o1: Seq<Output>,
)
    requires
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Reset { id, code }),
        c.streams.events.len() == 0,
        rx_event_id(rest[0]) matches Some(x) ==> es is Some && h3s_suf_one(es->0, rest, x),
        !h0.v_closed(),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1),
        h3_writes_only(outs_view(o1), id),
        quits_ok(c, h0, es, rest, em, hd, None),
    ensures
        quits_ok(c, h1, es, rest.skip(1), emitted_after(em, outs_view(o1)), heard_after(hd, rest[0]), Some(id)),
        !h3_resets(outs_view(o1), id) ==> quits_ok(
            c,
            h1,
            es,
            rest.skip(1),
            emitted_after(em, outs_view(o1)),
            heard_after(hd, rest[0]),
            None,
        ),
{
    let o = outs_view(o1);
    if c.streams.streams is Some && id % 4 == 0 && !h1.v_closed() && !h3_resets(o, id) {
        let s = c.streams.streams->0;
        assert(quits_one(s, h0, em(id), hd(id), id, fin_heard(c, es, rest, id))) by {
            reveal(quits_ok);
        }
        lemma_fin_next(c, es, rest);
        if h3_silent(h0, id) {
            lemma_silent_reset(h0, h1, id, code, unread, o1);
        }
    }
    lemma_quits_call(c, h0, h1, es, rest, em, hd, id, o);
}

/// `on_stop_sending`: the transport reset the stream when it got the frame.
pub proof fn lemma_quits_stop(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    code: u64,
    o1: Seq<Output>,
)
    requires
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::StopSending { id, code }),
        c.streams.events.len() == 0,
        rx_event_id(rest[0]) matches Some(x) ==> es is Some && h3s_suf_one(es->0, rest, x),
        !h0.v_closed(),
        h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
        h3_writes_only(outs_view(o1), id),
        quits_ok(c, h0, es, rest, em, hd, None),
    ensures
        quits_ok(c, h1, es, rest.skip(1), emitted_after(em, outs_view(o1)), heard_after(hd, rest[0]), None),
{
    let o = outs_view(o1);
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    assert(stops_told(c, rest)) by {
        reveal(quits_ok);
    }
    lemma_stops_rest(c, rest);
    if id % 4 == 0 {
        assert(o.len() == 0);
        assert(!h3_resets(o, id));
    } else {
        assert(!h3_resets(o, id)) by {
            if h3_resets(o, id) {
                let i = choose|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is ResetStream && o[i]->ResetStream_stream_id == id;
                assert(o.len() <= 1);
            }
        }
    }
    lemma_quits_call(c, h0, h1, es, rest, em, hd, id, o);
}

/// `send_response`, `send_body` and `on_stop_sending` for a cancel, on request stream `id` outside a feed: its state
/// stays or something is written on it, or it waits for its reset.
pub proof fn lemma_quits_send(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    em: spec_fn(u64) -> Seq<u8>,
    em1: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
)
    requires
        h3_send_step(h0, h1, id),
        h1.v_closed() == h0.v_closed(),
        forall|x: u64| x % 4 == 0 && x != id ==> #[trigger] em1(x) == em(x),
        quits_ok(c, h0, es, Seq::empty(), em, hd, None),
    ensures
        quits_ok(c, h1, es, Seq::empty(), em1, hd, Some(id)),
        em1(id).len() > 0 || (em1(id) == em(id) && h1.v_req_state(id) == h0.v_req_state(id) && h1.v_req_hist(id) == h0.v_req_hist(id))
            ==> quits_ok(c, h1, es, Seq::empty(), em1, hd, None),
{
    reveal(quits_ok);
    if c.streams.streams is Some && !h1.v_closed() {
        let s = c.streams.streams->0;
        assert forall|x: u64| x % 4 == 0 && x != id implies #[trigger] quits_one(s, h1, em1(x), hd(x), x, fin_heard(c, es, Seq::empty(), x)) by {
            assert(quits_one(s, h0, em(x), hd(x), x, fin_heard(c, es, Seq::empty(), x)));
            assert(em1(x) == em(x));
            lemma_silent_frame(h0, h1, Some(id), x);
        }
        if id % 4 == 0 {
            assert(quits_one(s, h0, em(id), hd(id), id, fin_heard(c, es, Seq::empty(), id)));
        }
    }
}

/// The application's response: written, or refused with nothing changed.
pub proof fn lemma_quits_response(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    resp: h3::message::SpecResponse,
    fin: bool,
    o1: Seq<Output>,
    r: Result<(), ()>,
)
    requires
        h3_send_step(h0, h1, id),
        h3_step_send_response(h0, h1, id, resp, fin, Seq::empty(), o1, r),
        quits_ok(c, h0, es, Seq::empty(), em, hd, None),
    ensures
        quits_ok(c, h1, es, Seq::empty(), emitted_after(em, outs_view(o1)), hd, None),
{
    hide(h3_step_send_response);
    lemma_resp_state(h0, h1, id, resp, fin, o1, r);
    lemma_emitted_only(em, outs_view(o1), id);
    if r is Err {
        lemma_emitted_none(em, outs_view(o1));
    }
    lemma_quits_send(c, h0, h1, es, em, emitted_after(em, outs_view(o1)), hd, id);
}

/// A request stream h3 has the head of delivered something.
pub proof fn lemma_quits_had(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
)
    requires
        ans_ok(c, h, es, Seq::empty(), em, hd),
        id % 4 == 0,
        !h.v_closed(),
        h.v_req_answerable(id),
    ensures
        had(es, id),
{
    reveal(ans_ok);
    assert(ans_one(c, h, es, Seq::empty(), em(id), hd(id), id));
}

/// Request stream `id`'s sending part has ended.
pub open spec fn quit_at(c: SpecConn, id: u64) -> bool {
    id % 4 == 0 ==> (c.streams.streams matches Some(s) ==> s.send_ended(id))
}

/// An end stays.
pub proof fn lemma_quit_kept(c0: SpecConn, es0: Option<Streams>, c1: SpecConn, es1: Option<Streams>, id: u64)
    requires
        ans_kept(c0, es0, c1, es1),
        had(es0, id),
    ensures
        had(es1, id),
        quit_at(c0, id) ==> quit_at(c1, id),
{
    reveal(ans_kept);
    reveal(sent_kept);
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        assert(s0.send_ended(id) ==> s1.send_ended(id));
    }
}

/// Our reset of a request stream that delivered something ends its sending part, if it had not ended.
pub proof fn lemma_quit_reset(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, id: u64, code: u64)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        conn_reset_queued(c0, c1, id, code),
        h3s_rx_step(c0, c1),
        had(es, id),
    ensures
        quit_at(c1, id),
{
    if id % 4 == 0 {
        if let Some(s1) = c1.streams.streams {
            if let Some(s0) = c0.streams.streams {
                lemma_sends_step(c0, c1, h, es);
                reveal(sent_kept);
                s0.lemma_tx_history();
                if s0.is_removed(id) {
                    assert(s0.send_ended(id));
                } else {
                    lemma_reset_recorded(s0, s1, id);
                }
                assert(s0.send_ended(id) ==> s1.send_ended(id));
            } else {
                lemma_ended_no_revival(c0, c1);
            }
        }
    }
}

/// The reset `id` waited for was carried out: its sending part ended, and not by our FIN, which ends only a stream
/// something was written on.
pub proof fn lemma_quits_done(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    bt: Seq<SpecStreamEvent>,
    em: crate::h3s_tx::Emitted,
    hd: spec_fn(u64) -> Seq<u8>,
    tb: Seq<SpecStreamEvent>,
    tx: Option<u64>,
    id: u64,
)
    requires
        quits_ok(c, h, es, bt, em.to, hd, Some(id)),
        h3s_tx_all(c, h, es, p, em, tb, tx),
        quit_at(c, id),
    ensures
        quits_ok(c, h, es, bt, em.to, hd, None),
{
    reveal(quits_ok);
    if c.streams.streams is Some && !h.v_closed() {
        let s = c.streams.streams->0;
        assert forall|x: u64| x % 4 == 0 implies #[trigger] quits_one(s, h, (em.to)(x), hd(x), x, fin_heard(c, es, bt, x)) by {
            assert(x != id ==> quits_one(s, h, (em.to)(x), hd(x), x, fin_heard(c, es, bt, x)));
            if x == id {
                assert(tx_one(c, h, es, p, em, tb, tx, id)) by {
                    reveal(h3s_tx_all);
                }
            }
        }
    }
}

/// The glue's cancel of a request whose response was refused: h3 lets go of our sending part, and the transport resets
/// it.
pub proof fn lemma_quits_cancel(
    c0: SpecConn,
    c1: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    em: crate::h3s_tx::Emitted,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    code: u64,
)
    requires
        ans_ok(c0, h0, es, Seq::empty(), em.to, hd),
        ans_ok(c0, h1, es, Seq::empty(), em.to, hd),
        quits_ok(c0, h0, es, Seq::empty(), em.to, hd, None),
        id % 4 == 0,
        !h0.v_closed(),
        h0.v_req_answerable(id),
        h3_send_step(h0, h1, id),
        h3s_es_inv(c0, h1, es),
        h3s_pend_ok(c0, h1, es, p),
        h3s_fin_ok(c0, h1, es),
        crate::h3s_relall::h3s_rel_all(c0, h1, es, p, Seq::empty(), Some(id)),
        h3s_tx_all(c0, h1, es, p, em, Seq::empty(), Some(id)),
        crate::h3s_tx::conn_tx_kept(c0, c1),
        conn_peer_inv(c1),
        conn_reset_queued(c0, c1, id, code),
        h3s_rx_step(c0, c1),
    ensures
        h3s_es_inv(c1, h1, h3s_es_next(c0, c1, es)),
        h3s_pend_ok(c1, h1, h3s_es_next(c0, c1, es), p),
        h3s_fin_ok(c1, h1, h3s_es_next(c0, c1, es)),
        ctrl_ready(es) ==> ctrl_ready(h3s_es_next(c0, c1, es)),
        crate::h3s_relall::h3s_rel_all(c1, h1, h3s_es_next(c0, c1, es), p, Seq::empty(), Some(id)),
        h3s_tx_all(c1, h1, h3s_es_next(c0, c1, es), p, em, Seq::empty(), Some(id)),
        ans_ok(c1, h1, h3s_es_next(c0, c1, es), Seq::empty(), em.to, hd),
        quits_ok(c1, h1, h3s_es_next(c0, c1, es), Seq::empty(), em.to, hd, None),
{
    let es1 = h3s_es_next(c0, c1, es);
    lemma_g_step(c0, c1, h1, es, p);
    lemma_quits_had(c0, h0, es, em.to, hd, id);
    lemma_quits_send(c0, h0, h1, es, em.to, em.to, hd, id);
    lemma_quits_keep(c0, es, c1, es1, h1, Seq::empty(), em.to, hd, Some(id));
    lemma_quit_reset(c0, c1, h1, es, id, code);
    lemma_quits_done(c1, h1, es1, p, Seq::empty(), em, hd, Seq::empty(), Some(id), id);
}

/// The bytes `hd` of a request stream ask for no answer yet: neither a request nor a status h3 answers itself.
pub open spec fn asks_none(hd: Seq<u8>) -> bool {
    rfc_request_head(hd) is None && rfc_own_status(hd) is None
}

/// Of request stream `x`, which delivered something and holds nothing of ours: the application may answer it now, its
/// bytes ask for no answer yet, or our sending part of it was reset.
pub open spec fn not_left(v: SpecH3Server, s: Streams, x: u64) -> bool {
    &&& v.v_heard(x).len() > 0 && v.v_emitted(x).len() == 0 ==> {
        &&& v.h3.v_req_answerable(x) || asks_none(v.v_heard(x)) || s.send_reset(x)
        // `h3s_rxall::open_fits` says what such a stream is
        &&& v.h3.v_req_known(x) && v.h3.v_req_state(x)->0.send_open || s.send_reset(x)
    }
    // So too one that delivered its FIN alone.
    &&& (rx_fin(fed_of(v, x)) && v.v_emitted(x).len() == 0 ==> (v.h3.v_req_known(x) && v.h3.v_req_state(x)->0.send_open) || s.send_reset(x))
}

/// What the shell reads, of every request stream between calls.
#[verifier::opaque]
pub open spec fn h3s_quits_ok(v: SpecH3Server) -> bool {
    !v.h3.v_closed() ==> (v.conn.streams.streams matches Some(s) ==> forall|x: u64| x % 4 == 0 ==> #[trigger] not_left(v, s, x))
}

pub proof fn lemma_quits_view(v: SpecH3Server, es: Option<Streams>)
    requires
        h3s_link(v.conn, es),
        ans_ok(v.conn, v.h3, es, Seq::empty(), v.emitted, v.heard),
        quits_ok(v.conn, v.h3, es, Seq::empty(), v.emitted, v.heard, None),
    ensures
        h3s_quits_ok(v),
{
    reveal(quits_ok);
    reveal(ans_ok);
    reveal(h3s_quits_ok);
    if let Some(s) = v.conn.streams.streams {
        if !v.h3.v_closed() {
            assert forall|x: u64| x % 4 == 0 implies #[trigger] not_left(v, s, x) by {
                let (em, hd) = ((v.emitted)(x), (v.heard)(x));
                let fin = fin_heard(v.conn, es, Seq::empty(), x);
                assert(quits_one(s, v.h3, (v.emitted)(x), (v.heard)(x), x, fin_heard(v.conn, es, Seq::<SpecStreamEvent>::empty(), x)));
                assert(ans_one(v.conn, v.h3, es, Seq::empty(), em, hd, x));
                assert(rx_fin(fed_of(v, x)) ==> fin) by {
                    reveal(fin_heard);
                    let none = Seq::<SpecStreamEvent>::empty();
                    assert(rx_of(none, x) =~= none);
                    let e = handed(v.conn, es, x);
                    assert(e.take(e.len() as int) =~= e);
                    assert(e =~= fed_of(v, x));
                }
            }
        }
    }
}

/// A view whose h3 heard nothing.
pub proof fn lemma_quits_view_init(v: SpecH3Server)
    requires
        forall|x: u64| (#[trigger] v.v_heard(x)).len() == 0,
        v.conn.streams.streams matches Some(s) ==> forall|x: u64| (#[trigger] s.rx_spec(x)).events.len() == rx_left(v.conn, Seq::empty(), x),
    ensures
        h3s_quits_ok(v),
{
    reveal(h3s_quits_ok);
    if let Some(s) = v.conn.streams.streams {
        assert forall|x: u64| x % 4 == 0 implies #[trigger] not_left(v, s, x) by {
            assert(v.v_heard(x).len() == 0);
            assert(s.rx_spec(x).events.len() == rx_left(v.conn, Seq::empty(), x));
            assert(fed_of(v, x).len() == 0);
        }
    }
}

} // verus!
