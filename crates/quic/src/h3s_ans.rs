//! What the glue knows of the bytes each request stream delivered (`heard`) and the bytes h3 wrote on it (`emitted`):
//! the invariant `ans_ok` over them, h3 and the transport's receive histories, and that every step keeps it. From it
//! come `h3s_talked` (h3 writes a stream nothing, or the one answer its bytes ask h3 itself for) and `h3s_asked` (a
//! request the application holds is the one its stream's bytes carry, on a stream not written yet). Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use crate::api_spec::conn_ended::*;
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::h3s_ensures::{h3s_em_grew, h3s_talk_one, h3s_talked};
use crate::api_spec::h3s_view::SpecH3Server;
use crate::conn::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3_server_api::{h3s_asked, h3s_held_at, h3s_held_ok};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3s_fed::*;
use crate::h3s_g1::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3s_heard::*;
use crate::h3s_pend::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3s_quits::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3s_tops::*;
use crate::recv_stream::*;
use crate::streams::*;
use h3::api::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api_spec::h3_glue::{h3_head_ok, h3_send_step};
use h3::api_spec::h3_own::*;
use h3::api_spec::h3_step::*;
use h3::api_spec::h3_view::SpecH3;
use h3::api_spec::h3_vocab::*;
use h3::conn::*;
use h3::message::SpecRequest;
use h3::req_head::*;

verus! {

/// How many receive events of stream `x` the connection handed over (its history less those it still holds).
pub open spec fn ans_cnt(c: SpecConn, es: Option<Streams>, x: u64) -> int {
    match es {
        Some(s) => s.rx_spec(x).events.len() - rx_of(event_views(c.streams.events), x).len(),
        None => 0,
    }
}

/// No receive event of stream `x` will ever be handed over again.
pub open spec fn ans_done(c: SpecConn, es: Option<Streams>, x: u64) -> bool {
    &&& es is Some
    &&& es->0.rx_ended(x) || c.streams.streams is None
    &&& rx_of(event_views(c.streams.events), x).len() == 0
}

/// Request stream `x`, with `bt` the events handed over but not fed yet, `em` the bytes written on it and `hd` the
/// bytes it was fed.
/// - Fed nothing: nothing written.
/// - Tracked by h3: h3's own copy of its bytes is `hd` while it is received, and a prefix of it once its head arrived;
///   nothing is written while a response may still begin, and something once one began.
/// - Fed and no longer tracked: no event of it is left.
pub open spec fn ans_one(c: SpecConn, h: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, em: Seq<u8>, hd: Seq<u8>, x: u64) -> bool {
    let fed = ans_cnt(c, es, x) > rx_of(bt, x).len();
    &&& !fed ==> em.len() == 0 && hd.len() == 0
    &&& !h.v_closed() && h.v_req_known(x) ==> {
        let s = h.v_req_state(x)->0;
        &&& s.receiving ==> h.v_req_hist(x).0 == hd
        &&& s.head ==> fed && h.v_req_hist(x).0.is_prefix_of(hd)
        &&& s.resp_open ==> fed && em.len() > 0
        &&& s.send_open && !s.resp_open ==> em.len() == 0
    }
    &&& !h.v_closed() && !h.v_req_known(x) && fed ==> ans_done(c, es, x) && rx_of(bt, x).len() == 0
}

/// `ans_one` of every request stream, what a GOAWAY promises of them (`tops_ok`), and that every peer stream's `hd` is the bytes it was
/// fed (`heard_all`), by which h3 judges the unidirectional ones (`uni_said`).
#[verifier::opaque]
pub open spec fn ans_ok(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    bt: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
) -> bool {
    &&& forall|x: u64| x % 4 == 0 ==> #[trigger] ans_one(c, h, es, bt, em(x), hd(x), x)
    &&& tops_ok(h, em, hd)
    &&& heard_all(c, es, bt, hd)
    &&& uni_said(h, hd)
}

/// A connection step that hands over no event: every stream's count and end stay.
#[verifier::opaque]
pub open spec fn ans_kept(c0: SpecConn, es0: Option<Streams>, c1: SpecConn, es1: Option<Streams>) -> bool {
    &&& forall|x: u64| #![trigger ans_cnt(c1, es1, x)] #![trigger ans_done(c1, es1, x)]
        ans_cnt(c1, es1, x) == ans_cnt(c0, es0, x) && (ans_done(c0, es0, x) ==> ans_done(c1, es1, x))
    &&& handed_kept(c0, es0, c1, es1)
    // The sending parts reset and ended stay so (`crate::h3s_quits`).
    &&& sent_kept(c0, es0, c1, es1)
}

pub proof fn lemma_ans_refl(c: SpecConn, es: Option<Streams>)
    ensures
        ans_kept(c, es, c, es),
{
    reveal(ans_kept);
    lemma_handed_same(c, es, c, es);
    lemma_sends_same(c, c, es);
}

pub proof fn lemma_ans_trans(
    c0: SpecConn,
    es0: Option<Streams>,
    c1: SpecConn,
    es1: Option<Streams>,
    c2: SpecConn,
    es2: Option<Streams>,
)
    requires
        ans_kept(c0, es0, c1, es1),
        ans_kept(c1, es1, c2, es2),
    ensures
        ans_kept(c0, es0, c2, es2),
{
    reveal(ans_kept);
    lemma_handed_trans(c0, es0, c1, es1, c2, es2);
    lemma_sends_trans(c0, es0, c1, es1, c2, es2);
    assert forall|x: u64| #![trigger ans_cnt(c2, es2, x)] #![trigger ans_done(c2, es2, x)]
        ans_cnt(c2, es2, x) == ans_cnt(c0, es0, x) && (ans_done(c0, es0, x) ==> ans_done(c2, es2, x)) by {
        assert(ans_cnt(c1, es1, x) == ans_cnt(c0, es0, x));
    }
}

/// A kept count keeps the invariant.
pub proof fn lemma_ans_keep(
    c0: SpecConn,
    es0: Option<Streams>,
    c1: SpecConn,
    es1: Option<Streams>,
    h: SpecH3,
    bt: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
)
    requires
        ans_kept(c0, es0, c1, es1),
        ans_ok(c0, h, es0, bt, em, hd),
    ensures
        ans_ok(c1, h, es1, bt, em, hd),
{
    reveal(ans_kept);
    reveal(ans_ok);
    lemma_heard_keep(c0, es0, c1, es1, bt, hd);
    assert forall|x: u64| x % 4 == 0 implies #[trigger] ans_one(c1, h, es1, bt, em(x), hd(x), x) by {
        assert(ans_one(c0, h, es0, bt, em(x), hd(x), x));
        assert(ans_cnt(c1, es1, x) == ans_cnt(c0, es0, x));
    }
}

/// A connection op with `h3s_rx_step`.
pub proof fn lemma_ans_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
    ensures
        ans_kept(c0, es, c1, h3s_es_next(c0, c1, es)),
{
    reveal(ans_kept);
    let es1 = h3s_es_next(c0, c1, es);
    lemma_handed_step(c0, c1, h, es);
    lemma_sends_step(c0, c1, h, es);
    lemma_es_step(c0, c1, h, es);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    let v0 = event_views(c0.streams.events);
    let v1 = event_views(c1.streams.events);
    assert(v1 == v0 + n);
    assert forall|x: u64| #![trigger ans_cnt(c1, es1, x)] #![trigger ans_done(c1, es1, x)]
        ans_cnt(c1, es1, x) == ans_cnt(c0, es, x) && (ans_done(c0, es, x) ==> ans_done(c1, es1, x)) by {
        lemma_rx_of_add(v0, n, x);
        match (c0.streams.streams, c1.streams.streams) {
            (Some(s0), _) => {
                let s1 = es1->0;
                assert(s1.wf() && peer_rx(s0, s1, n));
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x));
                if s0.rx_ended(x) {
                    lemma_terminal_final(s0, s1, n, x);
                    assert(s1.rx_spec(x).events =~= s0.rx_spec(x).events);
                    lemma_ended_same(s0, s1, x);
                }
            },
            (None, Some(s1)) => {
                if es is Some {
                    lemma_ended_no_revival(c0, c1);
                }
                let s = choose|s: Streams| streams_fresh(s) && #[trigger] peer_rx(s, s1, n);
                assert(s.rx_spec(x).events.len() == 0);
                assert(s1.rx_spec(x).events == s.rx_spec(x).events + rx_of(n, x));
                assert(rx_of(v0, x).len() == 0);
            },
            (None, None) => {
                assert(v1 =~= v0);
            },
        }
    }
}

/// An op that leaves the streams and their events alone.
pub proof fn lemma_ans_same(c0: SpecConn, c1: SpecConn, es: Option<Streams>)
    requires
        c1.streams == c0.streams,
    ensures
        ans_kept(c0, es, c1, es),
{
    reveal(ans_kept);
    lemma_handed_same(c0, es, c1, es);
    lemma_sends_same(c0, c1, es);
}

/// A stream's release.
pub proof fn lemma_ans_release(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, id: u64)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        conn_release_step(c0, c1, id),
        c1.streams.events == c0.streams.events,
    ensures
        ans_kept(c0, es, c1, h3s_es_next(c0, c1, es)),
{
    reveal(ans_kept);
    let es1 = h3s_es_next(c0, c1, es);
    assert forall|x: u64| #![trigger ans_cnt(c1, es1, x)] #![trigger ans_done(c1, es1, x)]
        ans_cnt(c1, es1, x) == ans_cnt(c0, es, x) && (ans_done(c0, es, x) ==> ans_done(c1, es1, x)) by {
        if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
            assert(release_step(s0, s1, id));
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
            lemma_ended_same(s0, s1, x);
        }
    }
    assert forall|x: u64| #[trigger] evs_of(es1, x) == evs_of(es, x) by {
        if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
            assert(release_step(s0, s1, id));
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
        }
    }
    lemma_handed_same(c0, es, c1, es1);
    lemma_sends_release(c0, c1, h, es, id);
}

/// The poll hands the held events over: they are the batch to feed.
pub proof fn lemma_ans_poll(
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
        c1.streams.streams matches Some(s1) ==> s1.wf(),
        c1.streams.events.len() == 0,
        ans_ok(c0, h, es, Seq::empty(), em, hd),
    ensures
        ans_ok(c1, h, h3s_es_next(c0, c1, es), event_views(c0.streams.events), em, hd),
{
    reveal(ans_ok);
    let es1 = h3s_es_next(c0, c1, es);
    let bt = event_views(c0.streams.events);
    lemma_heard_poll(c0, c1, h, es, hd);
    assert(event_views(c1.streams.events) =~= Seq::<SpecStreamEvent>::empty());
    assert forall|x: u64| x % 4 == 0 implies #[trigger] ans_one(c1, h, es1, bt, em(x), hd(x), x) by {
        assert(ans_one(c0, h, es, Seq::empty(), em(x), hd(x), x));
        if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
            lemma_ended_same(s0, s1, x);
        }
    }
}

/// N8: an ended connection's held events dropped.
pub proof fn lemma_ans_clear(
    c0: SpecConn,
    c1: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
)
    requires
        c1.streams.streams is None,
        c1.streams.events.len() == 0,
        ans_ok(c0, h, es, Seq::empty(), em, hd),
    ensures
        ans_ok(c1, h, es, Seq::empty(), em, hd),
{
    reveal(ans_ok);
    lemma_heard_clear(c0, c1, es, hd);
    assert(event_views(c1.streams.events) =~= Seq::<SpecStreamEvent>::empty());
    assert forall|x: u64| x % 4 == 0 implies #[trigger] ans_one(c1, h, es, Seq::empty(), em(x), hd(x), x) by {
        assert(ans_one(c0, h, es, Seq::empty(), em(x), hd(x), x));
    }
}

/// Before any stream: nothing fed, nothing written.
pub proof fn lemma_ans_init(c: SpecConn, h: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>)
    requires
        c.streams.events.len() == 0,
        h3s_tracks_none(h),
        forall|x: u64| #[trigger] em(x) == Seq::<u8>::empty(),
        forall|x: u64| #[trigger] hd(x) == Seq::<u8>::empty(),
    ensures
        ans_ok(c, h, None, Seq::empty(), em, hd),
{
    reveal(ans_ok);
    assert forall|x: u64| x % 4 == 0 implies !#[trigger] h.v_req_known(x) by {
        assert(!h3s_tracks(h, x));
    }
    lemma_tops_init(h, em, hd);
    lemma_heard_none(c, hd);
    assert forall|y: u64| y % 4 == 2 implies !#[trigger] h.v_uni_known(y) by {
        assert(!h3s_tracks(h, y));
    }
    lemma_uni_init(h, hd);
    assert forall|x: u64| x % 4 == 0 implies #[trigger] ans_one(c, h, None, Seq::empty(), em(x), hd(x), x) by {
        assert(!h3s_tracks(h, x));
        assert(em(x).len() == 0 && hd(x).len() == 0);
    }
}

/// A freshly accepted connection: nothing fed, nothing written, whatever events it already holds.
pub proof fn lemma_ans_accept(c0: SpecConn, c1: SpecConn, h: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>)
    requires
        h3s_tracks_none(h),
        h3s_es_inv(c0, h, None),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        forall|x: u64| #[trigger] em(x) == Seq::<u8>::empty(),
        forall|x: u64| #[trigger] hd(x) == Seq::<u8>::empty(),
    ensures
        ans_ok(c1, h, h3s_es_next(c0, c1, None), Seq::empty(), em, hd),
{
    lemma_ans_init(c0, h, em, hd);
    lemma_ans_step(c0, c1, h, None);
    lemma_ans_keep(c0, None, c1, h3s_es_next(c0, c1, None), h, Seq::empty(), em, hd);
}

/// `h3s_asked` from the held heads' invariant and the streams'.
pub proof fn lemma_ans_asked(v: SpecH3Server, es: Option<Streams>)
    requires
        h3s_held_at(v.h3, v.held, None),
        h3_inv(v.h3),
        ans_ok(v.conn, v.h3, es, Seq::empty(), v.emitted, v.heard),
    ensures
        h3s_asked(v),
{
    reveal(h3s_held_at);
    reveal(h3s_asked);
    assert forall|id: u64| #[trigger] v.held.contains_key(id) && !v.h3.v_closed() implies id % 4 == 0 && v.v_emitted(id).len()
        == 0 && rfc_request_head(v.v_heard(id)) == Some(v.held[id]) by {
        assert(v.h3.v_req_answerable(id));
        assert(v.h3.v_req_known(id));
        lemma_ans_fed(v.conn, v.h3, es, v.emitted, v.heard, v.held, id);
    }
}

/// `h3s_heard_ok`, from the streams' invariant.
pub proof fn lemma_ans_heard(v: SpecH3Server, es: Option<Streams>)
    requires
        h3s_link(v.conn, es),
        ans_ok(v.conn, v.h3, es, Seq::empty(), v.emitted, v.heard),
    ensures
        h3s_heard_ok(v),
{
    reveal(ans_ok);
    lemma_heard_view(v, es);
}

pub proof fn lemma_ans_uni(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    bt: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
)
    requires
        ans_ok(c, h, es, bt, em, hd),
    ensures
        uni_said(h, hd),
{
    reveal(ans_ok);
}

/// What a GOAWAY promises, and that no unidirectional stream is in error, from the streams' invariant.
pub proof fn lemma_ans_tops(v: SpecH3Server, es: Option<Streams>)
    requires
        ans_ok(v.conn, v.h3, es, Seq::empty(), v.emitted, v.heard),
    ensures
        tops_ok(v.h3, v.emitted, v.heard),
        uni_said(v.h3, v.heard),
{
    reveal(ans_ok);
}

/// An h3 call that touches no request stream, with writes on none.
pub proof fn lemma_ans_frame(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    bt: Seq<SpecStreamEvent>,
    em0: spec_fn(u64) -> Seq<u8>,
    em1: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
)
    requires
        ans_ok(c, h0, es, bt, em0, hd),
        v_frame(h0, h1, None),
        tops_grew(h0, h1),
        forall|x: u64| x % 4 == 0 ==> #[trigger] em1(x) == em0(x),
    ensures
        ans_ok(c, h1, es, bt, em1, hd),
{
    reveal(ans_ok);
    lemma_tops_step(h0, h1, em0, em1, hd, hd, None);
    lemma_uni_frame(h0, h1, hd, hd, None);
    assert forall|x: u64| x % 4 == 0 implies #[trigger] ans_one(c, h1, es, bt, em1(x), hd(x), x) by {
        assert(ans_one(c, h0, es, bt, em0(x), hd(x), x));
        assert(em1(x) == em0(x));
        assert(h1.v_req_state(x) == h0.v_req_state(x) && h1.v_req_hist(x) == h0.v_req_hist(x));
    }
}

/// The bytes an event delivers to stream `x`.
pub open spec fn ev_bytes(e: SpecStreamEvent, x: u64) -> Seq<u8> {
    match e {
        SpecStreamEvent::Data { id, data, .. } => if id == x {
            data
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// `heard` after the event `e`.
pub open spec fn heard_after(hd: spec_fn(u64) -> Seq<u8>, e: SpecStreamEvent) -> spec_fn(u64) -> Seq<u8> {
    |x: u64| hd(x) + ev_bytes(e, x)
}

/// `emitted` after the outputs `o`.
pub open spec fn emitted_after(em: spec_fn(u64) -> Seq<u8>, o: Seq<SpecOutput>) -> spec_fn(u64) -> Seq<u8> {
    |x: u64| em(x) + writes_on(o, x)
}

pub proof fn lemma_cat_prefix(a: Seq<u8>, b: Seq<u8>)
    ensures
        a.is_prefix_of(a + b),
{
    assert((a + b).take(a.len() as int) =~= a);
}

/// What was emitted stays when `o` is.
proof fn lemma_emit_grows(em: spec_fn(u64) -> Seq<u8>, o: Seq<SpecOutput>)
    ensures
        h3s_em_grew(em, emitted_after(em, o)),
{
    assert forall|x: u64| (#[trigger] em(x)).is_prefix_of(emitted_after(em, o)(x)) by {
        lemma_cat_prefix(em(x), writes_on(o, x));
    }
}

/// `lemma_heard_next` for a batch.
proof fn lemma_heard_batch(c: SpecConn, es: Option<Streams>, rest: Seq<SpecStreamEvent>, hd: spec_fn(u64) -> Seq<u8>)
    requires
        rest.len() > 0,
        es is Some,
        h3s_batch_ok(es, rest),
        c.streams.events.len() == 0,
        heard_all(c, es, rest, hd),
    ensures
        heard_all(c, es, rest.skip(1), heard_after(hd, rest[0])),
{
    if let Some(id) = rx_event_id(rest[0]) {
        assert(h3s_suf_one(es->0, rest, id));
    }
    lemma_heard_next(c, es, rest, hd);
}

/// An event a closed h3 (or one with no state for the stream) is not given: the batch loses it, `heard` gains it.
pub proof fn lemma_ans_skip(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
)
    requires
        rest.len() > 0,
        es is Some,
        h3s_batch_ok(es, rest),
        c.streams.events.len() == 0,
        h.v_closed() || rest[0] is StopSending,
        ans_ok(c, h, es, rest, em, hd),
    ensures
        ans_ok(c, h, es, rest.skip(1), em, heard_after(hd, rest[0])),
        h3s_talked(em, hd, em, heard_after(hd, rest[0])),
{
    reveal(ans_ok);
    lemma_tops_skip(h, em, hd, rest[0]);
    lemma_uni_skip(h, hd, rest[0]);
    lemma_heard_batch(c, es, rest, hd);
    reveal(h3s_talked);
    let hd1 = heard_after(hd, rest[0]);
    assert(event_views(c.streams.events) =~= Seq::<SpecStreamEvent>::empty());
    assert forall|x: u64| x % 4 == 0 implies #[trigger] ans_one(c, h, es, rest.skip(1), em(x), hd1(x), x) by {
        assert(ans_one(c, h, es, rest, em(x), hd(x), x));
        lemma_first_of(rest, x);
        assert(h3s_suf_one(es->0, rest, x));
        if rx_event_id(rest[0]) != Some(x) {
            assert(hd1(x) =~= hd(x));
        }
    }
}

/// The batch's first event is `x`'s, or `x`'s events are all in the rest.
pub proof fn lemma_first_of(rest: Seq<SpecStreamEvent>, x: u64)
    requires
        rest.len() > 0,
    ensures
        rx_of(rest, x).len() == rx_of(rest.skip(1), x).len() + if rx_event_id(rest[0]) == Some(x) {
            1int
        } else {
            0int
        },
{
    lemma_rx_of_add(rest.take(1), rest.skip(1), x);
    assert(rest.take(1) + rest.skip(1) =~= rest);
    assert(rest.take(1).drop_last() =~= Seq::<SpecStreamEvent>::empty());
    assert(rest.take(1).last() == rest[0]);
    assert(rx_of(Seq::<SpecStreamEvent>::empty(), x) =~= Seq::<SpecStreamEvent>::empty());
}

/// A call on stream `id` leaves another one alone.
proof fn lemma_ans_other(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: Seq<u8>,
    hd: Seq<u8>,
    id: u64,
    o: Seq<SpecOutput>,
    x: u64,
)
    requires
        rest.len() > 0,
        rx_event_id(rest[0]) != Some(x),
        x != id,
        v_frame(h0, h1, Some(id)),
        !h0.v_closed(),
        h3_writes_only(o, id),
        ans_one(c, h0, es, rest, em, hd, x),
    ensures
        ans_one(c, h1, es, rest.skip(1), em + writes_on(o, x), hd + ev_bytes(rest[0], x), x),
        h3s_talk_one(em, hd, em + writes_on(o, x), hd + ev_bytes(rest[0], x)),
{
    lemma_first_of(rest, x);
    lemma_writes_other(o, id, x);
    assert(em + writes_on(o, x) =~= em);
    assert(hd + ev_bytes(rest[0], x) =~= hd);
    assert(h1.v_req_state(x) == h0.v_req_state(x) && h1.v_req_hist(x) == h0.v_req_hist(x));
}

proof fn lemma_data_frame(h0: SpecH3, h1: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<h3::conn::Output>)
    requires
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
    ensures
        v_frame(h0, h1, Some(id)),
{
}

/// `on_stream_data`: the invariant kept, and what it wrote answers the stream's bytes, on a stream not written yet.
pub proof fn lemma_ans_data(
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
    o1: Seq<h3::conn::Output>,
)
    requires
        es is Some,
        es->0.wf(),
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Data { id, data, fin }),
        h3s_batch_ok(es, rest),
        c.streams.events.len() == 0,
        !h0.v_closed(),
        h3_inv(h0),
        h3_head_ok(h0),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_writes_new(h0, h1, outs_view(o1)),
        h3_writes_only(outs_view(o1), id),
        h3_fed_kept(h0, h1, id, fin),
        h3s_batch_fin(h0, rest),
        crate::h3s_rxall::h3s_rx_all(c, h0, es, rest, None),
        ans_ok(c, h0, es, rest, em, hd),
    ensures
        ans_ok(c, h1, es, rest.skip(1), emitted_after(em, outs_view(o1)), heard_after(hd, rest[0])),
        h3s_talked(em, hd, emitted_after(em, outs_view(o1)), heard_after(hd, rest[0])),
{
    hide(h3_step_on_stream_data);
    hide(ans_one);
    hide(h3s_talk_one);
    let o = outs_view(o1);
    let em1 = emitted_after(em, o);
    let hd1 = heard_after(hd, rest[0]);
    lemma_data_frame(h0, h1, id, data, fin, o1);
    assert forall|x: u64| #![trigger ans_one(c, h1, es, rest.skip(1), em1(x), hd1(x), x)]
        #![trigger h3s_talk_one(em(x), hd(x), em1(x), hd1(x))]
        x % 4 == 0 implies ans_one(c, h1, es, rest.skip(1), em1(x), hd1(x), x) && h3s_talk_one(em(x), hd(x), em1(x), hd1(x)) by {
        assert(ans_one(c, h0, es, rest, em(x), hd(x), x)) by {
            reveal(ans_ok);
        }
        if x == id {
            lemma_ans_data_one(c, h0, h1, es, rest, em(x), hd(x), id, data, fin, o1);
        } else {
            lemma_ans_other(c, h0, h1, es, rest, em(x), hd(x), id, o, x);
        }
    }
    assert(tops_ok(h0, em, hd)) by {
        reveal(ans_ok);
    }
    lemma_tops_data(h0, h1, em, hd, id, data, fin, o1);
    lemma_ans_begun(c, h0, es, rest, em, hd, id, data, fin);
    assert(uni_said(h0, hd)) by {
        reveal(ans_ok);
    }
    lemma_uni_data(h0, h1, hd, id, data, fin, o1);
    reveal(ans_ok);
    lemma_heard_batch(c, es, rest, hd);
    reveal(h3s_talked);
    lemma_emit_grows(em, o);
}

/// The stream of the batch's first event, not ended yet: what was heard of it is h3's copy, or nothing if h3 does not track it.
pub proof fn lemma_ans_begun(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
)
    requires
        es is Some,
        es->0.wf(),
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Data { id, data, fin }),
        h3s_batch_ok(es, rest),
        c.streams.events.len() == 0,
        !h.v_closed(),
        crate::h3s_rxall::h3s_rx_all(c, h, es, rest, None),
        ans_ok(c, h, es, rest, em, hd),
    ensures
        id % 4 == 2 && !h.v_uni_known(id) ==> hd(id).len() == 0,
        id % 4 == 0 ==> (if h.v_req_receiving(id) { h.v_req_hist(id).0 == hd(id) } else { !h.v_req_known(id) ==> hd(id).len() == 0 }),
{
    reveal(ans_ok);
    let s = es->0;
    if id % 4 == 0 {
        assert(ans_one(c, h, es, rest, em(id), hd(id), id));
        lemma_first_of(rest, id);
    }
    if id % 4 == 2 && !h.v_uni_known(id) {
        assert(h3s_suf_one(s, rest, id));
        crate::h3s_rxall::lemma_rx_next(c, s, rest, id);
        assert(crate::h3s_rxall::rx_one(c, h, es, crate::h3s_rxall::rx_gone(c, rest), crate::h3s_rxall::rx_bt(rest, None, id), id)) by {
            reveal(crate::h3s_rxall::h3s_rx_all);
        }
        assert(crate::h3s_rxall::rx_fed(c, s, rest, id).len() == 0);
        assert(heard_on(c, es, rest, hd(id), id)) by {
            reveal(heard_all);
        }
        assert(event_views(c.streams.events) =~= Seq::<SpecStreamEvent>::empty());
        assert(rx_of(event_views(c.streams.events), id).len() == 0);
        assert(hd(id).len() == 0);
    }
}

/// `lemma_ans_data` on the stream fed.
proof fn lemma_ans_data_one(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: Seq<u8>,
    hd: Seq<u8>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<h3::conn::Output>,
)
    requires
        es is Some,
        es->0.wf(),
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Data { id, data, fin }),
        h3s_batch_ok(es, rest),
        c.streams.events.len() == 0,
        id % 4 == 0,
        !h0.v_closed(),
        h3_inv(h0),
        h3_head_ok(h0),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_writes_new(h0, h1, outs_view(o1)),
        h3_fed_kept(h0, h1, id, fin),
        h3s_batch_fin(h0, rest),
        ans_one(c, h0, es, rest, em, hd, id),
    ensures
        ans_one(c, h1, es, rest.skip(1), em + writes_on(outs_view(o1), id), hd + data, id),
        h3s_talk_one(em, hd, em + writes_on(outs_view(o1), id), hd + data),
{
    hide(own_answer);
    let o = outs_view(o1);
    let w = writes_on(o, id);
    lemma_data_kept(h0, h1, id, data, fin, o1);
    if w.len() > 0 {
        lemma_unwritten(h0, o, id);
        if h0.v_req_known(id) {
            assert(h3::api_spec::h3_glue::h3_head_one(h0, id));
        }
    }
    if fin {
        lemma_batch_terminal(es, rest, id);
    }
    lemma_first_of(rest, id);
    lemma_ans_data_fed(c, h0, h1, es, rest, em, hd, id, data, fin, w);
}

/// No bytes ask for no answer.
proof fn lemma_nothing_asked()
    ensures
        rfc_own_status(Seq::<u8>::empty()) is None,
{
    reveal(rfc_own_status);
    assert(h3::frame::rfc_frame_header(Seq::<u8>::empty()) is None);
}

/// `lemma_ans_data_one` from what the call did to the stream (`data_kept`).
proof fn lemma_ans_data_fed(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: Seq<u8>,
    hd: Seq<u8>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    w: Seq<u8>,
)
    requires
        es is Some,
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Data { id, data, fin }),
        h3s_suf_one(es->0, rest, id),
        c.streams.events.len() == 0,
        !h0.v_closed(),
        data_kept(h0, h1, id, data, w),
        w.len() > 0 && h0.v_req_known(id) ==> !h0.v_req_state(id)->0.resp_open && h0.v_req_receiving(id) && rfc_own_status(h0.v_req_hist(id).0) is None,
        fin ==> es->0.rx_ended(id) && rx_of(rest.skip(1), id).len() == 0,
        !h1.v_req_known(id) && !h1.v_closed() ==> fin,
        ans_one(c, h0, es, rest, em, hd, id),
    ensures
        ans_one(c, h1, es, rest.skip(1), em + w, hd + data, id),
        h3s_talk_one(em, hd, em + w, hd + data),
{
    hide(own_answer);
    assert(event_views(c.streams.events) =~= Seq::<SpecStreamEvent>::empty());
    lemma_first_of(rest, id);
    let known = h0.v_req_known(id);
    // A stream h3 does not track that still has an event to feed was fed nothing.
    if !known {
        assert(em =~= Seq::<u8>::empty() && hd =~= Seq::<u8>::empty());
    }
    let fed = h0.v_req_receiving(id) || !known;
    if fed {
        assert(hd + data =~= bytes_fed(h0, id, data));
    }
    if w.len() > 0 {
        assert(em =~= Seq::<u8>::empty());
        assert(em + w =~= w);
        lemma_nothing_asked();
    } else {
        assert(em + w =~= em);
    }
    if known && h0.v_req_state(id)->0.head {
        let b = h0.v_req_hist(id).0;
        assert((hd + data).take(b.len() as int) =~= hd.take(b.len() as int));
    }
}

/// A stream h3 writes was not quiet: h3 did not track it, or was receiving it with no head yet, so no response began.
proof fn lemma_unwritten(h0: SpecH3, o: Seq<SpecOutput>, id: u64)
    requires
        !h0.v_closed(),
        h3_head_ok(h0),
        id % 4 == 0,
        writes_on(o, id).len() > 0,
        forall|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite ==> !h3_quiet(h0, o[i]->StreamWrite_stream_id),
    ensures
        !h3_quiet(h0, id),
        h0.v_req_known(id) ==> h0.v_req_receiving(id) && !h0.v_req_state(id)->0.resp_open && !h0.v_req_state(id)->0.head,
    decreases o.len(),
{
    if o.len() > 0 {
        let d = o.drop_last();
        if writes_on(d, id).len() > 0 {
            assert forall|i: int| 0 <= i < d.len() && (#[trigger] d[i]) is StreamWrite implies !h3_quiet(
                h0,
                d[i]->StreamWrite_stream_id,
            ) by {
                assert(d[i] == o[i]);
            }
            lemma_unwritten(h0, d, id);
        } else {
            let l = o.len() - 1;
            assert(o[l] == o.last());
            assert(o[l] is StreamWrite && o[l]->StreamWrite_stream_id == id);
        }
    }
}

/// `on_stream_reset` and `on_stop_sending`: nothing written on a request stream, nothing heard.
pub proof fn lemma_ans_reset(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    code: u64, unread: bool,
    o1: Seq<h3::conn::Output>,
)
    requires
        es is Some,
        es->0.wf(),
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Reset { id, code }),
        h3s_batch_ok(es, rest),
        c.streams.events.len() == 0,
        !h0.v_closed(),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1),
        h3_writes_new(h0, h1, outs_view(o1)),
        h3_writes_only(outs_view(o1), id),
        ans_ok(c, h0, es, rest, em, hd),
    ensures
        ans_ok(c, h1, es, rest.skip(1), emitted_after(em, outs_view(o1)), heard_after(hd, rest[0])),
        h3s_talked(em, hd, emitted_after(em, outs_view(o1)), heard_after(hd, rest[0])),
{
    let o = outs_view(o1);
    let em1 = emitted_after(em, o);
    let hd1 = heard_after(hd, rest[0]);
    assert(event_views(c.streams.events) =~= Seq::<SpecStreamEvent>::empty());
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    reveal(ans_ok);
    lemma_tops_reset(h0, h1, em, hd, id, code, unread, o1);
    lemma_uni_reset(h0, h1, hd, id, code, unread, o1);
    lemma_heard_batch(c, es, rest, hd);
    reveal(h3s_talked);
    lemma_emit_grows(em, o);
    lemma_batch_terminal(es, rest, id);
    assert forall|x: u64| #![trigger ans_one(c, h1, es, rest.skip(1), em1(x), hd1(x), x)]
        #![trigger h3s_talk_one(em(x), hd(x), em1(x), hd1(x))]
        x % 4 == 0 implies ans_one(c, h1, es, rest.skip(1), em1(x), hd1(x), x) && h3s_talk_one(em(x), hd(x), em1(x), hd1(x)) by {
        assert(ans_one(c, h0, es, rest, em(x), hd(x), x));
        lemma_first_of(rest, x);
        if x == id {
            lemma_reset_writes(id, h0.v_req_state(id), unread);
        } else {
            lemma_writes_other(o, id, x);
            assert(h1.v_req_state(x) == h0.v_req_state(x) && h1.v_req_hist(x) == h0.v_req_hist(x));
        }
        assert(em1(x) =~= em(x));
        assert(hd1(x) =~= hd(x));
    }
}

/// A reset's outputs write nothing.
proof fn lemma_reset_writes(id: u64, s: Option<ReqState>, unread: bool)
    ensures
        writes_on(reset_outs(id, s, unread), id) == Seq::<u8>::empty(),
{
    let o = reset_outs(id, s, unread);
    reveal_with_fuel(writes_on, 3);
    assert(writes_on(o, id) =~= Seq::<u8>::empty());
}

pub proof fn lemma_ans_stop(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    code: u64,
    o1: Seq<h3::conn::Output>,
)
    requires
        es is Some,
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::StopSending { id, code }),
        id % 4 != 2,
        c.streams.events.len() == 0,
        !h0.v_closed(),
        h3s_fin_ok(c, h0, es),
        h3s_batch_fin(h0, rest),
        h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
        h3_writes_only(outs_view(o1), id),
        ans_ok(c, h0, es, rest, em, hd),
    ensures
        ans_ok(c, h1, es, rest.skip(1), emitted_after(em, outs_view(o1)), heard_after(hd, rest[0])),
        h3s_talked(em, hd, emitted_after(em, outs_view(o1)), heard_after(hd, rest[0])),
{
    let o = outs_view(o1);
    let em1 = emitted_after(em, o);
    let hd1 = heard_after(hd, rest[0]);
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    reveal(ans_ok);
    lemma_tops_stop(h0, h1, em, hd, id, code, o1);
    lemma_uni_skip(h0, hd, rest[0]);
    lemma_uni_frame(h0, h1, hd1, hd1, Some(id));
    lemma_heard_next(c, es, rest, hd);
    reveal(h3s_talked);
    lemma_emit_grows(em, o);
    assert forall|x: u64| #![trigger ans_one(c, h1, es, rest.skip(1), em1(x), hd1(x), x)]
        #![trigger h3s_talk_one(em(x), hd(x), em1(x), hd1(x))]
        x % 4 == 0 implies ans_one(c, h1, es, rest.skip(1), em1(x), hd1(x), x) && h3s_talk_one(em(x), hd(x), em1(x), hd1(x)) by {
        assert(ans_one(c, h0, es, rest, em(x), hd(x), x));
        lemma_first_of(rest, x);
        if x != id {
            lemma_writes_other(o, id, x);
            assert(h1.v_req_state(x) == h0.v_req_state(x) && h1.v_req_hist(x) == h0.v_req_hist(x));
        } else {
            assert(o =~= Seq::<SpecOutput>::empty());
        }
        assert(em1(x) =~= em(x));
        assert(hd1(x) =~= hd(x));
    }
}

/// `send_response`, `send_body` and `on_stop_sending` for a cancel, on request stream `id` outside a feed: something is
/// written on it only if a response could begin or had begun, and then none can begin any more.
pub proof fn lemma_ans_send(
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
        id % 4 == 0,
        h3s_fin_ok(c, h0, es),
        h3_send_step(h0, h1, id),
        h1.v_highest_accepted() == h0.v_highest_accepted(),
        h1.v_goaways() == h0.v_goaways(),
        h3_kept(h0, h1, id, false),
        em1(id) != em(id) ==> !h0.v_closed() && h0.v_req_known(id) && h0.v_req_state(id)->0.send_open && (h0.v_req_state(id)->0.head || h0.v_req_state(id)->0.resp_open)
            && !h1.v_req_answerable(id) && (h1.v_req_known(id) && h1.v_req_state(id)->0.send_open
            ==> h1.v_req_state(id)->0.resp_open),
        em(id).len() <= em1(id).len(),
        !h1.v_closed() && h1.v_req_known(id) && h1.v_req_state(id)->0.resp_open ==> em1(id).len() > 0 || h0.v_req_known(id)
            && h0.v_req_state(id)->0.resp_open,
        forall|x: u64| x % 4 == 0 && x != id ==> #[trigger] em1(x) == em(x),
        ans_ok(c, h0, es, Seq::empty(), em, hd),
    ensures
        ans_ok(c, h1, es, Seq::empty(), em1, hd),
{
    reveal(ans_ok);
    assert(top_one(h1, em1(id), hd(id), id)) by {
        reveal(tops_ok);
        assert(top_one(h0, em(id), hd(id), id));
    }
    lemma_tops_step(h0, h1, em, em1, hd, hd, Some(id));
    lemma_uni_frame(h0, h1, hd, hd, Some(id));
    assert forall|x: u64| x % 4 == 0 implies #[trigger] ans_one(c, h1, es, Seq::empty(), em1(x), hd(x), x) by {
        assert(ans_one(c, h0, es, Seq::empty(), em(x), hd(x), x));
        if x != id {
            assert(em1(x) == em(x));
            assert(h1.v_req_state(x) == h0.v_req_state(x) && h1.v_req_hist(x) == h0.v_req_hist(x));
        } else if !h0.v_closed() && h0.v_req_known(id) && !h1.v_req_known(id) {
            assert(h3s_drained(c, es, id));
        }
    }
}

/// No output leaves `emitted` as it is.
pub proof fn lemma_emitted_none(em: spec_fn(u64) -> Seq<u8>, o: Seq<SpecOutput>)
    requires
        o.len() == 0,
    ensures
        emitted_after(em, o) == em,
{
    assert forall|x: u64| #[trigger] emitted_after(em, o)(x) == em(x) by {
        assert(em(x) + writes_on(o, x) =~= em(x));
    }
    assert(emitted_after(em, o) =~= em);
}

/// What an accepted response leaves of its stream's state, and where it writes.
pub proof fn lemma_resp_state(
    h0: SpecH3,
    h1: SpecH3,
    id: u64,
    resp: h3::message::SpecResponse,
    fin: bool,
    o1: Seq<h3::conn::Output>,
    r: Result<(), ()>,
)
    requires
        h3_step_send_response(h0, h1, id, resp, fin, Seq::empty(), o1, r),
    ensures
        h3_writes_only(outs_view(o1), id),
        r is Err ==> o1.len() == 0,
        h1.v_highest_accepted() == h0.v_highest_accepted(),
        h1.v_goaways() == h0.v_goaways(),
        r is Ok ==> !h0.v_closed() && h0.v_req_answerable(id) && !h1.v_req_answerable(id) && (h1.v_req_known(id)
            && h1.v_req_state(id)->0.send_open ==> h1.v_req_state(id)->0.resp_open) && writes_on(outs_view(o1), id).len() > 0,
        r is Err ==> h1.v_req_state(id) == h0.v_req_state(id),
{
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    if r is Ok {
        let o = outs_view(o1);
        assert(one_response_f(o, id, resp, fin));
        h3::api_spec::h3_own::lemma_wire_says(o[0]->StreamWrite_data, resp);
        assert(o.drop_last() =~= Seq::<SpecOutput>::empty());
        assert(writes_on(o.drop_last(), id) == Seq::<u8>::empty());
        assert(o.last() == o[0]);
        assert(writes_on(o, id) =~= o[0]->StreamWrite_data);
    }
}

/// The outputs of a call that writes only stream `id` leave the others' `emitted`.
pub proof fn lemma_emitted_only(em: spec_fn(u64) -> Seq<u8>, o: Seq<SpecOutput>, id: u64)
    requires
        h3_writes_only(o, id),
    ensures
        forall|x: u64| x != id ==> #[trigger] emitted_after(em, o)(x) == em(x),
{
    assert forall|x: u64| x != id implies #[trigger] emitted_after(em, o)(x) == em(x) by {
        lemma_writes_other(o, id, x);
        assert(em(x) + writes_on(o, x) =~= em(x));
    }
}

pub proof fn lemma_ans_response(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    resp: h3::message::SpecResponse,
    fin: bool,
    o1: Seq<h3::conn::Output>,
    r: Result<(), ()>,
)
    requires
        id % 4 == 0,
        h3s_fin_ok(c, h0, es),
        h3_send_step(h0, h1, id),
        h3_kept(h0, h1, id, false),
        ans_ok(c, h0, es, Seq::empty(), em, hd),
        h3_step_send_response(h0, h1, id, resp, fin, Seq::empty(), o1, r),
    ensures
        ans_ok(c, h1, es, Seq::empty(), emitted_after(em, outs_view(o1)), hd),
{
    hide(h3_step_send_response);
    lemma_resp_state(h0, h1, id, resp, fin, o1, r);
    lemma_emitted_only(em, outs_view(o1), id);
    if r is Err {
        lemma_emitted_none(em, outs_view(o1));
    }
    lemma_ans_send(c, h0, h1, es, em, emitted_after(em, outs_view(o1)), hd, id);
}

pub proof fn lemma_ans_body(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<h3::conn::Output>,
    r: Result<(), ()>,
)
    requires
        id % 4 == 0,
        h3s_fin_ok(c, h0, es),
        h3_send_step(h0, h1, id),
        h3_kept(h0, h1, id, false),
        ans_ok(c, h0, es, Seq::empty(), em, hd),
        h3_step_send_body(h0, h1, id, data, fin, Seq::empty(), o1, r),
    ensures
        r is Ok ==> em(id).len() > 0,
        ans_ok(c, h1, es, Seq::empty(), emitted_after(em, outs_view(o1)), hd),
{
    hide(h3_step_send_body);
    // `lemma_resp_state` for a body piece
    assert({
        &&& h3_writes_only(outs_view(o1), id)
        &&& r is Err ==> o1.len() == 0
        &&& h1.v_highest_accepted() == h0.v_highest_accepted()
        &&& h1.v_goaways() == h0.v_goaways()
        &&& r is Ok ==> !h0.v_closed() && h0.v_req_body_open(id) && !h1.v_req_answerable(id) && (h1.v_req_known(id)
            && h1.v_req_state(id)->0.send_open ==> h1.v_req_state(id)->0.resp_open)
        &&& !h1.v_closed() && h1.v_req_known(id) && h1.v_req_state(id)->0.resp_open ==> h0.v_req_known(id) && h0.v_req_state(id)->0.resp_open
    }) by {
        reveal(h3_step_send_body);
        h3::api_spec::h3_codes::lemma_added_empty(o1);
    }
    assert(r is Ok ==> em(id).len() > 0) by {
        reveal(ans_ok);
        assert(ans_one(c, h0, es, Seq::empty(), em(id), hd(id), id));
    }
    lemma_emitted_only(em, outs_view(o1), id);
    if r is Err {
        lemma_emitted_none(em, outs_view(o1));
    }
    lemma_ans_send(c, h0, h1, es, em, emitted_after(em, outs_view(o1)), hd, id);
}

/// A tracked stream with its head was fed.
pub proof fn lemma_ans_fed(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    held: Map<u64, SpecRequest>,
    id: u64,
)
    requires
        ans_ok(c, h, es, Seq::empty(), em, hd),
        id % 4 == 0,
        !h.v_closed(),
        h.v_req_answerable(id),
        rfc_request_head(h.v_req_hist(id).0) == Some(held[id]),
    ensures
        em(id).len() == 0,
        rfc_request_head(hd(id)) == Some(held[id]),
        hd(id).len() > 0,
        ans_cnt(c, es, id) > 0,
{
    reveal(ans_ok);
    assert(ans_one(c, h, es, Seq::empty(), em(id), hd(id), id));
    let b = h.v_req_hist(id).0;
    let d = hd(id).skip(b.len() as int);
    assert(b + d =~= hd(id));
    lemma_request_head_stays(b, d);
    assert(rfc_request_head(Seq::<u8>::empty()) is None) by {
        reveal(rfc_request_head);
        h3::frame::lemma_frame_header_bounds(Seq::<u8>::empty());
    }
    if hd(id).len() == 0 {
        assert(hd(id) =~= Seq::<u8>::empty());
    }
}

/// `start` and `shutdown`: writes on our control stream only, no request stream touched.
pub proof fn lemma_ans_other_ids(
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
        ans_ok(c, h0, es, bt, em, hd),
        v_frame(h0, h1, None),
        tops_grew(h0, h1),
        h3_writes_only(o, id),
        id % 4 != 0,
    ensures
        ans_ok(c, h1, es, bt, emitted_after(em, o), hd),
        h3s_talked(em, hd, emitted_after(em, o), hd),
{
    reveal(h3s_talked);
    let em1 = emitted_after(em, o);
    lemma_emit_grows(em, o);
    assert forall|x: u64| x % 4 == 0 implies #[trigger] em1(x) == em(x) by {
        lemma_writes_other(o, id, x);
        assert(em(x) + writes_on(o, x) =~= em(x));
    }
    lemma_ans_frame(c, h0, h1, es, bt, em, em1, hd);
}

// =============================================================================
// h3's own writes over several calls
// =============================================================================

pub proof fn lemma_talked_refl(em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>)
    ensures
        h3s_talked(em, hd, em, hd),
{
    reveal(h3s_talked);
}

pub proof fn lemma_talked_trans(
    em0: spec_fn(u64) -> Seq<u8>,
    hd0: spec_fn(u64) -> Seq<u8>,
    em1: spec_fn(u64) -> Seq<u8>,
    hd1: spec_fn(u64) -> Seq<u8>,
    em2: spec_fn(u64) -> Seq<u8>,
    hd2: spec_fn(u64) -> Seq<u8>,
)
    requires
        h3s_talked(em0, hd0, em1, hd1),
        h3s_talked(em1, hd1, em2, hd2),
    ensures
        h3s_talked(em0, hd0, em2, hd2),
{
    reveal(h3s_talked);
    assert forall|x: u64| (#[trigger] em0(x)).is_prefix_of(em2(x)) by {
        assert(em1(x).is_prefix_of(em2(x)));
        assert(em2(x).take(em0(x).len() as int) =~= em1(x).take(em0(x).len() as int));
    }
    assert forall|x: u64| x % 4 == 0 implies #[trigger] h3s_talk_one(em0(x), hd0(x), em2(x), hd2(x)) by {
        assert(h3s_talk_one(em0(x), hd0(x), em1(x), hd1(x)));
        assert(h3s_talk_one(em1(x), hd1(x), em2(x), hd2(x)));
        let d = hd2(x).skip(hd1(x).len() as int);
        assert(hd1(x) + d =~= hd2(x));
        lemma_own_status_stays(hd1(x), d);
        let e = hd1(x).skip(hd0(x).len() as int);
        assert(hd0(x) + e =~= hd1(x));
        lemma_own_status_stays(hd0(x), e);
        assert(hd0(x).is_prefix_of(hd2(x))) by {
            assert(hd2(x).take(hd0(x).len() as int) =~= hd0(x)) by {
                assert(hd1(x).take(hd0(x).len() as int) =~= hd0(x));
                assert(hd2(x).take(hd1(x).len() as int) =~= hd1(x));
            }
        }
    }
}

} // verus!
