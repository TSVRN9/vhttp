//! What HTTP/3 was given when it closed the connection. In the pump that closes, the events are fed one by one, and `heard` after the
//! call that closed is the bytes h3 was given: `cut_why` says that the code it closed with is an error of those bytes
//! (`h3_close_why`), and `fed_from` that they are the first the frames carry. Events left in the batch are not h3's any more.
//! h3 judges a client's unidirectional stream by its own copy of the bytes and of the critical streams seen: `uni_said` ties them to
//! `heard`. Part of `h3s_ans::ans_ok`. Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::h3s_closes::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3s_ans::{ev_bytes, heard_after};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::api_spec::conn_rx::*;
#[cfg(verus_keep_ghost)]  // a proof fn: erased in a plain build
use crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec;
use crate::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api_spec::p9c::closed_with;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3s_g1::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3s_heard::*;
#[cfg(verus_keep_ghost)]  // a proof fn: erased in a plain build
use crate::h3s_rxrun::lemma_prefix_later;
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
use crate::recv_stream::*;
use crate::streams::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api_spec::h3_must::{req_input, uni_input};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use h3::api_spec::h3_refused::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api_spec::h3_step::*;
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api_spec::h3_vocab::*;
use h3::codes::*;
use h3::conn::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::request::{rfc_request_stream, ReqError};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::uni::{kind_of_bytes, rfc_uni_stream};
#[allow(unused_imports)]
use h3::uni::UniKind;

verus! {

/// The client's unidirectional stream `y`, on which `hd` was heard: h3's copy of the bytes of one it tracks is `hd`, and one it does
/// not track (not begun, or ended) is no critical stream. Neither is in error (`rfc_uni_stream`; a push stream always is).
pub open spec fn uni_one(h: SpecH3, hd: Seq<u8>, y: u64) -> bool {
    if h.v_uni_known(y) {
        h.v_uni_hist(y).0 == hd && rfc_uni_stream(hd, false, h.v_uni_hist(y).1).1 is None
    } else {
        !critical(kind_of_bytes(hd)) && !uni_push(hd)
    }
}

/// The bytes `b` are a push stream's, which a client must not open.
pub open spec fn uni_push(b: Seq<u8>) -> bool {
    wire::varint::rfc_varint_decode(b) matches Some((_, ty)) && ty == STREAM_PUSH
}

/// `uni_one` of every one, while h3 is open.
#[verifier::opaque]
pub open spec fn uni_said(h: SpecH3, hd: spec_fn(u64) -> Seq<u8>) -> bool {
    !h.v_closed() ==> forall|y: u64| y % 4 == 2 ==> #[trigger] uni_one(h, hd(y), y)
}

/// A push stream is in error from its type on.
pub proof fn lemma_push_err(b: Seq<u8>, fin: bool, s: h3::uni::SeenUni)
    requires
        uni_push(b),
    ensures
        rfc_uni_stream(b, fin, s).1 is Some,
{
}

proof fn lemma_kind_none()
    ensures
        kind_of_bytes(Seq::<u8>::empty()) is Undetermined,
        !uni_push(Seq::empty()),
{
    assert(wire::varint::rfc_varint_decode(Seq::<u8>::empty()) is None);
}

/// Before any stream.
pub proof fn lemma_uni_init(h: SpecH3, hd: spec_fn(u64) -> Seq<u8>)
    requires
        forall|y: u64| y % 4 == 2 ==> !#[trigger] h.v_uni_known(y),
        forall|x: u64| #[trigger] hd(x) == Seq::<u8>::empty(),
    ensures
        uni_said(h, hd),
{
    reveal(uni_said);
    lemma_kind_none();
    assert forall|y: u64| y % 4 == 2 implies #[trigger] uni_one(h, hd(y), y) by {
        assert(hd(y) == Seq::<u8>::empty());
        assert(!h.v_uni_known(y));
    }
}

/// A call on no unidirectional stream of the client's, or none at all.
pub proof fn lemma_uni_frame(h0: SpecH3, h1: SpecH3, hd0: spec_fn(u64) -> Seq<u8>, hd1: spec_fn(u64) -> Seq<u8>, id: Option<u64>)
    requires
        uni_said(h0, hd0),
        h0.v_closed() ==> h1.v_closed(),
        !h1.v_closed() ==> v_frame(h0, h1, id),
        id matches Some(x) ==> x % 4 != 2,
        !h1.v_closed() ==> forall|y: u64| y % 4 == 2 ==> #[trigger] hd1(y) == hd0(y),
    ensures
        uni_said(h1, hd1),
{
    reveal(uni_said);
    if !h1.v_closed() {
        assert forall|y: u64| y % 4 == 2 implies #[trigger] uni_one(h1, hd1(y), y) by {
            assert(uni_one(h0, hd0(y), y));
            assert(hd1(y) == hd0(y));
            assert(h1.v_uni_known(y) == h0.v_uni_known(y) && h1.v_uni_hist(y) == h0.v_uni_hist(y));
        }
    }
}

/// An event with no byte for a unidirectional stream, or one a closed h3 is not given.
pub proof fn lemma_uni_skip(h: SpecH3, hd: spec_fn(u64) -> Seq<u8>, e: SpecStreamEvent)
    requires
        uni_said(h, hd),
        h.v_closed() || !(e is Data),
    ensures
        uni_said(h, heard_after(hd, e)),
{
    reveal(uni_said);
    if !h.v_closed() {
        assert forall|y: u64| y % 4 == 2 implies #[trigger] uni_one(h, heard_after(hd, e)(y), y) by {
            assert(uni_one(h, hd(y), y));
            assert(heard_after(hd, e)(y) =~= hd(y));
        }
    }
}

/// `on_stream_data`.
#[verifier::spinoff_prover]
pub proof fn lemma_uni_data(h0: SpecH3, h1: SpecH3, hd: spec_fn(u64) -> Seq<u8>, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        !h0.v_closed(),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        id % 4 == 2 && !h0.v_uni_known(id) ==> hd(id).len() == 0,
        uni_said(h0, hd),
    ensures
        uni_said(h1, heard_after(hd, SpecStreamEvent::Data { id, data, fin })),
{
    hide(v_req_call);
    hide(rfc_uni_stream);
    let e = SpecStreamEvent::Data { id, data, fin };
    let hd1 = heard_after(hd, e);
    if !h1.v_closed() {
        reveal(uni_said);
        h3::api_spec::h3_codes::lemma_added_empty(o1);
        assert forall|y: u64| y % 4 == 2 implies #[trigger] uni_one(h1, hd1(y), y) by {
            assert(uni_one(h0, hd(y), y));
            if y != id {
                assert(hd1(y) =~= hd(y));
                assert(h1.v_uni_known(y) == h0.v_uni_known(y) && h1.v_uni_hist(y) == h0.v_uni_hist(y));
            } else {
                let h = h1.v_uni_hist(id);
                assert(v_uni_fed(h0, h1, id, data, fin, outs_view(o1)));
                assert(h.0 =~= hd1(id));
                let err = rfc_uni_stream(h.0, fin, h.1).1;
                if err is Some {
                    assert(outs_view(o1)[0] is CloseConnection);
                    assert(false);
                }
                if uni_push(h.0) {
                    lemma_push_err(h.0, fin, h.1);
                }
                if !h1.v_uni_known(id) && critical(kind_of_bytes(h.0)) {
                    lemma_uni_no_err(h.0, fin, h.1);
                    assert(false);
                }
            }
        }
    } else {
        reveal(uni_said);
    }
}

/// `on_stream_reset`: a critical stream's closes.
pub proof fn lemma_uni_reset(h0: SpecH3, h1: SpecH3, hd: spec_fn(u64) -> Seq<u8>, id: u64, code: u64, unread: bool, o1: Seq<Output>)
    requires
        !h0.v_closed(),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1),
        uni_said(h0, hd),
    ensures
        uni_said(h1, heard_after(hd, SpecStreamEvent::Reset { id, code })),
{
    let e = SpecStreamEvent::Reset { id, code };
    let hd1 = heard_after(hd, e);
    reveal(uni_said);
    if !h1.v_closed() {
        h3::api_spec::h3_codes::lemma_added_empty(o1);
        assert forall|y: u64| y % 4 == 2 implies #[trigger] uni_one(h1, hd1(y), y) by {
            assert(uni_one(h0, hd(y), y));
            assert(hd1(y) =~= hd(y));
            if y != id {
                assert(h1.v_uni_known(y) == h0.v_uni_known(y) && h1.v_uni_hist(y) == h0.v_uni_hist(y));
            } else if h0.v_uni_known(id) && critical(kind_of_bytes(hd(id))) {
                assert(outs_view(o1)[0] is CloseConnection);
                assert(false);
            }
        }
    }
}

// =============================================================================
// What h3 is given
// =============================================================================

/// `h3s_held_on`, from the glue's invariants.
pub proof fn lemma_held_on(v: SpecH3Server, es: Option<Streams>)
    requires
        h3s_es_inv(v.conn, v.h3, es),
        crate::api::conn::conn_inv(v.conn),
        crate::h3s_why::h3s_why(v.conn, crate::h3s_why::grounds(v.h3, v.refused)),
        crate::h3s_ans::ans_ok(v.conn, v.h3, es, Seq::empty(), v.emitted, v.heard),
    ensures
        h3s_held_on(v),
{
    reveal(h3s_held_on);
    let none = Seq::<SpecStreamEvent>::empty();
    lemma_unfold_v_events_spec(v.conn);
    if v.conn.v_phase_spec() is Open {
        let evs = event_views(v.conn.streams.events);
        match v.conn.streams.streams {
            Some(s) => {
                reveal(crate::streams::ev_match);
                assert(stop_count(evs, 3) <= 1);
                assert(crate::h3s_why::why_one(s, crate::h3s_why::grounds(v.h3, v.refused), 3)) by {
                    reveal(crate::h3s_why::h3s_why);
                }
                lemma_reset_rec(s, 3);
            },
            None => assert(evs =~= none),
        }
        assert forall|x: u64| #[trigger] held_on(v, x) by {
            assert(heard_on(v.conn, es, none, (v.heard)(x), x)) by {
                reveal(crate::h3s_ans::ans_ok);
                reveal(heard_all);
            }
            let r = conn_rx(v.conn, x);
            let u = rx_of(event_views(v.conn.streams.events), x);
            assert(rx_of(none, x) =~= none);
            let e = handed(v.conn, es, x);
            assert(e.take(e.len() as int) =~= e);
            match v.conn.streams.streams {
                Some(s) => {
                    lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
                    assert(h3s_suf_one(s, event_views(v.conn.streams.events), x));
                    assert(r.events.skip(r.events.len() - u.len()) =~= u);
                },
                None => {
                    lemma_recv_inv(x, 0, Seq::<SpecRecvIn>::empty());
                    crate::api_spec::conn_rx::lemma_fresh_part(x);
                    assert(es is None);
                    assert(e =~= none);
                    assert(r.events.skip(0) =~= u);
                    assert(r.events.take(0) =~= none);
                },
            }
            assert(event_views(v.conn.v_events_spec()) == event_views(v.conn.streams.events));
            assert(recv_inv(x, r));
            assert(u.len() <= r.events.len());
            assert(evs_of(es, x) == r.events);
            assert(v.v_heard(x) == data_of(e));
        }
    }
}

/// The frames `fs` made connection `v.conn`, still open, from one with no streams. After the first `k` events it holds, what was heard
/// of stream `x` is the first bytes `fs` carries for it, at least what was heard before; and a FIN, a RESET_STREAM or a STOP_SENDING among
/// them is a frame's.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_read(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, k: int, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        h3s_held_on(v),
        0 <= k <= v.conn.v_events_spec().len(),
    ensures
        ({
            let evs = event_views(v.conn.v_events_spec()).take(k);
            let b = heard_through(v.heard, evs)(x);
            let m = rfc_received(chunks_in(fs, x));
            &&& b.len() <= rfc_contiguous(m)
            &&& b == rfc_prefix(m, b.len())
            &&& v.v_heard(x).is_prefix_of(b)
            &&& forall|i: int| 0 <= i < k ==> match #[trigger] evs[i] {
                SpecStreamEvent::Data { id, fin, .. } => id == x && fin ==> fin_in(fs, x, b.len()),
                SpecStreamEvent::Reset { id, .. } => id == x ==> rst_in(fs, x),
                SpecStreamEvent::StopSending { id, .. } => id == x && x == 3 ==> exists|c: u64| #[trigger]
                    fs.contains(SpecFrame::StopSending { stream_id: 3, error_code: c }),
            }
        }),
{
    reveal(h3s_held_on);
    let all = event_views(v.conn.v_events_spec());
    let evs = all.take(k);
    let r = conn_rx(v.conn, x);
    assert(held_on(v, x));
    assert(rx_run_one(c0, v.conn, fs, x)) by {
        reveal(conn_rx_run);
    }
    lemma_fresh_part(x);
    let ins = chunks_in(fs, x);
    assert(conn_rx(c0, x).ins + ins =~= ins);
    lemma_heard_through(v.heard, evs, x);
    let (u, u1, u2) = (rx_of(all, x), rx_of(evs, x), rx_of(all.skip(k), x));
    lemma_rx_of_add(evs, all.skip(k), x);
    assert(evs + all.skip(k) =~= all);
    let h = r.events;
    let n0 = h.len() - u.len();
    let f = h.take(n0 + u1.len());
    assert(f =~= h.take(n0) + u1) by {
        assert forall|i: int| n0 <= i < n0 + u1.len() implies #[trigger] h[i] == u1[i - n0] by {
            assert(h.skip(n0)[i - n0] == u[i - n0]);
        }
    }
    lemma_data_of_add(h.take(n0), u1);
    let b = heard_through(v.heard, evs)(x);
    assert(b == data_of(f));
    assert(h =~= f + h.skip(n0 + u1.len()));
    lemma_data_of_add(f, h.skip(n0 + u1.len()));
    let m0 = rfc_received(r.ins);
    assert(data_of(h).len() == r.delivered);
    assert(b =~= rfc_prefix(m0, b.len())) by {
        assert forall|i: int| 0 <= i < b.len() implies b[i] == rfc_prefix(m0, b.len())[i] by {
            assert(data_of(h)[i] == rfc_prefix(m0, r.delivered)[i]);
        }
    }
    lemma_prefix_later(r.ins, ins, b.len());
    assert(b.take(v.v_heard(x).len() as int) =~= v.v_heard(x));
    assert forall|i: int| 0 <= i < k implies match #[trigger] evs[i] {
        SpecStreamEvent::Data { id, fin, .. } => id == x && fin ==> fin_in(fs, x, b.len()),
        SpecStreamEvent::Reset { id, .. } => id == x ==> rst_in(fs, x),
        SpecStreamEvent::StopSending { id, .. } => id == x && x == 3 ==> exists|c: u64| #[trigger]
            fs.contains(SpecFrame::StopSending { stream_id: 3, error_code: c }),
    } by {
        if rx_event_id(evs[i]) == Some(x) {
            let j = lemma_rx_of_at(evs, i, x);
            assert(h[n0 + j] == evs[i]);
            assert(recv_event_ok(h[n0 + j], x, n0 + j == h.len() - 1));
            if ends_stream(evs[i]) {
                assert(f =~= h);
            }
        } else if stop_id(evs[i]) == Some(3u64) && x == 3 {
            assert(evs[i] == all[i]);
            crate::streams::lemma_stop_count_has(all, i, 3);
            let c = conn_rst(v.conn, 3)->0;
            assert(crate::streams::stop_echoed(frame_set(fs), 3, c.0));
            let e = choose|e: u64| #[trigger] frame_set(fs).contains(SpecFrame::StopSending { stream_id: 3, error_code: e }) && c.0 == crate::send_stream::echo_code(e);
            assert(fs.contains(SpecFrame::StopSending { stream_id: 3, error_code: e }));
        }
    }
}

/// The bytes of `x`'s events are what they add to what was heard.
pub proof fn lemma_heard_through(hd: spec_fn(u64) -> Seq<u8>, evs: Seq<SpecStreamEvent>, x: u64)
    ensures
        heard_through(hd, evs)(x) == hd(x) + data_of(rx_of(evs, x)),
    decreases evs.len(),
{
    if evs.len() == 0 {
        assert(hd(x) + Seq::<u8>::empty() =~= hd(x));
    } else {
        let (p, e) = (evs.drop_last(), evs.last());
        lemma_heard_through(hd, p, x);
        let r = rx_of(p, x);
        if rx_event_id(e) == Some(x) {
            assert(rx_of(evs, x) =~= r.push(e));
            assert(r.push(e).drop_last() =~= r);
        }
        assert(heard_through(hd, evs)(x) =~= hd(x) + data_of(rx_of(evs, x)));
    }
}

/// Where event `i`, one of `x`'s, stands among them.
pub proof fn lemma_rx_of_at(evs: Seq<SpecStreamEvent>, i: int, x: u64) -> (j: int)
    requires
        0 <= i < evs.len(),
        rx_event_id(evs[i]) == Some(x),
    ensures
        0 <= j < rx_of(evs, x).len(),
        rx_of(evs, x)[j] == evs[i],
    decreases evs.len(),
{
    if i == evs.len() - 1 {
        rx_of(evs, x).len() - 1
    } else {
        lemma_rx_of_at(evs.drop_last(), i, x)
    }
}

// =============================================================================
// The reason of a close
// =============================================================================

/// The bytes h3 judged stream `id` by, and the critical streams it had seen, are those of `heard`.
proof fn lemma_seen_said(h: SpecH3, hd: spec_fn(u64) -> Seq<u8>, id: u64, data: Seq<u8>, fin: bool, k: UniKind)
    requires
        !h.v_closed(),
        h3::api::h3_inv(h),
        uni_said(h, hd),
        critical(k),
    ensures
        rfc_opened(h3_trace(h, id, data), id, k) == heard_opened(heard_after(hd, SpecStreamEvent::Data { id, data, fin }), id, k),
{
    reveal(uni_said);
    let hd1 = heard_after(hd, SpecStreamEvent::Data { id, data, fin });
    let t = h3_trace(h, id, data);
    if rfc_opened(t, id, k) {
        let y = choose|y: u64| y != id && #[trigger] t.uni.contains_key(y) && kind_of_bytes(t.uni[y]) == k;
        assert(h.v_uni_known(y));
        assert(y % 4 == 2);
        assert(uni_one(h, hd(y), y));
        assert(hd1(y) =~= hd(y));
        assert(kind_of_bytes(hd1(y)) == k);
    }
    if heard_opened(hd1, id, k) {
        let y = choose|y: u64| y != id && y % 4 == 2 && kind_of_bytes(#[trigger] hd1(y)) == k;
        assert(uni_one(h, hd(y), y));
        assert(hd1(y) =~= hd(y));
        assert(t.uni.contains_key(y));
    }
}

/// `on_stream_data` closed h3: with an error of the bytes heard.
#[verifier::spinoff_prover]
pub proof fn lemma_why_closed_data(h0: SpecH3, h1: SpecH3, hd: spec_fn(u64) -> Seq<u8>, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>, c: u64)
    requires
        !h0.v_closed(),
        id % 4 == 0 || id % 4 == 2,
        h3::api::h3_inv(h0),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_refused(h0, id, data, fin, outs_view(o1)),
        uni_said(h0, hd),
        id % 4 == 2 && !h0.v_uni_known(id) ==> hd(id).len() == 0,
        id % 4 == 0 ==> (if h0.v_req_receiving(id) { h0.v_req_hist(id).0 == hd(id) } else { !h0.v_req_known(id) ==> hd(id).len() == 0 }),
        outs_close(outs_view(o1)) == Some(c),
    ensures
        h3_close_why(heard_after(hd, SpecStreamEvent::Data { id, data, fin }), SpecStreamEvent::Data { id, data, fin }, c),
{
    let o = outs_view(o1);
    let hd1 = heard_after(hd, SpecStreamEvent::Data { id, data, fin });
    let t = h3_trace(h0, id, data);
    assert(rfc_h3_close(t, id, fin, c)) by {
        reveal(h3_refused);
        assert(out_refused(t, id, fin, o[o.len() - 1]));
    }
    if id % 4 == 2 {
        assert(uni_one(h0, hd(id), id)) by {
            reveal(uni_said);
        }
        assert(t.uni[id] =~= hd1(id));
        lemma_seen_said(h0, hd, id, data, fin, UniKind::Control);
        lemma_seen_said(h0, hd, id, data, fin, UniKind::QpackEncoder);
        lemma_seen_said(h0, hd, id, data, fin, UniKind::QpackDecoder);
        assert(rfc_seen(t, id) == heard_seen(hd1, id));
    } else if id % 4 == 0 {
        if h0.v_req_known(id) && !h0.v_req_receiving(id) {
            h3::api_spec::h3_codes::lemma_added_empty(o1);
            assert(o =~= Seq::<SpecOutput>::empty());
        }
        assert(t.req[id] =~= hd1(id));
    }
}

/// A call's outputs carried out: h3 closed exactly with the code of its CloseConnection.
proof fn lemma_closed_by(h0: SpecH3, h1: SpecH3, o1: Seq<Output>)
    requires
        !h0.v_closed(),
        v_step(h0, h1, Seq::empty(), o1),
    ensures
        outs_close_last(outs_view(o1)),
        h1.v_closed() == (outs_close(outs_view(o1)) is Some),
{
    h3::api_spec::h3_codes::lemma_added_empty(o1);
}

/// One event h3 was given.
proof fn lemma_cut_one(h0: SpecH3, hd: spec_fn(u64) -> Seq<u8>, e: SpecStreamEvent, h1: SpecH3, c0: SpecConn, c1: SpecConn, o: Seq<SpecOutput>)
    requires
        h1.v_closed() == (outs_close(o) is Some),
        h3s_outs_conn(c0, c1, o),
        outs_close(o) matches Some(c) ==> h3_close_why(heard_after(hd, e), e, c),
    ensures
        h3s_cut(h0, hd, seq![e], h1, c0, c1),
{
    reveal(h3s_cut);
    if let Some(c) = outs_close(o) {
        let evs = seq![e];
        lemma_through_one(hd, e);
        assert(evs.take(1) =~= evs);
        assert(cut_why(hd, evs, 0, c));
    }
}

proof fn lemma_through_one(hd: spec_fn(u64) -> Seq<u8>, e: SpecStreamEvent)
    ensures
        heard_through(hd, seq![e]) == heard_after(hd, e),
{
    reveal_with_fuel(heard_through, 2);
    assert(seq![e].drop_last() =~= Seq::<SpecStreamEvent>::empty());
}

pub proof fn lemma_cut_data(
    h0: SpecH3,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    h1: SpecH3,
    o1: Seq<Output>,
    c0: SpecConn,
    c1: SpecConn,
)
    requires
        !h0.v_closed(),
        id % 4 == 0 || id % 4 == 2,
        h3::api::h3_inv(h0),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_refused(h0, id, data, fin, outs_view(o1)),
        uni_said(h0, hd),
        id % 4 == 2 && !h0.v_uni_known(id) ==> hd(id).len() == 0,
        id % 4 == 0 ==> (if h0.v_req_receiving(id) { h0.v_req_hist(id).0 == hd(id) } else { !h0.v_req_known(id) ==> hd(id).len() == 0 }),
        outs_close_last(outs_view(o1)) ==> h3s_outs_conn(c0, c1, outs_view(o1)),
    ensures
        h3s_cut(h0, hd, seq![SpecStreamEvent::Data { id, data, fin }], h1, c0, c1),
{
    lemma_closed_by(h0, h1, o1);
    if let Some(c) = outs_close(outs_view(o1)) {
        lemma_why_closed_data(h0, h1, hd, id, data, fin, o1, c);
    }
    lemma_cut_one(h0, hd, SpecStreamEvent::Data { id, data, fin }, h1, c0, c1, outs_view(o1));
}

pub proof fn lemma_cut_reset(h0: SpecH3, hd: spec_fn(u64) -> Seq<u8>, id: u64, code: u64, unread: bool, h1: SpecH3, o1: Seq<Output>, c0: SpecConn, c1: SpecConn)
    requires
        !h0.v_closed(),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1),
        uni_said(h0, hd),
        outs_close_last(outs_view(o1)) ==> h3s_outs_conn(c0, c1, outs_view(o1)),
    ensures
        h3s_cut(h0, hd, seq![SpecStreamEvent::Reset { id, code }], h1, c0, c1),
{
    let e = SpecStreamEvent::Reset { id, code };
    lemma_closed_by(h0, h1, o1);
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    assert(heard_after(hd, e)(id) =~= hd(id));
    if id % 4 == 2 {
        assert(uni_one(h0, hd(id), id)) by {
            reveal(uni_said);
        }
    }
    lemma_cut_one(h0, hd, e, h1, c0, c1, outs_view(o1));
}

pub proof fn lemma_cut_stop(h0: SpecH3, hd: spec_fn(u64) -> Seq<u8>, id: u64, code: u64, h1: SpecH3, o1: Seq<Output>, c0: SpecConn, c1: SpecConn)
    requires
        !h0.v_closed(),
        h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
        outs_close_last(outs_view(o1)) ==> h3s_outs_conn(c0, c1, outs_view(o1)),
    ensures
        h3s_cut(h0, hd, seq![SpecStreamEvent::StopSending { id, code }], h1, c0, c1),
{
    lemma_closed_by(h0, h1, o1);
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    lemma_cut_one(h0, hd, SpecStreamEvent::StopSending { id, code }, h1, c0, c1, outs_view(o1));
}

/// An event h3 is not given.
pub proof fn lemma_cut_skip(h: SpecH3, hd: spec_fn(u64) -> Seq<u8>, e: SpecStreamEvent, c: SpecConn)
    ensures
        h3s_cut(h, hd, seq![e], h, c, c),
{
    reveal(h3s_cut);
}

pub proof fn lemma_cut_empty(h: SpecH3, hd: spec_fn(u64) -> Seq<u8>, c: SpecConn)
    ensures
        h3s_cut(h, hd, Seq::empty(), h, c, c),
        heard_through(hd, Seq::empty()) == hd,
{
    reveal(h3s_cut);
}

/// One more event: h3 open so far (else the cut is behind it, and the connection's lifecycle stays).
pub proof fn lemma_cut_push(
    h0: SpecH3,
    hd: spec_fn(u64) -> Seq<u8>,
    evs: Seq<SpecStreamEvent>,
    hm: SpecH3,
    e: SpecStreamEvent,
    h1: SpecH3,
    c0: SpecConn,
    cm: SpecConn,
    c1: SpecConn,
)
    requires
        h3s_cut(h0, hd, evs, hm, c0, cm),
        h3s_cut(hm, heard_through(hd, evs), seq![e], h1, cm, c1),
        hm.v_closed() ==> h1.v_closed() && c1.lc == cm.lc,
        h0.v_closed() ==> hm.v_closed(),
    ensures
        h3s_cut(h0, hd, evs.push(e), h1, c0, c1),
        heard_through(hd, evs.push(e)) == heard_after(heard_through(hd, evs), e),
{
    reveal(h3s_cut);
    let all = evs.push(e);
    assert(all.drop_last() =~= evs);
    if !h0.v_closed() && h1.v_closed() {
        if hm.v_closed() {
            let (k, c) = choose|k: int, c: u64| #[trigger] cut_why(hd, evs, k, c) && closed_with(c0, cm, true, c);
            assert(all.take(k + 1) =~= evs.take(k + 1));
            assert(cut_why(hd, all, k, c));
            lemma_lc_same(cm, c1);
        } else {
            let hm1 = heard_through(hd, evs);
            let (k, c) = choose|k: int, c: u64| #[trigger] cut_why(hm1, seq![e], k, c) && closed_with(cm, c1, true, c);
            lemma_through_one(hm1, e);
            assert(seq![e].take(1) =~= seq![e]);
            assert(all.take(evs.len() as int + 1) =~= all);
            assert(cut_why(hd, all, evs.len() as int, c));
            lemma_lc_same(c0, cm);
        }
    }
}

} // verus!
