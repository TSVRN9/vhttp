//! S3: an HTTP/3 or QPACK connection error closes the QUIC connection with that error's code.
//! `h3s_pump_closes` is the pump's clause (in `h3s_step_pump`): the held stream events are fed to h3 one call each
//! (`h3_calls`), a code h3 reports (`h3_reports`: the CloseConnection among a call's outputs) closes the connection
//! with an application close carrying it, and with none reported the phase and the recorded close stay. Which bytes
//! make h3 report which code is `h3_violates`, RFC 9114's and RFC 9204's "MUST be treated as a connection error"
//! sentences over the bytes received (h3's `uni_breaks`, `req_breaks`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use super::conn_vocab::unfold::{lemma_unfold_v_close_spec, lemma_unfold_v_phase_spec};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use super::h3s_ensures::v_one_call;
#[cfg(verus_keep_ghost)]
use h3::conn::{added, reset_outs};
use super::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use super::p9c::closed_with;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3_server_api::h3s_start_ok;
use crate::recv_stream::SpecStreamEvent;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::recv_stream::{data_of, event_views, recv_inv};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::streams::{rx_of, stop_count};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use super::conn_rx::{conn_rst, conn_rx};
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use h3::api_spec::h3_codes::lemma_added_empty;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api::h3_inv;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::h3s_ans::heard_after;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api_spec::h3_must::{h3_closed_with, h3_must_close, req_breaks, req_input, uni_breaks, uni_input};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api_spec::h3_step::{h3_step_on_stop_sending, h3_step_on_stream_data, h3_step_on_stream_reset, h3_step_start};
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api_spec::h3_vocab::v_rejected_id;
use h3::codes::H3_CLOSED_CRITICAL_STREAM;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::conn::{critical, outs_view};
use h3::conn::{Output, SpecOutput};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::request::{rfc_request_stream, ReqError};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::uni::{kind_of_bytes, rfc_uni_stream};
#[allow(unused_imports)]
use h3::uni::{SeenUni, UniKind};

verus! {

/// The code of the CloseConnection that ends one h3 call's outputs `o` (h3 emits none before the last, `outs_ok`).
pub open spec fn outs_close(o: Seq<SpecOutput>) -> Option<u64> {
    if o.len() > 0 {
        match o.last() {
            SpecOutput::CloseConnection { code } => Some(code),
            _ => None,
        }
    } else {
        None
    }
}

/// One h3 call on event `e`: `h0` to `h1` with outputs `o`, by the ensures of `e`'s `H3Api` method; stream data that
/// violates a MUST closes h3 with the violation's code (`h3_must_close`), and a closed h3 outputs nothing.
#[verifier::opaque]
pub open spec fn h3_call(h0: SpecH3, h1: SpecH3, e: SpecStreamEvent, o: Seq<Output>) -> bool {
    &&& v_one_call(h0, h1, e, Seq::empty(), o)
    &&& h0.v_closed() ==> o.len() == 0
    &&& e matches SpecStreamEvent::Data { id, data, fin } ==> h3_must_close(h0, h1, id, data, fin, outs_view(o))
}

/// The events `evs` fed to h3 in order: `hs[i]` is h3 before event `i`, `os[i]` the outputs of its call.
pub open spec fn h3_calls(hs: Seq<SpecH3>, evs: Seq<SpecStreamEvent>, os: Seq<Seq<Output>>) -> bool {
    &&& hs.len() == evs.len() + 1
    &&& os.len() == evs.len()
    &&& forall|i: int| 0 <= i < evs.len() ==> h3_call(hs[i], hs[i + 1], evs[i], #[trigger] os[i])
}

/// h3 reported the connection error `c` in one of the calls.
pub open spec fn h3_reports(os: Seq<Seq<Output>>, c: u64) -> bool {
    exists|i: int| 0 <= i < os.len() && outs_close(outs_view(#[trigger] os[i])) == Some(c)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-8
//# Similar to stream errors, an HTTP/3 implementation can terminate a
//# QUIC connection and communicate the reason using an error code from
//# Section 8.1.
/// The connection after h3's calls: an error h3 reported closed it (if Open) with an application close carrying exactly
/// that code, and with none reported the phase and the recorded close are as before.
pub open spec fn h3s_conn_by(c0: SpecConn, c1: SpecConn, os: Seq<Seq<Output>>) -> bool {
    &&& forall|c: u64| #[trigger] h3_reports(os, c) ==> closed_with(c0, c1, true, c)
    &&& (forall|c: u64| !#[trigger] h3_reports(os, c)) ==> c1.v_phase_spec() == c0.v_phase_spec() && c1.v_close_spec()
        == c0.v_close_spec()
}

/// The trace `hs`, `os` of h3's calls on `evs`, from `h0` to `h1`, while the connection went from `c0` to `c1`.
pub open spec fn h3s_run_by(
    h0: SpecH3,
    evs: Seq<SpecStreamEvent>,
    h1: SpecH3,
    c0: SpecConn,
    c1: SpecConn,
    hs: Seq<SpecH3>,
    os: Seq<Seq<Output>>,
) -> bool {
    &&& h3_calls(hs, evs, os)
    &&& hs[0] == h0
    &&& hs.last() == h1
    &&& h3s_conn_by(c0, c1, os)
}

#[verifier::opaque]
pub open spec fn h3s_run(h0: SpecH3, evs: Seq<SpecStreamEvent>, h1: SpecH3, c0: SpecConn, c1: SpecConn) -> bool {
    exists|hs: Seq<SpecH3>, os: Seq<Seq<Output>>| #[trigger] h3s_run_by(h0, evs, h1, c0, c1, hs, os)
}

/// The h3 state a pump feeds its events from: h3 as it was, or as `start` left it if this pump started it.
pub open spec fn h3s_pump_from(old: SpecH3Server, h: SpecH3) -> bool {
    if old.v_started_spec() {
        h == old.v_h3_spec()
    } else {
        exists|o: Seq<Output>| #[trigger] h3_step_start(old.v_h3_spec(), h, Seq::empty(), o)
    }
}

/// A stream of the client's other than `id` carries stream type `k`, where `hd` was heard of each.
pub open spec fn heard_opened(hd: spec_fn(u64) -> Seq<u8>, id: u64, k: UniKind) -> bool {
    exists|y: u64| y != id && y % 4 == 2 && kind_of_bytes(#[trigger] hd(y)) == k
}

/// The critical streams the client opened besides `id` (`h3_refused::rfc_seen`).
pub open spec fn heard_seen(hd: spec_fn(u64) -> Seq<u8>, id: u64) -> SeenUni {
    SeenUni {
        control: heard_opened(hd, id, UniKind::Control),
        encoder: heard_opened(hd, id, UniKind::QpackEncoder),
        decoder: heard_opened(hd, id, UniKind::QpackDecoder),
    }
}

/// Event `e`, with which `hd` was heard, is a reason to close with `c`: the bytes of its stream are in error (`h3_refused::rfc_h3_close`),
/// it resets a critical stream, or it asks us to stop sending on our control stream.
pub open spec fn h3_close_why(hd: spec_fn(u64) -> Seq<u8>, e: SpecStreamEvent, c: u64) -> bool {
    match e {
        SpecStreamEvent::Data { id, fin, .. } => {
            ||| id % 4 == 0 && rfc_request_stream(hd(id), fin).1 == Some(ReqError::Connection(c))
            ||| id % 4 == 2 && rfc_uni_stream(hd(id), fin, heard_seen(hd, id)).1 == Some(c)
        },
        SpecStreamEvent::Reset { id, .. } => id % 4 == 2 && critical(kind_of_bytes(hd(id))) && c == H3_CLOSED_CRITICAL_STREAM,
        SpecStreamEvent::StopSending { id, .. } => id == 3 && c == H3_CLOSED_CRITICAL_STREAM,
    }
}

/// What was heard after the events `evs`, from `hd`.
pub open spec fn heard_through(hd: spec_fn(u64) -> Seq<u8>, evs: Seq<SpecStreamEvent>) -> spec_fn(u64) -> Seq<u8>
    decreases evs.len(),
{
    if evs.len() == 0 {
        hd
    } else {
        heard_after(heard_through(hd, evs.drop_last()), evs.last())
    }
}

/// Event `k` of `evs` is the last h3 was given, and the reason it closed with `c`.
pub open spec fn cut_why(hd: spec_fn(u64) -> Seq<u8>, evs: Seq<SpecStreamEvent>, k: int, c: u64) -> bool {
    0 <= k < evs.len() && h3_close_why(heard_through(hd, evs.take(k + 1)), evs[k], c)
}

/// h3, open at `h0` with `hd` heard, was given `evs` while the connection went from `c0` to `c1`: if it closed, the connection closed
/// with the code of a cut of them (`cut_why`), and if not, the connection's lifecycle is as it was.
#[verifier::opaque]
pub open spec fn h3s_cut(
    h0: SpecH3,
    hd: spec_fn(u64) -> Seq<u8>,
    evs: Seq<SpecStreamEvent>,
    h1: SpecH3,
    c0: SpecConn,
    c1: SpecConn,
) -> bool {
    !h0.v_closed() ==> if h1.v_closed() {
        exists|k: int, c: u64| #[trigger] cut_why(hd, evs, k, c) && closed_with(c0, c1, true, c)
    } else {
        c1.lc == c0.lc
    }
}

/// Stream `x` of `v`: what was heard and the events the connection still holds are its receive events, in order, whose bytes are the
/// first it received (`recv_inv`).
pub open spec fn held_on(v: SpecH3Server, x: u64) -> bool {
    let r = conn_rx(v.conn, x);
    let u = rx_of(event_views(v.conn.v_events_spec()), x);
    &&& recv_inv(x, r)
    &&& u.len() <= r.events.len() && r.events.skip(r.events.len() - u.len()) == u
    &&& v.v_heard(x) == data_of(r.events.take(r.events.len() - u.len()))
}

/// `held_on` of every stream of an open connection; and a STOP_SENDING held for our control stream is the client's, which reset it
/// (RFC 9000 §3.5).
#[verifier::opaque]
pub open spec fn h3s_held_on(v: SpecH3Server) -> bool {
    v.conn.v_phase_spec() is Open ==> {
        &&& forall|x: u64| #[trigger] held_on(v, x)
        &&& stop_count(event_views(v.conn.v_events_spec()), 3) > 0 ==> (conn_rst(v.conn, 3) matches Some(r) && !r.1)
    }
}

/// The pump's closes, both ways. h3 started: every held event is fed, and the connection closes exactly for an error
/// h3 reports, with its code. h3 not started: only the start gate closes (`h3s_start_ok`).
#[verifier::opaque]
pub open spec fn h3s_pump_closes(old: SpecH3Server, new: SpecH3Server) -> bool {
    &&& h3s_start_ok(old, new)
    &&& new.v_started_spec() ==> exists|h: SpecH3| #[trigger]
        h3s_pump_from(old, h) && h3s_run(
            h,
            event_views(old.v_conn_spec().v_events_spec()),
            new.v_h3_spec(),
            old.v_conn_spec(),
            new.v_conn_spec(),
        )
    // What h3 is given is what the connection received, in order.
    &&& new.v_started_spec() ==> h3s_held_on(old)
    // An error h3 closed with is one of the bytes it was given by then.
    &&& new.v_started_spec() ==> h3s_cut(
        old.v_h3_spec(),
        old.heard,
        event_views(old.v_conn_spec().v_events_spec()),
        new.v_h3_spec(),
        old.v_conn_spec(),
        new.v_conn_spec(),
    )
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# If either control
//# stream is closed at any point, this MUST be treated as a connection
//# error of type H3_CLOSED_CRITICAL_STREAM.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
//# Closure of either unidirectional stream type MUST be treated as a
//# connection error of type H3_CLOSED_CRITICAL_STREAM.
/// Event `e` MUST close the connection with `c`, h3 being open at `h`: stream data that breaks a rule of RFC 9114 or
/// RFC 9204 (`uni_breaks`, `req_breaks`: a request stream h3 still reads), a peer's critical stream reset, or a
/// STOP_SENDING of our control stream.
pub open spec fn h3_violates(h: SpecH3, e: SpecStreamEvent, c: u64) -> bool {
    !h.v_closed() && match e {
        SpecStreamEvent::Data { id, data, fin } => {
            ||| id % 4 == 2 && uni_breaks(uni_input(h, id, data).0, fin, uni_input(h, id, data).1, c)
            ||| id % 4 == 0 && (h.v_req_receiving(id) || (!h.v_req_known(id) && !v_rejected_id(h, id))) && exists|k: nat|
                #[trigger] req_breaks(req_input(h, id, data), fin, k, c)
        },
        SpecStreamEvent::Reset { id, .. } => id % 4 == 2 && h.v_uni_known(id) && critical(
            h3::uni::kind_of_bytes(h.v_uni_hist(id).0),
        ) && c == H3_CLOSED_CRITICAL_STREAM,
        SpecStreamEvent::StopSending { id, .. } => id == 3 && c == H3_CLOSED_CRITICAL_STREAM,
    }
}

/// A violating event is reported with its code.
pub proof fn lemma_violation_reported(h0: SpecH3, h1: SpecH3, e: SpecStreamEvent, o: Seq<Output>, c: u64)
    requires
        h3_call(h0, h1, e, o),
        h3_violates(h0, e, c),
    ensures
        outs_close(outs_view(o)) == Some(c),
{
    hide(uni_breaks);
    hide(req_breaks);
    reveal(h3_call);
    reveal(h3_must_close);
    lemma_added_empty(o);
}

/// Any violating event of the pump closes an Open connection with its code.
pub proof fn lemma_violation_closes(
    h0: SpecH3,
    evs: Seq<SpecStreamEvent>,
    h1: SpecH3,
    c0: SpecConn,
    c1: SpecConn,
    hs: Seq<SpecH3>,
    os: Seq<Seq<Output>>,
    i: int,
    c: u64,
)
    requires
        h3s_run_by(h0, evs, h1, c0, c1, hs, os),
        0 <= i < evs.len(),
        h3_violates(hs[i], evs[i], c),
    ensures
        h3_reports(os, c),
        closed_with(c0, c1, true, c),
{
    hide(h3_violates);
    hide(closed_with);
    let o = os[i];
    assert(h3_call(hs[i], hs[i + 1], evs[i], os[i]));
    lemma_violation_reported(hs[i], hs[i + 1], evs[i], os[i], c);
    assert(outs_close(outs_view(o)) == Some(c));
    assert(h3_reports(os, c));
}

// =============================================================================
// One call and its outputs
// =============================================================================

/// The connection after one call's outputs `o` were carried out.
pub open spec fn h3s_outs_conn(c0: SpecConn, c1: SpecConn, o: Seq<SpecOutput>) -> bool {
    match outs_close(o) {
        Some(c) => closed_with(c0, c1, true, c),
        None => c1.lc == c0.lc,
    }
}

/// No CloseConnection before the last output.
pub open spec fn outs_close_last(o: Seq<SpecOutput>) -> bool {
    forall|i: int| 0 <= i < o.len() - 1 ==> !(#[trigger] o[i] is CloseConnection)
}

/// A peer's reset of a request stream is answered as `reset_outs` says for what the transport holds: a request h3 never
/// heard of, none of whose bytes was handed over, still has our sending part reset (RFC 9114 §4.1).
pub open spec fn h3s_reset_by(h0: SpecH3, e: SpecStreamEvent, c0: SpecConn, o: Seq<Output>) -> bool {
    match e {
        SpecStreamEvent::Reset { id, .. } => !h0.v_closed() && id % 4 == 0 ==> added(Seq::<Output>::empty(), o)
            == reset_outs(id, h0.v_req_state(id), c0.streams.streams matches Some(s) && s.part_unread(id)),
        _ => true,
    }
}

/// Event `e` was fed to h3 and its outputs carried out.
#[verifier::opaque]
pub open spec fn h3s_fed_one(h0: SpecH3, h1: SpecH3, e: SpecStreamEvent, c0: SpecConn, c1: SpecConn) -> bool {
    exists|o: Seq<Output>| #[trigger] h3_call(h0, h1, e, o) && h3s_outs_conn(c0, c1, outs_view(o)) && h3s_reset_by(h0, e, c0, o)
}

/// Equal lifecycles have equal phases and closes.
pub proof fn lemma_lc_same(c0: SpecConn, c1: SpecConn)
    requires
        c1.lc == c0.lc,
    ensures
        c1.v_phase_spec() == c0.v_phase_spec(),
        c1.v_close_spec() == c0.v_close_spec(),
{
    lemma_unfold_v_phase_spec(c0);
    lemma_unfold_v_phase_spec(c1);
    lemma_unfold_v_close_spec(c0);
    lemma_unfold_v_close_spec(c1);
}

pub proof fn lemma_fed_data(
    h0: SpecH3,
    h1: SpecH3,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o: Seq<Output>,
    c0: SpecConn,
    c1: SpecConn,
)
    requires
        !h0.v_closed(),
        h3::api::h3_writes_new(h0, h1, outs_view(o)),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o),
        h3_must_close(h0, h1, id, data, fin, outs_view(o)),
        outs_close_last(outs_view(o)) ==> h3s_outs_conn(c0, c1, outs_view(o)),
    ensures
        h3s_fed_one(h0, h1, SpecStreamEvent::Data { id, data, fin }, c0, c1),
{
    reveal(h3_call);
    reveal(h3s_fed_one);
    lemma_added_empty(o);
    crate::h3s_pump::lemma_one_call_data(h0, h1, id, data, fin, o);
    assert(h3_call(h0, h1, SpecStreamEvent::Data { id, data, fin }, o));
}

pub proof fn lemma_fed_reset(h0: SpecH3, h1: SpecH3, id: u64, code: u64, unread: bool, o: Seq<Output>, c0: SpecConn, c1: SpecConn)
    requires
        !h0.v_closed(),
        h3::api::h3_writes_new(h0, h1, outs_view(o)),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o),
        unread == (c0.streams.streams matches Some(s) && s.part_unread(id)),
        outs_close_last(outs_view(o)) ==> h3s_outs_conn(c0, c1, outs_view(o)),
    ensures
        h3s_fed_one(h0, h1, SpecStreamEvent::Reset { id, code }, c0, c1),
{
    reveal(h3_call);
    reveal(h3s_fed_one);
    lemma_added_empty(o);
    crate::h3s_pump::lemma_one_call_reset(h0, h1, id, code, unread, o);
    assert(h3_call(h0, h1, SpecStreamEvent::Reset { id, code }, o));
}

pub proof fn lemma_fed_stop(h0: SpecH3, h1: SpecH3, id: u64, code: u64, o: Seq<Output>, c0: SpecConn, c1: SpecConn)
    requires
        !h0.v_closed(),
        h3::api::h3_writes_new(h0, h1, outs_view(o)),
        h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o),
        outs_close_last(outs_view(o)) ==> h3s_outs_conn(c0, c1, outs_view(o)),
    ensures
        h3s_fed_one(h0, h1, SpecStreamEvent::StopSending { id, code }, c0, c1),
{
    reveal(h3_call);
    reveal(h3s_fed_one);
    lemma_added_empty(o);
    crate::h3s_pump::lemma_one_call_stop(h0, h1, id, code, o);
    assert(h3_call(h0, h1, SpecStreamEvent::StopSending { id, code }, o));
}

/// A skipped call (`lemma_one_call_skip`) reports nothing.
pub proof fn lemma_fed_skip(h: SpecH3, e: SpecStreamEvent, c: SpecConn)
    requires
        h.v_closed() || (e is StopSending && (e->StopSending_id % 4 == 1 || e->StopSending_id % 4 == 2) && h3_inv(h)),
    ensures
        h3s_fed_one(h, h, e, c, c),
{
    reveal(h3_call);
    reveal(h3s_fed_one);
    reveal(h3_must_close);
    crate::h3s_pump::lemma_one_call_skip(h, e);
    let o = Seq::<Output>::empty();
    assert(h3_call(h, h, e, o));
    assert(outs_view(o).len() == 0);
}

// =============================================================================
// The run
// =============================================================================

/// A call that reports a code leaves h3 closed; a closed h3 stays as it is and reports nothing.
proof fn lemma_call_closed(h0: SpecH3, h1: SpecH3, e: SpecStreamEvent, o: Seq<Output>)
    requires
        h3_call(h0, h1, e, o),
    ensures
        outs_close(outs_view(o)) is Some ==> h1.v_closed(),
        h0.v_closed() ==> h1 == h0 && outs_close(outs_view(o)) is None,
{
    reveal(h3_call);
    lemma_added_empty(o);
    let ov = outs_view(o);
    if outs_close(ov) is Some {
        assert(ov[ov.len() - 1] is CloseConnection);
    }
}

/// A closed h3 stays closed, and moves the connection no more.
pub proof fn lemma_fed_closed(h0: SpecH3, h1: SpecH3, e: SpecStreamEvent, c0: SpecConn, c1: SpecConn)
    requires
        h3s_fed_one(h0, h1, e, c0, c1),
    ensures
        h0.v_closed() ==> h1.v_closed() && c1.lc == c0.lc,
{
    reveal(h3s_fed_one);
    let o = choose|o: Seq<Output>| #[trigger] h3_call(h0, h1, e, o) && h3s_outs_conn(c0, c1, outs_view(o));
    lemma_call_closed(h0, h1, e, o);
}

/// h3, told of a STOP_SENDING for our control stream, closes (RFC 9114 §6.2.1).
pub proof fn lemma_fed_stop3(h0: SpecH3, h1: SpecH3, e: SpecStreamEvent, c0: SpecConn, c1: SpecConn)
    requires
        h3s_fed_one(h0, h1, e, c0, c1),
        !h0.v_closed(),
        e matches SpecStreamEvent::StopSending { id, .. } && id == 3,
    ensures
        h1.v_closed(),
{
    reveal(h3s_fed_one);
    let o = choose|o: Seq<Output>| #[trigger] h3_call(h0, h1, e, o) && h3s_outs_conn(c0, c1, outs_view(o));
    reveal(h3_call);
    lemma_added_empty(o);
    let q = outs_view(o);
    assert(q[0] == SpecOutput::CloseConnection { code: H3_CLOSED_CRITICAL_STREAM });
    lemma_call_closed(h0, h1, e, o);
}

/// h3 is closed after a run in which it reported an error.
proof fn lemma_reported_closed(hs: Seq<SpecH3>, evs: Seq<SpecStreamEvent>, os: Seq<Seq<Output>>, i: int, j: int)
    requires
        h3_calls(hs, evs, os),
        0 <= i < j < hs.len(),
        outs_close(outs_view(os[i])) is Some,
    ensures
        hs[j].v_closed(),
    decreases j,
{
    if j == i + 1 {
        lemma_call_closed(hs[i], hs[i + 1], evs[i], os[i]);
    } else {
        lemma_reported_closed(hs, evs, os, i, j - 1);
        assert(h3_call(hs[j - 1], hs[j - 1 + 1], evs[j - 1], os[j - 1]));
        lemma_call_closed(hs[j - 1], hs[j], evs[j - 1], os[j - 1]);
    }
}

pub proof fn lemma_run_empty(h: SpecH3, c: SpecConn)
    ensures
        h3s_run(h, Seq::empty(), h, c, c),
{
    reveal(h3s_run);
    let hs = seq![h];
    let os = Seq::<Seq<Output>>::empty();
    assert(h3s_run_by(h, Seq::empty(), h, c, c, hs, os));
}

/// The run goes on with one more event; `c1` to `c2` leaves the lifecycle alone (the stream's release).
pub proof fn lemma_run_push(
    h0: SpecH3,
    evs: Seq<SpecStreamEvent>,
    hm: SpecH3,
    e: SpecStreamEvent,
    h1: SpecH3,
    c0: SpecConn,
    cm: SpecConn,
    c1: SpecConn,
    c2: SpecConn,
)
    requires
        h3s_run(h0, evs, hm, c0, cm),
        h3s_fed_one(hm, h1, e, cm, c1),
        c2.lc == c1.lc,
    ensures
        h3s_run(h0, evs.push(e), h1, c0, c2),
{
    reveal(h3s_run);
    reveal(h3s_fed_one);
    let (hs, os) = choose|hs: Seq<SpecH3>, os: Seq<Seq<Output>>| #[trigger] h3s_run_by(h0, evs, hm, c0, cm, hs, os);
    let o = choose|o: Seq<Output>| #[trigger] h3_call(hm, h1, e, o) && h3s_outs_conn(cm, c1, outs_view(o));
    let n = evs.len() as int;
    let evs2 = evs.push(e);
    let hs2 = hs.push(h1);
    let os2 = os.push(o);
    assert(h3_calls(hs2, evs2, os2)) by {
        assert forall|i: int| 0 <= i < evs2.len() implies h3_call(hs2[i], hs2[i + 1], evs2[i], #[trigger] os2[i]) by {
            if i < n {
                assert(h3_call(hs[i], hs[i + 1], evs[i], os[i]));
            } else {
                assert(hs2[n] == hs.last());
            }
        }
    }
    lemma_call_closed(hm, h1, e, o);
    lemma_lc_same(c1, c2);
    if h3s_outs_conn(cm, c1, outs_view(o)) && outs_close(outs_view(o)) is None {
        lemma_lc_same(cm, c1);
    }
    assert forall|c: u64| #[trigger] h3_reports(os2, c) implies closed_with(c0, c2, true, c) by {
        let i = choose|i: int| 0 <= i < os2.len() && outs_close(outs_view(#[trigger] os2[i])) == Some(c);
        if i < n {
            assert(os2[i] == os[i]);
            assert(h3_reports(os, c));
            lemma_reported_closed(hs, evs, os, i, n);
        } else {
            assert(os2[i] == o);
            assert forall|k: u64| !#[trigger] h3_reports(os, k) by {
                if h3_reports(os, k) {
                    let j = choose|j: int| 0 <= j < os.len() && outs_close(outs_view(#[trigger] os[j])) == Some(k);
                    lemma_reported_closed(hs, evs, os, j, n);
                }
            }
        }
    }
    if forall|c: u64| !#[trigger] h3_reports(os2, c) {
        assert forall|k: u64| !#[trigger] h3_reports(os, k) by {
            if h3_reports(os, k) {
                let j = choose|j: int| 0 <= j < os.len() && outs_close(outs_view(#[trigger] os[j])) == Some(k);
                assert(os2[j] == os[j]);
                assert(h3_reports(os2, k));
            }
        }
        if outs_close(outs_view(o)) is Some {
            assert(os2[n] == o);
            assert(h3_reports(os2, outs_close(outs_view(o))->Some_0));
        }
    }
    assert(h3s_run_by(h0, evs2, h1, c0, c2, hs2, os2));
}

/// Steps before and after the calls that keep the phase and the close keep the run.
pub proof fn lemma_run_frame(
    h0: SpecH3,
    evs: Seq<SpecStreamEvent>,
    h1: SpecH3,
    c0: SpecConn,
    c1: SpecConn,
    d0: SpecConn,
    d1: SpecConn,
)
    requires
        h3s_run(h0, evs, h1, c0, c1),
        d0.v_phase_spec() == c0.v_phase_spec(),
        d0.v_close_spec() == c0.v_close_spec(),
        d1.v_phase_spec() == c1.v_phase_spec(),
        d1.v_close_spec() == c1.v_close_spec(),
    ensures
        h3s_run(h0, evs, h1, d0, d1),
{
    reveal(h3s_run);
    let (hs, os) = choose|hs: Seq<SpecH3>, os: Seq<Seq<Output>>| #[trigger] h3s_run_by(h0, evs, h1, c0, c1, hs, os);
    assert(h3s_run_by(h0, evs, h1, d0, d1, hs, os));
}

/// The pump's clause from the feed's run: the poll before it (`c1`) and the flush after it (`c2`) leave the lifecycle
/// alone.
pub proof fn lemma_pump_closes(
    old: SpecH3Server,
    new: SpecH3Server,
    h: SpecH3,
    evs: Seq<SpecStreamEvent>,
    c1: SpecConn,
    c2: SpecConn,
)
    requires
        h3s_start_ok(old, new),
        h3s_held_on(old),
        evs == event_views(old.conn.v_events_spec()),
        new.started ==> h3s_pump_from(old, h) && h3s_run(h, evs, new.h3, c1, c2) && c1.lc == old.conn.lc && c2.lc
            == new.conn.lc,
        new.started ==> h3s_cut(h, old.heard, evs, new.h3, c1, c2),
    ensures
        h3s_pump_closes(old, new),
{
    reveal(h3s_pump_closes);
    if new.started {
        lemma_lc_same(old.conn, c1);
        lemma_lc_same(c2, new.conn);
        lemma_run_frame(h, evs, new.h3, c1, c2, old.conn, new.conn);
        reveal(h3s_cut);
        if !old.v_started_spec() {
            let o = choose|o: Seq<Output>| #[trigger] h3_step_start(old.v_h3_spec(), h, Seq::empty(), o);
            lemma_added_empty(o);
        }
    }
}

} // verus!
