//! The converse of h3_must.rs (docs/design/rfcq-verus.md, C8): each connection close, stream reset and STOP_SENDING that
//! `H3Api::on_stream_data` makes has a reason stated over what crossed the wire (`h3_refused`, in its ensures). The rules
//! take an `RfcH3Trace`, stream bytes and GOAWAY IDs only, so none can read the connection's own state: which critical
//! streams the peer opened is read from its streams' bytes, not from `SeenUni`, which `h3_seen_ok` ties to them.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use super::h3_codes::lemma_added_empty;
#[cfg(verus_keep_ghost)]  // erased in a plain build
use super::h3_must::{lemma_push_all_quiet, req_input, uni_input};
#[allow(unused_imports)]
use super::h3_step::*;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api::h3_inv;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::message::*;
#[allow(unused_imports)]
use crate::request::{self, *};
#[allow(unused_imports)]
use crate::uni::{self, *};
#[allow(unused_imports)]
use wire::varint::*;

verus! {

// =============================================================================
// The rules, over the wire trace
// =============================================================================

/// What crossed the wire: the bytes each of the peer's request and unidirectional streams has delivered, and the IDs of
/// the GOAWAY frames we sent, in order.
pub struct RfcH3Trace {
    pub req: Map<u64, Seq<u8>>,
    pub uni: Map<u64, Seq<u8>>,
    pub goaways: Seq<u64>,
}

/// A stream other than `id` carries stream type `k`.
pub open spec fn rfc_opened(t: RfcH3Trace, id: u64, k: UniKind) -> bool {
    exists|y: u64| y != id && #[trigger] t.uni.contains_key(y) && kind_of_bytes(t.uni[y]) == k
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# Only one control stream per peer is permitted;
//# receipt of a second stream claiming to be a control stream MUST be
//# treated as a connection error of type H3_STREAM_CREATION_ERROR.
/// The critical streams the peer has opened besides `id`.
pub open spec fn rfc_seen(t: RfcH3Trace, id: u64) -> SeenUni {
    SeenUni {
        control: rfc_opened(t, id, UniKind::Control),
        encoder: rfc_opened(t, id, UniKind::QpackEncoder),
        decoder: rfc_opened(t, id, UniKind::QpackDecoder),
    }
}

/// Stream `id`'s bytes (`fin`: all of them) may close the connection with `c`: `c` is the connection error of the request
/// or of the unidirectional stream they carry, or the stream is one a client cannot send on.
pub open spec fn rfc_h3_close(t: RfcH3Trace, id: u64, fin: bool, c: u64) -> bool {
    if id % 4 == 0 {
        rfc_request_stream(t.req[id], fin).1 == Some(ReqError::Connection(c))
    } else if id % 4 == 2 {
        rfc_uni_stream(t.uni[id], fin, rfc_seen(t, id)).1 == Some(c)
    } else {
        c == H3_STREAM_CREATION_ERROR
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# When the server does
//# not need to receive the remainder of the request, it MAY abort
//# reading the request stream, send a complete response, and cleanly
//# close the sending part of the stream.  The error code H3_NO_ERROR
//# SHOULD be used when requesting that the client stop sending on the
//# request stream.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# When the server cancels a request without performing any application
//# processing, the request is considered "rejected".  The server SHOULD
//# abort its response stream with the error code H3_REQUEST_REJECTED.
/// Request stream `id` may be reset, or its reading aborted, with `c`: `c` is the stream error of the request its bytes
/// carry; or they carry a head h3 answers itself (CONNECT, a scheme not served, or a header section over our limit: 431,
/// RFC 9114 §4.2.2) and never hands to the application; or a GOAWAY we sent already excluded it.
pub open spec fn rfc_h3_abort(t: RfcH3Trace, id: u64, fin: bool, c: u64) -> bool {
    &&& id % 4 == 0
    &&& {
        ||| rfc_request_stream(t.req[id], fin).1 == Some(ReqError::Stream(c))
        ||| (c == H3_NO_ERROR || c == H3_REQUEST_REJECTED) && (!no_internal(rfc_request_stream(t.req[id], fin).0)
            || rfc_request_stream(t.req[id], fin).1 == Some(ReqError::HeadTooLarge))
        ||| c == H3_REQUEST_REJECTED && t.goaways.len() > 0 && id >= t.goaways.last()
    }
}

/// The trace once `data` arrives on stream `id`. The histories hold the bytes the calls were given (`v_req_fed`,
/// `v_uni_fed`).
pub open spec fn h3_trace(old: SpecH3, id: u64, data: Seq<u8>) -> RfcH3Trace {
    RfcH3Trace {
        req: Map::new(
            old.rstate.dom().insert(id),
            |y: u64|
                if y == id {
                    req_input(old, id, data)
                } else {
                    old.v_req_hist(y).0
                },
        ),
        uni: Map::new(
            old.uset.insert(id),
            |y: u64|
                if y == id {
                    uni_input(old, id, data).0
                } else {
                    old.v_uni_hist(y).0
                },
        ),
        goaways: old.v_goaways(),
    }
}

/// Output `x` of a call on stream `id` has a reason in the trace.
pub open spec fn out_refused(t: RfcH3Trace, id: u64, fin: bool, x: SpecOutput) -> bool {
    match x {
        SpecOutput::CloseConnection { code } => rfc_h3_close(t, id, fin, code),
        SpecOutput::ResetStream { stream_id, code } => stream_id == id && rfc_h3_abort(t, id, fin, code),
        // the client has yet to end the stream: a stop of one it ended asks for nothing
        SpecOutput::StopSending { stream_id, code } => stream_id == id && !fin && rfc_h3_abort(t, id, fin, code),
        _ => true,
    }
}

/// `on_stream_data`'s refusal clause (C8): every close, reset and STOP_SENDING among its outputs has a reason in what the
/// peer's streams delivered and the GOAWAYs we sent.
#[verifier::opaque]
pub open spec fn h3_refused(old: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>) -> bool {
    &&& forall|i: int| 0 <= i < o.len() ==> out_refused(h3_trace(old, id, data), id, fin, #[trigger] o[i])
    &&& forall|i: int| 0 <= i < o.len() ==> (#[trigger] o[i] matches SpecOutput::ResetStream { code, .. } ==> reset_code_ok(old, id, code))
    &&& forall|i: int| 0 <= i < o.len() ==> (#[trigger] o[i] matches SpecOutput::StopSending { code, .. } ==> stop_code_ok(old, id, code))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2.2
//# An implementation that
//# has received this parameter SHOULD NOT send an HTTP message header
//# that exceeds the indicated size, as the peer will likely refuse to
//# process it.
/// The client's limit allows not even an answer without fields: h3's own (431, 421, 501) are all of one size.
pub open spec fn tight(lim: Option<u64>) -> bool {
    !fits_peer(lim, fields_size(resp_fields(empty_response(431))))
}

/// h3 stops reading a request stream with H3_REQUEST_REJECTED only if its own answer does not fit the client's limit, or a GOAWAY
/// excluded the stream; with H3_REQUEST_CANCELLED never: that one is for the application's response.
pub open spec fn stop_code_ok(old: SpecH3, id: u64, c: u64) -> bool {
    &&& c != H3_REQUEST_CANCELLED
    &&& c == H3_REQUEST_REJECTED ==> tight(old.v_peer_max_field_section()) || v_rejected_id(old, id)
}

/// It resets one as it may stop reading it, but never with H3_NO_ERROR, which only a STOP_SENDING after a whole answer carries.
pub open spec fn reset_code_ok(old: SpecH3, id: u64, c: u64) -> bool {
    &&& stop_code_ok(old, id, c)
    &&& c != H3_NO_ERROR
}

// =============================================================================
// SeenUni is what the streams' bytes say
// =============================================================================

/// `s` marks stream type `k`.
pub open spec fn seen_has(s: SeenUni, k: UniKind) -> bool {
    match k {
        UniKind::Control => s.control,
        UniKind::QpackEncoder => s.encoder,
        UniKind::QpackDecoder => s.decoder,
        _ => false,
    }
}

/// While open: `seen` marks exactly the critical types the tracked streams' bytes carry, each type is on one stream, and
/// that stream was not a duplicate when its type arrived.
#[verifier::opaque]
pub open spec fn h3_seen_ok(v: SpecH3) -> bool {
    !v.v_closed() ==> {
        &&& forall|y: u64| #[trigger]
            v.v_uni_known(y) && critical(kind_of_bytes(v.v_uni_hist(y).0)) ==> seen_has(
                v.v_uni_seen(),
                kind_of_bytes(v.v_uni_hist(y).0),
            ) && !seen_has(v.v_uni_hist(y).1, kind_of_bytes(v.v_uni_hist(y).0))
        &&& forall|k: UniKind| #[trigger]
            seen_has(v.v_uni_seen(), k) ==> exists|y: u64| #[trigger]
                v.v_uni_known(y) && kind_of_bytes(v.v_uni_hist(y).0) == k
        &&& forall|y: u64, z: u64| #[trigger]
            v.v_uni_known(y) && #[trigger] v.v_uni_known(z) && critical(kind_of_bytes(v.v_uni_hist(y).0))
                && kind_of_bytes(v.v_uni_hist(y).0) == kind_of_bytes(v.v_uni_hist(z).0) ==> y == z
    }
}

/// No stream tracked, none seen.
pub proof fn lemma_seen_fresh(v: SpecH3)
    requires
        v.v_uni_seen() == (SeenUni { control: false, encoder: false, decoder: false }),
        forall|y: u64| !v.v_uni_known(y),
    ensures
        h3_seen_ok(v),
{
    reveal(h3_seen_ok);
}

/// A call that delivers no byte of a unidirectional stream, and drops no critical one unless it closes, keeps the link.
pub proof fn lemma_seen_kept(v0: SpecH3, v1: SpecH3)
    requires
        h3_seen_ok(v0),
        v0.v_closed() ==> v1.v_closed(),
        !v1.v_closed() ==> {
            &&& v1.v_uni_seen() == v0.v_uni_seen()
            &&& forall|y: u64| #[trigger]
                v1.v_uni_known(y) ==> v0.v_uni_known(y) && v1.v_uni_hist(y) == v0.v_uni_hist(y)
            &&& forall|y: u64| #[trigger]
                v0.v_uni_known(y) && critical(kind_of_bytes(v0.v_uni_hist(y).0)) ==> v1.v_uni_known(y)
        },
    ensures
        h3_seen_ok(v1),
{
    reveal(h3_seen_ok);
    if !v1.v_closed() {
        assert forall|k: UniKind| #[trigger] seen_has(v1.v_uni_seen(), k) implies exists|y: u64| #[trigger]
            v1.v_uni_known(y) && kind_of_bytes(v1.v_uni_hist(y).0) == k by {
            assert(seen_has(v0.v_uni_seen(), k));
            let y = choose|y: u64| #[trigger] v0.v_uni_known(y) && kind_of_bytes(v0.v_uni_hist(y).0) == k;
            assert(v1.v_uni_known(y));
        }
    }
}

/// A stream type that has arrived does not change as more bytes do.
pub proof fn lemma_kind_stays(b: Seq<u8>, d: Seq<u8>)
    ensures
        !(kind_of_bytes(b) is Undetermined) ==> kind_of_bytes(b + d) == kind_of_bytes(b),
{
    if !(kind_of_bytes(b) is Undetermined) {
        lemma_decode_prefix(b, d);
    }
}

/// `rfc_uni_stream` reads `seen` only at the stream's own type.
pub proof fn lemma_uni_seen_own(b: Seq<u8>, fin: bool, s: SeenUni, s2: SeenUni)
    requires
        seen_has(s, kind_of_bytes(b)) == seen_has(s2, kind_of_bytes(b)),
    ensures
        rfc_uni_stream(b, fin, s) == rfc_uni_stream(b, fin, s2),
{
    hide(rfc_tail);
}

/// A critical stream with no error is no duplicate and has not ended.
pub proof fn lemma_uni_no_err(b: Seq<u8>, fin: bool, s: SeenUni)
    requires
        rfc_uni_stream(b, fin, s).1 is None,
        critical(kind_of_bytes(b)),
    ensures
        !seen_has(s, kind_of_bytes(b)),
        !fin,
{
    if let Some((n, ty)) = rfc_varint_decode(b) {
        lemma_ctrl_fin_err(b.skip(n as int), ctrl_init());
    }
}

/// A control stream that ends is in error.
proof fn lemma_ctrl_fin_err(b: Seq<u8>, st: CtrlState)
    ensures
        rfc_control(b, st, true).1 is Some,
    decreases b.len(),
{
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        if rfc_control_header_error(st, ty, len) is None && b.len() >= h + len {
            if let Ok(f) = rfc_frame_payload(ty, b.subrange(h as int, h + len)) {
                if let Ok((evs, st2)) = rfc_control_frame(st, f) {
                    lemma_ctrl_fin_err(b.skip(h + len), st2);
                }
            }
        }
    }
}

/// With `h3_seen_ok`, the `SeenUni` a stream's type is checked against marks its type exactly when another stream of the
/// trace carries it.
proof fn lemma_seen_rfc(old: SpecH3, id: u64, data: Seq<u8>)
    requires
        h3_seen_ok(old),
        !old.v_closed(),
    ensures
        ({
            let (b, s) = uni_input(old, id, data);
            seen_has(s, kind_of_bytes(b)) == seen_has(rfc_seen(h3_trace(old, id, data), id), kind_of_bytes(b))
        }),
{
    reveal(h3_seen_ok);
    let t = h3_trace(old, id, data);
    let (b, s) = uni_input(old, id, data);
    let b0 = if old.v_uni_known(id) {
        old.v_uni_hist(id).0
    } else {
        Seq::<u8>::empty()
    };
    let k = kind_of_bytes(b);
    lemma_kind_stays(b0, data);
    assert(kind_of_bytes(Seq::<u8>::empty()) is Undetermined) by {
        assert(rfc_varint_decode(Seq::<u8>::empty()) is None);
    }
    if critical(k) {
        if seen_has(s, k) {
            assert(kind_of_bytes(b0) is Undetermined);
            let y = choose|y: u64| #[trigger] old.v_uni_known(y) && kind_of_bytes(old.v_uni_hist(y).0) == k;
            assert(y != id && t.uni.contains_key(y));
        }
        if rfc_opened(t, id, k) {
            let y = choose|y: u64| y != id && #[trigger] t.uni.contains_key(y) && kind_of_bytes(t.uni[y]) == k;
            assert(old.v_uni_known(y));
            if !(kind_of_bytes(b0) is Undetermined) {
                assert(old.v_uni_known(id));
            }
        }
    }
}

/// Marking `b`'s type adds that type only.
proof fn lemma_seen_after_has(s: SeenUni, b: Seq<u8>, k: UniKind)
    ensures
        critical(k) ==> seen_has(seen_after(s, b), k) == (seen_has(s, k) || kind_of_bytes(b) == k),
{
}

/// A unidirectional stream's bytes keep the link: an error closes, and without one a new critical type was on no other
/// stream.
proof fn lemma_seen_uni(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        h3_seen_ok(old),
        !old.v_closed(),
        !new.v_closed(),
        v_uni_fed(old, new, id, data, fin, o),
        o.len() == 0,
        v_frame(old, new, Some(id)),
    ensures
        h3_seen_ok(new),
{
    hide(rfc_uni_stream);
    hide(events_fs);
    reveal(h3_seen_ok);
    let b0 = if old.v_uni_known(id) {
        old.v_uni_hist(id).0
    } else {
        Seq::<u8>::empty()
    };
    let h = new.v_uni_hist(id);
    let k = kind_of_bytes(h.0);
    let (s0, s1) = (old.v_uni_seen(), new.v_uni_seen());
    let fresh = kind_of_bytes(b0) is Undetermined;
    lemma_kind_stays(b0, data);
    assert(rfc_uni_stream(h.0, fin, h.1).1 is None);
    if critical(k) {
        lemma_uni_no_err(h.0, fin, h.1);
    }
    assert forall|q: UniKind| critical(q) implies seen_has(s1, q) == (seen_has(s0, q) || (fresh && k == q)) by {
        lemma_seen_after_has(s0, h.0, q);
    }
    assert forall|y: u64| y != id implies #[trigger] new.v_uni_known(y) == old.v_uni_known(y) && new.v_uni_hist(y)
        == old.v_uni_hist(y) by {}
    assert forall|q: UniKind| #[trigger] seen_has(s1, q) implies exists|y: u64| #[trigger]
        new.v_uni_known(y) && kind_of_bytes(new.v_uni_hist(y).0) == q by {
        if seen_has(s0, q) {
            let y = choose|y: u64| #[trigger] old.v_uni_known(y) && kind_of_bytes(old.v_uni_hist(y).0) == q;
            assert(new.v_uni_known(y) && kind_of_bytes(new.v_uni_hist(y).0) == q);
        } else {
            assert(new.v_uni_known(id));
        }
    }
}

/// `on_stream_data` keeps `h3_seen_ok`.
pub proof fn lemma_seen_on_stream_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_seen_ok(old),
        h3_inv(old),
        h3_inv(new),
    ensures
        h3_seen_ok(new),
{
    hide(rfc_uni_stream);
    hide(v_req_call);
    lemma_added_empty(o1);
    let o = outs_view(o1);
    if !new.v_closed() && id % 4 == 2 {
        if o.len() > 0 {
            assert(o[0] is CloseConnection);
        }
        lemma_seen_uni(old, new, id, data, fin, o);
    } else {
        lemma_seen_kept(old, new);
    }
}

/// `on_stream_reset` keeps `h3_seen_ok`: a critical stream's reset closes.
pub proof fn lemma_seen_on_stream_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, unread: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_reset(old, new, id, code, unread, Seq::empty(), o1),
        h3_seen_ok(old),
        h3_inv(old),
        h3_inv(new),
    ensures
        h3_seen_ok(new),
{
    lemma_added_empty(o1);
    let o = outs_view(o1);
    if !new.v_closed() && id % 4 == 2 && old.v_uni_known(id) && critical(kind_of_bytes(old.v_uni_hist(id).0)) {
        assert(o[0] is CloseConnection);
    }
    lemma_seen_kept(old, new);
}

// =============================================================================
// `h3_refused` from the step
// =============================================================================

/// A request call's closes and aborts, in the request machine's terms: its error, or a head h3 answers (`quiet` false, or one
/// over our limit).
spec fn req_out_ok(id: u64, quiet: bool, err: Option<ReqError>, cx: Ctx, x: SpecOutput) -> bool {
    &&& x is StopSending ==> !cx.fin
    &&& match x {
        SpecOutput::CloseConnection { code } => err == Some(ReqError::Connection(code)),
        SpecOutput::ResetStream { stream_id, code } => stream_id == id && (err == Some(ReqError::Stream(code)) || ((!quiet || err
            == Some(ReqError::HeadTooLarge)) && code == H3_REQUEST_REJECTED && tight(cx.peer))),
        SpecOutput::StopSending { stream_id, code } => stream_id == id && (err
            == Some(ReqError::Stream(code)) || ((!quiet || err == Some(ReqError::HeadTooLarge)) && (code == H3_NO_ERROR
            || code == H3_REQUEST_REJECTED && tight(cx.peer)))),
        _ => true,
    }
}

proof fn lemma_answered_out_ok(id: u64, status: u16, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        answered_outs(id, status, cx, o),
    ensures
        forall|i: int| 0 <= i < o.len() ==> req_out_ok(id, false, err, cx, #[trigger] o[i]),
{
    reveal(one_response);
    lemma_resp_fields_size(empty_response(status));
    lemma_resp_fields_size(empty_response(431));
    if cx.send_open && fits_peer(cx.peer, fields_size(resp_fields(empty_response(status)))) {
        assert forall|i: int| 0 <= i < o.len() implies req_out_ok(id, false, err, cx, #[trigger] o[i]) by {
            if i == 0 {
                assert(o[0] == o.take(1)[0]);
            } else {
                assert(o[i] == o.skip(1)[i - 1]);
            }
        }
    }
}

proof fn lemma_req_outs_ok(id: u64, evs: Seq<SpecReqEvent>, tr: Seq<(Seq<u8>, Seq<u8>)>, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        req_outs(id, evs, tr, err, cx, o),
    ensures
        forall|i: int| 0 <= i < o.len() ==> req_out_ok(id, no_internal(evs), err, cx, #[trigger] o[i]),
    decreases evs.len(),
{
    if evs.len() > 0 {
        let e2 = evs.skip(1);
        if !no_internal(e2) {
            let j = choose|j: int| 0 <= j < e2.len() && internal_head(#[trigger] e2[j]);
            assert(internal_head(evs[j + 1]));
        }
        if internal_head(evs[0]) {
            lemma_answered_out_ok(id, if evs[0]->Head_0 is Connect { 501 } else { 421 }, err, cx, o);
        } else {
            match evs[0] {
                SpecReqEvent::Trailers(t) => lemma_req_outs_ok(id, e2, t, err, cx, o),
                _ => {
                    let tr2 = if evs[0] is End {
                        Seq::empty()
                    } else {
                        tr
                    };
                    lemma_req_outs_ok(id, e2, tr2, err, cx, o.skip(1));
                    assert forall|i: int| 0 <= i < o.len() implies req_out_ok(id, no_internal(evs), err, cx, #[trigger] o[i]) by {
                        if i > 0 {
                            assert(o[i] == o.skip(1)[i - 1]);
                        }
                    }
                },
            }
        }
    } else if err == Some(ReqError::HeadTooLarge) {
        lemma_answered_out_ok(id, 431, err, cx, o);
    }
}

/// `h3_refused` holds of `on_stream_data`'s step.
pub proof fn lemma_refused_on_stream_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_seen_ok(old),
    ensures
        h3_refused(old, id, data, fin, outs_view(o1)),
{
    hide(rfc_uni_stream);
    hide(rfc_request_stream);
    hide(req_outs);
    reveal(h3_refused);
    lemma_added_empty(o1);
    let o = outs_view(o1);
    let t = h3_trace(old, id, data);
    if old.v_closed() {
        assert(o =~= Seq::<SpecOutput>::empty());
    } else if id % 4 == 2 {
        let (b, s) = uni_input(old, id, data);
        assert(t.uni[id] == b);
        lemma_seen_rfc(old, id, data);
        lemma_uni_seen_own(b, fin, s, rfc_seen(t, id));
    } else if id % 4 == 0 && (old.v_req_receiving(id) || (!old.v_req_known(id) && !v_rejected_id(old, id))) {
        let b = req_input(old, id, data);
        assert(t.req[id] == b);
        let e0 = if old.v_req_receiving(id) {
            old.v_req_hist(id).1
        } else {
            Seq::<SpecReqEvent>::empty()
        };
        let t0 = if old.v_req_receiving(id) {
            old.v_req_hist(id).2
        } else {
            Seq::<(Seq<u8>, Seq<u8>)>::empty()
        };
        let ev = new.v_req_hist(id).1;
        let ne = ev.skip(e0.len() as int);
        let err = rfc_request_stream(b, fin).1;
        let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: v_state_before(old, id).send_open };
        lemma_req_outs_ok(id, ne, t0, err, cx, o);
        if !no_internal(ne) {
            let j = choose|j: int| 0 <= j < ne.len() && internal_head(#[trigger] ne[j]);
            assert(internal_head(ev[j + e0.len()]));
            if no_internal(concat_bodies(ev)) {
                lemma_push_all_quiet(ev);
            }
        }
        super::h3_codes::lemma_req_code(b, Phase::AwaitHeaders, Seq::empty(), fin);
        assert(err matches Some(e) ==> super::h3_codes::own_code(e)) by { reveal(rfc_request_stream) }
        assert forall|i: int| 0 <= i < o.len() implies out_refused(t, id, fin, #[trigger] o[i]) && (o[i] matches SpecOutput::ResetStream {
            code: c,
            ..
        } ==> reset_code_ok(old, id, c)) && (o[i] matches SpecOutput::StopSending { code: c, .. } ==> stop_code_ok(old, id, c)) by {
            assert(req_out_ok(id, no_internal(ne), err, cx, o[i]));
        }
    }
}

/// With room for its own answer and no GOAWAY, h3 gives up no request as rejected, and none as cancelled ever.
pub proof fn lemma_stop_code_rejects(old: SpecH3, id: u64)
    requires
        !tight(old.v_peer_max_field_section()),
        old.v_goaways().len() == 0,
    ensures
        !stop_code_ok(old, id, H3_REQUEST_REJECTED),
        !stop_code_ok(old, id, H3_REQUEST_CANCELLED),
        stop_code_ok(old, id, H3_NO_ERROR),
{
}

/// The rules are not vacuous. A control stream's type alone is no reason to close when it is the first, and is one when
/// another stream is the control stream; an empty request stream gives no reason to close or abort before a GOAWAY.
pub proof fn lemma_h3_refused_rejects(c: u64)
    ensures
        ({
            let t = RfcH3Trace { req: map![0u64 => Seq::<u8>::empty()], uni: map![2u64 => seq![0u8]], goaways: Seq::empty() };
            &&& !rfc_h3_close(t, 2, false, c)
            &&& rfc_h3_close(RfcH3Trace { uni: t.uni.insert(6, seq![0u8]), ..t }, 6, false, c) == (c == H3_STREAM_CREATION_ERROR)
            &&& !rfc_h3_close(t, 0, false, c)
            &&& !rfc_h3_abort(t, 0, false, c)
        }),
{
    let t = RfcH3Trace { req: map![0u64 => Seq::<u8>::empty()], uni: map![2u64 => seq![0u8]], goaways: Seq::empty() };
    let t2 = RfcH3Trace { uni: t.uni.insert(6, seq![0u8]), ..t };
    let z = seq![0u8];
    let e = Seq::<u8>::empty();
    assert(rfc_varint_decode(e) is None);
    assert(rfc_frame_header(e) is None);
    super::h3_must::lemma_byte_varint(z);
    assert(z.skip(1) =~= e);
    assert(t2.uni.contains_key(2) && kind_of_bytes(t2.uni[2]) == UniKind::Control);
    assert(rfc_opened(t2, 6, UniKind::Control));
    assert(!rfc_opened(t, 2, UniKind::Control)) by {
        assert forall|y: u64| y != 2 implies !(#[trigger] t.uni.contains_key(y)) by {}
    }
}

} // verus!
