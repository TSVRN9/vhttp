//! P6 over the step relations (fill H3-6, design §9.6; Phase 9 spec §3.3): every CloseConnection an `H3Api` call
//! emits carries a code QUIC can encode. The codes come from the stream specs (`rfc_request_stream`,
//! `rfc_uni_stream`) and from literal closes; each is one of RFC 9114 §8.1's or RFC 9204 §6's codes, all at most
//! `QPACK_DECODER_STREAM_ERROR` (0x202), far below `VARINT_MAX`. Spec and proof only.
use vstd::prelude::*;

#[allow(unused_imports)]
use super::h3_step::*;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api::h3_close_codes_ok;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::message::*;
#[allow(unused_imports)]
use crate::qpack::field_section::*;
#[allow(unused_imports)]
use crate::qpack::instructions::*;
#[allow(unused_imports)]
use crate::qpack::int::*;
#[allow(unused_imports)]
use crate::request::{ReqError, SpecReqEvent};
#[allow(unused_imports)]
use crate::request::*;
#[allow(unused_imports)]
use crate::uni::*;
#[allow(unused_imports)]
use crate::{request, uni};
#[allow(unused_imports)]
use wire::varint::*;

verus! {

/// An HTTP/3 or QPACK error code (RFC 9114 §8.1, RFC 9204 §6): every code h3 sends is at most 0x202.
pub open spec fn h3_code(c: u64) -> bool {
    c <= QPACK_DECODER_STREAM_ERROR
}

pub open spec fn req_err_code(e: ReqError) -> u64 {
    match e {
        ReqError::Connection(c) => c,
        ReqError::Stream(c) => c,
        // Answered, not closed: the code of reading stopped after the answer (`answered_outs`).
        ReqError::HeadTooLarge => H3_NO_ERROR,
    }
}

/// A stream error is neither a rejection nor a cancellation, nor no error: those codes stand for what the server decided, not for what the bytes are.
pub open spec fn own_code(e: ReqError) -> bool {
    e matches ReqError::Stream(c) ==> c != H3_REQUEST_REJECTED && c != H3_REQUEST_CANCELLED && c != H3_NO_ERROR
}

pub proof fn lemma_lines_code(b: Seq<u8>, left: u64)
    ensures
        rfc_field_lines_bounded(b, left) matches Err(BoundedError::Qpack(c)) ==> c == QPACK_DECOMPRESSION_FAILED,
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_field_line_consumed(b);
        if let Some((f, c)) = rfc_field_line(b) {
            if field_line_size(f) <= left {
                lemma_lines_code(b.skip(c as int), (left - field_line_size(f)) as u64);
            }
        }
    }
}

proof fn lemma_headers_code(ph: request::Phase, p: Seq<u8>)
    ensures
        rfc_headers(ph, p) matches Err(e) ==> h3_code(req_err_code(e)) && own_code(e),
{
    if let Some(c) = rfc_section_start(p) {
        lemma_lines_code(p.skip(c as int), MAX_FIELD_SECTION_SIZE);
    }
}

/// Every error the request-stream spec yields is an h3 code.
pub proof fn lemma_req_code(b: Seq<u8>, ph: request::Phase, acc: Seq<SpecReqEvent>, fin: bool)
    ensures
        rfc_req(b, ph, acc, fin).1 matches Some(e) ==> h3_code(req_err_code(e)) && own_code(e),
    decreases b.len(),
{
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        let p = b.skip(h as int);
        if rfc_req_header_error(ph, ty, len) is None {
            if ty == FRAME_DATA {
                if !data_over(ph, min_len(len, p)) && p.len() >= len {
                    lemma_req_code(p.skip(len as int), sub_cl(ph, len), add_body(acc, p.take(len as int)), fin);
                }
            } else if p.len() >= len {
                if ty == FRAME_HEADERS {
                    lemma_headers_code(ph, p.take(len as int));
                    if let Ok((ev, ph2)) = rfc_headers(ph, p.take(len as int)) {
                        lemma_req_code(p.skip(len as int), ph2, acc.push(ev), fin);
                    }
                } else {
                    lemma_req_code(p.skip(len as int), ph, acc, fin);
                }
            }
        }
    }
}

proof fn lemma_control_code(b: Seq<u8>, st: CtrlState, fin: bool)
    ensures
        rfc_control(b, st, fin).1 matches Some(c) ==> h3_code(c),
    decreases b.len(),
{
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        if rfc_control_header_error(st, ty, len) is None && b.len() >= h + len {
            if let Ok(f) = rfc_frame_payload(ty, b.subrange(h as int, h + len)) {
                if let Ok((evs, st2)) = rfc_control_frame(st, f) {
                    lemma_control_code(b.skip(h + len), st2, fin);
                }
            }
        }
    }
}

proof fn lemma_encoder_code(b: Seq<u8>)
    ensures
        rfc_encoder_stream(b) matches Err(c) ==> c == QPACK_ENCODER_STREAM_ERROR,
    decreases b.len(),
{
    if b.len() > 0 && b[0] & 0xE0u8 == 0x20u8 {
        lemma_prefix_int_consumed(5, b);
        if let PrefixIntSpec::Value { value, consumed } = rfc_prefix_int(5, b) {
            if value == 0 {
                lemma_encoder_code(b.skip(consumed as int));
            }
        }
    }
}

proof fn lemma_decoder_code(b: Seq<u8>)
    ensures
        rfc_decoder_stream(b) matches Err(c) ==> c == QPACK_DECODER_STREAM_ERROR,
    decreases b.len(),
{
    if b.len() > 0 && b[0] & 0xC0u8 == 0x40u8 {
        lemma_prefix_int_consumed(6, b);
        if let PrefixIntSpec::Value { value, consumed } = rfc_prefix_int(6, b) {
            lemma_decoder_code(b.skip(consumed as int));
        }
    }
}

/// Every error the uni-stream spec yields is an h3 code.
pub proof fn lemma_uni_code(b: Seq<u8>, fin: bool, seen: SeenUni)
    ensures
        rfc_uni_stream(b, fin, seen).1 matches Some(c) ==> h3_code(c),
{
    if let Some((n, ty)) = rfc_varint_decode(b) {
        let t = b.skip(n as int);
        lemma_control_code(t, ctrl_init(), fin);
        lemma_encoder_code(t);
        lemma_decoder_code(t);
    }
}

/// Bytes are never no error: H3_NO_ERROR stands for what the server decided, as the codes `own_code` names do.
pub proof fn lemma_req_loud(b: Seq<u8>, ph: request::Phase, acc: Seq<SpecReqEvent>, fin: bool)
    ensures
        rfc_req(b, ph, acc, fin).1 != Some(ReqError::Connection(H3_NO_ERROR)),
    decreases b.len(),
{
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        let p = b.skip(h as int);
        if rfc_req_header_error(ph, ty, len) is None {
            if ty == FRAME_DATA {
                if !data_over(ph, min_len(len, p)) && p.len() >= len {
                    lemma_req_loud(p.skip(len as int), sub_cl(ph, len), add_body(acc, p.take(len as int)), fin);
                }
            } else if p.len() >= len {
                if ty == FRAME_HEADERS {
                    let q = p.take(len as int);
                    if let Some(c) = rfc_section_start(q) {
                        lemma_lines_code(q.skip(c as int), MAX_FIELD_SECTION_SIZE);
                    }
                    if let Ok((ev, ph2)) = rfc_headers(ph, q) {
                        lemma_req_loud(p.skip(len as int), ph2, acc.push(ev), fin);
                    }
                } else {
                    lemma_req_loud(p.skip(len as int), ph, acc, fin);
                }
            }
        }
    }
}

proof fn lemma_control_loud(b: Seq<u8>, st: CtrlState, fin: bool)
    ensures
        rfc_control(b, st, fin).1 != Some(H3_NO_ERROR),
    decreases b.len(),
{
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        if rfc_control_header_error(st, ty, len) is None && b.len() >= h + len {
            if let Ok(f) = rfc_frame_payload(ty, b.subrange(h as int, h + len)) {
                if let Ok((evs, st2)) = rfc_control_frame(st, f) {
                    lemma_control_loud(b.skip(h + len), st2, fin);
                }
            }
        }
    }
}

/// So of a unidirectional stream.
pub proof fn lemma_uni_loud(b: Seq<u8>, fin: bool, seen: SeenUni)
    ensures
        rfc_uni_stream(b, fin, seen).1 != Some(H3_NO_ERROR),
{
    if let Some((n, ty)) = rfc_varint_decode(b) {
        let t = b.skip(n as int);
        lemma_control_loud(t, ctrl_init(), fin);
        lemma_encoder_code(t);
        lemma_decoder_code(t);
    }
}

/// Request-call outputs: a CloseConnection carries the machine's connection error's code.
proof fn lemma_req_outs_codes(id: u64, evs: Seq<SpecReqEvent>, tr: Seq<(Seq<u8>, Seq<u8>)>, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        req_outs(id, evs, tr, err, cx, o),
        err matches Some(e) ==> h3_code(req_err_code(e)),
    ensures
        forall|i: int| 0 <= i < o.len() ==> (#[trigger] o[i] matches SpecOutput::CloseConnection { code } ==> h3_code(code)),
    decreases evs.len(),
{
    reveal(one_response);
    if evs.len() == 0 {
        if err == Some(ReqError::HeadTooLarge) {
            let stop = stop_outs(id, H3_NO_ERROR, cx.fin);
            assert forall|i: int| 0 <= i < o.len() implies (#[trigger] o[i] matches SpecOutput::CloseConnection { code } ==> h3_code(code)) by {
                if cx.send_open && fits_peer(cx.peer, fields_size(resp_fields(empty_response(431)))) {
                    if i == 0 {
                        assert(o[0] == o.take(1)[0]);
                    } else {
                        assert(o[i] == o.skip(1)[i - 1]);
                    }
                }
            }
        }
    } else {
        match evs[0] {
            SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => {},
            SpecReqEvent::Head(SpecRequestHead::Request(r)) => {
                if http_scheme(r.scheme) {
                    lemma_req_outs_codes(id, evs.skip(1), tr, err, cx, o.skip(1));
                    assert forall|i: int| 0 <= i < o.len() implies (#[trigger] o[i] matches SpecOutput::CloseConnection { code } ==> h3_code(code)) by {
                        if i > 0 {
                            assert(o[i] == o.skip(1)[i - 1]);
                        }
                    }
                }
            },
            SpecReqEvent::BodyBytes(d) => {
                lemma_req_outs_codes(id, evs.skip(1), tr, err, cx, o.skip(1));
                assert forall|i: int| 0 <= i < o.len() implies (#[trigger] o[i] matches SpecOutput::CloseConnection { code } ==> h3_code(code)) by {
                    if i > 0 {
                        assert(o[i] == o.skip(1)[i - 1]);
                    }
                }
            },
            SpecReqEvent::Trailers(t) => {
                lemma_req_outs_codes(id, evs.skip(1), t, err, cx, o);
            },
            SpecReqEvent::End => {
                lemma_req_outs_codes(id, evs.skip(1), Seq::empty(), err, cx, o.skip(1));
                assert forall|i: int| 0 <= i < o.len() implies (#[trigger] o[i] matches SpecOutput::CloseConnection { code } ==> h3_code(code)) by {
                    if i > 0 {
                        assert(o[i] == o.skip(1)[i - 1]);
                    }
                }
            },
        }
        if let SpecReqEvent::Head(h) = evs[0] {
            let st: u16 = if h is Connect { 501 } else { 421 };
            if internal_head(evs[0]) {
                let stop = stop_outs(id, H3_NO_ERROR, cx.fin);
                assert forall|i: int| 0 <= i < o.len() implies (#[trigger] o[i] matches SpecOutput::CloseConnection { code } ==> h3_code(code)) by {
                    if cx.send_open && fits_peer(cx.peer, fields_size(resp_fields(empty_response(st)))) {
                        if i == 0 {
                            assert(o[0] == o.take(1)[0]);
                        } else {
                            assert(o[i] == o.skip(1)[i - 1]);
                        }
                    }
                }
            }
        }
    }
}

proof fn lemma_codes_from(o: Seq<SpecOutput>)
    requires
        forall|i: int| 0 <= i < o.len() ==> (#[trigger] o[i] matches SpecOutput::CloseConnection { code } ==> h3_code(code)),
    ensures
        forall|i: int| 0 <= i < o.len() ==> (#[trigger] o[i] matches SpecOutput::CloseConnection { code } ==> code <= VARINT_MAX),
{
    assert(QPACK_DECODER_STREAM_ERROR <= VARINT_MAX);
}

/// `added` from nothing is the whole output's view.
pub proof fn lemma_added_empty(o1: Seq<Output>)
    ensures
        added(Seq::empty(), o1) == outs_view(o1),
{
    assert(o1.skip(0) =~= o1);
}

/// P6 for `on_stream_data`.
pub proof fn lemma_p6_on_stream_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
    ensures
        h3_close_codes_ok(outs_view(o1)),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    if old.v_closed() {
        assert(a =~= Seq::<SpecOutput>::empty());
    } else if id % 4 == 0 {
        if !old.v_req_known(id) && v_rejected_id(old, id) {
        } else if old.v_req_known(id) && !old.v_req_receiving(id) {
        } else {
            let h = new.v_req_hist(id);
            let e0 = if old.v_req_receiving(id) { old.v_req_hist(id).1 } else { Seq::<SpecReqEvent>::empty() };
            let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
            let s0 = v_state_before(old, id);
            lemma_req_code(h.0, request::Phase::AwaitHeaders, Seq::empty(), fin);
            lemma_req_outs_codes(
                id,
                h.1.skip(e0.len() as int),
                t0,
                req_err(h.0, fin),
                Ctx { fin, peer: old.v_peer_max_field_section(), send_open: s0.send_open },
                a,
            );
        }
        lemma_codes_from(a);
    } else if id % 4 == 2 {
        let h = new.v_uni_hist(id);
        lemma_uni_code(h.0, fin, h.1);
        lemma_codes_from(a);
    } else {
        lemma_codes_from(a);
    }
}

/// P6 for `on_stream_reset`.
pub proof fn lemma_p6_on_stream_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stream_reset(old, new, id, code, Seq::empty(), o1),
    ensures
        h3_close_codes_ok(outs_view(o1)),
{
    lemma_added_empty(o1);
    if old.v_closed() {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    }
    lemma_codes_from(outs_view(o1));
}

/// P6 for `on_stop_sending`.
pub proof fn lemma_p6_on_stop_sending(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stop_sending(old, new, id, code, Seq::empty(), o1),
    ensures
        h3_close_codes_ok(outs_view(o1)),
{
    lemma_added_empty(o1);
    if old.v_closed() {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    }
    lemma_codes_from(outs_view(o1));
}

/// P6 for `start`.
pub proof fn lemma_p6_start(old: SpecH3, new: SpecH3, o1: Seq<Output>)
    requires
        h3_step_start(old, new, Seq::empty(), o1),
    ensures
        h3_close_codes_ok(outs_view(o1)),
{
    lemma_added_empty(o1);
}

/// P6 for `shutdown`.
pub proof fn lemma_p6_shutdown(old: SpecH3, new: SpecH3, o1: Seq<Output>)
    requires
        h3_step_shutdown(old, new, Seq::empty(), o1),
    ensures
        h3_close_codes_ok(outs_view(o1)),
{
    lemma_added_empty(o1);
}

/// P6 for `send_response`.
pub proof fn lemma_p6_send_response(old: SpecH3, new: SpecH3, id: u64, resp: SpecResponse, fin: bool, o1: Seq<Output>, r: Result<(), ()>)
    requires
        h3_step_send_response(old, new, id, resp, fin, Seq::empty(), o1, r),
    ensures
        h3_close_codes_ok(outs_view(o1)),
{
    reveal(one_response_f);
    lemma_added_empty(o1);
    if r is Err {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    }
}

/// P6 for `send_body`.
pub proof fn lemma_p6_send_body(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>, r: Result<(), ()>)
    requires
        h3_step_send_body(old, new, id, data, fin, Seq::empty(), o1, r),
    ensures
        h3_close_codes_ok(outs_view(o1)),
{
    reveal(body_piece_outs);
    lemma_added_empty(o1);
    if r is Err {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    }
}

} // verus!
