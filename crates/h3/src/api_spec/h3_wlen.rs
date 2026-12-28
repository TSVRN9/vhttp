//! Ruling H34F-R6 over the step relations: every StreamWrite an `H3Api` call emits is within the call's named bound
//! (`h3_writes_le`, api.rs). Control-stream writes are the fixed preamble and one GOAWAY frame, a body piece is one
//! DATA frame, and every response (the application's, or the 501/421/431 h3 answers itself) is within
//! `h3_resp_write_max`, which `response_wire` states. Spec and proof only.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // a proof fn: erased in a plain build
use super::h3_codes::lemma_added_empty;
#[allow(unused_imports)]
use super::h3_step::*;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{h3_answer_write_max, h3_body_write_max, h3_ctrl_write_max, h3_resp_write_max, h3_writes_le};
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::message::*;
#[allow(unused_imports)]
use crate::request::{ReqError, SpecReqEvent};
#[allow(unused_imports)]
use wire::varint::*;

verus! {

/// No output of `o` is a StreamWrite.
pub open spec fn no_writes(o: Seq<SpecOutput>) -> bool {
    forall|i: int| 0 <= i < o.len() ==> !((#[trigger] o[i]) is StreamWrite)
}

proof fn lemma_le_mono(o: Seq<SpecOutput>, w: int, w2: int)
    requires
        h3_writes_le(o, w),
        w <= w2,
    ensures
        h3_writes_le(o, w2),
{
    assert forall|i: int| 0 <= i < o.len() implies (#[trigger] o[i] matches SpecOutput::StreamWrite { data, .. }
        ==> data.len() <= w2) by {
        if let SpecOutput::StreamWrite { data, .. } = o[i] {
            assert(data.len() <= w);
        }
    }
}

proof fn lemma_stop_outs(id: u64, code: u64, fin: bool)
    ensures
        no_writes(stop_outs(id, code, fin)),
{
}

proof fn lemma_rejected_outs(id: u64, fin: bool)
    ensures
        no_writes(rejected_outs(id, fin)),
{
    let s = stop_outs(id, H3_REQUEST_REJECTED, fin);
    let o = rejected_outs(id, fin);
    assert forall|i: int| 0 <= i < o.len() implies !((#[trigger] o[i]) is StreamWrite) by {
        if i > 0 {
            assert(o[i] == s[i - 1]);
        }
    }
}

proof fn lemma_err_outs(id: u64, e: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        err_outs(id, e, cx, o),
    ensures
        h3_writes_le(o, h3_answer_write_max()),
{
    if e == Some(ReqError::HeadTooLarge) {
        lemma_answered_wlen(id, 431, cx, o);
    }
    if let Some(ReqError::Stream(c)) = e {
        let a = if cx.send_open {
            seq![SpecOutput::ResetStream { stream_id: id, code: c }]
        } else {
            Seq::empty()
        };
        let s = stop_outs(id, c, cx.fin);
        assert(o == a + s);
        assert forall|i: int| 0 <= i < o.len() implies !((#[trigger] o[i]) is StreamWrite) by {
            if i >= a.len() {
                assert(o[i] == s[i - a.len()]);
            } else {
                assert(o[i] == a[i]);
            }
        }
    }
}

/// An empty response's one write is within `h3_answer_write_max`.
proof fn lemma_answer_max(status: u16)
    ensures
        h3_resp_write_max(empty_response(status)) == h3_answer_write_max(),
{
    lemma_resp_fields_size(empty_response(status));
}

/// The outputs of a request h3 answers itself: the response's one write, within `h3_answer_write_max`.
proof fn lemma_answered_wlen(id: u64, status: u16, cx: Ctx, o: Seq<SpecOutput>)
    requires
        answered_outs(id, status, cx, o),
    ensures
        h3_writes_le(o, h3_answer_write_max()),
{
    let stop = stop_outs(id, H3_NO_ERROR, cx.fin);
    lemma_stop_outs(id, H3_NO_ERROR, cx.fin);
    lemma_rejected_outs(id, cx.fin);
    lemma_answer_max(status);
    if cx.send_open && fits_peer(cx.peer, fields_size(resp_fields(empty_response(status)))) {
        assert forall|i: int| 0 <= i < o.len() implies (#[trigger] o[i] matches SpecOutput::StreamWrite { data, .. }
            ==> data.len() <= h3_answer_write_max()) by {
            if i == 0 {
                assert(o[0] == o.take(1)[0]);
            } else {
                assert(o[i] == o.skip(1)[i - 1]);
            }
        }
    }
}

/// Request-call outputs: the only writes are h3's own answers.
proof fn lemma_req_outs_wlen(id: u64, evs: Seq<SpecReqEvent>, tr: Seq<(Seq<u8>, Seq<u8>)>, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        req_outs(id, evs, tr, err, cx, o),
    ensures
        h3_writes_le(o, h3_answer_write_max()),
    decreases evs.len(),
{
    if evs.len() == 0 {
        lemma_err_outs(id, err, cx, o);
    } else {
        match evs[0] {
            SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => {
                lemma_answered_wlen(id, 501, cx, o);
            },
            SpecReqEvent::Head(SpecRequestHead::Request(r)) => {
                if !http_scheme(r.scheme) {
                    lemma_answered_wlen(id, 421, cx, o);
                } else {
                    lemma_req_outs_wlen(id, evs.skip(1), tr, err, cx, o.skip(1));
                    lemma_tail_wlen(o);
                }
            },
            SpecReqEvent::BodyBytes(d) => {
                lemma_req_outs_wlen(id, evs.skip(1), tr, err, cx, o.skip(1));
                lemma_tail_wlen(o);
            },
            SpecReqEvent::Trailers(t) => {
                lemma_req_outs_wlen(id, evs.skip(1), t, err, cx, o);
            },
            SpecReqEvent::End => {
                lemma_req_outs_wlen(id, evs.skip(1), Seq::empty(), err, cx, o.skip(1));
                lemma_tail_wlen(o);
            },
        }
    }
}

/// A non-write followed by writes within the bound.
proof fn lemma_tail_wlen(o: Seq<SpecOutput>)
    requires
        o.len() > 0,
        !(o[0] is StreamWrite),
        h3_writes_le(o.skip(1), h3_answer_write_max()),
    ensures
        h3_writes_le(o, h3_answer_write_max()),
{
    assert forall|i: int| 0 <= i < o.len() implies (#[trigger] o[i] matches SpecOutput::StreamWrite { data, .. }
        ==> data.len() <= h3_answer_write_max()) by {
        if i > 0 {
            assert(o[i] == o.skip(1)[i - 1]);
        }
    }
}

/// H34F-R6 for `on_stream_data`.
pub proof fn lemma_wlen_on_stream_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
    ensures
        h3_writes_le(outs_view(o1), h3_answer_write_max()),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    if old.v_closed() {
        assert(a =~= Seq::<SpecOutput>::empty());
    } else if id % 4 == 0 {
        if !old.v_req_known(id) && v_rejected_id(old, id) {
            lemma_rejected_outs(id, fin);
        } else if old.v_req_known(id) && !old.v_req_receiving(id) {
        } else {
            let h = new.v_req_hist(id);
            let e0 = if old.v_req_receiving(id) { old.v_req_hist(id).1 } else { Seq::<SpecReqEvent>::empty() };
            let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
            let s0 = v_state_before(old, id);
            lemma_req_outs_wlen(
                id,
                h.1.skip(e0.len() as int),
                t0,
                req_err(h.0, fin),
                Ctx { fin, peer: old.v_peer_max_field_section(), send_open: s0.send_open },
                a,
            );
        }
    }
}

/// H34F-R6 for `on_stream_reset`: no writes.
pub proof fn lemma_wlen_on_stream_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, unread: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_reset(old, new, id, code, unread, Seq::empty(), o1),
    ensures
        h3_writes_le(outs_view(o1), 0),
{
    lemma_added_empty(o1);
    if old.v_closed() {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    }
}

/// H34F-R6 for `on_stop_sending`: no writes.
pub proof fn lemma_wlen_on_stop_sending(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stop_sending(old, new, id, code, Seq::empty(), o1),
    ensures
        h3_writes_le(outs_view(o1), 0),
{
    lemma_added_empty(o1);
    if old.v_closed() {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    }
}

/// `start`'s outputs: at most the preamble, ten bytes.
proof fn lemma_start_outs_wlen(c: SpecH3)
    ensures
        h3_writes_le(v_start_outs(c), 10),
{
    lemma_preamble_bytes();
}

/// H34F-R6 for `start`.
pub proof fn lemma_wlen_start(old: SpecH3, new: SpecH3, o1: Seq<Output>)
    requires
        h3_step_start(old, new, Seq::empty(), o1),
    ensures
        h3_writes_le(outs_view(o1), h3_ctrl_write_max()),
{
    lemma_added_empty(o1);
    lemma_start_outs_wlen(old);
    lemma_le_mono(outs_view(o1), 10, h3_ctrl_write_max());
}

/// H34F-R6 for `shutdown`: the preamble, then one GOAWAY frame (a varint payload).
pub proof fn lemma_wlen_shutdown(old: SpecH3, new: SpecH3, o1: Seq<Output>)
    requires
        h3_step_shutdown(old, new, Seq::empty(), o1),
    ensures
        h3_writes_le(outs_view(o1), h3_ctrl_write_max()),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    let g = goaway_id(old.v_highest_accepted(), old.v_goaways());
    let s = v_start_outs(old);
    lemma_start_outs_wlen(old);
    if !old.v_closed() && g <= VARINT_MAX {
        let p = spec_varint(g as u64);
        theorem_serialize_matches_rfc(g as u64);
        lemma_frame_len(FRAME_GOAWAY, p);
        assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i] matches SpecOutput::StreamWrite { data, .. }
            ==> data.len() <= h3_ctrl_write_max()) by {
            if i < s.len() {
                assert(a[i] == s[i]);
            }
        }
    } else {
        lemma_le_mono(a, 10, h3_ctrl_write_max());
    }
}

/// H34F-R6 for `send_response`: its one write carries the response (`response_wire`).
pub proof fn lemma_wlen_send_response(old: SpecH3, new: SpecH3, id: u64, resp: SpecResponse, fin: bool, o1: Seq<Output>, r: Result<(), ()>)
    requires
        h3_step_send_response(old, new, id, resp, fin, Seq::empty(), o1, r),
    ensures
        h3_writes_le(outs_view(o1), h3_resp_write_max(resp)),
{
    reveal(one_response_f);
    lemma_added_empty(o1);
    if r is Err {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    }
}

/// H34F-R6 for `send_body`: its one write is the piece's DATA frame.
pub proof fn lemma_wlen_send_body(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>, r: Result<(), ()>)
    requires
        h3_step_send_body(old, new, id, data, fin, Seq::empty(), o1, r),
    ensures
        h3_writes_le(outs_view(o1), h3_body_write_max(data.len())),
{
    reveal(body_piece_outs);
    lemma_added_empty(o1);
    if r is Err {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    } else {
        lemma_body_frames_len(data);
    }
}

} // verus!
