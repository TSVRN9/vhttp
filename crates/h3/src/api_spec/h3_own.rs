//! What h3 answers itself, stated over the bytes of the request stream alone (`rfc_own_status`): a call that writes a
//! request stream writes the bare response of the status those bytes ask for, on a stream h3 had not written and whose
//! request it had not handed out. Spec and proof only.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use super::h3_heads::{lemma_head_in, lemma_one_head};
#[allow(unused_imports)]
use super::h3_step::*;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[cfg(verus_keep_ghost)]  // a proof fn: erased in a plain build
use super::h3_wtgt::lemma_stream_heads;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{h3_has_head, h3_writes_new, h3_writes_only};
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::message::*;
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use crate::req_head::{lemma_first_event, lemma_request_head_fin, rfc_request_head};
#[allow(unused_imports)]
use crate::request::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9110#section-9.1
//# An origin server that receives a request method that is unrecognized or not implemented SHOULD respond with the 501
//# (Not Implemented) status code.
/// The status h3 answers a request head with itself: 501 for a CONNECT, 421 for a scheme it has no authority for.
pub open spec fn own_head(h: SpecRequestHead) -> Option<u16> {
    match h {
        SpecRequestHead::Connect { .. } => Some(501u16),
        SpecRequestHead::Request(r) => if http_scheme(r.scheme) {
            None
        } else {
            Some(421u16)
        },
    }
}

/// The status a request stream's events and error ask h3 itself for: its head's, or 431 for a header section too large.
pub open spec fn own_of(r: (Seq<SpecReqEvent>, Option<ReqError>)) -> Option<u16> {
    if r.0.len() > 0 {
        match r.0[0] {
            SpecReqEvent::Head(h) => own_head(h),
            _ => None,
        }
    } else if r.1 == Some(ReqError::HeadTooLarge) {
        Some(431u16)
    } else {
        None
    }
}

/// The status of the response h3 gives by itself to the request stream that delivered the bytes `b`, if it gives one.
#[verifier::opaque]
pub open spec fn rfc_own_status(b: Seq<u8>) -> Option<u16> {
    own_of(rfc_request_stream(b, false))
}

/// `w` is the bare response the bytes `b` of a request stream ask h3 itself for.
pub open spec fn own_answer(b: Seq<u8>, w: Seq<u8>) -> bool {
    rfc_own_status(b) matches Some(s) && response_wire(w, empty_response(s))
}

/// A stream that ended without an error has a header section.
proof fn lemma_whole_head(b: Seq<u8>)
    requires
        rfc_request_stream(b, true).1 is None,
    ensures
        rfc_request_stream(b, true).0.len() > 0,
        rfc_request_stream(b, true).0[0] is Head,
    decreases b.len(),
{
    hide(rfc_headers);
    let none = Seq::<SpecReqEvent>::empty();
    let ph = Phase::AwaitHeaders;
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        let p = b.skip(h as int);
        if rfc_req_header_error(ph, ty, len) is None && ty != FRAME_DATA && p.len() >= len {
            if ty == FRAME_HEADERS {
                if let Ok((ev, ph2)) = rfc_headers(ph, p.take(len as int)) {
                    assert(ev is Head) by {
                        reveal(rfc_headers);
                    }
                    lemma_first_event(p.skip(len as int), ph2, none.push(ev), true);
                }
            } else {
                lemma_whole_head(p.skip(len as int));
            }
        }
    }
}

/// So its bytes ask for an answer: they hold a request, or one that h3 answers itself.
pub proof fn lemma_whole_asks(b: Seq<u8>)
    requires
        rfc_request_stream(b, true).1 is None,
    ensures
        rfc_request_head(b) is Some || rfc_own_status(b) is Some,
{
    lemma_whole_head(b);
    lemma_request_head_fin(b, true);
    reveal(rfc_own_status);
    lemma_own_of_stays(b, Seq::empty(), true, false);
    assert(b + Seq::<u8>::empty() =~= b);
}

/// More bytes, or the end of the stream, leave the status as it is.
proof fn lemma_own_of_stays(b: Seq<u8>, d: Seq<u8>, f0: bool, f1: bool)
    ensures
        own_of(rfc_request_stream(b, f0)) is Some ==> own_of(rfc_request_stream(b + d, f1)) == own_of(
            rfc_request_stream(b, f0),
        ),
    decreases b.len(),
{
    hide(rfc_headers);
    let none = Seq::<SpecReqEvent>::empty();
    let ph = Phase::AwaitHeaders;
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        lemma_frame_header_prefix(b, d);
        let p = b.skip(h as int);
        let q = (b + d).skip(h as int);
        assert(q =~= p + d);
        if rfc_req_header_error(ph, ty, len) is None && ty != FRAME_DATA && p.len() >= len {
            assert(q.take(len as int) =~= p.take(len as int));
            assert(q.skip(len as int) =~= p.skip(len as int) + d);
            if ty == FRAME_HEADERS {
                if let Ok((ev, ph2)) = rfc_headers(ph, p.take(len as int)) {
                    assert(ev is Head) by {
                        reveal(rfc_headers);
                    }
                    lemma_first_event(p.skip(len as int), ph2, none.push(ev), f0);
                    lemma_first_event(q.skip(len as int), ph2, none.push(ev), f1);
                }
            } else {
                lemma_own_of_stays(p.skip(len as int), d, f0, f1);
            }
        }
    }
}

/// What h3 answers itself by the bytes of a stream, ended or not (the second case of `h3_refused::rfc_h3_abort`), has a status.
pub proof fn lemma_answered_status(b: Seq<u8>, fin: bool)
    ensures
        !no_internal(rfc_request_stream(b, fin).0) || rfc_request_stream(b, fin).1 == Some(ReqError::HeadTooLarge) ==> rfc_own_status(b) is Some,
{
    let r = rfc_request_stream(b, fin);
    crate::api_spec::h3_heads::lemma_heads_first(b, Phase::AwaitHeaders, Seq::empty(), fin);
    lemma_too_large_none(b, fin);
    if !no_internal(r.0) {
        let i = choose|i: int| 0 <= i < r.0.len() && internal_head(#[trigger] r.0[i]);
        assert(r.0[i] is Head);
        assert(i == 0);
    }
    if !no_internal(r.0) || r.1 == Some(ReqError::HeadTooLarge) {
        reveal(rfc_own_status);
        lemma_own_of_stays(b, Seq::empty(), fin, false);
        assert(b + Seq::<u8>::empty() =~= b);
    }
}

/// The status h3 answers with stays the one it is as more bytes arrive.
pub proof fn lemma_own_status_stays(b: Seq<u8>, d: Seq<u8>)
    ensures
        rfc_own_status(b) is Some ==> rfc_own_status(b + d) == rfc_own_status(b),
{
    reveal(rfc_own_status);
    lemma_own_of_stays(b, d, false, false);
}

/// The events of a stream whose header section is too large are none.
proof fn lemma_too_large_none(b: Seq<u8>, fin: bool)
    ensures
        rfc_request_stream(b, fin).1 == Some(ReqError::HeadTooLarge) ==> rfc_request_stream(b, fin).0.len() == 0,
    decreases b.len(),
{
    hide(rfc_headers);
    let none = Seq::<SpecReqEvent>::empty();
    let ph = Phase::AwaitHeaders;
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        let p = b.skip(h as int);
        if rfc_req_header_error(ph, ty, len) is None && ty != FRAME_DATA && p.len() >= len {
            if ty == FRAME_HEADERS {
                if let Ok((ev, ph2)) = rfc_headers(ph, p.take(len as int)) {
                    assert(ev is Head && !(ph2 is AwaitHeaders)) by {
                        reveal(rfc_headers);
                    }
                    super::h3_wtgt::lemma_rfc_req_heads(p.skip(len as int), ph2, none.push(ev), fin);
                }
            } else {
                lemma_too_large_none(p.skip(len as int), fin);
            }
        }
    }
}

/// An answer's one write: its status's bare response, with FIN, and only while our sending part is open.
proof fn lemma_answered_write(id: u64, status: u16, cx: Ctx, o: Seq<SpecOutput>, j: int)
    requires
        answered_outs(id, status, cx, o),
        0 <= j < o.len(),
        o[j] is StreamWrite,
    ensures
        o[j]->StreamWrite_fin,
        cx.send_open,
        response_wire(o[j]->StreamWrite_data, empty_response(status)),
{
    if cx.send_open && fits_peer(cx.peer, fields_size(resp_fields(empty_response(status)))) {
        if j > 0 {
            assert(o.skip(1)[j - 1] == o[j]);
        } else {
            assert(o.take(1)[0] == o[0]);
        }
    }
}

/// A write among a call's outputs answers the head `evs[k]`, or (`k < 0`) a header section too large.
proof fn lemma_req_write(
    id: u64,
    evs: Seq<SpecReqEvent>,
    tr: Seq<(Seq<u8>, Seq<u8>)>,
    err: Option<ReqError>,
    cx: Ctx,
    o: Seq<SpecOutput>,
    j: int,
) -> (r: (int, u16))
    requires
        req_outs(id, evs, tr, err, cx, o),
        0 <= j < o.len(),
        o[j] is StreamWrite,
    ensures
        cx.send_open,
        o[j]->StreamWrite_fin,
        response_wire(o[j]->StreamWrite_data, empty_response(r.1)),
        r.0 >= 0 ==> r.0 < evs.len() && evs[r.0] is Head && own_head(evs[r.0]->Head_0) == Some(r.1),
        r.0 < 0 ==> err == Some(ReqError::HeadTooLarge) && r.1 == 431,
    decreases evs.len(),
{
    hide(answered_outs);
    hide(response_wire);
    if evs.len() == 0 {
        if err == Some(ReqError::HeadTooLarge) {
            lemma_answered_write(id, 431, cx, o, j);
        }
        (-1, 431)
    } else {
        let r = match evs[0] {
            SpecReqEvent::Head(SpecRequestHead::Request(r)) if http_scheme(r.scheme) => lemma_req_write(
                id,
                evs.skip(1),
                tr,
                err,
                cx,
                o.skip(1),
                j - 1,
            ),
            SpecReqEvent::Head(h) => {
                let s = if h is Connect { 501u16 } else { 421u16 };
                lemma_answered_write(id, s, cx, o, j);
                return (0, s);
            },
            SpecReqEvent::BodyBytes(_) => lemma_req_write(id, evs.skip(1), tr, err, cx, o.skip(1), j - 1),
            SpecReqEvent::Trailers(t) => lemma_req_write(id, evs.skip(1), t, err, cx, o, j),
            SpecReqEvent::End => lemma_req_write(id, evs.skip(1), Seq::empty(), err, cx, o.skip(1), j - 1),
        };
        if r.0 < 0 {
            r
        } else {
            (r.0 + 1, r.1)
        }
    }
}

/// With at most one write on `id`, the bytes written on it are that write's, or none.
proof fn lemma_writes_of_one(o: Seq<SpecOutput>, id: u64) -> (j: int)
    requires
        forall|i: int, k: int|
            0 <= i < o.len() && 0 <= k < o.len() && (#[trigger] o[i]) is StreamWrite && (#[trigger] o[k]) is StreamWrite
                ==> i == k,
    ensures
        writes_on(o, id).len() > 0 ==> 0 <= j < o.len() && o[j] is StreamWrite && writes_on(o, id)
            == o[j]->StreamWrite_data,
    decreases o.len(),
{
    if o.len() == 0 {
        0
    } else {
        let d = o.drop_last();
        assert forall|i: int, k: int|
            0 <= i < d.len() && 0 <= k < d.len() && (#[trigger] d[i]) is StreamWrite && (#[trigger] d[k]) is StreamWrite
                implies i == k by {
            assert(d[i] == o[i] && d[k] == o[k]);
        }
        let j = lemma_writes_of_one(d, id);
        let l = o.len() - 1;
        if writes_on(d, id).len() > 0 {
            assert(o[j] == d[j]);
            assert(!(o[l] is StreamWrite));
            assert(writes_on(o, id) =~= writes_on(d, id));
            j
        } else {
            assert(writes_on(d, id) =~= Seq::<u8>::empty());
            if o.last() is StreamWrite {
                assert(writes_on(o, id) =~= o[l]->StreamWrite_data || writes_on(o, id) =~= Seq::<u8>::empty());
            } else {
                assert(writes_on(o, id) =~= Seq::<u8>::empty());
            }
            l
        }
    }
}

/// Writes on `id` alone put nothing on another stream.
pub proof fn lemma_writes_other(o: Seq<SpecOutput>, id: u64, y: u64)
    requires
        h3_writes_only(o, id),
        y != id,
    ensures
        writes_on(o, y) == Seq::<u8>::empty(),
    decreases o.len(),
{
    if o.len() > 0 {
        let d = o.drop_last();
        assert forall|i: int| 0 <= i < d.len() && (#[trigger] d[i]) is StreamWrite implies d[i]->StreamWrite_stream_id
            == id by {
            assert(d[i] == o[i]);
        }
        lemma_writes_other(d, id, y);
        assert(o[o.len() - 1] == o.last());
        assert(writes_on(o, y) =~= Seq::<u8>::empty());
    }
}

/// What the call wrote on `id` answers the stream's bytes.
proof fn lemma_own_fed(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>, j: int)
    requires
        v_req_fed(old, new, id, data, fin, o),
        0 <= j < o.len(),
        o[j] is StreamWrite,
    ensures
        own_answer(new.v_req_hist(id).0, o[j]->StreamWrite_data),
        o[j]->StreamWrite_fin,
        v_state_before(old, id).send_open,
        !new.v_closed() && new.v_req_known(id) ==> !new.v_req_state(id)->0.send_open,
{
    hide(rfc_req);
    hide(req_outs);
    hide(push_all);
    hide(response_wire);
    let h = new.v_req_hist(id);
    let e0 = if old.v_req_receiving(id) { old.v_req_hist(id).1 } else { Seq::<SpecReqEvent>::empty() };
    let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
    let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: v_state_before(old, id).send_open };
    let ne = h.1.skip(e0.len() as int);
    let (k, s) = lemma_req_write(id, ne, t0, req_err(h.0, fin), cx, o, j);
    let r = rfc_request_stream(h.0, fin);
    if k >= 0 {
        assert(h.1[e0.len() + k] == ne[k]);
        let m = lemma_head_in(h.1, e0.len() + k);
        lemma_one_head(h.0, fin, m);
        assert(r.0[0] == ne[k]);
        assert(internal_head(ne[k]));
    } else {
        lemma_too_large_none(h.0, fin);
    }
    assert(own_of(r) == Some(s));
    reveal(rfc_own_status);
    lemma_own_of_stays(h.0, Seq::empty(), fin, false);
    assert(h.0 + Seq::<u8>::empty() =~= h.0);
}

/// `on_stream_data` on request stream `id` writes it nothing, or the answer its bytes ask h3 itself for; and then the
/// stream was being received or new, with our sending part open, which it ends.
pub proof fn lemma_own_on_stream_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_writes_new(old, new, outs_view(o1)),
        !old.v_closed(),
        id % 4 == 0,
    ensures
        writes_on(outs_view(o1), id).len() > 0 ==> own_answer(new.v_req_hist(id).0, writes_on(outs_view(o1), id))
            && v_state_before(old, id).send_open && (old.v_req_receiving(id) || (!old.v_req_known(id) && !v_rejected_id(old, id)))
            && (!new.v_closed() && new.v_req_known(id)
            ==> !new.v_req_state(id)->0.send_open),
{
    hide(v_req_fed);
    hide(own_answer);
    let o = outs_view(o1);
    super::h3_codes::lemma_added_empty(o1);
    assert(v_req_call(old, new, id, data, fin, o));
    let j = lemma_writes_of_one(o, id);
    if writes_on(o, id).len() > 0 {
        if old.v_req_receiving(id) || (!old.v_req_known(id) && !v_rejected_id(old, id)) {
            lemma_own_fed(old, new, id, data, fin, o, j);
        }
    }
}

/// Every write of `o` has bytes and ends its stream: h3 ends no stream it said nothing on, and gives its own answers whole.
pub open spec fn writes_say(o: Seq<SpecOutput>) -> bool {
    forall|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite ==> o[i]->StreamWrite_data.len() > 0 && o[i]->StreamWrite_fin
}

/// A response on the wire is not empty: it begins with a HEADERS frame.
pub proof fn lemma_wire_says(w: Seq<u8>, r: SpecResponse)
    requires
        response_wire(w, r),
    ensures
        w.len() > 0,
{
    if w.len() == 0 {
        assert(rfc_frame_header(w) is None);
    }
}

/// `writes_say` of what `on_stream_data` writes on a request stream.
#[verifier::spinoff_prover]
pub proof fn lemma_own_says(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        !old.v_closed(),
        id % 4 == 0,
    ensures
        writes_say(outs_view(o1)),
{
    hide(v_req_fed);
    hide(response_wire);
    let o = outs_view(o1);
    super::h3_codes::lemma_added_empty(o1);
    assert(v_req_call(old, new, id, data, fin, o));
    assert forall|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite implies o[i]->StreamWrite_data.len() > 0 && o[i]->StreamWrite_fin by {
        if old.v_req_receiving(id) || (!old.v_req_known(id) && !v_rejected_id(old, id)) {
            lemma_own_fed(old, new, id, data, fin, o, i);
            let b = new.v_req_hist(id).0;
            lemma_wire_says(o[i]->StreamWrite_data, empty_response(rfc_own_status(b)->0));
        } else if old.v_req_known(id) {
            assert(o.len() == 0);
        } else {
            let s = stop_outs(id, H3_REQUEST_REJECTED, fin);
            if i > 0 {
                assert(o[i] == s[i - 1]);
            }
        }
    }
}

/// The bytes of request stream `id` once `data` more are fed: h3's own copy while it receives the stream, else none.
pub open spec fn bytes_fed(v: SpecH3, id: u64, data: Seq<u8>) -> Seq<u8> {
    if v.v_req_receiving(id) {
        v.v_req_hist(id).0 + data
    } else {
        data
    }
}

/// What `on_stream_data` does to request stream `id`'s own state and bytes, `w` the bytes it wrote on it.
/// - `w` is none, or the answer the stream's bytes ask h3 itself for, on a new stream or one still received whose
///   response had not been closed off.
/// - A stream received after the call was received before or is new, and h3's copy of its bytes grew by `data`.
/// - A stream whose head arrived has that copy, or the copy it had.
/// - A stream whose response may still begin was not written, and its response might have begun before; one whose body is to follow
///   had its head written before.
pub open spec fn data_kept(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, w: Seq<u8>) -> bool {
    let fed = old.v_req_receiving(id) || !old.v_req_known(id);
    &&& w.len() > 0 ==> fed && own_answer(bytes_fed(old, id, data), w) && (old.v_req_known(id) ==> old.v_req_state(id)->0.send_open)
    &&& !new.v_closed() && new.v_req_known(id) ==> {
        let s = new.v_req_state(id)->0;
        &&& s.receiving ==> fed && new.v_req_hist(id).0 == bytes_fed(old, id, data)
        &&& s.head ==> (fed && new.v_req_hist(id).0 == bytes_fed(old, id, data)) || (old.v_req_known(id)
            && old.v_req_state(id)->0.head && new.v_req_hist(id) == old.v_req_hist(id))
        &&& s.send_open && !s.resp_open ==> w.len() == 0 && (old.v_req_known(id) ==> old.v_req_state(id)->0.send_open
            && !old.v_req_state(id)->0.resp_open)
        &&& s.resp_open ==> old.v_req_known(id) && old.v_req_state(id)->0.resp_open
    }
}

pub proof fn lemma_data_kept(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_writes_new(old, new, outs_view(o1)),
        !old.v_closed(),
        id % 4 == 0,
    ensures
        data_kept(old, new, id, data, writes_on(outs_view(o1), id)),
{
    hide(own_answer);
    hide(req_outs);
    hide(h3_writes_new);
    hide(rfc_req);
    hide(push_all);
    lemma_own_on_stream_data(old, new, id, data, fin, o1);
    super::h3_codes::lemma_added_empty(o1);
    assert(v_req_call(old, new, id, data, fin, outs_view(o1)));
    assert(Seq::<u8>::empty() + data =~= data);
}

} // verus!
