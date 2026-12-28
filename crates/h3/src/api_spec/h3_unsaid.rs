//! A request h3 resets with H3_REQUEST_REJECTED is one h3 wrote nothing on, and after the reset it writes nothing there.
//! Spec and proof only.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use super::h3_codes::{lemma_added_empty, lemma_req_code, own_code};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use super::h3_glue::h3_head_ok;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use super::h3_own::bytes_fed;
#[allow(unused_imports)]
use super::h3_step::*;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use super::h3_wtgt::{fed_e0, fed_ne, lemma_has_head, lemma_heads_add, lemma_stream_heads, n_heads, no_w};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api::h3_has_head;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::message::*;
#[allow(unused_imports)]
use crate::request::{self, Phase, ReqError, SpecReqEvent};

verus! {

/// `x` is h3's reset of request stream `id` with H3_REQUEST_REJECTED.
pub open spec fn out_rejects(x: SpecOutput, id: u64) -> bool {
    x == (SpecOutput::ResetStream { stream_id: id, code: H3_REQUEST_REJECTED })
}

/// `o` resets request stream `id` with H3_REQUEST_REJECTED.
pub open spec fn h3_rejects(o: Seq<SpecOutput>, id: u64) -> bool {
    exists|i: int| 0 <= i < o.len() && out_rejects(#[trigger] o[i], id)
}

/// Outputs with no write put nothing on any stream.
pub proof fn lemma_no_w_none(o: Seq<SpecOutput>, y: u64)
    requires
        no_w(o),
    ensures
        writes_on(o, y) == Seq::<u8>::empty(),
    decreases o.len(),
{
    if o.len() > 0 {
        let d = o.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !((#[trigger] d[i]) is StreamWrite) by {
            assert(d[i] == o[i]);
        }
        lemma_no_w_none(d, y);
        assert(o[o.len() - 1] == o.last());
        assert(writes_on(o, y) =~= Seq::<u8>::empty());
    }
}

/// h3's own answer that rejects: our sending part was open, and nothing is written.
proof fn lemma_answered_rejects(id: u64, status: u16, cx: Ctx, o: Seq<SpecOutput>)
    requires
        answered_outs(id, status, cx, o),
        h3_rejects(o, id),
    ensures
        cx.send_open,
        no_w(o),
{
    let i = choose|i: int| 0 <= i < o.len() && out_rejects(#[trigger] o[i], id);
    if cx.send_open && fits_peer(cx.peer, fields_size(resp_fields(empty_response(status)))) {
        if i == 0 {
            assert(o.take(1)[0] == o[0]);
        } else {
            assert(o.skip(1)[i - 1] == o[i]);
        }
    }
}

/// The outputs after one that neither writes nor resets.
proof fn lemma_tail_rejects(o: Seq<SpecOutput>, id: u64)
    requires
        o.len() > 0,
        !(o[0] is ResetStream),
        !(o[0] is StreamWrite),
    ensures
        h3_rejects(o, id) ==> h3_rejects(o.skip(1), id),
        no_w(o.skip(1)) ==> no_w(o),
{
    let t = o.skip(1);
    if h3_rejects(o, id) {
        let i = choose|i: int| 0 <= i < o.len() && out_rejects(#[trigger] o[i], id);
        assert(t[i - 1] == o[i]);
    }
    if no_w(t) {
        assert forall|i: int| 0 <= i < o.len() implies !((#[trigger] o[i]) is StreamWrite) by {
            if i > 0 {
                assert(t[i - 1] == o[i]);
            }
        }
    }
}

/// A call's outputs that reject the stream: a head h3 answers itself, or one too large, came in while our sending part was open.
proof fn lemma_req_rejects(id: u64, evs: Seq<SpecReqEvent>, tr: Seq<(Seq<u8>, Seq<u8>)>, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        req_outs(id, evs, tr, err, cx, o),
        err matches Some(e) ==> own_code(e),
        h3_rejects(o, id),
    ensures
        cx.send_open,
        no_w(o),
        (h3_has_head(evs) && !no_internal(evs)) || err == Some(ReqError::HeadTooLarge),
    decreases evs.len(),
{
    hide(answered_outs);
    if evs.len() == 0 {
        if err == Some(ReqError::HeadTooLarge) {
            lemma_answered_rejects(id, 431, cx, o);
        } else {
            let i = choose|i: int| 0 <= i < o.len() && out_rejects(#[trigger] o[i], id);
            assert(false);
        }
    } else {
        let t = evs.skip(1);
        match evs[0] {
            SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => {
                lemma_answered_rejects(id, 501, cx, o);
                assert(internal_head(evs[0]));
                return;
            },
            SpecReqEvent::Head(SpecRequestHead::Request(r)) => {
                if !http_scheme(r.scheme) {
                    lemma_answered_rejects(id, 421, cx, o);
                    assert(internal_head(evs[0]));
                    return;
                }
                lemma_tail_rejects(o, id);
                lemma_req_rejects(id, t, tr, err, cx, o.skip(1));
            },
            SpecReqEvent::BodyBytes(_) => {
                lemma_tail_rejects(o, id);
                lemma_req_rejects(id, t, tr, err, cx, o.skip(1));
            },
            SpecReqEvent::Trailers(x) => lemma_req_rejects(id, t, x, err, cx, o),
            SpecReqEvent::End => {
                lemma_tail_rejects(o, id);
                lemma_req_rejects(id, t, Seq::empty(), err, cx, o.skip(1));
            },
        }
        if err != Some(ReqError::HeadTooLarge) {
            let a = choose|a: int| 0 <= a < t.len() && (#[trigger] t[a]) is Head;
            assert(evs[a + 1] == t[a]);
            let c = choose|c: int| 0 <= c < t.len() && internal_head(#[trigger] t[c]);
            assert(evs[c + 1] == t[c]);
        }
    }
}

/// A stream that delivered no byte has no head, and none too large.
proof fn lemma_no_bytes(b: Seq<u8>, fin: bool)
    requires
        b.len() == 0,
    ensures
        n_heads(request::rfc_request_stream(b, fin).0) == 0,
        request::rfc_request_stream(b, fin).1 != Some(ReqError::HeadTooLarge),
{
    crate::frame::lemma_frame_header_bounds(b);
    reveal_with_fuel(n_heads, 2);
    assert(crate::frame::rfc_frame_header(b) is None);
}

/// Request stream `id`, as it stood when a call rejected it: past a GOAWAY of ours, and new; or being fed, with no response begun on it,
/// and with bytes.
pub open spec fn unsaid_at(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>) -> bool {
    ||| !old.v_req_known(id) && v_rejected_id(old, id)
    ||| {
        &&& old.v_req_known(id) ==> old.v_req_receiving(id) && old.v_req_state(id)->0.send_open && !old.v_req_state(id)->0.resp_open
        &&& bytes_fed(old, id, data).len() > 0
    }
}

/// `lemma_req_rejects`, the error that of the stream's bytes `b`.
proof fn lemma_bytes_reject(id: u64, b: Seq<u8>, evs: Seq<SpecReqEvent>, tr: Seq<(Seq<u8>, Seq<u8>)>, fin: bool, cx: Ctx, o: Seq<SpecOutput>)
    requires
        req_outs(id, evs, tr, req_err(b, fin), cx, o),
        h3_rejects(o, id),
    ensures
        cx.send_open,
        no_w(o),
        (h3_has_head(evs) && !no_internal(evs)) || req_err(b, fin) == Some(ReqError::HeadTooLarge),
{
    hide(req_outs);
    lemma_req_code(b, Phase::AwaitHeaders, Seq::empty(), fin);
    assert(req_err(b, fin) matches Some(e) ==> own_code(e)) by {
        reveal(request::rfc_request_stream);
    }
    lemma_req_rejects(id, evs, tr, req_err(b, fin), cx, o);
}

/// A head, or a header section too large, among a stream's events needs bytes, and comes first.
proof fn lemma_head_first(e0: Seq<SpecReqEvent>, ne: Seq<SpecReqEvent>, b: Seq<u8>, fin: bool)
    requires
        request::concat_bodies(e0 + ne) == request::rfc_request_stream(b, fin).0,
        h3_has_head(ne) || request::rfc_request_stream(b, fin).1 == Some(ReqError::HeadTooLarge),
    ensures
        b.len() > 0,
        !h3_has_head(e0),
{
    lemma_heads_add(e0, ne);
    lemma_stream_heads(e0 + ne, b, fin);
    lemma_has_head(e0);
    lemma_has_head(ne);
    if b.len() == 0 {
        lemma_no_bytes(b, fin);
        super::h3_wtgt::lemma_concat_heads(e0 + ne);
    }
}

/// The fed arm of `lemma_rejects_data`, `v_req_fed`'s clauses passed one by one.
proof fn lemma_rejects_fed(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, t0: Seq<(Seq<u8>, Seq<u8>)>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        !old.v_closed(),
        h3_head_ok(old),
        old.v_req_known(id) ==> old.v_req_receiving(id),
        new.v_req_hist(id).0 == bytes_fed(old, id, data),
        new.v_req_hist(id).1.len() >= fed_e0(old, id).len(),
        new.v_req_hist(id).1.take(fed_e0(old, id).len() as int) == fed_e0(old, id),
        request::concat_bodies(new.v_req_hist(id).1) == request::rfc_request_stream(new.v_req_hist(id).0, fin).0,
        req_outs(id, fed_ne(old, new, id), t0, req_err(new.v_req_hist(id).0, fin), cx, o),
        cx.send_open == v_state_before(old, id).send_open,
        h3_rejects(o, id),
    ensures
        no_w(o),
        unsaid_at(old, new, id, data),
        !(req_err(new.v_req_hist(id).0, fin) is None && no_internal(fed_ne(old, new, id))),
{
    hide(req_outs);
    hide(request::rfc_request_stream);
    hide(request::concat_bodies);
    hide(no_internal);
    hide(h3_rejects);
    let h = new.v_req_hist(id);
    let e0 = fed_e0(old, id);
    let ne = fed_ne(old, new, id);
    lemma_bytes_reject(id, h.0, ne, t0, fin, cx, o);
    assert(h.1 =~= e0 + ne);
    lemma_head_first(e0, ne, h.0, fin);
    if old.v_req_known(id) && old.v_req_state(id)->0.resp_open {
        assert(super::h3_glue::h3_head_one(old, id));
    }
}

/// `on_stream_data` that rejects request stream `id`: nothing is written on it, nothing was (`unsaid_at`), and our sending part of it is
/// closed.
pub proof fn lemma_rejects_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        !old.v_closed(),
        id % 4 == 0,
        h3_head_ok(old),
        h3_rejects(outs_view(o1), id),
    ensures
        writes_on(outs_view(o1), id).len() == 0,
        unsaid_at(old, new, id, data),
        !new.v_closed() && new.v_req_known(id) ==> !new.v_req_state(id)->0.send_open,
{
    let o = outs_view(o1);
    lemma_added_empty(o1);
    assert(v_req_call(old, new, id, data, fin, o));
    if !old.v_req_known(id) && v_rejected_id(old, id) {
        let s = stop_outs(id, H3_REQUEST_REJECTED, fin);
        assert forall|i: int| 0 <= i < o.len() implies !((#[trigger] o[i]) is StreamWrite) by {
            if i > 0 {
                assert(o[i] == s[i - 1]);
            }
        }
    } else if old.v_req_known(id) && !old.v_req_receiving(id) {
        assert(false);
    } else {
        assert(v_req_fed(old, new, id, data, fin, o));
        let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
        let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: v_state_before(old, id).send_open };
        assert(Seq::<u8>::empty() + data =~= data);
        lemma_rejects_fed(old, new, id, data, fin, t0, cx, o);
    }
    lemma_no_w_none(o, id);
}

/// `on_stream_data` on a stream of any other type rejects nothing.
pub proof fn lemma_rejects_none(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        old.v_closed() || id % 4 != 0,
    ensures
        !h3_rejects(outs_view(o1), id),
{
    lemma_added_empty(o1);
}

} // verus!
