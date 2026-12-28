//! A request h3 rejects itself (RFC 9114 §4.1.1), no GOAWAY having excluded it: no response had begun on its stream, the call writes
//! nothing there, and our sending part is closed after it. Proof only.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use super::h3_glue::{h3_head_ok, h3_head_one};
#[allow(unused_imports)]
use super::h3_step::*;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use super::h3_wtgt::{lemma_concat_heads, lemma_has_head, lemma_heads_add, lemma_stream_heads, n_heads};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api::h3_has_head;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::request::*;

verus! {

/// The outputs `o` reset stream `id` with H3_REQUEST_REJECTED.
pub open spec fn h3_rejects(o: Seq<SpecOutput>, id: u64) -> bool {
    exists|i: int| 0 <= i < o.len() && #[trigger] o[i] == (SpecOutput::ResetStream { stream_id: id, code: H3_REQUEST_REJECTED })
}

/// Outputs with no write put nothing on a stream.
proof fn lemma_no_write(o: Seq<SpecOutput>, id: u64)
    requires
        forall|i: int| 0 <= i < o.len() ==> !(#[trigger] o[i] is StreamWrite),
    ensures
        writes_on(o, id) == Seq::<u8>::empty(),
    decreases o.len(),
{
    if o.len() > 0 {
        let d = o.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is StreamWrite) by {
            assert(d[i] == o[i]);
        }
        lemma_no_write(d, id);
        assert(!(o[o.len() - 1] is StreamWrite));
        assert(writes_on(o, id) =~= Seq::<u8>::empty());
    }
}

/// An answer that rejects writes nothing, and our sending part was open.
proof fn lemma_answered_rejects(id: u64, status: u16, cx: Ctx, o: Seq<SpecOutput>)
    requires
        answered_outs(id, status, cx, o),
        h3_rejects(o, id),
    ensures
        cx.send_open,
        forall|i: int| 0 <= i < o.len() ==> !(#[trigger] o[i] is StreamWrite),
{
    let k = choose|i: int| 0 <= i < o.len() && #[trigger] o[i] == (SpecOutput::ResetStream { stream_id: id, code: H3_REQUEST_REJECTED });
    if cx.send_open {
        if fits_peer(cx.peer, fields_size(resp_fields(empty_response(status)))) {
            reveal(one_response);
            if k == 0 {
                assert(o.take(1)[0] == o[0]);
            } else {
                assert(o.skip(1)[k - 1] == o[k]);
            }
            assert(false);
        }
        let s = stop_outs(id, H3_REQUEST_REJECTED, cx.fin);
        assert forall|i: int| 0 <= i < o.len() implies !(#[trigger] o[i] is StreamWrite) by {
            if i > 0 {
                assert(o[i] == s[i - 1]);
            }
        }
    }
}

/// A call's outputs that reject the request answer a head h3 does not hand out or a header section too large, with no write.
proof fn lemma_outs_rejects(id: u64, evs: Seq<SpecReqEvent>, tr: Seq<(Seq<u8>, Seq<u8>)>, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        req_outs(id, evs, tr, err, cx, o),
        h3_rejects(o, id),
        err != Some(ReqError::Stream(H3_REQUEST_REJECTED)),
    ensures
        cx.send_open,
        h3_has_head(evs) || err == Some(ReqError::HeadTooLarge),
        !no_internal(evs) || err is Some,
        forall|i: int| 0 <= i < o.len() ==> !(#[trigger] o[i] is StreamWrite),
    decreases evs.len(),
{
    hide(answered_outs);
    let k = choose|i: int| 0 <= i < o.len() && #[trigger] o[i] == (SpecOutput::ResetStream { stream_id: id, code: H3_REQUEST_REJECTED });
    if evs.len() == 0 {
        if err == Some(ReqError::HeadTooLarge) {
            lemma_answered_rejects(id, 431, cx, o);
        } else if let Some(ReqError::Stream(c)) = err {
            let a = if cx.send_open { seq![SpecOutput::ResetStream { stream_id: id, code: c }] } else { Seq::empty() };
            let s = stop_outs(id, c, cx.fin);
            assert(o == a + s);
            assert(o[k] == if k < a.len() { a[k] } else { s[k - a.len()] });
        }
    } else if evs[0] is Head && internal_head(evs[0]) {
        lemma_answered_rejects(id, if evs[0]->Head_0 is Connect { 501 } else { 421 }, cx, o);
    } else {
        let t = evs.skip(1);
        if evs[0] is Trailers {
            lemma_outs_rejects(id, t, evs[0]->Trailers_0, err, cx, o);
        } else {
            let tr1 = if evs[0] is End { Seq::<(Seq<u8>, Seq<u8>)>::empty() } else { tr };
            assert(k > 0);
            assert(o.skip(1)[k - 1] == o[k]);
            lemma_outs_rejects(id, t, tr1, err, cx, o.skip(1));
            assert forall|i: int| 0 <= i < o.len() implies !(#[trigger] o[i] is StreamWrite) by {
                if i > 0 {
                    assert(o[i] == o.skip(1)[i - 1]);
                }
            }
        }
        if h3_has_head(t) {
            let j = choose|j: int| 0 <= j < t.len() && (#[trigger] t[j]) is Head;
            assert(evs[j + 1] == t[j]);
        }
        if !no_internal(t) {
            let j = choose|j: int| 0 <= j < t.len() && internal_head(#[trigger] t[j]);
            assert(evs[j + 1] == t[j]);
        }
    }
}

/// `lemma_rejected_data` of a stream h3 fed.
#[verifier::spinoff_prover]
proof fn lemma_rejected_fed(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        v_req_fed(old, new, id, data, fin, o),
        old.v_req_receiving(id) ==> h3_head_one(old, id),
        h3_rejects(o, id),
    ensures
        v_state_before(old, id).send_open && !v_state_before(old, id).resp_open,
        forall|i: int| 0 <= i < o.len() ==> !(#[trigger] o[i] is StreamWrite),
        !new.v_closed() && new.v_req_known(id) ==> !new.v_req_state(id)->0.send_open,
        new.v_req_hist(id).0.len() > 0,
{
    hide(rfc_req);
    hide(req_outs);
    hide(push_all);
    let h = new.v_req_hist(id);
    let e0 = if old.v_req_receiving(id) { old.v_req_hist(id).1 } else { Seq::<SpecReqEvent>::empty() };
    let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
    let s0 = v_state_before(old, id);
    let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: s0.send_open };
    let ne = h.1.skip(e0.len() as int);
    let err = req_err(h.0, fin);
    super::h3_codes::lemma_req_code(h.0, Phase::AwaitHeaders, Seq::empty(), fin);
    lemma_outs_rejects(id, ne, t0, err, cx, o);
    assert(h.1 =~= e0 + ne);
    lemma_heads_add(e0, ne);
    lemma_has_head(e0);
    lemma_has_head(ne);
    lemma_stream_heads(h.1, h.0, fin);
    if h.0.len() == 0 {
        lemma_concat_heads(h.1);
        lemma_empty_none(h.0, fin);
    }
}

/// No bytes: no head, and none too large.
proof fn lemma_empty_none(b: Seq<u8>, fin: bool)
    requires
        b.len() == 0,
    ensures
        n_heads(rfc_request_stream(b, fin).0) == 0,
        rfc_request_stream(b, fin).1 != Some(ReqError::HeadTooLarge),
{
    lemma_frame_header_bounds(b);
    assert(rfc_frame_header(b) is None);
    let r = rfc_request_stream(b, fin);
    assert(r.0 =~= Seq::<SpecReqEvent>::empty());
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
//# that were partially or fully processed.
/// `on_stream_data` rejects a request no GOAWAY excluded only while no response had begun on its stream; it writes nothing there and
/// closes our sending part.
pub proof fn lemma_rejected_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_head_ok(old),
        !old.v_closed(),
        id % 4 == 0,
        h3_rejects(outs_view(o1), id),
        !v_rejected_id(old, id),
    ensures
        old.v_req_known(id) ==> old.v_req_receiving(id) && old.v_req_state(id)->0.send_open && !old.v_req_state(id)->0.resp_open,
        writes_on(outs_view(o1), id) == Seq::<u8>::empty(),
        !new.v_closed() && new.v_req_known(id) ==> !new.v_req_state(id)->0.send_open,
        (if old.v_req_receiving(id) { old.v_req_hist(id).0 + data } else { data }).len() > 0,
{
    hide(v_req_fed);
    let o = outs_view(o1);
    super::h3_codes::lemma_added_empty(o1);
    assert(v_req_call(old, new, id, data, fin, o));
    if old.v_req_known(id) && !old.v_req_receiving(id) {
        assert(o.len() == 0);
        assert(false);
    }
    lemma_rejected_fed(old, new, id, data, fin, o);
    lemma_no_write(o, id);
    assert(new.v_req_hist(id).0 =~= if old.v_req_receiving(id) { old.v_req_hist(id).0 + data } else { data }) by {
        reveal(v_req_fed);
    }
}

/// `on_stream_data` opens no sending part that was closed.
pub proof fn lemma_shut_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        !old.v_closed(),
        id % 4 == 0,
        old.v_req_known(id),
        !old.v_req_state(id)->0.send_open,
    ensures
        !new.v_closed() && new.v_req_known(id) ==> !new.v_req_state(id)->0.send_open,
{
    super::h3_codes::lemma_added_empty(o1);
    assert(v_req_call(old, new, id, data, fin, outs_view(o1)));
}

/// Rejects: the bytes of a request with a response begun give no such call.
pub proof fn lemma_rejected_data_rejects(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_head_ok(old),
        !old.v_closed(),
        id % 4 == 0,
        h3_rejects(outs_view(o1), id),
        !v_rejected_id(old, id),
        old.v_req_known(id) && old.v_req_state(id)->0.resp_open,
    ensures
        !h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
{
    if h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1) {
        lemma_rejected_data(old, new, id, data, fin, o1);
    }
}

} // verus!
