//! The requests `H3Api::on_stream_data` hands out are the ones the streams' bytes carry (`rfc_request_head`), and a
//! stream's request does not change while h3 tracks it.
use vstd::prelude::*;

#[allow(unused_imports)]
use super::h3_step::*;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::message::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::req_head::{lemma_request_head_fin, lemma_request_head_stays, rfc_request_head};
#[allow(unused_imports)]
use crate::request::{self, *};

verus! {

/// Every request among the outputs `o` is the one its stream's bytes carry.
pub open spec fn h3_heads_ok(v: SpecH3, o: Seq<SpecOutput>) -> bool {
    forall|j: int|
        0 <= j < o.len() && (#[trigger] o[j]) is Request ==> rfc_request_head(
            v.v_req_hist(o[j]->Request_stream_id).0,
        ) == Some(o[j]->Request_head)
}

/// While h3 tracks stream `id`, the request its bytes carry stays the one it is.
pub open spec fn h3_head_kept(old: SpecH3, new: SpecH3, id: u64) -> bool {
    !old.v_closed() && !new.v_closed() && old.v_req_known(id) && new.v_req_known(id) && rfc_request_head(
        old.v_req_hist(id).0,
    ) is Some ==> rfc_request_head(new.v_req_hist(id).0) == rfc_request_head(old.v_req_hist(id).0)
}

/// Only the first event may be a head.
pub open spec fn heads_first(s: Seq<SpecReqEvent>) -> bool {
    forall|i: int| 0 < i < s.len() ==> !((#[trigger] s[i]) is Head)
}

/// A request stream has one header section, first.
pub(super) proof fn lemma_heads_first(b: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, fin: bool)
    requires
        heads_first(acc),
        (ph is AwaitHeaders) == (acc.len() == 0),
    ensures
        heads_first(rfc_req(b, ph, acc, fin).0),
    decreases b.len(),
{
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        let p = b.skip(h as int);
        if rfc_req_header_error(ph, ty, len) is Some {
        } else if ty == FRAME_DATA {
            if !data_over(ph, min_len(len, p)) && p.len() >= len {
                lemma_heads_first(p.skip(len as int), sub_cl(ph, len), add_body(acc, p.take(len as int)), fin);
            }
        } else if p.len() < len {
        } else if ty == FRAME_HEADERS {
            if let Ok((ev, ph2)) = rfc_headers(ph, p.take(len as int)) {
                lemma_heads_first(p.skip(len as int), ph2, acc.push(ev), fin);
            }
        } else {
            lemma_heads_first(p.skip(len as int), ph, acc, fin);
        }
    }
}

/// Concatenating content keeps every head.
pub proof fn lemma_head_in(s: Seq<SpecReqEvent>, k: int) -> (m: int)
    requires
        0 <= k < s.len(),
        s[k] is Head,
    ensures
        0 <= m < concat_bodies(s).len(),
        concat_bodies(s)[m] == s[k],
    decreases s.len(),
{
    let p = push_all(Seq::empty(), s.drop_last());
    if k == s.len() - 1 {
        p.len() as int
    } else {
        lemma_head_in(s.drop_last(), k)
    }
}

/// What h3 answers itself hands out no request.
proof fn lemma_answered_no_req(id: u64, status: u16, cx: Ctx, o: Seq<SpecOutput>, j: int)
    requires
        answered_outs(id, status, cx, o),
        0 <= j < o.len(),
    ensures
        !(o[j] is Request),
{
    if j == 0 {
        assert(o.take(1).len() >= 1 ==> o.take(1)[0] == o[0]);
    } else {
        assert(o.skip(1)[j - 1] == o[j]);
    }
}

/// Nor does an error.
proof fn lemma_err_no_req(id: u64, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>, j: int)
    requires
        err_outs(id, err, cx, o),
        0 <= j < o.len(),
    ensures
        !(o[j] is Request),
{
    if err == Some(ReqError::HeadTooLarge) {
        lemma_answered_no_req(id, 431, cx, o, j);
    }
}

/// A request among a call's outputs is on the call's stream, and one of the machine's new events.
proof fn lemma_req_out(
    id: u64,
    evs: Seq<SpecReqEvent>,
    tr: Seq<(Seq<u8>, Seq<u8>)>,
    err: Option<ReqError>,
    cx: Ctx,
    o: Seq<SpecOutput>,
    j: int,
) -> (k: int)
    requires
        req_outs(id, evs, tr, err, cx, o),
        0 <= j < o.len(),
        o[j] is Request,
    ensures
        o[j]->Request_stream_id == id,
        0 <= k < evs.len(),
        evs[k] == SpecReqEvent::Head(SpecRequestHead::Request(o[j]->Request_head)),
        http_scheme((o[j]->Request_head).scheme),
    decreases evs.len(),
{
    hide(answered_outs);
    hide(err_outs);
    if evs.len() == 0 {
        lemma_err_no_req(id, err, cx, o, j);
        0
    } else {
        match evs[0] {
            SpecReqEvent::Head(SpecRequestHead::Request(r)) if http_scheme(r.scheme) => if j == 0 {
                0
            } else {
                1 + lemma_req_out(id, evs.skip(1), tr, err, cx, o.skip(1), j - 1)
            },
            SpecReqEvent::Head(h) => {
                lemma_answered_no_req(id, if h is Connect { 501 } else { 421 }, cx, o, j);
                0
            },
            SpecReqEvent::BodyBytes(_) => 1 + lemma_req_out(id, evs.skip(1), tr, err, cx, o.skip(1), j - 1),
            SpecReqEvent::Trailers(t) => 1 + lemma_req_out(id, evs.skip(1), t, err, cx, o, j),
            SpecReqEvent::End => 1 + lemma_req_out(id, evs.skip(1), Seq::empty(), err, cx, o.skip(1), j - 1),
        }
    }
}

/// A call that feeds the stream's machine: its requests are the one its bytes, continued by `data`, carry.
pub(super) proof fn lemma_heads_fed(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        v_req_fed(old, new, id, data, fin, o),
    ensures
        h3_heads_ok(new, o),
        forall|j: int| 0 <= j < o.len() && (#[trigger] o[j]) is Request ==> o[j]->Request_stream_id == id,
        old.v_req_receiving(id) ==> h3_head_kept(old, new, id),
{
    hide(rfc_req);
    hide(req_outs);
    hide(push_all);
    hide(heads_first);
    let h = new.v_req_hist(id);
    let e0 = if old.v_req_receiving(id) { old.v_req_hist(id).1 } else { Seq::<SpecReqEvent>::empty() };
    let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
    let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: v_state_before(old, id).send_open };
    let ne = h.1.skip(e0.len() as int);
    if old.v_req_receiving(id) {
        lemma_request_head_stays(old.v_req_hist(id).0, data);
    }
    lemma_request_head_fin(h.0, fin);
    assert forall|j: int| 0 <= j < o.len() && (#[trigger] o[j]) is Request implies o[j]->Request_stream_id == id && rfc_request_head(
        new.v_req_hist(o[j]->Request_stream_id).0,
    ) == Some(o[j]->Request_head) by {
        let k = lemma_req_out(id, ne, t0, req_err(h.0, fin), cx, o, j);
        assert(h.1[e0.len() + k] == ne[k]);
        let m = lemma_head_in(h.1, e0.len() + k);
        lemma_one_head(h.0, fin, m);
    }
}

/// A head among a request stream's events is the first.
pub proof fn lemma_one_head(b: Seq<u8>, fin: bool, m: int)
    requires
        0 <= m < rfc_request_stream(b, fin).0.len(),
        rfc_request_stream(b, fin).0[m] is Head,
    ensures
        m == 0,
{
    hide(rfc_req);
    lemma_heads_first(b, Phase::AwaitHeaders, Seq::empty(), fin);
}

pub proof fn lemma_heads_on_stream_data(
    old: SpecH3,
    new: SpecH3,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<Output>,
)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        // A stream h3 does not track is not received.
        id % 4 != 0 ==> !old.v_req_known(id),
    ensures
        h3_heads_ok(new, outs_view(o1)),
        h3_head_kept(old, new, id),
{
    hide(v_req_fed);
    let o = outs_view(o1);
    super::h3_codes::lemma_added_empty(o1);
    if !old.v_closed() && id % 4 == 0 {
        assert(v_req_call(old, new, id, data, fin, o));
        if old.v_req_receiving(id) || (!old.v_req_known(id) && !v_rejected_id(old, id)) {
            lemma_heads_fed(old, new, id, data, fin, o);
        }
    }
}

/// A reset hands out no request, and h3 stops tracking the stream.
pub proof fn lemma_heads_on_stream_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, unread: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_reset(old, new, id, code, unread, Seq::empty(), o1),
        !old.v_closed(),
    ensures
        h3_heads_ok(new, outs_view(o1)),
{
    super::h3_codes::lemma_added_empty(o1);
}

/// A STOP_SENDING hands out no request.
pub proof fn lemma_heads_on_stop_sending(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stop_sending(old, new, id, code, Seq::empty(), o1),
        !old.v_closed(),
    ensures
        h3_heads_ok(new, outs_view(o1)),
{
    super::h3_codes::lemma_added_empty(o1);
}

} // verus!
