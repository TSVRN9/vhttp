//! Ruling H34F-R16 over the step relations: the StreamWrites a peer-event call or `start` emits name only streams that
//! were not `h3_quiet` (the stream the call was fed, when h3 answers its request itself, or our control stream's one
//! preamble), at most one per call, and leave every such stream quiet (`h3_writes_new`, api.rs). A request stream has
//! one head (RFC 9114 §4.1, `lemma_rfc_req_heads`), so a stream whose head arrived is never answered by h3
//! (a 431 is for a header section that made no head). The glue's
//! lemmas at the end (`lemma_open_kept_*`) are over `SpecH3` alone. Spec and proof only.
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
use crate::api::{h3_fed_kept, h3_has_head, h3_inv, h3_kept, h3_quiet, h3_writes_new, h3_writes_only, h3_written};
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::message::*;
#[allow(unused_imports)]
use crate::request::{self, Phase, ReqError, SpecReqEvent};
#[allow(unused_imports)]
use crate::uni;
#[allow(unused_imports)]
use wire::varint::*;

verus! {

// =============================================================================
// One head per request stream (RFC 9114 §4.1)
// =============================================================================

/// The number of head events in `s`.
pub open spec fn n_heads(s: Seq<SpecReqEvent>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        n_heads(s.drop_last()) + if s.last() is Head {
            1nat
        } else {
            0nat
        }
    }
}

proof fn lemma_heads_push(s: Seq<SpecReqEvent>, e: SpecReqEvent)
    ensures
        n_heads(s.push(e)) == n_heads(s) + if e is Head {
            1nat
        } else {
            0nat
        },
{
    assert(s.push(e).drop_last() =~= s);
}

pub proof fn lemma_heads_add(a: Seq<SpecReqEvent>, b: Seq<SpecReqEvent>)
    ensures
        n_heads(a + b) == n_heads(a) + n_heads(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_heads_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

pub proof fn lemma_has_head(s: Seq<SpecReqEvent>)
    ensures
        h3_has_head(s) <==> n_heads(s) > 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_has_head(s.drop_last());
        if h3_has_head(s) && !(s.last() is Head) {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]) is Head;
            assert(s.drop_last()[i] == s[i]);
        }
        if h3_has_head(s.drop_last()) {
            let i = choose|i: int| 0 <= i < s.drop_last().len() && (#[trigger] s.drop_last()[i]) is Head;
            assert(s[i] == s.drop_last()[i]);
        }
        if s.last() is Head {
            assert(s[s.len() - 1] is Head);
        }
    }
}

proof fn lemma_add_body_heads(acc: Seq<SpecReqEvent>, x: Seq<u8>)
    ensures
        n_heads(request::add_body(acc, x)) == n_heads(acc),
{
    if x.len() == 0 {
    } else if acc.len() > 0 && acc.last() is BodyBytes {
        let d = acc.drop_last();
        lemma_heads_push(d, SpecReqEvent::BodyBytes(acc.last()->BodyBytes_0 + x));
    } else {
        lemma_heads_push(acc, SpecReqEvent::BodyBytes(x));
    }
}

proof fn lemma_push_all_heads(acc: Seq<SpecReqEvent>, s: Seq<SpecReqEvent>)
    ensures
        n_heads(request::push_all(acc, s)) == n_heads(acc) + n_heads(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_push_all_heads(acc, s.drop_last());
        let p = request::push_all(acc, s.drop_last());
        match s.last() {
            SpecReqEvent::BodyBytes(x) => lemma_add_body_heads(p, x),
            e => lemma_heads_push(p, e),
        }
    }
}

/// Concatenating body chunks keeps the heads.
pub proof fn lemma_concat_heads(s: Seq<SpecReqEvent>)
    ensures
        n_heads(request::concat_bodies(s)) == n_heads(s),
{
    lemma_push_all_heads(Seq::empty(), s);
}

/// The request grammar adds at most one head, and only while awaiting it; and a header section is too large only when
/// none came before it.
pub proof fn lemma_rfc_req_heads(b: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, fin: bool)
    ensures
        n_heads(request::rfc_req(b, ph, acc, fin).0) <= n_heads(acc) + if ph is AwaitHeaders {
            1nat
        } else {
            0nat
        },
        request::rfc_req(b, ph, acc, fin).1 == Some(ReqError::HeadTooLarge) ==> n_heads(
            request::rfc_req(b, ph, acc, fin).0,
        ) == n_heads(acc) && ph is AwaitHeaders,
    decreases b.len(),
{
    lemma_frame_header_bounds(b);
    match rfc_frame_header(b) {
        None => {
            if fin && b.len() == 0 {
                if !(ph is AwaitHeaders) && !(request::cl_of(ph) is Some && request::cl_of(ph)->0 != 0) {
                    lemma_heads_push(acc, SpecReqEvent::End);
                }
            }
        },
        Some((h, ty, len)) => {
            let p = b.skip(h as int);
            if request::rfc_req_header_error(ph, ty, len) is Some {
            } else if ty == FRAME_DATA {
                if request::data_over(ph, request::min_len(len, p)) {
                    lemma_add_body_heads(acc, p.take(request::cl_of(ph)->0 as int));
                } else if p.len() < len {
                    lemma_add_body_heads(acc, p);
                } else {
                    lemma_add_body_heads(acc, p.take(len as int));
                    lemma_rfc_req_heads(p.skip(len as int), request::sub_cl(ph, len), request::add_body(acc, p.take(len as int)), fin);
                }
            } else if p.len() < len {
            } else if ty == FRAME_HEADERS {
                match request::rfc_headers(ph, p.take(len as int)) {
                    Err(e) => {},
                    Ok((ev, ph2)) => {
                        lemma_heads_push(acc, ev);
                        lemma_rfc_req_heads(p.skip(len as int), ph2, acc.push(ev), fin);
                    },
                }
            } else {
                lemma_rfc_req_heads(p.skip(len as int), ph, acc, fin);
            }
        },
    }
}

/// A request stream's events hold at most one head, and none when its header section is too large.
pub proof fn lemma_stream_heads(ev: Seq<SpecReqEvent>, bytes: Seq<u8>, fin: bool)
    requires
        request::concat_bodies(ev) == request::rfc_request_stream(bytes, fin).0,
    ensures
        n_heads(ev) <= 1,
        request::rfc_request_stream(bytes, fin).1 == Some(ReqError::HeadTooLarge) ==> n_heads(ev) == 0,
{
    lemma_concat_heads(ev);
    lemma_rfc_req_heads(bytes, Phase::AwaitHeaders, Seq::empty(), fin);
}

// =============================================================================
// The writes of one call
// =============================================================================

/// No output of `o` is a StreamWrite.
pub open spec fn no_w(o: Seq<SpecOutput>) -> bool {
    forall|i: int| 0 <= i < o.len() ==> !((#[trigger] o[i]) is StreamWrite)
}

/// The writes of a request call's outputs: on `id` only, at most one, and only for an internal head among `evs` or a
/// header section too large.
pub open spec fn req_w(id: u64, evs: Seq<SpecReqEvent>, err: Option<ReqError>, o: Seq<SpecOutput>) -> bool {
    &&& forall|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite ==> o[i]->StreamWrite_stream_id == id
    &&& forall|i: int, j: int|
        0 <= i < o.len() && 0 <= j < o.len() && (#[trigger] o[i]) is StreamWrite && (#[trigger] o[j]) is StreamWrite
            ==> i == j
    &&& !no_w(o) ==> (h3_has_head(evs) && !no_internal(evs)) || err == Some(ReqError::HeadTooLarge)
}

proof fn lemma_stop_no_w(id: u64, code: u64, fin: bool)
    ensures
        no_w(stop_outs(id, code, fin)),
{
}

proof fn lemma_rejected_no_w(id: u64, fin: bool)
    ensures
        no_w(rejected_outs(id, fin)),
{
    let s = stop_outs(id, H3_REQUEST_REJECTED, fin);
    let o = rejected_outs(id, fin);
    assert forall|i: int| 0 <= i < o.len() implies !((#[trigger] o[i]) is StreamWrite) by {
        if i > 0 {
            assert(o[i] == s[i - 1]);
        }
    }
}

proof fn lemma_err_w(id: u64, evs: Seq<SpecReqEvent>, e: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        err_outs(id, e, cx, o),
    ensures
        req_w(id, evs, e, o),
{
    if e == Some(ReqError::HeadTooLarge) {
        lemma_answered_w(id, 431, cx, evs, e, o);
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

/// A request h3 answers itself (its head `evs[0]` internal, or too large): the one write, on `id`.
proof fn lemma_answered_w(id: u64, status: u16, cx: Ctx, evs: Seq<SpecReqEvent>, err: Option<ReqError>, o: Seq<SpecOutput>)
    requires
        answered_outs(id, status, cx, o),
        err == Some(ReqError::HeadTooLarge) || (evs.len() > 0 && evs[0] is Head && internal_head(evs[0])),
    ensures
        req_w(id, evs, err, o),
{
    lemma_stop_no_w(id, H3_NO_ERROR, cx.fin);
    lemma_rejected_no_w(id, cx.fin);
    if err != Some(ReqError::HeadTooLarge) {
        assert(evs[0] is Head);
        assert(h3_has_head(evs) && !no_internal(evs));
    }
    if cx.send_open && fits_peer(cx.peer, fields_size(resp_fields(empty_response(status)))) {
        let stop = stop_outs(id, H3_NO_ERROR, cx.fin);
        assert forall|i: int| 0 <= i < o.len() && i > 0 implies !((#[trigger] o[i]) is StreamWrite) by {
            assert(o[i] == o.skip(1)[i - 1]);
            assert(o.skip(1)[i - 1] == stop[i - 1]);
        }
        assert(o[0] == o.take(1)[0]);
    }
}

/// A non-write followed by outputs whose writes meet `req_w` for the rest of the events.
proof fn lemma_tail_w(id: u64, evs: Seq<SpecReqEvent>, err: Option<ReqError>, o: Seq<SpecOutput>)
    requires
        o.len() > 0,
        !(o[0] is StreamWrite),
        evs.len() > 0,
        req_w(id, evs.skip(1), err, o.skip(1)),
    ensures
        req_w(id, evs, err, o),
{
    let t = o.skip(1);
    assert forall|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite implies o[i]->StreamWrite_stream_id
        == id by {
        assert(i > 0);
        assert(o[i] == t[i - 1]);
    }
    assert forall|i: int, j: int|
        0 <= i < o.len() && 0 <= j < o.len() && (#[trigger] o[i]) is StreamWrite && (#[trigger] o[j]) is StreamWrite
            implies i == j by {
        assert(o[i] == t[i - 1]);
        assert(o[j] == t[j - 1]);
        assert(t[i - 1] is StreamWrite && t[j - 1] is StreamWrite);
    }
    if !no_w(o) && err != Some(ReqError::HeadTooLarge) {
        let k = choose|k: int| 0 <= k < o.len() && (#[trigger] o[k]) is StreamWrite;
        assert(o.skip(1)[k - 1] is StreamWrite);
        assert(!no_w(o.skip(1)));
        let t = evs.skip(1);
        let a = choose|a: int| 0 <= a < t.len() && (#[trigger] t[a]) is Head;
        assert(evs[a + 1] == t[a]);
        let c = choose|c: int| 0 <= c < t.len() && internal_head(#[trigger] t[c]);
        assert(evs[c + 1] == t[c]);
    }
}

/// Request-call outputs: `req_w`.
pub proof fn lemma_req_outs_w(id: u64, evs: Seq<SpecReqEvent>, tr: Seq<(Seq<u8>, Seq<u8>)>, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        req_outs(id, evs, tr, err, cx, o),
    ensures
        req_w(id, evs, err, o),
    decreases evs.len(),
{
    if evs.len() == 0 {
        lemma_err_w(id, evs, err, cx, o);
    } else {
        match evs[0] {
            SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => {
                lemma_answered_w(id, 501, cx, evs, err, o);
            },
            SpecReqEvent::Head(SpecRequestHead::Request(r)) => {
                if !http_scheme(r.scheme) {
                    lemma_answered_w(id, 421, cx, evs, err, o);
                } else {
                    lemma_req_outs_w(id, evs.skip(1), tr, err, cx, o.skip(1));
                    lemma_tail_w(id, evs, err, o);
                }
            },
            SpecReqEvent::BodyBytes(d) => {
                lemma_req_outs_w(id, evs.skip(1), tr, err, cx, o.skip(1));
                lemma_tail_w(id, evs, err, o);
            },
            SpecReqEvent::Trailers(t) => {
                lemma_req_outs_w(id, evs.skip(1), t, err, cx, o);
                if !no_w(o) && err != Some(ReqError::HeadTooLarge) {
                    let s = evs.skip(1);
                    let a = choose|a: int| 0 <= a < s.len() && (#[trigger] s[a]) is Head;
                    assert(evs[a + 1] == s[a]);
                    let c = choose|c: int| 0 <= c < s.len() && internal_head(#[trigger] s[c]);
                    assert(evs[c + 1] == s[c]);
                }
            },
            SpecReqEvent::End => {
                lemma_req_outs_w(id, evs.skip(1), Seq::empty(), err, cx, o.skip(1));
                lemma_tail_w(id, evs, err, o);
            },
        }
    }
}

/// Outputs with no write: the first two clauses of `h3_writes_new` hold, and nothing is written.
proof fn lemma_no_w_written(o: Seq<SpecOutput>, y: u64)
    requires
        no_w(o),
    ensures
        !h3_written(o, y),
{
}

/// A view's control bytes only grow: quiet on stream 3 is kept.
proof fn lemma_quiet_frame(old: SpecH3, new: SpecH3, x: Option<u64>, o0: Seq<Output>, o1: Seq<Output>, y: u64)
    requires
        v_step(old, new, o0, o1),
        v_frame(old, new, x),
        x != Some(y),
        h3_quiet(old, y),
    ensures
        h3_quiet(new, y),
{
    assert(new.v_req_state(y) == old.v_req_state(y));
    assert(new.v_req_hist(y) == old.v_req_hist(y));
}

/// `h3_writes_new` from the call's facts about the one stream `id` it was for: every write is on `id`, which was not
/// quiet, at most one, and `id` quiet or written before is quiet after (or no longer tracked). The frame keeps the rest.
proof fn lemma_wnew_by(old: SpecH3, new: SpecH3, id: u64, o0: Seq<Output>, o1: Seq<Output>, a: Seq<SpecOutput>)
    requires
        v_step(old, new, o0, o1),
        v_frame(old, new, Some(id)),
        forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is StreamWrite ==> a[i]->StreamWrite_stream_id == id
            && !h3_quiet(old, id),
        forall|i: int, j: int|
            0 <= i < a.len() && 0 <= j < a.len() && (#[trigger] a[i]) is StreamWrite && (#[trigger] a[j]) is StreamWrite
                ==> i == j,
        (h3_quiet(old, id) || h3_written(a, id)) ==> h3_quiet(new, id) || !new.v_req_known(id),
    ensures
        h3_writes_new(old, new, a),
{
    assert forall|y: u64| (h3_quiet(old, y) || h3_written(a, y)) implies #[trigger] h3_quiet(new, y)
        || !new.v_req_known(y) by {
        if y != id {
            if h3_written(a, y) {
                let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is StreamWrite && a[i]->StreamWrite_stream_id == y;
            } else {
                lemma_quiet_frame(old, new, Some(id), o0, o1, y);
            }
        }
    }
}

/// `on_stream_data` on a stream that is no request stream: no write, and the stream stays quiet.
proof fn lemma_wnew_nonreq(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        !old.v_closed(),
        id % 4 != 0,
    ensures
        no_w(outs_view(o1)),
        h3_quiet(old, id) ==> h3_quiet(new, id),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    if id % 4 != 2 {
        assert(a == seq![SpecOutput::CloseConnection { code: H3_STREAM_CREATION_ERROR }]);
        assert(no_w(a));
    } else {
        let h = new.v_uni_hist(id);
        assert(no_w(uni_err_outs(uni::rfc_uni_stream(h.0, fin, h.1).1)));
    }
    if id == 3 && h3_quiet(old, id) && !old.v_closed() {
        assert(new.v_ctrl_bytes().len() >= old.v_ctrl_bytes().len());
    }
}

/// `on_stream_data` on a request stream: its one possible write is h3's own answer, on a stream whose head had not
/// arrived (one head per stream), after which it is no longer received; a quiet stream stays quiet.
proof fn lemma_wnew_req(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, a: Seq<SpecOutput>)
    requires
        !old.v_closed(),
        id % 4 == 0,
        v_req_call(old, new, id, data, fin, a),
    ensures
        forall|i: int, j: int|
            0 <= i < a.len() && 0 <= j < a.len() && (#[trigger] a[i]) is StreamWrite && (#[trigger] a[j]) is StreamWrite
                ==> i == j,
        forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is StreamWrite ==> a[i]->StreamWrite_stream_id == id,
        !no_w(a) ==> !h3_quiet(old, id) && (!new.v_closed() ==> !new.v_req_receiving(id)),
        h3_quiet(old, id) && new.v_req_known(id) ==> h3_quiet(new, id),
{
    if !old.v_req_known(id) && v_rejected_id(old, id) {
        lemma_rejected_no_w(id, fin);
    } else if old.v_req_known(id) && !old.v_req_receiving(id) {
        assert(no_w(a));
    } else {
        assert(v_req_fed(old, new, id, data, fin, a));
        let h = new.v_req_hist(id);
        let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
        let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: v_state_before(old, id).send_open };
        lemma_fed_facts(old, new, id, fin, t0, req_err(h.0, fin), cx, a);
        lemma_wnew_req_fed(old, new, id, req_err(h.0, fin), a);
    }
}

/// The events h3 held for request stream `id` before a call (none if it was not received).
pub open spec fn fed_e0(old: SpecH3, id: u64) -> Seq<SpecReqEvent> {
    if old.v_req_receiving(id) { old.v_req_hist(id).1 } else { Seq::<SpecReqEvent>::empty() }
}

/// The events a call added for request stream `id`.
pub open spec fn fed_ne(old: SpecH3, new: SpecH3, id: u64) -> Seq<SpecReqEvent> {
    new.v_req_hist(id).1.skip(fed_e0(old, id).len() as int)
}

/// What `v_req_fed` says of the call's writes and heads (its clauses passed one by one, so `v_req_fed` itself is not
/// unfolded here).
#[verifier::spinoff_prover]
proof fn lemma_fed_facts(
    old: SpecH3,
    new: SpecH3,
    id: u64,
    fin: bool,
    t0: Seq<(Seq<u8>, Seq<u8>)>,
    err: Option<ReqError>,
    cx: Ctx,
    a: Seq<SpecOutput>,
)
    requires
        new.v_req_hist(id).1.len() >= fed_e0(old, id).len(),
        new.v_req_hist(id).1.take(fed_e0(old, id).len() as int) == fed_e0(old, id),
        request::concat_bodies(new.v_req_hist(id).1) == request::rfc_request_stream(new.v_req_hist(id).0, fin).0,
        err == req_err(new.v_req_hist(id).0, fin),
        req_outs(id, fed_ne(old, new, id), t0, err, cx, a),
    ensures
        req_w(id, fed_ne(old, new, id), err, a),
        new.v_req_hist(id).1 == fed_e0(old, id) + fed_ne(old, new, id),
        n_heads(new.v_req_hist(id).1) <= 1,
        err == Some(ReqError::HeadTooLarge) ==> n_heads(new.v_req_hist(id).1) == 0,
{
    let h = new.v_req_hist(id);
    let e0 = fed_e0(old, id);
    assert(h.1 == e0 + fed_ne(old, new, id)) by {
        lemma_take_skip(h.1, e0);
    }
    assert(n_heads(h.1) <= 1 && (err == Some(ReqError::HeadTooLarge) ==> n_heads(h.1) == 0)) by {
        lemma_stream_heads(h.1, h.0, fin);
    }
    lemma_req_outs_w(id, fed_ne(old, new, id), t0, err, cx, a);
}

/// A history that starts with `e` is `e` and the rest.
proof fn lemma_take_skip(s: Seq<SpecReqEvent>, e: Seq<SpecReqEvent>)
    requires
        s.len() >= e.len(),
        s.take(e.len() as int) == e,
    ensures
        s == e + s.skip(e.len() as int),
{
    assert(s =~= e + s.skip(e.len() as int));
}

/// `lemma_wnew_req` for a stream h3 feeds (neither rejected nor idle): the request grammar's one head.
proof fn lemma_wnew_req_fed(old: SpecH3, new: SpecH3, id: u64, err: Option<ReqError>, a: Seq<SpecOutput>)
    requires
        !old.v_closed(),
        id % 4 == 0,
        !(old.v_req_known(id) && !old.v_req_receiving(id)),
        req_w(id, fed_ne(old, new, id), err, a),
        new.v_req_hist(id).1 == fed_e0(old, id) + fed_ne(old, new, id),
        n_heads(new.v_req_hist(id).1) <= 1,
        err == Some(ReqError::HeadTooLarge) ==> n_heads(new.v_req_hist(id).1) == 0,
        !new.v_closed() && new.v_req_receiving(id) ==> err is None && no_internal(fed_ne(old, new, id)),
    ensures
        forall|i: int, j: int|
            0 <= i < a.len() && 0 <= j < a.len() && (#[trigger] a[i]) is StreamWrite && (#[trigger] a[j]) is StreamWrite
                ==> i == j,
        forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is StreamWrite ==> a[i]->StreamWrite_stream_id == id,
        !no_w(a) ==> !h3_quiet(old, id) && (!new.v_closed() ==> !new.v_req_receiving(id)),
        h3_quiet(old, id) && new.v_req_known(id) ==> h3_quiet(new, id),
{
    let e0 = fed_e0(old, id);
    let ne = fed_ne(old, new, id);
    let h1 = new.v_req_hist(id).1;
    lemma_heads_add(e0, ne);
    lemma_has_head(e0);
    lemma_has_head(ne);
    if old.v_req_receiving(id) && h3_has_head(e0) && new.v_req_known(id) {
        let k = choose|k: int| 0 <= k < e0.len() && (#[trigger] e0[k]) is Head;
        assert(h1[k] == e0[k]);
        assert(h3_has_head(h1));
    }
}

/// `h3_writes_new` for `on_stream_data`.
pub proof fn lemma_wnew_on_stream_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
    ensures
        h3_writes_new(old, new, outs_view(o1)),
        h3_writes_only(outs_view(o1), id),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    let o0 = Seq::<Output>::empty();
    if old.v_closed() {
        assert(a =~= Seq::<SpecOutput>::empty());
        return;
    }
    if id % 4 != 0 {
        lemma_wnew_nonreq(old, new, id, data, fin, o1);
        lemma_no_w_written(a, id);
    } else {
        lemma_wnew_req(old, new, id, data, fin, a);
        if h3_written(a, id) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is StreamWrite && a[i]->StreamWrite_stream_id == id;
            assert(!no_w(a));
        }
    }
    lemma_wnew_by(old, new, id, o0, o1, a);
}

/// `h3_writes_new` for `on_stream_reset`: no write; the stream reset is forgotten.
pub proof fn lemma_wnew_on_stream_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, unread: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_reset(old, new, id, code, unread, Seq::empty(), o1),
    ensures
        h3_writes_new(old, new, outs_view(o1)),
        h3_writes_only(outs_view(o1), id),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    let o0 = Seq::<Output>::empty();
    if old.v_closed() {
        assert(a =~= Seq::<SpecOutput>::empty());
        return;
    }
    if id % 4 == 0 {
        assert(no_w(reset_outs(id, old.v_req_state(id), unread)));
    }
    assert(no_w(a));
    assert forall|y: u64| (h3_quiet(old, y) || h3_written(a, y)) implies #[trigger] h3_quiet(new, y)
        || !new.v_req_known(y) by {
        lemma_no_w_written(a, y);
        if y != id {
            lemma_quiet_frame(old, new, Some(id), o0, o1, y);
        } else if !new.v_closed() && y == 3 {
            assert(new.v_ctrl_bytes().len() >= old.v_ctrl_bytes().len());
        }
    }
}

/// `h3_writes_new` for `on_stop_sending`: no write; the stream's receiving part and history are kept.
pub proof fn lemma_wnew_on_stop_sending(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stop_sending(old, new, id, code, Seq::empty(), o1),
    ensures
        h3_writes_new(old, new, outs_view(o1)),
        h3_writes_only(outs_view(o1), id),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    let o0 = Seq::<Output>::empty();
    if old.v_closed() {
        assert(a =~= Seq::<SpecOutput>::empty());
        return;
    }
    assert(no_w(a));
    assert forall|y: u64| (h3_quiet(old, y) || h3_written(a, y)) implies #[trigger] h3_quiet(new, y)
        || !new.v_req_known(y) by {
        lemma_no_w_written(a, y);
        if y != id {
            lemma_quiet_frame(old, new, Some(id), o0, o1, y);
        } else if !new.v_closed() && y == 3 {
            assert(new.v_ctrl_bytes().len() >= old.v_ctrl_bytes().len());
        }
    }
}

/// `h3_writes_new` for `start`: its one write is the preamble, while stream 3 had none.
pub proof fn lemma_wnew_start(old: SpecH3, new: SpecH3, o1: Seq<Output>)
    requires
        h3_step_start(old, new, Seq::empty(), o1),
    ensures
        h3_writes_new(old, new, outs_view(o1)),
        h3_writes_only(outs_view(o1), 3),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    let o0 = Seq::<Output>::empty();
    assert forall|y: u64| (h3_quiet(old, y) || h3_written(a, y)) implies #[trigger] h3_quiet(new, y)
        || !new.v_req_known(y) by {
        if h3_written(a, y) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is StreamWrite && a[i]->StreamWrite_stream_id == y;
            assert(y == 3);
        } else {
            lemma_quiet_frame(old, new, None, o0, o1, y);
        }
    }
}

// =============================================================================
// For the glue (over `SpecH3` alone)
// =============================================================================

/// A request stream h3 tracks, with no FIN seen, that h3 will not write (`h3_quiet`): it is no longer received, or its
/// head arrived. The glue's queue holds an entry only for such a stream (or one whose receiving part ended).
pub open spec fn h3_quiet_open(v: SpecH3, y: u64) -> bool {
    &&& y % 4 == 0
    &&& v.v_req_known(y)
    &&& !v.v_req_state(y)->0.fin_seen
    &&& (!v.v_req_receiving(y) || h3_has_head(v.v_req_hist(y).1))
}

/// `on_stream_data` keeps `h3_quiet_open` of every stream but a FIN's (or closes).
pub proof fn lemma_open_kept_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>, y: u64)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_writes_new(old, new, outs_view(o1)),
        h3_kept(old, new, id, fin),
        h3_quiet_open(old, y),
        !(y == id && fin),
    ensures
        h3_quiet_open(new, y) || new.v_closed(),
{
    if !new.v_closed() {
        assert(h3_quiet(old, y));
        assert(h3_quiet(new, y) || !new.v_req_known(y));
        assert(new.v_req_known(y));
        if y == id {
            assert(!old.v_closed());
            if old.v_req_receiving(id) {
                assert(new.v_req_state(id)->0.fin_seen == fin);
            }
        } else {
            assert(new.v_req_state(y) == old.v_req_state(y));
        }
    }
}

/// `on_stop_sending` keeps `h3_quiet_open` of every stream (or closes).
pub proof fn lemma_open_kept_stop(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>, y: u64)
    requires
        h3_step_on_stop_sending(old, new, id, code, Seq::empty(), o1),
        h3_writes_new(old, new, outs_view(o1)),
        h3_kept(old, new, id, false),
        h3_quiet_open(old, y),
    ensures
        h3_quiet_open(new, y) || new.v_closed(),
{
    if !new.v_closed() {
        assert(h3_quiet(old, y));
        assert(new.v_req_known(y));
        if y != id {
            assert(new.v_req_state(y) == old.v_req_state(y));
            assert(new.v_req_hist(y) == old.v_req_hist(y));
        }
    }
}

/// `on_stream_reset` keeps `h3_quiet_open` of every other stream (or closes).
pub proof fn lemma_open_kept_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, unread: bool, o1: Seq<Output>, y: u64)
    requires
        h3_step_on_stream_reset(old, new, id, code, unread, Seq::empty(), o1),
        h3_quiet_open(old, y),
        y != id,
    ensures
        h3_quiet_open(new, y),
{
    assert(new.v_req_state(y) == old.v_req_state(y));
    assert(new.v_req_hist(y) == old.v_req_hist(y));
}

/// After h3 wrote request stream `id` on a call without FIN (its own answer), it tracks the stream as `h3_quiet_open`
/// (no longer received, no FIN seen), or it closed.
pub proof fn lemma_open_after_write(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_inv(old),
        id % 4 == 0,
        !fin,
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_writes_new(old, new, outs_view(o1)),
        h3_fed_kept(old, new, id, fin),
        h3_written(outs_view(o1), id),
    ensures
        h3_quiet_open(new, id) || new.v_closed(),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is StreamWrite && a[i]->StreamWrite_stream_id == id;
    assert(!h3_quiet(old, id));
    if !new.v_closed() {
        assert(!old.v_closed());
        assert(old.v_req_receiving(id) ==> !old.v_req_state(id)->0.fin_seen);
        assert(new.v_req_known(id));
        assert(h3_quiet(new, id));
        if !old.v_req_known(id) && v_rejected_id(old, id) {
            lemma_rejected_no_w(id, fin);
            assert(!(a[i] is StreamWrite));
        }
        assert(!(old.v_req_known(id) && !old.v_req_receiving(id)));
        assert(new.v_req_state(id)->0.fin_seen == fin);
    }
}

/// Our control stream stays quiet: its bytes only grow, and a closed h3 stays closed.
pub proof fn lemma_ctrl_quiet_kept(old: SpecH3, new: SpecH3, o0: Seq<Output>, o1: Seq<Output>)
    requires
        v_step(old, new, o0, o1),
        h3_quiet(old, 3),
    ensures
        h3_quiet(new, 3),
{
    if !new.v_closed() {
        assert(new.v_ctrl_bytes().len() >= old.v_ctrl_bytes().len());
    }
}

/// `on_stream_reset` writes no stream.
pub proof fn lemma_stream_reset_no_w(old: SpecH3, new: SpecH3, id: u64, code: u64, unread: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_reset(old, new, id, code, unread, Seq::empty(), o1),
    ensures
        no_w(outs_view(o1)),
{
    lemma_added_empty(o1);
    if old.v_closed() {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    } else if id % 4 == 0 {
        assert(no_w(reset_outs(id, old.v_req_state(id), unread)));
    }
}

/// `on_stop_sending` writes no stream.
pub proof fn lemma_stop_sending_no_w(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stop_sending(old, new, id, code, Seq::empty(), o1),
    ensures
        no_w(outs_view(o1)),
{
    lemma_added_empty(o1);
    if old.v_closed() {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    }
}

/// Ruling H34F-R18: after `on_stream_data` on request stream `id`, a FIN h3 has seen on it was this call's or an
/// earlier one's.
pub proof fn lemma_fin_seen_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        !old.v_closed(),
        !new.v_closed(),
        id % 4 == 0,
        new.v_req_known(id),
        new.v_req_state(id)->0.fin_seen,
    ensures
        fin || (old.v_req_known(id) && old.v_req_state(id)->0.fin_seen),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    if !old.v_req_known(id) && v_rejected_id(old, id) {
    } else if old.v_req_known(id) && !old.v_req_receiving(id) {
    } else {
        assert(v_req_fed(old, new, id, data, fin, a));
    }
}

/// The frame of a call for stream `x`: every other request stream's state is kept.
pub proof fn lemma_frame_req(old: SpecH3, new: SpecH3, x: Option<u64>, y: u64)
    requires
        v_frame(old, new, x),
        x != Some(y),
    ensures
        new.v_req_known(y) == old.v_req_known(y),
        new.v_req_state(y) == old.v_req_state(y),
{
    assert(new.v_req_state(y) == old.v_req_state(y));
}

} // verus!
