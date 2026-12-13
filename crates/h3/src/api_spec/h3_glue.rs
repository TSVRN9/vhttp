//! H3Api-only facts for the glue (ruling H34F-R12 practice: over `SpecH3` and the step relations alone, no ConnApi).
//! - Ruling H3W-R18a: a peer-event call resets or stops only the stream it was fed (`h3_resets_only`, api.rs), from the
//!   step relations' output clauses (`req_outs`, `reset_outs`, `uni_err_outs`).
//! - Ruling H34F5-R2: `h3_head_ok`, a request stream still received whose head was handed to the application (or whose
//!   response began) has a Head in its history, so it is `h3_quiet`. Every `H3Api` call keeps it, from its step
//!   relation; the glue carries it in `wf`, so the response entry `send_response`/`send_body` queue is `h3_quiet_open`.
//! Spec and proof only.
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
use super::h3_wtgt::{fed_e0, fed_ne, h3_quiet_open};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{h3_has_head, h3_inv, h3_kept, h3_resets_only};
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::message::*;
#[allow(unused_imports)]
use crate::request::{self, ReqError, SpecReqEvent};
#[allow(unused_imports)]
use crate::uni;

verus! {

// =============================================================================
// Ruling H3W-R18a: resets and STOP_SENDINGs name only the stream fed
// =============================================================================

proof fn lemma_rs_stop(id: u64, code: u64, fin: bool)
    ensures
        h3_resets_only(stop_outs(id, code, fin), id),
{
}

proof fn lemma_rs_cat(a: Seq<SpecOutput>, b: Seq<SpecOutput>, id: u64)
    requires
        h3_resets_only(a, id),
        h3_resets_only(b, id),
    ensures
        h3_resets_only(a + b, id),
{
    let o = a + b;
    assert forall|i: int| 0 <= i < o.len() implies (#[trigger] o[i] is ResetStream ==> o[i]->ResetStream_stream_id
        == id) && (o[i] is StopSending ==> o[i]->StopSending_stream_id == id) by {
        if i < a.len() {
            assert(o[i] == a[i]);
        } else {
            assert(o[i] == b[i - a.len()]);
        }
    }
}

proof fn lemma_rs_err(id: u64, e: Option<ReqError>, cx: Ctx)
    ensures
        h3_resets_only(err_outs(id, e, cx), id),
{
    if let Some(ReqError::Stream(c)) = e {
        let a = if cx.send_open {
            seq![SpecOutput::ResetStream { stream_id: id, code: c }]
        } else {
            Seq::empty()
        };
        lemma_rs_stop(id, c, cx.fin);
        lemma_rs_cat(a, stop_outs(id, c, cx.fin), id);
    }
}

proof fn lemma_rs_rejected(id: u64, fin: bool)
    ensures
        h3_resets_only(rejected_outs(id, fin), id),
{
    lemma_rs_stop(id, H3_REQUEST_REJECTED, fin);
    lemma_rs_cat(
        seq![SpecOutput::ResetStream { stream_id: id, code: H3_REQUEST_REJECTED }],
        stop_outs(id, H3_REQUEST_REJECTED, fin),
        id,
    );
}

proof fn lemma_rs_answered(id: u64, status: u16, cx: Ctx, o: Seq<SpecOutput>)
    requires
        answered_outs(id, status, cx, o),
    ensures
        h3_resets_only(o, id),
{
    lemma_rs_stop(id, H3_NO_ERROR, cx.fin);
    lemma_rs_rejected(id, cx.fin);
    if cx.send_open && fits_peer(cx.peer, fields_size(resp_fields(empty_response(status)))) {
        assert(o[0] == o.take(1)[0]);
        assert(o =~= o.take(1) + o.skip(1));
        lemma_rs_cat(o.take(1), o.skip(1), id);
    }
}

/// A non-reset first output, then outputs that name only `id`.
proof fn lemma_rs_tail(o: Seq<SpecOutput>, id: u64)
    requires
        o.len() > 0,
        !(o[0] is ResetStream),
        !(o[0] is StopSending),
        h3_resets_only(o.skip(1), id),
    ensures
        h3_resets_only(o, id),
{
    assert forall|i: int| 0 <= i < o.len() && i > 0 implies (#[trigger] o[i] is ResetStream
        ==> o[i]->ResetStream_stream_id == id) && (o[i] is StopSending ==> o[i]->StopSending_stream_id == id) by {
        assert(o[i] == o.skip(1)[i - 1]);
    }
}

pub proof fn lemma_rs_req_outs(id: u64, evs: Seq<SpecReqEvent>, tr: Seq<(Seq<u8>, Seq<u8>)>, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        req_outs(id, evs, tr, err, cx, o),
    ensures
        h3_resets_only(o, id),
    decreases evs.len(),
{
    if evs.len() == 0 {
        lemma_rs_err(id, err, cx);
    } else {
        match evs[0] {
            SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => {
                lemma_rs_answered(id, 501, cx, o);
            },
            SpecReqEvent::Head(SpecRequestHead::Request(r)) => {
                if !http_scheme(r.scheme) {
                    lemma_rs_answered(id, 421, cx, o);
                } else {
                    lemma_rs_req_outs(id, evs.skip(1), tr, err, cx, o.skip(1));
                    lemma_rs_tail(o, id);
                }
            },
            SpecReqEvent::BodyBytes(d) => {
                lemma_rs_req_outs(id, evs.skip(1), tr, err, cx, o.skip(1));
                lemma_rs_tail(o, id);
            },
            SpecReqEvent::Trailers(t) => {
                lemma_rs_req_outs(id, evs.skip(1), t, err, cx, o);
            },
            SpecReqEvent::End => {
                lemma_rs_req_outs(id, evs.skip(1), Seq::empty(), err, cx, o.skip(1));
                lemma_rs_tail(o, id);
            },
        }
    }
}

proof fn lemma_rs_req_call(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, a: Seq<SpecOutput>)
    requires
        !old.v_closed(),
        id % 4 == 0,
        v_req_call(old, new, id, data, fin, a),
    ensures
        h3_resets_only(a, id),
{
    if !old.v_req_known(id) && v_rejected_id(old, id) {
        lemma_rs_rejected(id, fin);
    } else if old.v_req_known(id) && !old.v_req_receiving(id) {
    } else {
        assert(v_req_fed(old, new, id, data, fin, a));
        let h = new.v_req_hist(id);
        let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
        let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: v_state_before(old, id).send_open };
        lemma_rs_req_outs(id, fed_ne(old, new, id), t0, req_err(h.0, fin), cx, a);
    }
}

/// `h3_resets_only` for `on_stream_data`.
pub proof fn lemma_rs_on_stream_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
    ensures
        h3_resets_only(outs_view(o1), id),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    if old.v_closed() {
        assert(a =~= Seq::<SpecOutput>::empty());
    } else if id % 4 == 0 {
        lemma_rs_req_call(old, new, id, data, fin, a);
    } else if id % 4 == 2 {
        let h = new.v_uni_hist(id);
        assert(a == uni_err_outs(uni::rfc_uni_stream(h.0, fin, h.1).1));
    } else {
        assert(a == seq![SpecOutput::CloseConnection { code: H3_STREAM_CREATION_ERROR }]);
    }
}

/// `h3_resets_only` for `on_stream_reset`.
pub proof fn lemma_rs_on_stream_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stream_reset(old, new, id, code, Seq::empty(), o1),
    ensures
        h3_resets_only(outs_view(o1), id),
{
    lemma_added_empty(o1);
    if old.v_closed() {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    }
}

/// `h3_resets_only` for `on_stop_sending`.
pub proof fn lemma_rs_on_stop_sending(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stop_sending(old, new, id, code, Seq::empty(), o1),
    ensures
        h3_resets_only(outs_view(o1), id),
{
    lemma_added_empty(o1);
    if old.v_closed() {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    }
}

// =============================================================================
// Ruling H34F5-R2: a request handed to the application has its head in the history
// =============================================================================

/// Every request stream still received whose head was delivered, or whose response began, holds a Head event.
pub open spec fn h3_head_ok(v: SpecH3) -> bool {
    !v.v_closed() ==> forall|x: u64|
        #[trigger] v.v_req_receiving(x) && (v.v_req_state(x)->0.head || v.v_req_state(x)->0.resp_open) ==> h3_has_head(
            v.v_req_hist(x).1,
        )
}

/// No output of `err_outs` delivers a request.
proof fn lemma_err_no_req(id: u64, e: Option<ReqError>, cx: Ctx)
    ensures
        !has_request(err_outs(id, e, cx)),
{
    if let Some(ReqError::Stream(c)) = e {
        let a = if cx.send_open {
            seq![SpecOutput::ResetStream { stream_id: id, code: c }]
        } else {
            Seq::empty()
        };
        let s = stop_outs(id, c, cx.fin);
        let o = err_outs(id, e, cx);
        assert(o == a + s);
        assert forall|i: int| 0 <= i < o.len() implies !((#[trigger] o[i]) is Request) by {
            if i >= a.len() {
                assert(o[i] == s[i - a.len()]);
            } else {
                assert(o[i] == a[i]);
            }
        }
    }
}

/// A request delivered by `req_outs` comes from a Head event.
pub proof fn lemma_req_outs_head(id: u64, evs: Seq<SpecReqEvent>, tr: Seq<(Seq<u8>, Seq<u8>)>, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        req_outs(id, evs, tr, err, cx, o),
        has_request(o),
    ensures
        h3_has_head(evs),
    decreases evs.len(),
{
    if evs.len() == 0 {
        lemma_err_no_req(id, err, cx);
    } else if evs[0] is Head {
    } else {
        let t = evs.skip(1);
        match evs[0] {
            SpecReqEvent::Trailers(tt) => {
                lemma_req_outs_head(id, t, tt, err, cx, o);
            },
            _ => {
                let k = choose|k: int| 0 <= k < o.len() && (#[trigger] o[k]) is Request;
                assert(k > 0);
                assert(o.skip(1)[k - 1] == o[k]);
                let tr1 = if evs[0] is End { Seq::<(Seq<u8>, Seq<u8>)>::empty() } else { tr };
                lemma_req_outs_head(id, t, tr1, err, cx, o.skip(1));
            },
        }
        let a = choose|a: int| 0 <= a < t.len() && (#[trigger] t[a]) is Head;
        assert(evs[a + 1] == t[a]);
    }
}

/// `has_head` of a prefix carries to the whole.
proof fn lemma_head_prefix(e0: Seq<SpecReqEvent>, h: Seq<SpecReqEvent>)
    requires
        h.len() >= e0.len(),
        h.take(e0.len() as int) == e0,
        h3_has_head(e0),
    ensures
        h3_has_head(h),
{
    let k = choose|k: int| 0 <= k < e0.len() && (#[trigger] e0[k]) is Head;
    assert(h[k] == h.take(e0.len() as int)[k]);
}

/// The fed request stream `id` keeps the link (`v_req_fed`'s clauses passed one by one).
proof fn lemma_hh_fed(old: SpecH3, new: SpecH3, id: u64, t0: Seq<(Seq<u8>, Seq<u8>)>, err: Option<ReqError>, cx: Ctx, a: Seq<SpecOutput>)
    requires
        h3_head_ok(old),
        !old.v_closed(),
        !new.v_closed(),
        new.v_req_hist(id).1.len() >= fed_e0(old, id).len(),
        new.v_req_hist(id).1.take(fed_e0(old, id).len() as int) == fed_e0(old, id),
        req_outs(id, fed_ne(old, new, id), t0, err, cx, a),
        new.v_req_known(id) ==> new.v_req_state(id)->0.head == (v_state_before(old, id).head || has_request(a))
            && new.v_req_state(id)->0.resp_open == v_state_before(old, id).resp_open,
    ensures
        new.v_req_receiving(id) && (new.v_req_state(id)->0.head || new.v_req_state(id)->0.resp_open) ==> h3_has_head(
            new.v_req_hist(id).1,
        ),
{
    let h = new.v_req_hist(id).1;
    let e0 = fed_e0(old, id);
    if new.v_req_receiving(id) && (new.v_req_state(id)->0.head || new.v_req_state(id)->0.resp_open) {
        let s0 = v_state_before(old, id);
        if s0.head || s0.resp_open {
            assert(old.v_req_receiving(id));
            assert(h3_has_head(e0));
            lemma_head_prefix(e0, h);
        } else {
            lemma_req_outs_head(id, fed_ne(old, new, id), t0, err, cx, a);
            let ne = fed_ne(old, new, id);
            let k = choose|k: int| 0 <= k < ne.len() && (#[trigger] ne[k]) is Head;
            assert(h[k + e0.len()] == ne[k]);
        }
    }
}

/// `h3_inv` at one stream.
proof fn lemma_inv_at(v: SpecH3, x: u64)
    requires
        h3_inv(v),
    ensures
        v.v_req_known(x) ==> x % 4 == 0,
        v.v_req_receiving(x) ==> v.v_req_known(x),
{
}

/// `on_stream_data` keeps `h3_head_ok`.
pub proof fn lemma_hh_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_head_ok(old),
        h3_inv(new),
    ensures
        h3_head_ok(new),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    if !new.v_closed() {
        assert forall|x: u64| #[trigger] new.v_req_receiving(x) && (new.v_req_state(x)->0.head
            || new.v_req_state(x)->0.resp_open) implies h3_has_head(new.v_req_hist(x).1) by {
            assert(!old.v_closed());
            lemma_inv_at(new, x);
            if x != id {
                assert(new.v_req_state(x) == old.v_req_state(x));
                assert(new.v_req_hist(x) == old.v_req_hist(x));
                assert(old.v_req_receiving(x));
            } else {
                assert(id % 4 == 0);
                assert(v_req_call(old, new, id, data, fin, a));
                if !old.v_req_known(id) && v_rejected_id(old, id) {
                } else if old.v_req_known(id) && !old.v_req_receiving(id) {
                } else {
                    assert(v_req_fed(old, new, id, data, fin, a));
                    let hh = new.v_req_hist(id);
                    let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
                    let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: v_state_before(old, id).send_open };
                    lemma_hh_fed(old, new, id, t0, req_err(hh.0, fin), cx, a);
                }
            }
        }
    }
}

/// `on_stream_reset` keeps `h3_head_ok`.
pub proof fn lemma_hh_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stream_reset(old, new, id, code, Seq::empty(), o1),
        h3_head_ok(old),
        h3_inv(new),
    ensures
        h3_head_ok(new),
{
    if !new.v_closed() {
        assert forall|x: u64| #[trigger] new.v_req_receiving(x) && (new.v_req_state(x)->0.head
            || new.v_req_state(x)->0.resp_open) implies h3_has_head(new.v_req_hist(x).1) by {
            assert(!old.v_closed());
            lemma_inv_at(new, x);
            if x != id {
                assert(new.v_req_state(x) == old.v_req_state(x));
                assert(new.v_req_hist(x) == old.v_req_hist(x));
                assert(old.v_req_receiving(x));
            }
        }
    }
}

/// `on_stop_sending` keeps `h3_head_ok`.
pub proof fn lemma_hh_stop(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stop_sending(old, new, id, code, Seq::empty(), o1),
        h3_head_ok(old),
        h3_inv(new),
    ensures
        h3_head_ok(new),
{
    if !new.v_closed() {
        assert forall|x: u64| #[trigger] new.v_req_receiving(x) && (new.v_req_state(x)->0.head
            || new.v_req_state(x)->0.resp_open) implies h3_has_head(new.v_req_hist(x).1) by {
            assert(!old.v_closed());
            lemma_inv_at(new, x);
            if x != id {
                assert(new.v_req_state(x) == old.v_req_state(x));
                assert(new.v_req_hist(x) == old.v_req_hist(x));
                assert(old.v_req_receiving(x));
            }
        }
    }
}

/// `start` and `shutdown` (the frame of every stream) keep `h3_head_ok`.
pub proof fn lemma_hh_frame(old: SpecH3, new: SpecH3)
    requires
        v_frame(old, new, None::<u64>),
        new.v_closed() == old.v_closed(),
        h3_head_ok(old),
    ensures
        h3_head_ok(new),
{
    if !new.v_closed() {
        assert forall|x: u64| #[trigger] new.v_req_receiving(x) && (new.v_req_state(x)->0.head
            || new.v_req_state(x)->0.resp_open) implies h3_has_head(new.v_req_hist(x).1) by {
            assert(new.v_req_state(x) == old.v_req_state(x));
            assert(new.v_req_hist(x) == old.v_req_hist(x));
            assert(old.v_req_receiving(x));
        }
    }
}

/// What `send_response` and `send_body` share: the stream's history and receiving part kept, and its state either
/// kept, or the sending part closed, or (a head sent) `resp_open` set on a stream whose head was delivered.
pub open spec fn h3_send_step(old: SpecH3, new: SpecH3, id: u64) -> bool {
    &&& v_frame(old, new, Some(id))
    &&& new.v_closed() == old.v_closed()
    &&& new.v_req_known(id) ==> old.v_req_known(id)
    &&& new.v_ctrl_bytes() == old.v_ctrl_bytes()
    &&& new.v_req_hist(id) == old.v_req_hist(id)
    &&& new.v_req_receiving(id) == old.v_req_receiving(id)
    &&& new.v_req_known(id) ==> {
        ||| new.v_req_state(id) == old.v_req_state(id)
        ||| new.v_req_state(id) == Some(ReqState { send_open: false, ..old.v_req_state(id)->0 })
        ||| (old.v_req_state(id)->0.head && new.v_req_state(id) == Some(
            ReqState { resp_open: true, ..old.v_req_state(id)->0 },
        ))
    }
}

/// Outputs that are at most one write, on a stream other than 3, add nothing to our control stream.
proof fn lemma_ctrl_same(old: SpecH3, new: SpecH3, o1: Seq<Output>, id: u64)
    requires
        v_step(old, new, Seq::empty(), o1),
        id != 3,
        added(Seq::empty(), o1).len() <= 1,
        added(Seq::empty(), o1).len() == 1 ==> added(Seq::empty(), o1)[0] is StreamWrite
            && added(Seq::empty(), o1)[0]->StreamWrite_stream_id == id,
    ensures
        new.v_ctrl_bytes() == old.v_ctrl_bytes(),
{
    let a = added(Seq::empty(), o1);
    if a.len() == 1 {
        assert(a.drop_last() =~= Seq::<SpecOutput>::empty());
        assert(writes_on(a.drop_last(), 3) == Seq::<u8>::empty());
    }
    assert(writes_on(a, 3) =~= Seq::<u8>::empty());
    assert(old.v_ctrl_bytes() + Seq::<u8>::empty() =~= old.v_ctrl_bytes());
}

pub proof fn lemma_send_step_response(old: SpecH3, new: SpecH3, id: u64, resp: SpecResponse, fin: bool, o1: Seq<Output>, r: Result<(), ()>)
    requires
        h3_step_send_response(old, new, id, resp, fin, Seq::empty(), o1, r),
        id % 4 == 0,
    ensures
        h3_send_step(old, new, id),
{
    lemma_added_empty(o1);
    if r is Err {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    } else {
        reveal(one_response_f);
    }
    lemma_ctrl_same(old, new, o1, id);
}

pub proof fn lemma_send_step_body(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>, r: Result<(), ()>)
    requires
        h3_step_send_body(old, new, id, data, fin, Seq::empty(), o1, r),
        id % 4 == 0,
    ensures
        h3_send_step(old, new, id),
{
    lemma_added_empty(o1);
    if r is Err {
        assert(outs_view(o1) =~= Seq::<SpecOutput>::empty());
    }
    lemma_ctrl_same(old, new, o1, id);
}

/// A send keeps `h3_head_ok`.
pub proof fn lemma_hh_send(old: SpecH3, new: SpecH3, id: u64)
    requires
        h3_send_step(old, new, id),
        h3_head_ok(old),
    ensures
        h3_head_ok(new),
{
    if !new.v_closed() {
        assert forall|x: u64| #[trigger] new.v_req_receiving(x) && (new.v_req_state(x)->0.head
            || new.v_req_state(x)->0.resp_open) implies h3_has_head(new.v_req_hist(x).1) by {
            if x != id {
                assert(new.v_req_state(x) == old.v_req_state(x));
                assert(new.v_req_hist(x) == old.v_req_hist(x));
                assert(old.v_req_receiving(x));
            } else {
                assert(new.v_req_known(x));
                assert(old.v_req_receiving(x));
                assert(old.v_req_state(x)->0.head || old.v_req_state(x)->0.resp_open);
            }
        }
    }
}

/// After a send on stream `id` whose head was delivered (or whose response began), with no FIN seen and h3 still
/// tracking it: h3 will not write it again (`h3_quiet_open`).
pub proof fn lemma_send_quiet(old: SpecH3, new: SpecH3, id: u64)
    requires
        h3_send_step(old, new, id),
        h3_head_ok(old),
        !old.v_closed(),
        id % 4 == 0,
        old.v_req_known(id),
        old.v_req_state(id)->0.head || old.v_req_state(id)->0.resp_open,
        !old.v_req_state(id)->0.fin_seen,
        new.v_req_known(id),
    ensures
        h3_quiet_open(new, id),
{
}

/// A send on stream `id` keeps `h3_quiet_open` of every other stream, and of `id` while h3 tracks it.
pub proof fn lemma_send_open_kept(old: SpecH3, new: SpecH3, id: u64, y: u64)
    requires
        h3_send_step(old, new, id),
        h3_quiet_open(old, y),
        y != id || new.v_req_known(y),
    ensures
        h3_quiet_open(new, y),
{
    if y != id {
        assert(new.v_req_state(y) == old.v_req_state(y));
        assert(new.v_req_hist(y) == old.v_req_hist(y));
    }
}

/// A send keeps every stream other than `id` tracked as it was, and `id` is forgotten only with its FIN seen.
pub proof fn lemma_send_kept(old: SpecH3, new: SpecH3, id: u64, y: u64)
    requires
        h3_send_step(old, new, id),
        h3_kept(old, new, id, false),
        old.v_req_known(y),
        !new.v_closed(),
    ensures
        new.v_req_known(y) || (y == id && old.v_req_state(y)->0.fin_seen),
        y != id ==> new.v_req_state(y) == old.v_req_state(y),
{
    if y != id {
        assert(new.v_req_state(y) == old.v_req_state(y));
    }
}

/// `send_response`'s write bound: the encoded section and body with their frame headers.
pub proof fn lemma_resp_size(r: SpecResponse)
    ensures
        fields_size(resp_fields(r)) == 42 + crate::qpack::field_section::lines_size(r.headers),
{
    lemma_resp_fields_size(r);
}

// =============================================================================
// C34 (ruling COORD-R6): a request becomes answerable only with its `Request` output, so the glue, which holds every
// `Request` head h3 hands it, holds every request h3 lets the application answer.
// =============================================================================

/// Every `Request` among `o` is of stream `id`.
pub open spec fn h3_reqs_only(o: Seq<SpecOutput>, id: u64) -> bool {
    forall|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is Request ==> o[i]->Request_stream_id == id
}

/// `o` has a `Request` of stream `y`.
pub open spec fn h3_req_out(o: Seq<SpecOutput>, y: u64) -> bool {
    exists|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is Request && o[i]->Request_stream_id == y
}

/// The call left no request answerable (h3 open) that was not answerable before.
pub open spec fn h3_ans_none(old: SpecH3, new: SpecH3) -> bool {
    forall|y: u64| #[trigger] new.v_req_answerable(y) && !new.v_closed() ==> old.v_req_answerable(y)
}

/// A request the call made answerable (h3 open) has its `Request` among `o`.
pub open spec fn h3_ans_new(old: SpecH3, new: SpecH3, o: Seq<SpecOutput>) -> bool {
    forall|y: u64|
        #[trigger] new.v_req_answerable(y) && !new.v_closed() && !old.v_req_answerable(y) ==> h3_req_out(o, y)
}

/// No `Request` among `answered_outs` (h3 answers those requests itself).
proof fn lemma_rq_answered(id: u64, status: u16, cx: Ctx, o: Seq<SpecOutput>)
    requires
        answered_outs(id, status, cx, o),
    ensures
        h3_reqs_only(o, id),
{
    let stop = stop_outs(id, H3_NO_ERROR, cx.fin);
    let rej = rejected_outs(id, cx.fin);
    assert forall|i: int| 0 <= i < o.len() implies !((#[trigger] o[i]) is Request) by {
        if !cx.send_open {
        } else if fits_peer(cx.peer, fields_size(resp_fields(empty_response(status)))) {
            if i == 0 {
                assert(o[0] == o.take(1)[0]);
            } else {
                assert(o[i] == o.skip(1)[i - 1]);
            }
        } else {
            let s = stop_outs(id, H3_REQUEST_REJECTED, cx.fin);
            if i > 0 {
                assert(o[i] == s[i - 1]);
            }
        }
    }
}

/// A first output that is not some other stream's `Request`, then outputs whose `Request`s are `id`'s.
proof fn lemma_rq_tail(o: Seq<SpecOutput>, id: u64)
    requires
        o.len() > 0,
        o[0] is Request ==> o[0]->Request_stream_id == id,
        h3_reqs_only(o.skip(1), id),
    ensures
        h3_reqs_only(o, id),
{
    assert forall|i: int| 0 <= i < o.len() && i > 0 && (#[trigger] o[i]) is Request implies o[i]->Request_stream_id
        == id by {
        assert(o[i] == o.skip(1)[i - 1]);
    }
}

/// Every `Request` of `req_outs(id, ..)` is `id`'s.
pub proof fn lemma_rq_req_outs(id: u64, evs: Seq<SpecReqEvent>, tr: Seq<(Seq<u8>, Seq<u8>)>, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        req_outs(id, evs, tr, err, cx, o),
    ensures
        h3_reqs_only(o, id),
    decreases evs.len(),
{
    if evs.len() == 0 {
        lemma_err_no_req(id, err, cx);
    } else {
        match evs[0] {
            SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => {
                lemma_rq_answered(id, 501, cx, o);
            },
            SpecReqEvent::Head(SpecRequestHead::Request(r)) => {
                if !http_scheme(r.scheme) {
                    lemma_rq_answered(id, 421, cx, o);
                } else {
                    lemma_rq_req_outs(id, evs.skip(1), tr, err, cx, o.skip(1));
                    lemma_rq_tail(o, id);
                }
            },
            SpecReqEvent::BodyBytes(d) => {
                lemma_rq_req_outs(id, evs.skip(1), tr, err, cx, o.skip(1));
                lemma_rq_tail(o, id);
            },
            SpecReqEvent::Trailers(t) => {
                lemma_rq_req_outs(id, evs.skip(1), t, err, cx, o);
            },
            SpecReqEvent::End => {
                lemma_rq_req_outs(id, evs.skip(1), Seq::empty(), err, cx, o.skip(1));
                lemma_rq_tail(o, id);
            },
        }
    }
}

/// `on_stream_data`: a request the call made answerable has its `Request` among the outputs.
pub proof fn lemma_an_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_inv(new),
    ensures
        h3_ans_new(old, new, outs_view(o1)),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    assert forall|y: u64| #[trigger] new.v_req_answerable(y) && !new.v_closed() && !old.v_req_answerable(y) implies h3_req_out(a, y) by {
        lemma_inv_at(new, y);
        assert(!old.v_closed());
        if y != id {
            assert(new.v_req_state(y) == old.v_req_state(y));
        } else {
            assert(v_req_call(old, new, id, data, fin, a));
            if !old.v_req_known(id) && v_rejected_id(old, id) {
            } else if old.v_req_known(id) && !old.v_req_receiving(id) {
            } else {
                assert(v_req_fed(old, new, id, data, fin, a));
                let s0 = v_state_before(old, id);
                assert(has_request(a));
                let hh = new.v_req_hist(id);
                let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
                let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: s0.send_open };
                lemma_rq_req_outs(id, fed_ne(old, new, id), t0, req_err(hh.0, fin), cx, a);
                let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Request;
                assert(a[i]->Request_stream_id == id);
            }
        }
    }
}

/// `on_stream_reset` makes no request answerable.
pub proof fn lemma_an_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stream_reset(old, new, id, code, Seq::empty(), o1),
        h3_inv(new),
    ensures
        h3_ans_none(old, new),
{
    assert forall|y: u64| #[trigger] new.v_req_answerable(y) && !new.v_closed() implies old.v_req_answerable(y) by {
        lemma_inv_at(new, y);
        assert(!old.v_closed());
        if y != id {
            assert(new.v_req_state(y) == old.v_req_state(y));
        }
    }
}

/// `on_stop_sending` makes no request answerable.
pub proof fn lemma_an_stop(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stop_sending(old, new, id, code, Seq::empty(), o1),
    ensures
        h3_ans_none(old, new),
{
    assert forall|y: u64| #[trigger] new.v_req_answerable(y) && !new.v_closed() implies old.v_req_answerable(y) by {
        assert(!old.v_closed());
        if y != id {
            assert(new.v_req_state(y) == old.v_req_state(y));
        }
    }
}

/// `start` and `shutdown` (the frame of every stream) make no request answerable.
pub proof fn lemma_an_frame(old: SpecH3, new: SpecH3)
    requires
        v_frame(old, new, None::<u64>),
    ensures
        h3_ans_none(old, new),
{
    assert forall|y: u64| #[trigger] new.v_req_answerable(y) && !new.v_closed() implies old.v_req_answerable(y) by {
        assert(new.v_req_state(y) == old.v_req_state(y));
    }
}

/// `send_response` and `send_body` make no request answerable.
pub proof fn lemma_an_send(old: SpecH3, new: SpecH3, id: u64)
    requires
        h3_send_step(old, new, id),
    ensures
        h3_ans_none(old, new),
{
    assert forall|y: u64| #[trigger] new.v_req_answerable(y) && !new.v_closed() implies old.v_req_answerable(y) by {
        if y != id {
            assert(new.v_req_state(y) == old.v_req_state(y));
        }
    }
}

/// No request newly answerable: none needs a `Request` output.
pub proof fn lemma_an_none_new(old: SpecH3, new: SpecH3, o: Seq<SpecOutput>)
    requires
        h3_ans_none(old, new),
    ensures
        h3_ans_new(old, new, o),
{
}

/// Every stream but `x` keeps whether it is answerable (`v_frame`).
pub proof fn lemma_an_kept(old: SpecH3, new: SpecH3, x: Option<u64>)
    requires
        v_frame(old, new, x),
    ensures
        forall|y: u64| x != Some(y) ==> #[trigger] new.v_req_answerable(y) == old.v_req_answerable(y),
{
    assert forall|y: u64| x != Some(y) implies #[trigger] new.v_req_answerable(y) == old.v_req_answerable(y) by {
        assert(new.v_req_state(y) == old.v_req_state(y));
    }
}

/// `send_body` changes no stream's answerability: it moves only a stream whose response head was sent.
pub proof fn lemma_an_body(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>, r: Result<(), ()>)
    requires
        h3_step_send_body(old, new, id, data, fin, Seq::empty(), o1, r),
    ensures
        forall|y: u64| #[trigger] new.v_req_answerable(y) == old.v_req_answerable(y),
{
    lemma_an_kept(old, new, Some(id));
    assert(new.v_req_answerable(id) == old.v_req_answerable(id));
}

} // verus!
