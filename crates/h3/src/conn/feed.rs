//! Feeding a stream machine: answers, deliveries, the per-stream feed calls.
use super::*;
use byteq::budget::{tick, Budget};

verus! {


/// The outputs one input call (`on_stream_data`, `on_stream_reset`, `on_stop_sending`) adds at most: on a request
/// stream, one per event (at most `MAX_REQ_EVENTS`), then an answer's write and STOP_SENDING in place of its event, or
/// a stream error's reset and STOP_SENDING (`feed_req`); a close or a reset elsewhere is one. `MAX_REQ_EVENTS + 2`,
/// proved sufficient by the entry points' ensures (5 fails `feed_req`'s).
pub const MAX_OUTS: usize = 6;

/// The answer frame for `status`, `ANSWER_421` or `ANSWER_501`, copied into an exact buffer: one allocation, its at
/// most 10 zero-filled bytes (ruling R8) and their copies.
pub(super) fn answer_frame(status: u16) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        status == 501 || status == 421,
    ensures
        response_wire(r.0@, empty_response(status)),
        r.1@ <= 21,
{
    if status == 421 {
        let mut d: CapVec<u8> = CapVec::new(6);
        let Ghost(c) = d.push_slice(&ANSWER_421);
        proof {
            lemma_answer_421();
        }
        (d.into_vec(), Ghost(1 + 6 + c))
    } else {
        let mut d: CapVec<u8> = CapVec::new(10);
        let Ghost(c) = d.push_slice(&ANSWER_501);
        proof {
            lemma_answer_501();
        }
        (d.into_vec(), Ghost(1 + 10 + c))
    }
}

/// Answers the request on `e` itself with an empty `status` response (rejecting it if the
/// peer's limit doesn't admit that) and stops processing it.
pub(super) fn answer(e: &mut ReqEntry, status: u16, fin: bool, peer: Option<u64>, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
    requires
        old(e).id % 4 == 0,
        old(e).stream.wf(),
        status == 501 || status == 421,
        old(out).wf(),
        old(out)@.len() + 2 <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + 2,
        r@ <= c_ans(),
        extends(old(out)@, final(out)@),
        answered_outs(
            old(e).id,
            status,
            Ctx { fin, peer, send_open: old(e).send_open },
            added(old(out)@, final(out)@),
        ),
        final(e).id == old(e).id,
        final(e).stream == old(e).stream,
        final(e).trailers == old(e).trailers,
        final(e).head == old(e).head,
        final(e).is_head == old(e).is_head,
        !final(e).rx_open && !final(e).send_open,
        final(e).fin_seen == (old(e).fin_seen || fin),
{
    hide(response_wire);
    let ghost o0 = out@;
    // One unit per output pushed (at most 2), and the limit comparison.
    let ghost mut work: nat = 3;
    proof {
        lemma_added_refl(o0);
        lemma_status_size(status);
    }
    if e.send_open {
        //= https://www.rfc-editor.org/rfc/rfc9114#section-4.2.2
        //# An implementation that
        //# has received this parameter SHOULD NOT send an HTTP message header
        //# that exceeds the indicated size, as the peer will likely refuse to
        //# process it.
        // The section is `:status` and 3 digits: 7 + 3 + 32 = 42 (`lemma_status_size`).
        let fits = match peer {
            None => true,
            Some(l) => 42 <= l,
        };
        if fits {
            let (data, Ghost(cf)) = answer_frame(status);
            proof {
                work = work + cf;
            }
            let w = Output::StreamWrite { stream_id: e.id, data, fin: true };
            out.push(w);
            proof {
                lemma_one_write(o0, out@, w, e.id, empty_response(status));
            }
            let ghost o1 = out@;
            stop(e.id, H3_NO_ERROR, fin, out);
            proof {
                lemma_added_trans(o0, o1, out@);
                assert(added(o0, out@).take(1) =~= added(o0, o1));
                assert(added(o0, out@).skip(1) =~= added(o1, out@));
            }
        } else {
            reject(e.id, fin, out);
        }
    } else {
        stop(e.id, H3_NO_ERROR, fin, out);
    }
    e.rx_open = false;
    e.send_open = false;
    e.fin_seen = e.fin_seen || fin;
    Ghost(work)
}

/// `answer`'s cost: the limit comparison, at most 2 outputs, and `answer_frame`'s buffer, one allocation and its at
/// most 10 bytes, each zero-filled then written (ruling R8).
#[verifier::inline]
pub(super) open spec fn c_ans() -> nat {
    24
}

/// STOP_SENDING with `code` unless `fin`.
pub(super) fn stop(id: u64, code: u64, fin: bool, out: &mut CapVec<Output>)
    requires
        old(out).wf(),
        old(out)@.len() + 1 <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + 1,
        extends(old(out)@, final(out)@),
        added(old(out)@, final(out)@) == stop_outs(id, code, fin),
{
    let ghost o0 = out@;
    proof {
        lemma_added_refl(o0);
    }
    if !fin {
        let b = Output::StopSending { stream_id: id, code };
        out.push(b);
        proof {
            lemma_added_push(o0, o0, b);
            assert(added(o0, out@) =~= stop_outs(id, code, fin));
        }
    }
}

pub(super) fn reject(id: u64, fin: bool, out: &mut CapVec<Output>)
    requires
        old(out).wf(),
        old(out)@.len() + 2 <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + 2,
        extends(old(out)@, final(out)@),
        added(old(out)@, final(out)@) == rejected_outs(id, fin),
{
    let ghost o0 = out@;
    proof {
        lemma_added_refl(o0);
    }
    let a = Output::ResetStream { stream_id: id, code: H3_REQUEST_REJECTED };
    out.push(a);
    proof {
        lemma_added_push(o0, o0, a);
    }
    let ghost o1 = out@;
    stop(id, H3_REQUEST_REJECTED, fin, out);
    proof {
        lemma_added_trans(o0, o1, out@);
        assert(added(o0, o1) =~= seq![a@]);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_answered_shape(id: u64, status: u16, cx: Ctx, o: Seq<SpecOutput>)
    requires
        answered_outs(id, status, cx, o),
        id % 4 == 0,
    ensures
        req_only(o),
        no_close(o),
        !has_request(o),
{
    if cx.send_open && fits_peer(cx.peer, fields_size(resp_fields(empty_response(status)))) {
        assert(o.take(1)[0] == o[0]);
        if !cx.fin {
            assert(o.skip(1)[0] == o[1]);
        }
    } else if cx.send_open && !cx.fin {
        assert(o[1] == o.skip(1)[0]);
    }
    assert(!has_request(o)) by {
        if has_request(o) {
            let i = choose|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is Request;
            if i > 0 {
                assert(o[i] == o.skip(1)[i - 1]);
            }
        }
    }
}

pub(super) proof fn lemma_head_req_push(a: Seq<SpecOutput>, x: SpecOutput)
    ensures
        head_req(a.push(x)) == (head_req(a) || is_head_request(x)),
{
    if head_req(a) {
        let i = choose|i: int| 0 <= i < a.len() && is_head_request(#[trigger] a[i]);
        assert(a.push(x)[i] == a[i]);
    }
    if is_head_request(x) {
        assert(a.push(x)[a.len() as int] == x);
    }
    if head_req(a.push(x)) {
        let i = choose|i: int| 0 <= i < a.push(x).len() && is_head_request(#[trigger] a.push(x)[i]);
        if i < a.len() {
            assert(a.push(x)[i] == a[i]);
        }
    }
}

/// `b` adds no Request output.
pub(super) proof fn lemma_head_req_concat(a: Seq<SpecOutput>, b: Seq<SpecOutput>)
    requires
        !has_request(b),
    ensures
        head_req(a + b) == head_req(a),
{
    if head_req(a) {
        let i = choose|i: int| 0 <= i < a.len() && is_head_request(#[trigger] a[i]);
        assert((a + b)[i] == a[i]);
    }
    if head_req(a + b) {
        let i = choose|i: int| 0 <= i < (a + b).len() && is_head_request(#[trigger] (a + b)[i]);
        if i >= a.len() {
            assert((a + b)[i] == b[i - a.len()]);
            assert(b[i - a.len()] is Request);
        } else {
            assert((a + b)[i] == a[i]);
        }
    }
}

pub(super) proof fn lemma_has_request_push(a: Seq<SpecOutput>, x: SpecOutput)
    ensures
        has_request(a.push(x)) == (has_request(a) || x is Request),
{
    if has_request(a) {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Request;
        assert(a.push(x)[i] == a[i]);
    }
    if x is Request {
        assert(a.push(x)[a.len() as int] == x);
    }
    if has_request(a.push(x)) {
        let i = choose|i: int| 0 <= i < a.push(x).len() && (#[trigger] a.push(x)[i]) is Request;
        if i < a.len() {
            assert(a.push(x)[i] == a[i]);
        }
    }
}

/// `b` adds no Request output.
pub(super) proof fn lemma_has_request_concat(a: Seq<SpecOutput>, b: Seq<SpecOutput>)
    requires
        !has_request(b),
    ensures
        has_request(a + b) == has_request(a),
{
    if has_request(a) {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Request;
        assert((a + b)[i] == a[i]);
    }
    if has_request(a + b) {
        let i = choose|i: int| 0 <= i < (a + b).len() && (#[trigger] (a + b)[i]) is Request;
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

/// Concatenating request-stream outputs: `b` may end with a CloseConnection.
pub(super) proof fn lemma_req_concat(a: Seq<SpecOutput>, b: Seq<SpecOutput>, closing: bool)
    requires
        req_only(a),
        no_close(a),
        req_only(b),
        outs_ok(b, closing),
    ensures
        req_only(a + b),
        outs_ok(a + b, closing),
{
    let c = a + b;
    assert forall|i: int| 0 <= i < c.len() implies ctrl_free(#[trigger] c[i]) && stop_ok(c[i])
        && ctrl_open(c[i]) && body_ok(c[i]) by {
        if i < a.len() {
            assert(c[i] == a[i]);
        } else {
            assert(c[i] == b[i - a.len()]);
        }
    }
    assert forall|i: int| 0 <= i < c.len() && (#[trigger] c[i]) is CloseConnection implies closing
        && i == c.len() - 1 by {
        if i < a.len() {
            assert(c[i] == a[i]);
        } else {
            assert(c[i] == b[i - a.len()]);
        }
    }
    if closing {
        assert(c.last() == b.last());
    }
}

pub(super) proof fn lemma_err_outs_shape(id: u64, e: Option<ReqError>, cx: Ctx)
    requires
        id % 4 == 0,
    ensures
        req_only(err_outs(id, e, cx)),
        outs_ok(err_outs(id, e, cx), e matches Some(ReqError::Connection(_))),
{
    if let Some(ReqError::Stream(c)) = e {
        let a = if cx.send_open {
            seq![SpecOutput::ResetStream { stream_id: id, code: c }]
        } else {
            Seq::<SpecOutput>::empty()
        };
        let b = stop_outs(id, c, cx.fin);
        assert forall|i: int| 0 <= i < (a + b).len() implies !((#[trigger] (a + b)[i]) is CloseConnection) && ctrl_free((a + b)[i]) && stop_ok((a + b)[i]) && ctrl_open((a + b)[i]) && body_ok((a + b)[i]) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
    }
}

/// The `k`-th new event, delivered as `w`, moves the loop invariant past it.
pub(super) proof fn lemma_deliver(
    id: u64,
    ev: Seq<SpecReqEvent>,
    k: int,
    tr: Fields,
    tr2: Fields,
    tr0: Fields,
    err: Option<ReqError>,
    cx: Ctx,
    o0: Seq<Output>,
    o1: Seq<Output>,
    w: Output,
)
    requires
        0 <= k < ev.len(),
        extends(o0, o1),
        forall|x: Seq<SpecOutput>| #[trigger]
            req_outs(id, ev.skip(k), tr, err, cx, x) ==> req_outs(
                id,
                ev,
                tr0,
                err,
                cx,
                added(o0, o1) + x,
            ),
        match ev[k] {
            SpecReqEvent::Head(SpecRequestHead::Request(r)) => http_scheme(r.scheme) && w@
                == SpecOutput::Request { stream_id: id, head: r } && tr2 == tr,
            SpecReqEvent::BodyBytes(d) => w@ == SpecOutput::RequestBody { stream_id: id, data: d }
                && tr2 == tr,
            SpecReqEvent::End => w@ == SpecOutput::RequestEnd { stream_id: id, trailers: tr } && tr2
                == Seq::<(Seq<u8>, Seq<u8>)>::empty(),
            _ => false,
        },
    ensures
        extends(o0, o1.push(w)),
        added(o0, o1.push(w)) == added(o0, o1).push(w@),
        forall|x: Seq<SpecOutput>| #[trigger]
            req_outs(id, ev.skip(k + 1), tr2, err, cx, x) ==> req_outs(
                id,
                ev,
                tr0,
                err,
                cx,
                added(o0, o1.push(w)) + x,
            ),
{
    lemma_added_push(o0, o1, w);
    let s = ev.skip(k);
    assert(s.skip(1) =~= ev.skip(k + 1));
    assert(s[0] == ev[k]);
    assert forall|x: Seq<SpecOutput>| #[trigger]
        req_outs(id, ev.skip(k + 1), tr2, err, cx, x) implies req_outs(
        id,
        ev,
        tr0,
        err,
        cx,
        added(o0, o1.push(w)) + x,
    ) by {
        let y = seq![w@] + x;
        assert(y[0] == w@);
        assert(y.skip(1) =~= x);
        assert(req_outs(id, s, tr, err, cx, y));
        assert(added(o0, o1) + y =~= added(o0, o1.push(w)) + x);
    }
}

/// The `k`-th new event is answered by the connection: the outputs are complete.
pub(super) proof fn lemma_answer_done(
    id: u64,
    ev: Seq<SpecReqEvent>,
    k: int,
    tr: Fields,
    tr0: Fields,
    err: Option<ReqError>,
    cx: Ctx,
    status: u16,
    o0: Seq<Output>,
    o1: Seq<Output>,
    o2: Seq<Output>,
)
    requires
        0 <= k < ev.len(),
        extends(o0, o1),
        extends(o1, o2),
        forall|x: Seq<SpecOutput>| #[trigger]
            req_outs(id, ev.skip(k), tr, err, cx, x) ==> req_outs(
                id,
                ev,
                tr0,
                err,
                cx,
                added(o0, o1) + x,
            ),
        answered_outs(id, status, cx, added(o1, o2)),
        match ev[k] {
            SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => status == 501,
            SpecReqEvent::Head(SpecRequestHead::Request(r)) => !http_scheme(r.scheme) && status
                == 421,
            _ => false,
        },
    ensures
        extends(o0, o2),
        added(o0, o2) == added(o0, o1) + added(o1, o2),
        req_outs(id, ev, tr0, err, cx, added(o0, o2)),
{
    lemma_added_trans(o0, o1, o2);
    let s = ev.skip(k);
    assert(s[0] == ev[k]);
    assert(req_outs(id, s, tr, err, cx, added(o1, o2)));
}

/// `deliver`'s answered return at event `k`: the outputs are complete and keep `deliver`'s output shape, and the head
/// flags see nothing new (an answer is never a `Request`).
pub(super) proof fn lemma_answered_ret(
    id: u64,
    ev: Seq<SpecReqEvent>,
    k: int,
    tr: Fields,
    tr0: Fields,
    err: Option<ReqError>,
    cx: Ctx,
    status: u16,
    o0: Seq<Output>,
    o1: Seq<Output>,
    o2: Seq<Output>,
)
    requires
        0 <= k < ev.len(),
        id % 4 == 0,
        extends(o0, o1),
        extends(o1, o2),
        req_only(added(o0, o1)),
        no_close(added(o0, o1)),
        forall|x: Seq<SpecOutput>| #[trigger]
            req_outs(id, ev.skip(k), tr, err, cx, x) ==> req_outs(
                id,
                ev,
                tr0,
                err,
                cx,
                added(o0, o1) + x,
            ),
        answered_outs(id, status, cx, added(o1, o2)),
        match ev[k] {
            SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => status == 501,
            SpecReqEvent::Head(SpecRequestHead::Request(r)) => !http_scheme(r.scheme) && status
                == 421,
            _ => false,
        },
    ensures
        extends(o0, o2),
        req_only(added(o0, o2)),
        no_close(added(o0, o2)),
        req_outs(id, ev, tr0, err, cx, added(o0, o2)),
        has_request(added(o0, o2)) == has_request(added(o0, o1)),
        head_req(added(o0, o2)) == head_req(added(o0, o1)),
        !no_internal(ev),
{
    lemma_answer_done(id, ev, k, tr, tr0, err, cx, status, o0, o1, o2);
    lemma_answered_shape(id, status, cx, added(o1, o2));
    lemma_req_concat(added(o0, o1), added(o1, o2), false);
    lemma_has_request_concat(added(o0, o1), added(o1, o2));
    lemma_head_req_concat(added(o0, o1), added(o1, o2));
    assert(internal_head(ev[k]));
}

/// The buffers an event's value frees when it is dropped: a request head's four strings, its field list and each
/// line's two; a CONNECT's authority; a body; a trailer list and each line's two.
pub(super) open spec fn ev_frees(e: SpecReqEvent) -> nat {
    match e {
        SpecReqEvent::Head(SpecRequestHead::Request(r)) => 5 + 2 * r.headers.len(),
        SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => 1,
        SpecReqEvent::BodyBytes(_) => 1,
        SpecReqEvent::Trailers(t) => 1 + 2 * t.len(),
        SpecReqEvent::End => 0,
    }
}

/// The buffers events free when they are dropped.
pub(super) open spec fn frees(s: Seq<SpecReqEvent>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        frees(s.drop_last()) + ev_frees(s.last())
    }
}

/// Events free at most 5 buffers each and 2 per field line they carry.
pub(super) proof fn lemma_frees(s: Seq<SpecReqEvent>)
    ensures
        frees(s) <= 5 * s.len() + 2 * request::ev_lines(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_frees(s.drop_last());
    }
}

/// The events from `k` on carry at most the lines all of them do.
pub(super) proof fn lemma_lines_suffix(s: Seq<SpecReqEvent>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        request::ev_lines(s.skip(k)) <= request::ev_lines(s),
{
    request::lemma_tally_append(s.take(k), s.skip(k));
    assert(s.take(k) + s.skip(k) =~= s);
}

/// `deliver`'s cost on an answered return at event `k`: the work so far, `extra` (the event's step, the scheme check,
/// the answer and the reversed buffer's free) and the events it drops stay within its bound. The lower bound on
/// `extra` is the catch for an early return that drops its iteration's step or a free (RCA 2026-11-21-early-return-cost).
pub(super) proof fn lemma_answered_cost(ev: Seq<SpecReqEvent>, k: int, work: nat, extra: nat)
    requires
        0 <= k < ev.len(),
        work <= 1 + request::MAX_REQ_EVENTS + 31 * k,
        c_step() + 1 <= extra <= c_step() + 20 + c_ans() + 1,
    ensures
        work + extra + frees(ev.skip(k)) <= c_dlv() * (ev.len() + 1) + 2 * request::ev_lines(ev),
{
    lemma_frees(ev.skip(k));
    lemma_lines_suffix(ev, k);
}

/// The events before `k` carry at most the lines all of them do.
pub(super) proof fn lemma_lines_prefix(s: Seq<SpecReqEvent>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        request::ev_lines(s.take(k)) <= request::ev_lines(s),
{
    request::lemma_tally_append(s.take(k), s.skip(k));
    assert(s.take(k) + s.skip(k) =~= s);
}

/// The events before `k + 1` carry the lines of those before `k` and event `k`'s.
pub(super) proof fn lemma_lines_step(s: Seq<SpecReqEvent>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        request::ev_lines(s.take(k + 1)) == request::ev_lines(s.take(k)) + request::ev_line(s[k]),
{
    assert(s.take(k + 1).drop_last() =~= s.take(k));
    assert(s.take(k + 1).last() == s[k]);
}

/// One more output that is request-only and no close keeps `req_only` and `no_close`.
pub(super) proof fn lemma_added_kept(a0: Seq<SpecOutput>, a1: Seq<SpecOutput>)
    requires
        req_only(a0),
        no_close(a0),
        a1 == a0 || (a1 == a0.push(a1.last()) && ctrl_free(a1.last()) && stop_ok(a1.last()) && body_ok(a1.last())
            && !(a1.last() is CloseConnection)),
    ensures
        req_only(a1),
        no_close(a1),
{
    if a1 != a0 {
        assert forall|i: int| 0 <= i < a1.len() implies ctrl_free(#[trigger] a1[i]) && stop_ok(a1[i]) && body_ok(
            a1[i],
        ) && !(a1[i] is CloseConnection) by {
            if i < a1.len() - 1 {
                assert(a1[i] == a0[i]);
            }
        }
    }
}

/// Outputs what the request machine's new events `evs` mean, in order; stops at a request the
/// connection answers itself (`true`). Otherwise (`false`) the outputs followed by the error's
/// outputs are `req_outs`.
pub(super) fn deliver(
    e: &mut ReqEntry,
    evs: CapVec<ReqEvent>,
    fin: bool,
    peer: Option<u64>,
    Ghost(ev): Ghost<Seq<SpecReqEvent>>,
    Ghost(err): Ghost<Option<ReqError>>,
    Ghost(cx): Ghost<Ctx>,
    out: &mut CapVec<Output>,
) -> (r: (bool, Ghost<nat>))
    requires
        old(out).wf(),
        old(out)@.len() + ev.len() + 1 <= old(out).cap(),
        evs.wf(),
        // its drop (one free and one per slot) is charged as `1 + MAX_REQ_EVENTS`
        evs.cap() <= request::MAX_REQ_EVENTS,
        ev == request::views(evs@),
        cx == (Ctx { fin, peer, send_open: old(e).send_open }),
        request::bodies_from(evs@, 0),
        old(e).id % 4 == 0,
        old(e).stream.wf(),
        old(e).rx_open,
    ensures
        final(e).id == old(e).id,
        final(e).stream == old(e).stream,
        extends(old(out)@, final(out)@),
        req_only(added(old(out)@, final(out)@)),
        no_close(added(old(out)@, final(out)@)),
        r.0 ==> req_outs(
            old(e).id,
            ev,
            fields_view(old(e).trailers@),
            err,
            cx,
            added(old(out)@, final(out)@),
        ),
        !r.0 ==> req_outs(
            old(e).id,
            ev,
            fields_view(old(e).trailers@),
            err,
            cx,
            added(old(out)@, final(out)@) + err_outs(old(e).id, err, cx),
        ),
        r.0 == !no_internal(ev),
        final(e).head == (old(e).head || has_request(added(old(out)@, final(out)@))),
        final(e).is_head == (old(e).is_head || head_req(added(old(out)@, final(out)@))),
        r.0 ==> !final(e).rx_open && !final(e).send_open && final(e).fin_seen == (old(
            e,
        ).fin_seen || fin),
        !r.0 ==> final(e).rx_open && final(e).send_open == old(e).send_open
            && final(e).fin_seen == old(e).fin_seen,
        r.1@ <= c_dlv() * (ev.len() + 1) + 2 * request::ev_lines(ev),
        final(e).trailers@.len() <= old(e).trailers@.len() + request::ev_lines(ev),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + ev.len() + (if r.0 { 1nat } else { 0nat }),
{
    let ghost id = e.id;
    let ghost o0 = out@;
    let ghost tr0 = fields_view(e.trailers@);
    let n = evs.len();
    let ghost evs0 = evs@;
    let mut evs = evs;
    // The drop of `evs` when this returns: its free and one per slot (each event is moved out, `End` left behind).
    let ghost mut work: nat = (1 + request::MAX_REQ_EVENTS) as nat;
    let mut k: usize = 0;
    proof {
        assert forall|i: int| 0 <= i < n implies (#[trigger] evs@[i])@ == ev[i] by {
            assert(request::views(evs0)[i] == evs0[i]@);
        }
        lemma_added_refl(o0);
        assert(ev.skip(0) =~= ev);
        assert forall|x: Seq<SpecOutput>| #[trigger]
            req_outs(id, ev.skip(0), tr0, err, cx, x) implies req_outs(
            id,
            ev,
            tr0,
            err,
            cx,
            added(o0, out@) + x,
        ) by {
            assert(added(o0, out@) + x =~= x);
        }
    }
    while k < n
        invariant
            k <= n,
            n == ev.len(),
            evs.wf(),
            evs@.len() == n,
            forall|i: int| k <= i < n ==> (#[trigger] evs@[i])@ == ev[i],
            forall|i: int| k <= i < n ==> request::body_nonempty(#[trigger] evs@[i]),
            extends(o0, out@),
            forall|x: Seq<SpecOutput>| #[trigger]
                req_outs(id, ev.skip(k as int), fields_view(e.trailers@), err, cx, x) ==> req_outs(
                    id,
                    ev,
                    tr0,
                    err,
                    cx,
                    added(o0, out@) + x,
                ),
            req_only(added(o0, out@)),
            no_close(added(o0, out@)),
            o0 == old(out)@,
            tr0 == fields_view(old(e).trailers@),
            id == old(e).id,
            e.id == id,
            id % 4 == 0,
            e.stream == old(e).stream,
            old(e).stream.wf(),
            e.rx_open,
            e.fin_seen == old(e).fin_seen,
            e.send_open == old(e).send_open,
            cx == (Ctx { fin, peer, send_open: old(e).send_open }),
            forall|i: int| 0 <= i < k ==> !internal_head(#[trigger] ev[i]),
            e.head == (old(e).head || has_request(added(o0, out@))),
            e.is_head == (old(e).is_head || head_req(added(o0, out@))),
            work <= 1 + request::MAX_REQ_EVENTS + 31 * k,
            e.trailers@.len() <= old(e).trailers@.len() + request::ev_lines(ev.take(k as int)),
            ev.len() == n,
            out.wf(),
            out.cap() == old(out).cap(),
            out@.len() <= o0.len() + k,
            o0.len() + n + 1 <= out.cap(),
        decreases n - k,
    {
        let ghost tr = fields_view(e.trailers@);
        let ghost o1 = out@;
        let x = evs.replace(k, ReqEvent::End);
        proof {
            assert(x@ == ev[k as int]);
            assert(request::body_nonempty(x));
        }
        // The status the connection answers this event with itself (D10), 0 for none: 501 for a CONNECT, which we do
        // not implement, and 421 for a scheme other than http/https, for which we are not an origin.
        //= https://www.rfc-editor.org/rfc/rfc9110#section-9.1
        //# An origin server that receives a
        //# request method that is unrecognized or not implemented SHOULD respond
        //# with the 501 (Not Implemented) status code.
        //= https://www.rfc-editor.org/rfc/rfc9110#section-15.5.20
        //# An origin server (or
        //# gateway acting on behalf of the origin server) sends 421 to reject a
        //# target URI that does not match an origin for which the server has
        //# been configured (Section 4.3.1) or does not match the connection
        //# context over which the request was received (Section 7.4).
        //= https://www.rfc-editor.org/rfc/rfc9110#section-7.4
        //# Unless the connection is from a trusted gateway, an origin server
        //# MUST reject a request if any scheme-specific requirements for the
        //# target URI are not met.
        let ghost mut cs: nat = 0;
        let status: u16 = match &x {
            ReqEvent::Head(RequestHead::Connect { .. }) => 501,
            ReqEvent::Head(RequestHead::Request(req)) => {
                let (http, Ghost(c)) = is_http_scheme(req.scheme.as_slice());
                proof {
                    cs = c;
                }
                if http {
                    0
                } else {
                    421
                }
            },
            _ => 0,
        };
        if status != 0 {
            let Ghost(ca) = answer(e, status, fin, peer, out);
            // This event's step, as at the loop's end, its scheme check and answer, and one more (once the reversed
            // buffer's free; kept as slack); `lemma_answered_cost` requires the step and it. The answered event and
            // those after it are dropped here, with `evs` (paid in `work` from the start).
            // c_step double-counts the push/move the answer also counts (a 6-unit split): loose by design here.
            let ghost extra: nat = c_step() + cs + ca + 1;
            proof {
                lemma_answered_ret(id, ev, k as int, tr, tr0, err, cx, status, o0, o1, out@);
                lemma_answered_cost(ev, k as int, work, extra);
                lemma_lines_prefix(ev, k as int);
            }
            return (true, Ghost(work + extra + frees(ev.skip(k as int))));
        }
        match x {
            ReqEvent::Head(RequestHead::Connect { .. }) => {
                proof {
                    assert(false);
                }
                return (false, Ghost(work));
            },
            ReqEvent::Head(RequestHead::Request(req)) => {
                e.head = true;
                let head_method: [u8; 4] = [72u8, 69u8, 65u8, 68u8];
                proof {
                    assert(head_method@ =~= lit_head_method());
                }
                let (is_hm, Ghost(ch)) = eq_bytes_w(req.method.as_slice(), &head_method);
                proof {
                    // at most c_eq·(4 + 1) = 5, against the 4-byte literal
                    assert(ch <= 5);
                    work = work + cs + ch;
                }
                e.is_head = e.is_head || is_hm;
                let w = Output::Request { stream_id: e.id, head: req };
                proof {
                    lemma_deliver(id, ev, k as int, tr, tr, tr0, err, cx, o0, o1, w);
                    lemma_has_request_push(added(o0, o1), w@);
                    lemma_head_req_push(added(o0, o1), w@);
                }
                out.push(w);
            },
            ReqEvent::Body(d) => {
                let w = Output::RequestBody { stream_id: e.id, data: d };
                proof {
                    lemma_deliver(id, ev, k as int, tr, tr, tr0, err, cx, o0, o1, w);
                    lemma_has_request_push(added(o0, o1), w@);
                    lemma_head_req_push(added(o0, o1), w@);
                }
                out.push(w);
            },
            ReqEvent::Trailers(t) => {
                e.trailers = t;
                proof {
                    let s = ev.skip(k as int);
                    assert(s[0] == ev[k as int]);
                    assert(s.skip(1) =~= ev.skip(k + 1));
                    assert forall|x: Seq<SpecOutput>| #[trigger]
                        req_outs(id, ev.skip(k + 1), fields_view(e.trailers@), err, cx, x) implies req_outs(
                        id,
                        ev,
                        tr0,
                        err,
                        cx,
                        added(o0, out@) + x,
                    ) by {
                        assert(req_outs(id, s, tr, err, cx, x));
                    }
                }
            },
            ReqEvent::End => {
                let mut t: Vec<FieldLine> = Vec::new();
                core::mem::swap(&mut t, &mut e.trailers);
                let w = Output::RequestEnd { stream_id: e.id, trailers: t };
                proof {
                    assert(fields_view(e.trailers@) =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
                    lemma_deliver(id, ev, k as int, tr, Seq::empty(), tr0, err, cx, o0, o1, w);
                    lemma_has_request_push(added(o0, o1), w@);
                    lemma_head_req_push(added(o0, o1), w@);
                }
                out.push(w);
            },
        }
        proof {
            lemma_added_kept(added(o0, o1), added(o0, out@));
            lemma_lines_step(ev, k as int);
        }
        k += 1;
        proof {
            // a request head's scheme and method checks are charged above, at most 20 + 5
            work = work + c_step();
        }
    }
    proof {
        assert(ev.skip(n as int) =~= Seq::<SpecReqEvent>::empty());
        assert(req_outs(id, ev.skip(n as int), fields_view(e.trailers@), err, cx, err_outs(id, err, cx)));
        assert(ev.take(n as int) =~= ev);
    }
    (false, Ghost(work + 1))
}

/// The cost constant of `deliver`, per event: at most 31 (an `http` scheme check 20, a HEAD method check 5, the step
/// `c_step` 6) and one spare; the drop of the event buffer (`1 + MAX_REQ_EVENTS`: its free and one per slot) fits the
/// constant term. On an answered return the dropped events (`frees`, at most 5 each plus 2 per field line) add `2·ev_lines(ev)` to the bound.
#[verifier::inline]
pub(super) open spec fn c_dlv() -> nat {
    32
}

/// `deliver`'s step per event, wherever the event's iteration ends (the loop's end or an answered return): the pop,
/// the output push and the event's move. One name for both paths, so an early return cannot drop part of it.
#[verifier::inline]
pub(super) open spec fn c_step() -> nat {
    6
}

/// Outputs what the request machine's error means (`err_outs`); `true` for a connection error.
pub(super) fn push_err(
    id: u64,
    res: &Result<(), ReqError>,
    send_open: bool,
    fin: bool,
    Ghost(cx): Ghost<Ctx>,
    out: &mut CapVec<Output>,
) -> (closing: bool)
    requires
        cx.send_open == send_open,
        cx.fin == fin,
        old(out).wf(),
        old(out)@.len() + 2 <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + 2,
        extends(old(out)@, final(out)@),
        added(old(out)@, final(out)@) == err_outs(id, request::err_of(*res), cx),
        closing == (*res matches Err(ReqError::Connection(_))),
{
    let ghost o0 = out@;
    proof {
        lemma_added_refl(o0);
    }
    match res {
        Err(ReqError::Connection(c)) => {
            let w = Output::CloseConnection { code: *c };
            out.push(w);
            proof {
                lemma_added_push(o0, o0, w);
                assert(added(o0, out@) =~= err_outs(id, request::err_of(*res), cx));
            }
            true
        },
        Err(ReqError::Stream(c)) => {
            if send_open {
                let a = Output::ResetStream { stream_id: id, code: *c };
                out.push(a);
                proof {
                    lemma_added_push(o0, o0, a);
                    assert(added(o0, out@) =~= seq![a@]);
                }
            }
            let ghost o1 = out@;
            stop(id, *c, fin, out);
            proof {
                lemma_added_trans(o0, o1, out@);
                assert(added(o0, out@) =~= err_outs(id, request::err_of(*res), cx));
            }
            false
        },
        Ok(()) => false,
    }
}

/// The request-machine error of a call, from the stream's bytes.
pub open spec fn req_err(all: Seq<u8>, fin: bool) -> Option<ReqError> {
    request::rfc_request_stream(all, fin).1
}

/// `feed_req`'s cost per byte of `d + 16`: `on_data`'s `c_req()`, `deliver`'s 2 per field line (at most 77 per byte),
/// and the constant terms (the event buffer, `c_dlv()` for each of at most 5 events, and the error's 2 outputs: 163, at
/// most 11 per byte of the 16).
#[verifier::inline]
pub(super) open spec fn c_fr() -> nat {
    82245
}

/// `feed_req`'s cost per byte held before the call: `on_data`'s `request::c_frame()` and `deliver`'s 2 per field line.
#[verifier::inline]
pub(super) open spec fn c_frb() -> nat {
    41175
}

/// What `feed_req` ensures of the entry (`e0` to `e1`) and the outputs (`o0` to `o1`), its cost aside: the machine fed
/// `data`, and the outputs what its new events and error mean (`closing`: the connection must close).
#[verifier::opaque]
pub(super) open spec fn fed_ok(
    e0: ReqEntry,
    e1: ReqEntry,
    o0: CapVec<Output>,
    o1: CapVec<Output>,
    data: Seq<u8>,
    fin: bool,
    peer: Option<u64>,
    closing: bool,
) -> bool {
    let ne = e1.stream.emitted().skip(e0.stream.emitted().len() as int);
    let err = req_err(e1.stream.all(), fin);
    &&& o1.wf()
    &&& o1.cap() == o0.cap()
    &&& o1@.len() <= o0@.len() + MAX_OUTS
    &&& extends(o0@, o1@)
    &&& e1.stream.all() == e0.stream.all() + data
    &&& e1.stream.emitted().len() >= e0.stream.emitted().len()
    &&& e1.stream.emitted().take(e0.stream.emitted().len() as int) == e0.stream.emitted()
    &&& request::concat_bodies(e1.stream.emitted()) == request::rfc_request_stream(e1.stream.all(), fin).0
    &&& req_outs(e0.id, ne, fields_view(e0.trailers@), err, Ctx { fin, peer, send_open: e0.send_open }, added(o0@, o1@))
    &&& outs_ok(added(o0@, o1@), closing)
    &&& req_only(added(o0@, o1@))
    &&& e1.fin_seen == fin
    &&& e1.rx_open == (err is None && !fin && no_internal(ne))
    &&& !closing ==> e1.send_open == (e0.send_open && err is None && no_internal(ne))
    &&& e1.head == (e0.head || has_request(added(o0@, o1@)))
    &&& e1.is_head == (e0.is_head || head_req(added(o0@, o1@)))
}

/// `fed_ok` from its parts.
pub(super) proof fn lemma_fed_ok(
    e0: ReqEntry,
    e1: ReqEntry,
    o0: CapVec<Output>,
    o1: CapVec<Output>,
    data: Seq<u8>,
    fin: bool,
    peer: Option<u64>,
    closing: bool,
)
    requires
        o1.wf(),
        o1.cap() == o0.cap(),
        o1@.len() <= o0@.len() + MAX_OUTS,
        extends(o0@, o1@),
        e1.stream.all() == e0.stream.all() + data,
        e1.stream.emitted().len() >= e0.stream.emitted().len(),
        e1.stream.emitted().take(e0.stream.emitted().len() as int) == e0.stream.emitted(),
        request::concat_bodies(e1.stream.emitted()) == request::rfc_request_stream(e1.stream.all(), fin).0,
        req_outs(
            e0.id,
            e1.stream.emitted().skip(e0.stream.emitted().len() as int),
            fields_view(e0.trailers@),
            req_err(e1.stream.all(), fin),
            Ctx { fin, peer, send_open: e0.send_open },
            added(o0@, o1@),
        ),
        outs_ok(added(o0@, o1@), closing),
        req_only(added(o0@, o1@)),
        e1.fin_seen == fin,
        e1.rx_open == (req_err(e1.stream.all(), fin) is None && !fin && no_internal(
            e1.stream.emitted().skip(e0.stream.emitted().len() as int),
        )),
        !closing ==> e1.send_open == (e0.send_open && req_err(e1.stream.all(), fin) is None && no_internal(
            e1.stream.emitted().skip(e0.stream.emitted().len() as int),
        )),
        e1.head == (e0.head || has_request(added(o0@, o1@))),
        e1.is_head == (e0.is_head || head_req(added(o0@, o1@))),
    ensures
        fed_ok(e0, e1, o0, o1, data, fin, peer, closing),
{
    hide(req_outs);
    reveal(fed_ok);
}

/// `uni_data`'s cost: the take (`ct`), `on_data` (`cu`), at most `2·d + b + 13·(h + 1) + 9` for the settings, the put
/// or the join, the boxes, the output and the dropped stream's buffers, and the `n` events' frees (`n <= d / 3 + 1`).
pub(super) proof fn lemma_uni_cost(work: nat, ct: nat, cu: nat, h: nat, d: nat, b: nat, n: nat)
    requires
        ct <= c_take() * (h + 1),
        cu <= uni::c_uni() * (d + 16) + uni::c_uni_frame() * b,
        n <= d / 3 + 1,
        work <= ct + cu + 2 * d + b + 13 * (h + 1) + 9 + n + 2 * (d / 3 + 1),
    ensures
        work <= c_ud() * (d + 16) + uni::c_uni_frame() * b + b + c_take() * (h + 1) + 13 * (h + 1),
{
}

/// What `uni_data` reads of `UniStream::on_data`'s ensures (`uni::fed`), the events buffer `e0` empty before.
pub(super) proof fn lemma_fed_facts(
    s0: UniStream,
    s1: UniStream,
    data: Seq<u8>,
    fin: bool,
    seen0: SeenUni,
    seen1: SeenUni,
    e0: CapVec<UniEvent>,
    e1: CapVec<UniEvent>,
    r: Result<(), u64>,
    cost: nat,
)
    requires
        uni::fed(s0, s1, data, fin, seen0, seen1, e0, e1, r, cost),
        e0@ == Seq::<UniEvent>::empty(),
    ensures
        s1.wf(),
        s1.done() == (r is Err || fin),
        e1.wf(),
        e1.cap() == e0.cap(),
        cost <= uni::c_uni() * (data.len() + 16) + uni::c_uni_frame() * s0.buffered(),
        2 * uni::ev_pairs(uni::views(e1@)) <= data.len() + s0.buffered(),
{
    assert(e1@.skip(0) =~= e1@);
}

/// What `uni_data` ensures, its cost aside.
#[verifier::opaque]
pub(super) open spec fn uni_done(c0: H3Conn, c1: H3Conn, o0: CapVec<Output>, o1: CapVec<Output>, id: u64, data: Seq<u8>, fin: bool) -> bool {
    &&& o1.wf()
    &&& o1.cap() == o0.cap()
    &&& o1@.len() <= o0@.len() + 1
    &&& step(c0, c1, o0@, o1@)
    &&& c1.goaways() == c0.goaways()
    &&& frame(c0, c1, Some(id))
    &&& uni_fed(c0, c1, id, data, fin, added(o0@, o1@))
    &&& c1.highest == c0.highest
}

/// `uni_data`'s ensures, its cost aside: uni stream `id`'s entry `e0` (or a fresh one) fed into `e` (`uni::fed`, its
/// events `ev1`) and its history recorded; on an error the connection closed with the error's code, else the settings
/// applied and the tables updated: `e` kept, or forgotten at its FIN.
pub(super) proof fn lemma_uni_done(
    c0: H3Conn,
    c1: H3Conn,
    o0: CapVec<Output>,
    o1: CapVec<Output>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    e0: UniEntry,
    e: UniEntry,
    ev0: CapVec<UniEvent>,
    ev1: CapVec<UniEvent>,
    r: Result<(), u64>,
    cu: nat,
)
    requires
        c0.wf(),
        !c0.closed,
        id % 4 == 2,
        c0.uni_known(id) ==> c0.uhist@[id] == uni_hist_of(e0),
        !c0.uni_known(id) ==> e0.stream.all() == Seq::<u8>::empty() && e0.stream.emitted() == Seq::<
            SpecUniEvent,
        >::empty(),
        ev0@ == Seq::<UniEvent>::empty(),
        uni::fed(e0.stream, e.stream, data, fin, c0.seen, c1.seen, ev0, ev1, r, cu),
        c1.uhist@ == c0.uhist@.insert(id, uni_hist_of(e)),
        c1.ctrl == c0.ctrl,
        c1.goaways == c0.goaways,
        c1.highest == c0.highest,
        c1.goaway == c0.goaway,
        c1.started == c0.started,
        c1.rhist == c0.rhist,
        c1.rstate == c0.rstate,
        o1.wf(),
        o1.cap() == o0.cap(),
        r is Err ==> c1.closed && c1.wf() && extends(o0@, o1@) && added(o0@, o1@) == seq![
            SpecOutput::CloseConnection { code: r->Err_0 },
        ] && c1.peer_max == c0.peer_max && c1.uset == c0.uset,
        r is Ok ==> !c1.closed && o1 == o0 && c1.peer_max == events_fs(uni::views(ev1@), c0.peer_max) && c1.uset@
            == (if fin {
            c0.uset@.remove(id)
        } else {
            c0.uset@.insert(id)
        }) && tables_ok(c1.reqs, c1.unis, c1.rhist@, c1.uhist@, c1.rstate@, c1.uset@),
    ensures
        uni_done(c0, c1, o0, o1, id, data, fin),
{
    hide(uni::rfc_uni_stream);
    reveal(uni_done);
    assert(ev1@.skip(0) =~= ev1@);
    assert(Seq::<u8>::empty() + data =~= data);
    let em0 = e0.stream.emitted();
    assert(e.stream.emitted().take(em0.len() as int) =~= em0);
    assert(e.stream.emitted().skip(em0.len() as int) =~= uni::views(ev1@));
    assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
    assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
    if r is Err {
        lemma_writes_one(SpecOutput::CloseConnection { code: r->Err_0 }, 3);
    } else {
        lemma_added_refl(o0@);
    }
}

/// `lemma_feed_cost` when the entry is put back (`cx`: the put and the new box): nothing is freed beyond a constant.
pub(super) proof fn lemma_feed_cost_put(ct: nat, cf: nat, cx: nat, h: nat, d: nat, b: nat)
    requires
        ct <= c_take() * (h + 1),
        cf <= c_fr() * (d + 16) + c_frb() * b,
        cx <= 6 * (h + 1) + 1,
    ensures
        ct + 1 + cf + cx <= c_fr() * (d + 16) + 154 * (d + 16) + c_held() * b + c_take() * (h + 1) + 13 * (h + 1) + 4,
{
}

/// A fed request entry's cost when it is dropped: the take (`ct`), the box freed, `feed_req` (`cf`), and the put or the drop (`cx`: at
/// most a join of the two halves and the frees of the entry, whose `t1` trailer lines `feed_req` bounds by the `t0` it
/// held and the call's bytes).
pub(super) proof fn lemma_feed_cost(ct: nat, cf: nat, cx: nat, h: nat, d: nat, b: nat, t0: nat, t1: nat)
    requires
        ct <= c_take() * (h + 1),
        cf <= c_fr() * (d + 16) + c_frb() * b,
        t1 <= t0 + 77 * (d + 16 + b),
        cx <= 13 * (h + 1) + 3 + 2 * t1,
    ensures
        ct + 1 + cf + cx <= c_fr() * (d + 16) + 154 * (d + 16) + c_held() * b + c_take() * (h + 1) + 13 * (h + 1) + 4
            + 2 * t0,
{
    assert(2 * t1 <= 2 * t0 + 154 * (d + 16) + 154 * b) by (nonlinear_arith)
        requires
            t1 <= t0 + 77 * (d + 16 + b),
    ;
}

/// `feed_req` with its ensures bundled (`fed_ok`), for callers that only pass them on.
pub(super) fn feed_req_ok(e: &mut ReqEntry, data: &[u8], fin: bool, peer: Option<u64>, out: &mut CapVec<Output>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        req_entry_ok(*old(e)),
        old(e).rx_open,
        old(out).wf(),
        old(out)@.len() + MAX_OUTS <= old(out).cap(),
    ensures
        fed_ok(*old(e), *final(e), *old(out), *final(out), data@, fin, peer, r.0),
        final(e).id == old(e).id,
        req_entry_ok(*final(e)),
        final(e).trailers@.len() <= old(e).trailers@.len() + 77 * (data@.len() + 16 + old(e).stream.buffered()),
        r.1@ <= c_fr() * (data@.len() + 16) + c_frb() * old(e).stream.buffered(),
{
    let (closing, Ghost(c)) = feed_req(e, data, fin, peer, out);
    proof {
        lemma_fed_ok(*old(e), *e, *old(out), *out, data@, fin, peer, closing);
    }
    (closing, Ghost(c))
}

/// A request-stream call's `step` and `frame`: its outputs are request-only (none on stream 3), it closes exactly when
/// it closed the connection, and the request state and history change only at `id`.
pub(super) proof fn lemma_req_step(c0: H3Conn, c1: H3Conn, o0: CapVec<Output>, o1: CapVec<Output>, id: u64)
    requires
        c0.wf(),
        !c0.closed,
        c1.wf(),
        extends(o0@, o1@),
        outs_ok(added(o0@, o1@), c1.closed),
        req_only(added(o0@, o1@)),
        c1.ctrl == c0.ctrl,
        c1.goaways == c0.goaways,
        c1.uset == c0.uset,
        c1.uhist == c0.uhist,
        c1.rstate@.remove(id) == c0.rstate@.remove(id),
        c1.rhist@.remove(id) == c0.rhist@.remove(id),
    ensures
        step(c0, c1, o0@, o1@),
        frame(c0, c1, Some(id)),
{
    lemma_writes_none(added(o0@, o1@), 3);
    assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
    assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
    assert forall|y: u64| y != id implies #[trigger] c1.rstate@.contains_key(y) == c0.rstate@.contains_key(y)
        && (c0.rstate@.contains_key(y) ==> c1.rstate@[y] == c0.rstate@[y]) && c1.rhist@[y] == c0.rhist@[y] by {
        assert(c1.rstate@.remove(id).contains_key(y) == c1.rstate@.contains_key(y));
        assert(c0.rstate@.remove(id).contains_key(y) == c0.rstate@.contains_key(y));
        if c0.rstate@.contains_key(y) {
            assert(c1.rstate@.remove(id)[y] == c1.rstate@[y]);
            assert(c0.rstate@.remove(id)[y] == c0.rstate@[y]);
        }
        // the history the same way (stated, so the proof does not hang on the solver's path; T21 merge drift)
        assert(c1.rhist@.remove(id)[y] == c1.rhist@[y]);
        assert(c0.rhist@.remove(id)[y] == c0.rhist@[y]);
        if c0.rhist@.contains_key(y) {
            assert(c0.rhist@.remove(id)[y] == c0.rhist@[y]);
        }
        assert(c1.rhist@.remove(id).contains_key(y) == c1.rhist@.contains_key(y));
        assert(c0.rhist@.remove(id).contains_key(y) == c0.rhist@.contains_key(y));
        if c1.rhist@.contains_key(y) {
            assert(c1.rhist@.remove(id)[y] == c1.rhist@[y]);
            assert(c0.rhist@.remove(id)[y] == c0.rhist@[y]);
        }
    }
}

/// `request_feed`'s ensures, its cost aside: request stream `id`'s entry `e0` fed into `e` (`fed_ok`), its history
/// recorded, and, unless the connection closed, the tables updated: `e` kept, or dropped once the request has ended both
/// ways.
pub(super) proof fn lemma_feed_done(
    c0: H3Conn,
    c1: H3Conn,
    o0: CapVec<Output>,
    o1: CapVec<Output>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    e0: ReqEntry,
    e: ReqEntry,
    closing: bool,
)
    requires
        c0.wf(),
        !c0.closed,
        id % 4 == 0,
        c0.req_receiving(id),
        e0.id == id,
        c0.rstate@[id] == state_of(e0),
        c0.rhist@[id] == req_hist_of(e0),
        fed_ok(e0, e, o0, o1, data, fin, c0.peer_max, closing),
        c1 == (H3Conn {
            reqs: c1.reqs,
            closed: closing,
            rhist: Ghost(c0.rhist@.insert(id, req_hist_of(e))),
            rstate: c1.rstate,
            ..c0
        }),
        closing ==> c1.rstate == c0.rstate,
        !closing ==> c1.rstate@ == if e.fin_seen && !e.send_open {
            c0.rstate@.remove(id)
        } else {
            c0.rstate@.insert(id, state_of(e))
        },
        !closing ==> tables_ok(c1.reqs, c1.unis, c1.rhist@, c1.uhist@, c1.rstate@, c1.uset@),
    ensures
        req_done(c0, c1, o0, o1, id, data, fin),
{
    reveal(fed_ok);
    reveal(req_done);
    assert(c1.rstate@.remove(id) =~= c0.rstate@.remove(id));
    assert(c1.rhist@.remove(id) =~= c0.rhist@.remove(id));
    lemma_req_step(c0, c1, o0, o1, id);
}

/// `request_data_new`'s ensures on a stream it accepts, its cost aside: a fresh entry `e0` for request stream `id` fed
/// into `e` (`fed_ok`), its history recorded, `id` accepted, and, unless the connection closed, the tables updated: `e`
/// kept, or dropped if the request has already ended both ways.
pub(super) proof fn lemma_new_done(
    c0: H3Conn,
    c1: H3Conn,
    o0: CapVec<Output>,
    o1: CapVec<Output>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    e0: ReqEntry,
    e: ReqEntry,
    closing: bool,
)
    requires
        c0.wf(),
        !c0.closed,
        id % 4 == 0,
        !c0.req_known(id),
        !rejected_id(c0, id),
        e0 == (ReqEntry {
            id,
            stream: e0.stream,
            rx_open: true,
            fin_seen: false,
            head: false,
            is_head: false,
            send_open: true,
            trailers: e0.trailers,
        }),
        e0.stream.all() == Seq::<u8>::empty(),
        e0.stream.emitted() == Seq::<SpecReqEvent>::empty(),
        e0.trailers@ == Seq::<FieldLine>::empty(),
        fed_ok(e0, e, o0, o1, data, fin, c0.peer_max, closing),
        c1 == (H3Conn {
            reqs: c1.reqs,
            closed: closing,
            highest: bump(c0.highest, id),
            rhist: Ghost(c0.rhist@.insert(id, req_hist_of(e))),
            rstate: c1.rstate,
            ..c0
        }),
        closing ==> c1.rstate == c0.rstate,
        !closing ==> c1.rstate@ == if e.fin_seen && !e.send_open {
            c0.rstate@
        } else {
            c0.rstate@.insert(id, state_of(e))
        },
        !closing ==> tables_ok(c1.reqs, c1.unis, c1.rhist@, c1.uhist@, c1.rstate@, c1.uset@),
    ensures
        req_done(c0, c1, o0, o1, id, data, fin),
{
    reveal(fed_ok);
    reveal(req_done);
    assert(c1.rstate@.remove(id) =~= c0.rstate@.remove(id));
    assert(c1.rhist@.remove(id) =~= c0.rhist@.remove(id));
    lemma_req_step(c0, c1, o0, o1, id);
    assert(Seq::<u8>::empty() + data =~= data);
    assert(fields_view(e0.trailers@) =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
}

/// Feeds `data` to the request machine of `e` and outputs what its events and error mean.
/// Returns whether the connection must close (the last output is then CloseConnection).
pub(super) fn feed_req(e: &mut ReqEntry, data: &[u8], fin: bool, peer: Option<u64>, out: &mut CapVec<Output>) -> (r: (bool, Ghost<nat>))
    requires
        req_entry_ok(*old(e)),
        old(e).rx_open,
        old(out).wf(),
        old(out)@.len() + MAX_OUTS <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + MAX_OUTS,
        extends(old(out)@, final(out)@),
        final(e).stream.all() == old(e).stream.all() + data@,
        final(e).stream.emitted().len() >= old(e).stream.emitted().len(),
        final(e).stream.emitted().take(old(e).stream.emitted().len() as int) == old(e).stream.emitted(),
        request::concat_bodies(final(e).stream.emitted()) == request::rfc_request_stream(
            final(e).stream.all(),
            fin,
        ).0,
        req_outs(
            old(e).id,
            final(e).stream.emitted().skip(old(e).stream.emitted().len() as int),
            fields_view(old(e).trailers@),
            req_err(final(e).stream.all(), fin),
            Ctx { fin, peer, send_open: old(e).send_open },
            added(old(out)@, final(out)@),
        ),
        outs_ok(added(old(out)@, final(out)@), r.0),
        req_only(added(old(out)@, final(out)@)),
        final(e).fin_seen == fin,
        final(e).rx_open == (req_err(final(e).stream.all(), fin) is None && !fin && no_internal(
            final(e).stream.emitted().skip(old(e).stream.emitted().len() as int),
        )),
        !r.0 ==> final(e).send_open == (old(e).send_open && req_err(final(e).stream.all(), fin)
            is None && no_internal(final(e).stream.emitted().skip(old(e).stream.emitted().len() as int))),
        final(e).head == (old(e).head || has_request(added(old(out)@, final(out)@))),
        final(e).is_head == (old(e).is_head || head_req(added(old(out)@, final(out)@))),
        final(e).id == old(e).id,
        req_entry_ok(*final(e)),
        final(e).trailers@.len() <= old(e).trailers@.len() + 77 * (data@.len() + 16 + old(e).stream.buffered()),
        r.1@ <= c_fr() * (data@.len() + 16) + c_frb() * old(e).stream.buffered(),
{
    hide(request::rfc_req);
    let ghost id = e.id;
    let ghost o0 = out@;
    let ghost em0 = e.stream.emitted();
    let ghost so = e.send_open;
    let ghost b0 = e.stream.buffered();
    // The event buffer's allocation and its `MAX_REQ_EVENTS` slot writes (`deliver` pays its drop).
    let ghost mut work: nat = (1 + MAX_REQ_EVENTS) as nat;
    let mut evs: CapVec<ReqEvent> = CapVec::new(MAX_REQ_EVENTS);
    let (res, Ghost(cr)) = e.stream.on_data(data, fin, &mut evs);
    proof {
        work = work + cr;
        assert(evs@.skip(0) =~= evs@);
        assert(e.stream.emitted().skip(em0.len() as int) =~= request::views(evs@));
        assert(e.stream.emitted().take(em0.len() as int) =~= em0);
    }
    let ghost err = request::err_of(res);
    let ghost cx = Ctx { fin, peer, send_open: e.send_open };
    let ghost evv = request::views(evs@);
    let (answered, Ghost(cd)) = deliver(e, evs, fin, peer, Ghost(evv), Ghost(err), Ghost(cx), out);
    proof {
        work = work + cd;
        assert(c_dlv() * (evv.len() + 1) <= 160);
    }
    if answered {
        proof {
            lemma_added_refl(out@);
            lemma_req_concat(added(o0, out@), Seq::empty(), false);
            assert(added(o0, out@) + Seq::<SpecOutput>::empty() =~= added(o0, out@));
        }
        return (false, Ghost(work));
    }
    let ghost o2 = out@;
    let closing = push_err(e.id, &res, e.send_open, fin, Ghost(cx), out);
    proof {
        // `push_err`'s outputs, at most 2.
        work = work + 2;
    }
    match res {
        Err(_) => {
            e.rx_open = false;
            e.send_open = false;
        },
        Ok(()) => {
            if fin {
                e.rx_open = false;
            }
        },
    }
    e.fin_seen = fin;
    proof {
        lemma_added_trans(o0, o2, out@);
        lemma_err_outs_shape(id, err, cx);
        lemma_req_concat(added(o0, o2), added(o2, out@), closing);
        assert(!has_request(added(o2, out@))) by {
            if has_request(added(o2, out@)) {
                let i = choose|i: int| 0 <= i < added(o2, out@).len() && (#[trigger] added(o2, out@)[i]) is Request;
                if let Some(ReqError::Stream(c)) = err {
                    let a = if cx.send_open { seq![SpecOutput::ResetStream { stream_id: id, code: c }] } else { Seq::<SpecOutput>::empty() };
                    let b = stop_outs(id, c, fin);
                    if i < a.len() { assert((a + b)[i] == a[i]); } else { assert((a + b)[i] == b[i - a.len()]); }
                }
            }
        }
        lemma_has_request_concat(added(o0, o2), added(o2, out@));
        lemma_head_req_concat(added(o0, o2), added(o2, out@));
    }
    (closing, Ghost(work))
}


// =============================================================================
// The budget forms (FD-7): each fn above that returns a `Ghost<nat>` cost, with its cost taken from the budget.
// =============================================================================
/// `answer_frame` on the Budget API.
pub(super) fn answer_frame_b(status: u16, Tracked(bud): Tracked<&mut Budget>) -> (r: Vec<u8>)
    requires
        status == 501 || status == 421,
        old(bud).n() >= 21,
    ensures
        response_wire(r@, empty_response(status)),
        old(bud).n() - final(bud).n() <= 21,
{
    if status == 421 {
        // The allocation and its 6 zero-filled bytes (ruling R8).
        tick(Tracked(bud), 7);
        let mut d: CapVec<u8> = CapVec::new(6);
        let _ = d.push_slice_b(&ANSWER_421, Tracked(bud));
        proof {
            lemma_answer_421();
        }
        d.into_vec()
    } else {
        // The allocation and its 10 zero-filled bytes (ruling R8).
        tick(Tracked(bud), 11);
        let mut d: CapVec<u8> = CapVec::new(10);
        let _ = d.push_slice_b(&ANSWER_501, Tracked(bud));
        proof {
            lemma_answer_501();
        }
        d.into_vec()
    }
}

/// `answer` on the Budget API.
pub(super) fn answer_b(
    e: &mut ReqEntry,
    status: u16,
    fin: bool,
    peer: Option<u64>,
    out: &mut CapVec<Output>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(bud).n() >= c_ans(),
        old(e).id % 4 == 0,
        old(e).stream.wf(),
        status == 501 || status == 421,
        old(out).wf(),
        old(out)@.len() + 2 <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + 2,
        old(bud).n() - final(bud).n() <= c_ans(),
        extends(old(out)@, final(out)@),
        answered_outs(
            old(e).id,
            status,
            Ctx { fin, peer, send_open: old(e).send_open },
            added(old(out)@, final(out)@),
        ),
        final(e).id == old(e).id,
        final(e).stream == old(e).stream,
        final(e).trailers == old(e).trailers,
        final(e).head == old(e).head,
        final(e).is_head == old(e).is_head,
        !final(e).rx_open && !final(e).send_open,
        final(e).fin_seen == (old(e).fin_seen || fin),
{
    hide(response_wire);
    let ghost o0 = out@;
    // One unit per output pushed (at most 2), and the limit comparison.
    tick(Tracked(bud), 3);
    proof {
        lemma_added_refl(o0);
        lemma_status_size(status);
    }
    if e.send_open {
        //= https://www.rfc-editor.org/rfc/rfc9114#section-4.2.2
        //# An implementation that
        //# has received this parameter SHOULD NOT send an HTTP message header
        //# that exceeds the indicated size, as the peer will likely refuse to
        //# process it.
        // The section is `:status` and 3 digits: 7 + 3 + 32 = 42 (`lemma_status_size`).
        let fits = match peer {
            None => true,
            Some(l) => 42 <= l,
        };
        if fits {
            let data = answer_frame_b(status, Tracked(bud));
            let w = Output::StreamWrite { stream_id: e.id, data, fin: true };
            out.push(w);
            proof {
                lemma_one_write(o0, out@, w, e.id, empty_response(status));
            }
            let ghost o1 = out@;
            stop(e.id, H3_NO_ERROR, fin, out);
            proof {
                lemma_added_trans(o0, o1, out@);
                assert(added(o0, out@).take(1) =~= added(o0, o1));
                assert(added(o0, out@).skip(1) =~= added(o1, out@));
            }
        } else {
            reject(e.id, fin, out);
        }
    } else {
        stop(e.id, H3_NO_ERROR, fin, out);
    }
    e.rx_open = false;
    e.send_open = false;
    e.fin_seen = e.fin_seen || fin;
}

/// Charges the buffers event `x` frees when it is dropped (`ev_frees`), two ticks per field line so no sum overflows.
pub(super) fn ev_frees_b(x: &ReqEvent, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= ev_frees(x@),
    ensures
        old(bud).n() - final(bud).n() == ev_frees(x@),
{
    match x {
        ReqEvent::Head(RequestHead::Request(r)) => {
            tick(Tracked(bud), 5);
            let n = r.headers.len() as u64;
            if n > 0 {
                tick(Tracked(bud), n);
                tick(Tracked(bud), n);
            }
        },
        ReqEvent::Head(RequestHead::Connect { .. }) => {
            tick(Tracked(bud), 1);
        },
        ReqEvent::Body(_) => {
            tick(Tracked(bud), 1);
        },
        ReqEvent::Trailers(t) => {
            tick(Tracked(bud), 1);
            let n = t.len() as u64;
            if n > 0 {
                tick(Tracked(bud), n);
                tick(Tracked(bud), n);
            }
        },
        ReqEvent::End => {},
    }
}

/// A prefix of events frees at most what all of them do.
pub(super) proof fn lemma_frees_take(s: Seq<SpecReqEvent>, j: int)
    requires
        0 <= j <= s.len(),
    ensures
        frees(s.take(j)) <= frees(s),
    decreases s.len(),
{
    if j < s.len() {
        lemma_frees_take(s.drop_last(), j);
        assert(s.drop_last().take(j) =~= s.take(j));
    } else {
        assert(s.take(j) =~= s);
    }
}

/// `deliver_b`'s answered return drops the answered event `x` (event `k`) and the events after it, which `evs` still
/// holds: their frees and one unit per later slot visited.
pub(super) fn drop_rest_b(
    x: &ReqEvent,
    evs: &CapVec<ReqEvent>,
    k: usize,
    Ghost(ev): Ghost<Seq<SpecReqEvent>>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        evs.wf(),
        k < evs@.len() == ev.len(),
        x@ == ev[k as int],
        forall|i: int| k < i < ev.len() ==> (#[trigger] evs@[i])@ == ev[i],
        old(bud).n() >= (ev.len() - k - 1) + frees(ev.skip(k as int)),
    ensures
        old(bud).n() - final(bud).n() <= (ev.len() - k - 1) + frees(ev.skip(k as int)),
{
    let ghost b0 = bud.n();
    let ghost s = ev.skip(k as int);
    let n = evs.len();
    proof {
        assert(s.take(1).drop_last() =~= Seq::<SpecReqEvent>::empty());
        assert(s.take(1).last() == ev[k as int]);
        assert(frees(s.take(1)) == ev_frees(ev[k as int])) by {
            reveal_with_fuel(frees, 2);
        }
        lemma_frees_take(s, 1);
    }
    ev_frees_b(x, Tracked(bud));
    let mut i: usize = k + 1;
    while i < n
        invariant
            evs.wf(),
            n == evs@.len() == ev.len(),
            k < i <= n,
            s == ev.skip(k as int),
            forall|j: int| k < j < ev.len() ==> (#[trigger] evs@[j])@ == ev[j],
            b0 >= (ev.len() - k - 1) + frees(s),
            b0 - bud.n() == (i - k - 1) + frees(s.take(i - k)),
        decreases n - i,
    {
        proof {
            assert(s.take(i + 1 - k).drop_last() =~= s.take(i - k));
            assert(s.take(i + 1 - k).last() == ev[i as int]);
            lemma_frees_take(s, i + 1 - k);
        }
        // This slot's visit.
        tick(Tracked(bud), 1);
        ev_frees_b(evs.index(i), Tracked(bud));
        i += 1;
    }
    proof {
        assert(s.take(n - k) =~= s);
    }
}

/// `deliver_b`'s cost on an answered return at event `k`: the work before event `k`, its step, scheme check, answer and
/// one spare, and `drop_rest_b` stay within `deliver`'s bound.
pub(super) proof fn lemma_answered_cost_b(ev: Seq<SpecReqEvent>, k: int)
    requires
        0 <= k < ev.len(),
    ensures
        1 + request::MAX_REQ_EVENTS + 31 * k + c_step() + 20 + c_ans() + 1 + (ev.len() - k - 1) + frees(ev.skip(k))
            <= c_dlv() * (ev.len() + 1) + 2 * request::ev_lines(ev),
{
    lemma_frees(ev.skip(k));
    lemma_lines_suffix(ev, k);
}

/// `deliver` on the Budget API.
pub(super) fn deliver_b(
    e: &mut ReqEntry,
    evs: CapVec<ReqEvent>,
    fin: bool,
    peer: Option<u64>,
    Ghost(ev): Ghost<Seq<SpecReqEvent>>,
    Ghost(err): Ghost<Option<ReqError>>,
    Ghost(cx): Ghost<Ctx>,
    out: &mut CapVec<Output>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: bool)
    requires
        old(bud).n() >= c_dlv() * (ev.len() + 1) + 2 * request::ev_lines(ev),
        old(out).wf(),
        old(out)@.len() + ev.len() + 1 <= old(out).cap(),
        evs.wf(),
        // its drop (one free and one per slot) is charged as `1 + MAX_REQ_EVENTS`
        evs.cap() <= request::MAX_REQ_EVENTS,
        ev == request::views(evs@),
        cx == (Ctx { fin, peer, send_open: old(e).send_open }),
        request::bodies_from(evs@, 0),
        old(e).id % 4 == 0,
        old(e).stream.wf(),
        old(e).rx_open,
    ensures
        final(e).id == old(e).id,
        final(e).stream == old(e).stream,
        extends(old(out)@, final(out)@),
        req_only(added(old(out)@, final(out)@)),
        no_close(added(old(out)@, final(out)@)),
        r ==> req_outs(
            old(e).id,
            ev,
            fields_view(old(e).trailers@),
            err,
            cx,
            added(old(out)@, final(out)@),
        ),
        !r ==> req_outs(
            old(e).id,
            ev,
            fields_view(old(e).trailers@),
            err,
            cx,
            added(old(out)@, final(out)@) + err_outs(old(e).id, err, cx),
        ),
        r == !no_internal(ev),
        final(e).head == (old(e).head || has_request(added(old(out)@, final(out)@))),
        final(e).is_head == (old(e).is_head || head_req(added(old(out)@, final(out)@))),
        r ==> !final(e).rx_open && !final(e).send_open && final(e).fin_seen == (old(
            e,
        ).fin_seen || fin),
        !r ==> final(e).rx_open && final(e).send_open == old(e).send_open
            && final(e).fin_seen == old(e).fin_seen,
        old(bud).n() - final(bud).n() <= c_dlv() * (ev.len() + 1) + 2 * request::ev_lines(ev),
        final(e).trailers@.len() <= old(e).trailers@.len() + request::ev_lines(ev),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + ev.len() + (if r { 1nat } else { 0nat }),
{
    let ghost id = e.id;
    let ghost o0 = out@;
    let ghost tr0 = fields_view(e.trailers@);
    let ghost b0 = bud.n();
    let n = evs.len();
    let ghost evs0 = evs@;
    let mut evs = evs;
    // The drop of `evs` when this returns: its free and one per slot (each event is moved out, `End` left behind).
    tick(Tracked(bud), (1 + MAX_REQ_EVENTS) as u64);
    let mut k: usize = 0;
    proof {
        assert forall|i: int| 0 <= i < n implies (#[trigger] evs@[i])@ == ev[i] by {
            assert(request::views(evs0)[i] == evs0[i]@);
        }
        lemma_added_refl(o0);
        assert(ev.skip(0) =~= ev);
        assert forall|x: Seq<SpecOutput>| #[trigger]
            req_outs(id, ev.skip(0), tr0, err, cx, x) implies req_outs(
            id,
            ev,
            tr0,
            err,
            cx,
            added(o0, out@) + x,
        ) by {
            assert(added(o0, out@) + x =~= x);
        }
    }
    while k < n
        invariant
            k <= n,
            n == ev.len(),
            evs.wf(),
            evs@.len() == n,
            forall|i: int| k <= i < n ==> (#[trigger] evs@[i])@ == ev[i],
            forall|i: int| k <= i < n ==> request::body_nonempty(#[trigger] evs@[i]),
            extends(o0, out@),
            forall|x: Seq<SpecOutput>| #[trigger]
                req_outs(id, ev.skip(k as int), fields_view(e.trailers@), err, cx, x) ==> req_outs(
                    id,
                    ev,
                    tr0,
                    err,
                    cx,
                    added(o0, out@) + x,
                ),
            req_only(added(o0, out@)),
            no_close(added(o0, out@)),
            o0 == old(out)@,
            tr0 == fields_view(old(e).trailers@),
            id == old(e).id,
            e.id == id,
            id % 4 == 0,
            e.stream == old(e).stream,
            old(e).stream.wf(),
            e.rx_open,
            e.fin_seen == old(e).fin_seen,
            e.send_open == old(e).send_open,
            cx == (Ctx { fin, peer, send_open: old(e).send_open }),
            forall|i: int| 0 <= i < k ==> !internal_head(#[trigger] ev[i]),
            e.head == (old(e).head || has_request(added(o0, out@))),
            e.is_head == (old(e).is_head || head_req(added(o0, out@))),
            b0 == old(bud).n(),
            b0 >= c_dlv() * (ev.len() + 1) + 2 * request::ev_lines(ev),
            b0 - bud.n() <= 1 + request::MAX_REQ_EVENTS + 31 * k,
            e.trailers@.len() <= old(e).trailers@.len() + request::ev_lines(ev.take(k as int)),
            ev.len() == n,
            out.wf(),
            out.cap() == old(out).cap(),
            out@.len() <= o0.len() + k,
            o0.len() + n + 1 <= out.cap(),
        decreases n - k,
    {
        let ghost tr = fields_view(e.trailers@);
        let ghost o1 = out@;
        let ghost bk = bud.n();
        // This event's step, wherever its iteration ends (the loop's end or an answered return): the pop, the output
        // push and the event's move.
        tick(Tracked(bud), 6);
        let x = evs.replace(k, ReqEvent::End);
        proof {
            assert(x@ == ev[k as int]);
            assert(request::body_nonempty(x));
        }
        // The status the connection answers this event with itself (D10), 0 for none: 501 for a CONNECT, which we do
        // not implement, and 421 for a scheme other than http/https, for which we are not an origin.
        //= https://www.rfc-editor.org/rfc/rfc9110#section-9.1
        //# An origin server that receives a
        //# request method that is unrecognized or not implemented SHOULD respond
        //# with the 501 (Not Implemented) status code.
        //= https://www.rfc-editor.org/rfc/rfc9110#section-15.5.20
        //# An origin server (or
        //# gateway acting on behalf of the origin server) sends 421 to reject a
        //# target URI that does not match an origin for which the server has
        //# been configured (Section 4.3.1) or does not match the connection
        //# context over which the request was received (Section 7.4).
        //= https://www.rfc-editor.org/rfc/rfc9110#section-7.4
        //# Unless the connection is from a trusted gateway, an origin server
        //# MUST reject a request if any scheme-specific requirements for the
        //# target URI are not met.
        let status: u16 = match &x {
            ReqEvent::Head(RequestHead::Connect { .. }) => 501,
            ReqEvent::Head(RequestHead::Request(req)) => {
                let http = is_http_scheme_b(req.scheme.as_slice(), Tracked(bud));
                if http {
                    0
                } else {
                    421
                }
            },
            _ => 0,
        };
        proof {
            assert(bk - bud.n() <= c_step() + 20);
        }
        if status != 0 {
            answer_b(e, status, fin, peer, out, Tracked(bud));
            // One more (once the reversed buffer's free; kept as slack).
            tick(Tracked(bud), 1);
            let ghost bd = bud.n();
            proof {
                lemma_answered_ret(id, ev, k as int, tr, tr0, err, cx, status, o0, o1, out@);
                lemma_answered_cost_b(ev, k as int);
                lemma_lines_prefix(ev, k as int);
                assert(b0 - bd <= 1 + request::MAX_REQ_EVENTS + 31 * k + c_step() + 20 + c_ans() + 1);
            }
            // The answered event and those after it are dropped here, with `evs`.
            drop_rest_b(&x, &evs, k, Ghost(ev), Tracked(bud));
            proof {
                assert(bd - bud.n() <= (ev.len() - k - 1) + frees(ev.skip(k as int)));
            }
            return true;
        }
        match x {
            ReqEvent::Head(RequestHead::Connect { .. }) => {
                proof {
                    assert(false);
                }
                return false;
            },
            ReqEvent::Head(RequestHead::Request(req)) => {
                e.head = true;
                let head_method: [u8; 4] = [72u8, 69u8, 65u8, 68u8];
                proof {
                    assert(head_method@ =~= lit_head_method());
                }
                // at most c_eq·(4 + 1) = 5, against the 4-byte literal
                let is_hm = eq_bytes_w_b(req.method.as_slice(), &head_method, Tracked(bud));
                e.is_head = e.is_head || is_hm;
                let w = Output::Request { stream_id: e.id, head: req };
                proof {
                    lemma_deliver(id, ev, k as int, tr, tr, tr0, err, cx, o0, o1, w);
                    lemma_has_request_push(added(o0, o1), w@);
                    lemma_head_req_push(added(o0, o1), w@);
                }
                out.push(w);
            },
            ReqEvent::Body(d) => {
                let w = Output::RequestBody { stream_id: e.id, data: d };
                proof {
                    lemma_deliver(id, ev, k as int, tr, tr, tr0, err, cx, o0, o1, w);
                    lemma_has_request_push(added(o0, o1), w@);
                    lemma_head_req_push(added(o0, o1), w@);
                }
                out.push(w);
            },
            ReqEvent::Trailers(t) => {
                e.trailers = t;
                proof {
                    let s = ev.skip(k as int);
                    assert(s[0] == ev[k as int]);
                    assert(s.skip(1) =~= ev.skip(k + 1));
                    assert forall|x: Seq<SpecOutput>| #[trigger]
                        req_outs(id, ev.skip(k + 1), fields_view(e.trailers@), err, cx, x) implies req_outs(
                        id,
                        ev,
                        tr0,
                        err,
                        cx,
                        added(o0, out@) + x,
                    ) by {
                        assert(req_outs(id, s, tr, err, cx, x));
                    }
                }
            },
            ReqEvent::End => {
                let mut t: Vec<FieldLine> = Vec::new();
                core::mem::swap(&mut t, &mut e.trailers);
                let w = Output::RequestEnd { stream_id: e.id, trailers: t };
                proof {
                    assert(fields_view(e.trailers@) =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
                    lemma_deliver(id, ev, k as int, tr, Seq::empty(), tr0, err, cx, o0, o1, w);
                    lemma_has_request_push(added(o0, o1), w@);
                    lemma_head_req_push(added(o0, o1), w@);
                }
                out.push(w);
            },
        }
        proof {
            lemma_added_kept(added(o0, o1), added(o0, out@));
            lemma_lines_step(ev, k as int);
            // a request head's scheme and method checks, at most 20 + 5, beside the step
            assert(bk - bud.n() <= 31);
        }
        k += 1;
    }
    proof {
        assert(ev.skip(n as int) =~= Seq::<SpecReqEvent>::empty());
        assert(req_outs(id, ev.skip(n as int), fields_view(e.trailers@), err, cx, err_outs(id, err, cx)));
        assert(ev.take(n as int) =~= ev);
    }
    // The reversed buffer's free (kept as in `deliver`).
    tick(Tracked(bud), 1);
    false
}

/// `feed_req_ok` on the Budget API.
pub(super) fn feed_req_ok_b(
    e: &mut ReqEntry,
    data: &[u8],
    fin: bool,
    peer: Option<u64>,
    out: &mut CapVec<Output>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: bool)
    requires
        old(bud).n() >= c_fr() * (data@.len() + 16) + c_frb() * old(e).stream.buffered(),
        req_entry_ok(*old(e)),
        old(e).rx_open,
        old(out).wf(),
        old(out)@.len() + MAX_OUTS <= old(out).cap(),
    ensures
        fed_ok(*old(e), *final(e), *old(out), *final(out), data@, fin, peer, r),
        final(e).id == old(e).id,
        req_entry_ok(*final(e)),
        final(e).trailers@.len() <= old(e).trailers@.len() + 77 * (data@.len() + 16 + old(e).stream.buffered()),
        old(bud).n() - final(bud).n() <= c_fr() * (data@.len() + 16) + c_frb() * old(e).stream.buffered(),
{
    let closing = feed_req_b(e, data, fin, peer, out, Tracked(bud));
    proof {
        lemma_fed_ok(*old(e), *e, *old(out), *out, data@, fin, peer, closing);
    }
    closing
}

/// `feed_req` on the Budget API.
pub(super) fn feed_req_b(
    e: &mut ReqEntry,
    data: &[u8],
    fin: bool,
    peer: Option<u64>,
    out: &mut CapVec<Output>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: bool)
    requires
        old(bud).n() >= c_fr() * (data@.len() + 16) + c_frb() * old(e).stream.buffered(),
        req_entry_ok(*old(e)),
        old(e).rx_open,
        old(out).wf(),
        old(out)@.len() + MAX_OUTS <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + MAX_OUTS,
        extends(old(out)@, final(out)@),
        final(e).stream.all() == old(e).stream.all() + data@,
        final(e).stream.emitted().len() >= old(e).stream.emitted().len(),
        final(e).stream.emitted().take(old(e).stream.emitted().len() as int) == old(e).stream.emitted(),
        request::concat_bodies(final(e).stream.emitted()) == request::rfc_request_stream(
            final(e).stream.all(),
            fin,
        ).0,
        req_outs(
            old(e).id,
            final(e).stream.emitted().skip(old(e).stream.emitted().len() as int),
            fields_view(old(e).trailers@),
            req_err(final(e).stream.all(), fin),
            Ctx { fin, peer, send_open: old(e).send_open },
            added(old(out)@, final(out)@),
        ),
        outs_ok(added(old(out)@, final(out)@), r),
        req_only(added(old(out)@, final(out)@)),
        final(e).fin_seen == fin,
        final(e).rx_open == (req_err(final(e).stream.all(), fin) is None && !fin && no_internal(
            final(e).stream.emitted().skip(old(e).stream.emitted().len() as int),
        )),
        !r ==> final(e).send_open == (old(e).send_open && req_err(final(e).stream.all(), fin)
            is None && no_internal(final(e).stream.emitted().skip(old(e).stream.emitted().len() as int))),
        final(e).head == (old(e).head || has_request(added(old(out)@, final(out)@))),
        final(e).is_head == (old(e).is_head || head_req(added(old(out)@, final(out)@))),
        final(e).id == old(e).id,
        req_entry_ok(*final(e)),
        final(e).trailers@.len() <= old(e).trailers@.len() + 77 * (data@.len() + 16 + old(e).stream.buffered()),
        old(bud).n() - final(bud).n() <= c_fr() * (data@.len() + 16) + c_frb() * old(e).stream.buffered(),
{
    hide(request::rfc_req);
    let ghost id = e.id;
    let ghost o0 = out@;
    let ghost em0 = e.stream.emitted();
    let ghost so = e.send_open;
    let ghost b0 = e.stream.buffered();
    let ghost n0 = bud.n();
    // The event buffer's allocation and its `MAX_REQ_EVENTS` slot writes (`deliver_b` pays its drop).
    tick(Tracked(bud), (1 + MAX_REQ_EVENTS) as u64);
    let mut evs: CapVec<ReqEvent> = CapVec::new(MAX_REQ_EVENTS);
    let res = e.stream.on_data_b(data, fin, &mut evs, Tracked(bud));
    proof {
        assert(evs@.skip(0) =~= evs@);
        assert(e.stream.emitted().skip(em0.len() as int) =~= request::views(evs@));
        assert(e.stream.emitted().take(em0.len() as int) =~= em0);
    }
    let ghost err = request::err_of(res);
    let ghost cx = Ctx { fin, peer, send_open: e.send_open };
    let ghost evv = request::views(evs@);
    proof {
        assert(c_dlv() * (evv.len() + 1) <= 160);
    }
    let answered = deliver_b(e, evs, fin, peer, Ghost(evv), Ghost(err), Ghost(cx), out, Tracked(bud));
    if answered {
        proof {
            lemma_added_refl(out@);
            lemma_req_concat(added(o0, out@), Seq::empty(), false);
            assert(added(o0, out@) + Seq::<SpecOutput>::empty() =~= added(o0, out@));
        }
        return false;
    }
    let ghost o2 = out@;
    let closing = push_err(e.id, &res, e.send_open, fin, Ghost(cx), out);
    // `push_err`'s outputs, at most 2.
    tick(Tracked(bud), 2);
    match res {
        Err(_) => {
            e.rx_open = false;
            e.send_open = false;
        },
        Ok(()) => {
            if fin {
                e.rx_open = false;
            }
        },
    }
    e.fin_seen = fin;
    proof {
        lemma_added_trans(o0, o2, out@);
        lemma_err_outs_shape(id, err, cx);
        lemma_req_concat(added(o0, o2), added(o2, out@), closing);
        assert(!has_request(added(o2, out@))) by {
            if has_request(added(o2, out@)) {
                let i = choose|i: int| 0 <= i < added(o2, out@).len() && (#[trigger] added(o2, out@)[i]) is Request;
                if let Some(ReqError::Stream(c)) = err {
                    let a = if cx.send_open { seq![SpecOutput::ResetStream { stream_id: id, code: c }] } else { Seq::<SpecOutput>::empty() };
                    let b = stop_outs(id, c, fin);
                    if i < a.len() { assert((a + b)[i] == a[i]); } else { assert((a + b)[i] == b[i - a.len()]); }
                }
            }
        }
        lemma_has_request_concat(added(o0, o2), added(o2, out@));
        lemma_head_req_concat(added(o0, o2), added(o2, out@));
    }
    closing
}


} // verus!
