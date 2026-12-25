//! Feeding a stream machine: answers, deliveries, the per-stream feed calls.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
use super::*;
use byteq::budget::{tick, Budget};

verus! {


/// The outputs one input call (`on_stream_data`, `on_stream_reset`, `on_stop_sending`) adds at most: on a request
/// stream, one per event (at most `MAX_REQ_EVENTS`), then an answer's write and STOP_SENDING in place of its event, or
/// a stream error's reset and STOP_SENDING (`feed_req`); a close or a reset elsewhere is one. `MAX_REQ_EVENTS + 2`,
/// proved sufficient by the entry points' ensures (5 fails `feed_req`'s).
pub const MAX_OUTS: usize = 6;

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

pub(super) proof fn lemma_err_outs_shape(id: u64, e: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        id % 4 == 0,
        err_outs(id, e, cx, o),
    ensures
        req_only(o),
        outs_ok(o, e matches Some(ReqError::Connection(_))),
        !has_request(o),
        !head_req(o),
{
    if e == Some(ReqError::HeadTooLarge) {
        lemma_answered_shape(id, 431, cx, o);
        lemma_req_concat(o, Seq::empty(), false);
        assert(o + Seq::<SpecOutput>::empty() =~= o);
    }
    if let Some(ReqError::Stream(c)) = e {
        let a = if cx.send_open {
            seq![SpecOutput::ResetStream { stream_id: id, code: c }]
        } else {
            Seq::<SpecOutput>::empty()
        };
        let b = stop_outs(id, c, cx.fin);
        assert forall|i: int| 0 <= i < (a + b).len() implies !((#[trigger] (a + b)[i]) is CloseConnection) && ctrl_free((a + b)[i]) && stop_ok((a + b)[i]) && ctrl_open((a + b)[i]) && body_ok((a + b)[i]) && !((a + b)[i] is Request) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
    }
    assert(!has_request(o));
    if head_req(o) {
        let i = choose|i: int| 0 <= i < o.len() && is_head_request(#[trigger] o[i]);
        assert(o[i] is Request);
    }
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


/// Outputs what the request machine's error means (`err_outs`), a 431 aside; `true` for a connection error.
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
        !(*res matches Err(ReqError::HeadTooLarge)),
        old(out).wf(),
        old(out)@.len() + 2 <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + 2,
        extends(old(out)@, final(out)@),
        err_outs(id, request::err_of(*res), cx, added(old(out)@, final(out)@)),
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
                assert(added(o0, out@) =~= seq![w@]);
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
                assert(added(o0, out@) =~= abort_outs(id, *c, cx));
            }
            false
        },
        // A header section over our limit is answered, not reset (`fed_tail_b`).
        Err(ReqError::HeadTooLarge) => false,
        Ok(()) => false,
    }
}

/// The request-machine error of a call, from the stream's bytes.
pub open spec fn req_err(all: Seq<u8>, fin: bool) -> Option<ReqError> {
    request::rfc_request_stream(all, fin).1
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

/// `uni_data`'s ensures, its cost aside: uni stream `id`'s entry `e0` (or a fresh one) fed into `e` (`uni_tok::fed`,
/// its events `ev1`) and its history recorded; on an error the connection closed with the error's code and the stream
/// forgotten, else the settings applied and the tables updated: `e` kept, or forgotten at its FIN.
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
    ev0: CapVec<UniTokEvent>,
    ev1: CapVec<UniTokEvent>,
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
        ev0@ == Seq::<UniTokEvent>::empty(),
        uni_tok::fed(e0.stream, e.stream, data, fin, c0.seen, c1.seen, ev0, ev1, r, cu),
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
        ] && c1.peer_max == c0.peer_max && c1.uset@ == c0.uset@.remove(id),
        r is Ok ==> !c1.closed && o1 == o0 && c1.peer_max == events_fs(uni_tok::views(ev1@), c0.peer_max) && c1.uset@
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
    assert(e.stream.emitted().skip(em0.len() as int) =~= uni_tok::views(ev1@));
    assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
    assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
    if r is Err {
        lemma_writes_one(SpecOutput::CloseConnection { code: r->Err_0 }, 3);
    } else {
        lemma_added_refl(o0@);
    }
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
        c1.rstate@ == if e.fin_seen && !e.send_open {
            c0.rstate@.remove(id)
        } else {
            c0.rstate@.insert(id, state_of(e))
        },
        tables_ok(c1.reqs, c1.unis, c1.rhist@, c1.uhist@, c1.rstate@, c1.uset@),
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
            resp_open: false,
            no_content: false,
            trailers: None,
            ev: e0.ev,
        }),
        e0.stream.all() == Seq::<u8>::empty(),
        e0.ev@ == Seq::<SpecReqEvent>::empty(),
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
        tables_ok(c1.reqs, c1.unis, c1.rhist@, c1.uhist@, c1.rstate@, c1.uset@),
    ensures
        req_done(c0, c1, o0, o1, id, data, fin),
{
    reveal(fed_ok);
    reveal(req_done);
    assert(c1.rstate@.remove(id) =~= c0.rstate@.remove(id));
    assert(c1.rhist@.remove(id) =~= c0.rhist@.remove(id));
    lemma_req_step(c0, c1, o0, o1, id);
    assert(Seq::<u8>::empty() + data =~= data);
}

// =============================================================================
/// `answer_frame` on the Budget API.
pub(super) fn answer_frame_b(status: u16, Tracked(bud): Tracked<&mut Budget>) -> (r: Vec<u8>)
    requires
        status == 501 || status == 421 || status == 431,
        old(bud).n() >= 21,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked() + 10,
        response_wire(r@, empty_response(status)),
        old(bud).n() - final(bud).n() <= 21,
{
    proof {
        lemma_ask_sizes();
    }
    if status == 421 {
        // The allocation and its 6 zero-filled bytes (ruling R8).
        let mut d: CapVec<u8> = CapVec::with_slots_b(6, Tracked(bud));
        let _ = d.push_slice_b(&ANSWER_421, Tracked(bud));
        proof {
            lemma_answer_421();
        }
        d.into_vec()
    } else if status == 431 {
        // As the 501's.
        let mut d: CapVec<u8> = CapVec::with_slots_b(10, Tracked(bud));
        let _ = d.push_slice_b(&ANSWER_431, Tracked(bud));
        proof {
            lemma_answer_431();
        }
        d.into_vec()
    } else {
        // The allocation and its 10 zero-filled bytes (ruling R8).
        let mut d: CapVec<u8> = CapVec::with_slots_b(10, Tracked(bud));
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
        status == 501 || status == 421 || status == 431,
        old(out).wf(),
        old(out)@.len() + 2 <= old(out).cap(),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked() + 10,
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
        final(e).resp_open == old(e).resp_open,
        final(e).no_content == old(e).no_content,
        final(e).stream == old(e).stream,
        final(e).ev == old(e).ev,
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
                lemma_one_write(o0, out@, w, e.id, empty_response(status), true);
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

/// The outputs so far and the events still to deliver (`rest`, after a held trailer view `tr`) make up the call's
/// `req_outs` for its events `ev` from the held trailers `tr0`, whatever the rest's outputs `x` are.
pub(super) open spec fn dlv_inv(
    id: u64,
    ev: Seq<SpecReqEvent>,
    rest: Seq<SpecReqEvent>,
    tr: Fields,
    tr0: Fields,
    err: Option<ReqError>,
    cx: Ctx,
    o0: Seq<Output>,
    o1: Seq<Output>,
) -> bool {
    forall|x: Seq<SpecOutput>| #[trigger]
        req_outs(id, rest, tr, err, cx, x) ==> req_outs(id, ev, tr0, err, cx, added(o0, o1) + x)
}

/// The outputs so far followed by the error's, whichever of `err_outs` they are, make up the call's `req_outs` for its
/// events `ev` from the held trailers `tr0`: `dlv_inv` with no event left to deliver.
pub(super) open spec fn owes_err(
    id: u64,
    ev: Seq<SpecReqEvent>,
    tr0: Fields,
    err: Option<ReqError>,
    cx: Ctx,
    o0: Seq<Output>,
    o1: Seq<Output>,
) -> bool {
    forall|x: Seq<SpecOutput>| #[trigger]
        err_outs(id, err, cx, x) ==> req_outs(id, ev, tr0, err, cx, added(o0, o1) + x)
}

/// The next event, delivered as `w`, moves `dlv_inv` past it.
pub(super) proof fn lemma_rest_push(
    id: u64,
    ev: Seq<SpecReqEvent>,
    rest: Seq<SpecReqEvent>,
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
        rest.len() > 0,
        extends(o0, o1),
        dlv_inv(id, ev, rest, tr, tr0, err, cx, o0, o1),
        match rest[0] {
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
        dlv_inv(id, ev, rest.skip(1), tr2, tr0, err, cx, o0, o1.push(w)),
{
    lemma_added_push(o0, o1, w);
    assert forall|x: Seq<SpecOutput>| #[trigger]
        req_outs(id, rest.skip(1), tr2, err, cx, x) implies req_outs(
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
        assert(req_outs(id, rest, tr, err, cx, y));
        assert(added(o0, o1) + y =~= added(o0, o1.push(w)) + x);
    }
}

/// A trailer section moves `dlv_inv` past it with no output: it becomes the held view.
pub(super) proof fn lemma_rest_trailers(
    id: u64,
    ev: Seq<SpecReqEvent>,
    rest: Seq<SpecReqEvent>,
    tr: Fields,
    tr0: Fields,
    err: Option<ReqError>,
    cx: Ctx,
    o0: Seq<Output>,
    o1: Seq<Output>,
    t: Fields,
)
    requires
        rest.len() > 0,
        rest[0] == SpecReqEvent::Trailers(t),
        dlv_inv(id, ev, rest, tr, tr0, err, cx, o0, o1),
    ensures
        dlv_inv(id, ev, rest.skip(1), t, tr0, err, cx, o0, o1),
{
    assert forall|x: Seq<SpecOutput>| #[trigger]
        req_outs(id, rest.skip(1), t, err, cx, x) implies req_outs(id, ev, tr0, err, cx, added(o0, o1) + x) by {
        assert(req_outs(id, rest, tr, err, cx, x));
    }
}

/// The next event is answered by the connection: the outputs are complete, request-only, no close and no Request.
pub(super) proof fn lemma_rest_answered(
    id: u64,
    ev: Seq<SpecReqEvent>,
    rest: Seq<SpecReqEvent>,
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
        rest.len() > 0,
        id % 4 == 0,
        extends(o0, o1),
        extends(o1, o2),
        req_only(added(o0, o1)),
        no_close(added(o0, o1)),
        dlv_inv(id, ev, rest, tr, tr0, err, cx, o0, o1),
        answered_outs(id, status, cx, added(o1, o2)),
        match rest[0] {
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
        internal_head(rest[0]),
{
    lemma_added_trans(o0, o1, o2);
    assert(req_outs(id, rest, tr, err, cx, added(o1, o2)));
    lemma_answered_shape(id, status, cx, added(o1, o2));
    lemma_req_concat(added(o0, o1), added(o1, o2), false);
    lemma_has_request_concat(added(o0, o1), added(o1, o2));
    lemma_head_req_concat(added(o0, o1), added(o1, o2));
}

/// A held trailer section's fields (none when nothing is held).
pub open spec fn tr_view(t: Option<SecTrailers>) -> Fields {
    match t {
        Some(s) => s@,
        None => Seq::empty(),
    }
}

/// `deliver_b`'s constant: the head's checks, an answer (`c_ans`) and the drops it makes (the head, the call's content
/// buffer and both trailer sections), the outputs' pushes.
#[verifier::inline]
pub(super) open spec fn c_dlv() -> nat {
    0x500
}

/// Dropping a request entry beside its box: its machine (its decoder, if any) and its trailer section, if any.
pub open spec fn c_req_drop() -> nat {
    req_stream::c_hd_drop() + c_section_drop() + crate::head::c_index_drop()
}

/// Drops request entry `e` beside its box, charged: a constant (`c_req_drop`).
pub(super) fn drop_req_b(e: ReqEntry, Tracked(bud): Tracked<&mut Budget>)
    requires
        e.stream.wf(),
        old(bud).n() >= c_req_drop(),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        old(bud).n() - final(bud).n() <= c_req_drop(),
{
    let ReqEntry { stream, trailers, .. } = e;
    stream.discard(Tracked(bud));
    drop_tr_b(trailers, Tracked(bud));
}

/// Dropping a trailer section: its lines and its index.
#[verifier::inline]
pub(super) open spec fn c_tr_drop() -> nat {
    c_section_drop() + crate::head::c_index_drop()
}

/// Drops a trailer section, if one is held, charged (`c_tr_drop`).
pub(super) fn drop_tr_b(t: Option<SecTrailers>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= c_tr_drop(),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        old(bud).n() - final(bud).n() <= c_tr_drop(),
{
    match t {
        Some(s) => s.discard(Tracked(bud)),
        None => {},
    }
}

/// The connection answers a request head itself: 501 for a CONNECT, 421 for a scheme other than http or https; 0
/// when it delivers the head. O(1): the scheme line's summary.
pub(super) fn head_status(h: &SecRequest) -> (r: u16)
    requires
        h.wf(),
    ensures
        r == 501 <==> h.head() is Connect,
        r == 421 <==> (h.head() matches SpecRequestHead::Request(q) && !http_scheme(q.scheme)),
        r == 0 <==> (h.head() matches SpecRequestHead::Request(q) && http_scheme(q.scheme)),
        h.head() matches SpecRequestHead::Request(q) ==> q == h@,
{
    proof {
        h.lemma_wf();
    }
    //= https://www.rfc-editor.org/rfc/rfc9110#section-9.1
    //# An origin server that receives a
    //# request method that is unrecognized or not implemented SHOULD respond
    //# with the 501 (Not Implemented) status code.
    if h.is_connect() {
        return 501;
    }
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
    // Carried here: a scheme other than http and https is refused with 421. The https requirement that the connection's
    // certificate is valid for the authority is the shell's (`shell::handler::answer`, `authority_judged`).
    let l = h.scheme_line();
    let sec = h.section();
    proof {
        sec.lemma_wf();
        assert(line_sum_ok(sec@, l as int, sec.sum_at(l as int)));
    }
    let s = sec.sum(l);
    if s.http || s.https {
        0
    } else {
        421
    }
}

/// `deliver_b`'s head: delivered as a Request (`false`, `dlv_inv` carried past it to the rest `tail`), or answered by
/// the connection (`true`: the outputs are complete, and the head dropped).
fn dlv_head_b(
    e: &mut ReqEntry,
    head: Option<SecRequest>,
    fin: bool,
    peer: Option<u64>,
    Ghost(ev): Ghost<Seq<SpecReqEvent>>,
    Ghost(tail): Ghost<Seq<SpecReqEvent>>,
    Ghost(err): Ghost<Option<ReqError>>,
    Ghost(cx): Ghost<Ctx>,
    out: &mut CapVec<Output>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: bool)
    requires
        old(bud).n() >= c_dlh(),
        old(out).wf(),
        old(out)@.len() + 2 <= old(out).cap(),
        head matches Some(h) ==> h.wf(),
        ev == head_ev(head) + tail,
        cx == (Ctx { fin, peer, send_open: old(e).send_open }),
        old(e).id % 4 == 0,
        old(e).stream.wf(),
        old(e).rx_open,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked() + 10,
        final(e).id == old(e).id,
        final(e).resp_open == old(e).resp_open,
        final(e).no_content == old(e).no_content,
        final(e).stream == old(e).stream,
        final(e).ev == old(e).ev,
        final(e).trailers == old(e).trailers,
        extends(old(out)@, final(out)@),
        req_only(added(old(out)@, final(out)@)),
        no_close(added(old(out)@, final(out)@)),
        r ==> req_outs(old(e).id, ev, tr_view(old(e).trailers), err, cx, added(old(out)@, final(out)@)),
        r ==> ev.len() > 0 && internal_head(ev[0]),
        !r ==> dlv_inv(old(e).id, ev, tail, tr_view(old(e).trailers), tr_view(old(e).trailers), err, cx, old(out)@, final(out)@),
        !r ==> forall|i: int| 0 <= i < head_ev(head).len() ==> !internal_head(#[trigger] head_ev(head)[i]),
        final(e).head == (old(e).head || has_request(added(old(out)@, final(out)@))),
        final(e).is_head == (old(e).is_head || head_req(added(old(out)@, final(out)@))),
        r ==> !final(e).rx_open && !final(e).send_open && final(e).fin_seen == (old(e).fin_seen || fin),
        !r ==> final(e).rx_open && final(e).send_open == old(e).send_open && final(e).fin_seen == old(e).fin_seen,
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + 2,
        !r ==> final(out)@.len() <= old(out)@.len() + 1,
        old(bud).n() - final(bud).n() <= c_dlh(),
{
    let ghost id = e.id;
    let ghost o0 = out@;
    let ghost tr0 = tr_view(e.trailers);
    let ghost hv = head_ev(head);
    proof {
        lemma_added_refl(o0);
        assert forall|x: Seq<SpecOutput>| #[trigger]
            req_outs(id, ev, tr0, err, cx, x) implies req_outs(id, ev, tr0, err, cx, added(o0, out@) + x) by {
            assert(added(o0, out@) + x =~= x);
        }
        assert(!has_request(added(o0, out@)));
        assert(!head_req(added(o0, out@)));
    }
    match head {
        Some(h) => {
            let status = head_status(&h);
            proof {
                assert(ev[0] == SpecReqEvent::Head(h.head()));
            }
            if status != 0 {
                tick(Tracked(bud), 1);
                answer_b(e, status, fin, peer, out, Tracked(bud));
                proof {
                    lemma_rest_answered(id, ev, ev, tr0, tr0, err, cx, status, o0, o0, out@);
                }
                h.discard(Tracked(bud));
                return true;
            }
            e.head = true;
            let is_hm = h.is_head_method();
            e.is_head = e.is_head || is_hm;
            let w = Output::Request { stream_id: e.id, head: h };
            tick(Tracked(bud), 2);
            proof {
                lemma_rest_push(id, ev, ev, tr0, tr0, tr0, err, cx, o0, o0, w);
                lemma_has_request_push(added(o0, o0), w@);
                lemma_head_req_push(added(o0, o0), w@);
                lemma_added_kept(added(o0, o0), added(o0, o0.push(w)));
            }
            out.push(w);
            proof {
                assert(!internal_head(hv[0]));
                assert(ev.skip(1) =~= tail);
            }
        },
        None => {
            proof {
                assert(ev =~= tail);
            }
        },
    }
    false
}

/// `dlv_head_b`'s cost: the head's checks, an answer and the head's drop, or the Request's push.
#[verifier::inline]
pub(super) open spec fn c_dlh() -> nat {
    3 + c_ans() + c_section_drop() + crate::head::c_index_drop()
}

/// `deliver_b`: no event asks for the connection's own answer when neither the head nor what follows it does.
proof fn lemma_none_internal(a: Seq<SpecReqEvent>, b: Seq<SpecReqEvent>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !internal_head(#[trigger] a[i]),
        forall|i: int| 0 <= i < b.len() ==> !internal_head(#[trigger] b[i]),
    ensures
        forall|i: int| 0 <= i < (a + b).len() ==> !internal_head(#[trigger] (a + b)[i]),
{
}

/// Outputs what one call's `ReqOut` means, in order (its events `ro.events()`): the head (or the connection's own
/// answer to it, `true`, after which everything else of the call is dropped), the content, the trailers (held), the
/// end (with the held trailers). Otherwise (`false`) the outputs followed by the error's are `req_outs` (`owes_err`). O(1).
#[verifier::spinoff_prover]
pub(super) fn deliver_b(
    e: &mut ReqEntry,
    ro: ReqOut,
    fin: bool,
    peer: Option<u64>,
    Ghost(err): Ghost<Option<ReqError>>,
    Ghost(cx): Ghost<Ctx>,
    out: &mut CapVec<Output>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: bool)
    requires
        old(bud).n() >= c_dlv(),
        old(out).wf(),
        old(out)@.len() + 3 <= old(out).cap(),
        ro.wf(),
        cx == (Ctx { fin, peer, send_open: old(e).send_open }),
        old(e).id % 4 == 0,
        old(e).stream.wf(),
        old(e).rx_open,
        old(e).trailers matches Some(s) ==> s.wf(),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked() + 10,
        final(e).id == old(e).id,
        final(e).resp_open == old(e).resp_open,
        final(e).no_content == old(e).no_content,
        final(e).stream == old(e).stream,
        final(e).ev == old(e).ev,
        extends(old(out)@, final(out)@),
        req_only(added(old(out)@, final(out)@)),
        no_close(added(old(out)@, final(out)@)),
        r ==> req_outs(old(e).id, ro.events(), tr_view(old(e).trailers), err, cx, added(old(out)@, final(out)@)),
        !r ==> owes_err(old(e).id, ro.events(), tr_view(old(e).trailers), err, cx, old(out)@, final(out)@),
        r == !no_internal(ro.events()),
        final(e).head == (old(e).head || has_request(added(old(out)@, final(out)@))),
        final(e).is_head == (old(e).is_head || head_req(added(old(out)@, final(out)@))),
        r ==> !final(e).rx_open && !final(e).send_open && final(e).fin_seen == (old(e).fin_seen || fin),
        !r ==> final(e).rx_open && final(e).send_open == old(e).send_open && final(e).fin_seen == old(e).fin_seen,
        final(e).trailers matches Some(s) ==> s.wf() && (old(e).trailers is Some || ro.trailers is Some),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + 3,
        old(bud).n() - final(bud).n() <= c_dlv(),
{
    hide(req_outs);
    hide(err_outs);
    hide(owes_err);
    hide(dlv_inv);
    hide(req_only);
    hide(no_close);
    hide(has_request);
    hide(head_req);
    let ghost o0 = out@;
    let ghost tr0 = tr_view(e.trailers);
    let ghost ev = ro.events();
    let ghost hv = head_ev(ro.head);
    let ghost bv = body_ev(ro.body);
    let ghost tv = tr_ev(ro.trailers);
    let ghost nv = end_ev(ro.end);
    proof {
        assert(ev =~= hv + (bv + tv + nv));
        assert(c_dlh() + 2 * c_tr_drop() + 3 <= c_dlv()) by (compute_only);
    }
    let ReqOut { head, body, trailers, end } = ro;
    let answered = dlv_head_b(e, head, fin, peer, Ghost(ev), Ghost(bv + tv + nv), Ghost(err), Ghost(cx), out, Tracked(bud));
    if answered {
        // The call's content and both trailer sections are dropped.
        if body.is_some() {
            tick(Tracked(bud), 1);
        }
        drop_tr_b(trailers, Tracked(bud));
        let mut held: Option<SecTrailers> = None;
        core::mem::swap(&mut held, &mut e.trailers);
        drop_tr_b(held, Tracked(bud));
        proof {
            assert(!no_internal(ev));
        }
        return true;
    }
    dlv_tail_b(e, body, trailers, end, Ghost(o0), Ghost(ev), Ghost(tr0), Ghost(err), Ghost(cx), out, Tracked(bud));
    proof {
        lemma_none_internal(hv, bv + tv + nv);
    }
    false
}

/// `deliver_b`'s content, trailers (held) and end (with the held trailers), after the head: `dlv_inv` carried from the
/// rest `body_ev + tr_ev + end_ev` to the empty rest. Neither output is a Request.
fn dlv_tail_b(
    e: &mut ReqEntry,
    body: Option<CapVec<u8>>,
    trailers: Option<SecTrailers>,
    end: bool,
    Ghost(o0): Ghost<Seq<Output>>,
    Ghost(ev): Ghost<Seq<SpecReqEvent>>,
    Ghost(tr0): Ghost<Fields>,
    Ghost(err): Ghost<Option<ReqError>>,
    Ghost(cx): Ghost<Ctx>,
    out: &mut CapVec<Output>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(bud).n() >= c_tr_drop() + 2,
        old(out).wf(),
        old(out)@.len() + 2 <= old(out).cap(),
        body matches Some(v) ==> v@.len() > 0,
        trailers matches Some(t) ==> t.wf(),
        old(e).trailers matches Some(s) ==> s.wf(),
        extends(o0, old(out)@),
        req_only(added(o0, old(out)@)),
        no_close(added(o0, old(out)@)),
        dlv_inv(old(e).id, ev, body_ev(body) + tr_ev(trailers) + end_ev(end), tr_view(old(e).trailers), tr0, err, cx, o0, old(out)@),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        *final(e) == (ReqEntry { trailers: final(e).trailers, ..*old(e) }),
        extends(o0, final(out)@),
        req_only(added(o0, final(out)@)),
        no_close(added(o0, final(out)@)),
        owes_err(old(e).id, ev, tr0, err, cx, o0, final(out)@),
        has_request(added(o0, final(out)@)) == has_request(added(o0, old(out)@)),
        head_req(added(o0, final(out)@)) == head_req(added(o0, old(out)@)),
        final(e).trailers matches Some(s) ==> s.wf() && (old(e).trailers is Some || trailers is Some),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@.len() <= old(out)@.len() + 2,
        old(bud).n() - final(bud).n() <= c_tr_drop() + 2,
{
    let ghost id = e.id;
    let ghost bv = body_ev(body);
    let ghost tv = tr_ev(trailers);
    let ghost nv = end_ev(end);
    let ghost oh = out@;
    let ghost mut rest = bv + tv + nv;
    let ghost mut trc = tr_view(e.trailers);
    // The content.
    match body {
        Some(v) => {
            let ghost o1 = out@;
            let ghost vv = v@;
            let w = Output::RequestBody { stream_id: e.id, data: v };
            tick(Tracked(bud), 1);
            proof {
                assert(rest[0] == SpecReqEvent::BodyBytes(vv));
                lemma_rest_push(id, ev, rest, trc, trc, tr0, err, cx, o0, o1, w);
                lemma_has_request_push(added(o0, o1), w@);
                lemma_head_req_push(added(o0, o1), w@);
                lemma_added_kept(added(o0, o1), added(o0, o1.push(w)));
            }
            out.push(w);
            proof {
                rest = rest.skip(1);
                assert(rest =~= tv + nv);
            }
        },
        None => {
            proof {
                assert(rest =~= tv + nv);
            }
        },
    }
    // The trailers: held until the end (a section held already, impossible after the head's phase, is dropped).
    match trailers {
        Some(t) => {
            proof {
                assert(rest[0] == SpecReqEvent::Trailers(t@));
                lemma_rest_trailers(id, ev, rest, trc, tr0, err, cx, o0, out@, t@);
                trc = t@;
            }
            let mut held = Some(t);
            core::mem::swap(&mut held, &mut e.trailers);
            drop_tr_b(held, Tracked(bud));
            proof {
                rest = rest.skip(1);
                assert(rest =~= nv);
            }
        },
        None => {
            proof {
                assert(rest =~= nv);
            }
        },
    }
    // The end, with the held trailers.
    if end {
        let ghost o1 = out@;
        let mut held: Option<SecTrailers> = None;
        core::mem::swap(&mut held, &mut e.trailers);
        let t = match held {
            Some(s) => s,
            None => SecTrailers::empty(),
        };
        let w = Output::RequestEnd { stream_id: e.id, trailers: t };
        tick(Tracked(bud), 1);
        proof {
            assert(rest[0] == SpecReqEvent::End);
            assert(w@ == SpecOutput::RequestEnd { stream_id: id, trailers: trc });
            lemma_rest_push(id, ev, rest, trc, Seq::empty(), tr0, err, cx, o0, o1, w);
            lemma_has_request_push(added(o0, o1), w@);
            lemma_head_req_push(added(o0, o1), w@);
            lemma_added_kept(added(o0, o1), added(o0, o1.push(w)));
        }
        out.push(w);
        proof {
            rest = rest.skip(1);
            trc = Seq::empty();
        }
    }
    proof {
        assert(rest =~= Seq::<SpecReqEvent>::empty());
        assert forall|x: Seq<SpecOutput>| #[trigger] err_outs(id, err, cx, x) implies req_outs(
            id,
            ev,
            tr0,
            err,
            cx,
            added(o0, out@) + x,
        ) by {
            assert(req_outs(id, rest, trc, err, cx, x));
        }
    }
}

/// Bytes fed to a request stream ask for at most: two decoders, the content and two answers.
pub open spec fn m_feed(n: nat) -> nat {
    2 * req_stream::hd_bytes_max() + n + 21
}

/// Feeds `data` (and the FIN when `fin`) to the request machine of `e` and outputs what its events and error mean.
/// Returns whether the connection must close (the last output is then CloseConnection).
#[verifier::spinoff_prover]
pub(super) fn feed_req_b(
    e: &mut ReqEntry,
    data: &[u8],
    fin: bool,
    peer: Option<u64>,
    out: &mut CapVec<Output>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: bool)
    requires
        old(bud).n() >= c_fr(data@.len() as nat),
        req_entry_ok(*old(e)),
        old(e).rx_open,
        old(out).wf(),
        old(out)@.len() + MAX_OUTS <= old(out).cap(),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        sized() ==> final(bud).asked() <= old(bud).asked() + m_feed(data@.len() as nat),
        fed_ok(*old(e), *final(e), *old(out), *final(out), data@, fin, peer, r),
        final(e).id == old(e).id,
        req_entry_ok(*final(e)),
        old(bud).n() - final(bud).n() <= c_fr(data@.len() as nat),
{
    let ghost id = e.id;
    let ghost o0 = out@;
    let ghost oc0 = *out;
    let ghost e0 = *e;
    let ghost ev0 = e.ev@;
    let (ro, res) = e.stream.on_data_b(data, fin, Tracked(bud));
    let ghost evs = ro.events();
    e.ev = Ghost(ev0 + evs);
    proof {
        request::lemma_push_all_append(Seq::empty(), ev0, evs);
        assert(e.ev@.skip(ev0.len() as int) =~= evs);
        assert(e.ev@.take(ev0.len() as int) =~= ev0);
    }
    let ghost err = request::err_of(res);
    let ghost cx = Ctx { fin, peer, send_open: e.send_open };
    let answered = deliver_b(e, ro, fin, peer, Ghost(err), Ghost(cx), out, Tracked(bud));
    if answered {
        proof {
            lemma_fed_answered(e0, *e, *old(out), *out, data@, fin, peer, evs, err, cx);
        }
        return false;
    }
    fed_tail_b(e, &res, fin, peer, Ghost(e0), Ghost(oc0), Ghost(data@), Ghost(evs), Ghost(err), Ghost(cx), out, Tracked(bud))
}

/// `feed_req_b` past a delivery the connection did not answer: outputs the error (`push_err`), updates the entry's
/// flags and proves `fed_ok` (split out to keep `feed_req_b` under the rlimit).
#[verifier::spinoff_prover]
fn fed_tail_b(
    e: &mut ReqEntry,
    res: &Result<(), ReqError>,
    fin: bool,
    peer: Option<u64>,
    Ghost(e0): Ghost<ReqEntry>,
    Ghost(oc0): Ghost<CapVec<Output>>,
    Ghost(data): Ghost<Seq<u8>>,
    Ghost(evs): Ghost<Seq<SpecReqEvent>>,
    Ghost(err): Ghost<Option<ReqError>>,
    Ghost(cx): Ghost<Ctx>,
    out: &mut CapVec<Output>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (closing: bool)
    requires
        old(bud).n() >= c_ans() + 2,
        e0.id % 4 == 0,
        old(e).id == e0.id,
        old(e).stream.wf(),
        old(e).stream.done() == (*res is Err || fin),
        request::concat_bodies(old(e).ev@) == old(e).stream.emitted(),
        old(e).trailers matches Some(s) ==> s.wf() && old(e).stream.in_trailers(),
        old(e).rx_open,
        old(e).send_open == e0.send_open,
        old(e).resp_open == e0.resp_open,
        old(e).no_content == e0.no_content,
        old(out).wf(),
        old(out).cap() == oc0.cap(),
        old(out)@.len() + 2 <= old(out).cap(),
        old(out)@.len() + 2 <= oc0@.len() + MAX_OUTS,
        extends(oc0@, old(out)@),
        old(e).stream.all() == e0.stream.all() + data,
        old(e).ev@.len() >= e0.ev@.len(),
        old(e).ev@.take(e0.ev@.len() as int) == e0.ev@,
        old(e).ev@.skip(e0.ev@.len() as int) == evs,
        request::concat_bodies(old(e).ev@) == request::rfc_request_stream(old(e).stream.all(), fin).0,
        err == req_err(old(e).stream.all(), fin),
        err == request::err_of(*res),
        cx == (Ctx { fin, peer, send_open: e0.send_open }),
        owes_err(e0.id, evs, tr_view(e0.trailers), err, cx, oc0@, old(out)@),
        req_only(added(oc0@, old(out)@)),
        no_close(added(oc0@, old(out)@)),
        no_internal(evs),
        old(e).head == (e0.head || has_request(added(oc0@, old(out)@))),
        old(e).is_head == (e0.is_head || head_req(added(oc0@, old(out)@))),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked() + 10,
        fed_ok(e0, *final(e), oc0, *final(out), data, fin, peer, closing),
        final(e).id == e0.id,
        req_entry_ok(*final(e)),
        old(bud).n() - final(bud).n() <= c_ans() + 2,
{
    let ghost o2 = out@;
    // `push_err`'s outputs, at most 2.
    tick(Tracked(bud), 2);
    //= https://www.rfc-editor.org/rfc/rfc9110#section-5.4
    //# A server that receives a request header field line, field value, or set of fields larger than it wishes to
    //# process MUST respond with an appropriate 4xx (Client Error) status code.
    // As hyperium h3 does (quiche closes the connection): a 431, then the rest of the request is not read.
    let closing = if let Err(ReqError::HeadTooLarge) = res {
        answer_b(e, 431, fin, peer, out, Tracked(bud));
        proof {
            reveal(err_outs);
        }
        false
    } else {
        push_err(e.id, res, e.send_open, fin, Ghost(cx), out)
    };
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
        lemma_fed_err(e0, *e, oc0, *out, o2, data, fin, peer, closing, evs, err, cx);
    }
    closing
}

/// `feed_req_b` when the connection answered the head itself: the delivered outputs are complete, and make `fed_ok`.
proof fn lemma_fed_answered(
    e0: ReqEntry,
    e1: ReqEntry,
    oc0: CapVec<Output>,
    oc1: CapVec<Output>,
    data: Seq<u8>,
    fin: bool,
    peer: Option<u64>,
    evs: Seq<SpecReqEvent>,
    err: Option<ReqError>,
    cx: Ctx,
)
    requires
        oc1.wf(),
        oc1.cap() == oc0.cap(),
        oc1@.len() <= oc0@.len() + MAX_OUTS,
        extends(oc0@, oc1@),
        e1.stream.all() == e0.stream.all() + data,
        e1.ev@.len() >= e0.ev@.len(),
        e1.ev@.take(e0.ev@.len() as int) == e0.ev@,
        e1.ev@.skip(e0.ev@.len() as int) == evs,
        request::concat_bodies(e1.ev@) == request::rfc_request_stream(e1.stream.all(), fin).0,
        err == req_err(e1.stream.all(), fin),
        cx == (Ctx { fin, peer, send_open: e0.send_open }),
        req_outs(e0.id, evs, tr_view(e0.trailers), err, cx, added(oc0@, oc1@)),
        req_only(added(oc0@, oc1@)),
        no_close(added(oc0@, oc1@)),
        !no_internal(evs),
        e1.resp_open == e0.resp_open,
        e1.no_content == e0.no_content,
        e1.fin_seen == (e0.fin_seen || fin),
        !e0.fin_seen,
        !e1.rx_open,
        !e1.send_open,
        e1.head == (e0.head || has_request(added(oc0@, oc1@))),
        e1.is_head == (e0.is_head || head_req(added(oc0@, oc1@))),
    ensures
        fed_ok(e0, e1, oc0, oc1, data, fin, peer, false),
{
    lemma_req_concat(added(oc0@, oc1@), Seq::empty(), false);
    assert(added(oc0@, oc1@) + Seq::<SpecOutput>::empty() =~= added(oc0@, oc1@));
    reveal(fed_ok);
}

/// `feed_req_b` past a delivery the connection did not answer: the error's outputs (`push_err`) after the delivered
/// ones make `fed_ok`.
proof fn lemma_fed_err(
    e0: ReqEntry,
    e1: ReqEntry,
    oc0: CapVec<Output>,
    oc1: CapVec<Output>,
    o2: Seq<Output>,
    data: Seq<u8>,
    fin: bool,
    peer: Option<u64>,
    closing: bool,
    evs: Seq<SpecReqEvent>,
    err: Option<ReqError>,
    cx: Ctx,
)
    requires
        e0.id % 4 == 0,
        e1.id == e0.id,
        oc1.wf(),
        oc1.cap() == oc0.cap(),
        oc1@.len() <= oc0@.len() + MAX_OUTS,
        extends(oc0@, o2),
        extends(o2, oc1@),
        e1.stream.all() == e0.stream.all() + data,
        e1.ev@.len() >= e0.ev@.len(),
        e1.ev@.take(e0.ev@.len() as int) == e0.ev@,
        e1.ev@.skip(e0.ev@.len() as int) == evs,
        request::concat_bodies(e1.ev@) == request::rfc_request_stream(e1.stream.all(), fin).0,
        err == req_err(e1.stream.all(), fin),
        cx == (Ctx { fin, peer, send_open: e0.send_open }),
        owes_err(e0.id, evs, tr_view(e0.trailers), err, cx, oc0@, o2),
        req_only(added(oc0@, o2)),
        no_close(added(oc0@, o2)),
        no_internal(evs),
        err_outs(e0.id, err, cx, added(o2, oc1@)),
        closing == (err matches Some(ReqError::Connection(_))),
        e1.resp_open == e0.resp_open,
        e1.no_content == e0.no_content,
        e1.fin_seen == fin,
        e1.rx_open == (err is None && !fin),
        !closing ==> e1.send_open == (e0.send_open && err is None),
        e1.head == (e0.head || has_request(added(oc0@, o2))),
        e1.is_head == (e0.is_head || head_req(added(oc0@, o2))),
    ensures
        fed_ok(e0, e1, oc0, oc1, data, fin, peer, closing),
{
    lemma_added_trans(oc0@, o2, oc1@);
    lemma_err_outs_shape(e0.id, err, cx, added(o2, oc1@));
    lemma_req_concat(added(oc0@, o2), added(o2, oc1@), closing);
    lemma_has_request_concat(added(oc0@, o2), added(o2, oc1@));
    lemma_head_req_concat(added(oc0@, o2), added(o2, oc1@));
    reveal(fed_ok);
}

/// `feed_req_b`'s cost: the machine's (`c_rq_byte` per byte, `c_rq_call`), `deliver_b`'s and the error's 2 outputs or 431.
pub(super) open spec fn c_fr(d: nat) -> nat {
    req_stream::c_rq_byte() * d + req_stream::c_rq_call() + c_dlv() + c_ans() + 2
}

/// What `feed_req_b` ensures of the entry (`e0` to `e1`) and the outputs (`o0` to `o1`), its cost aside: the machine fed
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
    let ne = e1.ev@.skip(e0.ev@.len() as int);
    let err = req_err(e1.stream.all(), fin);
    &&& o1.wf()
    &&& o1.cap() == o0.cap()
    &&& o1@.len() <= o0@.len() + MAX_OUTS
    &&& extends(o0@, o1@)
    &&& e1.stream.all() == e0.stream.all() + data
    &&& e1.ev@.len() >= e0.ev@.len()
    &&& e1.ev@.take(e0.ev@.len() as int) == e0.ev@
    &&& request::concat_bodies(e1.ev@) == request::rfc_request_stream(e1.stream.all(), fin).0
    &&& req_outs(e0.id, ne, tr_view(e0.trailers), err, Ctx { fin, peer, send_open: e0.send_open }, added(o0@, o1@))
    &&& outs_ok(added(o0@, o1@), closing)
    &&& req_only(added(o0@, o1@))
    &&& e1.resp_open == e0.resp_open
    &&& e1.no_content == e0.no_content
    &&& e1.fin_seen == fin
    &&& e1.rx_open == (err is None && !fin && no_internal(ne))
    &&& !closing ==> e1.send_open == (e0.send_open && err is None && no_internal(ne))
    &&& e1.head == (e0.head || has_request(added(o0@, o1@)))
    &&& e1.is_head == (e0.is_head || head_req(added(o0@, o1@)))
}


} // verus!
