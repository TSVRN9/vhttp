//! Specs: what every call guarantees.
use super::*;

verus! {

// =============================================================================
// Specs: what every call guarantees
// =============================================================================

/// STOP_SENDING and RESET_STREAM only on request streams.
pub open spec fn stop_ok(o: SpecOutput) -> bool {
    match o {
        SpecOutput::StopSending { stream_id, .. } => stream_id % 4 == 0,
        SpecOutput::ResetStream { stream_id, .. } => stream_id % 4 == 0,
        _ => true,
    }
}

pub open spec fn ctrl_free(o: SpecOutput) -> bool {
    match o {
        SpecOutput::StreamWrite { stream_id, .. } => stream_id != 3,
        _ => true,
    }
}

pub open spec fn ctrl_open(o: SpecOutput) -> bool {
    match o {
        SpecOutput::StreamWrite { stream_id, fin, .. } => stream_id == 3 ==> !fin,
        _ => true,
    }
}

pub open spec fn body_ok(o: SpecOutput) -> bool {
    match o {
        SpecOutput::RequestBody { data, .. } => data.len() > 0,
        _ => true,
    }
}

pub open spec fn no_close(o: Seq<SpecOutput>) -> bool {
    forall|i: int| 0 <= i < o.len() ==> !((#[trigger] o[i]) is CloseConnection)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# The
//# sender MUST NOT close the control stream, and the receiver MUST NOT
//# request that the sender close the control stream.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
//# The sender MUST NOT close either of these streams, and the receiver
//# MUST NOT request that the sender close either of these streams.
/// The shape of one call's outputs: STOP_SENDING only on request streams (never on the peer's
/// control or QPACK streams), our control stream never FIN-ed nor reset (RESET_STREAM only on
/// request streams), no empty RequestBody, and a CloseConnection, if any, is the last output
/// and only when `closing`.
pub open spec fn outs_ok(o: Seq<SpecOutput>, closing: bool) -> bool {
    &&& forall|i: int| 0 <= i < o.len() ==> stop_ok(#[trigger] o[i]) && ctrl_open(o[i]) && body_ok(o[i])
    &&& forall|i: int|
        0 <= i < o.len() && (#[trigger] o[i]) is CloseConnection ==> closing && i == o.len() - 1
    &&& closing ==> o.len() > 0 && o.last() is CloseConnection
}

/// Outputs on request streams only: no control-stream write, STOP_SENDING and RESET_STREAM only
/// on request streams, no empty RequestBody.
pub open spec fn req_only(o: Seq<SpecOutput>) -> bool {
    forall|i: int| 0 <= i < o.len() ==> ctrl_free(#[trigger] o[i]) && stop_ok(o[i]) && body_ok(o[i])
}

/// extended by exactly what this call wrote on stream 3, and GOAWAYs only appended.
pub open spec fn step(c0: H3Conn, c1: H3Conn, o0: Seq<Output>, o1: Seq<Output>) -> bool {
    &&& c1.wf()
    &&& extends(o0, o1)
    &&& c0.closed() ==> c1.closed() && o1 == o0
    &&& outs_ok(added(o0, o1), c1.closed() && !c0.closed())
    &&& c1.ctrl_bytes() == c0.ctrl_bytes() + writes_on(added(o0, o1), 3)
    &&& c1.goaways().len() >= c0.goaways().len()
    &&& c1.goaways().take(c0.goaways().len() as int) == c0.goaways()
}

pub open spec fn rejected_id(c: H3Conn, id: u64) -> bool {
    c.goaways().len() > 0 && id >= c.goaways().last()
}

/// Every tracked stream other than `x` is unchanged: its state, and the history its machine was
/// fed. (With `x == None`, every stream.)
pub open spec fn frame(c0: H3Conn, c1: H3Conn, x: Option<u64>) -> bool {
    forall|y: u64|
        #![trigger c1.req_state(y)]
        #![trigger c1.uni_known(y)]
        #![trigger c1.req_hist(y)]
        #![trigger c1.uni_hist(y)]
        x != Some(y) ==> c1.req_state(y) == c0.req_state(y) && c1.uni_known(y) == c0.uni_known(y)
            && c1.req_hist(y) == c0.req_hist(y) && c1.uni_hist(y) == c0.uni_hist(y)
}

/// The state a request stream starts in.
pub open spec fn fresh_state() -> ReqState {
    ReqState { receiving: true, head: false, send_open: true, fin_seen: false, is_head: false }
}

/// The state request stream `id` was fed from: its own if it was being received, else fresh.
pub open spec fn state_before(c0: H3Conn, id: u64) -> ReqState {
    if c0.req_receiving(id) {
        c0.req_state(id)->0
    } else {
        fresh_state()
    }
}

/// A request-stream call that fed the machine.
/// - The stream's bytes (continued if it was being received, else from empty) grew by `data`.
/// - Its cumulative events (body chunks concatenated) are `rfc_request_stream` of those bytes.
/// - The call's outputs `o` are exactly what the new events and the machine's error mean
///   (`req_outs`), with our sending part and the peer's limit as they were.
/// - Unless the connection closed: the stream is still received exactly when there was no
///   FIN, no error and no internal answer, and it is respondable exactly when, besides no error
///   and no internal answer, our sending part was open and a head was delivered (now or before).
///   While still tracked, its whole state is given: in particular `is_head` holds exactly when a
///   delivered request (now or before) had the method HEAD.
pub open spec fn req_fed(c0: H3Conn, c1: H3Conn, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>) -> bool {
    let b0 = if c0.req_receiving(id) { c0.req_hist(id).0 } else { Seq::<u8>::empty() };
    let e0 = if c0.req_receiving(id) { c0.req_hist(id).1 } else { Seq::<SpecReqEvent>::empty() };
    let t0 = if c0.req_receiving(id) { c0.req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
    let s0 = state_before(c0, id);
    let h = c1.req_hist(id);
    let err = req_err(h.0, fin);
    let ne = h.1.skip(e0.len() as int);
    &&& h.0 == b0 + data
    &&& h.1.len() >= e0.len()
    &&& h.1.take(e0.len() as int) == e0
    &&& request::concat_bodies(h.1) == request::rfc_request_stream(h.0, fin).0
    &&& req_outs(
        id,
        ne,
        t0,
        err,
        Ctx { fin, peer: c0.peer_max_field_section(), send_open: s0.send_open },
        o,
    )
    &&& !c1.closed() ==> c1.req_receiving(id) == (err is None && !fin && no_internal(ne))
    &&& !c1.closed() ==> c1.req_respondable(id) == (err is None && no_internal(ne) && s0.send_open
        && (s0.head || has_request(o)))
    &&& !c1.closed() && c1.req_known(id) ==> c1.req_state(id) == Some(
        ReqState {
            receiving: err is None && !fin && no_internal(ne),
            head: s0.head || has_request(o),
            send_open: s0.send_open && err is None && no_internal(ne),
            fin_seen: fin,
            is_head: s0.is_head || head_req(o),
        },
    )
}

/// The last SETTINGS_MAX_FIELD_SECTION_SIZE in `p`, else `cur`.
pub open spec fn pairs_fs(p: Seq<(u64, u64)>, cur: Option<u64>) -> Option<u64>
    decreases p.len(),
{
    if p.len() == 0 {
        cur
    } else if p.last().0 == SETTINGS_MAX_FIELD_SECTION_SIZE {
        Some(p.last().1)
    } else {
        pairs_fs(p.drop_last(), cur)
    }
}

/// `apply_settings`' cost over a uni call's events is linear in the call: at most `d / 3 + 1` events (the capacity) and
/// at most `(d + buffered) / 2` SETTINGS pairs (`UniStream::on_data`).
pub(super) proof fn lemma_settings_apply_cost(ca: nat, n: nat, pairs: nat, d: nat, b: nat)
    requires
        ca <= 1 + n + pairs,
        n <= d / 3 + 1,
        2 * pairs <= d + b,
    ensures
        ca <= 2 * d + b + 2,
{
}

/// The peer's MAX_FIELD_SECTION_SIZE after its uni-stream events `e`, starting from `cur`.
pub open spec fn events_fs(e: Seq<SpecUniEvent>, cur: Option<u64>) -> Option<u64>
    decreases e.len(),
{
    if e.len() == 0 {
        cur
    } else {
        match e.last() {
            SpecUniEvent::PeerSettings(p) => pairs_fs(p, events_fs(e.drop_last(), cur)),
            _ => events_fs(e.drop_last(), cur),
        }
    }
}

/// A peer uni stream call: the stream's bytes grew by `data`; its events and error are
/// `rfc_uni_stream` of them; the only output is CloseConnection on that error. Otherwise the
/// stream stays tracked until its FIN, and the peer's MAX_FIELD_SECTION_SIZE is the last one its
/// new events carry. The stream's type is checked against the connection's `uni_seen()` at the
/// call that determined it, and that call records the type there (`seen_after`); so a second
/// control, encoder or decoder stream is H3_STREAM_CREATION_ERROR (RFC 9114 §6.2.1, RFC 9204
/// §4.2).
pub open spec fn uni_fed(c0: H3Conn, c1: H3Conn, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>) -> bool {
    let b0 = if c0.uni_known(id) { c0.uni_hist(id).0 } else { Seq::<u8>::empty() };
    let e0 = if c0.uni_known(id) { c0.uni_hist(id).2 } else { Seq::<SpecUniEvent>::empty() };
    let h = c1.uni_hist(id);
    &&& h.0 == b0 + data
    &&& h.2.len() >= e0.len()
    &&& h.2.take(e0.len() as int) == e0
    &&& uni::rfc_uni_stream(h.0, fin, h.1).0 == h.2
    &&& o == uni_err_outs(uni::rfc_uni_stream(h.0, fin, h.1).1)
    &&& if uni::kind_of_bytes(b0) is Undetermined {
        h.1 == c0.uni_seen() && c1.uni_seen() == uni::seen_after(c0.uni_seen(), h.0)
    } else {
        h.1 == c0.uni_hist(id).1 && c1.uni_seen() == c0.uni_seen()
    }
    &&& !c1.closed() ==> c1.uni_known(id) == !fin && c1.peer_max_field_section() == events_fs(
        h.2.skip(e0.len() as int),
        c0.peer_max_field_section(),
    )
}

/// What a peer reset of request stream `id` outputs: our sending part, if still open, is reset
/// (H3_REQUEST_INCOMPLETE if the request never ended, else H3_REQUEST_CANCELLED).
pub open spec fn reset_outs(id: u64, st: Option<ReqState>) -> Seq<SpecOutput> {
    match st {
        Some(s) => if s.send_open {
            seq![
                SpecOutput::ResetStream {
                    stream_id: id,
                    code: if s.fin_seen {
                        H3_REQUEST_CANCELLED
                    } else {
                        H3_REQUEST_INCOMPLETE
                    },
                },
            ]
        } else {
            Seq::empty()
        },
        None => Seq::empty(),
    }
}

/// What a request-stream call does (connection open, `id % 4 == 0`).
/// - A new stream at or above our GOAWAY ID is rejected (`rejected_outs`), never fed; it is
///   kept, neither received nor answerable, until the peer's FIN or reset.
/// - A tracked stream no longer received (finished, or abandoned awaiting the peer's FIN or
///   reset) outputs nothing and is unchanged, except that a FIN may forget it.
/// - Otherwise its machine is fed (`req_fed`).
/// - A new stream that is fed is accepted: `highest_accepted` rises to its ID (`bump`); every
///   other call leaves it unchanged.
pub open spec fn req_call(c0: H3Conn, c1: H3Conn, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>) -> bool {
    &&& !c0.req_known(id) && rejected_id(c0, id) ==> o == rejected_outs(id, fin) && !c1.closed()
        && !c1.req_receiving(id) && !c1.req_respondable(id) && (if fin {
        !c1.req_known(id)
    } else {
        c1.req_state(id) == Some(
            ReqState { receiving: false, head: false, send_open: false, fin_seen: false, is_head: false },
        )
    })
    &&& c0.req_known(id) && !c0.req_receiving(id) ==> o == Seq::<SpecOutput>::empty() && !c1.closed()
        && !c1.req_receiving(id) && c1.req_respondable(id) == c0.req_respondable(id) && (
    c1.req_known(id) ==> c1.req_state(id) == Some(
        ReqState { fin_seen: c0.req_state(id)->0.fin_seen || fin, ..c0.req_state(id)->0 },
    ))
    &&& (c0.req_receiving(id) || (!c0.req_known(id) && !rejected_id(c0, id))) ==> req_fed(
        c0,
        c1,
        id,
        data,
        fin,
        o,
    )
    &&& c1.highest_accepted() == if !c0.req_known(id) && !rejected_id(c0, id) {
        bump(c0.highest_accepted(), id)
    } else {
        c0.highest_accepted()
    }
}

pub open spec fn critical(k: UniKind) -> bool {
    k is Control || k is QpackEncoder || k is QpackDecoder
}

/// The ID of the GOAWAY `shutdown` sends: one past the highest accepted request, or 0, and
/// never more than an earlier GOAWAY.
pub open spec fn goaway_id(highest: Option<u64>, sent: Seq<u64>) -> int {
    let t = match highest {
        None => 0int,
        Some(h) => h + 4,
    };
    if sent.len() > 0 && sent.last() < t {
        sent.last() as int
    } else {
        t
    }
}

/// The highest accepted request ID once `id` is accepted.
pub open spec fn bump(h: Option<u64>, id: u64) -> Option<u64> {
    match h {
        Some(x) => if x < id {
            Some(id)
        } else {
            Some(x)
        },
        None => Some(id),
    }
}

/// `start`'s outputs: our control-stream preamble, if the stream isn't open yet.
pub open spec fn start_outs(c: H3Conn) -> Seq<SpecOutput> {
    if !c.closed() && c.ctrl_bytes().len() == 0 {
        seq![SpecOutput::StreamWrite { stream_id: 3, data: ctrl_preamble(), fin: false }]
    } else {
        Seq::empty()
    }
}

/// `shutdown`'s outputs: `start_outs`, then one GOAWAY(`goaway_id`) frame on stream 3 if that ID
/// is encodable (it isn't only when stream 2^62 - 4 was accepted and no GOAWAY was sent yet).
pub open spec fn shutdown_outs(c: H3Conn) -> Seq<SpecOutput> {
    let g = goaway_id(c.highest_accepted(), c.goaways());
    if c.closed() {
        Seq::empty()
    } else if g <= VARINT_MAX {
        start_outs(c).push(
            SpecOutput::StreamWrite {
                stream_id: 3,
                data: spec_frame_bytes(FRAME_GOAWAY, spec_varint(g as u64)),
                fin: false,
            },
        )
    } else {
        start_outs(c)
    }
}


} // verus!
