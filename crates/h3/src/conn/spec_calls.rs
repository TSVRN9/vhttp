//! Specs: what every call guarantees.
use super::*;

verus! {

// =============================================================================
// Specs: what every call guarantees
// =============================================================================

/// What every call guarantees: the invariant, outputs only appended, nothing at all once
/// closed, a CloseConnection only as the closing call's last output, our control-stream bytes
/// extended by exactly what this call wrote on stream 3, and GOAWAYs only appended.
pub open spec fn step(c0: H3Conn, c1: H3Conn, o0: Seq<Output>, o1: Seq<Output>) -> bool {
    &&& c1.wf()
    &&& extends(o0, o1)
    &&& c0.closed() ==> c1.closed() && o1 == o0 && c1.spec_h3() == c0.spec_h3()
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


/// Unidirectional stream `id` is as it was (`frame`'s clause at the stream a call names).
pub open spec fn uni_kept(c0: H3Conn, c1: H3Conn, id: u64) -> bool {
    c1.uni_known(id) == c0.uni_known(id) && c1.uni_hist(id) == c0.uni_hist(id)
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
            resp_open: s0.resp_open,
            fin_seen: fin,
            is_head: s0.is_head || head_req(o),
            no_content: s0.no_content,
        },
    )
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
            ReqState { receiving: false, head: false, send_open: false, resp_open: false, fin_seen: false, is_head: false, no_content: false },
        )
    })
    &&& c0.req_known(id) && !c0.req_receiving(id) ==> o == Seq::<SpecOutput>::empty() && !c1.closed()
        && !c1.req_receiving(id) && c1.req_respondable(id) == c0.req_respondable(id) && (
    c1.req_known(id) ==> c1.req_state(id) == Some(
        ReqState { fin_seen: c0.req_state(id)->0.fin_seen || fin, ..c0.req_state(id)->0 },
    ) && c1.req_hist(id) == c0.req_hist(id))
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
