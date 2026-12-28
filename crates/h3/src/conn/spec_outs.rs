//! Specs over outputs and RFC quantities that every call guarantees (shared by `H3Conn` and `LegacyH3Conn`).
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




/// The state a request stream starts in.
pub open spec fn fresh_state() -> ReqState {
    ReqState { receiving: true, head: false, send_open: true, resp_open: false, fin_seen: false, is_head: false, no_content: false }
}



//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4
//# An implementation MUST ignore any parameter with an identifier it does not understand.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.1
//# Endpoints MUST NOT consider such settings to have any meaning upon receipt.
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


/// What a peer reset of request stream `id` outputs: our sending part, if still open, is reset
/// (H3_REQUEST_INCOMPLETE if the request never ended, else H3_REQUEST_CANCELLED). A request never
/// heard of, of which the transport says `unread` (no byte of it, nor its FIN, was handed over), is
/// one of the former: its sending part was never written, and nothing else would end it (RFC 9114 §4.1).
pub open spec fn reset_outs(id: u64, st: Option<ReqState>, unread: bool) -> Seq<SpecOutput> {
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
        None => if unread {
            seq![SpecOutput::ResetStream { stream_id: id, code: H3_REQUEST_INCOMPLETE }]
        } else {
            Seq::empty()
        },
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




} // verus!
