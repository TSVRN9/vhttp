//! `SpecH3Server`: the view of the h3-over-QUIC glue (today's `quic::h3_server::H3Server`, `H3ServerApi`'s planned
//! `H3ServerG<C, H>`, design §9.6): the connection's and h3's views, the pending response queue, and the ghost write
//! history `H3Server` keeps (`emitted`, `written`, `parts`). The accessors below have `H3Server`'s names and bodies,
//! so its ensures read the same over the view. `refused` is 9b4 D12's reset ID set (fill H3-4); no relation of
//! today's reads it.
use vstd::prelude::*;

use super::conn_view::SpecConn;
use h3::api_spec::h3_view::SpecH3;
use h3::message::SpecRequest;

verus! {

/// One queued response write: stream, bytes, how far written, FIN.
pub struct SpecPending {
    pub id: u64,
    pub data: Seq<u8>,
    pub off: nat,
    pub fin: bool,
}

/// The bytes the pending queue holds (each entry's data, whole: an entry's memory is held until it is removed).
pub open spec fn h3s_pending_bytes(p: Seq<SpecPending>) -> nat
    decreases p.len(),
{
    if p.len() == 0 {
        0
    } else {
        h3s_pending_bytes(p.drop_last()) + p.last().data.len()
    }
}

/// All that waits in the queue is our control stream's (its preamble, our GOAWAYs): no request's output does.
pub open spec fn pq_ctrl(p: Seq<SpecPending>) -> bool {
    forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]).id == 3
}

/// No entry of a request stream waits in vain: it has bytes left to hand over, and its stream was not reset (once h3 has
/// heard every event the connection holds). `F_CALLS` entries are tried a pump, so dead ones would hold live ones up.
#[verifier::opaque]
pub open spec fn pend_live(c: SpecConn, p: Seq<SpecPending>) -> bool {
    &&& forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id % 4 == 0 ==> p[i].off < p[i].data.len()
    &&& c.streams.events.len() == 0 ==> (c.streams.streams matches Some(s) ==> forall|i: int|
        0 <= i < p.len() && (#[trigger] p[i]).id % 4 == 0 ==> !s.send_reset(p[i].id))
}

/// A response of the application's that was refused, and the request it was for.
pub struct SpecRefusal {
    pub req: h3::message::SpecRequest,
    pub resp: h3::message::SpecResponse,
    pub fin: bool,
}

pub struct SpecH3Server {
    pub conn: SpecConn,
    pub h3: SpecH3,
    /// h3 has opened its control stream (`start`).
    pub started: bool,
    pub pending: Seq<SpecPending>,
    /// The requests cancelled because the application's response was refused (ruling REJ-R1).
    pub refused: Map<u64, SpecRefusal>,
    /// Per stream, every byte the peer sent on it that reached h3 (or would have, had h3 not closed), in order.
    pub heard: spec_fn(u64) -> Seq<u8>,
    /// Per stream, every byte h3 emitted, every byte passed to `stream_write`, and the streams whose queue was purged.
    pub emitted: spec_fn(u64) -> Seq<u8>,
    pub written: spec_fn(u64) -> Seq<u8>,
    /// The request streams on which h3 wrote a piece of a response that did not end it (`send_response` without FIN, `send_body`).
    pub parts: Set<u64>,
    /// C34 (ruling COORD-R6): the request heads h3 handed out whose answer the application has not given, by stream
    /// (`next_request` returns the least).
    pub held: Map<u64, SpecRequest>,
}

impl SpecH3Server {
    pub open spec fn v_conn_spec(&self) -> SpecConn {
        self.conn
    }

    pub open spec fn v_h3_spec(&self) -> SpecH3 {
        self.h3
    }

    pub open spec fn v_started_spec(&self) -> bool {
        self.started
    }

    /// No output of an earlier request waits. (What waits on our control stream holds no response up.)
    pub open spec fn v_idle_spec(&self) -> bool {
        pq_ctrl(self.pending)
    }

    pub open spec fn v_heard(&self, id: u64) -> Seq<u8> {
        (self.heard)(id)
    }

    pub open spec fn v_emitted(&self, id: u64) -> Seq<u8> {
        (self.emitted)(id)
    }

    pub open spec fn v_written(&self, id: u64) -> Seq<u8> {
        (self.written)(id)
    }

}

} // verus!
