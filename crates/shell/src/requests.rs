//! Clause E2 of the master statement (docs/master-theorem.md) over the server's views: no request is owed an answer while the
//! server sleeps. A turn waits for a datagram only when it began with an empty backlog ring and no timer due (`slept_at_rest`,
//! an ensures of `Server::turn` over the waits its `Io` counts, each one `ppoll`); every connection with work left
//! is on the ring (`units_inv`, `work_due`); and a request h3 lets the application answer is such work, unless earlier output
//! waits for the client (its flow control or congestion window), or the connection has ended.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units::{timer_due, units_inv, work_due};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::wire::Seen;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::h3_server_api::{h3s_held_ok, h3s_req_due};
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Connection `q` owes no request an answer: it has ended, or bytes of an earlier answer wait for the client's credit or the
/// congestion window, or every request h3 has taken whole or in part is answered.
pub open spec fn none_owed(q: SpecQuicServer) -> bool {
    ||| !(q.v_conn_spec().v_phase_spec() is Open)
    ||| q.h3s.h3.v_closed()
    ||| q.h3s.pending.len() > 0
    ||| forall|id: u64| !#[trigger] q.h3s.h3.v_req_answerable(id)
}

/// E2: with an empty backlog ring, no connection has work left (`work_due`) and none owes a request an answer.
pub open spec fn rested(s: SpecServer) -> bool {
    s.backlog.len() == 0 ==> forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> !work_due(s.slots[c].q) && none_owed(s.slots[c].q)
}

/// What a turn that slept began with: the backlog ring empty, no connection with work left, no request owed an answer, and no
/// timer due.
pub open spec fn at_rest(s: SpecServer) -> bool {
    &&& s.backlog.len() == 0
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> !work_due(s.slots[c].q) && none_owed(s.slots[c].q)
    &&& !timer_due(s, s.last_now)
}

/// From `a` to `b`, what went through a turn's `Io`: it waited at most once, and only when it began at rest (`v`).
pub open spec fn slept_at_rest(a: Seen, b: Seen, v: SpecServer) -> bool {
    b.waits == a.waits || b.waits == a.waits + 1 && at_rest(v)
}

proof fn lemma_none_owed(q: SpecQuicServer)
    requires
        h3s_held_ok(q.h3s),
        !work_due(q),
    ensures
        none_owed(q),
{
    reveal(work_due);
    reveal(quic::h3_server_api::h3s_held_at);
    if !none_owed(q) {
        let id = choose|id: u64| #[trigger] q.h3s.h3.v_req_answerable(id);
        assert(q.h3s.held.contains_key(id));
        assert(q.h3s.held.dom().contains(id));
        assert(q.h3s.held.dom().len() > 0);
        assert(false);
    }
}

pub proof fn lemma_rested(s: SpecServer)
    requires
        units_inv(s),
        slots_held(s),
    ensures
        rested(s),
{
    if s.backlog.len() == 0 {
        assert forall|c: ConnId| #[trigger] s.slots.contains_key(c) implies !work_due(s.slots[c].q) && none_owed(s.slots[c].q) by {
            assert(!s.backlog.contains(c));
            lemma_none_owed(s.slots[c].q);
        }
    }
}

} // verus!
