//! The constants, specs and small lemmas of shell's `units_g::tail_view` that the modules below it read.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::compose::slot_tail;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::units::{request_met, slot_inv, slots_inv, tail_served, torn, unit_served, units_inv, work_due};
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_req_due;
#[cfg(verus_keep_ghost)]
use quic::api::route::route_step_remove_conn;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::route::{ConnId, SpecTable, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// The shell's calls after the main step: each moves the connection by one of the shell's relations and the table by
/// its CID poll only (`route_by_poll`, T1's (a)), each response with its request's authority judged by `names`.
pub open spec fn tail_chain(names: Seq<Seq<u8>>, qs: Seq<SpecQuicServer>, ts: Seq<SpecTable>, c: ConnId) -> bool {
    &&& qs.len() > 0 && qs.len() == ts.len()
    &&& forall|i: int| 0 <= i < qs.len() - 1 ==> #[trigger] route_by_poll(qs[i], qs[i + 1], c, ts[i], ts[i + 1])
        && authority_judged(names, qs[i], qs[i + 1])
}

/// N8's premise (`quictls::api::lemma_drained_droppable`, with `qs_inv` and `conn_inv` from `lemma_wf`): a Closed,
/// retired connection with nothing backlogged, its CID updates polled and its reset tokens in sync, which is droppable.
pub open spec fn drained(q: SpecQuicServer) -> bool {
    &&& torn(q)
    &&& !q.v_has_backlog_spec()
}

/// What the shell's own calls `qs` did: the next request answered, unless none was due before one of them; a connection
/// Closed at their start is retired, its CID updates polled.
#[verifier::opaque]
pub open spec fn tail_done(qs: Seq<SpecQuicServer>) -> bool {
    &&& exists|j: int| 0 <= j < qs.len() && #[trigger] met_at(qs, j)
    &&& qs[0].v_conn_spec().v_phase_spec() is Closed ==> torn(qs.last())
}

pub open spec fn met_at(qs: Seq<SpecQuicServer>, j: int) -> bool {
    !h3s_req_due(qs[j].h3s) || j + 1 < qs.len() && shell_answered(qs[j], qs[j + 1])
}

} // verus!
