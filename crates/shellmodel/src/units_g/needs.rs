//! The constants, specs and small lemmas of shell's `units_g::needs` that the modules below it read.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::theorem::{holds_id, part_step, initial_od, shell_moved, shell_sent, slot_droppable};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::qs_inv;
use byteq::budget::Budget;
#[allow(unused_imports)]
use quic::datagram::PathId;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::{qs_events, qs_poll_cids_step, x_qs_call, polled_out};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::{log_fresh, route_fold, route_valid};
#[allow(unused_imports)]
use quic::route::CidUpdate;
use quictls::api::QuicServerApi;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::*;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

/// The connection's CID update log (N5).
pub open spec fn qlog(v: SpecQuicServer) -> Seq<CidUpdate> {
    v.v_conn_spec().v_updates_spec()
}

pub open spec fn no_adds(l: Seq<CidUpdate>) -> bool {
    forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]) is Add)
}

/// N9's clause for one call whose random input has CID ranges `ks`: from a log without `Add`s, every `Add` it leaves
/// is one of `ks`, and no two share a key when the ranges are distinct.
pub open spec fn issues_from(l0: Seq<CidUpdate>, l1: Seq<CidUpdate>, ks: Seq<Seq<u8>>) -> bool {
    no_adds(l0) ==> {
        &&& forall|i: int| 0 <= i < l1.len() && (#[trigger] l1[i]) is Add ==> ks.contains(l1[i]->Add_0@)
        &&& ks.no_duplicates() ==> forall|i: int, j: int|
            0 <= i < j < l1.len() && (#[trigger] l1[i]) is Add && (#[trigger] l1[j]) is Add ==> l1[i]->Add_0@
                != l1[j]->Add_0@
    }
}

} // verus!
