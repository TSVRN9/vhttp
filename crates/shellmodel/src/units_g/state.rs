//! The constants, specs and small lemmas of shell's `units_g::state` that the modules below it read.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use quic::rfc_resets::tokens_held;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units::{units_inv, UnitOut};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::wake::{armed, timers_armed};
use quic::admission::RetryKey;
use quic::stateless::ResetKey;
#[allow(unused_imports)]
use quic::api::p10a::AdmissionApi;
use loader::load::names::Names;
#[cfg(verus_keep_ghost)]  // the bound of T7's sum
use loader::load::names::NAMES_MEM;
#[cfg(verus_keep_ghost)]
use tls::config::CFG_MEM;
use quic::api::route::RouteApi;
#[allow(unused_imports)]
use quic::datagram::PathId;
use quic::path::MAX_PATHS;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::route::{ConnId, MAX_CONNS};
use quic::tp::TransportParams;
#[allow(unused_imports)]
use quictls::api::QuicServerApi;
use tls::config::ServerConfig;

verus! {

/// T7: a slot of the table, its connection's inline fields included (rustc checks it at the shipped types,
/// qsg_needs.rs): the table is made whole at boot, so an empty slot takes as much.
pub const SLOT_BYTES: usize = 16384;

} // verus!
