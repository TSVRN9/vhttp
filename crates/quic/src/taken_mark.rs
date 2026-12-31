//! What the server reads of a connection before and after a datagram that names it, to tell whether it may be another
//! connection's Stateless Reset (RFC 9000 §10.3.1; docs/design/told-token.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
use crate::payload::PacketKind;

verus! {

/// The packet numbers each space has processed, and what became of the connection.
#[derive(Clone, Copy)]
pub struct TakenMark {
    pub initial: u64,
    pub handshake: u64,
    pub one_rtt: u64,
    pub open: bool,
    pub draining: bool,
    /// Closed by us for the AEAD limit (RFC 9001 §6.6): the one close of an open connection that no packet causes.
    pub aead: bool,
    /// Closing, by us, for a key update that came too early (RFC 9001 §6): the packet that shows it is refused once it
    /// has authenticated, and its number is not counted.
    pub update: bool,
}

pub open spec fn closed_for_aead(c: Option<(bool, u64, Seq<u8>)>) -> bool {
    c matches Some((app, code, _)) && !app && code == crate::codes::AEAD_LIMIT_REACHED
}

pub open spec fn closed_for_update(c: Option<(bool, u64, Seq<u8>)>) -> bool {
    c matches Some((app, code, _)) && !app && code == crate::codes::KEY_UPDATE_ERROR
}

pub open spec fn taken_mark_of(v: SpecConn) -> TakenMark {
    TakenMark {
        initial: v.v_recv(PacketKind::Initial).taken_spec(),
        handshake: v.v_recv(PacketKind::Handshake).taken_spec(),
        one_rtt: v.v_recv(PacketKind::OneRtt).taken_spec(),
        open: v.v_phase_spec() is Open,
        draining: v.v_phase_spec() is Draining,
        aead: closed_for_aead(v.v_close_spec()),
        update: v.v_phase_spec() is Closing && closed_for_update(v.v_close_spec()),
    }
}

/// Between the two marks no packet was processed, nothing began the draining, and nothing ended an open connection but the
/// AEAD limit.
pub open spec fn mark_stood(a: TakenMark, b: TakenMark) -> bool {
    &&& a.initial == b.initial && a.handshake == b.handshake && a.one_rtt == b.one_rtt
    &&& b.draining ==> a.draining
    &&& a.open && !b.open ==> b.aead
}

} // verus!
