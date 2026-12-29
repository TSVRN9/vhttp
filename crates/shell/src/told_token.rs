//! The specs of the step that tells connection `j` of a Stateless Reset whose first bytes name connection `b` (RFC 9000 §10.3.1; row
//! reset-token-addr). Not wired into `Unit` yet, so nothing is proved of them: docs/design/told-token.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use quic::api_spec::conn_api::route_spec;
use quic::datagram::PathId;
use quic::h3_server_api::h3s_held_ok;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
use quictls::api::{accept_kept, key_carried, qs_reset_step};
use quictls::api_spec::qs_view::SpecQuicServer;

use crate::theorem::{conn_open, holds_addr, reset_on_path, units_frame, Addr, SpecServer};

verus! {

/// The connection whose reset token `d` ends in. The one lookup: a table keyed by (address, token) replaces its body.
pub open spec fn token_owner(s: SpecServer, d: Seq<u8>, from: Addr) -> Option<ConnId> {
    quic::route::reset_of(d, s.route)
}

/// Who a datagram from `from` is to tell, and behind whom: its first bytes name `b`, and it ends in the token of an open `j` that knows `from`.
pub open spec fn told_pair(s: SpecServer, d: Seq<u8>, from: Addr) -> Option<(ConnId, ConnId)> {
    match (route_spec(s.route, d), token_owner(s, d, from)) {
        (SpecRoute::Existing(b), Some(j)) if b != j && s.slots.contains_key(b) && s.slots.contains_key(j) && holds_addr(s.slots[j], from)
            && conn_open(s.slots[j].q) => Some((b, j)),
        _ => None,
    }
}

/// `b` took no packet of the datagram and was not reset by it (RFC 9000 §10.3.1 lets the check be skipped where one was taken).
pub open spec fn took_none(before: SpecQuicServer, after: SpecQuicServer) -> bool {
    &&& after.v_conn_spec().rx_log == before.v_conn_spec().rx_log
    &&& after.v_conn_spec().v_phase_spec() is Draining ==> before.v_conn_spec().v_phase_spec() is Draining
}

/// The connection that is told after `b`'s unit, `before` it and `after` it.
pub open spec fn tell_due(before: SpecServer, d: Seq<u8>, from: Addr, after: SpecServer) -> Option<ConnId> {
    match told_pair(before, d, from) {
        Some((b, j)) if after.slots.contains_key(b) && took_none(before.slots[b].q, after.slots[b].q) => Some(j),
        _ => None,
    }
}

/// The step of `j`: the candidate's, on its path with that address (`dispatch_ok`'s `Reset` arm), with no receipt of its own.
pub open spec fn told_step(old: SpecServer, j: ConnId, d: Seq<u8>, from: Addr, now: u64, new: SpecServer) -> bool {
    let tail = d.subrange(d.len() - 16, d.len() as int);
    &&& old.slots.contains_key(j) && new.slots.contains_key(j)
    &&& units_frame(old, new, Some(j)) && new.hist == old.hist && new.route == old.route
    &&& new.slots[j].addrs == old.slots[j].addrs && new.slots[j].started == old.slots[j].started
    &&& exists|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[j].q, tail, now, new.slots[j].q, ev)
        && h3s_held_ok(new.slots[j].q.h3s) && accept_kept(old.slots[j].q, new.slots[j].q) && key_carried(old.slots[j].q, new.slots[j].q)
        && reset_on_path(old.slots[j], from, tail, now, new.slots[j].q, ev)
}

} // verus!
