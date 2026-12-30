//! D1 over the run (docs/master-theorem.md; a conjunct of `closes_ok`): every unit that left a connection Closing, which was
//! not Closing before it, recorded a code the RFCs give for what the unit did (`closed_by`; the reasons are quictls
//! closing_why.rs's). The server's own reasons are among them: H3_NO_ERROR when asked to stop, a TLS internal_error when it
//! cannot sign, the AEAD's limits. A connection that recorded a close and had left Closing by the unit's end (a stateless
//! reset after it) sends no CONNECTION_CLOSE and needs no reason. Connections that end with no CONNECTION_CLOSE are ended.rs's.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::{conn_api::route_spec, p10a::tp_for};
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
use quic::tp::TransportParams;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::{qs_end_step, qs_reset_step};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]  // spec fns and proof fns: erased in a plain build
use quictls::closing::lemma_close_kept;
#[cfg(verus_keep_ghost)]  // spec fns and proof fns: erased in a plain build
use quictls::closing_why::{
    accept_why, end_why, lemma_accept_why, lemma_end_why, lemma_no_close, lemma_pump_why, lemma_receive_why, lemma_reset_why,
    lemma_timeout_why, lemma_transmit_why, pump_why, receive_why, reset_why, timeout_why, transmit_why,
};

verus! {

pub open spec fn is_closing(q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Closing
}

/// A call of a transmit unit on `slot` closed the connection, and only for the AEAD's limits (`transmit_why`).
pub open spec fn closed_in_send(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> bool {
    exists|chain: Seq<SpecQuicServer>, paths: Seq<PathId>, j: int|
        #![trigger sends_chain(old, slot, now, new, chain, paths), chain[j]]
        sends_chain(old, slot, now, new, chain, paths) && 0 <= j < chain.len() - 1 && conn_open(chain[j]) && is_closing(
            chain[j + 1],
        ) && transmit_why(chain[j], now, j < paths.len(), chain[j + 1])
}

/// The datagram `d` closed connection `c`, or opened it and closed it at once.
pub open spec fn closed_by_datagram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId) -> bool {
    let q = new.slots[c].q;
    if old.slots.contains_key(c) {
        conn_open(old.slots[c].q) && match shell_route(old, d, from) {
            SpecRoute::Existing(r) => r == c && exists|path: PathId| #[trigger]
                receive_why(old.slots[c].q, d, path, now, rnd, q) && path_of(old.slots[c], from, path, new.slots[c]),
            // of the datagram nothing but its last 16 bytes was read: h3 was pumped after it
            SpecRoute::Reset(r) => r == c && reset_why(old.slots[c].q, d.subrange(d.len() - 16, d.len() as int), now, q),
            _ => false,
        }
    } else {
        exists|tp: TransportParams| tp_for(tp, old.cfg.params, token_od(old, d, from, now)) && #[trigger]
            accept_why(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, q)
    }
}

/// Why unit `u` closed connection `c`. The units that do not appear close nothing.
pub open spec fn closed_by(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => closed_by_datagram(old, d, from, now, rnd, new, c),
        Unit::Told { c: e, d, now, .. } => c == e && old.slots.contains_key(c) && conn_open(a) && reset_why(a, d.subrange(d.len() - 16, d.len() as int), now, b),
        Unit::Timer { now, rnd } => old.slots.contains_key(c) && conn_open(a) && timeout_why(a, now, rnd.conn, b),
        Unit::Pump { now, rnd } => old.slots.contains_key(c) && conn_open(a) && pump_why(a, now, rnd, b),
        Unit::Transmit { slot, now } => c == slot && closed_in_send(old, slot, now, new),
        Unit::Part { c: p, .. } => c == p && old.stop && conn_open(a) && end_why(a, b),
        _ => false,
    }
}

/// D1 for one unit.
pub open spec fn closes_said(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] new.slots.contains_key(c) && is_closing(new.slots[c].q) && !(old.slots.contains_key(c)
        && is_closing(old.slots[c].q)) ==> closed_by(old, u, new, c)
}

/// The first call of the chain that closed the connection.
proof fn lemma_chain_closed(chain: Seq<SpecQuicServer>, n: int) -> (j: int)
    requires
        0 <= n < chain.len(),
        !is_closing(chain[0]),
        is_closing(chain[n]),
    ensures
        0 <= j < n,
        !is_closing(chain[j]),
        is_closing(chain[j + 1]),
    decreases n,
{
    if is_closing(chain[n - 1]) {
        lemma_chain_closed(chain, n - 1)
    } else {
        n - 1
    }
}

#[verifier::spinoff_prover]
proof fn lemma_send_closed(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        is_closing(new.slots[slot].q),
        !is_closing(old.slots[slot].q),
    ensures
        closed_in_send(old, slot, now, new),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
        sends_chain(old, slot, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let j = lemma_chain_closed(chain, k + 1);
    lemma_close_kept(chain[j], chain[j + 1]);
    if j < k {
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, j));
        if let Ev::Sent { bytes, .. } = new.hist[old.hist.len() + j] {
            lemma_transmit_why(chain[j], now, chain[j + 1], Some(paths[j]), bytes);
        }
    } else {
        lemma_transmit_why(chain[j], now, chain[j + 1], None, Seq::empty());
    }
}

#[verifier::spinoff_prover]
proof fn lemma_datagram_closed(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        new.slots.contains_key(c),
        is_closing(new.slots[c].q),
        !(old.slots.contains_key(c) && is_closing(old.slots[c].q)),
    ensures
        closed_by_datagram(old, d, from, now, rnd, new, c),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match shell_route(old, d, from) {
        SpecRoute::Existing(r) => {
            assert(old.slots.contains_key(r) && delivered(old, r, d, from, now, rnd, new));
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[r], from, path, new.slots[r]) && #[trigger]
                receive_step(old.slots[r].q, d, path, now, rnd, new.slots[r].q, ev);
            assert(r == c);
            lemma_close_kept(a, b);
            lemma_receive_why(a, d, path, now, rnd, b, ev);
        },
        SpecRoute::NewInitial => {
            assert(accepted(old, d, from, now, rnd, new));
            let (k, tp, ev) = choose|k: ConnId, tp: TransportParams, ev: Seq<AppEvent>|
                new.slots.contains_key(k) && !old.slots.contains_key(k) && tp_for(tp, old.cfg.params, token_od(old, d, from, now))
                    && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[k].q), ev) && units_frame(old, new, Some(k));
            assert(c == k);
            lemma_accept_why(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, b, ev);
        },
        SpecRoute::Reset(r) => {
            assert(r == c);
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            lemma_close_kept(a, b);
            lemma_reset_why(a, tail, now, b, ev);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unit_closed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        is_closing(new.slots[c].q),
        !(old.slots.contains_key(c) && is_closing(old.slots[c].q)),
    ensures
        closed_by(old, u, new, c),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    lemma_close_kept(a, b);
    lemma_no_close(a, b);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_datagram_closed(old, d, from, now, rnd, new, c),
        Unit::Told { c: e, d, from, now } => {
            assert(c == e);
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            lemma_reset_why(a, tail, now, b, ev);
        },
        Unit::Timer { now, rnd } => {
            let (k, ev) = choose|k: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(k) && new.slots.contains_key(k) && #[trigger]
                timeout_step(old.slots[k].q, now, rnd.conn, new.slots[k].q, ev) && units_frame(old, new, Some(k));
            assert(k == c);
            lemma_timeout_why(a, now, rnd.conn, b, ev);
        },
        Unit::Pump { now, rnd } => {
            let (k, ev, prog) = choose|k: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(k) && new.slots.contains_key(k) && #[trigger]
                pump_step(old.slots[k].q, now, rnd, new.slots[k].q, ev, prog) && units_frame(old, new, Some(k));
            assert(k == c);
            lemma_pump_why(a, now, rnd, b, ev, prog);
        },
        Unit::Transmit { slot, now } => {
            assert(c == slot);
            lemma_send_closed(old, slot, now, new);
        },
        Unit::Part { c: p, end, now } => {
            assert(c == p);
            assert(part_step(a, end, now, b));
            if qs_end_step(a, b, now) {
                lemma_end_why(a, b, now);
            }
        },
        _ => {},
    }
}

/// D1 for every unit.
pub proof fn lemma_closes_said(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
    ensures
        closes_said(old, u, new),
{
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) && is_closing(new.slots[c].q) && !(old.slots.contains_key(c)
        && is_closing(old.slots[c].q)) implies closed_by(old, u, new, c) by {
        lemma_unit_closed(old, u, new, c);
    }
}

} // verus!
