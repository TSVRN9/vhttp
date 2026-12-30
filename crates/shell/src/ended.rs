//! Clause E5 of the master statement (docs/master-theorem.md) over the server's run: no connection ends in silence without a
//! stated ground. A connection ends when its phase becomes Closed: from there it sends nothing, not even a CONNECTION_CLOSE. In
//! every run (`run_ok`) that happens in one unit, and the unit says why (`ended_by`): a deadline of the connection's passed, or
//! it had nowhere left to send, or no packet number left. A slot goes only when its connection had ended.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::conn_stranded;
use quic::h3s_event::AppEvent;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_api::route_spec;
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::{lemma_accept_end, lemma_end_ground, lemma_end_transmit};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::{conn_ended, end_ground, end_ok, qs_reset_step};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

/// A call of a transmit unit on `slot` ended the connection: a space can number no packet more (`conn_pn_spent`), or it had
/// nowhere to send.
pub open spec fn ended_in_send(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> bool {
    exists|chain: Seq<SpecQuicServer>, paths: Seq<PathId>, j: int|
        #![trigger sends_chain(old, slot, now, new, chain, paths), chain[j]]
        sends_chain(old, slot, now, new, chain, paths) && 0 <= j < chain.len() - 1 && !conn_ended(chain[j]) && conn_ended(
            chain[j + 1],
        ) && end_ground(chain[j].v_conn_spec(), chain[j + 1].v_conn_spec(), None, true)
}

/// Why unit `u` ended connection `c`: the timer's unit, at one of the connection's deadlines (`timer_ground`: idle, the
/// handshake's, the closing or draining period's end) or as a path failed with no other to use; a transmit, with a space that can
/// number no packet more (`conn_pn_spent`: out of numbers, or at the AEAD limit of its one key); or any, with nowhere to send: every connection ID the client gave retired, and no other path (`conn_stranded`).
pub open spec fn ended_by(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    match u {
        Unit::Timer { now, .. } => old.slots.contains_key(c) && end_ground(
            old.slots[c].q.v_conn_spec(),
            new.slots[c].q.v_conn_spec(),
            Some(now),
            false,
        ),
        Unit::Transmit { slot, now } => c == slot && ended_in_send(old, slot, now, new),
        _ => conn_stranded(new.slots[c].q.v_conn_spec()),
    }
}

/// E5 for one unit: each connection that is ended after it and was not before has its ground, and only a connection that had ended
/// loses its slot.
pub open spec fn ends_said(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    &&& forall|c: ConnId| #[trigger] new.slots.contains_key(c) && conn_ended(new.slots[c].q) && !(old.slots.contains_key(c)
        && conn_ended(old.slots[c].q)) ==> ended_by(old, u, new, c)
    &&& forall|c: ConnId| #[trigger] old.slots.contains_key(c) && !new.slots.contains_key(c) ==> conn_ended(old.slots[c].q)
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The first call of the chain that ended the connection.
proof fn lemma_chain_end(chain: Seq<SpecQuicServer>, n: int) -> (j: int)
    requires
        0 <= n < chain.len(),
        !conn_ended(chain[0]),
        conn_ended(chain[n]),
    ensures
        0 <= j < n,
        !conn_ended(chain[j]),
        conn_ended(chain[j + 1]),
    decreases n,
{
    if conn_ended(chain[n - 1]) {
        lemma_chain_end(chain, n - 1)
    } else {
        n - 1
    }
}

/// A step by any of the server's calls but the timer's and `transmit`.
proof fn lemma_end_moved(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b) || exists|end: bool, now: u64| #[trigger] part_step(a, end, now, b),
    ensures
        end_ok(a, b, None, false),
{
    lemma_end_ground(a, b, Seq::empty(), 0, 0, arbitrary(), Seq::empty(), Seq::empty(), (0, 0, 0), None, Seq::empty());
}

proof fn lemma_end_send(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        conn_ended(new.slots[slot].q),
        !conn_ended(old.slots[slot].q),
    ensures
        ended_in_send(old, slot, now, new),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
        sends_chain(old, slot, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let j = lemma_chain_end(chain, k + 1);
    if j < k {
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, j));
        if let Ev::Sent { bytes, .. } = new.hist[old.hist.len() + j] {
            lemma_end_transmit(chain[j], now, chain[j + 1], Some(paths[j]), bytes);
        }
    } else {
        lemma_end_transmit(chain[j], now, chain[j + 1], None, Seq::empty());
    }
}

/// A datagram for a connection of the server's.
#[verifier::spinoff_prover]
proof fn lemma_end_existing(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        route_spec(old.route, d) == SpecRoute::Existing(c),
    ensures
        ends_said(old, Unit::Datagram { d, from, now, rnd }, new),
{
    if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) {
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(old.slots[c], from, path, new.slots[c]) && #[trigger]
            receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
        lemma_end_ground(old.slots[c].q, new.slots[c].q, d, path, now, rnd, Seq::empty(), ev, (0, 0, 0), None, Seq::empty());
    }
}

/// A datagram that opens a connection, or is refused one.
#[verifier::spinoff_prover]
proof fn lemma_end_initial(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        shell_route(old, d, from) == SpecRoute::NewInitial,
    ensures
        ends_said(old, Unit::Datagram { d, from, now, rnd }, new),
{
    hide(quictls::api::accept_kept);
    hide(unmatched_ok);
    if accepted(old, d, from, now, rnd, new) {
        let k = rand_keyed(rnd, old.cfg.reset_key);
        let (c, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
            new.slots.contains_key(c) && !old.slots.contains_key(c) && #[trigger]
            accepted_ok(d, 0, now, k, tp, Some(new.slots[c].q), ev) && units_frame(old, new, Some(c));
        lemma_accept_end(d, 0, now, k, tp, new.slots[c].q, ev);
    }
}

/// A datagram that ends in a token of a connection's.
#[verifier::spinoff_prover]
proof fn lemma_end_reset(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        shell_route(old, d, from) == SpecRoute::Reset(c),
    ensures
        ends_said(old, Unit::Datagram { d, from, now, rnd }, new),
{
    if old.slots.contains_key(c) {
        let tail = d.subrange(d.len() - 16, d.len() as int);
        let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
        lemma_end_ground(old.slots[c].q, new.slots[c].q, tail, 0, now, rnd, Seq::empty(), ev, (0, 0, 0), None, Seq::empty());
    }
}

proof fn lemma_end_datagram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        ends_said(old, Unit::Datagram { d, from, now, rnd }, new),
{
    match shell_route(old, d, from) {
        SpecRoute::Existing(c) => lemma_end_existing(old, d, from, now, rnd, new, c),
        SpecRoute::NewInitial => lemma_end_initial(old, d, from, now, rnd, new),
        SpecRoute::Reset(c) => lemma_end_reset(old, d, from, now, rnd, new, c),
        _ => {
            assert(new.slots == old.slots);
        },
    }
}

proof fn lemma_end_timer(old: SpecServer, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        unit_step(old, Unit::Timer { now, rnd }, new),
    ensures
        ends_said(old, Unit::Timer { now, rnd }, new),
{
    let (c, ev) = choose|c: ConnId, ev: Seq<AppEvent>|
        old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger]
        timeout_step(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev) && units_frame(old, new, Some(c));
    lemma_end_ground(old.slots[c].q, new.slots[c].q, Seq::empty(), 0, now, rnd, rnd.conn, ev, (0, 0, 0), None, Seq::empty());
}

proof fn lemma_end_pump(old: SpecServer, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        unit_step(old, Unit::Pump { now, rnd }, new),
    ensures
        ends_said(old, Unit::Pump { now, rnd }, new),
{
    let (c, ev, prog) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger]
        pump_step(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c));
    lemma_end_ground(old.slots[c].q, new.slots[c].q, Seq::empty(), 0, now, rnd, Seq::empty(), ev, prog, None, Seq::empty());
}

/// Every unit says why it ended what it ended.
pub proof fn lemma_unit_ends(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
    ensures
        ends_said(old, u, new),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_end_datagram(old, d, from, now, rnd, new),
        Unit::Timer { now, rnd } => lemma_end_timer(old, now, rnd, new),
        Unit::Pump { now, rnd } => lemma_end_pump(old, now, rnd, new),
        Unit::Transmit { slot, now } => {
            if conn_ended(new.slots[slot].q) && !conn_ended(old.slots[slot].q) {
                lemma_end_send(old, slot, now, new);
            }
        },
        Unit::Observe { e } => {
            assert(new.slots == old.slots);
        },
        Unit::Slot { c } => {
            if new.slots.contains_key(c) {
                lemma_end_moved(old.slots[c].q, new.slots[c].q);
            }
        },
        Unit::Part { c, end, now } => {
            assert(part_step(old.slots[c].q, end, now, new.slots[c].q));
            lemma_end_moved(old.slots[c].q, new.slots[c].q);
        },
        Unit::Deferred { .. } => {},
        Unit::Dropped { .. } => {},
        Unit::Told { c, d, from, now } => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_end_ground(old.slots[c].q, new.slots[c].q, tail, 0, now, arbitrary(), Seq::empty(), ev, (0, 0, 0), None, Seq::empty());
        },
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// E5 over the run: every unit says why it ended what it ended.
pub open spec fn ends_ok(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int| 0 <= i < units.len() ==> ends_said(run[i], #[trigger] units[i], run[i + 1])
}

pub proof fn lemma_ends(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
    ensures
        ends_ok(run, units),
{
    assert forall|i: int| 0 <= i < units.len() implies ends_said(run[i], #[trigger] units[i], run[i + 1]) by {
        lemma_unit_ends(run[i], units[i], run[i + 1]);
    }
}

} // verus!
