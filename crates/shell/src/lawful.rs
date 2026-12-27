//! At every view of a run, each open connection's paths stand where lawful histories left them (RFC 9000 §8.1, §8.2;
//! `quic::api_spec::conn_fed::trs_lawful`). What a connection waits for on a path, and what it had answered there, is read off its history
//! by this (`waited.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{lemma_same_still, lemma_unit_still, slot_still};
use crate::exact::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::path_still::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::lemma_feds_transmit;
use h3::message::SpecResponse;

verus! {

/// Slot `c`'s connection is lawful so far as its paths go, while it is open.
pub open spec fn law_of(q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Open ==> trs_lawful(q.h3s.conn)
}

#[verifier::opaque]
pub open spec fn laws(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> law_of(s.slots[c].q)
}

/// The same paths of a connection open before.
proof fn lemma_law_as(a: SpecQuicServer, b: SpecQuicServer)
    requires
        law_of(a),
        b.h3s.conn.v_phase_spec() is Open ==> paths_as(b, a),
        conn_fed(a.h3s.conn, b.h3s.conn, None, 0),
    ensures
        law_of(b),
{
    reveal(conn_fed);
    reveal(echoes_fed);
    reveal(trs_lawful);
}

/// The shell's own calls.
proof fn lemma_law_calls(a: SpecQuicServer, b: SpecQuicServer)
    requires
        law_of(a),
        conn_fed(a.h3s.conn, b.h3s.conn, None, 0),
        shell_moved(a, b) || exists|end: bool, now: u64| #[trigger] part_step(a, end, now, b),
    ensures
        law_of(b),
{
    if b.h3s.conn.v_phase_spec() is Open {
        lemma_still_shell(a, b);
        if shell_answered(a, b) {
            let (id, r, fin, ev, rr) = choose|id: u64, r: SpecResponse, fin: bool, ev: Seq<AppEvent>, rr: Result<(), SendError>| #[trigger]
                respond_step(a, id, r, fin, b, ev, rr) && quic::h3_server_api::h3s_next_req(a.h3s, id) && rr != Err::<(), SendError>(SendError::Busy);
            assert(respond_step(a, id, r, fin, b, ev, rr));
        }
    }
    lemma_law_as(a, b);
}

/// A datagram.
#[verifier::spinoff_prover]
proof fn lemma_law_dgram(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Datagram,
        old.slots.contains_key(c) ==> law_of(old.slots[c].q),
        new.slots.contains_key(c),
    ensures
        law_of(new.slots[c].q),
{
    if let Unit::Datagram { d, from, now, rnd } = u {
        let b = new.slots[c].q;
        assert(dispatch_ok(old, d, from, now, rnd, new));
        if !old.slots.contains_key(c) {
            let r = crate::compose::lemma_new_slot_accepted(old, u, new, c);
            reveal(accepted_ok);
        } else {
            let a = old.slots[c].q;
            match route_spec(old.route, d) {
                SpecRoute::Existing(e) if old.slots.contains_key(e) && delivered(old, e, d, from, now, rnd, new) => {
                    if e == c {
                        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                            path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(a, d, path, now, rnd, b, ev);
                        reveal(receive_step);
                    } else {
                        assert(new.slots[c] == old.slots[c]);
                    }
                },
                SpecRoute::Reset(e) if e == c => {
                    let tail = d.subrange(d.len() - 16, d.len() as int);
                    let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
                    lemma_unit_still(old, u, new, c);
                    lemma_still_reset(a, tail, now, b, ev);
                    lemma_law_as(a, b);
                },
                SpecRoute::NewInitial => {
                    assert(initial_ok(old, d, from, now, rnd, new));
                    assert(new.slots[c] == old.slots[c]);
                },
                _ => {
                    assert(new.slots[c] == old.slots[c]);
                },
            }
        }
    }
}

/// A timer or a pump.
#[verifier::spinoff_prover]
proof fn lemma_law_turn(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Timer || u is Pump,
        old.slots.contains_key(c) ==> law_of(old.slots[c].q),
        new.slots.contains_key(c),
    ensures
        law_of(new.slots[c].q),
{
    match u {
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev)
                    && units_frame(old, new, Some(e));
            reveal(timeout_step);
            assert(e == c || new.slots[c] == old.slots[c]);
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(old.slots[e].q, now, rnd, new.slots[e].q, ev, prog)
                    && units_frame(old, new, Some(e));
            reveal(pump_step);
            assert(e == c || new.slots[c] == old.slots[c]);
        },
        _ => {},
    }
}

/// The datagrams of one turn: the last poll says it.
#[verifier::spinoff_prover]
proof fn lemma_sends_lawful(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
        law_of(old.slots[c].q),
    ensures
        law_of(new.slots[c].q),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let (s0, n0) = (old.slots[c], old.hist.len() as int);
    if chain[k + 1] != chain[k] {
        let r = lemma_feds_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
    } else if k > 0 {
        assert(sent_at(new.hist, n0, s0, now, paths, chain, k - 1));
        let r = lemma_feds_transmit(chain[k - 1], now, chain[k - 1 + 1], Some(paths[k - 1]), crate::master::ev_data(new.hist[n0 + (k - 1)]));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_law_transmit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Transmit,
        old.slots.contains_key(c) ==> law_of(old.slots[c].q),
        new.slots.contains_key(c),
    ensures
        law_of(new.slots[c].q),
{
    if let Unit::Transmit { slot, now } = u {
        assert(sent_ok(old, slot, now, new));
        if c == slot {
            lemma_sends_lawful(old, slot, now, new);
        } else {
            assert(new.slots[c] == old.slots[c]);
        }
    }
}

proof fn lemma_laws_step(old: SpecServer, u: Unit, new: SpecServer)
    requires
        laws(old),
        unit_ok(old, u, new),
    ensures
        laws(new),
{
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies law_of(new.slots[c].q) by {
        assert(old.slots.contains_key(c) ==> law_of(old.slots[c].q)) by {
            reveal(laws);
        }
        match u {
            Unit::Datagram { .. } => lemma_law_dgram(old, u, new, c),
            Unit::Timer { .. } | Unit::Pump { .. } => lemma_law_turn(old, u, new, c),
            Unit::Transmit { .. } => lemma_law_transmit(old, u, new, c),
            Unit::Slot { c: e } => if e == c {
                lemma_unit_still(old, u, new, c);
                lemma_law_calls(old.slots[c].q, new.slots[c].q);
            } else {
                assert(new.slots[c] == old.slots[c]);
            },
            Unit::Part { c: e, end, now } => if e == c {
                lemma_unit_still(old, u, new, c);
                assert(part_step(old.slots[c].q, end, now, new.slots[c].q));
                lemma_law_calls(old.slots[c].q, new.slots[c].q);
            } else {
                assert(new.slots[c] == old.slots[c]);
            },
            _ => {
                assert(new.slots == old.slots);
            },
        }
    }
    reveal(laws);
}

pub proof fn lemma_laws(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        laws(run[k]),
    decreases k,
{
    if k == 0 {
        reveal(laws);
    } else {
        lemma_laws(h, cfg, run, units, k - 1);
        assert(unit_ok(run[k - 1], units[k - 1], run[k - 1 + 1]));
        lemma_laws_step(run[k - 1], units[k - 1], run[k]);
    }
}

} // verus!
