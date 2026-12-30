//! Every address the shell holds for a connection is that of one of the connection's paths, and every path has one
//! (docs/rca/2026-12-24-slot-before-open.md). QUIC takes a path only for a packet that opened (`quic::conn::moved`), so a
//! datagram that opens nothing takes no address slot. `MAX_PATHS` addresses are all a connection has (aud-s6): a slot held
//! for a made-up address would shut out the client whose own address changes (RFC 9000 §9).
//!
//! `slot_on_paths` is of one slot, and `UnitsG`'s invariant (`units_g::state::slot_base`); `slots_on_paths` is of a server's
//! view, and `lemma_slots_on_paths` has it at every view of a run. A path QUIC forgot would have to free its slot, by the
//! same equality.
use vstd::prelude::*;

use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::units_g::qsg_needs::lemma_qsg_paths;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_paths, conn_paths_within, lemma_conn_paths};
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::path::MAX_PATHS;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quictls::api::qs_reset_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::{qs_paths, qs_paths_same, stash_on_path};
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

/// Slot `s` holds an address for each path of its connection and for nothing else; and a datagram kept for its keys (D13)
/// came on one of them.
pub open spec fn slot_on_paths(s: SpecSlot) -> bool {
    &&& s.addrs.dom() == conn_paths(s.q.v_conn_spec())
    &&& stash_on_path(s.q)
}

/// The addresses are of the first `MAX_PATHS` paths, no two of them the same; and the server's own is the same in all, that of path 0.
pub open spec fn addrs_apart(m: Map<PathId, Addr>) -> bool {
    &&& m.contains_key(0)
    &&& forall|p: PathId| #[trigger] m.contains_key(p) ==> m[p].local == m[0].local
    &&& forall|p: PathId| #[trigger] m.contains_key(p) ==> p < MAX_PATHS
    &&& forall|p: PathId, q: PathId| #[trigger] m.contains_key(p) && #[trigger] m.contains_key(q) && p != q ==> m[p] != m[q]
}

/// Every slot of the server is so.
#[verifier::opaque]
pub open spec fn slots_on_paths(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> slot_on_paths(s.slots[c]) && addrs_apart(s.slots[c].addrs)
}

/// `receive`'s step on the slot (`path_of`): the address is held iff its path is the connection's now.
pub proof fn lemma_slot_taken(old: SpecSlot, from: Addr, path: PathId, new: SpecSlot)
    requires
        slot_on_paths(old),
        path_of(old, from, path, new),
        conn_paths_within(old.q.v_conn_spec(), new.q.v_conn_spec(), path),
        stash_on_path(new.q),
    ensures
        slot_on_paths(new),
        addrs_apart(old.addrs) ==> addrs_apart(new.addrs),
{
    let (a, b) = (old.q.v_conn_spec(), new.q.v_conn_spec());
    lemma_conn_paths(a);
    lemma_conn_paths(b);
    assert forall|p: PathId| new.addrs.dom().contains(p) == #[trigger] conn_paths(b).contains(p) by {
        assert(old.addrs.dom().contains(p) == conn_paths(a).contains(p));
        assert(conn_paths(a).contains(p) == a.paths.paths.has(p));
        assert(conn_paths(b).contains(p) == b.paths.paths.has(p));
    }
    assert(new.addrs.dom() =~= conn_paths(b));
}

/// A step of the connection that leaves its paths.
pub proof fn lemma_slot_kept(old: SpecSlot, new: SpecSlot)
    requires
        slot_on_paths(old),
        new.addrs == old.addrs,
        qs_paths_same(old.q, new.q),
    ensures
        slot_on_paths(new),
{
}

/// A unit that touches slot `c` alone.
proof fn lemma_slots_but(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        slots_on_paths(old),
        units_frame(old, new, Some(c)),
        new.slots.contains_key(c) ==> slot_on_paths(new.slots[c]) && addrs_apart(new.slots[c].addrs),
    ensures
        slots_on_paths(new),
{
    reveal(slots_on_paths);
    assert forall|d: ConnId| #[trigger] new.slots.contains_key(d) implies slot_on_paths(new.slots[d]) && addrs_apart(new.slots[d].addrs) by {
        if d != c {
            assert(old.slots.contains_key(d));
        }
    }
}

/// A unit that steps slot `c`'s connection and leaves its paths.
proof fn lemma_slots_same(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        slots_on_paths(old),
        old.slots.contains_key(c),
        units_frame(old, new, Some(c)),
        new.slots.contains_key(c) ==> new.slots[c].addrs == old.slots[c].addrs && (stash_on_path(old.slots[c].q) ==> qs_paths_same(
            old.slots[c].q,
            new.slots[c].q,
        )),
    ensures
        slots_on_paths(new),
{
    assert(slot_on_paths(old.slots[c]) && addrs_apart(old.slots[c].addrs)) by {
        reveal(slots_on_paths);
    }
    if new.slots.contains_key(c) {
        lemma_slot_kept(old.slots[c], new.slots[c]);
    }
    lemma_slots_but(old, new, c);
}

/// The datagram unit.
#[verifier::spinoff_prover]
proof fn lemma_slots_datagram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        slots_on_paths(old),
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        slots_on_paths(new),
{
    if new.slots == old.slots {
        reveal(slots_on_paths);
        return;
    }
    match shell_route(old, d, from) {
        SpecRoute::Existing(c) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            lemma_qsg_paths(old.slots[c].q, new.slots[c].q, path);
            assert(slot_on_paths(old.slots[c]) && addrs_apart(old.slots[c].addrs)) by {
                reveal(slots_on_paths);
            }
            lemma_slot_taken(old.slots[c], from, path, new.slots[c]);
            lemma_slots_but(old, new, c);
        },
        SpecRoute::NewInitial => {
            assert(accepted(old, d, from, now, rnd, new));
            let (c, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                new.slots.contains_key(c) && !old.slots.contains_key(c) && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[c].q), ev)
                    && new.slots[c].addrs == Map::empty().insert(0, from) && units_frame(old, new, Some(c));
            lemma_slot_new(new.slots[c], from);
            lemma_slots_but(old, new, c);
        },
        SpecRoute::Reset(c) => {
            lemma_qsg_paths(old.slots[c].q, new.slots[c].q, 0);
            lemma_slots_same(old, new, c);
        },
        _ => {},
    }
}

/// A new connection's slot: its first path, from the address its first datagram came from.
pub proof fn lemma_slot_new(s: SpecSlot, from: Addr)
    requires
        exists|d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
            #[trigger] accepted_ok(d, 0, now, r, tp, Some(s.q), ev),
        s.addrs == Map::empty().insert(0, from),
    ensures
        slot_on_paths(s),
        addrs_apart(s.addrs),
{
    lemma_qsg_paths(s.q, s.q, 0);
    assert(s.addrs.dom() =~= set![0u64]);
}

/// A transmit's calls, one after the other.
proof fn lemma_chain_same(chain: Seq<SpecQuicServer>, k: int)
    requires
        0 <= k < chain.len(),
        forall|i: int| 0 <= i < k ==> #[trigger] qs_paths_same(chain[i], chain[i + 1]),
    ensures
        qs_paths_same(chain[0], chain[k]),
    decreases k,
{
    if k > 0 {
        lemma_chain_same(chain, k - 1);
        assert(qs_paths_same(chain[k - 1], chain[k - 1 + 1]));
    }
}

/// The transmit unit.
proof fn lemma_slots_transmit(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        slots_on_paths(old),
        sent_ok(old, c, now, new),
    ensures
        slots_on_paths(new),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    assert forall|i: int| 0 <= i < k + 1 implies #[trigger] qs_paths_same(chain[i], chain[i + 1]) by {
        if i < k {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i));
            lemma_qsg_paths(chain[i], chain[i + 1], paths[i]);
        } else {
            lemma_qsg_paths(chain[i], chain[i + 1], 0);
        }
    }
    lemma_chain_same(chain, k + 1);
    lemma_slots_same(old, new, c);
}

/// One unit of the server's work.
#[verifier::spinoff_prover]
pub proof fn lemma_slots_step(old: SpecServer, u: Unit, new: SpecServer)
    requires
        slots_on_paths(old),
        unit_step(old, u, new),
    ensures
        slots_on_paths(new),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_slots_datagram(old, d, from, now, rnd, new),
        Unit::Timer { now, rnd } => {
            let (c, ev) = choose|c: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev)
                    && units_frame(old, new, Some(c)) && new.slots[c].addrs == old.slots[c].addrs;
            lemma_qsg_paths(old.slots[c].q, new.slots[c].q, 0);
            lemma_slots_same(old, new, c);
        },
        Unit::Pump { now, rnd } => {
            let (c, ev, prog) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog)
                    && units_frame(old, new, Some(c)) && new.slots[c].addrs == old.slots[c].addrs;
            lemma_qsg_paths(old.slots[c].q, new.slots[c].q, 0);
            lemma_slots_same(old, new, c);
        },
        Unit::Transmit { slot, now } => lemma_slots_transmit(old, slot, now, new),
        Unit::Slot { c } => {
            if new.slots.contains_key(c) {
                lemma_qsg_paths(old.slots[c].q, new.slots[c].q, 0);
            }
            lemma_slots_same(old, new, c);
        },
        Unit::Part { c, end, now } => {
            crate::units_g::qsg_needs::lemma_qsg_part(old.slots[c].q, new.slots[c].q, end, now);
            lemma_slots_same(old, new, c);
        },
        Unit::Told { c, .. } => {
            lemma_qsg_paths(old.slots[c].q, new.slots[c].q, 0);
            lemma_slots_same(old, new, c);
        },
        Unit::Observe { .. } | Unit::Deferred { .. } | Unit::Dropped { .. } => {
            assert(new.slots == old.slots);
            reveal(slots_on_paths);
        },
    }
}

/// At every view of a run, each connection's addresses are those of its paths (`slot_on_paths`), no two the same. So a datagram
/// is dropped for want of a path (`shut_out`), if it came to the connection's own address, only by one that holds all `MAX_PATHS` paths, at as many addresses.
pub proof fn lemma_slots_on_paths(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        slots_on_paths(run[k]),
    decreases k,
{
    if k == 0 {
        reveal(slots_on_paths);
    } else {
        lemma_slots_on_paths(h, cfg, run, units, k - 1);
        let u = units[k - 1];
        assert(unit_ok(run[k - 1], u, run[k - 1 + 1]));
        lemma_slots_step(run[k - 1], u, run[k]);
    }
}

/// The defect this file closes is refused: a step that holds an address for a path the connection has not.
pub proof fn lemma_unopened_slot_rejects(old: SpecSlot, from: Addr, path: PathId, new: SpecSlot)
    requires
        !conn_paths(new.q.v_conn_spec()).contains(path),
        !old.addrs.contains_key(path),
        new.addrs.contains_key(path),
    ensures
        !path_of(old, from, path, new),
{
}

/// So is one that takes a datagram that came to another address of the server's than the connection's.
pub proof fn lemma_moved_server_rejects(old: SpecSlot, from: Addr, path: PathId, new: SpecSlot)
    requires
        old.addrs.contains_key(0),
        old.addrs[0].local != from.local,
    ensures
        shut_out(old, from),
        !path_of(old, from, path, new),
{
}

/// The connection's paths are no more than before the unit, or it took a datagram: on a new connection (`accept`) or on its path (`receive`).
pub open spec fn gained(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    ||| old.slots.contains_key(c) && conn_paths(new.slots[c].q.v_conn_spec()).subset_of(conn_paths(old.slots[c].q.v_conn_spec()))
    ||| old.slots.contains_key(c) && exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>|
        conn_paths_within(old.slots[c].q.v_conn_spec(), new.slots[c].q.v_conn_spec(), path)
            && #[trigger] receive_step(old.slots[c].q, d, path, now, r, new.slots[c].q, ev)
    ||| !old.slots.contains_key(c) && exists|d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
        #[trigger] accepted_ok(d, 0, now, r, tp, Some(new.slots[c].q), ev)
}

/// A unit that leaves slot `c`'s connection as it was.
proof fn lemma_gained_kept(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        old.slots.contains_key(c),
        new.slots[c] == old.slots[c],
    ensures
        gained(old, new, c),
{
}

proof fn lemma_gained_same(old: SpecServer, new: SpecServer, c: ConnId, d: ConnId)
    requires
        old.slots.contains_key(d),
        units_frame(old, new, Some(d)),
        new.slots.contains_key(c),
        c == d ==> qs_paths_same(old.slots[c].q, new.slots[c].q),
    ensures
        gained(old, new, c),
{
    if c != d {
        assert(old.slots.contains_key(c) && new.slots[c] == old.slots[c]);
    }
}

/// The datagram unit's.
#[verifier::spinoff_prover]
proof fn lemma_gained_datagram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        new.slots.contains_key(c),
    ensures
        gained(old, new, c),
{
    if new.slots == old.slots {
        lemma_gained_kept(old, new, c);
        return;
    }
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[e], from, path, new.slots[e]) && #[trigger] receive_step(old.slots[e].q, d, path, now, rnd, new.slots[e].q, ev);
            if c == e {
                lemma_qsg_paths(old.slots[c].q, new.slots[c].q, path);
                assert(receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev));
            } else {
                assert(old.slots.contains_key(c) && new.slots[c] == old.slots[c]);
            }
        },
        SpecRoute::NewInitial => {
            assert(accepted(old, d, from, now, rnd, new));
            let (e, tp, ev) = choose|e: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                new.slots.contains_key(e) && !old.slots.contains_key(e) && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[e].q), ev)
                    && new.slots[e].addrs == Map::empty().insert(0, from) && units_frame(old, new, Some(e));
            if c != e {
                assert(old.slots.contains_key(c) && new.slots[c] == old.slots[c]);
            } else {
                assert(accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[c].q), ev));
            }
        },
        SpecRoute::Reset(e) => {
            lemma_qsg_paths(old.slots[e].q, new.slots[e].q, 0);
            lemma_gained_same(old, new, c, e);
        },
        _ => {},
    }
}

/// One unit's.
#[verifier::spinoff_prover]
pub proof fn lemma_gained(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        slots_on_paths(old),
        unit_step(old, u, new),
        new.slots.contains_key(c),
    ensures
        gained(old, new, c),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_gained_datagram(old, d, from, now, rnd, new, c),
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev)
                    && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
            lemma_qsg_paths(old.slots[e].q, new.slots[e].q, 0);
            lemma_gained_same(old, new, c, e);
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(old.slots[e].q, now, rnd, new.slots[e].q, ev, prog)
                    && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
            lemma_qsg_paths(old.slots[e].q, new.slots[e].q, 0);
            // A pump keeps the paths if what is kept for keys came on one.
            assert(stash_on_path(old.slots[e].q)) by {
                assert(old.slots.contains_key(e));
                reveal(slots_on_paths);
            }
            lemma_gained_same(old, new, c, e);
        },
        Unit::Transmit { slot, now } => {
            let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
            let k = new.hist.len() - old.hist.len();
            assert forall|i: int| 0 <= i < k + 1 implies #[trigger] qs_paths_same(chain[i], chain[i + 1]) by {
                if i < k {
                    assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, i));
                    lemma_qsg_paths(chain[i], chain[i + 1], paths[i]);
                } else {
                    lemma_qsg_paths(chain[i], chain[i + 1], 0);
                }
            }
            lemma_chain_same(chain, k + 1);
            lemma_gained_same(old, new, c, slot);
        },
        Unit::Slot { c: e } => {
            if new.slots.contains_key(e) {
                lemma_qsg_paths(old.slots[e].q, new.slots[e].q, 0);
            }
            lemma_gained_same(old, new, c, e);
        },
        Unit::Part { c: e, end, now } => {
            crate::units_g::qsg_needs::lemma_qsg_part(old.slots[e].q, new.slots[e].q, end, now);
            lemma_gained_same(old, new, c, e);
        },
        Unit::Told { c: e, d, from, now } => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(old.slots[e].q, tail, now, new.slots[e].q, ev);
            crate::road_held::lemma_reset_paths(old.slots[e].q, tail, now, new.slots[e].q, ev);
            lemma_gained_same(old, new, c, e);
        },
        Unit::Observe { .. } | Unit::Deferred { .. } | Unit::Dropped { .. } => {
            assert(new.slots == old.slots);
            lemma_gained_kept(old, new, c);
        },
    }
}

} // verus!
