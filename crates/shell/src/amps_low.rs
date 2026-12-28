//! RFC 9000 §8.1, the other side of `amps.rs`: servers MUST count all of the payload bytes received in datagrams that are uniquely
//! attributed to a single connection. What the path a connection began on (path 0) counts as received is at least the bytes of the datagrams
//! that its life received from that address (`lows_told`), at every view at which the connection is open. By induction over the run: `accept`
//! and `receive` count their whole datagram (`quictls::qsg::feds`), and nothing takes any of it back.
//!
//! What the life received is what the statement counts for it (`master::bytes_from`), as long as no datagram was dropped before it reached
//! its connection (`none_starved`; row owes-uncounted): `lemma_from_counted`. `lemma_lows_upto` does not need that.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::*;
use crate::birthplace::{home_at, homes, lemma_addrs_on, lemma_homes};
use crate::came::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home_room::lemma_owner_up;
use crate::judged_run::{lemma_unit_at, lemma_unit_before, unit_at};
use crate::lives::*;
use crate::master::opened::names;
use crate::master::*;
use crate::named::{later, lemma_later};
use crate::outs::*;
use crate::slot_paths::{lemma_slots_on_paths, slot_on_paths, slots_on_paths};
#[cfg(verus_keep_ghost)]
use crate::taken::{lemma_added, lemma_prefix, took};
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::amp::{recv_sum, AmpEv};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::lemma_conn_paths;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{paths_sent, tr, tr_grew};
use quic::datagram::{PathId, SpecOutDatagram};
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::*;

verus! {

/// The bytes that path 0 of the connection counts as received.
pub open spec fn home_recv(q: SpecQuicServer) -> nat {
    recv_sum(tr(q.h3s.conn.paths.paths, 0))
}

/// Slot `c`, if its connection is open, counts on path 0 at least what its life received from that path's address.
pub open spec fn slot_low(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId) -> bool {
    s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> recv_by(h, w.owner, w.who[c], s.hist.len() as int, s.slots[c].addrs[0]) <= home_recv(s.slots[c].q)
}

#[verifier::opaque]
pub open spec fn lows_told(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> slot_low(h, s, w, c)
}

// =====================================================================================================================
// What the path counts
// =====================================================================================================================

/// A poll takes nothing back.
proof fn lemma_polled_counts(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>, now: u64)
    requires
        conn_polled(a, b, r, now),
    ensures
        recv_sum(tr(a.paths.paths, 0)) <= recv_sum(tr(b.paths.paths, 0)),
{
    reveal(paths_sent);
    reveal(quic::api_spec::path_heard::tr_same);
    let (t, u) = (tr(a.paths.paths, 0), tr(b.paths.paths, 0));
    assert(tr_grew(t, u)) by {
        assert(t == u ==> u.take(t.len() as int) =~= t);
    }
    lemma_recv_grew(t, u);
}

proof fn lemma_transmit_counts(q: SpecQuicServer, now: u64, q2: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(q, now, q2, p, out),
    ensures
        home_recv(q) <= home_recv(q2),
{
    let (m, dg) = lemma_feds_transmit(q, now, q2, p, out);
    lemma_fed_counts(q.h3s.conn, m, None, 0, 0);
    lemma_polled_counts(m, q2.h3s.conn, dg, q2.h3s.conn.now);
}

/// The sends of a unit, `i` of them done.
proof fn lemma_chain_counts(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int)
    requires
        0 <= i <= k,
        forall|x: int| 0 <= x < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, x),
    ensures
        home_recv(chain[0]) <= home_recv(chain[i]),
    decreases i,
{
    if i > 0 {
        lemma_chain_counts(h, n0, s0, now, paths, chain, k, i - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, i - 1));
        lemma_transmit_counts(chain[i - 1], now, chain[i], Some(paths[i - 1]), ev_data(h[n0 + i - 1]));
    }
}

proof fn lemma_sent_counts(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
    ensures
        home_recv(old.slots[c].q) <= home_recv(new.slots[c].q),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_counts(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k, k);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        lemma_transmit_counts(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

/// Unit `u` gave slot `c` its datagram.
pub open spec fn handed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    u matches Unit::Datagram { d, from, now, rnd } && route_spec(old.route, d) == SpecRoute::Existing(c) && old.slots.contains_key(c) && delivered(
        old, c, d, from, now, rnd, new)
}

/// No unit takes back any of what the path counts.
#[verifier::spinoff_prover]
proof fn lemma_unit_counts(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.rs is Some,
    ensures
        home_recv(old.slots[c].q) <= home_recv(new.slots[c].q),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    if let Unit::Transmit { slot, now } = u {
        if slot == c {
            lemma_sent_counts(old, c, now, new);
        } else {
            assert(new.slots[c] == old.slots[c]);
        }
    } else if let Unit::Pump { now, rnd } = u {
        let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
            old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e)) && new.hist == old.hist && new.slots[e].addrs
                == old.slots[e].addrs;
        if e == c {
            lemma_feds_pump(a, now, rnd, b, ev, prog);
            lemma_fed_counts(a.h3s.conn, b.h3s.conn, stash_path(a), 0, 0);
        } else {
            assert(new.slots[c] == old.slots[c]);
        }
    } else if handed(old, u, new, c) {
        let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
        lemma_feds_receive(a, d, path, now, rnd, b, ev);
        lemma_fed_counts(a.h3s.conn, b.h3s.conn, Some(path), d.len(), 0);
    } else if exists|e: ConnId| e != c && #[trigger] handed(old, u, new, e) {
        assert(new.slots[c] == old.slots[c]);
    } else {
        assert(u matches Unit::Datagram { d, .. } ==> (route_spec(old.route, d) matches SpecRoute::Existing(e) ==> !handed(old, u, new, e)));
        lemma_unit_still(old, u, new, c);
        lemma_fed_counts(a.h3s.conn, b.h3s.conn, None, 0, 0);
    }
}

/// The datagram that a slot is given counts whole, if it came from the address of path 0.
#[verifier::spinoff_prover]
proof fn lemma_handed_counts(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        handed(old, u, new, c),
        slot_on_paths(old.slots[c]),
        old.slots[c].addrs.contains_key(0),
        old.slots[c].addrs[0] == u->Datagram_from,
        crate::amps::addrs_apart(old.slots[c].addrs),
        old.slots[c].q.h3s.conn.rs is Some,
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        home_recv(old.slots[c].q) + u->Datagram_d.len() <= home_recv(new.slots[c].q),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    assert(path == 0);
    lemma_conn_paths(a.v_conn_spec());
    assert(quic::api_spec::conn_paths::conn_paths(a.v_conn_spec()).contains(0)) by {
        assert(old.slots[c].addrs.dom().contains(0));
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(a.h3s.conn, 0);
    lemma_receive_counts(a, d, 0, now, rnd, b, ev);
}

// =====================================================================================================================
// What the life received
// =====================================================================================================================

/// The datagram `h[e]`, new in a unit, is one of the life that slot `c` led only if the unit gave it the slot.
#[verifier::spinoff_prover]
proof fn lemma_new_owner(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId, e: int)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        world_ok(new, led_next(old, u, new, p, r).0),
        r.0.who.contains_key(c),
        old.hist.len() <= e,
        led_next(old, u, new, p, r).0.owner.contains_key(e),
        led_next(old, u, new, p, r).0.owner[e] == r.0.who[c],
        new.hist[e] is Recv,
    ensures
        handed(old, u, new, c),
        e == old.hist.len(),
{
    let (w, v) = (r.0, moved_next(old, u, new, r.0));
    assert(v.owner == led_next(old, u, new, p, r).0.owner) by {
        reveal(led_next);
        crate::h3_told::lemma_moved(old, u, new, w);
    }
    assert(!w.owner.contains_key(e));
    assert(e < new.hist.len());
    reveal(moved_next);
    match u {
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, e - old.hist.len()));
        },
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
        },
        _ => {},
    }
}

/// Between the views no other datagram is the life's.
proof fn lemma_recv_same(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, m: int, x: Addr)
    requires
        0 <= n <= m <= h.len(),
        forall|e: int| 0 <= e < n ==> (#[trigger] o2.contains_key(e) && o2[e] == j ==> o.contains_key(e) && o[e] == j),
        forall|e: int| n <= e < m && h[e] is Recv && ev_peer(h[e]) == x ==> !(#[trigger] o2.contains_key(e) && o2[e] == j),
    ensures
        recv_by(h, o2, j, m, x) <= recv_by(h, o, j, n, x),
    decreases m,
{
    if m > 0 {
        assert(o2.contains_key(m - 1) || !o2.contains_key(m - 1));
        if n == m {
            lemma_recv_same(h, o, o2, j, n - 1, m - 1, x);
        } else {
            lemma_recv_same(h, o, o2, j, n, m - 1, x);
        }
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// What the lemmas of a unit take of the run.
#[verifier::opaque]
pub open spec fn low_step(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    &&& unit_at(h, old, u, new, w, w2)
    &&& amps_told(h, old, w)
    &&& slots_on_paths(old)
}

/// Unit `u` gave slot `c` a datagram of `len` bytes from `x`; or `len` is 0.
pub open spec fn handed_len(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, x: Addr) -> nat {
    if handed(old, u, new, c) && u->Datagram_from == x { u->Datagram_d.len() } else { 0 }
}

/// What a unit adds to what a slot's life received is what it gave the slot.
#[verifier::spinoff_prover]
proof fn lemma_recv_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId, x: Addr)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        world_ok(new, led_next(old, u, new, p, r).0),
        old.hist.is_prefix_of(new.hist) && new.hist.is_prefix_of(h),
        r.0.who.contains_key(c),
    ensures
        recv_by(h, led_next(old, u, new, p, r).0.owner, r.0.who[c], new.hist.len() as int, x) <= recv_by(h, r.0.owner, r.0.who[c], old.hist.len() as int, x)
            + handed_len(old, u, new, c, x),
{
    hide(unit_ok);
    hide(world_ok);
    hide(handed);
    let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
    let (j, n, m) = (w.who[c], old.hist.len() as int, new.hist.len() as int);
    assert forall|e: int| 0 <= e < n implies (#[trigger] w2.owner.contains_key(e) && w2.owner[e] == j ==> w.owner.contains_key(e) && w.owner[e] == j) by {
        if w2.owner.contains_key(e) {
            crate::attributed::lemma_owner_back(old, u, new, p, r, e);
        }
    }
    assert forall|e: int| n <= e < m && h[e] is Recv && (#[trigger] w2.owner.contains_key(e)) && w2.owner[e] == j implies handed(old, u, new, c)
        && e == n by {
        assert(h[e] == new.hist[e]);
        lemma_new_owner(old, u, new, p, r, c, e);
    }
    if handed(old, u, new, c) {
        lemma_handed_event(old, u, new, c);
        lemma_recv_same(h, w.owner, w2.owner, j, n, n, x);
        assert(h[n] == new.hist[n]);
    } else {
        lemma_recv_same(h, w.owner, w2.owner, j, n, m, x);
    }
}

/// The unit logged the datagram it gave.
proof fn lemma_handed_event(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        handed(old, u, new, c),
    ensures
        new.hist == old.hist.push(Ev::Recv { now: u->Datagram_now, from: u->Datagram_from, bytes: u->Datagram_d }),
{
    assert(dispatch_ok(old, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new));
}

/// What `low_step` says of a slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_step_slot(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        low_step(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        unit_ok(old, u, new) && world_ok(old, w) && world_ok(new, w2),
        old.hist.is_prefix_of(new.hist) && new.hist.is_prefix_of(h),
        w2.who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.h3s.conn.rs is Some,
        slot_on_paths(old.slots[c]),
        old.slots[c].addrs.contains_key(0) && crate::amps::addrs_apart(old.slots[c].addrs),
        new.slots[c].addrs[0] == old.slots[c].addrs[0],
{
    reveal(low_step);
    lemma_unit_before(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && world_ok(new, w2)) by {
        reveal(unit_at);
    }
    assert(new.slots.dom().contains(c));
    assert(slot_on_paths(old.slots[c]) && crate::slot_paths::addrs_apart(old.slots[c].addrs)) by {
        reveal(slots_on_paths);
    }
    assert(old.slots[c].q.h3s.conn.rs is Some && crate::amps::addrs_apart(old.slots[c].addrs)) by {
        reveal(amps_told);
        assert(slot_amp(h, old, w, c));
        reveal(amp_told);
    }
    lemma_addrs_on(old, u, new, c);
    assert(old.hist.is_prefix_of(new.hist) && new.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
}

/// A slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_low_on(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId)
    requires
        low_step(h, old, u, new, r.0, led_next(old, u, new, p, r).0),
        slot_low(h, old, r.0, c),
        r.0.who.contains_key(c),
        led_next(old, u, new, p, r).0.who.contains_key(c),
    ensures
        slot_low(h, new, led_next(old, u, new, p, r).0, c),
{
    if new.slots[c].q.h3s.conn.v_phase_spec() is Open {
        let x = old.slots[c].addrs[0];
        lemma_step_slot(h, old, u, new, r.0, led_next(old, u, new, p, r).0, c);
        lemma_recv_unit(h, old, u, new, p, r, c, x);
        if handed_len(old, u, new, c, x) > 0 {
            lemma_handed_counts(old, u, new, c);
        } else {
            lemma_unit_counts(old, u, new, c);
        }
    }
}

/// A life that no event is of received nothing.
proof fn lemma_recv_none(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, x: Addr)
    requires
        forall|e: int| 0 <= e < n ==> !(#[trigger] o.contains_key(e) && o[e] == j),
    ensures
        recv_by(h, o, j, n, x) == 0,
    decreases n,
{
    if 0 < n <= h.len() {
        assert(o.contains_key(n - 1) || !o.contains_key(n - 1));
        lemma_recv_none(h, o, j, n - 1, x);
    }
}

/// The datagram that made slot `c` is the first of its life, and the only one yet.
#[verifier::spinoff_prover]
proof fn lemma_recv_born(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId, x: Addr)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        world_ok(new, led_next(old, u, new, p, r).0),
        new.hist.is_prefix_of(h),
        !r.0.who.contains_key(c),
        led_next(old, u, new, p, r).0.who.contains_key(c),
        u is Datagram,
        new.hist == old.hist.push(Ev::Recv { now: u->Datagram_now, from: u->Datagram_from, bytes: u->Datagram_d }),
    ensures
        recv_by(h, led_next(old, u, new, p, r).0.owner, led_next(old, u, new, p, r).0.who[c], new.hist.len() as int, x) <= u->Datagram_d.len(),
{
    let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
    let (j, n) = (w2.who[c], old.hist.len() as int);
    assert(j == w.ls.len()) by {
        reveal(led_next);
        crate::h3_told::lemma_moved(old, u, new, w);
        reveal(moved_next);
    }
    assert forall|e: int| 0 <= e < n implies !(#[trigger] w2.owner.contains_key(e) && w2.owner[e] == j) by {
        if w2.owner.contains_key(e) {
            crate::attributed::lemma_owner_back(old, u, new, p, r, e);
        }
    }
    lemma_recv_none(h, w2.owner, j, n, x);
    assert(h[n] == new.hist[n]);
}

/// A slot that the datagram made.
#[verifier::spinoff_prover]
proof fn lemma_low_born(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId)
    requires
        low_step(h, old, u, new, r.0, led_next(old, u, new, p, r).0),
        !r.0.who.contains_key(c),
        led_next(old, u, new, p, r).0.who.contains_key(c),
    ensures
        slot_low(h, new, led_next(old, u, new, p, r).0, c),
{
    let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
    assert(unit_ok(old, u, new) && world_ok(old, w) && world_ok(new, w2) && new.hist.is_prefix_of(h)) by {
        reveal(low_step);
        reveal(unit_at);
    }
    assert(new.slots.dom().contains(c));
    assert(!old.slots.dom().contains(c)) by {
        assert(!w.who.dom().contains(c));
    }
    let (d, now, rnd, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    lemma_accept_counts(d, 0, now, rnd, tp, new.slots[c].q, ev);
    lemma_made_event(old, u, new, c);
    lemma_recv_born(h, old, u, new, p, r, c, new.slots[c].addrs[0]);
}

/// The unit that made a slot logged its datagram.
proof fn lemma_made_event(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        u is Datagram,
    ensures
        new.hist == old.hist.push(Ev::Recv { now: u->Datagram_now, from: u->Datagram_from, bytes: u->Datagram_d }),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(accepted(old, d, from, now, rnd, new));
}

/// Every slot.
proof fn lemma_low_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        low_step(h, old, u, new, r.0, led_next(old, u, new, p, r).0),
        lows_told(h, old, r.0),
    ensures
        lows_told(h, new, led_next(old, u, new, p, r).0),
{
    reveal(lows_told);
    let w2 = led_next(old, u, new, p, r).0;
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies slot_low(h, new, w2, c) by {
        if r.0.who.contains_key(c) {
            lemma_low_on(h, old, u, new, p, r, c);
        } else {
            lemma_low_born(h, old, u, new, p, r, c);
        }
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// RFC 9000 §8.1: at every view of a run, the path that each open connection began on counts all that its life received from there.
#[verifier::spinoff_prover]
pub proof fn lemma_lows_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lows_told(h, run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_lows_upto(h, cfg, run, units, i);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_amps_upto(h, cfg, run, units, i);
        lemma_slots_on_paths(h, cfg, run, units, i);
        assert(led_of(run, units, k) == led_next(run[i], units[i], run[k], place_of(run, units, i), led_of(run, units, i)));
        reveal(low_step);
        lemma_low_unit(h, run[i], units[i], run[k], place_of(run, units, i), led_of(run, units, i));
    } else {
        reveal(lows_told);
    }
}

// =====================================================================================================================
// What the statement counts
// =====================================================================================================================

/// No datagram among the first `k` units was dropped for want of random bytes (`Unit::Dropped`, `starved`). Such a one counts for nothing, against
/// RFC 9000 §8.1 (row owes-uncounted): once `turn` counts it, no lemma here needs this.
pub open spec fn none_starved(units: Seq<Unit>, k: int) -> bool {
    forall|i: int| 0 <= i < k ==> !(#[trigger] units[i] is Dropped)
}

/// Life `j` keeps what it was given, and was given nothing earlier than it came.
proof fn lemma_owner_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= k <= units.len(),
        e < run[i].hist.len(),
    ensures
        led_of(run, units, i).0.owner.contains_key(e) <==> led_of(run, units, k).0.owner.contains_key(e),
        led_of(run, units, i).0.owner.contains_key(e) ==> led_of(run, units, i).0.owner[e] == led_of(run, units, k).0.owner[e],
        run[i].hist.len() <= run[k].hist.len(),
    decreases k - i,
{
    hide(server_ok_run);
    if i < k {
        let m = k - 1;
        lemma_owner_kept(h, cfg, run, units, i, m, e);
        lemma_led_step(h, cfg, run, units, m);
        lemma_owner_up(h, cfg, run, units, m);
        assert(led_of(run, units, k) == led_next(run[m], units[m], run[k], place_of(run, units, m), led_of(run, units, m)));
        if led_of(run, units, k).0.owner.contains_key(e) {
            crate::attributed::lemma_owner_back(run[m], units[m], run[k], place_of(run, units, m), led_of(run, units, m), e);
        }
    }
}

/// A datagram from the address of path 0 that the table leads to a slot is given to it.
proof fn lemma_given(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId)
    requires
        u is Datagram,
        dispatch_ok(old, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new),
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c),
        old.slots.contains_key(c),
        old.slots[c].addrs.contains_key(0) && old.slots[c].addrs[0] == u->Datagram_from,
        forall|e: int| #[trigger] r.0.owner.contains_key(e) ==> e < old.hist.len(),
    ensures
        led_next(old, u, new, p, r).0.owner.contains_key(old.hist.len() as int),
        led_next(old, u, new, p, r).0.owner[old.hist.len() as int] == r.0.who[c],
{
    let from = u->Datagram_from;
    assert(!shut_out(old.slots[c], from)) by {
        assert(old.slots[c].addrs.contains_key(0));
    }
    assert(delivered(old, c, u->Datagram_d, from, u->Datagram_now, u->Datagram_rnd, new));
    assert(new.hist.len() == old.hist.len() + 1);
    assert(led_next(old, u, new, p, r).0.owner == moved_next(old, u, new, r.0).owner) by {
        reveal(led_next);
        crate::h3_told::lemma_moved(old, u, new, r.0);
    }
    reveal(moved_next);
}

/// What comes after the last clock read has it as its last too.
proof fn lemma_same_tick(h: Seq<Ev>, b: int, e: int)
    requires
        tick_of(h, e) < b <= e < h.len(),
    ensures
        tick_of(h, b) == tick_of(h, e),
    decreases e - b,
{
    if b < e {
        lemma_same_tick(h, b, e - 1);
    }
}

/// A life that a datagram names, not born in that turn, had read its clock.
proof fn lemma_names_ticked(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: int, z: Seq<u8>)
    requires
        l.acts.len() > 0,
        !born_with(h, l, e),
        0 <= e < h.len(),
        names(h, cfg, l, e, z),
    ensures
        until_tick(l, tick_of(h, e)) is Some,
{
    if until_tick(l, tick_of(h, e)) is None {
        lemma_same_tick(h, born(l), e);
    }
}

proof fn lemma_told_ticks(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int)
    requires
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        ticks_ok(h, ls[j]),
        ls[j].acts.len() > 0,
{
}

/// The life that a slot leads.
proof fn lemma_led_in(s: SpecServer, w: World, c: ConnId)
    requires
        world_ok(s, w),
        w.who.contains_key(c),
    ensures
        0 <= w.who[c] < w.ls.len(),
        w.ls[w.who[c]].acts.len() > 0,
        s.slots.contains_key(c),
        forall|b: int| #[trigger] w.owner.contains_key(b) ==> b < s.hist.len(),
{
    assert(ticks_ok(s.hist, w.ls[w.who[c]]));
    assert(s.slots.dom().contains(c));
}

/// A life began where it did at every view since.
proof fn lemma_born_same(n: int, a: Seq<Life>, b: Seq<Life>, j: int)
    requires
        later(n, a, b),
        0 <= j < a.len(),
        a[j].acts.len() > 0,
    ensures
        j < b.len(),
        born(b[j]) == born(a[j]),
{
    reveal(later);
    assert(life_grows(a[j], b[j]));
}

/// What `took` says of a unit that is no starved one.
proof fn lemma_took_dispatched(old: SpecServer, u: Unit, new: SpecServer, d: Seq<u8>, from: Addr, now: u64)
    requires
        took(old, u, new, d, from, now),
        !(u is Dropped),
    ensures
        u is Datagram,
        u->Datagram_d == d && u->Datagram_from == from,
        dispatch_ok(old, d, from, u->Datagram_now, u->Datagram_rnd, new),
{
}

/// Path 0 of the slot that leads life `j` is where that life began, by its acts of the end.
#[verifier::spinoff_prover]
proof fn lemma_life_home(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        0 <= led_of(run, units, k).0.who[c] < ls.len(),
        led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
        run[k].slots[c].addrs.contains_key(0),
        run[k].slots[c].addrs[0] == ev_peer(h[born(ls[led_of(run, units, k).0.who[c]])]),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let j = w.who[c];
    crate::home_pto::lemma_view_in(h, cfg, run, units, k);
    lemma_later(h, cfg, run, units, k, units.len() as int);
    lemma_homes(h, cfg, run, units, k);
    assert(home_at(h, s, w, c)) by {
        reveal(homes);
    }
    reveal(lives_are);
    lemma_led_in(s, w, c);
    lemma_born_same(s.hist.len() as int, w.ls, ls, j);
}

/// The unit that took up the datagram `h[e]`, from where life `j` began, which names it, gave it to that life.
#[verifier::spinoff_prover]
proof fn lemma_named_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, j: int, e: int, z: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i < units.len(),
        !(units[i] is Dropped),
        took(run[i], units[i], run[i + 1], ev_data(h[e]), ev_peer(h[e]), ev_now(h[e])),
        run[i].hist.is_prefix_of(h),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, e)) is Some,
        e == run[i].hist.len() && e < h.len(),
        h[e] is Recv && ev_peer(h[e]) == ev_peer(h[born(ls[j])]),
        dcid_of(ev_data(h[e])) == Some(z),
        names(h, cfg, ls[j], e, z),
    ensures
        led_of(run, units, i + 1).0.owner.contains_key(e),
        led_of(run, units, i + 1).0.owner[e] == j,
{
    hide(server_ok_run);
    lemma_took_dispatched(run[i], units[i], run[i + 1], ev_data(h[e]), ev_peer(h[e]), ev_now(h[e]));
    crate::compose::lemma_run_cfg(h, cfg, run, units, i);
    crate::heard_out::lemma_unit_took(h, cfg, run, units, i, e);
    let c = crate::reaches::lemma_reaches(h, cfg, run, units, ls, i, j, z);
    lemma_life_home(h, cfg, run, units, ls, i, c);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    lemma_led_in(run[i], led_of(run, units, i).0, c);
    lemma_given(run[i], units[i], run[i + 1], place_of(run, units, i), led_of(run, units, i), c);
}

/// So the life received it, as of view `k` too.
#[verifier::spinoff_prover]
proof fn lemma_named_owned(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, e: int, z: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        lives_are(run, units, ls),
        h.len() > 0 && h[0] is Start,
        0 <= k <= units.len(),
        none_starved(units, k),
        0 <= j < ls.len(),
        1 <= e < run[k].hist.len() && e < h.len(),
        h[e] is Recv && ev_peer(h[e]) == ev_peer(h[born(ls[j])]),
        dcid_of(ev_data(h[e])) == Some(z),
        names(h, cfg, ls[j], e, z),
    ensures
        led_of(run, units, k).0.owner.contains_key(e),
        led_of(run, units, k).0.owner[e] == j,
{
    hide(server_ok_run);
    lemma_told_ticks(h, cfg, ls, j);
    crate::once::lemma_born_apart(h, cfg, run, units, ls, e);
    assert(!born_with(h, ls[j], e));
    lemma_names_ticked(h, cfg, ls[j], e, z);
    let i = lemma_added(h, cfg, run, units, e);
    if i >= k {
        lemma_owner_kept(h, cfg, run, units, k, i, 0);
    }
    assert(!(units[i] is Dropped));
    lemma_named_given(h, cfg, run, units, ls, i, j, e, z);
    lemma_owner_kept(h, cfg, run, units, i + 1, k, e);
}

/// So of the datagram that began it.
#[verifier::spinoff_prover]
proof fn lemma_born_owned(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        0 <= j < ls.len(),
        born(ls[j]) < run[k].hist.len(),
    ensures
        led_of(run, units, k).0.owner.contains_key(born(ls[j])),
        led_of(run, units, k).0.owner[born(ls[j])] == j,
{
    hide(server_ok_run);
    let n = units.len() as int;
    crate::home_pto::lemma_view_in(h, cfg, run, units, n);
    let w = led_of(run, units, n).0;
    reveal(lives_are);
    assert(owns(run[n].hist, w.owner, w.ls[j], j) && ticks_ok(run[n].hist, w.ls[j]));
    assert(takes(w.ls[j].acts[0], born(ls[j])));
    lemma_owner_kept(h, cfg, run, units, k, n, born(ls[j]));
}

/// What the statement counts for a life from an address is received by the life.
proof fn lemma_from_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, o: Map<int, int>, j: int, n: nat, x: Addr)
    requires
        forall|e: int|
            0 <= e < n && e < h.len() && #[trigger] h[e] is Recv && ev_peer(h[e]) == x && (e == born(l) || (dcid_of(ev_data(h[e])) matches Some(z) && names(h, cfg, l, e, z)))
                ==> o.contains_key(e) && o[e] == j,
    ensures
        bytes_from(h, cfg, l, n, x) <= recv_by(h, o, j, n as int, x),
    decreases n,
{
    if 0 < n <= h.len() {
        lemma_from_by(h, cfg, l, o, j, (n - 1) as nat, x);
        assert(h[n - 1] == h[n - 1]);
    }
}

/// RFC 9000 §8.1, the lower bound: the path that an open connection began on counts at least the bytes that the statement has its client send from
/// there (`master::bytes_from`), when no turn of the run was starved.
#[verifier::spinoff_prover]
pub proof fn lemma_from_counted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        lives_are(run, units, ls),
        h.len() > 0 && h[0] is Start,
        0 <= k <= units.len(),
        none_starved(units, k),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            0 <= j < ls.len() && bytes_from(h, cfg, ls[j], run[k].hist.len(), ev_peer(h[born(ls[j])])) <= home_recv(run[k].slots[c].q)
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let j = w.who[c];
    crate::home_pto::lemma_view_in(h, cfg, run, units, k);
    lemma_life_home(h, cfg, run, units, ls, k, c);
    lemma_lows_upto(h, cfg, run, units, k);
    assert(slot_low(h, s, w, c)) by {
        reveal(lows_told);
    }
    let (l, x, n) = (ls[j], ev_peer(h[born(ls[j])]), s.hist.len());
    assert forall|e: int|
        0 <= e < n && e < h.len() && #[trigger] h[e] is Recv && ev_peer(h[e]) == x && (e == born(l) || (dcid_of(ev_data(h[e])) matches Some(z) && names(h, cfg, l, e, z)))
        implies w.owner.contains_key(e) && w.owner[e] == j by {
        if e == born(l) {
            lemma_born_owned(h, cfg, run, units, ls, k, j);
        } else {
            lemma_named_owned(h, cfg, run, units, ls, k, j, e, dcid_of(ev_data(h[e]))->0);
        }
    }
    lemma_from_by(h, cfg, l, w.owner, j, n, x);
}

} // verus!
