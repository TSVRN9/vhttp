//! A connection that had one address has one path, so it was not ended by the client's asking us to retire connection IDs: quic retires the
//! last ID and says no word only when that ID is taken by another path (`conn_stranded`). `gone_pn::told_end` asks no such ground.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;
use crate::lives::*;
use crate::master::*;
use crate::exact::*;
use crate::gone::{retire_end, stays};
use crate::gone_told::{lemma_born_own, lemma_heard_own, lemma_who_back, run_told};
use crate::gone_lift::lift_from;
use crate::home_rtt::{lemma_stayed_back, stayed};
use crate::home_unit::acts_as;
#[cfg(verus_keep_ghost)]
use crate::home_tally::lemma_hist_in;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
#[cfg(verus_keep_ghost)]
use quic::conn::conn_two_paths;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;

verus! {

// =====================================================================================================================
// One path
// =====================================================================================================================

/// A unit leaves a slot's addresses, unless a datagram was delivered to it.
#[verifier::spinoff_prover]
proof fn lemma_addrs_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        new.slots[c].addrs == old.slots[c].addrs || (u matches Unit::Datagram { d, from, now, rnd } && route_spec(old.route, d)
            == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)),
{
}

/// Every address of slot `s` is `x`.
pub open spec fn all_at(s: SpecSlot, x: Addr) -> bool {
    forall|p: PathId| #[trigger] s.addrs.contains_key(p) ==> s.addrs[p] == x
}

/// The slot a unit makes, its life one that stayed at `x`.
#[verifier::spinoff_prover]
proof fn lemma_addrs_born(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        unit_ok(old, u, new),
        !old.slots.contains_key(c) && new.slots.contains_key(c),
        acts_as(w2, acts_next(old, u, new, w)),
        stayed(h, w2, w2.who[c], x),
        new.hist.is_prefix_of(h),
    ensures
        all_at(new.slots[c], x),
{
    hide(unit_ok);
    lemma_born_own(old, u, new, w, c);
    reveal(stayed);
    let n = old.hist.len() as int;
    assert(w2.owner.contains_key(n) && w2.owner[n] == w2.who[c]);
    assert(h.take(new.hist.len() as int)[n] == new.hist[n]);
}

/// A datagram from `x` delivered to a slot whose addresses are all `x` leaves them so.
#[verifier::spinoff_prover]
proof fn lemma_addrs_delivered(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, x: Addr)
    requires
        u matches Unit::Datagram { d, from, now, rnd } && from == x && delivered(old, c, d, from, now, rnd, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        all_at(old.slots[c], x),
    ensures
        all_at(new.slots[c], x),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    assert forall|p: PathId| #[trigger] new.slots[c].addrs.contains_key(p) implies new.slots[c].addrs[p] == x by {
        if p != path {
            assert(old.slots[c].addrs.contains_key(p));
        }
    }
}

/// A datagram owned by a life that stayed at `x` came from there.
#[verifier::spinoff_prover]
proof fn lemma_from_home(h: Seq<Ev>, w: World, j: int, x: Addr, n: int, s: SpecServer)
    requires
        stayed(h, w, j, x),
        w.owner.contains_key(n) && w.owner[n] == j,
        0 <= n < s.hist.len(),
        s.hist.is_prefix_of(h),
        s.hist[n] is Recv,
    ensures
        ev_peer(s.hist[n]) == x,
{
    reveal(stayed);
    assert(h.take(s.hist.len() as int)[n] == s.hist[n]);
}

/// `gone_told::lemma_heard_own` of the world `w2` that has the unit's acts (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_heard_in(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        u matches Unit::Datagram { d, from, now, rnd } && route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new),
        acts_as(w2, acts_next(old, u, new, w)),
    ensures
        w2.owner.contains_key(old.hist.len() as int) && w2.owner[old.hist.len() as int] == w.who[c],
        0 <= old.hist.len() < new.hist.len(),
        new.hist[old.hist.len() as int] is Recv,
        ev_peer(new.hist[old.hist.len() as int]) == u->Datagram_from,
{
    hide(world_ok);
    hide(unit_ok);
    lemma_heard_own(old, u, new, w, c);
}

/// The one case that changes them: a datagram delivered to the slot (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_addrs_changed(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        u matches Unit::Datagram { d, from, now, rnd } && route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who[c] == w.who[c],
        stayed(h, w2, w2.who[c], x),
        new.hist.is_prefix_of(h),
        all_at(old.slots[c], x),
    ensures
        all_at(new.slots[c], x),
{
    hide(unit_ok);
    hide(world_ok);
    lemma_heard_in(old, u, new, w, w2, c);
    let n = old.hist.len() as int;
    lemma_from_home(h, w2, w2.who[c], x, n, new);
    lemma_addrs_delivered(old, u, new, c, x);
}

proof fn lemma_all_at_same(a: SpecSlot, b: SpecSlot, x: Addr)
    requires
        a.addrs == b.addrs,
        all_at(a, x),
    ensures
        all_at(b, x),
{
}

/// One that was there: it gets an address only from a datagram delivered to it, which is its life's.
#[verifier::spinoff_prover]
proof fn lemma_addrs_kept(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who[c] == w.who[c],
        stayed(h, w2, w2.who[c], x),
        new.hist.is_prefix_of(h),
        all_at(old.slots[c], x),
    ensures
        all_at(new.slots[c], x),
{
    hide(unit_ok);
    hide(world_ok);
    hide(all_at);
    hide(delivered);
    hide(route_spec);
    lemma_addrs_unit(old, u, new, c);
    if new.slots[c].addrs != old.slots[c].addrs {
        lemma_addrs_changed(h, old, u, new, w, w2, c, x);
    } else {
        lemma_all_at_same(old.slots[c], new.slots[c], x);
    }
}

proof fn lemma_run_start(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
    ensures
        run.len() == units.len() + 1,
        run[0].slots.dom() =~= Set::empty(),
{
    reveal(run_ok);
}

/// The acts of the lives after unit `i` are what it did.
#[verifier::spinoff_prover]
proof fn lemma_acts_of(run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        0 <= i,
    ensures
        acts_as(led_of(run, units, i + 1).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0)),
{
    reveal(led_next);
}

/// What `lemma_addrs_home` needs of unit `i` (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_home_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_ok(run[i], units[i], run[i + 1]),
        world_ok(run[i], led_of(run, units, i).0),
        acts_as(led_of(run, units, i + 1).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0)),
        run[i + 1].hist.is_prefix_of(h),
        grows(led_of(run, units, i).0.ls, led_of(run, units, i + 1).0.ls),
{
    hide(crate::issued::ids_differ);
    hide(crate::drawn::slots_drawn);
    hide(crate::outs::sends_new);
    hide(server_ok_run);
    hide(run_ok);
    hide(unit_ok);
    hide(world_ok);
    lemma_led_step(h, cfg, run, units, i);
    lemma_acts_of(run, units, i);
    lemma_hist_in(h, cfg, run, units, i + 1);
}

proof fn lemma_stays_one(run: Seq<SpecServer>, c: ConnId, i: int, k: int)
    requires
        run[i].slots.contains_key(c),
        run[k].slots.contains_key(c),
        k == i + 1,
    ensures
        stays(run, c, i, k),
{
}

/// A connection there at view `i` had no address but `x` (opaque for the rlimit).
#[verifier::opaque]
pub open spec fn home_before(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr) -> bool {
    run[i].slots.contains_key(c) ==> led_of(run, units, i).0.who.contains_key(c) && all_at(run[i].slots[c], x)
}

/// A connection there before unit `i` was at `x` then, and had no other address: the step back of `lemma_addrs_home` (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_addrs_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId, x: Addr)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        k == i + 1,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        home_before(run, units, i, c, x),
    decreases k, 0int,
{
    hide(server_ok_run);
    hide(led_of);
    hide(run_ok);
    hide(unit_ok);
    hide(unit_turn);
    hide(world_ok);
    let (old, u, new) = (run[i], units[i], run[k]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
    if run[i].slots.contains_key(c) {
        lemma_home_step(h, cfg, run, units, i);
        lemma_stays_one(run, c, i, k);
        lemma_who_back(h, cfg, run, units, i, k, c);
        lemma_stayed_back(h, old, u, new, w, w2, w.who[c], x);
        lemma_addrs_upto(h, cfg, run, units, i, c, x);
        lemma_before_there(run, units, i, c, x);
    } else {
        lemma_before_none(run, units, i, c, x);
    }
}

/// Unit `i` gives a connection at `x` no other address.
#[verifier::spinoff_prover]
proof fn lemma_addrs_fwd(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId, x: Addr)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        k == i + 1,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        home_before(run, units, i, c, x),
    ensures
        home_before(run, units, k, c, x),
{
    hide(server_ok_run);
    hide(led_of);
    hide(run_ok);
    hide(unit_ok);
    hide(unit_turn);
    hide(world_ok);
    hide(all_at);
    let (old, u, new) = (run[i], units[i], run[k]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
    lemma_home_step(h, cfg, run, units, i);
    reveal(home_before);
    if !old.slots.contains_key(c) {
        lemma_addrs_born(h, old, u, new, w, w2, c, x);
    } else {
        lemma_stays_one(run, c, i, k);
        lemma_who_back(h, cfg, run, units, i, k, c);
        lemma_addrs_kept(h, old, u, new, w, w2, c, x);
    }
}

proof fn lemma_before_none(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        !run[i].slots.contains_key(c),
    ensures
        home_before(run, units, i, c, x),
{
    reveal(home_before);
}

proof fn lemma_before_there(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        home_before(run, units, i, c, x),
    ensures
        home_before(run, units, i, c, x),
{
}

/// `lemma_addrs_home` of a view that may not have the connection.
#[verifier::spinoff_prover]
proof fn lemma_addrs_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        home_before(run, units, k, c, x),
    decreases k, 1int,
{
    hide(server_ok_run);
    hide(led_of);
    hide(run_ok);
    hide(unit_ok);
    hide(unit_turn);
    if k > 0 {
        let i = k - 1;
        lemma_addrs_back(h, cfg, run, units, i, k, c, x);
        lemma_addrs_fwd(h, cfg, run, units, i, k, c, x);
    } else {
        lemma_run_start(h, cfg, run, units);
    }
}

/// A slot of a life that stayed at `x` has no other address: each is one that a datagram delivered to it came from.
#[verifier::spinoff_prover]
pub proof fn lemma_addrs_home(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        all_at(run[k].slots[c], x),
{
    hide(led_of);
    hide(run_ok);
    lemma_addrs_upto(h, cfg, run, units, k, c, x);
    reveal(home_before);
}

/// A life that stayed up to view `n` had stayed up to each view before.
pub proof fn lemma_stayed_to(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, n: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= n <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, n).0, j, x),
    ensures
        stayed(h, led_of(run, units, k).0, j, x),
    decreases n - k,
{
    hide(server_ok_run);
    if k < n {
        let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
        lemma_led_step(h, cfg, run, units, k);
        assert(acts_as(w2, acts_next(run[k], units[k], run[k + 1], w))) by {
            reveal(led_next);
        }
        lemma_stayed_to(h, cfg, run, units, k + 1, n, j, x);
        lemma_stayed_back(h, run[k], units[k], run[k + 1], w, w2, j, x);
    }
}

/// ... so its connection has one path.
pub proof fn lemma_one_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        !conn_two_paths(run[k].slots[c].q.h3s.conn),
{
    lemma_addrs_home(h, cfg, run, units, k, c, x);
    let s = run[k].slots[c];
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
    assert(crate::slot_paths::slot_on_paths(s) && crate::slot_paths::addrs_apart(s.addrs)) by {
        reveal(crate::slot_paths::slots_on_paths);
    }
    let v = s.q.h3s.conn;
    lemma_conn_paths(v);
    assert(s.q.v_conn_spec() == v);
    if conn_two_paths(v) {
        let (p, q) = choose|p: PathId, q: PathId| #[trigger] v.paths.paths.has(p) && #[trigger] v.paths.paths.has(q) && p != q;
        assert(conn_paths(v).contains(p) && conn_paths(v).contains(q));
        assert(s.addrs.dom().contains(p) && s.addrs.dom().contains(q));
        assert(s.addrs.contains_key(p) && s.addrs.contains_key(q));
    }
}

/// So no view of its slot was ended by retiring IDs, which takes a second path.
#[verifier::spinoff_prover]
pub proof fn lemma_unretired(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
    ensures
        crate::gone_pn::unretired(run, c, i),
{
    reveal(lift_from);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_led_heard(h, cfg, run, units, i);
    reveal(crate::gone_pn::unretired);
    assert forall|m: int| 0 <= m <= i && #[trigger] stays(run, c, m, i) implies !retire_end(run[m].slots[c].q.h3s.conn) by {
        assert(stays(run, c, i, i));
        lemma_who_back(h, cfg, run, units, m, i, c);
        lemma_stayed_to(h, cfg, run, units, m, units.len() as int, j, x);
        lemma_one_path(h, cfg, run, units, m, c, x);
    }
}

} // verus!
