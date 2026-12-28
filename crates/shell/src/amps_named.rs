//! The statement counts for a life every datagram from an address that names it (`master::bytes_from`); the server
//! counts those it gave the life's connection (`recv_by`, and `amps_low::slot_low` from path 0). From the address the
//! life began at, the first are among the second: a datagram that names a life goes to its connection (`reaches.rs`),
//! which has a path for that address, so it is delivered.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{acts_as, recv_by};
use crate::birthplace::*;
use crate::came::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::reaches::{lemma_reaches, lemma_reaches_dropped, reached};
use crate::taken::{lemma_added, lemma_prefix, took};
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::path::MAX_PATHS;

verus! {

proof fn lemma_tick_le(h: Seq<Ev>, at: int)
    requires
        0 <= at,
    ensures
        tick_of(h, at) <= at,
    decreases at,
{
    if at > 0 {
        lemma_tick_le(h, at - 1);
    }
}

/// The history only grows.
proof fn lemma_hist_grows(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= i <= k <= units.len(),
    ensures
        run[i].hist.len() <= run[k].hist.len(),
    decreases k - i,
{
    if i < k {
        lemma_hist_grows(h, cfg, run, units, i, k - 1);
        let m = k - 1;
        assert(run[m + 1].hist.take(run[m].hist.len() as int) == run[m].hist);
    }
}

/// Owners are kept.
proof fn lemma_owner_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= k <= units.len(),
        led_of(run, units, i).0.owner.contains_key(at),
    ensures
        led_of(run, units, k).0.owner.contains_key(at),
        led_of(run, units, k).0.owner[at] == led_of(run, units, i).0.owner[at],
    decreases k - i,
{
    hide(server_ok_run);
    if i < k {
        lemma_owner_later(h, cfg, run, units, i, k - 1, at);
        crate::home_room::lemma_owner_up(h, cfg, run, units, k - 1);
        crate::lives::lemma_sub(led_of(run, units, k - 1).0.owner, led_of(run, units, k).0.owner, at);
    }
}

/// The datagram a life began with is its own, from the view that has it.
#[verifier::spinoff_prover]
proof fn lemma_born_owned(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        born(ls[j]) < run[k].hist.len(),
        run[k].hist.is_prefix_of(h),
        h[born(ls[j])] is Recv,
    ensures
        j < led_of(run, units, k).0.ls.len(),
        led_of(run, units, k).0.owner.contains_key(born(ls[j])),
        led_of(run, units, k).0.owner[born(ls[j])] == j,
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_led_heard(h, cfg, run, units, k);
    crate::named::lemma_later(h, cfg, run, units, k, units.len() as int);
    reveal(lives_are);
    assert(j < w.ls.len()) by {
        reveal(crate::named::later);
    }
    let l = w.ls[j];
    assert(life_grows(l, ls[j])) by {
        reveal(crate::named::later);
    }
    assert(life_told(s.hist, s.cfg, l)) by {
        reveal(heard_ok);
    }
    crate::once::lemma_born_of(s.hist, s.cfg, l);
    assert(ls[j].acts.take(l.acts.len() as int)[0] == l.acts[0]);
    assert(born(l) == born(ls[j]));
    assert(s.hist[born(l)] == h[born(l)]);
    assert(takes(l.acts[0], born(l)));
    assert(owns(s.hist, w.owner, w.ls[j], j));
}

/// A slot that a unit's datagram reaches from the address it began at is given it.
#[verifier::spinoff_prover]
proof fn lemma_taken_in(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        u is Datagram,
        w.who.contains_key(c),
        old.slots.contains_key(c),
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c),
        old.slots[c].addrs.contains_key(0) && old.slots[c].addrs[0] == u->Datagram_from,
    ensures
        acts_next(old, u, new, w).owner.contains_key(old.hist.len() as int),
        acts_next(old, u, new, w).owner[old.hist.len() as int] == w.who[c],
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let n = old.hist.len() as int;
    assert(!crate::theorem::shut_out(old.slots[c], from)) by {
        assert(0 < MAX_PATHS);
    }
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(delivered(old, c, d, from, now, rnd, new) && new.hist.len() == n + 1);
    assert(!w.owner.contains_key(n));
    crate::h3_told::lemma_moved(old, u, new, w);
    assert(moved_next(old, u, new, w).owner.contains_key(n) && moved_next(old, u, new, w).owner[n] == w.who[c]) by {
        reveal(moved_next);
        assert(vstd::set_lib::set_int_range(n, n + 1).contains(n));
    }
}

/// The unit that took a datagram up.
proof fn lemma_took_kind(s: SpecServer, u: Unit, t: SpecServer, d: Seq<u8>, from: Addr, now: u64)
    requires
        took(s, u, t, d, from, now),
    ensures
        u is Datagram && u->Datagram_d == d && u->Datagram_from == from || u is Dropped && u->Dropped_d == d,
{
    hide(crate::theorem::dispatch_ok);
}

/// Such a unit found the table leading to each ID.
proof fn lemma_turn_routes(s: SpecServer, u: Unit)
    requires
        unit_turn(s, u),
        u is Datagram || u is Dropped,
    ensures
        routes_held(s),
{
    hide(crate::theorem::drew_at);
}

/// A dropped datagram was routed as a new connection.
proof fn lemma_dropped_route(s: SpecServer, u: Unit, t: SpecServer)
    requires
        unit_ok(s, u, t),
        u is Dropped,
    ensures
        route_spec(s.route, u->Dropped_d) is NewInitial,
{
    hide(crate::theorem::admitted_ok);
}

/// A unit of the run is a step, of a turn.
proof fn lemma_run_one(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_ok(run[k], units[k], run[k + 1]),
        unit_turn(run[k], units[k]),
        run.len() == units.len() + 1,
{
    hide(unit_ok);
    hide(unit_turn);
}

/// What a unit that took a datagram was, and found.
#[verifier::spinoff_prover]
proof fn lemma_took_one(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
    ensures
        run[k].cfg == cfg,
        run[k].hist.is_prefix_of(h),
        routes_held(run[k]),
        units[k] is Datagram && units[k]->Datagram_d == ev_data(h[at]) && units[k]->Datagram_from == ev_peer(h[at])
            || units[k] is Dropped && units[k]->Dropped_d == ev_data(h[at]) && route_spec(run[k].route, units[k]->Dropped_d) is NewInitial,
{
    hide(run_ok);
    hide(took);
    hide(unit_ok);
    hide(unit_turn);
    let (s, u, t) = (run[k], units[k], run[k + 1]);
    lemma_took_kind(s, u, t, ev_data(h[at]), ev_peer(h[at]), ev_now(h[at]));
    lemma_run_one(h, cfg, run, units, k);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    lemma_prefix(h, cfg, run, units, k);
    lemma_turn_routes(s, u);
    if u is Dropped {
        lemma_dropped_route(s, u, t);
    }
}

/// The unit that added a datagram which names a life reaches the slot that leads the life: it is no dropped one, and
/// the life had its clock read.
#[verifier::spinoff_prover]
proof fn lemma_goes_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int, x: Seq<u8>) -> (c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        0 <= k < units.len(),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        born(ls[j]) < at,
        h[born(ls[j])] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        dcid_of(ev_data(h[at])) == Some(x),
        names(h, cfg, ls[j], at, x),
    ensures
        units[k] is Datagram && units[k]->Datagram_d == ev_data(h[at]) && units[k]->Datagram_from == ev_peer(h[at]),
        reached(run[k], led_of(run, units, k).0, units[k]->Datagram_d, c, j),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(took);
    let (s, u) = (run[k], units[k]);
    lemma_took_one(h, cfg, run, units, k, at);
    let r = crate::reaches::lemma_datagram_turn(h, cfg, run, units, k);
    // No clock was read between the turn's clock and this datagram, and no datagram came.
    if until_tick(ls[j], tick_of(h, at)) is None {
        let b = born(ls[j]);
        assert(tick_of(h, at) == r - 1);
        assert(turn_at(s.hist, r));
        assert(r - 1 < b);
        assert(s.hist[b] == h[b]);
        assert(false);
    }
    if u is Dropped {
        let c = lemma_reaches_dropped(h, cfg, run, units, ls, k, j, x);
        assert(false);
    }
    lemma_reaches(h, cfg, run, units, ls, k, j, x)
}

/// The unit that added a datagram which names a life, from the address the life began at, gave it that life.
#[verifier::spinoff_prover]
proof fn lemma_given_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        0 <= k < units.len(),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        born(ls[j]) < at,
        h[born(ls[j])] is Recv,
        ev_peer(h[at]) == ev_peer(h[born(ls[j])]),
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        dcid_of(ev_data(h[at])) == Some(x),
        names(h, cfg, ls[j], at, x),
    ensures
        led_of(run, units, k + 1).0.owner.contains_key(at),
        led_of(run, units, k + 1).0.owner[at] == j,
{
    hide(server_ok_run);
    let c = lemma_goes_there(h, cfg, run, units, ls, k, j, at, x);
    let (s, u, new) = (run[k], units[k], run[k + 1]);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_led_step(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_homes(h, cfg, run, units, k);
    crate::named::lemma_later(h, cfg, run, units, k, units.len() as int);
    reveal(lives_are);
    assert(home_at(h, s, w, c)) by {
        reveal(homes);
    }
    assert(born(w.ls[j]) == born(ls[j])) by {
        assert(life_told(s.hist, s.cfg, w.ls[j])) by {
            reveal(heard_ok);
        }
        crate::once::lemma_born_of(s.hist, s.cfg, w.ls[j]);
        assert(life_grows(w.ls[j], ls[j])) by {
            reveal(crate::named::later);
        }
        assert(ls[j].acts.take(w.ls[j].acts.len() as int)[0] == w.ls[j].acts[0]);
    }
    lemma_taken_in(s, u, new, w, c);
    assert(w2.owner == acts_next(s, u, new, w).owner) by {
        reveal(led_next);
    }
}

/// From the address a life began at, what the statement counts for it is what the server gave it.
pub proof fn lemma_named_counted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        born(ls[j]) < run[k].hist.len(),
        h[born(ls[j])] is Recv,
        0 <= n <= run[k].hist.len(),
    ensures
        bytes_from(h, cfg, ls[j], n as nat, ev_peer(h[born(ls[j])])) <= recv_by(h, led_of(run, units, k).0.owner, j, n, ev_peer(h[born(ls[j])])),
    decreases n,
{
    hide(server_ok_run);
    let l = ls[j];
    let home = ev_peer(h[born(l)]);
    let o = led_of(run, units, k).0.owner;
    assert(run.len() == units.len() + 1);
    lemma_prefix(h, cfg, run, units, k);
    if n > 0 {
        lemma_named_counted(h, cfg, run, units, ls, k, j, n - 1);
        let at = n - 1;
        if let Ev::Recv { from: f, bytes, .. } = h[at] {
            if f == home && (at == born(l) || (dcid_of(bytes) matches Some(c) && names(h, cfg, l, at, c))) {
                if at == born(l) {
                    lemma_born_owned(h, cfg, run, units, ls, k, j);
                } else {
                    let x = dcid_of(bytes)->0;
                    assert(at != 0) by {
                        assert(run[0].hist == seq![Ev::Start { cfg }]);
                        lemma_prefix(h, cfg, run, units, 0);
                        assert(h.take(1)[0] == h[0]);
                    }
                    let i = lemma_added(h, cfg, run, units, at);
                    assert(i < k) by {
                        if k <= i {
                            lemma_hist_grows(h, cfg, run, units, k, i);
                        }
                    }
                    // A life has no name before it began.
                    assert(born(l) < at) by {
                        if until_tick(l, tick_of(h, at)) is Some {
                            let t = tick_of(h, at);
                            let e = choose|y: int| 0 <= y < l.acts.len() && l.acts[y] == (Act::Tick { at: t });
                            assert(l.acts[e] == (Act::Tick { at: t }));
                            lemma_tick_le(h, at);
                        }
                    }
                    lemma_given_at(h, cfg, run, units, ls, i, j, at, x);
                    lemma_owner_later(h, cfg, run, units, i + 1, k, at);
                }
            }
        }
    }
}

} // verus!
