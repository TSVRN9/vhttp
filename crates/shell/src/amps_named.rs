//! The statement counts for a life every datagram from an address that names it (`master::bytes_from`); the server
//! counts those it gave the life's connection (`recv_by`, and `amps_low::slot_low` from path 0). From the address the
//! life began at, the first are among the second: a datagram that names a life goes to its connection (`reaches.rs`),
//! which has a path for that address, so it is delivered. With `amps_low::slot_low` (path 0 counts at least `recv_by`),
//! that bounds `bytes_from` by what the path counts (`lemma_from_counted`), as `!master::close_fits` needs.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{acts_as, recv_by};
use crate::amps_low::{counting, home_recv, lows_told, slot_low};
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
use quictls::api_spec::qs_view::SpecQuicServer;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::path::MAX_PATHS;

verus! {

pub proof fn lemma_tick_le(h: Seq<Ev>, at: int)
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
pub(crate) proof fn lemma_hist_grows(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int)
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

/// The datagram `h[at]` names life `l`. Opaque: the header parser it goes through costs the solver dearly wherever it shows.
#[verifier::opaque]
pub open spec fn names_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int) -> bool {
    dcid_of(ev_data(h[at])) matches Some(x) && names(h, cfg, l, at, x)
}

/// One event more of `bytes_from`.
pub(crate) proof fn lemma_bytes_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: nat, from: Addr)
    requires
        0 < n <= h.len(),
    ensures
        bytes_from(h, cfg, l, n, from) == bytes_from(h, cfg, l, (n - 1) as nat, from) + if h[n - 1] is Recv && ev_peer(h[n - 1]) == from && (n - 1
            == born(l) || names_at(h, cfg, l, n - 1)) {
            ev_data(h[n - 1]).len()
        } else {
            0
        },
{
    reveal(names_at);
}

/// The slot of `c` has its path 0 at `a`. Opaque: told on, not looked into.
#[verifier::opaque]
pub open spec fn home_is(s: SpecServer, c: ConnId, a: Addr) -> bool {
    s.slots[c].addrs.contains_key(0) && s.slots[c].addrs[0] == a
}

/// Owners `o` give life `j` every datagram of the first `m` events that `bytes_from` counts. Opaque: told on.
#[verifier::opaque]
pub open spec fn owned_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, o: Map<int, int>, j: int, m: int, home: Addr) -> bool {
    forall|at: int| 0 <= at < m && (#[trigger] h[at]) is Recv && ev_peer(h[at]) == home && (at == born(l) || names_at(h, cfg, l, at))
        ==> o.contains_key(at) && o[at] == j
}

/// Through event `n`, what `bytes_from` counts of `l` from `home` is no more than what owners `o` count for life `j`
/// there. Opaque: the two recursive counts cost the solver dearly wherever they show.
#[verifier::opaque]
pub open spec fn counted_le(h: Seq<Ev>, cfg: SpecConfig, l: Life, o: Map<int, int>, j: int, n: int, home: Addr) -> bool {
    bytes_from(h, cfg, l, n as nat, home) <= recv_by(h, o, j, n, home)
}

/// What the statement counts for life `l` from `from`, in the first `n` events, is no more than path 0 of `q` counts.
#[verifier::opaque]
pub open spec fn counted_within(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: nat, from: Addr, q: SpecQuicServer) -> bool {
    bytes_from(h, cfg, l, n, from) <= home_recv(q)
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

/// A slot that a unit's datagram reaches, from an address it does not shut out, is given it.
#[verifier::spinoff_prover]
proof fn lemma_taken_in(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        u is Datagram,
        w.who.contains_key(c),
        old.slots.contains_key(c),
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c),
        !crate::theorem::shut_out(old.slots[c], u->Datagram_from),
    ensures
        acts_next(old, u, new, w).owner.contains_key(old.hist.len() as int),
        acts_next(old, u, new, w).owner[old.hist.len() as int] == w.who[c],
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let n = old.hist.len() as int;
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

/// The table leads a dropped datagram to no connection: it was routed as a new one, maybe past a reset token from an
/// address its connection does not hold (`shell_route`).
proof fn lemma_dropped_route(s: SpecServer, u: Unit, t: SpecServer)
    requires
        unit_ok(s, u, t),
        u is Dropped,
    ensures
        shell_route(s, u->Dropped_d, u->Dropped_from) is NewInitial,
        !(route_spec(s.route, u->Dropped_d) is Existing),
{
    hide(crate::theorem::admitted_ok);
}

/// A unit of the run is a step.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_ok(run[k], units[k], run[k + 1]),
{
    hide(server_ok_run);
    hide(unit_ok);
    lemma_led_step(h, cfg, run, units, k);
}

/// And of a turn.
#[verifier::spinoff_prover]
proof fn lemma_run_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_turn(run[k], units[k]),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(unit_turn);
    lemma_unit_sound(h, cfg, run, units, k);
}

/// Its view has the run's configuration and the start of its history.
#[verifier::spinoff_prover]
proof fn lemma_run_hist(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        run[k].cfg == cfg,
        run[k].hist.is_prefix_of(h),
{
    hide(server_ok_run);
    assert(run.len() == units.len() + 1);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, k);
    lemma_prefix(h, cfg, run, units, k);
}

/// What a unit that took a datagram was, and found.
#[verifier::spinoff_prover]
proof fn lemma_took_one(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
    ensures
        run[k].cfg == cfg,
        run[k].hist.is_prefix_of(h),
        routes_held(run[k]),
        units[k] is Datagram && units[k]->Datagram_d == ev_data(h[at]) && units[k]->Datagram_from == ev_peer(h[at])
            || units[k] is Dropped && units[k]->Dropped_d == ev_data(h[at]) && !(route_spec(run[k].route, units[k]->Dropped_d) is Existing),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(took);
    hide(unit_ok);
    hide(unit_turn);
    let (s, u, t) = (run[k], units[k], run[k + 1]);
    lemma_took_kind(s, u, t, ev_data(h[at]), ev_peer(h[at]), ev_now(h[at]));
    lemma_run_step(h, cfg, run, units, k);
    lemma_run_turn(h, cfg, run, units, k);
    lemma_run_hist(h, cfg, run, units, k);
    lemma_turn_routes(s, u);
    if u is Dropped {
        lemma_dropped_route(s, u, t);
    }
}

/// A datagram that names a life began before it came in a turn of the life's: no clock was read between the turn's clock and
/// this datagram, and no datagram came.
#[verifier::spinoff_prover]
proof fn lemma_named_clocked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram || units[k] is Dropped,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        born(ls[j]) < at,
        h[born(ls[j])] is Recv,
        names_at(h, cfg, ls[j], at),
    ensures
        until_tick(ls[j], tick_of(h, at)) is Some,
{
    hide(server_ok_run);
    reveal(names_at);
    let s = run[k];
    let r = crate::reaches::lemma_datagram_turn(h, cfg, run, units, k);
    if until_tick(ls[j], tick_of(h, at)) is None {
        let b = born(ls[j]);
        assert(tick_of(h, at) == r - 1);
        assert(turn_at(s.hist, r));
        assert(r - 1 < b);
        assert(s.hist[b] == h[b]);
        assert(false);
    }
}

/// A dropped datagram names no life: the table would have led it to the life's slot.
#[verifier::spinoff_prover]
proof fn lemma_none_dropped(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Dropped,
        !(route_spec(run[k].route, units[k]->Dropped_d) is Existing),
        routes_held(run[k]),
        run[k].cfg == cfg,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        ev_data(h[at]) == units[k]->Dropped_d,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
        names_at(h, cfg, ls[j], at),
    ensures
        false,
{
    hide(server_ok_run);
    reveal(names_at);
    let x = dcid_of(units[k]->Dropped_d)->0;
    let c = lemma_reaches_dropped(h, cfg, run, units, ls, k, j, x);
}

/// `lemma_reaches` of a datagram that names the life.
#[verifier::spinoff_prover]
proof fn lemma_reaches_named(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int) -> (c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        routes_held(run[k]),
        run[k].cfg == cfg,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        ev_data(h[at]) == units[k]->Datagram_d,
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
        names_at(h, cfg, ls[j], at),
    ensures
        reached(run[k], led_of(run, units, k).0, units[k]->Datagram_d, c, j),
{
    hide(server_ok_run);
    reveal(names_at);
    let x = dcid_of(units[k]->Datagram_d)->0;
    lemma_reaches(h, cfg, run, units, ls, k, j, x)
}

/// The unit that added a datagram which names a life reaches the slot that leads the life: it is no dropped one, and
/// the life had its clock read.
#[verifier::spinoff_prover]
proof fn lemma_goes_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int) -> (c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        0 <= k < units.len(),
        units[k] is Datagram || units[k] is Dropped && !(route_spec(run[k].route, units[k]->Dropped_d) is Existing),
        routes_held(run[k]),
        run[k].cfg == cfg,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        units[k] is Datagram ==> ev_data(h[at]) == units[k]->Datagram_d,
        units[k] is Dropped ==> ev_data(h[at]) == units[k]->Dropped_d,
        born(ls[j]) < at,
        h[born(ls[j])] is Recv,
        names_at(h, cfg, ls[j], at),
    ensures
        units[k] is Datagram,
        reached(run[k], led_of(run, units, k).0, units[k]->Datagram_d, c, j),
{
    hide(server_ok_run);
    lemma_named_clocked(h, cfg, run, units, ls, k, j, at);
    if units[k] is Dropped {
        lemma_none_dropped(h, cfg, run, units, ls, k, j, at);
    }
    lemma_reaches_named(h, cfg, run, units, ls, k, j, at)
}

/// `lemma_goes_there` of the unit that took the datagram.
#[verifier::spinoff_prover]
proof fn lemma_taken_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int) -> (c: ConnId)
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
        names_at(h, cfg, ls[j], at),
    ensures
        units[k] is Datagram && units[k]->Datagram_d == ev_data(h[at]) && units[k]->Datagram_from == ev_peer(h[at]),
        reached(run[k], led_of(run, units, k).0, units[k]->Datagram_d, c, j),
        unit_ok(run[k], units[k], run[k + 1]),
{
    lemma_took_one(h, cfg, run, units, k, at);
    lemma_run_step(h, cfg, run, units, k);
    lemma_goes_there(h, cfg, run, units, ls, k, j, at)
}

/// The slot that leads a life has its path 0 where the life began.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_home(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        0 <= j < ls.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
    ensures
        home_is(run[k], c, ev_peer(h[born(ls[j])])),
{
    reveal(home_is);
    lemma_home_view(h, cfg, run, units, k, c);
    lemma_born_view(h, cfg, run, units, ls, k, j, c);
}

/// A view's slot is at home.
#[verifier::spinoff_prover]
proof fn lemma_home_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        home_at(h, run[k], led_of(run, units, k).0, c),
{
    hide(server_ok_run);
    hide(run_ok);
    lemma_homes(h, cfg, run, units, k);
    reveal(homes);
}

/// The life of a view's slot began where it did at the end of the run.
#[verifier::spinoff_prover]
proof fn lemma_born_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        0 <= j < ls.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
    ensures
        born(led_of(run, units, k).0.ls[j]) == born(ls[j]),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_led_heard(h, cfg, run, units, k);
    crate::named::lemma_later(h, cfg, run, units, k, units.len() as int);
    reveal(lives_are);
    assert(life_told(s.hist, s.cfg, w.ls[j]) && 0 <= j < w.ls.len()) by {
        reveal(heard_ok);
    }
    crate::once::lemma_born_of(s.hist, s.cfg, w.ls[j]);
    assert(life_grows(w.ls[j], ls[j])) by {
        reveal(crate::named::later);
    }
    assert(ls[j].acts.take(w.ls[j].acts.len() as int)[0] == w.ls[j].acts[0]);
}

/// The owners after a unit are those of its acts.
proof fn lemma_next_owner(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        0 <= k < units.len(),
    ensures
        led_of(run, units, k + 1).0.owner == acts_next(run[k], units[k], run[k + 1], led_of(run, units, k).0).owner,
{
    reveal(led_next);
}

/// A view's world is in order.
proof fn lemma_world(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        world_ok(run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, k);
}

/// ... once it is known to have reached that life's connection (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_given_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        0 <= k < units.len(),
        at == run[k].hist.len(),
        units[k] is Datagram && units[k]->Datagram_d == ev_data(h[at]) && units[k]->Datagram_from == ev_peer(h[at]),
        ev_peer(h[at]) == ev_peer(h[born(ls[j])]),
        reached(run[k], led_of(run, units, k).0, units[k]->Datagram_d, c, j),
        unit_ok(run[k], units[k], run[k + 1]),
    ensures
        led_of(run, units, k + 1).0.owner.contains_key(at),
        led_of(run, units, k + 1).0.owner[at] == j,
{
    let (s, u, new) = (run[k], units[k], run[k + 1]);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_world(h, cfg, run, units, k);
    lemma_slot_home(h, cfg, run, units, ls, k, j, c);
    assert(!crate::theorem::shut_out(s.slots[c], u->Datagram_from)) by {
        reveal(home_is);
        assert(0 < MAX_PATHS);
    }
    lemma_taken_in(s, u, new, w, c);
    lemma_next_owner(run, units, k);
}

/// The unit that added a datagram which names a life, from the address the life began at, gave it that life.
#[verifier::spinoff_prover]
proof fn lemma_given_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int)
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
        names_at(h, cfg, ls[j], at),
    ensures
        led_of(run, units, k + 1).0.owner.contains_key(at),
        led_of(run, units, k + 1).0.owner[at] == j,
{
    let c = lemma_taken_there(h, cfg, run, units, ls, k, j, at);
    lemma_given_there(h, cfg, run, units, ls, k, j, at, c);
}

/// Each such datagram is the life's: the one it began with, and each that names it.
#[verifier::spinoff_prover]
proof fn lemma_event_owned(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        born(ls[j]) < run[k].hist.len(),
        h[born(ls[j])] is Recv,
        0 <= at < run[k].hist.len(),
        h[at] is Recv,
        ev_peer(h[at]) == ev_peer(h[born(ls[j])]),
        at == born(ls[j]) || names_at(h, cfg, ls[j], at),
    ensures
        led_of(run, units, k).0.owner.contains_key(at),
        led_of(run, units, k).0.owner[at] == j,
{
    hide(server_ok_run);
    hide(run_ok);
    lemma_view_hist(h, cfg, run, units, k);
    if at == born(ls[j]) {
        lemma_born_owned(h, cfg, run, units, ls, k, j);
    } else {
        let i = lemma_adder_before(h, cfg, run, units, k, at);
        lemma_after_born(h, cfg, ls[j], at);
        lemma_given_at(h, cfg, run, units, ls, i, j, at);
        lemma_owner_later(h, cfg, run, units, i + 1, k, at);
    }
}

/// The unit that added datagram `at`, before the view.
#[verifier::spinoff_prover]
proof fn lemma_adder_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int) -> (i: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= at < run[k].hist.len(),
        h[at] is Recv,
    ensures
        0 <= i < k,
        at == run[i].hist.len(),
        at < h.len(),
        took(run[i], units[i], run[i + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
{
    hide(took);
    assert(run.len() == units.len() + 1);
    lemma_prefix(h, cfg, run, units, k);
    lemma_prefix(h, cfg, run, units, 0);
    assert(run[0].hist == seq![Ev::Start { cfg }]);
    assert(h.take(1)[0] == h[0]);
    let i = lemma_added(h, cfg, run, units, at);
    if k <= i {
        lemma_hist_grows(h, cfg, run, units, k, i);
    }
    i
}

/// A life has no name before it began.
proof fn lemma_after_born(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int)
    requires
        0 <= at,
        ticks_ok(h, l),
        names_at(h, cfg, l, at),
    ensures
        born(l) < at || born(l) == at,
{
    reveal(names_at);
    if until_tick(l, tick_of(h, at)) is Some {
        let t = tick_of(h, at);
        let e = choose|y: int| 0 <= y < l.acts.len() && l.acts[y] == (Act::Tick { at: t });
        assert(l.acts[e] == (Act::Tick { at: t }));
        lemma_tick_le(h, at);
    }
}

/// `lemma_sum_within`, closed.
proof fn lemma_sum_closed(h: Seq<Ev>, cfg: SpecConfig, l: Life, o: Map<int, int>, j: int, n: int, m: int, home: Addr)
    requires
        0 <= n <= m <= h.len(),
        owned_all(h, cfg, l, o, j, m, home),
    ensures
        counted_le(h, cfg, l, o, j, n, home),
{
    lemma_sum_within(h, cfg, l, o, j, n, m, home);
    reveal(counted_le);
}

/// So the statement's count is within the server's, of owners `o` that have every such datagram.
proof fn lemma_sum_within(h: Seq<Ev>, cfg: SpecConfig, l: Life, o: Map<int, int>, j: int, n: int, m: int, home: Addr)
    requires
        0 <= n <= m <= h.len(),
        owned_all(h, cfg, l, o, j, m, home),
    ensures
        bytes_from(h, cfg, l, n as nat, home) <= recv_by(h, o, j, n, home),
    decreases n,
{
    hide(bytes_from);
    reveal(owned_all);
    if n > 0 {
        lemma_sum_within(h, cfg, l, o, j, n - 1, m, home);
        lemma_bytes_step(h, cfg, l, n as nat, home);
        assert(h[n - 1] is Recv ==> ev_data(h[n - 1]) == h[n - 1]->Recv_bytes);
    } else {
        lemma_bytes_none(h, cfg, l, home);
    }
}

proof fn lemma_bytes_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, from: Addr)
    ensures
        bytes_from(h, cfg, l, 0, from) == 0,
{
}

/// From the address a life began at, what the statement counts for it is what the server gave it.
/// `o`, `home` and `m` are named by the caller: written out in the ensures they cost the solver dearly.
#[verifier::spinoff_prover]
pub proof fn lemma_named_counted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, o: Map<int, int>, m: int, home: Addr, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        born(ls[j]) < m,
        m == run[k].hist.len(),
        h[born(ls[j])] is Recv,
        home == ev_peer(h[born(ls[j])]),
        o == led_of(run, units, k).0.owner,
        0 <= n <= m,
    ensures
        counted_le(h, cfg, ls[j], o, j, n, home),
{
    hide(server_ok_run);
    hide(run_ok);
    reveal(owned_all);
    lemma_view_hist(h, cfg, run, units, k);
    assert forall|at: int| 0 <= at < m && (#[trigger] h[at]) is Recv && ev_peer(h[at]) == home && (at == born(ls[j]) || names_at(h, cfg, ls[j], at))
        implies o.contains_key(at) && o[at] == j by {
        lemma_event_owned(h, cfg, run, units, ls, k, j, at);
    }
    lemma_sum_closed(h, cfg, ls[j], o, j, n, m, home);
}

/// A view's history is the start of the whole one.
pub(crate) proof fn lemma_view_hist(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        run[k].hist.len() <= h.len(),
        run[k].hist.is_prefix_of(h),
{
    lemma_prefix(h, cfg, run, units, k);
}

/// The statement's count is within the server's, the server's only grows, and path 0 has at least the last.
#[verifier::spinoff_prover]
proof fn lemma_bound_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, c: ConnId, j: int, n: int, len: int, home: Addr)
    requires
        counted_le(h, cfg, l, w.owner, j, n, home),
        lows_told(h, s, w),
        w.who.contains_key(c),
        j == w.who[c],
        counting(s.slots[c].q),
        home_is(s, c, home),
        len == s.hist.len(),
        0 <= n <= len <= h.len(),
    ensures
        counted_within(h, cfg, l, n as nat, home, s.slots[c].q),
{
    hide(recv_by);
    hide(bytes_from);
    hide(home_recv);
    hide(counting);
    assert(slot_low(h, s, w, c)) by {
        reveal(lows_told);
    }
    assert(w.owner.submap_of(w.owner));
    crate::amps::lemma_recv_more(h, w.owner, w.owner, j, n, len, home);
    reveal(home_is);
    reveal(counted_le);
    reveal(counted_within);
}

/// So what the statement counts from a life's first address is no more than what path 0 of its connection counts, while
/// that connection may still send: the side of `master::close_fits` that a close held back has to show is small.
/// The caller has `home_is` from `lemma_slot_home` and `counted_le` from `lemma_named_counted`, and names `w`, `home`
/// and `len` as for that lemma: in one lemma the three together go over the solver's limit.
#[verifier::spinoff_prover]
pub proof fn lemma_from_counted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, l: Life, j: int, w: World, len: int, home: Addr, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        w == led_of(run, units, k).0,
        w.who.contains_key(c),
        j == w.who[c],
        counting(run[k].slots[c].q),
        len == run[k].hist.len(),
        0 <= n <= len,
        home_is(run[k], c, home),
        counted_le(h, cfg, l, w.owner, j, n, home),
    ensures
        counted_within(h, cfg, l, n as nat, home, run[k].slots[c].q),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(counting);
    lemma_view_lows(h, cfg, run, units, k, w, len);
    lemma_bound_in(h, cfg, l, run[k], w, c, j, n, len, home);
}

proof fn lemma_view_lows(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, w: World, len: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        w == led_of(run, units, k).0,
        len == run[k].hist.len(),
    ensures
        lows_told(h, run[k], w),
        len <= h.len(),
{
    hide(server_ok_run);
    hide(run_ok);
    lemma_view_hist(h, cfg, run, units, k);
    crate::amps_low::lemma_lows_upto(h, cfg, run, units, k);
}

// =====================================================================================================================
// Another address of the client's
// =====================================================================================================================

/// From one view to the next the lives are no fewer, and a slot that had a life before still leads it.
#[verifier::spinoff_prover]
proof fn lemma_led_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        led_of(run, units, m + 1).0.who.contains_key(c),
        led_of(run, units, m + 1).0.who[c] < led_of(run, units, m).0.ls.len(),
    ensures
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, m).0.who[c] == led_of(run, units, m + 1).0.who[c],
        led_of(run, units, m).0.ls.len() <= led_of(run, units, m + 1).0.ls.len(),
{
    hide(server_ok_run);
    lemma_led_told(h, cfg, run, units, m);
    lemma_led_grown(h, cfg, run, units, m);
    lemma_next_who(run, units, m);
}

proof fn lemma_next_who(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        0 <= k < units.len(),
    ensures
        led_of(run, units, k + 1).0.who == acts_next(run[k], units[k], run[k + 1], led_of(run, units, k).0).who,
{
    reveal(led_next);
}

/// A life has one slot: since the view that had the life, the slot that leads it was there and led it.
#[verifier::spinoff_prover]
proof fn lemma_slot_since(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        j < led_of(run, units, m).0.ls.len(),
    ensures
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        crate::gone::stays(run, c, m, k),
        forall|i: int| m <= i <= k ==> (#[trigger] led_of(run, units, i)).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
    decreases k - m,
{
    hide(server_ok_run);
    lemma_world(h, cfg, run, units, k);
    assert(run[k].slots.contains_key(c)) by {
        assert(led_of(run, units, k).0.who.dom().contains(c));
        assert(run[k].slots.dom().contains(c));
    }
    if m < k {
        lemma_ls_more(h, cfg, run, units, m, k - 1);
        lemma_led_on(h, cfg, run, units, k - 1, c);
        lemma_slot_since(h, cfg, run, units, m, k - 1, c, j);
    }
}

proof fn lemma_ls_more(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= k <= units.len(),
    ensures
        led_of(run, units, m).0.ls.len() <= led_of(run, units, k).0.ls.len(),
    decreases k - m,
{
    hide(server_ok_run);
    if m < k {
        lemma_ls_more(h, cfg, run, units, m, k - 1);
        lemma_led_grown(h, cfg, run, units, k - 1);
    }
}

/// A slot's addresses only grow, unit by unit.
#[verifier::spinoff_prover]
proof fn lemma_addrs_one(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
    ensures
        crate::recs::addrs_grew(run[m].slots[c].addrs, run[m + 1].slots[c].addrs),
{
    hide(server_ok_run);
    let (s, u, t) = (run[m], units[m], run[m + 1]);
    let w = led_of(run, units, m).0;
    lemma_run_step(h, cfg, run, units, m);
    lemma_run_turn(h, cfg, run, units, m);
    assert(s.slots[c].q.h3s.conn.rs is Some) by {
        crate::amps::lemma_amps_upto(h, cfg, run, units, m);
        reveal(crate::amps::amps_told);
        assert(crate::amps::slot_amp(h, s, w, c));
        reveal(crate::amps::amp_told);
    }
    crate::birthplace::lemma_addrs_on(s, u, t, c);
}

proof fn lemma_addrs_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= k < units.len(),
        crate::gone::stays(run, c, m, k),
        forall|i: int| m <= i <= k ==> (#[trigger] led_of(run, units, i)).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
    ensures
        crate::recs::addrs_grew(run[m].slots[c].addrs, run[k].slots[c].addrs),
    decreases k - m,
{
    hide(server_ok_run);
    if m < k {
        assert(crate::gone::stays(run, c, m, k - 1));
        lemma_addrs_from(h, cfg, run, units, m, k - 1, c, j);
        assert(run[k - 1].slots.contains_key(c) && run[k].slots.contains_key(c));
        assert(led_of(run, units, k - 1).0.who.contains_key(c));
        lemma_addrs_one(h, cfg, run, units, k - 1, c);
    }
}

/// A slot does not shut out an address that it, or a later view of it, has a path for.
#[verifier::spinoff_prover]
proof fn lemma_not_shut(old: SpecSlot, later: SpecSlot, p: PathId)
    requires
        crate::slot_paths::addrs_apart(old.addrs),
        crate::slot_paths::addrs_apart(later.addrs),
        crate::recs::addrs_grew(old.addrs, later.addrs),
        later.addrs.contains_key(p),
    ensures
        !crate::theorem::shut_out(old, later.addrs[p]),
{
    let from = later.addrs[p];
    assert(old.addrs.contains_key(0));
    assert(later.addrs[0] == old.addrs[0]);
    assert(from.local == later.addrs[0].local);
    assert(p < MAX_PATHS);
    if crate::theorem::paths_full(old, from) {
        assert(old.addrs.contains_key(p) && old.addrs[p] != from);
        assert(later.addrs[p] == old.addrs[p]);
    }
}

/// A datagram that names a life, from an address that the life's slot has a path for at view `k`, is the life's too.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_held_owned(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, c: ConnId,
    p: PathId, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        born(ls[j]) < run[k].hist.len(),
        h[born(ls[j])] is Recv,
        0 <= at < run[k].hist.len(),
        ev_peer(h[born(ls[j])]) != ev_peer(h[at]),
        h[at] is Recv,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots[c].addrs.contains_key(p) && run[k].slots[c].addrs[p] == ev_peer(h[at]),
        names_at(h, cfg, ls[j], at),
    ensures
        led_of(run, units, k).0.owner.contains_key(at),
        led_of(run, units, k).0.owner[at] == j,
{
    hide(server_ok_run);
    lemma_after_born(h, cfg, ls[j], at);
    let i = lemma_adder_before(h, cfg, run, units, k, at);
    let c2 = lemma_taken_there(h, cfg, run, units, ls, i, j, at);
    let (s, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_world(h, cfg, run, units, i);
    assert(j < w.ls.len());
    lemma_slot_since(h, cfg, run, units, i, k, c, j);
    assert(c2 == c);
    assert(run[i].slots.contains_key(c));
    lemma_addrs_from(h, cfg, run, units, i, k, c, j);
    assert(run[k].slots.contains_key(c));
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
    assert(crate::slot_paths::addrs_apart(s.slots[c].addrs) && crate::slot_paths::addrs_apart(run[k].slots[c].addrs)) by {
        reveal(crate::slot_paths::slots_on_paths);
    }
    lemma_not_shut(s.slots[c], run[k].slots[c], p);
    lemma_taken_in(s, u, new, w, c);
    lemma_next_owner(run, units, i);
    lemma_owner_later(h, cfg, run, units, i + 1, k, at);
}

} // verus!
