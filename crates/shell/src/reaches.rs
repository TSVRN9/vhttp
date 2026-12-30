//! A datagram that names a life (`master::names`) reaches its connection: the connection that leads the life there has that ID (`named.rs`,
//! `firsts.rs`), and the table leads each ID a connection has to it (`theorem::routes_held`). `master::received_ok` over the lives, routing.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::exact::*;
use crate::firsts::lemma_one_unnamed;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::named::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::route::{ConnId, SpecRoute};

verus! {

/// Slot `c` leads the life of index `j`, and the datagram `d` goes there.
pub open spec fn reached(s: SpecServer, w: World, d: Seq<u8>, c: ConnId, j: int) -> bool {
    w.who.contains_key(c) && w.who[c] == j && s.slots.contains_key(c) && route_spec(s.route, d) == SpecRoute::Existing(c)
}

/// The turn whose datagram comes next at view `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_datagram_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> (r: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram || units[k] is Dropped,
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        !(h[run[k].hist.len() as int] is Clock),
    ensures
        turn_at(run[k].hist, r),
        tick_of(h, run[k].hist.len() as int) == r - 1,
        place_of(run, units, k).0 == r,
{
    hide(server_ok_run);
    let s = run[k];
    let n = s.hist.len() as int;
    let p = place_of(run, units, k);
    lemma_led_step(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    if units[k] is Datagram {
        lemma_turn_at(s.hist, units[k], p);
    } else {
        assert(crate::theorem::half_at(s.hist, p.0, false, units[k]->Dropped_pool));
    }
    let r = p.0;
    lemma_turn_tick(h, s.hist, r);
    r
}

/// The turn that `p` is at is the tick of the event after `p`.
#[verifier::spinoff_prover]
proof fn lemma_turn_tick(h: Seq<Ev>, p: Seq<Ev>, r: int)
    requires
        turn_at(p, r),
        p.is_prefix_of(h),
        p.len() < h.len(),
        !(h[p.len() as int] is Clock),
    ensures
        tick_of(h, p.len() as int) == r - 1,
{
    let n = p.len() as int;
    assert forall|i: int| r - 1 < i <= n implies !(#[trigger] h[i] is Clock) by {
        if i < n {
            assert(p[i] == h[i]);
        }
    }
    assert(p[r - 1] == h[r - 1]);
    lemma_tick_at(h, r - 1, n);
}

/// A life begun before the turn, not gone, is there and a slot leads it.
pub proof fn lemma_led_there(s: SpecServer, w: World, h: Seq<Ev>, ls: Seq<Life>, j: int, t: int) -> (c: ConnId)
    requires
        world_ok(s, w),
        later(s.hist.len() as int, w.ls, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], t) is Some,
        t < s.hist.len(),
        !gone_by(ls[j], s.hist.len() as int),
    ensures
        j < w.ls.len(),
        born(ls[j]) < s.hist.len(),
        w.who.contains_key(c) && w.who[c] == j,
        s.slots.contains_key(c),
        life_grows(w.ls[j], ls[j]),
{
    let m = ls[j];
    let e = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at: t });
    assert(m.acts[e] == (Act::Tick { at: t }));
    assert(born(m) < t);
    lemma_there(s, w, h, ls, j);
    let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
    assert(s.slots.dom().contains(c));
    reveal(later);
    c
}

/// It reaches that slot.
#[verifier::spinoff_prover]
proof fn lemma_reached_at(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, ls: Seq<Life>, j: int, r: int, c: ConnId, d: Seq<u8>, x: Seq<u8>)
    requires
        s.cfg == cfg,
        world_ok(s, w),
        heard_ok(s, w),
        drawn_for(s, w),
        routes_held(s),
        later(s.hist.len() as int, w.ls, ls),
        s.hist.is_prefix_of(h),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        born(ls[j]) < s.hist.len(),
        turn_at(s.hist, r),
        tick_of(h, s.hist.len() as int) == r - 1,
        until_tick(ls[j], r - 1) is Some,
        w.who.contains_key(c) && w.who[c] == j,
        s.slots.contains_key(c),
        dcid_of(d) == Some(x),
        names(h, cfg, ls[j], s.hist.len() as int, x),
    ensures
        reached(s, w, d, c, j),
        holds_id(s.slots[c].q, x),
{
    if !holds_id(s.slots[c].q, x) {
        assert(unheld(s, w, j, x)) by {
            assert forall|d: ConnId| #[trigger] w.who.contains_key(d) && w.who[d] == j implies !holds_id(s.slots[d].q, x) by {
                assert(c == d);
            }
        }
        lemma_one_unnamed(s, w, h, cfg, ls, j, r, x);
        lemma_tick_unnamed(s, w, h, ls, j, r - 1, x);
    }
    reveal(routes_held);
}

/// A datagram that names a life which began before its turn goes to the slot of that life's connection.
#[verifier::spinoff_prover]
pub proof fn lemma_reaches(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, x: Seq<u8>) -> (c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        routes_held(run[k]),
        run[k].cfg == cfg,
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        !(h[run[k].hist.len() as int] is Clock),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, run[k].hist.len() as int)) is Some,
        dcid_of(units[k]->Datagram_d) == Some(x),
        names(h, cfg, ls[j], run[k].hist.len() as int, x),
    ensures
        reached(run[k], led_of(run, units, k).0, units[k]->Datagram_d, c, j),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let r = lemma_datagram_turn(h, cfg, run, units, k);
    lemma_led_step(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_drawn_for(h, cfg, run, units, k);
    lemma_later(h, cfg, run, units, k, units.len() as int);
    reveal(lives_are);
    let c = lemma_led_there(s, w, h, ls, j, r - 1);
    lemma_reached_at(h, cfg, s, w, ls, j, r, c, units[k]->Datagram_d, x);
    c
}

/// A datagram that was dropped for want of fresh IDs names no such life: the table would have led it there.
#[verifier::spinoff_prover]
pub proof fn lemma_reaches_dropped(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, x: Seq<u8>) -> (c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Dropped,
        routes_held(run[k]),
        run[k].cfg == cfg,
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        !(h[run[k].hist.len() as int] is Clock),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, run[k].hist.len() as int)) is Some,
        dcid_of(units[k]->Dropped_d) == Some(x),
        names(h, cfg, ls[j], run[k].hist.len() as int, x),
    ensures
        reached(run[k], led_of(run, units, k).0, units[k]->Dropped_d, c, j),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let r = lemma_datagram_turn(h, cfg, run, units, k);
    lemma_led_step(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_drawn_for(h, cfg, run, units, k);
    lemma_later(h, cfg, run, units, k, units.len() as int);
    reveal(lives_are);
    let c = lemma_led_there(s, w, h, ls, j, r - 1);
    lemma_reached_at(h, cfg, s, w, ls, j, r, c, units[k]->Dropped_d, x);
    c
}

} // verus!
