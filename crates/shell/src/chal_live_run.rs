//! `chal_still::live_told` at every view of a run (row mm-rec-paths, the failing timer's road step): beside `chal_run`, one view on
//! from the view before. A connection born in the unit times no challenge; a transmit of its own is `chal_sends`, from a view where
//! the path the acts are on has not failed (`chal_run::sends_settled_at`); a transmit of another connection leaves its acts as they
//! were; every other unit is `chal_still::lemma_told_unit`, where a packet opened has the connection's due timers served
//! (`wake::worked_run`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_dgram::acts_of;
use crate::chal_run::*;
use crate::chal_sends::lemma_told_transmit;
use crate::chal_still::{heard_some, lemma_served_datagram, lemma_served_pump, lemma_told_unit, live_told, told_at};
use crate::exact::*;
use crate::gone_paths::{open_one, rtts_at};
use crate::home_rtt::tps_as;
use crate::lives::*;
use crate::master::*;
use crate::pathed::*;
use crate::judged_run::unit_at;
use crate::wrote::leader;
use crate::road_upto::*;
use crate::roads::{lemma_new_from, open_slot};
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::slot_paths::addrs_apart;
use crate::woven::*;
use crate::ConnId;
use quic::datagram::PathId;
use quic::api_spec::conn_view::SpecConn;
use quic::h3s_event::AppEvent;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{receive_step, respond_step, timeout_step};
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::{lemma_feds_reset, lemma_feds_shell};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{conn_fed, trs_lawful};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::path::timed;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;

verus! {

/// At view `k` connection `c`'s timed challenges have their live sends, and its path table keeps its invariant.
#[verifier::opaque]
pub open spec fn lives_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    &&& told_at(h, cfg, ls[led_of(run, units, k).0.who[c]], run, units, k, c, k)
    &&& trs_lawful(run[k].slots[c].q.h3s.conn)
}

/// So of every connection open at a view up to `m`.
#[verifier::opaque]
pub open spec fn lives_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int) -> bool {
    forall|k: int, c: ConnId| 0 <= k <= m && #[trigger] open_one(run, units, k, c) ==> lives_at(h, cfg, ls, run, units, k, c)
}

/// A connection born in the unit times nothing.
#[verifier::spinoff_prover]
proof fn lemma_live_born(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !led_of(run, units, k).0.who.contains_key(c),
        open_one(run, units, k + 1, c),
    ensures
        lives_at(h, cfg, ls, run, units, k + 1, c),
{
    lemma_born_lawful(h, cfg, run, units, k, c);
    lemma_chal_born(h, cfg, run, units, k, c);
    let q = run[k + 1].slots[c].q.h3s.conn;
    let ps = q.paths.paths;
    let j = led_of(run, units, k + 1).0.who[c];
    assert(ps.wf()) by {
        reveal(trs_lawful);
    }
    assert forall|p: PathId| #[trigger] ps.has(p) implies !timed(ps.path(p)) by {
        ps.lemma_wf();
        ps.lemma_val(p);
        let y = ps.path(p);
        assert(ps.ever(p));
        assert(quic::path::path_ok(y));
        assert(tr(ps, p) == y.amp_trace);
        if timed(y) {
            reveal(quic::api_spec::path_run::path_ran);
            let i = quic::api_spec::path_run::lemma_asked(y.amp_trace);
            assert(tr(ps, p)[i] is Asked);
        }
    }
    assert(told_at(h, cfg, ls[j], run, units, k + 1, c, k + 1)) by {
        reveal(told_at);
        reveal(live_told);
    }
    assert(lives_at(h, cfg, ls, run, units, k + 1, c)) by {
        reveal(lives_at);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_born_lawful(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !led_of(run, units, k).0.who.contains_key(c),
        open_one(run, units, k + 1, c),
    ensures
        trs_lawful(run[k + 1].slots[c].q.h3s.conn),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    lemma_unit_is(h, cfg, run, units, k);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k + 1);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    assert(new.slots.contains_key(c) && !old.slots.contains_key(c)) by {
        reveal(world_ok);
        assert(g.who.dom().contains(c));
        assert(!w.who.dom().contains(c));
    }
    crate::paths_valid::lemma_unit_lawful(old, u, new, c);
}

proof fn lemma_unit_is(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_ok(run[k], units[k], run[k + 1]),
{
    crate::credit::lemma_step_of(h, cfg, run, units, k);
    reveal(crate::credit::step_of);
}

#[verifier::spinoff_prover]
proof fn lemma_len(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run.len() == units.len() + 1,
{
    reveal(server_ok_run);
}

/// The table's invariant goes on over the unit.
#[verifier::spinoff_prover]
proof fn lemma_lawful_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        trs_lawful(run[k].slots[c].q.h3s.conn),
    ensures
        trs_lawful(run[k + 1].slots[c].q.h3s.conn),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    lemma_unit_is(h, cfg, run, units, k);
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    if u is Timer {
        lemma_lawful_timer(old, u, new, c);
    } else {
        crate::paths_valid::lemma_unit_lawful(old, u, new, c);
        if !trs_lawful(b.h3s.conn) && !(u is Pump) && !(u is Transmit) {
            if u is Datagram {
                lemma_lawful_dgram(old, u, new, c);
            } else {
                lemma_paths_kept(old, u, new, c);
                lemma_same_paths(a.h3s.conn, b.h3s.conn);
            }
        }
    }
}

/// A datagram's unit.
#[verifier::spinoff_prover]
proof fn lemma_lawful_dgram(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Datagram,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        trs_lawful(old.slots[c].q.h3s.conn),
    ensures
        trs_lawful(new.slots[c].q.h3s.conn),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    if exists|e: ConnId| route_spec(old.route, d) == SpecRoute::Existing(e) && old.slots.contains_key(e) && #[trigger] delivered(old, e, d, from, now,
        rnd, new) {
        let e = choose|e: ConnId| route_spec(old.route, d) == SpecRoute::Existing(e) && old.slots.contains_key(e) && #[trigger] delivered(old, e, d,
            from, now, rnd, new);
        if e == c {
            reveal(receive_step);
        } else {
            lemma_delivered_else(old, u, new, e, c);
        }
    } else {
        lemma_paths_kept(old, u, new, c);
        lemma_same_paths(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    }
}

/// A slot that a unit left still logged no packet.
proof fn lemma_still_rx(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        crate::amps::slot_still(old, new, c),
    ensures
        new.slots[c].q.h3s.conn.rx_log.len() == old.slots[c].q.h3s.conn.rx_log.len(),
{
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    reveal(conn_fed);
    if b.rx_log.len() > a.rx_log.len() {
        assert(Some(b.rx_log[a.rx_log.len() as int].path) == None::<PathId>);
    }
}

/// `trs_lawful` reads the table, and that there is a recovery.
proof fn lemma_same_paths(a: SpecConn, b: SpecConn)
    requires
        trs_lawful(a),
        b.paths.paths == a.paths.paths,
        (b.rs is Some) == (a.rs is Some),
    ensures
        trs_lawful(b),
{
    reveal(trs_lawful);
}

/// A timer's unit: the step keeps the invariant, and no other slot's connection moved.
#[verifier::spinoff_prover]
proof fn lemma_lawful_timer(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Timer,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        trs_lawful(old.slots[c].q.h3s.conn),
    ensures
        trs_lawful(new.slots[c].q.h3s.conn),
{
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
        old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev)
            && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
    if e == c {
        reveal(timeout_step);
    } else {
        assert(new.slots[c] == old.slots[c]);
    }
}

/// A unit that took no packets and sent nothing leaves the table as it was.
#[verifier::spinoff_prover]
proof fn lemma_paths_kept(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        !(u is Transmit) && !(u is Pump) && !(u is Timer),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        u matches Unit::Datagram { d, from, now, rnd } ==> !(route_spec(old.route, d) matches SpecRoute::Existing(e) && old.slots.contains_key(e)
            && delivered(old, e, d, from, now, rnd, new)),
    ensures
        new.slots[c].q.h3s.conn.paths.paths == old.slots[c].q.h3s.conn.paths.paths,
        (new.slots[c].q.h3s.conn.rs is Some) == (old.slots[c].q.h3s.conn.rs is Some),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    crate::amps::lemma_unit_still(old, u, new, c);
    assert((b.h3s.conn.rs is Some) == (a.h3s.conn.rs is Some)) by {
        reveal(conn_fed);
    }
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            match shell_route(old, d, from) {
                SpecRoute::Reset(e) if e == c => {
                    let tail = d.subrange(d.len() - 16, d.len() as int);
                    let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(a, tail, now, b, ev);
                    lemma_feds_reset(a, tail, now, b, ev);
                },
                _ => {},
            }
        },
        Unit::Told { c: e, d, from, now } => if e == c {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(a, tail, now, b, ev);
            lemma_feds_reset(a, tail, now, b, ev);
        },
        Unit::Slot { c: e } => if e == c {
            lemma_call_paths(a, b);
        },
        Unit::Part { c: e, end, now } => if e == c {
            lemma_part_paths(a, end, now, b);
        },
        _ => {},
    }
}

/// The shell's own call.
proof fn lemma_call_paths(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        b.h3s.conn.paths.paths == a.h3s.conn.paths.paths,
{
    let resp = arbitrary::<h3::message::SpecResponse>();
    let (ok, okb) = (Ok::<(), quic::h3_server_api::SendError>(()), Ok::<usize, quic::h3_server_api::SendError>(0));
    let e = Seq::<u8>::empty();
    if exists|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out);
        lemma_feds_shell(a, b, out, 0, resp, e, true, Seq::empty(), ok, okb, 0);
    } else if quictls::api::qs_retire_step(a, b) {
        lemma_feds_shell(a, b, Seq::empty(), 0, resp, e, true, Seq::empty(), ok, okb, 0);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), quic::h3_server_api::SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        lemma_feds_shell(a, b, Seq::empty(), id, resp, e, fin, ev, r, okb, 0);
    }
}

/// A part of the server's stop.
proof fn lemma_part_paths(a: SpecQuicServer, end: bool, now: u64, b: SpecQuicServer)
    requires
        part_step(a, end, now, b),
    ensures
        b.h3s.conn.paths.paths == a.h3s.conn.paths.paths,
{
    let ev = if exists|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_goaway_step(a, b, ev) {
        choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_goaway_step(a, b, ev)
    } else {
        Seq::empty()
    };
    lemma_feds_shell(a, b, Seq::empty(), 0, arbitrary(), Seq::empty(), true, ev, Ok(()), Ok(0), now);
}

/// A unit that opened a packet of an open connection had served its due timers.
#[verifier::spinoff_prover]
proof fn lemma_opened_served(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k + 1], c),
        heard_some(acts_of(run, units, k, c, k), acts_of(run, units, k, c, k + 1)),
    ensures
        crate::wake::timers_run(run[k], c, run[k].last_now),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    lemma_heard_grew(h, cfg, run, units, k, c);
    lemma_unit_is(h, cfg, run, units, k);
    if !(u is Pump) && !(u is Datagram) {
        crate::amps::lemma_unit_still(old, u, new, c);
        lemma_still_rx(old, new, c);
    }
    if u is Pump {
        if new.slots[c] != old.slots[c] {
            lemma_served_pump(h, cfg, run, units, k, c);
        }
    } else if u is Datagram {
        let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
        if exists|e: ConnId| route_spec(old.route, d) == SpecRoute::Existing(e) && old.slots.contains_key(e) && #[trigger] delivered(old, e, d, from,
            now, rnd, new) {
            let e = choose|e: ConnId| route_spec(old.route, d) == SpecRoute::Existing(e) && old.slots.contains_key(e) && #[trigger] delivered(old, e, d,
                from, now, rnd, new);
            if e == c {
                lemma_served_datagram(h, cfg, run, units, k, c, d, from, now, rnd);
            } else {
                lemma_delivered_else(old, u, new, e, c);
            }
        } else {
            crate::amps::lemma_unit_still(old, u, new, c);
            lemma_still_rx(old, new, c);
        }
    }
}

/// A datagram delivered to another slot leaves this one.
proof fn lemma_delivered_else(old: SpecServer, u: Unit, new: SpecServer, e: ConnId, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Datagram,
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(e),
        old.slots.contains_key(e),
        delivered(old, e, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        e != c,
    ensures
        new.slots[c] == old.slots[c],
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(shell_route(old, d, from) == SpecRoute::Existing(e));
}

/// A packet opened is one the connection logged.
#[verifier::spinoff_prover]
proof fn lemma_heard_grew(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k + 1], c),
        heard_some(acts_of(run, units, k, c, k), acts_of(run, units, k, c, k + 1)),
    ensures
        run[k + 1].slots[c].q.h3s.conn.rx_log.len() > run[k].slots[c].q.h3s.conn.rx_log.len(),
{
    let path = lemma_new_from(h, cfg, run, units, k, c);
    let (a, b) = (acts_of(run, units, k, c, k), acts_of(run, units, k, c, k + 1));
    reveal(heard_some);
    reveal(acts_of);
    let i = choose|i: int| a.len() <= i < b.len() && (#[trigger] b[i]) is Opened;
}

/// A unit that is no transmit.
#[verifier::spinoff_prover]
pub proof fn lemma_lives_fed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        lives_at(h, cfg, ls, run, units, k, c),
    ensures
        lives_at(h, cfg, ls, run, units, k + 1, c),
{
    lemma_fed_step(h, cfg, ls, run, units, k, c);
    lemma_lives_make(h, cfg, ls, run, units, k, c);
}

#[verifier::spinoff_prover]
proof fn lemma_fed_step(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        lives_at(h, cfg, ls, run, units, k, c),
    ensures
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        told_at(h, cfg, ls[led_of(run, units, k).0.who[c]], run, units, k, c, k + 1),
        trs_lawful(run[k + 1].slots[c].q.h3s.conn),
{
    lemma_fed_pre(h, cfg, ls, run, units, k, c);
    lemma_fed_timers(h, cfg, run, units, k, c);
    lemma_told_unit(h, cfg, ls[led_of(run, units, k).0.who[c]], run, units, k, c);
}

/// What a unit that is no transmit keeps of the slot, and the two halves of `lives_at` before it.
#[verifier::spinoff_prover]
proof fn lemma_fed_pre(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        lives_at(h, cfg, ls, run, units, k, c),
    ensures
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k], c),
        open_slot(run[k + 1], c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        run[k].slots[c].q.h3s.conn.paths.paths.wf(),
        run[k + 1].slots[c].q.h3s.conn.paths.paths.wf(),
        trs_lawful(run[k + 1].slots[c].q.h3s.conn),
        told_at(h, cfg, ls[led_of(run, units, k).0.who[c]], run, units, k, c, k),
{
    lemma_both(h, cfg, run, units, k, c);
    assert(trs_lawful(run[k].slots[c].q.h3s.conn) && told_at(h, cfg, ls[led_of(run, units, k).0.who[c]], run, units, k, c, k)) by {
        reveal(lives_at);
    }
    lemma_lawful_step(h, cfg, run, units, k, c);
    lemma_lawful_wf(run[k].slots[c].q.h3s.conn);
    lemma_lawful_wf(run[k + 1].slots[c].q.h3s.conn);
}

proof fn lemma_lawful_wf(c: SpecConn)
    requires
        trs_lawful(c),
    ensures
        c.paths.paths.wf(),
{
    reveal(trs_lawful);
}

/// `lives_at` after the unit, from its halves.
proof fn lemma_lives_make(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        told_at(h, cfg, ls[led_of(run, units, k).0.who[c]], run, units, k, c, k + 1),
        trs_lawful(run[k + 1].slots[c].q.h3s.conn),
    ensures
        lives_at(h, cfg, ls, run, units, k + 1, c),
{
    lemma_shift(h, cfg, ls[led_of(run, units, k).0.who[c]], run, units, k, c);
    reveal(lives_at);
}

#[verifier::spinoff_prover]
proof fn lemma_fed_timers(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k + 1], c),
    ensures
        run[k].last_now < u64::MAX,
        heard_some(acts_of(run, units, k, c, k), acts_of(run, units, k, c, k + 1)) ==> crate::wake::timers_run(run[k], c, run[k].last_now),
{
    if heard_some(acts_of(run, units, k, c, k), acts_of(run, units, k, c, k + 1)) {
        lemma_opened_served(h, cfg, run, units, k, c);
    }
    lemma_len(h, cfg, run, units);
    crate::master_proof::lemma_clock_low(h, cfg, run, units, k);
}

/// The life that `c` leads is the same at both views.
proof fn lemma_shift(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        told_at(h, cfg, l, run, units, k, c, k + 1),
    ensures
        told_at(h, cfg, l, run, units, k + 1, c, k + 1),
{
    reveal(told_at);
    reveal(acts_of);
}

/// An open connection before a unit and after it: its slot, and the life it leads, which is one.
#[verifier::spinoff_prover]
proof fn lemma_both(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
    ensures
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k], c),
        open_slot(run[k + 1], c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
{
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k + 1);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    assert(run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c)) by {
        reveal(world_ok);
        assert(w.who.dom().contains(c));
        assert(g.who.dom().contains(c));
    }
    crate::wrote::lemma_led_recs(h, cfg, run, units, k);
    assert(g.who[c] == w.who[c]) by {
        assert(crate::wrote::who_kept(w, g));
    }
    assert(open_slot(run[k], c) && open_slot(run[k + 1], c)) by {
        reveal(open_slot);
    }
}

/// A transmit of another connection leaves this one's acts as they were.
#[verifier::spinoff_prover]
proof fn lemma_lives_else(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, e: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: e, now }),
        e != c,
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        lives_at(h, cfg, ls, run, units, k, c),
    ensures
        lives_at(h, cfg, ls, run, units, k + 1, c),
{
    lemma_else_same(h, cfg, run, units, k, c, e, now);
    let j = led_of(run, units, k).0.who[c];
    assert(told_at(h, cfg, ls[j], run, units, k + 1, c, k + 1) && trs_lawful(run[k + 1].slots[c].q.h3s.conn)) by {
        reveal(lives_at);
        reveal(told_at);
        reveal(acts_of);
    }
    assert(lives_at(h, cfg, ls, run, units, k + 1, c)) by {
        reveal(lives_at);
    }
}

/// The whole acts of that life, once the ledger has its acts as they were.
#[verifier::spinoff_prover]
proof fn lemma_else_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Transmit,
        world_ok(run[k + 1], led_of(run, units, k + 1).0),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
        led_of(run, units, k + 1).0.ls[led_of(run, units, k).0.who[c]].acts == led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts,
        run[k].slots.contains_key(c),
        run[k + 1].slots[c] == run[k].slots[c],
        run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]] == whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let j = w.who[c];
    crate::woven::lemma_wholes_upto(h, cfg, run, units, k, k);
    let fs = whole_of(run, units, k);
    assert(j < fs.len()) by {
        reveal(wholes);
    }
    assert(j < g.ls.len()) by {
        reveal(world_ok);
        assert(g.who.dom().contains(c));
    }
    lemma_whole_still(old, u, new, w, g, fs, c);
    assert(whole_of(run, units, k + 1) == whole_next(old, u, new, w, g, fs));
}

#[verifier::spinoff_prover]
proof fn lemma_else_same(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, e: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: e, now }),
        e != c,
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
    ensures
        run[k + 1].slots[c] == run[k].slots[c],
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]] == whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_both(h, cfg, run, units, k, c);
    lemma_unit_is(h, cfg, run, units, k);
    assert(sent_ok(old, e, now, new));
    assert(new.slots[c] == old.slots[c]);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k + 1);
    crate::wrote::lemma_led_recs(h, cfg, run, units, k);
    let j = w.who[c];
    let w2 = acts_next(old, u, new, w);
    assert(old.slots.contains_key(e) && w.who.contains_key(e) && w.who[e] != j && 0 <= j < w.ls.len() && g.who.contains_key(c)) by {
        assert(old.slots.dom().contains(e));
        reveal(world_ok);
    }
    assert(g.ls[j].acts == w2.ls[j].acts) by {
        reveal(led_next);
    }
    assert(w2.ls[j] == w.ls[j]) by {
        reveal(acts_next);
        reveal(moved_next);
    }
    assert(g.who.contains_key(c) && g.who[c] == j && g.ls[j].acts == w.ls[j].acts);
    lemma_else_whole(h, cfg, run, units, k, c);
}

/// The acts of a life that a transmit does not touch.
#[verifier::spinoff_prover]
proof fn lemma_whole_still(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        u is Transmit,
        world_ok(new, g),
        g.who.contains_key(c),
        g.who[c] < w.ls.len(),
        g.who[c] < fs.len(),
        g.ls[g.who[c]].acts == w.ls[g.who[c]].acts,
        old.slots.contains_key(c),
        new.slots[c] == old.slots[c],
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        whole_next(old, u, new, w, g, fs)[g.who[c]] == fs[g.who[c]],
{
    let j = g.who[c];
    assert(0 <= j < g.ls.len()) by {
        reveal(world_ok);
        assert(g.who.dom().contains(c));
    }
    assert(led(g, j));
    assert(leader(g, j) == c) by {
        let d = leader(g, j);
        assert(g.who.contains_key(d) && g.who[d] == j);
        reveal(world_ok);
    }
    let xs = g.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(xs =~= Seq::<Act>::empty());
    let b = fs[j];
    let q = new.slots[c].q.h3s.conn;
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    lemma_woven_stepless(q.ld, new.slots[c].addrs, true, b, xs);
    assert(put_all(b, xs) == b);
    assert(last_opened(b, b.len() as int) == 0);
    reveal(pathed);
    reveal(whole_next);
    assert(pathed(new.hist, b, b.len() as int, road(old, c), road(new, c)) == b);
    assert(!strays(old, u, new, c));
}

/// A transmit of `c`'s, from a view where the server is on the path the acts are on and it has not failed.
#[verifier::spinoff_prover]
pub proof fn lemma_lives_sent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        sends_settled_at(h, cfg, ls, run, units, k),
        rtts_at(h, cfg, ls, run, units, k, c),
        road_view(h, cfg, ls, run, units, k, c),
        chals_at(h, cfg, ls, run, units, k, c),
        lives_at(h, cfg, ls, run, units, k, c),
    ensures
        lives_at(h, cfg, ls, run, units, k + 1, c),
{
    lemma_sent_step(h, cfg, ls, run, units, k, c, now);
    assert(trs_lawful(run[k].slots[c].q.h3s.conn)) by {
        reveal(lives_at);
    }
    lemma_lawful_step(h, cfg, run, units, k, c);
    lemma_is_at(h, cfg, ls[led_of(run, units, k).0.who[c]], run, units, k, c, whole_of(run, units, k));
    assert(lives_at(h, cfg, ls, run, units, k + 1, c)) by {
        reveal(lives_at);
    }
}

/// The paths of `lemma_lives_sent`: the acts after the transmit have the live sends of the paths after it.
#[verifier::spinoff_prover]
proof fn lemma_sent_step(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        sends_settled_at(h, cfg, ls, run, units, k),
        rtts_at(h, cfg, ls, run, units, k, c),
        road_view(h, cfg, ls, run, units, k, c),
        chals_at(h, cfg, ls, run, units, k, c),
        lives_at(h, cfg, ls, run, units, k, c),
    ensures
        0 <= k,
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        live_told(h, cfg, ls[led_of(run, units, k).0.who[c]],
            whole_next(run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0, whole_of(run, units, k))[led_of(run, units, k).0.who[c]],
            run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let j = lemma_sent_led(h, cfg, run, units, k, c, now);
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    lemma_sent_from(h, cfg, ls, run, units, k, c, now, chain, paths);
    lemma_live_after(h, cfg, ls[j], old, c, now, new, w, g, whole_of(run, units, k), j, chain, paths);
}

/// What the view before the transmit gives: its packets start as `chal_sends` has them.
#[verifier::spinoff_prover]
proof fn lemma_sent_from(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        sends_settled_at(h, cfg, ls, run, units, k),
        rtts_at(h, cfg, ls, run, units, k, c),
        road_view(h, cfg, ls, run, units, k, c),
        chals_at(h, cfg, ls, run, units, k, c),
        lives_at(h, cfg, ls, run, units, k, c),
        sends_chain(run[k], c, now, run[k + 1], chain, paths),
    ensures
        ({
            let (old, new, j) = (run[k], run[k + 1], led_of(run, units, k).0.who[c]);
            let a = whole_of(run, units, k)[j];
            &&& crate::chal_unit::starts(h, cfg, ls[j], a, old.slots[c].q, old.slots[c].addrs, now)
            &&& crate::chal_went::settled_on(h, cfg, ls[j], a, now, current_path(h, cfg, ls[j], a))
            &&& live_told(h, cfg, ls[j], a, old.slots[c].q.h3s.conn.paths.paths, old.slots[c].addrs)
            &&& trs_lawful(old.slots[c].q.h3s.conn)
            &&& addrs_apart(old.slots[c].addrs)
            &&& forall|p: PathId| #[trigger] old.slots[c].q.h3s.conn.paths.paths.has(p) <==> old.slots[c].addrs.contains_key(p)
            &&& new.slots[c].q.h3s.conn.v_phase_spec() is Open
        }),
{
    let (old, new) = (run[k], run[k + 1]);
    let j = led_of(run, units, k).0.who[c];
    assert({
        let a = whole_of(run, units, k)[j];
        road(run[k], c) == current_path(h, cfg, ls[j], a) && !path_failed(h, cfg, ls[j], a, current_path(h, cfg, ls[j], a))
    }) by {
        reveal(sends_settled_at);
    }
    lemma_starts_run(h, cfg, ls, run, units, k, c, now, chain, paths);
    assert(new.slots[c].q.h3s.conn.v_phase_spec() is Open) by {
        lemma_after_open(run, units, k, c);
    }
    assert(trs_lawful(old.slots[c].q.h3s.conn)) by {
        reveal(lives_at);
    }
    let fs = whole_of(run, units, k);
    assert(live_told(h, cfg, ls[j], fs[j], old.slots[c].q.h3s.conn.paths.paths, old.slots[c].addrs)) by {
        reveal(lives_at);
        lemma_at_is(h, cfg, ls[j], run, units, k, c, fs);
    }
    lemma_len(h, cfg, run, units);
    crate::paths_agree::lemma_view_keys(h, cfg, run, units, k, c);
}

proof fn lemma_after_open(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        open_one(run, units, k + 1, c),
    ensures
        run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
{
}

/// `told_at` in the terms of a transmit's lemmas: `fs` the acts of the lives before it.
proof fn lemma_at_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, fs: Seq<Seq<Act>>)
    requires
        fs == whole_of(run, units, k),
        told_at(h, cfg, l, run, units, k, c, k),
    ensures
        live_told(h, cfg, l, fs[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.paths.paths, run[k].slots[c].addrs),
{
    reveal(told_at);
    reveal(acts_of);
}

/// ... and after it.
#[verifier::spinoff_prover]
proof fn lemma_is_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, fs: Seq<Seq<Act>>)
    requires
        0 <= k,
        fs == whole_of(run, units, k),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        live_told(h, cfg, l, whole_next(run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0, fs)[led_of(run, units, k).0.who[c]],
            run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs),
    ensures
        told_at(h, cfg, l, run, units, k + 1, c, k + 1),
{
    assert(whole_of(run, units, k + 1) == whole_next(run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0, fs));
    reveal(told_at);
    reveal(acts_of);
}

#[verifier::spinoff_prover]
proof fn lemma_live_after(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World, g: World,
    fs: Seq<Seq<Act>>, j: int, chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        ({
            let u = Unit::Transmit { slot: c, now };
            &&& unit_at(h, old, u, new, w, g)
            &&& world_ok(old, w)
            &&& new.hist.is_prefix_of(h)
            &&& sent_ok(old, c, now, new)
            &&& old.hist.is_prefix_of(new.hist)
            &&& old.slots.contains_key(c)
            &&& new.slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& w.who.contains_key(c) && g.who.contains_key(c) && w.who[c] == j && g.who[c] == j
            &&& 0 <= j < w.ls.len() && j < fs.len()
            &&& g.ls[j].acts == acts_next(old, u, new, w).ls[j].acts
        }),
        sends_chain(old, c, now, new, chain, paths),
        crate::chal_unit::starts(h, cfg, l, fs[j], old.slots[c].q, old.slots[c].addrs, now),
        crate::chal_went::settled_on(h, cfg, l, fs[j], now, current_path(h, cfg, l, fs[j])),
        live_told(h, cfg, l, fs[j], old.slots[c].q.h3s.conn.paths.paths, old.slots[c].addrs),
        trs_lawful(old.slots[c].q.h3s.conn),
        addrs_apart(old.slots[c].addrs),
        forall|p: PathId| #[trigger] old.slots[c].q.h3s.conn.paths.paths.has(p) <==> old.slots[c].addrs.contains_key(p),
    ensures
        live_told(h, cfg, l, whole_next(old, Unit::Transmit { slot: c, now }, new, w, g, fs)[j], new.slots[c].q.h3s.conn.paths.paths,
            new.slots[c].addrs),
{
    let u = Unit::Transmit { slot: c, now };
    let w2 = acts_next(old, u, new, w);
    lemma_sent_parts(h, old, c, now, new, w, w2, chain, paths, j);
    lemma_sent_acts_told(h, cfg, l, old, c, now, new, w, g, fs, chain, paths);
    let xs = g.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let (b, r) = (fs[j], new.slots[c].q.h3s.conn.ld);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    lemma_told_transmit(h, cfg, l, b, old, c, now, new, chain, paths, xs, r, o);
}

/// One view on, from the views before: for a joint induction, with the views of `road_upto`, `rtts_upto` and `chals_upto`.
#[verifier::spinoff_prover]
pub proof fn lemma_lives_step(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        sends_settled_at(h, cfg, ls, run, units, m),
        road_upto(h, cfg, ls, run, units, m),
        rtts_upto(h, cfg, ls, run, units, m),
        chals_upto(h, cfg, ls, run, units, m),
        lives_upto(h, cfg, ls, run, units, m),
    ensures
        lives_upto(h, cfg, ls, run, units, m + 1),
{
    reveal(lives_upto);
    assert forall|k: int, c: ConnId| 0 <= k <= m + 1 && #[trigger] open_one(run, units, k, c) implies lives_at(h, cfg, ls, run, units, k, c) by {
        if k == m + 1 {
            if !led_of(run, units, m).0.who.contains_key(c) {
                lemma_live_born(h, cfg, ls, run, units, m, c);
            } else {
                lemma_was(h, cfg, run, units, m, c);
                assert(lives_at(h, cfg, ls, run, units, m, c));
                if units[m] is Transmit {
                    let (slot, now) = (units[m]->Transmit_slot, units[m]->Transmit_now);
                    if slot == c {
                        assert(rtts_at(h, cfg, ls, run, units, m, c) && road_view(h, cfg, ls, run, units, m, c) && chals_at(h, cfg, ls, run, units,
                            m, c)) by {
                            reveal(rtts_upto);
                            reveal(road_upto);
                            reveal(chals_upto);
                        }
                        lemma_lives_sent(h, cfg, ls, run, units, m, c, now);
                    } else {
                        lemma_lives_else(h, cfg, ls, run, units, m, c, slot, now);
                    }
                } else {
                    lemma_lives_fed(h, cfg, ls, run, units, m, c);
                }
            }
        }
    }
}

/// A life led before the unit, of a connection open after it, was open before.
proof fn lemma_was(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        open_one(run, units, m + 1, c),
    ensures
        open_one(run, units, m, c),
{
    assert(crate::paths_run::open_led(run, units, m + 1, c));
    crate::paths_run::lemma_was_open(h, cfg, run, units, m, c);
}

#[verifier::spinoff_prover]
pub proof fn lemma_lives_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        sends_settled(h, cfg, ls, run, units),
        road_upto(h, cfg, ls, run, units, m),
        rtts_upto(h, cfg, ls, run, units, m),
        0 <= m <= units.len(),
    ensures
        lives_upto(h, cfg, ls, run, units, m),
    decreases m,
{
    if m == 0 {
        reveal(lives_upto);
        assert forall|k: int, c: ConnId| 0 <= k <= 0 && #[trigger] open_one(run, units, k, c) implies lives_at(h, cfg, ls, run, units, k, c) by {
            assert(!open_one(run, units, 0, c));
        }
    } else {
        assert(road_upto(h, cfg, ls, run, units, m - 1) && rtts_upto(h, cfg, ls, run, units, m - 1)) by {
            reveal(road_upto);
            reveal(rtts_upto);
        }
        lemma_lives_upto(h, cfg, ls, run, units, m - 1);
        lemma_chals_upto(h, cfg, ls, run, units, m - 1);
        assert(sends_settled_at(h, cfg, ls, run, units, m - 1)) by {
            assert(sends_settled(h, cfg, ls, run, units));
        }
        lemma_lives_step(h, cfg, ls, run, units, m - 1);
    }
}

} // verus!
