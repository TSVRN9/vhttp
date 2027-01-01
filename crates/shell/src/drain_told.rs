//! A connection that drains without the client's CONNECTION_CLOSE was reset by the client (RFC 9000 §10.3.1), with or without a close of
//! its own: its life has an `Act::Reset`, so it is `master::closed_by_them`. `client_reset` has the converse. By induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::client_reset::lemma_said_of;
use crate::closes::close_kept;
use crate::drained::{lemma_unit_has, lives_grown};
use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::lemma_who;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::api_spec::numbered::spent_all;
use quic::rfc_conn::pkt_closes;
use quic::route::{ConnId, SpecRoute};
use quictls::api::qs_reset_step;
#[cfg(verus_keep_ghost)]
use quic::rfc_resets::reset_told;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::ends::*;
use quictls::resets::{drained_by, lemma_receive_drained, lemma_reset_drained, peer_closed, quiet, tail_of};

verus! {

/// What a call does that concerns this: `datagram`, one that came for the connection.
pub open spec fn moved_as(a: SpecConn, b: SpecConn, datagram: bool, timer: bool) -> bool {
    &&& quic::conn::log_grown(a.out_log, b.out_log)
    // A connection is over for a frame that retires IDs, for numbers used up, or by a timer.
    &&& !(a.v_phase_spec() is Closed) && b.v_phase_spec() is Closed ==> crate::gone::retire_end(b) || spent_all(b.out_log) || timer
    &&& !(a.v_phase_spec() is Open) ==> b.rx_log == a.rx_log
    &&& b.v_phase_spec() is Open ==> a.v_phase_spec() is Open
    &&& b.v_phase_spec() is Closing ==> a.v_phase_spec() is Open || a.v_phase_spec() is Closing
    &&& a.v_phase_spec() is Closed ==> b.v_phase_spec() is Closed
    &&& b.v_phase_spec() is Closing && (a.v_phase_spec() is Open || a.v_phase_spec() is Closing && a.v_close_spec() is Some)
        ==> b.v_close_spec() is Some
    &&& b.v_phase_spec() is Draining && !(a.v_phase_spec() is Draining) ==> peer_closed(a, b) || datagram
}

pub(crate) proof fn lemma_as_over(a: SpecConn, b: SpecConn, t: Option<Seq<u8>>, timed: bool, datagram: bool)
    requires
        call_over(a, b, t, timed),
        t is Some ==> datagram,
    ensures
        moved_as(a, b, datagram, timed),
{
    reveal(call_over);
}

proof fn lemma_still_as(a: SpecConn)
    ensures
        moved_as(a, a, false, false),
{
}

/// A send keeps a closed connection's reason: its paths and the packets it took.
proof fn lemma_retired_send(p: SpecQuicServer, now: u64, q: SpecQuicServer, to: Option<PathId>, b: Seq<u8>)
    requires
        transmit_step(p, now, q, to, b),
    ensures
        p.h3s.conn.v_phase_spec() is Closed && crate::gone::retire_end(p.h3s.conn) ==> crate::gone::retire_end(q.h3s.conn),
{
    let (a, c) = (p.h3s.conn, q.h3s.conn);
    lemma_over_transmit(p, now, q, to, b);
    reveal(call_over);
    crate::units_g::qsg_needs::lemma_qsg_paths(p, q, if to is Some { to->Some_0 } else { 0 });
    crate::gone::lemma_held_same(p, q);
    if a.v_phase_spec() is Closed && crate::gone::retire_end(a) {
        let (x, y) = choose|x: PathId, y: PathId| #[trigger] a.paths.paths.has(x) && #[trigger] a.paths.paths.has(y) && x != y;
        assert(c.paths.paths.has(x) && c.paths.paths.has(y));
        assert(c.rx_log == a.rx_log);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_chain_as(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.len() <= new.hist.len(),
        0 <= i < chain.len(),
    ensures
        moved_as(chain[0].h3s.conn, chain[i].h3s.conn, false, false),
        // a transmit takes no packet in, so what closes a connection for good in one is its numbers
        !(chain[0].h3s.conn.v_phase_spec() is Closed) && chain[i].h3s.conn.v_phase_spec() is Closed ==> spent_all(chain[i].h3s.conn.out_log),
    decreases i,
{
    if i > 0 {
        lemma_chain_as(old, c, now, new, chain, paths, i - 1);
        let (p, q) = (chain[i - 1], chain[i]);
        let k = new.hist.len() - old.hist.len();
        if i <= k {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
            let b = new.hist[old.hist.len() + i - 1]->Sent_bytes;
            assert(transmit_step(p, now, q, Some(paths[i - 1]), b));
            lemma_over_transmit(p, now, q, Some(paths[i - 1]), b);
            lemma_retired_send(p, now, q, Some(paths[i - 1]), b);
            lemma_as_over(p.h3s.conn, q.h3s.conn, None, false, false);
        } else if !(k > 0 && chain[k + 1] == chain[k]) {
            lemma_over_transmit(p, now, q, None, Seq::empty());
            lemma_retired_send(p, now, q, None, Seq::empty());
            lemma_as_over(p.h3s.conn, q.h3s.conn, None, false, false);
        }
        quic::api_spec::numbered::lemma_spent_grown(p.h3s.conn.out_log, q.h3s.conn.out_log);
        assert(!(p.h3s.conn.v_phase_spec() is Closed) && q.h3s.conn.v_phase_spec() is Closed ==> spent_all(q.h3s.conn.out_log)) by {
            reveal(call_over);
            reveal(quictls::resets::last_retires);
        }
    }
}

/// A datagram, of a slot there before and after.
#[verifier::spinoff_prover]
proof fn lemma_datagram_as(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        moved_as(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, true, false),
{
    reveal(dispatch_ok);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_still_as(p.h3s.conn);
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) => {
            if e == c && delivered(old, c, d, from, now, rnd, new) {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
                lemma_over_receive(p, d, path, now, rnd, q, ev);
                lemma_as_over(p.h3s.conn, q.h3s.conn, tail_of(d), false, true);
            }
        },
        SpecRoute::Reset(e) => {
            if e == c {
                let t = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
                lemma_over_reset(p, t, now, q, ev);
                lemma_as_over(p.h3s.conn, q.h3s.conn, Some(t), false, true);
            }
        },
        SpecRoute::NewInitial => {
            assert(new.slots.contains_key(c) && new.slots[c] == old.slots[c]);
        },
        _ => {},
    }
}

/// A datagram drains only for the client's close or a token that the logs show (`quictls::resets::drained_by`).
#[verifier::spinoff_prover]
proof fn lemma_datagram_drained(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        drained_by(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, tail_of(d)) || new.slots[c].q == old.slots[c].q,
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) => {
            if e == c && delivered(old, c, d, from, now, rnd, new) {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
                lemma_receive_drained(p, d, path, now, rnd, q, ev);
            }
        },
        SpecRoute::Reset(e) => {
            if e == c {
                let t = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
                lemma_reset_drained(p, t, now, q, ev);
            }
        },
        SpecRoute::NewInitial => {
            assert(new.slots.contains_key(c) && new.slots[c] == old.slots[c]);
        },
        _ => {},
    }
}

/// Any unit, of a slot there before and after.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_as(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        moved_as(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, u is Datagram || u is Told, u is Timer),
        // and a timer that does so is one that would by itself
        u is Timer && old.slots[c].q.h3s.conn.v_phase_spec() is Open && new.slots[c].q.h3s.conn.v_phase_spec() is Closed ==> crate::gone::times_out(old, u, new, c),
{
    hide(dispatch_ok);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_still_as(p.h3s.conn);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            reveal(dispatch_ok);
            assert(dispatch_ok(old, d, from, now, rnd, new));
            lemma_datagram_as(old, d, from, now, rnd, new, c);
        },
        Unit::Told { c: e, d, from, now } => {
            if e == c {
                let t = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
                lemma_over_reset(p, t, now, q, ev);
                lemma_as_over(p.h3s.conn, q.h3s.conn, Some(t), false, true);
            }
        },
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
                timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                lemma_over_timeout(p, now, rnd.conn, q, ev);
                lemma_as_over(p.h3s.conn, q.h3s.conn, None, true, false);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
                pump_step(old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_over_pump(p, now, rnd, q, ev, prog);
                lemma_as_over(p.h3s.conn, q.h3s.conn, None, false, false);
            }
        },
        Unit::Transmit { slot, now } => {
            if slot == c {
                let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
                    sends_chain(old, slot, now, new, chain, paths);
                lemma_chain_as(old, c, now, new, chain, paths, chain.len() - 1);
            }
        },
        Unit::Slot { c: e } => {
            if e == c {
                assert(quictls::api::qs_end_step(p, q, old.last_now) || quictls::shut::still_call(p, q));
                lemma_over_still(p, q, old.last_now);
                lemma_as_over(p.h3s.conn, q.h3s.conn, None, false, false);
            }
        },
        Unit::Part { c: e, end, now } => {
            if e == c {
                assert(part_step(p, end, now, q));
                assert(quictls::api::qs_end_step(p, q, now) || quictls::shut::still_call(p, q));
                lemma_over_still(p, q, now);
                lemma_as_over(p.h3s.conn, q.h3s.conn, None, false, false);
            }
        },
        _ => {},
    }
}

/// The connection of slot `c`, one that drains so, has a `Reset` in its life.
pub open spec fn told_drained(s: SpecServer, w: World, c: ConnId) -> bool {
    let v = s.slots[c].q.h3s.conn;
    &&& v.v_phase_spec() is Closing ==> v.v_close_spec() is Some
    &&& v.v_phase_spec() is Draining && !crate::gone::peer_end(v) ==> was_reset(w.ls[w.who[c]].acts)
}

#[verifier::opaque]
pub open spec fn all_told(s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> told_drained(s, w, c)
}

/// A slot there before and after leads the life it led.
#[verifier::spinoff_prover]
proof fn lemma_keeps_life(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        acts_next(old, u, new, w).who.contains_key(c),
    ensures
        w.who.contains_key(c),
        acts_next(old, u, new, w).who[c] == w.who[c],
{
    crate::h3_told::lemma_moved(old, u, new, w);
    assert(w.who.dom().contains(c));
    reveal(moved_next);
    if let Unit::Datagram { d, from, now, rnd } = u {
        if shell_route(old, d, from) is NewInitial && new.slots != old.slots {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            assert(exists|n: ConnId| #[trigger] new.slots.contains_key(n) && !old.slots.contains_key(n));
        }
    }
}

/// One slot over one unit.
#[verifier::spinoff_prover]
proof fn lemma_slot_told(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        all_told(old, w),
        world_ok(new, acts_next(old, u, new, w)),
        lives_grown(w.ls, acts_next(old, u, new, w).ls),
        close_kept(old, new, c),
        acts_next(old, u, new, w).who.contains_key(c),
    ensures
        told_drained(new, acts_next(old, u, new, w), c),
{
    let w2 = acts_next(old, u, new, w);
    let j = w2.who[c];
    let b = new.slots[c].q.h3s.conn;
    assert(new.slots.contains_key(c));
    if b.v_phase_spec() is Closing || b.v_phase_spec() is Draining && !crate::gone::peer_end(b) {
        if !old.slots.contains_key(c) {
            let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
            let c0 = lemma_over_accept(d, 0, now, r, tp, new.slots[c].q, ev);
            reveal(call_over);
            assert(c0.v_phase_spec() is Open);
            if b.v_phase_spec() is Draining {
                assert(peer_closed(c0, b));
                assert(crate::gone::peer_end(b)) by {
                    assert(pkt_closes(b.rx_log[b.rx_log.len() - 1]));
                }
            }
        } else {
            let a = old.slots[c].q.h3s.conn;
            lemma_unit_as(old, u, new, c);
            lemma_who(old, u, new, w, c);
            assert(w.who.dom().contains(c));
            lemma_keeps_life(old, u, new, w, c);
            assert(told_drained(old, w, c)) by {
                reveal(all_told);
            }
            if peer_closed(a, b) {
                assert(pkt_closes(b.rx_log[b.rx_log.len() - 1]));
            }
            if b.v_phase_spec() is Draining && !crate::gone::peer_end(b) && (a.v_phase_spec() is Open || a.v_phase_spec() is Closing) {
                assert(u is Datagram || u is Told);
                lemma_reset_said(old, u, new, w, c);
            } else if b.v_phase_spec() is Draining && !crate::gone::peer_end(b) {
                assert(b.rx_log == a.rx_log);
                assert(a.v_phase_spec() is Draining);
                assert(!crate::gone::peer_end(a));
                assert(j < w.ls.len());
                let (x, y) = (w.ls[j].acts, w2.ls[j].acts);
                assert(x.is_prefix_of(y)) by {
                    assert(lives_grown(w.ls, w2.ls));
                }
                let i = choose|i: int| 0 <= i < x.len() && (#[trigger] x[i]) is Reset;
                assert(y[i] == x[i]);
            }
        }
    }
}

/// The connection drains, and the datagram of `u` ends in a token to take, as the logs say it (RFC 9000 §10.3.1).
pub open spec fn drained_reset(u: Unit, v: SpecConn) -> bool {
    u matches Unit::Datagram { d, .. } && v.v_phase_spec() is Draining && d.len() >= 21 && reset_told(v, d.subrange(d.len() - 16, d.len() as int))
}

/// The unit that drained an open connection by a token to take says the reset.
#[verifier::spinoff_prover]
pub proof fn lemma_reset_at_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !peer_closed(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn),
        units[i] is Datagram,
        drained_reset(units[i], run[i + 1].slots[c].q.h3s.conn),
        led_of(run, units, i + 1).0.who.contains_key(c),
    ensures
        was_reset(led_of(run, units, i + 1).0.ls[led_of(run, units, i + 1).0.who[c]].acts),
{
    hide(server_ok_run);
    lemma_told_upto(h, cfg, run, units, i);
    lemma_unit_has(h, cfg, run, units, i);
    let (old, u, new, w, w3) = (run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let w2 = acts_next(old, u, new, w);
    assert(w2.who.contains_key(c));
    lemma_reset_said(old, u, new, w, c);
    assert(w3.ls[w3.who[c]].acts == w2.ls[w2.who[c]].acts);
}

/// ... for the datagram of the turn is a reset of it: split from `lemma_reset_said` for the rlimit.
#[verifier::spinoff_prover]
proof fn lemma_reset_heard(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        u is Datagram || u is Told,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open || old.slots[c].q.h3s.conn.v_phase_spec() is Closing,
        new.slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !peer_closed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
    ensures
        taken_up(old, u, new) is Some,
        reset_now(conn_in(old, c), new.slots[c].q, taken_up(old, u, new)->Some_0.1),
{
    let (p, q, at) = (conn_in(old, c), new.slots[c].q, taken_up(old, u, new));
    if u is Datagram {
        let (dg, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
        assert(dispatch_ok(old, dg, from, now, rnd, new));
        assert(at is Some && at->Some_0.1 == dg);
        lemma_datagram_drained(old, dg, from, now, rnd, new, c);
    } else {
        let (e, dg, from, now) = (u->Told_c, u->Told_d, u->Told_from, u->Told_now);
        assert(crate::told_token::told_step(old, e, dg, from, now, new));
        assert(e == c) by {
            if e != c {
                assert(new.slots[c] == old.slots[c]);
            }
        }
        let t = dg.subrange(dg.len() - 16, dg.len() as int);
        let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, t, now, new.slots[c].q, ev);
        lemma_reset_drained(old.slots[c].q, t, now, new.slots[c].q, ev);
        assert(at is Some && at->Some_0.1 == dg);
    }
}

/// A datagram that left an open or closing connection draining, with no CONNECTION_CLOSE of the client's: the life says it was reset.
#[verifier::spinoff_prover]
proof fn lemma_reset_said(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        unit_turn(old, u),
        u is Datagram || u is Told,
        world_ok(new, acts_next(old, u, new, w)),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open || old.slots[c].q.h3s.conn.v_phase_spec() is Closing,
        new.slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !peer_closed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
        acts_next(old, u, new, w).who.contains_key(c),
    ensures
        was_reset(acts_next(old, u, new, w).ls[acts_next(old, u, new, w).who[c]].acts),
{
    let w2 = acts_next(old, u, new, w);
    let m = moved_next(old, u, new, w);
    crate::h3_told::lemma_moved(old, u, new, w);
    assert(w2 == said_next(old, u, new, m)) by {
        reveal(acts_next);
    }
    let j = w2.who[c];
    assert(m.who.contains_key(c) && m.who[c] == j);
    assert(0 <= j < m.ls.len());
    lemma_said_of(old, u, new, m, j);
    assert(led(m, j));
    let d = leader(m, j);
    assert(m.who.contains_key(d) && m.who[d] == j);
    assert(d == c);
    let (p, q, at) = (conn_in(old, c), new.slots[c].q, taken_up(old, u, new));
    lemma_reset_heard(old, u, new, c);
    assert(said_acts(p, q, m.ls[j].acts, at) == seq![Act::Reset { at: at->Some_0.0 }]);
    let y = w2.ls[j].acts;
    assert(y == m.ls[j].acts + seq![Act::Reset { at: at->Some_0.0 }]);
    assert(y[m.ls[j].acts.len() as int] is Reset);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_told_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_told(run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_told_upto(h, cfg, run, units, i);
        lemma_unit_has(h, cfg, run, units, i);
        let (old, u, new, w, w3) = (run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0);
        let w2 = acts_next(old, u, new, w);
        assert(old.hist.is_prefix_of(new.hist)) by {
            assert(run_ok(h, cfg, run, units));
            assert(new.hist.take(old.hist.len() as int) == old.hist);
        }
        assert forall|c: ConnId| #[trigger] w3.who.contains_key(c) implies told_drained(new, w3, c) by {
            assert(close_kept(old, new, c));
            lemma_slot_told(old, u, new, w, c);
            assert(w2.who.contains_key(c));
            assert(w3.ls[w3.who[c]].acts == w2.ls[w2.who[c]].acts);
        }
        reveal(all_told);
    } else {
        reveal(all_told);
    }
}

} // verus!
