//! `master::gone_kept` of the server's own lives, with loss recovery's acts: a connection that ended, and not for a packet it took, was kept
//! for three probe timeouts from then on (RFC 9000 §10.2). The unit that ended it gives the period its end (quictls `ended_in`), by a probe
//! timeout that is the acts' (`undisturbed`: the unit heard nothing that would change it); gone.rs's `kept_till` carries that to the drop.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::{lemma_blind_works, lemma_moved, lemma_rest_else, lemma_rest_last};
use crate::exact::*;
use crate::gone::*;
use crate::gone_told::*;
use crate::gone_waited::*;
use crate::heard::*;
use crate::home_ack::*;
use crate::home_fired::viewed;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::idled::{idled_at, lemma_idled};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::ld_run::clamped;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::ends::*;
use quictls::glue::TlsCall;
use quictls::qsg::unheard::*;
use quictls::resets::tail_of;
use quictls::shut::{call_at, lemma_shut, still_call};

verus! {

// =====================================================================================================================
// The unit that ended the connection
// =====================================================================================================================

/// Calls at `now` took the open connection of `p` to that of `q`, which is not: they heard nothing, and the period has its end.
#[verifier::opaque]
pub open spec fn unit_ended(p: SpecQuicServer, q: SpecQuicServer, now: u64, timed: bool) -> bool {
    &&& undisturbed(p.h3s.conn, q.h3s.conn)
    &&& ended_in(p.h3s.conn, q.h3s.conn, now, timed)
}

proof fn lemma_call_ended(p: SpecQuicServer, q: SpecQuicServer, now: u64, t: Option<Seq<u8>>, timed: bool)
    requires
        p.h3s.conn.v_phase_spec() is Open,
        !(q.h3s.conn.v_phase_spec() is Open),
        deaf(p.log, q.log),
        call_at(p, q, now),
        call_over(p.h3s.conn, q.h3s.conn, t, timed),
    ensures
        unit_ended(p, q, now, timed),
{
    lemma_shut(p, q, now);
    lemma_ended_call(p.h3s.conn, q.h3s.conn, now, t, timed);
    lemma_unheard(p, q, now);
    reveal(unit_ended);
}

/// The slot's chain of transmits, `i` of them done.
#[verifier::spinoff_prover]
proof fn lemma_chain_ended(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.len() <= new.hist.len(),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= i < chain.len(),
    ensures
        unit_ended(old.slots[c].q, chain[i], now, false),
        chain[i].h3s.conn.rx_log == old.slots[c].q.h3s.conn.rx_log,
        chain[i].log == old.slots[c].q.log,
    decreases i,
{
    let o = old.slots[c].q;
    if i == 0 {
        lemma_undisturbed_refl(o.h3s.conn);
        lemma_ended_refl(o.h3s.conn, now);
        reveal(unit_ended);
    } else {
        lemma_chain_ended(old, c, now, new, chain, paths, i - 1);
        let (p, q) = (chain[i - 1], chain[i]);
        let k = new.hist.len() - old.hist.len();
        if i <= k {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
            let b = new.hist[old.hist.len() + i - 1]->Sent_bytes;
            assert(transmit_step(p, now, q, Some(paths[i - 1]), b));
            lemma_send_ended(o, p, now, q, Some(paths[i - 1]), b);
        } else if !(k > 0 && chain[k + 1] == chain[k]) {
            lemma_send_ended(o, p, now, q, None, Seq::empty());
        }
    }
}

proof fn lemma_send_ended(o: SpecQuicServer, p: SpecQuicServer, now: u64, q: SpecQuicServer, to: Option<PathId>, b: Seq<u8>)
    requires
        o.h3s.conn.v_phase_spec() is Open,
        unit_ended(o, p, now, false),
        transmit_step(p, now, q, to, b),
    ensures
        unit_ended(o, q, now, false),
        q.h3s.conn.rx_log == p.h3s.conn.rx_log,
        q.log == p.log,
{
    lemma_over_transmit(p, now, q, to, b);
    assert(call_at(p, q, now));
    lemma_shut(p, q, now);
    lemma_undisturbed_transmit(p, now, q, to, b);
    reveal(unit_ended);
    lemma_ended_next(o.h3s.conn, p.h3s.conn, q.h3s.conn, now);
    lemma_undisturbed_trans(o.h3s.conn, p.h3s.conn, q.h3s.conn);
}

/// The datagram's unit.
#[verifier::spinoff_prover]
proof fn lemma_datagram_ended(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(route_spec(old.route, d) is Reset) ==> deaf(old.slots[c].q.log, new.slots[c].q.log),
    ensures
        unit_ended(old.slots[c].q, new.slots[c].q, now, false),
        deaf(old.slots[c].q.log, new.slots[c].q.log),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    match route_spec(old.route, d) {
        SpecRoute::Existing(e) => {
            assert(e == c && delivered(old, c, d, from, now, rnd, new));
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            lemma_over_receive(p, d, path, now, rnd, q, ev);
            assert(call_at(p, q, now));
            lemma_call_ended(p, q, now, tail_of(d), false);
        },
        SpecRoute::Reset(e) => {
            assert(e == c);
            let t = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
            lemma_over_reset(p, t, now, q, ev);
            lemma_log_reset(p, t, now, q, ev);
            assert(call_at(p, q, now));
            lemma_call_ended(p, q, now, Some(t), false);
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

/// The unit whose timer ended it.
#[verifier::spinoff_prover]
proof fn lemma_timer_ended(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Timer,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        unit_ended(old.slots[c].q, new.slots[c].q, u->Timer_now, times_out(old, u, new, c)),
        new.slots[c].q.log == old.slots[c].q.log,
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
        old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
        timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
    assert(e == c);
    lemma_over_timeout(p, now, rnd.conn, q, ev);
    lemma_log_timeout(p, now, rnd.conn, q, ev);
    assert(call_at(p, q, now));
    lemma_call_ended(p, q, now, None, true);
    assert(unit_ended(p, q, now, times_out(old, u, new, c))) by {
        reveal(unit_ended);
        reveal(ended_in);
    }
}

/// A backlog step.
#[verifier::spinoff_prover]
proof fn lemma_pump_ended(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Pump,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        deaf(old.slots[c].q.log, new.slots[c].q.log),
    ensures
        unit_ended(old.slots[c].q, new.slots[c].q, u->Pump_now, false),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
        pump_step(old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
    assert(e == c);
    lemma_over_pump(p, now, rnd, q, ev, prog);
    assert(call_at(p, q, now));
    lemma_call_ended(p, q, now, None, false);
}

/// Any unit that heard nothing for the connection it ended.
#[verifier::spinoff_prover]
proof fn lemma_unit_ended(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.len() <= new.hist.len(),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        hears(old, u, new, c) ==> deaf(old.slots[c].q.log, new.slots[c].q.log),
    ensures
        unit_ended(old.slots[c].q, new.slots[c].q, old.last_now, times_out(old, u, new, c)),
        deaf(old.slots[c].q.log, new.slots[c].q.log),
        !(u is Observe),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            lemma_datagram_ended(old, d, from, now, rnd, new, c);
        },
        Unit::Timer { now, rnd } => lemma_timer_ended(old, u, new, c),
        Unit::Pump { now, rnd } => {
            lemma_pumped_is(old, u, new);
            lemma_pump_ended(old, u, new, c);
        },
        Unit::Transmit { slot, now } => {
            assert(slot == c);
            let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
            lemma_chain_ended(old, c, now, new, chain, paths, chain.len() - 1);
        },
        Unit::Slot { c: e } => {
            assert(e == c && shell_moved(p, q));
            lemma_log_still(p, q, old.last_now);
            quictls::ends::lemma_over_still(p, q, old.last_now);
            assert(call_at(p, q, old.last_now));
            lemma_call_ended(p, q, old.last_now, None, false);
        },
        Unit::Part { c: e, end, now } => {
            assert(e == c && part_step(p, end, now, q));
            assert(quictls::api::qs_end_step(p, q, now) || still_call(p, q));
            lemma_log_still(p, q, now);
            quictls::ends::lemma_over_still(p, q, now);
            assert(call_at(p, q, now));
            lemma_call_ended(p, q, now, None, false);
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

} // verus!
