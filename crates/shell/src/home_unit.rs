//! `home_run.rs`'s slots, unit by unit, over a whole run (`lemma_home_rtt`): at every view, the round trip that the acts of a life give
//! (`master::rtt`) is the one its connection's loss recovery has, as long as every datagram that came for it came from one address.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
use crate::h3_told::*;
use crate::came::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::outs::*;
use crate::wrote::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_log::*;
use crate::home_run::*;
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::{lemma_marks_none, lemma_marks_trans, lemma_unmarked_last, lemma_unrenewed_cat, lemma_unrenewed_none, marks_last, renewed, unmarked};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
use quic::datagram::{PathId, SpecOutPacket, SpecPlain};
use quic::codes::KEY_UPDATE_ERROR;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, got_from, got_ok, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::{born_by, log_by};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::*;
use quictls::glue::TlsCall;

#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
use quic::route::{CidUpdate, ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quic::h3s_event::AppEvent;
use quic::h3_server_api::SendError;
use quic::api_spec::conn_view::SpecConn;

verus! {

// =====================================================================================================================
// What a unit is to a slot
// =====================================================================================================================

/// Slot `c` took no packet: it went on by steps that no frame made and that gave up no space, and TLS stood still.
/// What it lost, a timeout by its time found.
pub open spec fn quiet_on(a: SpecSlot, b: SpecSlot) -> bool {
    &&& calm(a.q.h3s.conn.ld, b.q.h3s.conn.ld)
    &&& b.q.h3s.conn.ld.grew(a.q.h3s.conn.ld)
    &&& hushed(b.q.h3s.conn.ld, a.q.h3s.conn.ld.steps.len() as int)
    &&& lost_right(b.q.h3s.conn.ld, a.q.h3s.conn.ld.steps.len() as int, b.q.h3s.conn.now)
    &&& b.q.log == a.q.log && b.q.tls == a.q.tls
    &&& lone(a.q, 0) ==> lone(b.q, 0)
    &&& b.addrs == a.addrs
    // RFC 9002 §6.2.1: only the loss detection timer lets a PTO expire.
    &&& fired_right(a.q, b.q)
    // RFC 9002 §7.6.1: persistent congestion is judged by the client's max_ack_delay.
    &&& mads_by(b.q.h3s.conn.ld, a.q.h3s.conn.ld.steps.len() as int, ack_tp_in(a.q.log).mad)
    // RFC 9002 §7.8: only a poll that sent nothing marks the window, as its last step.
    &&& marks_last(b.q.h3s.conn.ld, a.q.h3s.conn.ld.steps.len() as int)
}

proof fn lemma_quiet_refl(a: SpecSlot)
    ensures
        quiet_on(a, a),
{
    lemma_calm_refl(a.q.h3s.conn.ld);
    lemma_calm_hushed(a.q.h3s.conn.ld, a.q.h3s.conn.ld);
    lemma_late_none(a.q.h3s.conn.ld, a.q.h3s.conn.ld.steps.len() as int, a.q.h3s.conn.now);
    lemma_unfired_none(a.q.h3s.conn.ld, a.q.h3s.conn.ld.steps.len() as int);
    lemma_unrenewed_none(a.q.h3s.conn.ld, a.q.h3s.conn.ld.steps.len() as int);
    lemma_mads_none(a.q.h3s.conn.ld, a.q.h3s.conn.ld.steps.len() as int, ack_tp_in(a.q.log).mad);
    lemma_marks_none(a.q.h3s.conn.ld, a.q.h3s.conn.ld.steps.len() as int);
    reveal(fired_right);
}

pub proof fn lemma_calm_hushed(e: LdRun, r: LdRun)
    requires
        calm(e, r),
    ensures
        r.grew(e),
        hushed(r, e.steps.len() as int),
{
    reveal(calm);
    reveal(hushed);
}

/// The shell's own calls.
proof fn lemma_call_quiet(a: SpecSlot, b: SpecSlot)
    requires
        shell_moved(a.q, b.q),
        b.q.h3s.conn.v_phase_spec() is Open,
        b.addrs == a.addrs,
    ensures
        quiet_on(a, b),
        crate::home_look::loses_none(b.q.h3s.conn.ld, a.q.h3s.conn.ld.steps.len() as int),
{
    let (p, q) = (a.q, b.q);
    reveal(crate::home_look::loses_none);
    lemma_call_rx(p, q);
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(p, q, out) {
        let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(p, q, out);
        lemma_went_cids(p, q, out, 0);
    } else if qs_retire_step(p, q) {
        lemma_went_retire(p, q, 0);
    } else if quictls::api::qs_count_step(p, q) {
        quictls::qsg::went::lemma_went_count(p, q, 0);
        reveal(quic::api_spec::ld_late::lossless);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>|
            #[trigger] respond_step(p, id, resp, fin, q, ev, r);
        lemma_went_respond(p, id, resp, fin, q, ev, r, 0);
    }
    lemma_calm_hushed(p.h3s.conn.ld, q.h3s.conn.ld);
}

/// ... and those of its stop.
proof fn lemma_part_quiet(a: SpecSlot, b: SpecSlot, end: bool, now: u64)
    requires
        part_step(a.q, end, now, b.q),
        b.q.h3s.conn.v_phase_spec() is Open,
        b.addrs == a.addrs,
        b.q.log == a.q.log && b.q.tls == a.q.tls,
    ensures
        quiet_on(a, b),
        crate::home_look::loses_none(b.q.h3s.conn.ld, a.q.h3s.conn.ld.steps.len() as int),
{
    let (p, q) = (a.q, b.q);
    reveal(crate::home_look::loses_none);
    if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(p, q, ev) {
        let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(p, q, ev);
        lemma_went_goaway(p, q, ev, now);
    } else {
        lemma_went_end(p, q, now);
    }
    lemma_calm_hushed(p.h3s.conn.ld, q.h3s.conn.ld);
}

/// A transmit's datagrams.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_quiet(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int, t: u64)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        ({
            let (a, b) = (old.slots[c].q, chain[i]);
            &&& lone(a, 0) ==> lone(b, 0)
            &&& b.log == a.log && b.tls == a.tls
            &&& b.h3s.conn.v_phase_spec() is Open ==> calm(a.h3s.conn.ld, b.h3s.conn.ld) && lost_right(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int, t)
                && unfired(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int) && !renewed(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int) && mads_by(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int, ack_tp_in(a.log).mad)
                && unmarked(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int)
        }),
    decreases i,
{
    let a = old.slots[c].q;
    if i == 0 {
        lemma_calm_refl(a.h3s.conn.ld);
        lemma_late_none(a.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int, t);
        lemma_unfired_none(a.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int);
        lemma_unrenewed_none(a.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int);
        lemma_mads_none(a.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int, ack_tp_in(a.log).mad);
        lemma_marks_none(a.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int);
    } else {
        let k = i - 1;
        lemma_chain_quiet(old, c, now, new, chain, paths, k, t);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k));
        lemma_went_transmit(chain[k], now, chain[i], Some(paths[k]), ev_data(new.hist[old.hist.len() + k]));
        lemma_transmit_rx(chain[k], now, chain[i], Some(paths[k]), ev_data(new.hist[old.hist.len() + k]));
        if chain[i].h3s.conn.v_phase_spec() is Open {
            lemma_calm_trans(a.h3s.conn.ld, chain[k].h3s.conn.ld, chain[i].h3s.conn.ld);
            lemma_calm_hushed(a.h3s.conn.ld, chain[k].h3s.conn.ld);
            lemma_calm_hushed(chain[k].h3s.conn.ld, chain[i].h3s.conn.ld);
            lemma_late_trans(a.h3s.conn.ld, chain[k].h3s.conn.ld, chain[i].h3s.conn.ld, t);
            lemma_unfired_trans(a.h3s.conn.ld, chain[k].h3s.conn.ld, chain[i].h3s.conn.ld);
            lemma_unrenewed_cat(chain[k].h3s.conn.ld, chain[i].h3s.conn.ld, a.h3s.conn.ld.steps.len() as int);
            lemma_mads_trans(a.h3s.conn.ld, chain[k].h3s.conn.ld, chain[i].h3s.conn.ld, ack_tp_in(a.log).mad);
            lemma_unmarked_last(chain[i].h3s.conn.ld, chain[k].h3s.conn.ld.steps.len() as int);
            lemma_marks_trans(a.h3s.conn.ld, chain[k].h3s.conn.ld, chain[i].h3s.conn.ld);
        }
    }
}

proof fn lemma_sent_quiet(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        quiet_on(old.slots[c], new.slots[c]),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let t = new.slots[c].q.h3s.conn.now;
    lemma_chain_quiet(old, c, now, new, chain, paths, k, t);
    if chain[k + 1] != chain[k] {
        lemma_went_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_transmit_rx(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_calm_trans(old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld);
        lemma_calm_hushed(old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld);
        lemma_calm_hushed(chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld);
        lemma_late_trans(old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld, t);
        lemma_unfired_trans(old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld);
        lemma_unrenewed_cat(chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int);
        lemma_mads_trans(old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld, ack_tp_in(old.slots[c].q.log).mad);
        lemma_marks_trans(old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld);
    } else {
        lemma_unmarked_last(chain[k].h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int);
    }
    reveal(fired_right);
    lemma_calm_hushed(old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
}

/// ... fire no PTO.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_unfired(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        unfired(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_quiet(old, c, now, new, chain, paths, k, now);
    if chain[k + 1] != chain[k] {
        lemma_went_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_calm_hushed(old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld);
        lemma_calm_hushed(chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld);
        lemma_unfired_trans(old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld);
        lemma_unrenewed_cat(chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int);
    }
}

/// A unit in which slot `c` hears: the datagram for it, or the one it kept.
#[verifier::opaque]
pub open spec fn hears(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    match u {
        Unit::Datagram { d, from, now, rnd } => route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new),
        Unit::Pump { .. } => pumped(old, u, new).0 == c,
        _ => false,
    }
}

/// A datagram that is none of the slot's own, or resets it.
#[verifier::spinoff_prover]
proof fn lemma_dgram_quiet(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        !(route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        quiet_on(old.slots[c], new.slots[c]),
        crate::home_look::loses_none(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
{
    reveal(crate::home_look::loses_none);
    lemma_quiet_refl(old.slots[c]);
    match shell_route(old, d, from) {
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_went_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_reset_rx(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_calm_hushed(old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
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

/// RFC 9002 §6, §7.6: of the units that bring a slot nothing, only the timer and a poll give a packet of it up.
#[verifier::opaque]
pub open spec fn gives_none(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    !(u is Transmit && u->Transmit_slot == c) ==> crate::home_look::loses_none(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int)
        || (u is Timer && exists|ev: Seq<AppEvent>| #[trigger] timeout_step(old.slots[c].q, u->Timer_now, u->Timer_rnd.conn, new.slots[c].q, ev))
}

/// Every other unit is quiet.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_quiet(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        !hears(old, u, new, c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        quiet_on(old.slots[c], new.slots[c]),
        gives_none(old, u, new, c),
{
    reveal(gives_none);
    reveal(crate::home_look::loses_none);
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    lemma_quiet_refl(old.slots[c]);
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_quiet(old, d, from, now, rnd, new, c),
        Unit::Told { c: e, d, from, now } => if e == c {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            lemma_went_reset(a, tail, now, b, ev);
            lemma_reset_rx(a, tail, now, b, ev);
            lemma_calm_hushed(a.h3s.conn.ld, b.h3s.conn.ld);
        } else {
            assert(new.slots[c] == old.slots[c]);
        },
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
            if e == c {
                lemma_went_timeout(a, now, rnd.conn, b, ev);
                lemma_timeout_rx(a, now, rnd.conn, b, ev);
                lemma_calm_hushed(a.h3s.conn.ld, b.h3s.conn.ld);
            } else {
                assert(new.slots[c] == old.slots[c]);
            }
        },
        Unit::Pump { .. } => {
            lemma_pumped_is(old, u, new);
            assert(new.slots[c] == old.slots[c]);
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            if slot == c {
                lemma_sent_quiet(old, c, now, new);
            } else {
                assert(new.slots[c] == old.slots[c]);
            }
        },
        Unit::Slot { c: e } => if e == c {
            lemma_call_quiet(old.slots[c], new.slots[c]);
        } else {
            assert(new.slots[c] == old.slots[c]);
        },
        Unit::Part { c: e, end, now } => if e == c {
            assert(b.log == a.log && b.tls == a.tls) by {
                lemma_part_log(a, end, now, b);
            }
            lemma_part_quiet(old.slots[c], new.slots[c], end, now);
        } else {
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {},
    }
}

proof fn lemma_part_log(a: SpecQuicServer, end: bool, now: u64, b: SpecQuicServer)
    requires
        part_step(a, end, now, b),
    ensures
        b.log == a.log && b.tls == a.tls,
{
    if !end && a.h3s.started {
        let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev);
    }
}

/// The pump of a unit.
pub proof fn lemma_pumped_is(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
        u is Pump,
    ensures
        ({
            let (c, ev, prog) = pumped(old, u, new);
            &&& old.slots.contains_key(c) && new.slots.contains_key(c)
            &&& pump_step(old.slots[c].q, u->Pump_now, u->Pump_rnd, new.slots[c].q, ev, prog)
            &&& units_frame(old, new, Some(c))
            &&& new.slots[c].addrs == old.slots[c].addrs
        }),
{
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    let (c0, ev0, prog0) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
            old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c)) && new.hist == old.hist && new.slots[c].addrs == old.slots[c].addrs;
    let x0 = (c0, ev0, prog0);
    assert(pump_step(old.slots[x0.0].q, now, rnd, new.slots[x0.0].q, x0.1, x0.2));
    let (c, ev, prog) = pumped(old, u, new);
    if c != c0 {
        assert(new.slots[c] == old.slots[c]);
    }
}

/// From the client's one address, a datagram is on the one path.
pub proof fn lemma_dgram_heard(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        delivered(old, c, d, from, now, rnd, new),
        one_addr(old.slots[c].addrs, 0, from),
        lone(old.slots[c].q, 0),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.rs is Some,
    ensures
        heard_on(old.slots[c].q, new.slots[c].q, now),
        lone(new.slots[c].q, 0),
        one_addr(new.slots[c].addrs, 0, from),
        rx_stepped(old.slots[c].q, new.slots[c].q, Some(d), rnd.tls),
{
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    assert(path == 0) by {
        assert(old.slots[c].addrs.contains_key(0));
    }
    lemma_went_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_receive_rx(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
}

// =====================================================================================================================
// What a unit is to a life
// =====================================================================================================================

/// The acts of `v` are `w`'s, and so is who does them.
pub open spec fn acts_as(w: World, v: World) -> bool {
    &&& w.who == v.who && w.owner == v.owner && w.ls.len() == v.ls.len()
    &&& forall|j: int| 0 <= j < v.ls.len() ==> (#[trigger] w.ls[j]).acts == v.ls[j].acts && w.ls[j].tp == v.ls[j].tp
}

/// What the run says of the lives at a view, for this file.
pub open spec fn seen_at(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    &&& s.cfg == cfg
    &&& judged_at(h, s, w, fs)
    &&& wholes(w.ls, fs)
    &&& heard_ok(s, w)
    &&& crate::numbers::lives_rise(w.ls)
    &&& crate::home_rtt::at_home(h, w, fs)
}

/// What TLS was told by the slot's log, the life's whole acts were told, wherever the client went.
#[verifier::spinoff_prover]
pub proof fn lemma_told_log(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        l.tp == w.ls[w.who[c]].tp,
    ensures
        tls(h, cfg, l, fs[w.who[c]]) == tls_fold(cfg.chains, l.tp, s.slots[c].q.log),
        s.slots[c].q.tls.cfg == cfg.chains && s.slots[c].q.tls.tp == l.tp,
{
    hide(tls::server::spec_on_crypto);
    let j = w.who[c];
    let (a, m, q) = (fs[j], w.ls[j], s.slots[c].q);
    assert(strip(a) == strip(m.acts) && starts(a)) by {
        reveal(wholes);
    }
    assert(starts(m.acts)) by {
        assert(ticks_ok(s.hist, m));
    }
    lemma_blind(h, a);
    lemma_blind(h, m.acts);
    crate::numbers::lemma_numbers_rise(h, m);
    assert(slot_told(s.hist, s.cfg, m, q)) by {
        reveal(heard_ok);
    }
    assert(m.acts.is_prefix_of(m.acts)) by {
        assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    }
    lemma_told_idle(s.hist, h, cfg.chains, m, m, q.log);
    crate::ran::lemma_tls_told(h, cfg, m, q.log);
    lemma_blind_tls(h, cfg, l, m, a);
    lemma_blind_tls(h, cfg, m, m, m.acts);
}

/// What the acts before a unit say: `a` the whole ones of the life of slot `c`.
pub proof fn lemma_before_unit(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        crate::home_rtt::stayed(h, w, w.who[c], x),
        l.tp == w.ls[w.who[c]].tp,
    ensures
        ({
            let a = fs[w.who[c]];
            &&& homebody(h, a, x)
            &&& apart_all(pkts(h, a))
            &&& tls(h, cfg, l, a) == tls_fold(cfg.chains, l.tp, s.slots[c].q.log)
            &&& s.slots[c].q.tls.cfg == cfg.chains && s.slots[c].q.tls.tp == l.tp
        }),
{
    hide(tls::server::spec_on_crypto);
    let j = w.who[c];
    let (a, m) = (fs[j], w.ls[j]);
    lemma_told_log(h, cfg, l, s, w, fs, c);
    assert(strip(a) == strip(m.acts) && starts(a)) by {
        reveal(wholes);
    }
    assert(homebody(h, a, x)) by {
        reveal(wholes);
        reveal(crate::home_rtt::at_home);
    }
    assert(starts(m.acts)) by {
        assert(ticks_ok(s.hist, m));
    }
    lemma_blind(h, a);
    lemma_blind(h, m.acts);
    crate::numbers::lemma_numbers_rise(h, m);
}

/// `lemma_before_unit`'s TLS part: whatever addresses the client used.
pub proof fn lemma_before_unit_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        l.tp == w.ls[w.who[c]].tp,
    ensures
        ({
            let a = fs[w.who[c]];
            &&& tls(h, cfg, l, a) == tls_fold(cfg.chains, l.tp, s.slots[c].q.log)
            &&& s.slots[c].q.tls.cfg == cfg.chains && s.slots[c].q.tls.tp == l.tp
        }),
{
    hide(tls::server::spec_on_crypto);
    let j = w.who[c];
    let (a, m, q) = (fs[j], w.ls[j], s.slots[c].q);
    assert(strip(a) == strip(m.acts) && starts(a)) by {
        reveal(wholes);
    }
    assert(starts(m.acts)) by {
        assert(ticks_ok(s.hist, m));
    }
    lemma_blind(h, a);
    lemma_blind(h, m.acts);
    crate::numbers::lemma_numbers_rise(h, m);
    assert(slot_told(s.hist, s.cfg, m, q)) by {
        reveal(heard_ok);
    }
    assert(m.acts.is_prefix_of(m.acts)) by {
        assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    }
    lemma_told_idle(s.hist, h, cfg.chains, m, m, q.log);
    crate::ran::lemma_tls_told(h, cfg, m, q.log);
    lemma_blind_tls(h, cfg, l, m, a);
    lemma_blind_tls(h, cfg, m, m, m.acts);
}

/// Of acts at home, the later ones are.
pub proof fn lemma_home_skip(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr)
    requires
        homebody(h, a, x),
        0 <= n <= a.len(),
    ensures
        homebody(h, a.skip(n), x),
        homebody(h, a.take(n), x),
{
    reveal(homebody);
    assert forall|i: int| 0 <= i < a.skip(n).len() implies home_act(h, #[trigger] a.skip(n)[i], x) by {
        assert(a.skip(n)[i] == a[n + i]);
    }
}

/// What HTTP/3 read and answered, after what a unit did to the life `j`: `n` acts were its before.
pub proof fn lemma_more_said(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, n: int) -> (ss: Seq<Act>)
    requires
        acts_as(w2, acts_next(old, u, new, w)),
        0 <= j < w2.ls.len(),
        0 <= n <= moved_next(old, u, new, w).ls[j].acts.len(),
    ensures
        w2.ls[j].tp == moved_next(old, u, new, w).ls[j].tp,
        w2.ls[j].acts.skip(n) == moved_next(old, u, new, w).ls[j].acts.skip(n) + ss,
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
        u is Transmit || u is Observe ==> ss.len() == 0,
{
    lemma_moved(old, u, new, w);
    let (m, v) = (moved_next(old, u, new, w).ls[j], acts_next(old, u, new, w).ls[j]);
    assert(said_on(m, v) && w2.ls[j].acts == v.acts && w2.ls[j].tp == v.tp);
    let ss = v.acts.skip(m.acts.len() as int);
    assert(v.acts.skip(n) =~= m.acts.skip(n) + ss);
    assert forall|i: int| 0 <= i < ss.len() implies is_said(#[trigger] ss[i]) by {
        assert(is_said(v.acts[m.acts.len() + i]));
    }
    ss
}

/// What a unit in which it heard did to the life of a slot that was there.
#[verifier::spinoff_prover]
pub proof fn lemma_more_heard(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId) -> (ss: Seq<Act>)
    requires
        world_ok(old, w),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        acts_as(w2, acts_next(old, u, new, w)),
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        hears(old, u, new, c),
    ensures
        w2.ls[w.who[c]].tp == w.ls[w.who[c]].tp,
        ({
            let j = w.who[c];
            let at = if u is Datagram { old.hist.len() as int } else { stash_ix(old.hist, w.owner, j, old.slots[c]) };
            w2.ls[j].acts.skip(w.ls[j].acts.len() as int) == heard_more(w.ls[j], old.slots[c].q.log, new.slots[c].q.log, at, draw_ix(old.hist)) + ss
        }),
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
{
    hide(delivered);
    reveal(moved_next);
    reveal(hears);
    let j = w.who[c];
    let v = moved_next(old, u, new, w);
    let (a, b) = (w.ls[j], v.ls[j]);
    assert(v.ls.len() == w2.ls.len()) by {
        lemma_moved(old, u, new, w);
    }
    assert forall|ys: Seq<Act>| b == #[trigger] more(a, ys) implies b.acts.skip(a.acts.len() as int) == ys by {
        assert((a.acts + ys).skip(a.acts.len() as int) =~= ys);
    }
    assert(b == a ==> b.acts.skip(a.acts.len() as int).len() == 0);
    if u is Pump {
        lemma_pumped_is(old, u, new);
    }
    if u is Transmit {
        assert(sent_ok(old, u->Transmit_slot, u->Transmit_now, new));
    }
    match u {
        Unit::Slot { c: e } if !new.slots.contains_key(e) => {
            assert(w.who.contains_key(e)) by {
                assert(old.slots.dom().contains(e));
                assert(w.who.dom().contains(e));
            }
            assert(w.who[e] != j);
        },
        _ => {},
    }
    lemma_more_said(old, u, new, w, w2, j, a.acts.len() as int)
}

/// ... and one in which it did not.
#[verifier::spinoff_prover]
pub proof fn lemma_more_quiet(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        world_ok(old, w),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        acts_as(w2, acts_next(old, u, new, w)),
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !hears(old, u, new, c),
    ensures
        ({
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            if u is Observe && u->e is Clock {
                xs == seq![Act::Tick { at: old.hist.len() as int }]
            } else {
                forall|v: int| 0 <= v < xs.len() ==> sent_or_said(#[trigger] xs[v])
            }
        }),
{
    hide(delivered);
    reveal(moved_next);
    reveal(hears);
    let j = w.who[c];
    let v = moved_next(old, u, new, w);
    let (a, b) = (w.ls[j], v.ls[j]);
    assert(v.ls.len() == w2.ls.len()) by {
        lemma_moved(old, u, new, w);
    }
    assert forall|ys: Seq<Act>| b == #[trigger] more(a, ys) implies b.acts.skip(a.acts.len() as int) == ys by {
        assert((a.acts + ys).skip(a.acts.len() as int) =~= ys);
    }
    assert(b == a ==> b.acts.skip(a.acts.len() as int).len() == 0);
    if u is Pump {
        lemma_pumped_is(old, u, new);
    }
    if u is Transmit {
        assert(sent_ok(old, u->Transmit_slot, u->Transmit_now, new));
    }
    match u {
        Unit::Slot { c: e } if !new.slots.contains_key(e) => {
            assert(w.who.contains_key(e)) by {
                assert(old.slots.dom().contains(e));
                assert(w.who.dom().contains(e));
            }
            assert(w.who[e] != j);
        },
        _ => {},
    }
    let ss = lemma_more_said(old, u, new, w, w2, j, a.acts.len() as int);
    let (xs, ys) = (w2.ls[j].acts.skip(a.acts.len() as int), b.acts.skip(a.acts.len() as int));
    assert(xs == ys + ss);
    if u is Observe {
        assert(xs =~= ys);
    } else {
        assert forall|v: int| 0 <= v < xs.len() implies sent_or_said(#[trigger] xs[v]) by {
            if v < ys.len() {
                assert(xs[v] == ys[v]);
            } else {
                assert(is_said(ss[v - ys.len()]));
            }
        }
    }
}

} // verus!
