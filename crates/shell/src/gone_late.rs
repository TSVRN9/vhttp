//! A close of choice that is first sent after the connection ended (the amplification limit of §8.1 held it back): the closing period restarts at
//! the `transmit` that sends it (`lifecycle::restart_at`), so the connection is kept three PTOs from then (RFC 9000 §10.2, "at least").
//! docs/rca/2026-12-29-late-held-close-deadline.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::dropped::slot_sound;
use crate::exact::led_of;
use crate::blind_gone::*;
use crate::gone_closed::{lemma_before, lemma_by_waited, lemma_end_first, lemma_over as lemma_over_gone, lemma_same_kept};
use crate::gone_kept::{last_word, lemma_born_shut, lemma_ender, lemma_ender_like, lemma_ender_read, lemma_ender_who, lemma_ender_whole, lemma_mute_first, said_like, slight, unit_ended};
use crate::gone_lift::{lemma_drop_side, lemma_why_blind, lemma_why_till};
use crate::idled::{idled_at, lemma_idled};
use crate::wrote::lemma_led_heard;
use crate::exact::draw_ix;
use quictls::api_spec::qs_acts::*;
use crate::gone_tied::lemma_turn_step;
use crate::gone_told::*;
use crate::strip::*;
use crate::woven::*;
use crate::gone::*;
use crate::heard::*;
use crate::heard_step::{heard_ok, slot_told};
use crate::home_run::home_slot;
use crate::home::*;
use crate::home_unit::*;
use crate::slept::*;
use crate::outs::*;
use crate::gone_waited::*;
use crate::gone_kept::{ends_unit, lemma_ends_unit, lemma_kept_on, lemma_more_else, since_to};
use crate::home_rtt::*;
use crate::lives::World;
use crate::lives::*;
use crate::master::*;
use crate::theorem::*;
use crate::units_g::qsg_needs::{lemma_qsg_part, lemma_qsg_paths};
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
use quictls::api_spec::qs_view::stash_on_path;
#[cfg(verus_keep_ghost)]
use tls::server::spec_on_crypto;
#[cfg(verus_keep_ghost)]
use tls::flight::SpecTlsEvent;
use quictls::api_spec::qs_tls::answers;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_close_spec, lemma_unfold_v_peer_mad_spec, lemma_unfold_v_pto_spec};
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p9c::close_frame_spec;
use quic::conn::{conn_ld_ok, peer_tp_stands};
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::{by_choice, phase_le, spec_sat3, spec_sat_add, Phase};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::cids::lemma_call_tp_stands;
use quictls::closing::lemma_close_dgram;
use quictls::qsg::cuts::{lemma_call_unsampled, lemma_unsampled_refl, lemma_unsampled_trans, unsampled};
use quictls::qsg::sends::{lemma_sent_accept, lemma_sent_transmit};
use quictls::qsg::unheard::{lemma_undisturbed_refl, lemma_undisturbed_trans, lemma_undisturbed_transmit, undisturbed};
use quictls::shut::{call_at, close_logged, closes_it, conn_shut, lemma_open_sends_no_close, lemma_sent_close_framed, lemma_sent_has_close, lemma_sent_restarts, lemma_shut, still_call};

verus! {

/// A connection not yet past closing, whose first close, if one is sent, was sent at `now` or later: then the period of a close of choice ends
/// three PTOs after `now`, at least.
pub open spec fn sent_late(c: SpecConn, now: u64) -> bool {
    &&& close_logged(c)
    &&& c.v_phase_spec() is Open || c.v_phase_spec() is Closing
    &&& closed_sent(c) ==> c.v_closes() > 0
    &&& c.v_closes() > 0 ==> c.v_phase_spec() is Closing && (c.lc.lc.choice_spec() ==> (c.lc.lc.deadline_spec() matches Some(x)
        && x >= spec_sat_add(now, spec_sat3(c.v_pto_spec()))))
}

/// One `transmit` that does not leave closing behind keeps it so.
#[verifier::spinoff_prover]
proof fn lemma_step_late(p: SpecQuicServer, now: u64, q: SpecQuicServer, to: Option<PathId>, b: Seq<u8>)
    requires
        transmit_step(p, now, q, to, b),
        sent_late(p.h3s.conn, now),
        q.h3s.conn.v_phase_spec() is Open || q.h3s.conn.v_phase_spec() is Closing,
    ensures
        sent_late(q.h3s.conn, now),
{
    let (a, c) = (p.h3s.conn, q.h3s.conn);
    assert(call_at(p, q, now));
    lemma_shut(p, q, now);
    reveal(conn_shut);
    assert(close_logged(c));
    if c.v_phase_spec() is Open {
        lemma_open_sends_no_close(p, now, q, to, b);
        if closed_sent(c) {
            let n = choose|n: int| 0 <= n < c.v_out_log().len() && closes_it(#[trigger] c.v_out_log()[n]);
            if c.v_out_log() != a.v_out_log() {
                assert(n != c.v_out_log().len() - 1);
                assert(a.v_out_log()[n] == c.v_out_log()[n]);
            }
            assert(closed_sent(a));
        }
    } else if closed_sent(c) && !closed_sent(a) {
        lemma_sent_restarts(p, now, q, to, b);
    }
}

// =====================================================================================================================
// Such a history
// =====================================================================================================================

/// A close of ours that no RFC makes us send (`lifecycle::by_choice`), first sent by act `n` of `a` after the connection ended: the last thing it
/// did while open was to send, at act `v`; nothing was heard after that, and nothing had ended the connection before. The client's max_ack_delay
/// was not the default, and no other ground of a drop is there.
pub open spec fn late_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: int, n: int) -> bool {
    &&& 0 <= v < n < a.len() && a[v] is Sent && live_act(a[v]) && !works_on(a, v + 1)
    &&& forall|t: int| v < t < a.len() ==> !heard_act(#[trigger] a[t])
    &&& a[n] is Sent && closed_by_us(h, a.take(n)) is None
    &&& closed_by_us(h, a.take(n + 1)) matches Some(x) && by_choice(x.0, x.1)
    &&& forall|i: int| 0 <= i <= n ==> !ending(h, cfg, l, #[trigger] a.take(i + 0))
    // not the default: then the connection went by the client's own, which a closing connection keeps
    &&& their_mad(tls(h, cfg, l, a.take(v)).1) != 25_000
    &&& !asked_ever(h, a) && forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
}

/// `a` is such a history.
pub open spec fn closed_late(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|v: int, n: int| #[trigger] late_at(h, cfg, l, a, v, n)
}

// =====================================================================================================================
// A connection that had ended
// =====================================================================================================================

/// One call: no phase goes back, and a closing connection takes no round-trip sample and keeps the client's parameters.
#[verifier::spinoff_prover]
proof fn lemma_call_went(p: SpecQuicServer, q: SpecQuicServer, now: u64)
    requires
        call_at(p, q, now),
    ensures
        went(p.h3s.conn, q.h3s.conn),
{
    lemma_shut(p, q, now);
    reveal(conn_shut);
    reveal(went_on_closing);
    lemma_call_tp_stands(p, q, now);
    if p.h3s.conn.v_phase_spec() is Closing {
        lemma_call_unsampled(p, q, now);
    }
}

/// From `a` to `b` no phase went back, and if `a` was closing what its probe timeout is made of stands.
pub open spec fn went(a: SpecConn, b: SpecConn) -> bool {
    &&& phase_le(a.v_phase_spec(), b.v_phase_spec())
    &&& a.v_phase_spec() is Closing && b.v_phase_spec() is Closing ==> went_on_closing(a, b)
}

#[verifier::opaque]
pub open spec fn went_on_closing(a: SpecConn, b: SpecConn) -> bool {
    unsampled(a.ld, b.ld) && peer_tp_stands(a, b)
}

/// The steps of a `transmit` unit from the `i`th on.
proof fn lemma_chain_went(chain: Seq<SpecQuicServer>, now: u64, i: int, t: int)
    requires
        0 <= i <= t < chain.len(),
        forall|v: int| 0 <= v < chain.len() - 1 ==> #[trigger] chain[v + 1] == chain[v] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[v], now, chain[v + 1], to, b),
    ensures
        went(chain[i].h3s.conn, chain[t].h3s.conn),
    decreases t - i,
{
    if i < t {
        lemma_chain_went(chain, now, i, t - 1);
        let (p, q) = (chain[t - 1], chain[t]);
        assert(chain[t - 1 + 1] == q);
        if q != p {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            assert(call_at(p, q, now));
            lemma_call_went(p, q, now);
            lemma_went_trans(chain[i].h3s.conn, p.h3s.conn, q.h3s.conn);
        }
    } else {
        lemma_went_refl(chain[i].h3s.conn);
    }
}

proof fn lemma_went_refl(a: SpecConn)
    ensures
        went(a, a),
{
    reveal(went_on_closing);
    lemma_unsampled_refl(a.ld);
}

proof fn lemma_went_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        went(a, b),
        went(b, c),
    ensures
        went(a, c),
{
    if a.v_phase_spec() is Closing && c.v_phase_spec() is Closing {
        reveal(went_on_closing);
        assert(b.v_phase_spec() is Closing);
        lemma_unsampled_trans(a.ld, b.ld, c.ld);
    }
}

/// The end of the period that the state `s` sent in unit `k` starts.
pub open spec fn late_end(run: Seq<SpecServer>, k: int, s: SpecQuicServer) -> int {
    run[k].last_now + 3 * s.h3s.conn.v_pto_spec()
}

/// The send unit's chain, from the step that first sent the close: the period of `d` is kept.
proof fn lemma_chain_kept(h: Seq<Ev>, x: Else, now: u64, chain: Seq<SpecQuicServer>, i: int, t: int)
    requires
        0 <= t <= i < chain.len(),
        state_told(h, now, x, chain[t].h3s.conn),
        forall|v: int| 0 <= v < chain.len() - 1 ==> #[trigger] chain[v + 1] == chain[v] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[v], now, chain[v + 1], to, b),
    ensures
        state_told(h, now, x, chain[i].h3s.conn),
    decreases i,
{
    if t < i {
        lemma_chain_kept(h, x, now, chain, i - 1, t);
        let (p, q) = (chain[i - 1], chain[i]);
        assert(chain[i - 1 + 1] == q);
        if q != p {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            lemma_state_send(h, x, p, now, q, to, b);
        }
    }
}

/// Any unit, of a slot there before and after.
#[verifier::spinoff_prover]
proof fn lemma_unit_went(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        went(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_went_refl(p.h3s.conn);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_datagram_went(old, d, from, now, rnd, new, c),
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
                timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                assert(call_at(p, q, now));
                lemma_call_went(p, q, now);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
                pump_step(old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                assert(call_at(p, q, now));
                lemma_call_went(p, q, now);
            }
        },
        Unit::Transmit { slot, now } => {
            if slot == c {
                let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
                    sends_chain(old, slot, now, new, chain, paths);
                lemma_unit_chain(old, c, now, new, chain, paths);
                lemma_chain_went(chain, now, 0, chain.len() - 1);
            }
        },
        Unit::Slot { c: e } => {
            if e == c {
                assert(shell_moved(p, q) ==> quictls::api::qs_end_step(p, q, old.last_now) || still_call(p, q));
                assert(call_at(p, q, old.last_now));
                lemma_call_went(p, q, old.last_now);
            }
        },
        Unit::Part { c: e, end, now } => {
            if e == c {
                assert(part_step(p, end, now, q));
                assert(quictls::api::qs_end_step(p, q, now) || still_call(p, q));
                assert(call_at(p, q, now));
                lemma_call_went(p, q, now);
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_datagram_went(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        went(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_went_refl(p.h3s.conn);
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) => {
            if e == c && delivered(old, c, d, from, now, rnd, new) {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
                assert(call_at(p, q, now));
                lemma_call_went(p, q, now);
            }
        },
        SpecRoute::Reset(e) => {
            if e == c {
                let t = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
                assert(call_at(p, q, now));
                lemma_call_went(p, q, now);
            }
        },
        SpecRoute::NewInitial => {
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {},
    }
}

/// The chain of a `transmit` unit: each step is a `transmit_step`, or nothing.
proof fn lemma_unit_chain(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.len() <= new.hist.len(),
    ensures
        chain.len() > 0,
        chain[0].h3s.conn == old.slots[c].q.h3s.conn,
        chain.last().h3s.conn == new.slots[c].q.h3s.conn,
        chain[0] == old.slots[c].q,
        forall|t: int| 0 <= t < chain.len() - 1 ==> #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[t], now, chain[t + 1], to, b),
{
    assert forall|t: int| 0 <= t < chain.len() - 1 implies #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
        transmit_step(chain[t], now, chain[t + 1], to, b) by {
        let n = new.hist.len() - old.hist.len();
        if t < n {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, t));
            let e = new.hist[old.hist.len() + t];
            assert(transmit_step(chain[t], now, chain[t + 1], Some(paths[t]), e->Sent_bytes));
        }
    }
}

/// No unit takes a connection's phase back: so over several.
proof fn lemma_units_went(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId)
    requires
        explained(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
    ensures
        went(run[m].slots[c].q.h3s.conn, run[k].slots[c].q.h3s.conn),
    decreases k,
{
    if m < k {
        let t = k - 1;
        assert(t + 1 == k);
        lemma_stays_less(run, c, m, t);
        lemma_units_went(h, cfg, run, units, m, t, c);
        lemma_went_step(h, cfg, run, units, m, t, c);
    } else {
        lemma_went_refl(run[m].slots[c].q.h3s.conn);
    }
}

proof fn lemma_stays_less(run: Seq<SpecServer>, c: ConnId, m: int, t: int)
    requires
        stays(run, c, m, t + 1),
        m <= t,
    ensures
        stays(run, c, m, t),
        run[t].slots.contains_key(c),
        run[t + 1].slots.contains_key(c),
{
}

#[verifier::spinoff_prover]
proof fn lemma_went_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, t: int, c: ConnId)
    requires
        explained(h, cfg, run, units),
        0 <= t < units.len(),
        run[t].slots.contains_key(c),
        run[t + 1].slots.contains_key(c),
        went(run[m].slots[c].q.h3s.conn, run[t].slots[c].q.h3s.conn),
    ensures
        went(run[m].slots[c].q.h3s.conn, run[t + 1].slots[c].q.h3s.conn),
{
    hide(unit_ok);
    hide(unit_turn);
    hide(went);
    lemma_unit_at(h, cfg, run, units, t);
    lemma_unit_went(run[t], units[t], run[t + 1], c);
    lemma_went_trans(run[m].slots[c].q.h3s.conn, run[t].slots[c].q.h3s.conn, run[t + 1].slots[c].q.h3s.conn);
}

// =====================================================================================================================
// The unit that sends the first close
// =====================================================================================================================

/// The run explains `h`.
#[verifier::opaque]
pub open spec fn explained(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)
}

/// The unit between two views of such a run.
#[verifier::spinoff_prover]
proof fn lemma_unit_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, t: int)
    requires
        explained(h, cfg, run, units),
        0 <= t < units.len(),
    ensures
        unit_ok(run[t], units[t], run[t + 1]),
        unit_turn(run[t], units[t]),
        run[t].hist.is_prefix_of(run[t + 1].hist),
{
    hide(server_ok_run);
    hide(unit_ok);
    hide(unit_turn);
    reveal(explained);
    lemma_unit_of(h, cfg, run, units, t);
}

/// A connection that has sent something was there before the unit.
#[verifier::spinoff_prover]
proof fn lemma_sent_there(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_out_log().len() > 0,
    ensures
        old.slots.contains_key(c),
{
    hide(unit_ok);
    hide(unit_turn);
    if !old.slots.contains_key(c) {
        lemma_born_unsent(old, u, new, c);
    }
}

/// One view back: slot `c` was there if its connection had sent anything by the next.
#[verifier::spinoff_prover]
proof fn lemma_sent_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, t: int, c: ConnId)
    requires
        explained(h, cfg, run, units),
        0 <= t < units.len(),
        run[t + 1].slots.contains_key(c),
        run[t + 1].slots[c].q.h3s.conn.v_out_log().len() > 0,
    ensures
        run[t].slots.contains_key(c),
{
    hide(unit_ok);
    hide(unit_turn);
    let (old, u, new) = (run[t], units[t], run[t + 1]);
    lemma_unit_at(h, cfg, run, units, t);
    assert(unit_ok(old, u, new));
    assert(unit_turn(old, u));
    lemma_sent_there(old, u, new, c);
}

/// The unit of slot `c`, before view `k1`, that logged datagram `n` of its connection.
proof fn lemma_dgram_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k1: int, c: ConnId, n: int) -> (k: int)
    requires
        explained(h, cfg, run, units),
        0 <= k1 <= units.len(),
        run[k1].slots.contains_key(c),
        0 <= n < run[k1].slots[c].q.h3s.conn.v_out_log().len(),
    ensures
        0 <= k < k1,
        stays(run, c, k, k1),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_out_log().len() <= n < run[k + 1].slots[c].q.h3s.conn.v_out_log().len(),
    decreases k1,
{
    if k1 == 0 {
        lemma_none_explained(h, cfg, run, units, c);
    }
    let t = k1 - 1;
    assert(t + 1 == k1);
    lemma_sent_back(h, cfg, run, units, t, c);
    if n < run[t].slots[c].q.h3s.conn.v_out_log().len() {
        let k = lemma_dgram_unit(h, cfg, run, units, t, c, n);
        lemma_stays_more(run, c, k, t);
        k
    } else {
        lemma_stays_more(run, c, t, t);
        t
    }
}

proof fn lemma_stays_more(run: Seq<SpecServer>, c: ConnId, k: int, t: int)
    requires
        stays(run, c, k, t) || (k == t && run[t].slots.contains_key(c)),
        run[t + 1].slots.contains_key(c),
    ensures
        stays(run, c, k, t + 1),
{
    assert forall|v: int| k <= v <= t + 1 implies (#[trigger] run[v]).slots.contains_key(c) by {
        if v <= t {
        } else {
            assert(v == t + 1);
        }
    }
}

proof fn lemma_none_explained(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId)
    requires
        explained(h, cfg, run, units),
    ensures
        !run[0].slots.contains_key(c),
{
    reveal(explained);
    lemma_none_at_first(h, cfg, run, units, c);
}

/// No slot is there before the first unit.
proof fn lemma_none_at_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        !run[0].slots.contains_key(c),
{
    reveal(server_ok_run);
    assert(run[0].slots =~= Map::empty());
}

/// A slot that the unit made has sent nothing.
proof fn lemma_born_unsent(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        !old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        new.slots[c].q.h3s.conn.v_out_log().len() == 0,
{
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    lemma_sent_accept(d, 0, now, r, tp, new.slots[c].q, ev);
}

/// The step of a `transmit` unit's chain that logged datagram `n`.
proof fn lemma_chain_at(chain: Seq<SpecQuicServer>, now: u64, i: int, n: int) -> (t: int)
    requires
        0 <= i < chain.len(),
        chain[0].h3s.conn.v_out_log().len() <= n < chain[i].h3s.conn.v_out_log().len(),
        forall|v: int| 0 <= v < chain.len() - 1 ==> #[trigger] chain[v + 1] == chain[v] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[v], now, chain[v + 1], to, b),
    ensures
        0 <= t < i,
        chain[t].h3s.conn.v_out_log().len() == n,
        chain[t + 1].h3s.conn.v_out_log().len() == n + 1,
    decreases i,
{
    let (p, q) = (chain[i - 1], chain[i]);
    assert(chain[i - 1 + 1] == q);
    if q != p {
        let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
        lemma_sent_transmit(p, now, q, to, b);
    }
    if n < p.h3s.conn.v_out_log().len() {
        lemma_chain_at(chain, now, i - 1, n)
    } else {
        i - 1
    }
}

/// Over a `transmit` unit's chain a connection keeps its paths, its loss recovery hears nothing, and what it sent stays.
#[verifier::spinoff_prover]
proof fn lemma_chain_kept_all(chain: Seq<SpecQuicServer>, now: u64, i: int, t: int)
    requires
        0 <= i <= t < chain.len(),
        forall|v: int| 0 <= v < chain.len() - 1 ==> #[trigger] chain[v + 1] == chain[v] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[v], now, chain[v + 1], to, b),
    ensures
        undisturbed(chain[i].h3s.conn, chain[t].h3s.conn),
        paths_held(chain[i].h3s.conn, chain[t].h3s.conn),
        chain[i].h3s.conn.v_out_log().is_prefix_of(chain[t].h3s.conn.v_out_log()),
        conn_ld_ok(chain[i].h3s.conn) ==> conn_ld_ok(chain[t].h3s.conn),
    decreases t - i,
{
    if i < t {
        lemma_chain_kept_all(chain, now, i, t - 1);
        let (p, q) = (chain[t - 1], chain[t]);
        assert(chain[t - 1 + 1] == q);
        if q != p {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            lemma_sent_transmit(p, now, q, to, b);
            lemma_undisturbed_transmit(p, now, q, to, b);
            lemma_undisturbed_trans(chain[i].h3s.conn, p.h3s.conn, q.h3s.conn);
            lemma_qsg_paths(p, q, if to is Some { to->Some_0 } else { 0 });
            lemma_held_same(p, q);
        }
    } else {
        lemma_undisturbed_refl(chain[i].h3s.conn);
    }
}

pub open spec fn says_close(z: Fr, app: bool, code: u64) -> bool {
    z.f matches SpecFrame::ConnectionClose { app: x, error_code: y, .. } && x == app && y == code
}

/// The last CONNECTION_CLOSE of a datagram is one of its frames.
proof fn lemma_close_among(ps: Seq<SpecOutPacket>, app: bool, code: u64) -> (r: (int, int))
    requires
        last_close(frames_of(0, arbitrary(), ps)) == Some((app, code)),
    ensures
        0 <= r.0 < ps.len() && 0 <= r.1 < ps[r.0].frames.len(),
        ps[r.0].frames[r.1] matches SpecFrame::ConnectionClose { app: x, error_code: y, .. } && x == app && y == code,
    decreases ps.len(),
{
    let fs = frames_of(0, arbitrary(), ps);
    let q = ps.drop_last();
    let z = frs(ps.last().kind, ps.last().pn, 0, arbitrary(), ps.last().frames);
    assert(fs == frames_of(0, arbitrary(), q) + z);
    lemma_close_in_cat(frames_of(0, arbitrary(), q), z, app, code);
    if exists|i: int| 0 <= i < z.len() && says_close(#[trigger] z[i], app, code) {
        let i = choose|i: int| 0 <= i < z.len() && says_close(#[trigger] z[i], app, code);
        (ps.len() - 1, i)
    } else {
        let r = lemma_close_among(q, app, code);
        assert(ps[r.0] == q[r.0]);
        r
    }
}

proof fn lemma_close_in_cat(a: Seq<Fr>, z: Seq<Fr>, app: bool, code: u64)
    requires
        last_close(a + z) == Some((app, code)),
    ensures
        (exists|i: int| 0 <= i < z.len() && says_close(#[trigger] z[i], app, code))
            || last_close(a) == Some((app, code)),
    decreases z.len(),
{
    if z.len() == 0 {
        assert(a + z =~= a);
    } else {
        let w = z.drop_last();
        assert((a + z).drop_last() =~= a + w);
        assert((a + z).last() == z[z.len() - 1]);
        if !(z.last().f is ConnectionClose) {
            lemma_close_in_cat(a, w, app, code);
            if exists|i: int| 0 <= i < w.len() && says_close(#[trigger] w[i], app, code) {
                let i = choose|i: int| 0 <= i < w.len() && says_close(#[trigger] w[i], app, code);
                assert(z[i] == w[i]);
            }
        }
    }
}

/// The step from `p` to `q` that sent the first close, of choice: the connection is closing, and is kept three PTOs from the call.
#[verifier::spinoff_prover]
proof fn lemma_first_close(p: SpecQuicServer, now: u64, q: SpecQuicServer, to: Option<PathId>, b: Seq<u8>, app: bool, code: u64)
    requires
        transmit_step(p, now, q, to, b),
        to is Some,
        close_logged(p.h3s.conn),
        !closed_sent(p.h3s.conn),
        last_close(frames_of(0, arbitrary(), q.h3s.conn.v_out_log().last().packets)) == Some((app, code)),
        by_choice(app, code),
    ensures
        closed_sent(q.h3s.conn),
        q.h3s.conn.v_phase_spec() is Closing,
        q.h3s.conn.lc.lc.deadline_spec() matches Some(x) && x >= spec_sat_add(now, spec_sat3(q.h3s.conn.v_pto_spec())),
{
    let (a, c) = (p.h3s.conn, q.h3s.conn);
    lemma_sent_transmit(p, now, q, to, b);
    let n = c.v_out_log().len() - 1;
    let d = c.v_out_log()[n];
    assert(c.v_out_log().last() == d);
    let r = lemma_close_among(d.packets, app, code);
    lemma_sent_has_close(p, now, q, to, b, r.0, r.1);
    assert(closes_it(c.v_out_log()[n]));
    lemma_sent_close_framed(p, now, q, to, b);
    let x = c.v_close_spec()->Some_0;
    assert(d.packets[r.0].frames[r.1] == close_frame_spec(x.0, x.1, x.2, d.packets[r.0].kind));
    assert(by_choice(x.0, x.1));
    assert(c.lc.lc.choice_spec()) by {
        lemma_unfold_v_close_spec(c);
    }
    assert(a.v_phase_spec() is Open || a.v_phase_spec() is Closing) by {
        lemma_close_dgram(p, now, q, to, b);
    }
    assert(a.v_closes() == 0);
    lemma_step_late(p, now, q, to, b);
    assert(c.v_closes() > 0) by {
        assert(sent_late(c, now));
    }
}

/// Datagram `n` of `f` is its first close, one of choice.
#[verifier::opaque]
pub open spec fn first_choice(f: SpecConn, n: int, app: bool, code: u64) -> bool {
    &&& forall|v: int| 0 <= v < n ==> !closes_it(#[trigger] f.v_out_log()[v])
    &&& last_close(frames_of(0, arbitrary(), f.v_out_log()[n].packets)) == Some((app, code))
    &&& by_choice(app, code)
}

/// Unit `k` sends datagram `n` of slot `c`'s connection, its first close, one of choice: from then on the connection is kept until three of
/// the PTOs of the state `s` that sent it, after the call.
#[verifier::spinoff_prover]
proof fn lemma_late_unit(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int, app: bool, code: u64) -> (s: SpecQuicServer)
    requires
        0 <= k < units.len(),
        send_ready(run, units, k, c),
        run[k].slots[c].q.h3s.conn.v_out_log().len() <= n < run[k + 1].slots[c].q.h3s.conn.v_out_log().len(),
        first_choice(run[k + 1].slots[c].q.h3s.conn, n, app, code),
    ensures
        !(run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        state_told(run[k + 1].hist, run[k + 1].last_now, since_to(run, units, k + 1, c, Some(late_end(run, k, s)), None), run[k + 1].slots[c].q.h3s.conn),
        conn_ld_ok(s.h3s.conn),
        undisturbed(run[k].slots[c].q.h3s.conn, s.h3s.conn),
        paths_held(run[k].slots[c].q.h3s.conn, s.h3s.conn),
{
    reveal(first_choice);
    reveal(send_ready);
    let (old, new) = (run[k], run[k + 1]);
    let now = units[k]->Transmit_now;
    assert(now == old.last_now);
    assert(new.last_now == old.last_now);
    assert(sent_ok(old, c, now, new));
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    lemma_unit_chain(old, c, now, new, chain, paths);
    let o = old.slots[c].q.h3s.conn;
    let f = new.slots[c].q.h3s.conn;
    let last = chain.len() - 1;
    assert(chain[last] == chain.last());
    let t = lemma_chain_at(chain, now, last, n);
    let (p, q) = (chain[t], chain[t + 1]);
    assert(chain[t + 1] == q);
    assert(q != p);
    let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
    lemma_sent_transmit(p, now, q, to, b);
    lemma_undisturbed_transmit(p, now, q, to, b);
    assert(to is Some);
    lemma_chain_kept_all(chain, now, 0, t + 1);
    lemma_chain_kept_all(chain, now, t, last);
    lemma_chain_kept_all(chain, now, t + 1, last);
    let x = since(run, units, k, c);
    assert(state_told(new.hist, now, x, o)) by {
        assert(old.hist.is_prefix_of(new.hist)) by {
            assert(new.hist.take(old.hist.len() as int) == old.hist);
        }
        lemma_state_later(old.hist, now, x, new.hist, now, x, o);
    }
    lemma_chain_kept(new.hist, x, now, chain, t, 0);
    assert(close_logged(p.h3s.conn)) by {
        reveal(state_told);
    }
    let (u, v) = (q.h3s.conn.v_out_log(), f.v_out_log());
    assert forall|i: int| 0 <= i < u.len() implies #[trigger] u[i] == v[i] by {
        assert(v.take(u.len() as int)[i] == v[i]);
    }
    assert(!closed_sent(p.h3s.conn)) by {
        let w = p.h3s.conn.v_out_log();
        assert forall|i: int| 0 <= i < w.len() implies !closes_it(#[trigger] w[i]) by {
            assert(v.take(w.len() as int)[i] == v[i]);
        }
    }
    assert(u.last() == v[n]);
    lemma_first_close(p, now, q, to, b, app, code);
    lemma_chain_went(chain, now, t + 1, last);
    lemma_chain_kept(new.hist, x, now, chain, t + 1, 0);
    let d = late_end(run, k, q);
    let y = since_to(run, units, k + 1, c, Some(d), None);
    let z = Else { till: Some(d), ..x };
    assert(kept_till(new.hist, now, z, q.h3s.conn, d));
    assert(state_told(new.hist, now, z, q.h3s.conn)) by {
        reveal(state_told);
    }
    lemma_chain_kept(new.hist, z, now, chain, last, t + 1);
    lemma_since_next(run, units, k, c);
    assert(state_told(new.hist, now, y, f)) by {
        reveal(state_told);
        lemma_more_else(new.hist, now, z, y, f);
    }
    q
}

/// ... and at any later view.
#[verifier::spinoff_prover]
proof fn lemma_late_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int, c: ConnId, d: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < i <= units.len(),
        stays(run, c, k, i),
        state_told(run[k + 1].hist, run[k + 1].last_now, since_to(run, units, k + 1, c, Some(d), None), run[k + 1].slots[c].q.h3s.conn),
    ensures
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(d), None), run[i].slots[c].q.h3s.conn),
{
    hide(run_ok);
    lemma_stays_from(run, c, k, i);
    lemma_kept_on(h, cfg, run, units, k + 1, i, c, Some(d), None);
}

proof fn lemma_stays_from(run: Seq<SpecServer>, c: ConnId, k: int, i: int)
    requires
        stays(run, c, k, i),
        k < i,
    ensures
        stays(run, c, k + 1, i),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
{
}

/// Unit `k` is a `transmit` of slot `c`, there before and after, and what is known of the slot holds at both views.
#[verifier::opaque]
pub open spec fn send_ready(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    &&& unit_ok(run[k], units[k], run[k + 1]) && unit_turn(run[k], units[k])
    &&& units[k] is Transmit && units[k]->slot == c
    &&& run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c)
    &&& over_ok(run, units, k, c)
    &&& over_ok(run, units, k + 1, c)
}

#[verifier::spinoff_prover]
proof fn lemma_send_ready(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Transmit && units[k]->slot == c,
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
    ensures
        send_ready(run, units, k, c),
{
    hide(unit_ok);
    hide(unit_turn);
    lemma_unit_of(h, cfg, run, units, k);
    lemma_over(h, cfg, run, units, k, c);
    lemma_over(h, cfg, run, units, k + 1, c);
    reveal(send_ready);
}

#[verifier::spinoff_prover]
proof fn lemma_late_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int, app: bool, code: u64) -> (s: SpecQuicServer)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Transmit && units[k]->slot == c,
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_out_log().len() <= n < run[k + 1].slots[c].q.h3s.conn.v_out_log().len(),
        first_choice(run[k + 1].slots[c].q.h3s.conn, n, app, code),
    ensures
        !(run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        state_told(run[k + 1].hist, run[k + 1].last_now, since_to(run, units, k + 1, c, Some(late_end(run, k, s)), None), run[k + 1].slots[c].q.h3s.conn),
        conn_ld_ok(s.h3s.conn),
        undisturbed(run[k].slots[c].q.h3s.conn, s.h3s.conn),
        paths_held(run[k].slots[c].q.h3s.conn, s.h3s.conn),
{
    hide(run_ok);
    lemma_send_ready(h, cfg, run, units, k, c);
    lemma_late_unit(run, units, k, c, n, app, code)
}
// =====================================================================================================================
// Its probe timeout
// =====================================================================================================================

/// The slot `s` of an open connection counts what the acts `f` do; `n` is a later state of the connection, whose loss recovery took no sample:
/// three of its PTOs are no less than `f` says that the connection is kept.
#[verifier::spinoff_prover]
proof fn lemma_late_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, s: SpecSlot, n: SpecConn, now: u64, x: Addr)
    requires
        counts_seen(h, cfg, l, f, s, now, x),
        quictls::api_spec::qs_gone::timer_told(s.q),
        s.q.h3s.conn.v_phase_spec() is Open,
        conn_ld_ok(s.q.h3s.conn),
        conn_ld_ok(n),
        unsampled(s.q.h3s.conn.ld, n.ld),
        their_mad(tls(h, cfg, l, f).1) != 25_000,
        peer_tp_stands(s.q.h3s.conn, n),
        n.paths.paths.has(0),
    ensures
        n.v_pto_spec() == u64::MAX || 3 * n.v_pto_spec() >= kept_for(h, cfg, l, f, false),
{
    let a = s.q.h3s.conn;
    let (v, w) = (a.ld.now_state().v, n.ld.now_state().v);
    reveal(counts_seen);
    reveal(conn_ld_ok);
    assert(v.rtt[0] == rtt(h, cfg, l, f, x) && quic::api_spec::ld_path::homed(a.ld, 0)) by {
        reveal(home_slot);
        reveal(crate::home::sync);
        reveal(quictls::qsg::went::lone);
    }
    quic::api_spec::ld_path::lemma_homed(a.ld, 0, a.ld.steps.len() as int);
    assert(quic::api_spec::ld_rtt::rtt_like(v, w, 0)) by {
        reveal(unsampled);
        reveal(quic::api_spec::ld_run::LdRun::grew);
        assert(n.ld.at(a.ld.steps.len() as int) == a.ld.now_state());
        quic::api_spec::ld_rtt::lemma_rtt_like(n.ld, a.ld.steps.len() as int, n.ld.steps.len() as int, 0);
    }
    assert(a.v_peer_mad_spec() == their_mad(tls(h, cfg, l, f).1)) by {
        reveal(quictls::api_spec::qs_gone::timer_told);
    }
    assert(n.v_peer_mad_spec() == a.v_peer_mad_spec()) by {
        lemma_unfold_v_peer_mad_spec(a);
        lemma_unfold_v_peer_mad_spec(n);
        assert(a.hs.peer_tp is Some);
    }
    let mad = n.v_peer_mad_spec();
    assert(n.v_pto_spec() >= rtt_base(w.rtt[0], mad, PacketKind::OneRtt)) by {
        lemma_unfold_v_pto_spec(n);
        let ps = n.paths.paths;
        quic::api_spec::conn_paths::lemma_conn_paths(n);
        let i = choose|i: int| 0 <= i < ps.ids().len() && ps.ids()[i] == 0;
        let ids = quic::api_spec::evict::slots(ps.ids());
        assert(ids[i] == 0);
        quic::conn::lemma_pto_max_ge(w, ids, mad, i);
    }
    assert(rtt_base(w.rtt[0], mad, PacketKind::OneRtt) == rtt_base(rtt(h, cfg, l, f, x), mad, PacketKind::OneRtt));
    lemma_three(h, cfg, l, f, x);
}

// =====================================================================================================================
// Its acts
// =====================================================================================================================

/// What is sent after the first acts goes after what they sent.
proof fn lemma_sents_in(a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
    ensures
        sents(a).is_prefix_of(sents(b)),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let d = b.drop_last();
        assert(a.is_prefix_of(d)) by {
            assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        }
        lemma_sents_in(a, d);
    }
}

proof fn lemma_tls_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, k: int)
    requires
        0 <= i <= k <= a.len(),
        forall|t: int| i <= t < k ==> !((#[trigger] a[t]) is Tls),
    ensures
        tls(h, cfg, l, a.take(k)) == tls(h, cfg, l, a.take(i)),
    decreases k - i,
{
    hide(spec_on_crypto);
    if i < k {
        lemma_tls_still(h, cfg, l, a, i, k - 1);
        assert(a.take(k).drop_last() =~= a.take(k - 1));
        assert(a.take(k).last() == a[k - 1]);
    }
}

/// What a unit that ends a connection adds calls TLS no more.
proof fn lemma_put_slight(f: Seq<Act>, xs: Seq<Act>)
    requires
        forall|t: int| 0 <= t < xs.len() ==> slight(#[trigger] xs[t]),
    ensures
        f.is_prefix_of(put_all(f, xs)),
        forall|t: int| f.len() <= t < put_all(f, xs).len() ==> !((#[trigger] put_all(f, xs)[t]) is Tls),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(f.take(f.len() as int) =~= f);
    } else {
        let ys = xs.drop_last();
        assert forall|t: int| 0 <= t < ys.len() implies slight(#[trigger] ys[t]) by {
            assert(ys[t] == xs[t]);
        }
        lemma_put_slight(f, ys);
        let (g, y) = (put_all(f, ys), xs.last());
        assert(slight(xs[xs.len() - 1]));
        assert(!(moved(g, y) is Tls));
        let r = put_all(f, xs);
        assert(r == put(g, y));
        assert(r.take(f.len() as int) =~= f) by {
            assert(g.take(f.len() as int) =~= f);
        }
        assert forall|t: int| f.len() <= t < r.len() implies !((#[trigger] r[t]) is Tls) by {
            if t < g.len() {
                assert(r[t] == g[t]);
            }
        }
    }
}

/// What `late_at` says of act `v` is of the acts without recovery's too.
proof fn lemma_spoke_blind(a: Seq<Act>, g: Seq<Act>, s: int) -> (v: int)
    requires
        strip(a) == strip(g),
        0 <= s < g.len() && g[s] is Sent,
        !works_on(g, s + 1),
        forall|t: int| s < t < g.len() ==> !heard_act(#[trigger] g[t]),
    ensures
        0 <= v < a.len() && a[v] == g[s],
        !works_on(a, v + 1),
        forall|t: int| v < t < a.len() ==> !heard_act(#[trigger] a[t]),
{
    let v = lemma_place(a, g, s);
    assert forall|t: int| v < t < a.len() implies !live_act(#[trigger] a[t]) && !heard_act(a[t]) by {
        if live_act(a[t]) || heard_act(a[t]) {
            let n = lemma_place(g, a, t);
            assert(live_act(g[n]) || heard_act(g[n]));
            lemma_place_order(g, a, v, t, s, n);
            assert(s < n);
            assert(works_on(g, s + 1) || heard_act(g[n]));
        }
    }
    v
}

/// The lives of a slot go on, view after view.
proof fn lemma_led_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, k: int, i: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= k <= i <= units.len(),
        stays(run, c, k, i),
        led_of(run, units, k).0.who[c] == j,
    ensures
        led_of(run, units, i).0.who[c] == j,
        led_of(run, units, k).0.ls[j].acts.is_prefix_of(led_of(run, units, i).0.ls[j].acts),
    decreases i - k,
{
    let a = led_of(run, units, k).0.ls[j].acts;
    if k < i {
        let t = i - 1;
        lemma_stays_less(run, c, k, t);
        lemma_led_on(h, cfg, run, units, ts, k, t, c, j);
        lemma_turn_step(h, cfg, run, units, ts, t, c, j, 0);
        let (b, d) = (led_of(run, units, t).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
    } else {
        assert(a.take(a.len() as int) =~= a);
    }
}

// =====================================================================================================================
// The close that ends nothing: the client was never there
// =====================================================================================================================

/// A close of ours ends the connection, and it is kept as after any other act but a packet taken.
proof fn lemma_late_ending(h: Seq<Ev>, cfg: SpecConfig, z: Life, b: Seq<Act>)
    requires
        b.len() > 0 && b.last() is Sent,
        closed_by_us(h, b) is Some,
    ensures
        ending(h, cfg, z, b),
        ended_for(h, cfg, z, b, false) == kept_for(h, cfg, z, b, false),
{
    assert(ending(h, cfg, z, b));
}

/// Nothing had ended it before.
proof fn lemma_late_earlier(h: Seq<Ev>, cfg: SpecConfig, z: Life, e: Seq<Act>, n: int)
    requires
        forall|i: int| 0 <= i <= n ==> !ending(h, cfg, z, #[trigger] e.take(i + 0)),
    ensures
        forall|i: int| 0 <= i < n + 1 ==> !ending(h, cfg, z, #[trigger] e.take(i)),
{
    hide(ending);
    assert forall|i: int| 0 <= i < n + 1 implies !ending(h, cfg, z, #[trigger] e.take(i)) by {
        assert(e.take(i + 0) =~= e.take(i));
    }
}

/// The period of the close was over: the end that the acts say.
#[verifier::spinoff_prover]
proof fn lemma_late_ran(h: Seq<Ev>, cfg: SpecConfig, z: Life, e: Seq<Act>, n: int)
    requires
        0 <= n < e.len(),
        e[n] is Sent,
        closed_by_us(h, e.take(n + 1)) is Some,
        forall|i: int| 0 <= i <= n ==> !ending(h, cfg, z, #[trigger] e.take(i + 0)),
        time_of(h, e.take(n + 1)) + kept_for(h, cfg, z, e.take(n + 1), false) <= time_of(h, e),
    ensures
        gone_ok(h, cfg, z, e),
{
    let b = e.take(n + 1);
    assert(b.len() > 0 && b.last() == e[n]);
    lemma_late_ending(h, cfg, z, b);
    lemma_late_earlier(h, cfg, z, e, n);
    lemma_end_first(h, cfg, z, e, n + 1);
    lemma_over_gone(h, cfg, z, e, time_of(h, b) + kept_for(h, cfg, z, b, false));
}

/// The wait for the client had run out.
#[verifier::spinoff_prover]
proof fn lemma_late_waited(h: Seq<Ev>, cfg: SpecConfig, z: Life, v: int, w: int, x: Addr)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, z),
        one_address(h, z, x),
        z.acts.len() > 1,
        0 <= v < z.acts.len() - 1,
        live_act(z.acts.drop_last()[v]),
        !works_on(z.acts.drop_last(), v + 1),
        forall|t: int| v < t < z.acts.drop_last().len() ==> !heard_act(#[trigger] z.acts.drop_last()[t]),
        waited_at(h, cfg, z, z.acts.drop_last(), w),
    ensures
        gone_ok(h, cfg, z, z.acts.drop_last()),
{
    let e = z.acts.drop_last();
    assert(v < w) by {
        if w <= v {
            assert(works_on(e, w));
        }
    }
    lemma_before(h, z, x);
    assert forall|t: int| v + 1 <= t < z.acts.len() - 1 implies !live_act(#[trigger] z.acts.drop_last()[t]) && !(z.acts.drop_last()[t] is Tls) by {
        assert(!heard_act(e[t]));
    }
    lemma_by_waited(h, cfg, z, v, w, x);
}

/// The connection was kept from the close for as long as the acts say, or its wait for the client had run out.
#[verifier::spinoff_prover]
proof fn lemma_late_life(h: Seq<Ev>, cfg: SpecConfig, z: Life, v: int, n: int, x: Addr)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, z),
        one_address(h, z, x),
        z.acts.len() > 1,
        late_at(h, cfg, z, z.acts.drop_last(), v, n),
        time_of(h, z.acts.drop_last().take(n + 1)) + kept_for(h, cfg, z, z.acts.drop_last().take(n + 1), false) > time_of(h, z.acts.drop_last())
            ==> exists|w: int| #[trigger] waited_at(h, cfg, z, z.acts.drop_last(), w),
    ensures
        gone_ok(h, cfg, z, z.acts.drop_last()),
{
    let e = z.acts.drop_last();
    if time_of(h, e.take(n + 1)) + kept_for(h, cfg, z, e.take(n + 1), false) <= time_of(h, e) {
        lemma_late_ran(h, cfg, z, e, n);
    } else {
        let w = choose|w: int| #[trigger] waited_at(h, cfg, z, e, w);
        lemma_late_waited(h, cfg, z, v, w, x);
    }
}

/// The acts from the close back are kept for what the connection was kept for when it ended.
#[verifier::spinoff_prover]
proof fn lemma_late_same(h: Seq<Ev>, cfg: SpecConfig, z: Life, e: Seq<Act>, v: int, n: int, k: int, x: Addr)
    requires
        homebody(h, e, x),
        e.len() > 0 && (e[0] is Opened || e[0] is Refused),
        0 <= v < n < e.len(),
        v < k <= e.len(),
        !works_on(e, v + 1),
        forall|t: int| v < t < e.len() ==> !heard_act(#[trigger] e[t]),
    ensures
        kept_for(h, cfg, z, e.take(n + 1), false) == kept_for(h, cfg, z, e.take(k), false),
{
    assert forall|t: int| v + 1 <= t < e.len() implies !live_act(#[trigger] e[t]) && !(e[t] is Tls) by {
        assert(!heard_act(e[t]));
    }
    lemma_same_kept(h, cfg, z, e, v + 1, n + 1, x);
    lemma_same_kept(h, cfg, z, e, v + 1, k, x);
}

/// What the run says of the unit `m` that ended such a connection, whose state is dropped at view `i`.
#[verifier::opaque]
pub open spec fn late_end_unit(run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId) -> bool {
    &&& 0 <= m < i && i < units.len() && stays(run, c, m, i)
    &&& run[m].slots[c].q.h3s.conn.v_phase_spec() is Open
    &&& !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)
    &&& quictls::api_spec::qs_gone::timer_told(run[m].slots[c].q)
    &&& conn_ld_ok(run[m].slots[c].q.h3s.conn)
    &&& undisturbed(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn)
}

/// ... and the first datagram with a close, datagram `d` of the connection's, which unit `k` sent: the connection is kept from then for three
/// PTOs of a state whose probe timeout is no shorter than the acts `f` say.
#[verifier::spinoff_prover]
proof fn lemma_late_long(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, z: Life, f: Seq<Act>, m: int, i: int, k: int, c: ConnId, d: int, app: bool, code: u64, x: Addr) -> (s: SpecQuicServer)
    requires
        explained(h, cfg, run, units),
        late_end_unit(run, units, m, i, c),
        counts_seen(h, cfg, z, f, run[m].slots[c], run[m].last_now, x),
        their_mad(tls(h, cfg, z, f).1) != 25_000,
        0 <= k < i && stays(run, c, k, i),
        units[k] is Transmit && units[k]->slot == c,
        run[k].slots[c].q.h3s.conn.v_out_log().len() <= d < run[k + 1].slots[c].q.h3s.conn.v_out_log().len(),
        first_choice(run[k + 1].slots[c].q.h3s.conn, d, app, code),
    ensures
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(late_end(run, k, s)), None), run[i].slots[c].q.h3s.conn),
        s.h3s.conn.v_pto_spec() == u64::MAX || 3 * s.h3s.conn.v_pto_spec() >= kept_for(h, cfg, z, f, false),
{
    let s = lemma_late_sent(h, cfg, run, units, m, i, k, c, d, app, code);
    reveal(late_end_unit);
    lemma_late_reach(h, cfg, run, units, z, f, m, i, k, c, d, s.h3s.conn, x);
    lemma_late_pto(h, cfg, z, f, run[m].slots[c], s.h3s.conn, run[m].last_now, x);
    s
}

/// The close went after the connection ended, and from then it was kept.
#[verifier::spinoff_prover]
proof fn lemma_late_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, k: int, c: ConnId, d: int, app: bool, code: u64) -> (s: SpecQuicServer)
    requires
        explained(h, cfg, run, units),
        late_end_unit(run, units, m, i, c),
        0 <= k < i && stays(run, c, k, i),
        units[k] is Transmit && units[k]->slot == c,
        0 <= d,
        run[k].slots[c].q.h3s.conn.v_out_log().len() <= d < run[k + 1].slots[c].q.h3s.conn.v_out_log().len(),
        first_choice(run[k + 1].slots[c].q.h3s.conn, d, app, code),
    ensures
        m <= k,
        !(run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(late_end(run, k, s)), None), run[i].slots[c].q.h3s.conn),
        conn_ld_ok(s.h3s.conn),
        undisturbed(run[k].slots[c].q.h3s.conn, s.h3s.conn),
        paths_held(run[k].slots[c].q.h3s.conn, s.h3s.conn),
{
    assert(i <= units.len()) by {
        reveal(late_end_unit);
    }
    let s = lemma_late_first(h, cfg, run, units, i, k, c, d, app, code);
    lemma_late_order(h, cfg, run, units, m, i, k, c);
    s
}

#[verifier::spinoff_prover]
proof fn lemma_late_order(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, k: int, c: ConnId)
    requires
        explained(h, cfg, run, units),
        late_end_unit(run, units, m, i, c),
        0 <= k < i && stays(run, c, k, i),
        !(run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        m <= k,
{
    reveal(late_end_unit);
    if k < m {
        assert(stays(run, c, k + 1, m));
        lemma_units_went(h, cfg, run, units, k + 1, m, c);
        assert(false);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_late_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId, d: int, app: bool, code: u64) -> (s: SpecQuicServer)
    requires
        explained(h, cfg, run, units),
        0 <= k < i <= units.len() && stays(run, c, k, i),
        units[k] is Transmit && units[k]->slot == c,
        0 <= d,
        run[k].slots[c].q.h3s.conn.v_out_log().len() <= d < run[k + 1].slots[c].q.h3s.conn.v_out_log().len(),
        first_choice(run[k + 1].slots[c].q.h3s.conn, d, app, code),
    ensures
        !(run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(late_end(run, k, s)), None), run[i].slots[c].q.h3s.conn),
        conn_ld_ok(s.h3s.conn),
        undisturbed(run[k].slots[c].q.h3s.conn, s.h3s.conn),
        paths_held(run[k].slots[c].q.h3s.conn, s.h3s.conn),
{
    hide(unit_ok);
    hide(unit_turn);
    hide(server_ok_run);
    reveal(explained);
    assert(run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c));
    let s = lemma_late_at(h, cfg, run, units, k, c, d, app, code);
    lemma_late_kept(h, cfg, run, units, k, i, c, late_end(run, k, s));
    s
}

/// From the connection that unit `m` ended to the state `n` that sent the close: no sample, the client's parameters, and the first path.
#[verifier::spinoff_prover]
proof fn lemma_late_reach(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, z: Life, f: Seq<Act>, m: int, i: int, k: int, c: ConnId, d: int, n: SpecConn, x: Addr)
    requires
        explained(h, cfg, run, units),
        late_end_unit(run, units, m, i, c),
        counts_seen(h, cfg, z, f, run[m].slots[c], run[m].last_now, x),
        m <= k < i && stays(run, c, k, i),
        units[k] is Transmit && units[k]->slot == c,
        0 <= d,
        run[k].slots[c].q.h3s.conn.v_out_log().len() <= d < run[k + 1].slots[c].q.h3s.conn.v_out_log().len(),
        !(run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        undisturbed(run[k].slots[c].q.h3s.conn, n),
        paths_held(run[k].slots[c].q.h3s.conn, n),
    ensures
        unsampled(run[m].slots[c].q.h3s.conn.ld, n.ld),
        peer_tp_stands(run[m].slots[c].q.h3s.conn, n),
        n.paths.paths.has(0),
{
    reveal(late_end_unit);
    assert(run[k].slots.contains_key(c) && run[m].slots.contains_key(c));
    let (a, o) = (run[m].slots[c].q.h3s.conn, run[k].slots[c].q.h3s.conn);
    lemma_undisturbed_unsampled(o, n);
    if k == m {
        lemma_undisturbed_unsampled(a, n);
    } else {
        let b = run[m + 1].slots[c].q.h3s.conn;
        assert(stays(run, c, m + 1, k));
        lemma_units_went(h, cfg, run, units, m + 1, k, c);
        // a transmit of an open or closing connection
        assert(o.v_phase_spec() is Open || o.v_phase_spec() is Closing) by {
            lemma_late_from(h, cfg, run, units, k, c, d);
        }
        assert(b.v_phase_spec() is Closing);
        assert(o.v_phase_spec() is Closing);
        reveal(went_on_closing);
        lemma_undisturbed_unsampled(a, b);
        lemma_unsampled_trans(a.ld, b.ld, o.ld);
        lemma_unsampled_trans(a.ld, o.ld, n.ld);
    }
    assert(stays(run, c, m, k));
    lemma_late_paths(h, cfg, z, f, run, units, m, k, c, n, x);
}

proof fn lemma_undisturbed_unsampled(a: SpecConn, b: SpecConn)
    requires
        undisturbed(a, b),
    ensures
        unsampled(a.ld, b.ld),
        b.hs.peer_tp == a.hs.peer_tp,
        peer_tp_stands(a, b),
{
    reveal(undisturbed);
    reveal(unsampled);
}

/// The transmit that sends a close is of a connection open or closing.
#[verifier::spinoff_prover]
proof fn lemma_late_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, d: int)
    requires
        explained(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Transmit && units[k]->slot == c,
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        0 <= d,
        run[k].slots[c].q.h3s.conn.v_out_log().len() <= d < run[k + 1].slots[c].q.h3s.conn.v_out_log().len(),
    ensures
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open || run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
{
    hide(unit_ok);
    hide(unit_turn);
    lemma_unit_at(h, cfg, run, units, k);
    lemma_sends_from(run[k], units[k], run[k + 1], c, d);
}

#[verifier::spinoff_prover]
proof fn lemma_sends_from(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, d: int)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        u is Transmit && u->slot == c,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_out_log().len() <= d < new.slots[c].q.h3s.conn.v_out_log().len(),
    ensures
        old.slots[c].q.h3s.conn.v_phase_spec() is Open || old.slots[c].q.h3s.conn.v_phase_spec() is Closing,
{
    let now = u->Transmit_now;
    assert(sent_ok(old, c, now, new));
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    lemma_unit_chain(old, c, now, new, chain, paths);
    let t = lemma_chain_at(chain, now, chain.len() - 1, d);
    let (p, q) = (chain[t], chain[t + 1]);
    assert(chain[t + 1] == q);
    let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
    lemma_sent_transmit(p, now, q, to, b);
    lemma_chain_went(chain, now, 0, t);
    lemma_close_dgram_phase(p, now, q, to, b);
}

/// A `transmit` that gives a datagram is of a connection open or closing.
proof fn lemma_close_dgram_phase(p: SpecQuicServer, now: u64, q: SpecQuicServer, to: Option<PathId>, b: Seq<u8>)
    requires
        transmit_step(p, now, q, to, b),
        q.h3s.conn.v_out_log().len() > p.h3s.conn.v_out_log().len(),
    ensures
        p.h3s.conn.v_phase_spec() is Open || p.h3s.conn.v_phase_spec() is Closing,
{
    lemma_sent_transmit(p, now, q, to, b);
    lemma_close_dgram(p, now, q, to, b);
}

/// No unit drops a path of a connection, nor does one of a `transmit`'s steps.
#[verifier::spinoff_prover]
proof fn lemma_unit_paths(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        stash_on_path(old.slots[c].q),
    ensures
        paths_held(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    reveal(paths_held);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_datagram_paths(old, d, from, now, rnd, new, c),
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
                timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                lemma_qsg_paths(p, q, 0);
                lemma_held_same(p, q);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
                pump_step(old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_qsg_paths(p, q, 0);
                lemma_held_same(p, q);
            }
        },
        Unit::Transmit { slot, now } => {
            if slot == c {
                let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
                    sends_chain(old, slot, now, new, chain, paths);
                lemma_unit_chain(old, c, now, new, chain, paths);
                lemma_chain_kept_all(chain, now, 0, chain.len() - 1);
            }
        },
        Unit::Slot { c: e } => {
            if e == c {
                assert(shell_moved(p, q) ==> quictls::api::qs_end_step(p, q, old.last_now) || still_call(p, q));
                lemma_qsg_paths(p, q, 0);
                lemma_held_same(p, q);
            }
        },
        Unit::Part { c: e, end, now } => {
            if e == c {
                assert(part_step(p, end, now, q));
                lemma_qsg_part(p, q, end, now);
                lemma_held_same(p, q);
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_datagram_paths(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        paths_held(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    reveal(paths_held);
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) => {
            if e == c && delivered(old, c, d, from, now, rnd, new) {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
                lemma_qsg_paths(p, q, path);
                lemma_conn_paths(p.h3s.conn);
                lemma_conn_paths(q.h3s.conn);
                assert(p.v_conn_spec() == p.h3s.conn && q.v_conn_spec() == q.h3s.conn);
                assert forall|z: PathId| #[trigger] p.h3s.conn.paths.paths.has(z) implies q.h3s.conn.paths.paths.has(z) by {
                    assert(conn_paths(p.h3s.conn).contains(z));
                    assert(conn_paths(q.h3s.conn).contains(z));
                }
            }
        },
        SpecRoute::Reset(e) => {
            if e == c {
                let t = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
                lemma_qsg_paths(p, q, 0);
                lemma_held_same(p, q);
            }
        },
        SpecRoute::NewInitial => {
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {},
    }
}

/// So over several.
#[verifier::spinoff_prover]
proof fn lemma_paths_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId)
    requires
        explained(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
    ensures
        paths_held(run[m].slots[c].q.h3s.conn, run[k].slots[c].q.h3s.conn),
    decreases k,
{
    if m < k {
        let t = k - 1;
        assert(t + 1 == k);
        lemma_stays_less(run, c, m, t);
        lemma_paths_from(h, cfg, run, units, m, t, c);
        lemma_paths_step(h, cfg, run, units, m, t, c);
    } else {
        reveal(paths_held);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_paths_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, t: int, c: ConnId)
    requires
        explained(h, cfg, run, units),
        0 <= t < units.len(),
        run[t].slots.contains_key(c),
        run[t + 1].slots.contains_key(c),
        paths_held(run[m].slots[c].q.h3s.conn, run[t].slots[c].q.h3s.conn),
    ensures
        paths_held(run[m].slots[c].q.h3s.conn, run[t + 1].slots[c].q.h3s.conn),
{
    hide(unit_ok);
    hide(unit_turn);
    lemma_unit_at(h, cfg, run, units, t);
    lemma_stash_there(h, cfg, run, units, t, c);
    lemma_unit_paths(run[t], units[t], run[t + 1], c);
    reveal(paths_held);
}

proof fn lemma_stash_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, t: int, c: ConnId)
    requires
        explained(h, cfg, run, units),
        0 <= t < units.len(),
        run[t].slots.contains_key(c),
    ensures
        stash_on_path(run[t].slots[c].q),
{
    hide(server_ok_run);
    reveal(explained);
    assert(run.len() == units.len() + 1);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, t);
    reveal(crate::slot_paths::slots_on_paths);
}

/// The state that sent the close holds the first path.
#[verifier::spinoff_prover]
proof fn lemma_late_paths(h: Seq<Ev>, cfg: SpecConfig, z: Life, f: Seq<Act>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId, n: SpecConn, x: Addr)
    requires
        explained(h, cfg, run, units),
        0 <= m <= k < units.len(),
        stays(run, c, m, k),
        counts_seen(h, cfg, z, f, run[m].slots[c], run[m].last_now, x),
        paths_held(run[k].slots[c].q.h3s.conn, n),
    ensures
        n.paths.paths.has(0),
{
    let s = run[m].slots[c];
    assert(s.addrs.contains_key(0)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    lemma_path_zero(h, cfg, run, units, m, c);
    lemma_paths_from(h, cfg, run, units, m, k, c);
    reveal(paths_held);
}

#[verifier::spinoff_prover]
proof fn lemma_path_zero(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        explained(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m].slots[c].addrs.contains_key(0),
    ensures
        run[m].slots[c].q.h3s.conn.paths.paths.has(0),
{
    hide(server_ok_run);
    reveal(explained);
    assert(run.len() == units.len() + 1);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m);
    reveal(crate::slot_paths::slots_on_paths);
    let s = run[m].slots[c];
    assert(s.addrs.dom().contains(0));
    lemma_conn_paths(s.q.h3s.conn);
    assert(s.q.v_conn_spec() == s.q.h3s.conn);
}

/// The first datagram with a CONNECTION_CLOSE: act `na` of the run's acts `a`, datagram `d` of the connection's at view `k + 1`.
pub open spec fn close_sent_at(h: Seq<Ev>, a: Seq<Act>, na: int, d: int, app: bool, code: u64) -> bool {
    &&& 0 <= na < a.len() && a[na] is Sent
    &&& d == sents(a.take(na)).len()
    &&& closed_by_us(h, a.take(na)) is None
    &&& closed_by_us(h, a.take(na + 1)) == Some((app, code))
    &&& by_choice(app, code)
}

// =====================================================================================================================
// The drop
// =====================================================================================================================

/// The unit that ended the connection, one that was there, and the last thing the connection did while open.
#[verifier::spinoff_prover]
proof fn lemma_late_ends(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, va: int) -> (m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        ({
            let a = led_of(run, units, i).0.ls[j].acts;
            &&& 0 <= va < a.len() && a[va] is Sent && live_act(a[va]) && !works_on(a, va + 1)
            &&& forall|t: int| va < t < a.len() ==> !heard_act(#[trigger] a[t])
        }),
    ensures
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[j].acts, va, led_of(run, units, m).0.ls[j].acts.len()),
{
    hide(server_ok_run);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    if !run[m].slots.contains_key(c) {
        lemma_late_born(h, cfg, run, units, m, i, c, va);
        assert(false);
    }
    let a = led_of(run, units, i).0.ls[j].acts;
    assert(last_word(a, va, led_of(run, units, m).0.ls[j].acts.len()));
    m
}

/// ... and what it was before, and the lives then.
#[verifier::spinoff_prover]
proof fn lemma_late_ended(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, va: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        last_word(led_of(run, units, i).0.ls[j].acts, va, led_of(run, units, m).0.ls[j].acts.len()),
    ensures
        late_end_unit(run, units, m, i, c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
{
    hide(server_ok_run);
    lemma_ender_who(h, cfg, run, units, m, i, c, va, j);
    lemma_late_world(h, cfg, run, units, m, c, j);
    lemma_late_world(h, cfg, run, units, m + 1, c, j);
    assert(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open);
    assert(run[m + 1].slots.contains_key(c) && !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open));
    lemma_late_heard_end(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now, times_out(run[m], units[m], run[m + 1], c));
    lemma_late_stays(run, m, i, c);
    lemma_late_set(run, units, m, i, c);
}

proof fn lemma_late_stays(run: Seq<SpecServer>, m: int, i: int, c: ConnId)
    requires
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
    ensures
        stays(run, c, m, i),
{
    assert forall|v: int| m <= v <= i implies (#[trigger] run[v]).slots.contains_key(c) by {
        if v > m {
            assert(stays(run, c, m + 1, i));
        }
    }
}

proof fn lemma_late_set(run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        0 <= m < i && i < units.len() && stays(run, c, m, i),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        quictls::api_spec::qs_gone::timer_told(run[m].slots[c].q),
        conn_ld_ok(run[m].slots[c].q.h3s.conn),
        undisturbed(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
    ensures
        late_end_unit(run, units, m, i, c),
{
    reveal(late_end_unit);
}

#[verifier::spinoff_prover]
proof fn lemma_late_world(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
    ensures
        0 <= j < led_of(run, units, k).0.ls.len(),
{
    hide(server_ok_run);
    lemma_led_heard(h, cfg, run, units, k);
    reveal(world_ok);
}

proof fn lemma_late_heard_end(p: SpecQuicServer, q: SpecQuicServer, now: u64, timed: bool)
    requires
        unit_ended(p, q, now, timed),
        p.h3s.conn.v_phase_spec() is Open,
        !(q.h3s.conn.v_phase_spec() is Open),
    ensures
        quictls::api_spec::qs_gone::timer_told(p),
        conn_ld_ok(p.h3s.conn),
        undisturbed(p.h3s.conn, q.h3s.conn),
{
    reveal(unit_ended);
}

/// A connection that was never there when it ended sent nothing.
#[verifier::spinoff_prover]
proof fn lemma_late_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        !run[m].slots.contains_key(c),
        ({
            let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
            0 <= v < a.len() && live_act(a[v]) && a[v] is Sent
        }),
    ensures
        false,
{
    hide(server_ok_run);
    let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
    let ss = lemma_born_shut(h, cfg, run, units, m, i, c, v);
    let log = run[m + 1].slots[c].q.log;
    lemma_mute_first(log, run[m].hist.len() as int, draw_ix(run[m].hist), ss, a, v);
}

/// What the run has at the unit `m` that ended the connection, to the client's address `x`: the slot counts what the acts `f` of then say, the
/// whole acts `e` at the drop go on from them by nothing that changes how long it is kept, or what TLS was told.
#[verifier::spinoff_prover]
proof fn lemma_late_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, va: int, v: int, n: int, x: Addr) -> (f: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone && ts[j].acts.drop_last() == led_of(run, units, i).0.ls[j].acts,
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        strip(ls[j].acts) == strip(ts[j].acts) && strip(ls[j].acts.drop_last()) == strip(ts[j].acts.drop_last()),
        starts(ts[j].acts.drop_last()) && starts(ls[j].acts.drop_last()),
        !moved_about(h, ts[j]),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        last_word(led_of(run, units, i).0.ls[j].acts, va, led_of(run, units, m).0.ls[j].acts.len()),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
        ({
            let e = ls[j].acts.drop_last();
            &&& 0 <= v < n < e.len() && e[v] is Sent && live_act(e[v]) && !works_on(e, v + 1)
            &&& forall|t: int| v < t < e.len() ==> !heard_act(#[trigger] e[t])
        }),
    ensures
        counts_seen(h, cfg, ls[j], f, run[m].slots[c], run[m].last_now, x),
        tls(h, cfg, ls[j], f) == tls(h, cfg, ls[j], ls[j].acts.drop_last().take(v)),
        kept_for(h, cfg, ls[j], ls[j].acts.drop_last().take(n + 1), false) == kept_for(h, cfg, ls[j], f, false),
        time_of(h, ls[j].acts.drop_last()) == run[i].last_now,
{
    hide(server_ok_run);
    hide(run_ok);
    let z = ls[j];
    let e = z.acts.drop_last();
    let a = led_of(run, units, i).0.ls[j].acts;
    let f = whole_of(run, units, m)[j];
    let g = whole_of(run, units, m + 1)[j];
    let n_u = units.len() as int;
    // the client's address, at both views
    lemma_stayed_at(h, cfg, run, units, ls, m, n_u, j, x);
    lemma_stayed_at(h, cfg, run, units, ls, m + 1, n_u, j, x);
    let led1 = led_of(run, units, m + 1).0.ls[j].acts;
    assert(homebody(h, led1, x)) by {
        reveal(stayed);
    }
    lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, ts[j].acts, z.acts);
    assert(g.len() < z.acts.len() && e.take(g.len() as int) == g && !works_on(e, g.len() as int));
    lemma_before(h, z, x);
    let xs = led1.skip(led_of(run, units, m).0.ls[j].acts.len() as int);
    lemma_late_new(h, cfg, run, units, m, i, c, va, j);
    lemma_late_grow(h, cfg, run, units, m, j);
    assert(homebody(h, g, x)) by {
        assert(g.is_prefix_of(e));
        lemma_home_take(h, g, e, x);
    }
    lemma_home_take(h, f, g, x);
    lemma_ender_like(h, cfg, run, units, z, m, i, c, va, x, j, f, g);
    assert(v < g.len()) by {
        if g.len() <= v {
            assert(works_on(e, g.len() as int));
        }
    }
    lemma_late_same(h, cfg, z, e, v, n, g.len() as int, x);
    assert(kept_for(h, cfg, z, g, false) == kept_for(h, cfg, z, f, false)) by {
        reveal(said_like);
    }
    lemma_late_tls(h, cfg, z, e, f, g, xs, v);
    lemma_ender_read(h, cfg, run, units, ls, m, c, x, j, f);
    f
}

/// The whole acts of a life go on, unit after unit.
#[verifier::spinoff_prover]
proof fn lemma_late_grow(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        whole_of(run, units, m)[j].is_prefix_of(whole_of(run, units, m + 1)[j]),
{
    hide(server_ok_run);
    lemma_wholes_upto(h, cfg, run, units, m, m);
    lemma_wholes_upto(h, cfg, run, units, m, m + 1);
    assert(j < whole_of(run, units, m).len()) by {
        reveal(wholes);
    }
}

/// What the unit that ended it wrote past what HTTP/3 and the log give.
#[verifier::spinoff_prover]
proof fn lemma_late_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= m < units.len(),
    ensures
        ({
            let xs = led_of(run, units, m + 1).0.ls[j].acts.skip(led_of(run, units, m).0.ls[j].acts.len() as int);
            &&& forall|t: int| 0 <= t < xs.len() ==> slight(#[trigger] xs[t])
            &&& whole_of(run, units, m + 1)[j] == put_all(whole_of(run, units, m)[j], xs)
        }),
{
    hide(server_ok_run);
    lemma_ender(h, cfg, run, units, m, i, c, v);
    assert(run[m + 1].slots.contains_key(c));
    assert(led_of(run, units, m).0.ls[j].acts.len() > 0) by {
        lemma_idled(h, cfg, run, units, m);
        reveal(idled_at);
    }
    lemma_ender_whole(h, cfg, run, units, m, c, j);
}

/// TLS was told nothing after act `v`.
#[verifier::spinoff_prover]
proof fn lemma_late_tls(h: Seq<Ev>, cfg: SpecConfig, z: Life, e: Seq<Act>, f: Seq<Act>, g: Seq<Act>, xs: Seq<Act>, v: int)
    requires
        0 <= v < g.len() <= e.len(),
        e.take(g.len() as int) == g,
        g == put_all(f, xs),
        forall|t: int| 0 <= t < xs.len() ==> slight(#[trigger] xs[t]),
        e[v] is Sent,
        forall|t: int| v < t < e.len() ==> !heard_act(#[trigger] e[t]),
    ensures
        tls(h, cfg, z, f) == tls(h, cfg, z, e.take(v)),
{
    lemma_put_slight(f, xs);
    assert forall|t: int| v <= t < g.len() implies !((#[trigger] g[t]) is Tls) by {
        assert(g[t] == e[t]);
        if t > v {
            assert(!heard_act(e[t]));
        }
    }
    lemma_tls_still(h, cfg, z, g, f.len() as int, g.len() as int);
    lemma_tls_still(h, cfg, z, g, v, g.len() as int);
    assert(g.take(g.len() as int) =~= g);
    assert(g.take(f.len() as int) =~= f);
    assert(g.take(v) =~= e.take(v));
}

/// Unit `k` of slot `c`, before view `i`, logged datagram `d`: it is a `transmit`, and the lives of views `k` and `k + 1` are those the acts `a`
/// of view `i` go on from.
#[verifier::spinoff_prover]
proof fn lemma_late_sender(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, d: int) -> (k: int)
    requires
        explained(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= d < sents(led_of(run, units, i).0.ls[j].acts).len(),
    ensures
        0 <= k < i && stays(run, c, k, i),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        units[k] is Transmit && units[k]->slot == c,
        run[k].slots[c].q.h3s.conn.v_out_log().len() <= d < run[k + 1].slots[c].q.h3s.conn.v_out_log().len(),
{
    hide(server_ok_run);
    hide(run_ok);
    lemma_told_at(h, cfg, run, units, i, c);
    assert(sent_log(run[i].slots[c].q) == sents(led_of(run, units, i).0.ls[j].acts)) by {
        reveal(logs_ok);
    }
    assert(sent_log(run[i].slots[c].q).len() == run[i].slots[c].q.h3s.conn.v_out_log().len());
    let k = lemma_dgram_unit(h, cfg, run, units, i, c, d);
    if !(units[k] is Transmit && units[k]->slot == c) {
        lemma_quiet_sent(h, cfg, run, units, k, c);
        assert(sent_log(run[k].slots[c].q).len() == run[k].slots[c].q.h3s.conn.v_out_log().len());
        assert(sent_log(run[k + 1].slots[c].q).len() == run[k + 1].slots[c].q.h3s.conn.v_out_log().len());
        assert(false);
    }
    k
}

/// The lives of views `k` and `k + 1`, and what they sent.
#[verifier::spinoff_prover]
proof fn lemma_late_lives(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, k: int, i: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        server_ok_run(h, cfg, run, units),
        0 <= k < i < units.len(),
        stays(run, c, k, i),
        led_of(run, units, i).0.who[c] == j,
    ensures
        led_of(run, units, k).0.who[c] == j,
        led_of(run, units, k).0.ls[j].acts.is_prefix_of(led_of(run, units, i).0.ls[j].acts),
        led_of(run, units, k + 1).0.ls[j].acts.is_prefix_of(led_of(run, units, i).0.ls[j].acts),
        sent_log(run[k].slots[c].q) == sents(led_of(run, units, k).0.ls[j].acts),
        sent_log(run[k + 1].slots[c].q) == sents(led_of(run, units, k + 1).0.ls[j].acts),
{
    hide(server_ok_run);
    assert(run[k].slots.contains_key(c));
    assert(stays(run, c, k + 1, i));
    assert(run[k + 1].slots.contains_key(c));
    lemma_who_back(h, cfg, run, units, k, i, c);
    lemma_who_back(h, cfg, run, units, k + 1, i, c);
    lemma_led_on(h, cfg, run, units, ts, k, i, c, j);
    lemma_led_on(h, cfg, run, units, ts, k + 1, i, c, j);
    lemma_told_at(h, cfg, run, units, k, c);
    lemma_told_at(h, cfg, run, units, k + 1, c);
    assert(sent_log(run[k].slots[c].q) == sents(led_of(run, units, k).0.ls[j].acts)
        && sent_log(run[k + 1].slots[c].q) == sents(led_of(run, units, k + 1).0.ls[j].acts)) by {
        reveal(logs_ok);
    }
}

/// The first close, in the run's acts `a` of the life: unit `k` of slot `c` sent it, datagram `d`.
#[verifier::spinoff_prover]
proof fn lemma_late_found(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, i: int, c: ConnId, j: int, na: int, d: int, app: bool, code: u64) -> (k: int)
    requires
        run_told(h, cfg, run, units, ts),
        explained(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        close_sent_at(h, led_of(run, units, i).0.ls[j].acts, na, d, app, code),
    ensures
        0 <= k < i && stays(run, c, k, i),
        units[k] is Transmit && units[k]->slot == c,
        run[k].slots[c].q.h3s.conn.v_out_log().len() <= d < run[k + 1].slots[c].q.h3s.conn.v_out_log().len(),
        first_choice(run[k + 1].slots[c].q.h3s.conn, d, app, code),
        time_of(h, led_of(run, units, i).0.ls[j].acts.take(na)) == run[k].last_now,
{
    hide(server_ok_run);
    hide(run_ok);
    let a = led_of(run, units, i).0.ls[j].acts;
    lemma_late_dgram(h, a, na, d);
    let k = lemma_late_sender(h, cfg, run, units, i, c, j, d);
    lemma_late_lives(h, cfg, run, units, ts, k, i, c, j);
    let (b0, b) = (led_of(run, units, k).0.ls[j].acts, led_of(run, units, k + 1).0.ls[j].acts);
    assert(sent_log(run[k].slots[c].q).len() == run[k].slots[c].q.h3s.conn.v_out_log().len());
    assert(sent_log(run[k + 1].slots[c].q).len() == run[k + 1].slots[c].q.h3s.conn.v_out_log().len());
    lemma_late_index(a, b0, b, na, d);
    lemma_turn_step(h, cfg, run, units, ts, k, c, j, na);
    assert(b[na] == a[na]) by {
        assert(a.take(b.len() as int)[na] == b[na]);
    }
    assert(a.take(na) =~= b.take(na)) by {
        assert(a.take(b.len() as int) =~= b);
    }
    lemma_late_choice(h, run[k + 1].slots[c].q, a, b, na, d, app, code);
    k
}

/// Datagram `d` of the run's acts is the one act `na` sent.
proof fn lemma_late_dgram(h: Seq<Ev>, a: Seq<Act>, na: int, d: int)
    requires
        0 <= na < a.len() && a[na] is Sent,
        d == sents(a.take(na)).len(),
    ensures
        0 <= d < sents(a).len(),
        sents(a)[d] == a[na]->Sent_ps,
{
    let t = a.take(na + 1);
    assert(t.drop_last() =~= a.take(na));
    assert(t.last() == a[na]);
    assert(sents(t) == sents(a.take(na)).push(a[na]->Sent_ps));
    assert(t.is_prefix_of(a)) by {
        assert(a.take(t.len() as int) =~= t);
    }
    lemma_sents_in(t, a);
    assert(sents(a).take(sents(t).len() as int)[d] == sents(a)[d]);
}

/// The views between which datagram `d` appeared stand on either side of act `na`.
proof fn lemma_late_index(a: Seq<Act>, b0: Seq<Act>, b: Seq<Act>, na: int, d: int)
    requires
        b0.is_prefix_of(a),
        b.is_prefix_of(a),
        0 <= na < a.len() && a[na] is Sent,
        d == sents(a.take(na)).len(),
        sents(b0).len() <= d < sents(b).len(),
    ensures
        b0.len() <= na < b.len(),
{
    if b0.len() > na {
        let t = a.take(na + 1);
        assert(t.drop_last() =~= a.take(na));
        assert(t.last() == a[na]);
        assert(t.is_prefix_of(b0)) by {
            assert(b0.take(t.len() as int) =~= t) by {
                assert(a.take(b0.len() as int) =~= b0);
            }
        }
        lemma_sents_in(t, b0);
    }
    if b.len() <= na {
        assert(b.is_prefix_of(a.take(na))) by {
            assert(a.take(na).take(b.len() as int) =~= b) by {
                assert(a.take(b.len() as int) =~= b);
            }
        }
        lemma_sents_in(b, a.take(na));
    }
}

/// The datagram is the first with a close, one of choice.
#[verifier::spinoff_prover]
proof fn lemma_late_choice(h: Seq<Ev>, q: SpecQuicServer, a: Seq<Act>, b: Seq<Act>, na: int, d: int, app: bool, code: u64)
    requires
        close_sent_at(h, a, na, d, app, code),
        b.is_prefix_of(a),
        na < b.len(),
        sent_log(q) == sents(b),
        d < sents(b).len(),
    ensures
        first_choice(q.h3s.conn, d, app, code),
{
    let ps = a[na]->Sent_ps;
    lemma_late_dgram(h, a, na, d);
    lemma_sents_in(b, a);
    assert(sents(a).take(sents(b).len() as int)[d] == sents(a)[d]);
    let out = q.h3s.conn.v_out_log();
    assert(sent_log(q)[d] == out[d].packets);
    assert(out[d].packets == ps);
    let t = a.take(na + 1);
    assert(t.drop_last() =~= a.take(na));
    assert(t.last() == a[na]);
    assert(last_close(frames_of(0, arbitrary(), ps)) == Some((app, code)));
    assert forall|v: int| 0 <= v < d implies !closes_it(#[trigger] out[v]) by {
        if closes_it(out[v]) {
            let p = a.take(na);
            assert(p.is_prefix_of(a)) by {
                assert(a.take(p.len() as int) =~= p);
            }
            lemma_sents_in(p, a);
            assert(sents(a).take(sents(p).len() as int)[v] == sents(p)[v]);
            assert(sents(a).take(sents(b).len() as int)[v] == sents(a)[v]);
            assert(sent_log(q)[v] == out[v].packets);
            lemma_close_sent(h, p, v);
        }
    }
    assert(first_choice(q.h3s.conn, d, app, code)) by {
        reveal(first_choice);
    }
}

/// `late_at`'s close, in the run's acts.
#[verifier::spinoff_prover]
proof fn lemma_late_in_run(h: Seq<Ev>, a: Seq<Act>, e: Seq<Act>, n: int) -> (r: (int, int, bool, u64))
    requires
        strip(a) == strip(e),
        starts(a) && starts(e),
        0 <= n < e.len() && e[n] is Sent,
        closed_by_us(h, e.take(n)) is None,
        closed_by_us(h, e.take(n + 1)) matches Some(x) && by_choice(x.0, x.1),
    ensures
        close_sent_at(h, a, r.0, r.1, r.2, r.3),
        time_of(h, a.take(r.0)) == time_of(h, e.take(n + 1)),
{
    let na = lemma_place(a, e, n);
    let (p, q) = (a.take(na), e.take(n));
    lemma_blind_closed(h, p);
    lemma_blind_closed(h, q);
    let (s, t) = (a.take(na + 1), e.take(n + 1));
    assert(s.drop_last() =~= p && t.drop_last() =~= q);
    assert(s.last() == a[na] && t.last() == e[n]);
    assert(a[na] == e[n]);
    lemma_starts_take(a, na);
    lemma_starts_take(e, n);
    lemma_blind(h, p);
    lemma_blind(h, q);
    let x = closed_by_us(h, t)->Some_0;
    (na, sents(p).len() as int, x.0, x.1)
}

#[verifier::spinoff_prover]
pub proof fn lemma_gone_late(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, ls[j]),
        closed_late(h, cfg, ls[j], ls[j].acts.drop_last()),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    crate::moves::lemma_run_len(h, cfg, run, units);
    let z = ls[j];
    let e = z.acts.drop_last();
    let (v, n) = choose|v: int, n: int| #[trigger] late_at(h, cfg, z, e, v, n);
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    if time_of(h, e.take(n + 1)) + kept_for(h, cfg, z, e.take(n + 1), false) > time_of(h, e) {
        lemma_late_waits(h, cfg, run, units, ts, ls, j, x, i, c, v, n);
    }
    lemma_late_life(h, cfg, z, v, n, x);
}

/// Kept for less than the acts say: the connection's wait for the client had run out.
#[verifier::spinoff_prover]
proof fn lemma_late_waits(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, v: int, n: int)
    requires
        crate::gone_lift::lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= j < ts.len(),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
        late_at(h, cfg, ls[j], ls[j].acts.drop_last(), v, n),
        ({
            let e = ls[j].acts.drop_last();
            time_of(h, e.take(n + 1)) + kept_for(h, cfg, ls[j], e.take(n + 1), false) > time_of(h, e)
        }),
    ensures
        exists|w: int| #[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), w),
{
    hide(server_ok_run);
    reveal(crate::gone_lift::lift_from);
    let z = ls[j];
    let e = z.acts.drop_last();
    let a = led_of(run, units, i).0.ls[j].acts;
    assert(a == ts[j].acts.drop_last());
    assert(strip(a) == strip(e) && starts(a) && starts(e));
    assert(run_told(h, cfg, run, units, ts));
    assert(explained(h, cfg, run, units) && server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
        reveal(explained);
    }
    let va = lemma_spoke_blind(a, e, v);
    let m = lemma_late_ends(h, cfg, run, units, i, c, j, va);
    lemma_late_ended(h, cfg, run, units, i, c, j, va, m);
    assert(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open) by {
        reveal(late_end_unit);
    }
    let f = lemma_late_then(h, cfg, run, units, ts, ls, m, i, c, j, va, v, n, x);
    let (na, d, app, code) = lemma_late_in_run(h, a, e, n);
    let k = lemma_late_found(h, cfg, run, units, ts, i, c, j, na, d, app, code);
    let s = lemma_late_long(h, cfg, run, units, z, f, m, i, k, c, d, app, code, x);
    lemma_why_blind(h, a, e, 0);
    let y = since_to(run, units, i, c, Some(late_end(run, k, s)), None);
    lemma_why_till(h, cfg, run, units, ts, i, c, a, y, late_end(run, k, s));
    assert(!(late_end(run, k, s) <= run[i].last_now));
    assert(!(exists|g: PacketKind| #[trigger] count_of(pkts(h, a), g) >= spent_count(g)));
    assert(!asked_ever(h, a));
    let w = choose|w: int| #[trigger] timed_slot(run, units, w, i, c);
    crate::gone_first::lemma_took_timed(h, cfg, run, units, ts, ls, j, x, i, c, w);
}

/// Only a `transmit` of its own slot adds to what a connection has sent.
#[verifier::spinoff_prover]
proof fn lemma_quiet_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        !(units[k] is Transmit && units[k]->slot == c),
    ensures
        sent_log(run[k + 1].slots[c].q) == sent_log(run[k].slots[c].q),
{
    hide(server_ok_run);
    hide(unit_ok);
    hide(unit_turn);
    lemma_unit_of(h, cfg, run, units, k);
    lemma_told_at(h, cfg, run, units, k, c);
    lemma_unit_sent(run[k], units[k], run[k + 1], led_of(run, units, k).0, c);
}

/// What the lives say was sent, at view `k`.
#[verifier::spinoff_prover]
proof fn lemma_told_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
    ensures
        run[k].hist.len() > 0 && run[k].hist[0] is Start && crate::outs::sends_told(run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    assert(k > 0 && run[0].slots =~= Map::empty()) by {
        reveal(server_ok_run);
    }
    crate::wrote::lemma_led_grown(h, cfg, run, units, k - 1);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
}

/// ... of one unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_sent(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.len() > 0 && old.hist[0] is Start,
        crate::outs::sends_told(old, w),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u is Transmit && u->slot == c),
    ensures
        sent_log(new.slots[c].q) == sent_log(old.slots[c].q),
{
    if u is Transmit {
        lemma_other_sent(old, u, new, c);
    } else {
        let w2 = lemma_told_moved(old, u, new, w);
        assert(logs_same(old, new));
    }
}

/// Another slot's `transmit`.
proof fn lemma_other_sent(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Transmit && u->slot != c,
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        new.slots[c] == old.slots[c],
{
    assert(sent_ok(old, u->slot, u->Transmit_now, new));
}

/// The same datagrams, the same closes.
proof fn lemma_same_sent(a: SpecQuicServer, b: SpecQuicServer)
    requires
        sent_log(a) == sent_log(b),
    ensures
        closed_sent(a.h3s.conn) ==> closed_sent(b.h3s.conn),
{
    if closed_sent(a.h3s.conn) {
        let n = choose|n: int| 0 <= n < a.h3s.conn.v_out_log().len() && closes_it(#[trigger] a.h3s.conn.v_out_log()[n]);
        assert(sent_log(a).len() == a.h3s.conn.v_out_log().len() && sent_log(b).len() == b.h3s.conn.v_out_log().len());
        assert(sent_log(a)[n] == a.h3s.conn.v_out_log()[n].packets);
        assert(sent_log(b)[n] == b.h3s.conn.v_out_log()[n].packets);
        assert(closes_it(b.h3s.conn.v_out_log()[n]));
    }
}


} // verus!
