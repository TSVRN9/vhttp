//! A close of choice that is first sent after the connection ended (the amplification limit of §8.1 held it back): the closing period restarts at
//! the `transmit` that sends it (`lifecycle::restart_at`), so the connection is kept three PTOs from then (RFC 9000 §10.2, "at least").
//! docs/rca/2026-12-29-late-held-close-deadline.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::dropped::slot_sound;
use crate::exact::led_of;
use crate::credit::lemma_params_same;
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
use crate::units_g::qsg_needs::lemma_qsg_paths;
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
/// did while open was to send, at act `v`; nothing was heard after that, and nothing had ended the connection before. The client's transport
/// parameters had come by then, and no other ground of a drop is there.
pub open spec fn late_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: int, n: int) -> bool {
    &&& 0 <= v < n < a.len() && a[v] is Sent && live_act(a[v]) && !works_on(a, v + 1)
    &&& forall|t: int| v < t < a.len() ==> !heard_act(#[trigger] a[t])
    &&& a[n] is Sent && closed_by_us(h, a.take(n)) is None
    &&& closed_by_us(h, a.take(n + 1)) matches Some(x) && by_choice(x.0, x.1)
    &&& forall|i: int| 0 <= i <= n ==> !ending(h, cfg, l, #[trigger] a.take(i + 0))
    &&& peer_params(tls(h, cfg, l, a.take(v)).1) is Some
    &&& !asked_ever(h, a) && forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
}

/// `a` is such a history.
pub open spec fn closed_late(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|v: int, n: int| #[trigger] late_at(h, cfg, l, a, v, n)
}

// =====================================================================================================================
// What TLS was told stays
// =====================================================================================================================

proof fn lemma_params_more(x: Seq<SpecTlsEvent>, y: Seq<SpecTlsEvent>)
    requires
        peer_params(x) is Some,
    ensures
        peer_params(x + y) is Some,
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        assert((x + y).drop_last() =~= x + y.drop_last());
        lemma_params_more(x, y.drop_last());
    }
}

/// The client's transport parameters, once they came, stand in any longer history.
#[verifier::spinoff_prover]
proof fn lemma_params_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int)
    requires
        0 <= i <= a.len(),
        peer_params(tls(h, cfg, l, a.take(i)).1) is Some,
    ensures
        peer_params(tls(h, cfg, l, a).1) is Some,
    decreases a.len(),
{
    hide(spec_on_crypto);
    if i == a.len() {
        assert(a.take(i) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.take(i) =~= a.take(i));
        lemma_params_on(h, cfg, l, b, i);
        let (s, ev, stop) = tls(h, cfg, l, b);
        if let Act::Tls { level, data, rand } = a.last() {
            if stop is None {
                if let (s2, Ok(e)) = spec_on_crypto(cfg.chains, l.tp, s, level, data, tls_rand(h, rand)) {
                    lemma_params_more(ev, e);
                }
            }
        }
    }
}

/// ... and on a connection that is open, the client's parameters have reached it.
#[verifier::spinoff_prover]
proof fn lemma_their_tp_there(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, fs: Seq<Seq<Act>>, ls: Seq<Life>, c: ConnId, x: Addr)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        tps_as(w, ls),
        w.who.contains_key(c),
        crate::dropped::slot_sound(s.slots[c].q),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w, w.who[c], x),
        peer_params(tls(h, cfg, ls[w.who[c]], fs[w.who[c]]).1) is Some,
    ensures
        s.slots[c].q.h3s.conn.hs.peer_tp is Some,
{
    let j = w.who[c];
    let (q, l) = (s.slots[c].q, ls[j]);
    assert(0 <= j < w.ls.len() && l.tp == w.ls[j].tp);
    assert(homebody(h, w.ls[j].acts, x)) by {
        reveal(stayed);
    }
    lemma_before_unit(h, cfg, l, s, w, fs, c, x);
    assert(slot_told(s.hist, s.cfg, w.ls[j], q)) by {
        reveal(heard_ok);
    }
    assert(tls(h, cfg, l, fs[j]).1 == answers(q.log) && quictls::api_spec::qs_tls::params_ok(q.log, q.tls)) by {
        reveal(quictls::api_spec::qs_tls::ran_ok);
    }
    lemma_params_same(answers(q.log));
    lemma_sound_told(q);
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
        conn_ld_ok(run[k].slots[c].q.h3s.conn),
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
        conn_ld_ok(run[k].slots[c].q.h3s.conn),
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
        s.q.h3s.conn.hs.peer_tp is Some,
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
    assert(n.v_peer_mad_spec() == a.v_peer_mad_spec()) by {
        lemma_unfold_v_peer_mad_spec(a);
        lemma_unfold_v_peer_mad_spec(n);
    }
    let mad = n.v_peer_mad_spec();
    assert(mad == their_mad(tls(h, cfg, l, f).1)) by {
        reveal(quictls::api_spec::qs_gone::timer_told);
    }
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

} // verus!
