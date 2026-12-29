//! The wait ends in time before the client's first Handshake packet too (RFC 9000 §8.1, RFC 9002 §6.2.1): by the probe timeout of the Initial and the
//! Handshake space, and at once for an Initial packet not acknowledged, while what came from the client's address leaves room (`home_first`).
#![allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
use vstd::prelude::*;

use crate::came_when::*;
use crate::cut_run::*;
use crate::exact::*;
use crate::fated::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_fired::*;
use crate::home_near::*;
use crate::home_pto::*;
use crate::home_rtt::*;
use crate::home_road::*;
use crate::home_tally::lemma_home_tally;
use crate::home_wait::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::resting::lemma_cut_home;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::wake::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api::ld_timer::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{loss_delay_spec, rec_flight, rtt_base, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_due::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::past;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
use quic::api_spec::ld_run::{LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::owed::{acked_since, acks_tied, answer_by};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gone::lemma_live_told;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
use vstd::arithmetic::power2::pow2;

#[cfg(verus_keep_ghost)]
use crate::home_first::*;
#[cfg(verus_keep_ghost)]
use crate::home_wake::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::road_early::*;

verus! {

/// With no loss time in a space in use, the timer has the probe timeout of `k`.
proof fn lemma_term_first(v: quic::api_spec::conn_api::SpecRecovery, e: LdEnv, k: PacketKind)
    requires
        !(k is OneRtt),
        v.loss_time[0] is None && v.loss_time[1] is None && !e.live[2],
        e.live[sp(k)] && !e.blocked[sp(k)] && rec_flight(v, k) && v.probes_owed[sp(k)] == 0,
        e.active == 0,
    ensures
        ld_term(v, e, k) matches Some(d) && d <= v.last_sent[sp(k)] + rtt_base(v.rtt[0], e.mad, k) * pow2(v.pto_count as nat),
{
    assert(rfc_loss_time(v, e, PacketKind::Initial) is None && rfc_loss_time(v, e, PacketKind::Handshake) is None && rfc_loss_time(v, e, PacketKind::OneRtt)
        is None);
    lemma_shl_pow(rtt_base(v.rtt[0], e.mad, k), v.pto_count as nat);
}

/// What a wait finds of the slot.
proof fn lemma_waits(s: SpecServer, c: ConnId, until: Option<u64>)
    requires
        crate::settled::slot_waited(s, c, until),
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        slot_waits(s.slots[c].q),
{
    reveal(crate::settled::slot_waited);
    reveal(crate::settled::owes_none);
    assert(crate::settled::owes_none(s.slots[c].q));
    lemma_unfold_v_phase_spec(s.slots[c].q.h3s.conn);
}

/// No loss time is set in the Handshake space, no packet of which came, nor in the Initial one if no ACK frame named a packet there.
#[verifier::spinoff_prover]
proof fn lemma_first_calm(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].hist == h,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        run[k].slots.contains_key(c),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        !discarded(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], PacketKind::Initial),
    ensures
        ({
            let (l, a) = (ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
            let s = run[k].slots[c].q.h3s.conn.ld.now_state();
            &&& s.v.loss_time[1] is None
            &&& unpassed(h, cfg, l, a, PacketKind::Initial) ==> s.v.loss_time[0] is None
        }),
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k]);
    let j = w.who[c];
    let (l, a, r) = (ls[j], whole_of(run, units, k)[j], s.slots[c].q.h3s.conn.ld);
    lemma_home_upto(h, cfg, ls, run, units, k, x);
    crate::home_run::lemma_slot_zero();
    assert(crate::home_run::home_slot(h, cfg, l, s.slots[c], a, s.last_now, x)) by {
        reveal(home_at);
    }
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    assert(ld_ok(r)) by {
        reveal(seen_all);
        reveal(stands);
    }
    if top_named(frames_in(h, a), PacketKind::Handshake) is Some {
        crate::home_tally::lemma_named_open(h, a, PacketKind::Handshake);
        let pn = choose|pn: u64| #[trigger] was_opened(a, PacketKind::Handshake, pn);
        assert(false);
    }
    lemma_unnamed(h, cfg, l, s.slots[c], a, s.last_now, x, PacketKind::Handshake);
    if unpassed(h, cfg, l, a, PacketKind::Initial) {
        lemma_unpassed(h, cfg, l, s.slots[c], a, s.last_now, x, PacketKind::Initial);
    }
}

/// `first_pto_at`, of the space `k`.
#[verifier::opaque]
spec fn first_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, k: PacketKind) -> bool {
    &&& pto_at(h, cfg, l, a, k) == Some(t) && early(h, cfg, l, a, Duty::Probe(k, 0))
    &&& unpassed(h, cfg, l, a, PacketKind::Initial) || aged_by(h, cfg, l, a, PacketKind::Initial, t)
}

proof fn lemma_first_pick(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> (k: PacketKind)
    requires
        first_pto_at(h, cfg, l, a, t),
    ensures
        first_of(h, cfg, l, a, t, k),
{
    reveal(first_of);
    choose|k: PacketKind| #[trigger] pto_at(h, cfg, l, a, k) == Some(t) && early(h, cfg, l, a, Duty::Probe(k, 0))
}

proof fn lemma_first_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, k: PacketKind)
    requires
        first_of(h, cfg, l, a, t, k),
    ensures
        early(h, cfg, l, a, Duty::Probe(k, 0)),
        !(k is OneRtt),
        !hs_complete(h, cfg, l, a) && !discarded(h, cfg, l, a, PacketKind::Initial),
{
    reveal(first_of);
}

/// The wait ended by the probe timeout of `kd`.
#[verifier::spinoff_prover]
proof fn lemma_first_pto_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, until: Option<u64>, t: int, kd: PacketKind)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].hist == h,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        crate::settled::slot_waited(run[k], c, until),
        run[k].slots.contains_key(c),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        first_of(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], t, kd),
        t < u64::MAX,
    ensures
        until matches Some(u) && u <= t,
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k]);
    let j = w.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], s.slots[c].q);
    lemma_first_is(h, cfg, l, a, t, kd);
    lemma_waits(s, c, until);
    lemma_first_free(h, cfg, ls, run, units, k, c, x, kd);
    lemma_first_calm(h, cfg, ls, run, units, k, c, x);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    assert(q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, a).1)) by {
        lemma_read_seen(h, cfg, run, units, k);
        lemma_view_in(h, cfg, run, units, k);
        lemma_view_mad(h, cfg, s, w, whole_of(run, units, k), ls, c, x);
    }
    lemma_first_timer(h, cfg, l, a, s, c, until, x, kd, t);
}

/// The wait ended by the probe timeout of either space.
#[verifier::spinoff_prover]
pub proof fn lemma_first_pto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, until: Option<u64>, t: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].hist == h,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        crate::settled::slot_waited(run[k], c, until),
        run[k].slots.contains_key(c),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        first_pto_at(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], t),
        t < u64::MAX,
    ensures
        until matches Some(u) && u <= t,
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let kd = lemma_first_pick(h, cfg, ls[j], whole_of(run, units, k)[j], t);
    lemma_first_pto_of(h, cfg, ls, run, units, k, c, x, until, t, kd);
}

#[verifier::spinoff_prover]
proof fn lemma_first_timer(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecServer, c: ConnId, until: Option<u64>, x: Addr, k: PacketKind, t: int)
    requires
        crate::settled::slot_waited(s, c, until),
        s.slots.contains_key(c),
        crate::dropped::slot_sound(s.slots[c].q),
        seen_all(h, cfg, l, a, s.slots[c].q.h3s.conn.ld, s.slots[c].addrs, x),
        first_of(h, cfg, l, a, t, k),
        t < u64::MAX,
        ({
            let (v, r) = (s.slots[c].q.h3s.conn, s.slots[c].q.h3s.conn.ld.now_state());
            &&& v.v_phase_spec() is Open && v.paths.paths.active_spec() == 0
            &&& !given_up(r, PacketKind::Initial) && !given_up(r, PacketKind::Handshake) && !(s.slots[c].q.tls.hs.phase is Complete)
            &&& r.v.probes_owed[sp(k)] == 0 && !v.v_pto_blocked_spec(k)
            &&& r.v.loss_time[1] is None && (unpassed(h, cfg, l, a, PacketKind::Initial) ==> r.v.loss_time[0] is None)
            &&& v.v_peer_mad_spec() == their_mad(tls(h, cfg, l, a).1)
        }),
    ensures
        until matches Some(u) && u <= t,
{
    lemma_first_is(h, cfg, l, a, t, k);
    reveal(first_of);
    let i = PacketKind::Initial;
    let v = s.slots[c].q.h3s.conn;
    crate::home_run::lemma_slot_zero();
    lemma_reads(s.slots[c].q);
    let (e, r) = (v.v_ld_env(), v.ld.now_state().v);
    assert(e.live[sp(i)] && e.live[sp(PacketKind::Handshake)] && !e.live[sp(PacketKind::OneRtt)]);
    if r.loss_time[0] is Some {
        lemma_first_lost(h, cfg, l, a, s, c, until, x, t);
    } else {
        lemma_probe_by(h, cfg, l, a, v.ld, s.slots[c].addrs, x, k, t);
        lemma_part_by(s, c, until, k);
        assert(ld_ok(v.ld)) by {
            reveal(seen_all);
            reveal(stands);
        }
        lemma_in_flight(v.ld, k);
        lemma_term_first(r, e, k);
    }
}

/// A loss time of the Initial space that is set is no later than `t`.
#[verifier::spinoff_prover]
proof fn lemma_first_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecServer, c: ConnId, until: Option<u64>, x: Addr, t: int)
    requires
        crate::settled::slot_waited(s, c, until),
        s.slots.contains_key(c),
        crate::dropped::slot_sound(s.slots[c].q),
        seen_all(h, cfg, l, a, s.slots[c].q.h3s.conn.ld, s.slots[c].addrs, x),
        t < u64::MAX,
        ({
            let (v, r) = (s.slots[c].q.h3s.conn, s.slots[c].q.h3s.conn.ld.now_state());
            let i = PacketKind::Initial;
            &&& v.v_phase_spec() is Open && v.v_ld_env().live[sp(i)] && !v.v_ld_env().live[sp(PacketKind::OneRtt)]
            &&& r.v.loss_time[0] is Some
            &&& aged_by(h, cfg, l, a, i, t)
        }),
    ensures
        until matches Some(u) && u <= t,
{
    let i = PacketKind::Initial;
    let v = s.slots[c].q.h3s.conn;
    lemma_reads(s.slots[c].q);
    let (e, r) = (v.v_ld_env(), v.ld.now_state().v);
    lemma_aged_near(h, cfg, l, a, v.ld, s.slots[c].addrs, x, i, t);
    lemma_part_by(s, c, until, i);
    assert(rfc_loss_time(r, e, i) == r.loss_time[0]);
}

/// And by the time an Initial packet came that is not acknowledged.
#[verifier::spinoff_prover]
pub proof fn lemma_first_ack(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, until: Option<u64>, t: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].hist == h,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        crate::settled::slot_waited(run[k], c, until),
        run[k].slots.contains_key(c),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        first_ack_by(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], t),
        t < u64::MAX,
    ensures
        until matches Some(u) && u <= t,
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k]);
    let j = w.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], s.slots[c].q);
    let i = choose|i: int| 0 < i < a.len() && #[trigger] unacked(h, cfg, l, a, i) && a[i]->Opened_p.kind is Initial && t == time_of(h, a.take(i));
    lemma_waits(s, c, until);
    lemma_first_free(h, cfg, ls, run, units, k, c, x, PacketKind::Initial);
    let m = lemma_view_unacked(h, cfg, ls, run, units, k, c, PacketKind::Initial, i);
    lemma_first_ack_part(s, c, until, m);
}

#[verifier::spinoff_prover]
proof fn lemma_first_ack_part(s: SpecServer, c: ConnId, until: Option<u64>, j: int)
    requires
        crate::settled::slot_waited(s, c, until),
        s.slots.contains_key(c),
        crate::dropped::slot_sound(s.slots[c].q),
        ({
            let v = s.slots[c].q.h3s.conn;
            &&& v.v_phase_spec() is Open && early_road(v) && may_seal(v, PacketKind::Initial)
            &&& 0 <= j < v.rx_log.len() && v.rx_log[j].p.kind is Initial && quic::payload::frames_elicit(v.rx_log[j].p.frames)
            &&& !acked_since(v.out_log, v.rx_log[j].sent, PacketKind::Initial, v.rx_log[j].p.pn)
        }),
    ensures
        until matches Some(u) && u <= s.slots[c].q.h3s.conn.rx_log[j].now,
{
    let v = s.slots[c].q.h3s.conn;
    let r = timer_of(s, c);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_timers_cover(v, r);
    assert(armed(s, c) && (timer_of(s, c) matches Some(t) ==> until matches Some(u) && u <= t)) by {
        reveal(crate::settled::slot_waited);
    }
    lemma_sound_told(s.slots[c].q);
    assert(quic::api::conn::conn_inv(v) && acks_tied(v)) by {
        reveal(crate::dropped::slot_sound);
    }
    lemma_early_ack_timed(v, j);
    assert(v.v_ack_term(PacketKind::Initial) is Some);
    assert(r matches Some(t) ==> until matches Some(u) && u <= t);
}

} // verus!
