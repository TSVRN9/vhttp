//! The server wakes in time for loss recovery (RFC 9002 §6.1.2, §6.2; `master::timer_at`): no wait goes past the time at which a packet that
//! an acknowledged one passed is lost, nor past the 1-RTT probe timeout, nor past our max_ack_delay for a 1-RTT packet not yet
//! acknowledged (`lemma_woken_at`). The connection's timer covers recovery's own
//! times (`v_timers_cover`); `home_pto` and `home_near` say that those are the acts'.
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

verus! {

/// The wait ended by each such time.
#[verifier::opaque]
pub open spec fn woken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>) -> bool {
    forall|t: int| #[trigger] timer_at(h, cfg, l, a, t) ==> (until matches Some(u) && u <= t)
}

pub proof fn lemma_wake_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, t: int)
    requires
        woken(h, cfg, l, a, until),
        timer_at(h, cfg, l, a, t),
    ensures
        !owes(h, cfg, l, a, until, Duty::Wake(t)),
{
    reveal(woken);
}

// =====================================================================================================================
// Recovery's loss time is the acts'
// =====================================================================================================================

/// Of a connection that never left `x`, the threshold that `loss_wait` keeps is `span`'s.
proof fn lemma_span_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, x: Addr)
    requires
        homebody(h, a, x),
        a.len() > 0 ==> a[0] is Opened || a[0] is Refused,
    ensures
        loss_wait(h, cfg, l, a, k) matches Some((_, d)) ==> span(h, cfg, l, a, k, x) == Some(d),
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        assert(homebody(h, q, x)) by {
            reveal(homebody);
            assert forall|i: int| 0 <= i < q.len() implies home_act(h, #[trigger] q[i], x) by {
                assert(q[i] == a[i]);
            }
        }
        lemma_home_path(h, cfg, l, a, x);
        if q.len() > 0 {
            assert(q[0] == a[0]);
            lemma_home_path(h, cfg, l, q, x);
        } else {
            assert(pkts(h, q).len() == 0);
            assert(!has_news(h, cfg, l, a, k));
        }
        lemma_span_is(h, cfg, l, q, k, x);
    }
}

/// What a view says of the loss times, in the acts' words.
proof fn lemma_near_wait(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind)
    requires
        seen_all(h, cfg, l, a, r, m, x),
    ensures
        loss_wait(h, cfg, l, a, k) matches Some((_, d)) ==> near(r.now_state(), k, d),
{
    reveal(seen_all);
    assert(homebody(h, a, x) && a.len() > 0 && (a[0] is Opened || a[0] is Refused)) by {
        reveal(stands);
    }
    lemma_span_is(h, cfg, l, a, k, x);
    reveal(nears);
    assert(nears_in(h, cfg, l, a, r.now_state(), x, k));
}

/// A packet of `k` that counts and is outstanding is in flight, and the loss time, if one is set, is no later than it allows.
proof fn lemma_near_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, i: int) -> (w: int)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        0 <= i < pkts(h, a).len(),
        pkts(h, a)[i].counts,
        outstanding(h, cfg, l, a, pkts(h, a)[i]),
    ensures
        ({
            let (y, s) = (pkts(h, a)[i], r.now_state());
            &&& !given_up(s, y.k)
            &&& 0 <= w < s.fl[sp(y.k)].len() && s.fl[sp(y.k)][w].pn == y.pn
            &&& loss_wait(h, cfg, l, a, y.k) matches Some((_, d)) ==> (s.v.loss_time[sp(y.k)] matches Some(u) ==> u <= y.time + d)
        }),
{
    let (y, s, n) = (pkts(h, a)[i], r.now_state(), r.steps.len() as int);
    let k = y.k;
    crate::home_run::lemma_slot_zero();
    assert(stands(h, a, r, n, m, 0, x) && discarded(h, cfg, l, a, k) == given_up(s, k)) by {
        reveal(seen_all);
    }
    lemma_aloft_is(h, a, r, n, m, 0, x, k, i);
    lemma_near_wait(h, cfg, l, a, r, m, x, k);
    choose|w: int| 0 <= w < s.fl[sp(k)].len() && rec_is(#[trigger] s.fl[sp(k)][w], y, 0)
}

/// A packet is lost at `t`: recovery's loss time of its space, in use, is set and no later.
proof fn lemma_lost_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, t: int) -> (k: PacketKind)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        lost_at(h, cfg, l, a, t),
    ensures
        !given_up(r.now_state(), k),
        k is OneRtt ==> hs_complete(h, cfg, l, a),
        r.now_state().v.loss_time[sp(k)] matches Some(u) && u <= t,
{
    let (xs, s) = (pkts(h, a), r.now_state());
    let i = choose|i: int| 0 <= i < xs.len() && #[trigger] xs[i].counts && outstanding(h, cfg, l, a, xs[i]) && (loss_wait(h, cfg, l, a, xs[i].k)
        matches Some((v, d)) && xs[i].pn < v && t == xs[i].time + d);
    let k = xs[i].k;
    let w = lemma_near_open(h, cfg, l, a, r, m, x, i);
    let v = (loss_wait(h, cfg, l, a, k)->0).0;
    assert(past(s, k, v)) by {
        reveal(seen_all);
        reveal(crate::home_wait::waits);
        assert(waits_in(h, cfg, l, a, s, k));
    }
    assert(s.la[sp(k)] is Some);
    assert(k is OneRtt ==> hs_complete(h, cfg, l, a)) by {
        reveal(seen_all);
    }
    k
}

/// A loss time set for `k` is no later than a packet in flight that is as old as the threshold allows.
pub proof fn lemma_aged_near(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind, t: int)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        aged_by(h, cfg, l, a, k, t),
    ensures
        r.now_state().v.loss_time[sp(k)] matches Some(u) ==> u <= t,
{
    let i = choose|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == k && pkts(h, a)[i].counts && outstanding(h, cfg, l, a, pkts(h, a)[i])
        && pkts(h, a)[i].time + (loss_wait(h, cfg, l, a, k)->0).1 <= t;
    let w = lemma_near_open(h, cfg, l, a, r, m, x, i);
}

/// None is set in a space that no ACK frame named a packet of.
pub proof fn lemma_unnamed(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, now: u64, x: Addr, k: PacketKind)
    requires
        crate::home_run::home_slot(h, cfg, l, s, a, now, x),
        ld_ok(s.q.h3s.conn.ld),
        top_named(frames_in(h, a), k) is None,
    ensures
        s.q.h3s.conn.ld.now_state().v.loss_time[sp(k)] is None,
{
    let r = s.q.h3s.conn.ld;
    lemma_heard_first(r, r.steps.len() as int, k);
    assert(r.now_state().la[sp(k)] == top_named(frames_in(h, a), k)) by {
        reveal(crate::home_run::home_slot);
        reveal(sync);
    }
}

/// None is set in a space where no packet in flight was passed by an acknowledged one: recovery's loss time is that of a packet still in
/// flight (`conn_ld_ok`).
pub proof fn lemma_unpassed(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, now: u64, x: Addr, k: PacketKind)
    requires
        crate::home_run::home_slot(h, cfg, l, s, a, now, x),
        seen_all(h, cfg, l, a, s.q.h3s.conn.ld, s.addrs, x),
        crate::dropped::slot_sound(s.q),
        unpassed(h, cfg, l, a, k),
    ensures
        s.q.h3s.conn.ld.now_state().v.loss_time[sp(k)] is None,
{
    reveal(unpassed);
    let v = s.q.h3s.conn;
    let (r, m) = (v.ld, s.addrs);
    let (z, n) = (r.now_state(), r.steps.len() as int);
    if z.v.loss_time[sp(k)] is Some {
        assert(quic::api::conn::conn_inv(v)) by {
            reveal(crate::dropped::slot_sound);
        }
        assert(quic::conn::passed_head(z, k)) by {
            reveal(quic::conn::conn_ld_ok);
        }
        crate::home_run::lemma_slot_zero();
        assert(stands(h, a, r, n, m, 0, x) && discarded(h, cfg, l, a, k) == given_up(z, k)) by {
            reveal(seen_all);
        }
        assert(ld_ok(r)) by {
            reveal(stands);
        }
        quic::api_spec::ld_late::lemma_flight_live(r, n, k);
        lemma_aloft_from(h, a, r, n, m, 0, x, k, 0);
        let xs = pkts(h, a);
        let j = choose|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].counts && rec_is(z.fl[sp(k)][0], xs[j], 0);
        lemma_aloft_is(h, a, r, n, m, 0, x, k, j);
        assert(aloft(z.fl[sp(k)], xs[j], 0)) by {
            assert(rec_is(z.fl[sp(k)][0], xs[j], 0));
        }
        assert(outstanding(h, cfg, l, a, xs[j]));
        assert(z.la[sp(k)] == top_named(frames_in(h, a), k)) by {
            reveal(crate::home_run::home_slot);
            reveal(sync);
        }
        assert(false);
    }
}

/// The probe timeout of `k` expires at `t`: a loss time of the space is no later, or none is set and `t` is recovery's own.
pub proof fn lemma_probe_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind, t: int)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        pto_at(h, cfg, l, a, k) == Some(t),
        r.now_state().v.loss_time[sp(k)] is None || aged_by(h, cfg, l, a, k, t),
    ensures
        ({
            let s = r.now_state();
            &&& s.fl[sp(k)].len() > 0
            &&& match s.v.loss_time[sp(k)] {
                Some(u) => u <= t,
                None => t == probe_at(s, k, their_mad(tls(h, cfg, l, a).1)),
            }
        }),
{
    lemma_pto_is(h, cfg, l, a, r, m, x, k);
    if aged_by(h, cfg, l, a, k, t) {
        lemma_aged_near(h, cfg, l, a, r, m, x, k, t);
    }
}

// =====================================================================================================================
// The timer covers it
// =====================================================================================================================

/// The wait ended by each space's part of the loss detection timer.
pub proof fn lemma_part_by(s: SpecServer, c: ConnId, until: Option<u64>, k: PacketKind)
    requires
        crate::settled::slot_waited(s, c, until),
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let v = s.slots[c].q.h3s.conn;
            &&& v.rs == Some(v.ld.now_state().v)
            &&& ld_term(v.ld.now_state().v, v.v_ld_env(), k) matches Some(d) ==> (until matches Some(u) && u <= d)
        }),
{
    let v = s.slots[c].q.h3s.conn;
    let r = timer_of(s, c);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_timers_cover(v, r);
    lemma_unfold_v_rs_term(v, k);
    assert(crate::settled::owes_none(s.slots[c].q) && armed(s, c) && (timer_of(s, c) matches Some(t) ==> until matches Some(u) && u <= t)) by {
        reveal(crate::settled::slot_waited);
        reveal(crate::settled::slot_flushed);
    }
    assert(v.rs == Some(v.ld.now_state().v)) by {
        reveal(crate::settled::owes_none);
    }
    assert(r matches Some(t) ==> until matches Some(u) && u <= t);
}

/// What the timer reads of the spaces, of an open connection whose invariants hold.
#[verifier::spinoff_prover]
pub proof fn lemma_reads(q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (e, s) = (q.h3s.conn.v_ld_env(), q.h3s.conn.ld.now_state());
            &&& forall|k: PacketKind| #[trigger] e.live[sp(k)] == if k is OneRtt { q.tls.hs.phase is Complete } else { !given_up(s, k) }
            &&& e.mad == q.h3s.conn.v_peer_mad_spec()
            &&& e.blocked[2] == q.h3s.conn.v_pto_blocked_spec(PacketKind::OneRtt)
            &&& e.blocked[1] == q.h3s.conn.v_pto_blocked_spec(PacketKind::Handshake)
            &&& e.blocked[0] == q.h3s.conn.v_pto_blocked_spec(PacketKind::Initial)
            &&& e.active == quic::api_spec::evict::path_slot(q.h3s.conn.paths.paths.active_spec())
        }),
{
    let v = q.h3s.conn;
    lemma_sound_told(q);
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(crate::dropped::slot_sound);
    }
    lemma_live_told(q);
    lemma_unfold_v_ld_env(v);
}

/// With no loss time in a space in use, the timer has its probe timeout.
proof fn lemma_term_pto(v: quic::api_spec::conn_api::SpecRecovery, e: LdEnv)
    requires
        !e.live[0] && !e.live[1],
        v.loss_time[2] is None,
        e.live[2] && !e.blocked[2] && rec_flight(v, PacketKind::OneRtt) && v.probes_owed[2] == 0,
        e.active == 0,
    ensures
        ld_term(v, e, PacketKind::OneRtt) matches Some(d) && d <= v.last_sent[2] + rtt_base(v.rtt[0], e.mad, PacketKind::OneRtt) * pow2(v.pto_count as nat),
{
    let k = PacketKind::OneRtt;
    assert(rfc_loss_time(v, e, PacketKind::Initial) is None && rfc_loss_time(v, e, PacketKind::Handshake) is None && rfc_loss_time(v, e, k) is None);
    let b = rtt_base(v.rtt[0], e.mad, k);
    lemma_shl_pow(b, v.pto_count as nat);
}

/// So of the Handshake space, the only one in use.
proof fn lemma_term_hs(v: quic::api_spec::conn_api::SpecRecovery, e: LdEnv)
    requires
        !e.live[0] && !e.live[2],
        v.loss_time[1] is None,
        e.live[1] && !e.blocked[1] && rec_flight(v, PacketKind::Handshake) && v.probes_owed[1] == 0,
        e.active == 0,
    ensures
        ld_term(v, e, PacketKind::Handshake) matches Some(d) && d <= v.last_sent[1] + rtt_base(v.rtt[0], e.mad, PacketKind::Handshake) * pow2(v.pto_count as nat),
{
    let k = PacketKind::Handshake;
    assert(rfc_loss_time(v, e, PacketKind::Initial) is None && rfc_loss_time(v, e, k) is None && rfc_loss_time(v, e, PacketKind::OneRtt) is None);
    let b = rtt_base(v.rtt[0], e.mad, k);
    lemma_shl_pow(b, v.pto_count as nat);
}

// =====================================================================================================================
// At a wait
// =====================================================================================================================

/// The Handshake space is the only one before 1-RTT in use, and its probe owed to nobody and held back by nothing.
pub open spec fn early_free(v: SpecConn) -> bool {
    &&& given_up(v.ld.now_state(), PacketKind::Initial) && !given_up(v.ld.now_state(), PacketKind::Handshake)
    &&& !v.v_pto_blocked_spec(PacketKind::Handshake) && v.ld.now_state().v.probes_owed[1] == 0
    &&& v.paths.paths.active_spec() == 0
}

/// What a slot tells at a wait, of the acts `a` that its life had.
#[verifier::opaque]
pub open spec fn slot_wakes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecServer, c: ConnId, until: Option<u64>, x: Addr) -> bool {
    let q = s.slots[c].q;
    let v = q.h3s.conn;
    &&& crate::settled::slot_waited(s, c, until) && s.slots.contains_key(c) && v.v_phase_spec() is Open && crate::dropped::slot_sound(q)
    &&& seen_all(h, cfg, l, a, v.ld, s.slots[c].addrs, x)
    &&& unpassed(h, cfg, l, a, PacketKind::OneRtt) ==> v.ld.now_state().v.loss_time[2] is None
    &&& unpassed(h, cfg, l, a, PacketKind::Handshake) ==> v.ld.now_state().v.loss_time[1] is None
    &&& under_way(h, cfg, l, a, Duty::Probe(PacketKind::Handshake, 0)) ==> early_free(v)
    &&& hs_complete(h, cfg, l, a) == (q.tls.hs.phase is Complete)
    &&& v.v_peer_mad_spec() == their_mad(tls(h, cfg, l, a).1)
    &&& hs_complete(h, cfg, l, a) ==> {
        &&& given_up(v.ld.now_state(), PacketKind::Initial) && given_up(v.ld.now_state(), PacketKind::Handshake)
        &&& !spent(h, cfg, l, a) ==> !v.v_pto_blocked_spec(PacketKind::OneRtt) && v.ld.now_state().v.probes_owed[2] == 0
        &&& v.paths.paths.active_spec() == 0
    }
}

#[verifier::spinoff_prover]
proof fn lemma_slot_loss(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecServer, c: ConnId, until: Option<u64>, x: Addr, t: int)
    requires
        slot_wakes(h, cfg, l, a, s, c, until, x),
        lost_at(h, cfg, l, a, t),
        t < u64::MAX,
    ensures
        until matches Some(u) && u <= t,
{
    reveal(slot_wakes);
    let v = s.slots[c].q.h3s.conn;
    let k = lemma_lost_by(h, cfg, l, a, v.ld, s.slots[c].addrs, x, t);
    lemma_part_by(s, c, until, k);
    lemma_reads(s.slots[c].q);
    let (e, r) = (v.v_ld_env(), v.ld.now_state().v);
    assert(e.live[sp(k)]);
    assert(rfc_loss_time(r, e, k) == r.loss_time[sp(k)]);
}

#[verifier::spinoff_prover]
proof fn lemma_slot_probe(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecServer, c: ConnId, until: Option<u64>, x: Addr, t: int)
    requires
        slot_wakes(h, cfg, l, a, s, c, until, x),
        pto_at(h, cfg, l, a, PacketKind::OneRtt) == Some(t),
        hs_complete(h, cfg, l, a) && !spent(h, cfg, l, a),
        unpassed(h, cfg, l, a, PacketKind::OneRtt) || aged_by(h, cfg, l, a, PacketKind::OneRtt, t),
        t < u64::MAX,
    ensures
        until matches Some(u) && u <= t,
{
    reveal(slot_wakes);
    let k = PacketKind::OneRtt;
    let v = s.slots[c].q.h3s.conn;
    lemma_probe_by(h, cfg, l, a, v.ld, s.slots[c].addrs, x, k, t);
    lemma_part_by(s, c, until, k);
    lemma_reads(s.slots[c].q);
    crate::home_run::lemma_slot_zero();
    let (e, r) = (v.v_ld_env(), v.ld.now_state().v);
    assert(e.live[sp(k)] && !e.live[sp(PacketKind::Initial)] && !e.live[sp(PacketKind::Handshake)]);
    if r.loss_time[2] is Some {
        assert(rfc_loss_time(r, e, k) == r.loss_time[2]);
    } else {
        assert(ld_ok(v.ld)) by {
            reveal(seen_all);
            reveal(stands);
        }
        lemma_in_flight(v.ld, k);
        lemma_term_pto(r, e);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_slot_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecServer, c: ConnId, until: Option<u64>, x: Addr, t: int)
    requires
        slot_wakes(h, cfg, l, a, s, c, until, x),
        hs_pto_at(h, cfg, l, a, t),
        t < u64::MAX,
    ensures
        until matches Some(u) && u <= t,
{
    reveal(slot_wakes);
    let k = PacketKind::Handshake;
    let v = s.slots[c].q.h3s.conn;
    crate::home_run::lemma_slot_zero();
    lemma_probe_by(h, cfg, l, a, v.ld, s.slots[c].addrs, x, k, t);
    lemma_part_by(s, c, until, k);
    lemma_reads(s.slots[c].q);
    let (e, r) = (v.v_ld_env(), v.ld.now_state().v);
    assert(e.live[sp(k)] && !e.live[sp(PacketKind::Initial)] && !e.live[sp(PacketKind::OneRtt)]);
    if r.loss_time[1] is Some {
        assert(rfc_loss_time(r, e, k) == r.loss_time[1]);
    } else {
        assert(ld_ok(v.ld)) by {
            reveal(seen_all);
            reveal(stands);
        }
        lemma_in_flight(v.ld, k);
        lemma_term_hs(r, e);
    }
}

/// The view tells it of the Handshake space.
#[verifier::spinoff_prover]
proof fn lemma_view_free(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        slot_waits(run[k].slots[c].q),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        under_way(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            Duty::Probe(PacketKind::Handshake, 0),
        ),
    ensures
        early_free(run[k].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    let (w, q) = (led_of(run, units, k).0, run[k].slots[c].q);
    let v = q.h3s.conn;
    assert(quic::api_spec::p4d::conf_limit() == quic::codes::AEAD_CONF_LIMIT);
    crate::home_early::lemma_view_early(h, cfg, ls, run, units, k, c, x);
    crate::home_early::lemma_slot_hs(q);
    lemma_got_road(h, cfg, ls, run, units, k, c, x);
    lemma_sent_count(h, cfg, run, units, k, c);
    lemma_hs_number_left(h, w.ls[w.who[c]].acts, q);
    lemma_slot_inv(q);
    quic::api_spec::road::lemma_hs_pto_free(v);
    quic::api_spec::road::lemma_hs_probe_gone(v);
    lemma_home_tally(h, cfg, ls, run, units, k, c);
    assert(discarded(h, cfg, ls[w.who[c]], whole_of(run, units, k)[w.who[c]], PacketKind::Initial) == given_up(v.ld.now_state(), PacketKind::Initial));
}

/// The view tells it.
#[verifier::spinoff_prover]
proof fn lemma_view_wakes(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, until: Option<u64>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        crate::settled::slot_waited(run[k], c, until),
        run[k].slots.contains_key(c),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
    ensures
        slot_wakes(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k], c, until, x),
{
    hide(server_ok_run);
    let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k]);
    let j = w.who[c];
    let (l, a, b, q) = (ls[j], fs[j], w.ls[j].acts, s.slots[c].q);
    let v = q.h3s.conn;
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_home_upto(h, cfg, ls, run, units, k, x);
    crate::home_run::lemma_slot_zero();
    assert(crate::home_run::home_slot(h, cfg, l, s.slots[c], a, s.last_now, x)) by {
        reveal(home_at);
    }
    assert(ld_ok(v.ld)) by {
        reveal(seen_all);
        reveal(stands);
    }
    if unpassed(h, cfg, l, a, PacketKind::OneRtt) {
        lemma_unpassed(h, cfg, l, s.slots[c], a, s.last_now, x, PacketKind::OneRtt);
    }
    if unpassed(h, cfg, l, a, PacketKind::Handshake) {
        lemma_unpassed(h, cfg, l, s.slots[c], a, s.last_now, x, PacketKind::Handshake);
    }
    assert(slot_waits(q)) by {
        reveal(crate::settled::slot_waited);
        reveal(crate::settled::slot_flushed);
        reveal(crate::settled::owes_none);
        assert(crate::settled::owes_none(q));
        lemma_unfold_v_phase_spec(v);
    }
    if under_way(h, cfg, l, a, Duty::Probe(PacketKind::Handshake, 0)) {
        lemma_view_free(h, cfg, ls, run, units, k, c, x);
    }
    lemma_home_tally(h, cfg, ls, run, units, k, c);
    lemma_read_seen(h, cfg, run, units, k);
    lemma_view_mad(h, cfg, s, w, fs, ls, c, x);
    if hs_complete(h, cfg, l, a) {
        lemma_view_road(h, cfg, ls, run, units, k, c, x);
        lemma_slot_inv(q);
        assert(discarded(h, cfg, l, a, PacketKind::Initial) && discarded(h, cfg, l, a, PacketKind::Handshake)) by {
            assert(quictls::api_spec::qs_gone::hs_got(q.log)) by {
                reveal(view_good);
                lemma_log_got(h, cfg, s, w, fs, c);
            }
            lemma_wholes_upto(h, cfg, run, units, k, k);
            assert(strip(a) == strip(b)) by {
                reveal(wholes);
            }
            crate::owed::lemma_slot_known(h, cfg, run, units, k, c);
            assert(slot_told(s.hist, s.cfg, w.ls[j], q)) by {
                reveal(crate::owed::known);
            }
            crate::home_tally::lemma_hs_told(s.hist, s.cfg.chains, w.ls[j], q.log, a);
        }
        if !spent(h, cfg, l, a) {
            assert(count_of(pkts(h, a), PacketKind::OneRtt) < quic::codes::PN_MAX) by {
                reveal(spent);
            }
            lemma_sent_count(h, cfg, run, units, k, c);
            lemma_number_left(h, b, q);
            quic::api_spec::road::lemma_pto_free(v);
            quic::api_spec::road::lemma_probe_gone(v);
        }
    }
    reveal(slot_wakes);
}

/// The wait ended by the 1-RTT space's part of the ACK timer.
#[verifier::spinoff_prover]
proof fn lemma_ack_part(s: SpecServer, c: ConnId, until: Option<u64>, j: int)
    requires
        crate::settled::slot_waited(s, c, until),
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        crate::dropped::slot_sound(s.slots[c].q),
        quic::api_spec::road::on_open_road(s.slots[c].q.h3s.conn),
        s.slots[c].q.tls.hs.phase is Complete,
        ({
            let v = s.slots[c].q.h3s.conn;
            &&& 0 <= j < v.rx_log.len() && v.rx_log[j].p.kind is OneRtt && quic::payload::frames_elicit(v.rx_log[j].p.frames)
            &&& !acked_since(v.out_log, v.rx_log[j].sent, PacketKind::OneRtt, v.rx_log[j].p.pn)
        }),
    ensures
        until matches Some(u) && u <= answer_by(s.slots[c].q.h3s.conn, s.slots[c].q.h3s.conn.rx_log[j]),
{
    let v = s.slots[c].q.h3s.conn;
    let r = timer_of(s, c);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_timers_cover(v, r);
    assert(armed(s, c) && (timer_of(s, c) matches Some(t) ==> until matches Some(u) && u <= t)) by {
        reveal(crate::settled::slot_waited);
        reveal(crate::settled::slot_flushed);
    }
    lemma_sound_told(s.slots[c].q);
    assert(quic::api::conn::conn_inv(v) && acks_tied(v)) by {
        reveal(crate::dropped::slot_sound);
    }
    quic::api_spec::ack_due::lemma_ack_timed(v, j);
    assert(v.v_ack_term(PacketKind::OneRtt) is Some);
    assert(r matches Some(t) ==> until matches Some(u) && u <= t);
}

/// A packet of `z`, not the life's first, that act `i` opened and the life never acknowledged is in the connection's log, as of the act's time, and no datagram
/// since acknowledges it.
#[verifier::spinoff_prover]
pub proof fn lemma_view_unacked(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, z: PacketKind, i: int) -> (m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= i < whole_of(run, units, k)[led_of(run, units, k).0.who[c]].len(),
        unacked(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], i),
        whole_of(run, units, k)[led_of(run, units, k).0.who[c]][i]->Opened_p.kind == z,
        z is Initial ==> i > 0,
    ensures
        ({
            let (v, a) = (run[k].slots[c].q.h3s.conn, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
            &&& 0 <= m < v.rx_log.len()
            &&& v.rx_log[m].p == a[i]->Opened_p
            &&& v.rx_log[m].now == time_of(h, a.take(i))
            &&& !acked_since(v.out_log, v.rx_log[m].sent, z, v.rx_log[m].p.pn)
        }),
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k]);
    let j = w.who[c];
    let (a, l, q) = (whole_of(run, units, k)[j], w.ls[j], s.slots[c].q);
    let b = l.acts;
    lemma_view_in(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_sent_count(h, cfg, run, units, k, c);
    crate::why_run::lemma_led_known(h, cfg, run, units, k);
    lemma_dated(h, cfg, run, units, k);
    assert(strip(a) == strip(b) && starts(a) && starts(b) && b.len() > 0) by {
        reveal(wholes);
        assert(ticks_ok(s.hist, w.ls[j]));
    }
    assert(slot_told(s.hist, s.cfg, l, q) && life_told(s.hist, s.cfg, l)) by {
        reveal(heard_ok);
    }
    assert(quictls::api_spec::qs_link::pkts_told(q)) by {
        reveal(crate::why_run::all_led);
        assert(crate::why_run::led_ok(l, q));
    }
    assert(dated(h, b, q.h3s.conn.rx_log)) by {
        reveal(dated_at);
    }
    let n = lemma_place(b, a, i);
    assert(b[n] is Opened && b[n]->Opened_p == a[i]->Opened_p);
    if z is Initial {
        assert(a.take(i)[0] == a[0]);
        lemma_strip_len(a.take(i));
        assert(n > 0);
    } else {
        lemma_not_first(s.hist, s.cfg, l, n);
    }
    let m = lemma_in_rx(h, s.hist, s.cfg, l, q, n);
    lemma_opened_time(h, a, b, i, n);
    lemma_blind(h, a);
    lemma_blind(h, b);
    let from = q.h3s.conn.rx_log[m].sent;
    if acked_since(q.h3s.conn.out_log, from, z, q.h3s.conn.rx_log[m].p.pn) {
        lemma_ack_out(h, b, q, from, z, q.h3s.conn.rx_log[m].p.pn);
    }
    m
}

/// A life begins with an Initial.
proof fn lemma_not_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_told(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Opened && !(l.acts[n]->Opened_p.kind is Initial),
    ensures
        n > 0,
{
    reveal(crate::came::all_came);
    if n == 0 {
        assert(crate::came::came(h, cfg, l, l.acts.take(0), l.acts[0]));
    }
}

proof fn lemma_opened_time(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, i: int, n: int)
    requires
        0 <= i < a.len(),
        0 < n < b.len(),
        starts(a) && starts(b),
        b[n] is Opened,
        strip(b.take(n)) == strip(a.take(i)),
    ensures
        time_of(h, b.take(n + 1)) == time_of(h, a.take(i)),
{
    let (p, q) = (a.take(i), b.take(n));
    assert(b.take(n + 1).drop_last() =~= q);
    if i > 0 {
        assert(p[0] == a[0]);
    }
    assert(q[0] == b[0]);
    lemma_blind(h, p);
    lemma_blind(h, q);
}

/// So the wait ended by our max_ack_delay after it came.
#[verifier::spinoff_prover]
proof fn lemma_view_acks(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, until: Option<u64>, t: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        crate::settled::slot_waited(run[k], c, until),
        run[k].slots.contains_key(c),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        quic::api_spec::conn_paths::tp_rest(run[k].slots[c].q.h3s.conn.hs.local_tp@, cfg.params@),
        ack_by(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], t),
        t < u64::MAX,
    ensures
        until matches Some(u) && u <= t,
{
    hide(server_ok_run);
    let (s, j) = (run[k], led_of(run, units, k).0.who[c]);
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], s.slots[c].q);
    let v = q.h3s.conn;
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_view_road(h, cfg, ls, run, units, k, c, x);
    let i = choose|i: int| 0 <= i < a.len() && #[trigger] unacked(h, cfg, l, a, i) && a[i]->Opened_p.kind is OneRtt && t == time_of(h, a.take(i))
        + cfg.params@.max_ack_delay * 1000;
    let m = lemma_view_unacked(h, cfg, ls, run, units, k, c, PacketKind::OneRtt, i);
    lemma_ack_part(s, c, until, m);
    assert(v.hs.local_tp@.max_ack_delay == cfg.params@.max_ack_delay);
}

/// Of a Handshake packet, by the time it came.
#[verifier::spinoff_prover]
proof fn lemma_view_hs_acks(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, until: Option<u64>, t: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        crate::settled::slot_waited(run[k], c, until),
        run[k].slots.contains_key(c),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        hs_ack_by(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], t),
        t < u64::MAX,
    ensures
        until matches Some(u) && u <= t,
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k]);
    let j = w.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], s.slots[c].q);
    let i = choose|i: int| 0 <= i < a.len() && #[trigger] unacked(h, cfg, l, a, i) && a[i]->Opened_p.kind is Handshake && t == time_of(h, a.take(i));
    let m = lemma_view_unacked(h, cfg, ls, run, units, k, c, PacketKind::Handshake, i);
    assert(quic::api_spec::p4d::conf_limit() == quic::codes::AEAD_CONF_LIMIT);
    crate::home_early::lemma_view_early(h, cfg, ls, run, units, k, c, x);
    crate::home_early::lemma_slot_hs(q);
    lemma_got_road(h, cfg, ls, run, units, k, c, x);
    lemma_sent_count(h, cfg, run, units, k, c);
    lemma_hs_number_left(h, w.ls[j].acts, q);
    lemma_slot_inv(q);
    lemma_hs_ack_part(s, c, until, m);
}

/// The wait ended by the Handshake space's part of the ACK timer.
#[verifier::spinoff_prover]
proof fn lemma_hs_ack_part(s: SpecServer, c: ConnId, until: Option<u64>, j: int)
    requires
        crate::settled::slot_waited(s, c, until),
        s.slots.contains_key(c),
        crate::dropped::slot_sound(s.slots[c].q),
        ({
            let v = s.slots[c].q.h3s.conn;
            &&& v.v_phase_spec() is Open && quic::api_spec::road::on_open_road(v) && v.v_live(PacketKind::Handshake)
            &&& v.spaces.sent_h.next_pn < quic::codes::AEAD_CONF_LIMIT && v.v_client_scid_spec().len() <= quic::codes::MAX_CID_LEN
            &&& 0 <= j < v.rx_log.len() && v.rx_log[j].p.kind is Handshake && quic::payload::frames_elicit(v.rx_log[j].p.frames)
            &&& !acked_since(v.out_log, v.rx_log[j].sent, PacketKind::Handshake, v.rx_log[j].p.pn)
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
        reveal(crate::settled::slot_flushed);
    }
    lemma_sound_told(s.slots[c].q);
    assert(quic::api::conn::conn_inv(v) && acks_tied(v)) by {
        reveal(crate::dropped::slot_sound);
    }
    quic::api_spec::ack_due::lemma_hs_ack_timed(v, j);
    assert(v.v_ack_term(PacketKind::Handshake) is Some);
    assert(r matches Some(t) ==> until matches Some(u) && u <= t);
}

/// By the history as it was at the wait of unit `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_woken_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr, until: Option<u64>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        crate::settled::slot_waited(run[k], c, until),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        quic::api_spec::conn_paths::tp_rest(run[k].slots[c].q.h3s.conn.hs.local_tp@, cfg.params@),
    ensures
        woken(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], until),
{
    hide(server_ok_run);
    let (g, j) = (run[k].hist, led_of(run, units, k).0.who[c]);
    let (l, a) = (ls[j], whole_of(run, units, k)[j]);
    let (r2, u2) = cut(run, units, k);
    lemma_cut_home(h, cfg, run, units, k, c, x);
    assert(run[k].slots.contains_key(c) && crate::dropped::slot_sound(run[k].slots[c].q)) by {
        reveal(crate::settled::slot_waited);
        reveal(crate::settled::slot_flushed);
    }
    crate::slept::lemma_view_slot(h, cfg, run, units, k, c);
    lemma_view_wakes(g, cfg, ls, r2, u2, k, c, x, until);
    reveal(woken);
    reveal(timer_at);
    assert forall|t: int| #[trigger] timer_at(g, cfg, l, a, t) implies (until matches Some(u) && u <= t) by {
        if lost_at(g, cfg, l, a, t) {
            lemma_slot_loss(g, cfg, l, a, run[k], c, until, x, t);
        } else if ack_by(g, cfg, l, a, t) {
            lemma_view_acks(g, cfg, ls, r2, u2, k, c, x, until, t);
        } else if hs_pto_at(g, cfg, l, a, t) {
            lemma_slot_early(g, cfg, l, a, run[k], c, until, x, t);
        } else if hs_ack_by(g, cfg, l, a, t) {
            lemma_view_hs_acks(g, cfg, ls, r2, u2, k, c, x, until, t);
        } else if first_pto_at(g, cfg, l, a, t) {
            crate::home_first_wake::lemma_first_pto(g, cfg, ls, r2, u2, k, c, x, until, t);
        } else if first_ack_by(g, cfg, l, a, t) {
            crate::home_first_wake::lemma_first_ack(g, cfg, ls, r2, u2, k, c, x, until, t);
        } else if idle_at(g, cfg, l, a, true) == Some(t) {
            crate::home_idle::lemma_view_idle(g, cfg, ls, r2, u2, k, c, x, until, t);
        } else {
            lemma_slot_probe(g, cfg, l, a, run[k], c, until, x, t);
        }
    }
}

} // verus!
