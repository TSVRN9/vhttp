//! When a probe timeout expires, of the acts of a life (`master::pto_at`; RFC 9002 §6.2.1, A.8; master clause B7): the time that loss recovery's
//! state gives (`probe_at`), while no loss time is set. Of a life whose client stays at one address and whose packets have one ACK frame each
//! (`stayed`, `singles`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
use crate::came::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::outs::*;
use crate::wrote::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_log::*;
use crate::home_run::*;
use crate::home_unit::*;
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
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_told::*;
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
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::stashed;
use quic::h3s_event::AppEvent;
use quic::h3_server_api::SendError;
use quic::api_spec::conn_view::SpecConn;


use crate::home_rtt::*;
use crate::home_tally::*;
use crate::home_wait::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::{by_last, lemma_sized, past, theorem_last_sent, timed, timed_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::{in_order, lemma_flight};
use vstd::arithmetic::power2::pow2;

verus! {

/// A packet of `k` is in flight and its probe timeout may run: a 1-RTT one's only once the handshake is complete (`full`).
pub open spec fn probing(s: LdState, k: PacketKind, full: bool) -> bool {
    !given_up(s, k) && s.fl[sp(k)].len() > 0 && (k is OneRtt ==> full)
}

/// No space in use has a loss time: the 1-RTT space is in use once the handshake is complete (`full`).
pub open spec fn unhurried(s: LdState, full: bool) -> bool {
    forall|k: PacketKind| !given_up(s, k) && (k is OneRtt ==> full) ==> #[trigger] s.v.loss_time[sp(k)] is None
}

/// When the probe timeout of `k` expires, by recovery's state: the last packet's time and the period, backed off (RFC 9002 A.8).
pub open spec fn probe_at(s: LdState, k: PacketKind, mad: u64) -> int {
    s.v.last_sent[sp(k)] + rtt_base(s.v.rtt[0], mad, k) * pow2(s.v.pto_count as nat)
}

/// What a view says of an open slot's life `l` with the whole acts `a` and of its recovery `r`, for its client's one address `x`.
#[verifier::opaque]
pub open spec fn seen_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr) -> bool {
    let s = r.now_state();
    &&& stands(h, a, r, r.steps.len() as int, m, 0, x)
    &&& numbers_rise(h, Life { acts: a, ..l })
    &&& waits(h, cfg, l, a, s)
    &&& timed(s)
    &&& s.v.rtt[0] == rtt(h, cfg, l, a, x)
    &&& current_path(h, cfg, l, a) == x
    &&& s.v.pto_count == pto_count(h, cfg, l, a)
    &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == given_up(s, k)
    // RFC 9001 §5.7: no 1-RTT packet, and so no ACK frame of one, before the handshake is complete.
    &&& s.la[sp(PacketKind::OneRtt)] is Some ==> hs_complete(h, cfg, l, a)
}

// =====================================================================================================================
// The last packet
// =====================================================================================================================

/// Of the packets `xs`, the last of `k` that is ack-eliciting and outstanding.
proof fn lemma_last_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, k: PacketKind)
    ensures
        match last_eliciting(h, cfg, l, a, xs, k) {
            Some(x) => exists|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == x && x.k == k && x.eliciting && outstanding(h, cfg, l, a, x) && forall|j: int|
                i < j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].eliciting ==> !outstanding(h, cfg, l, a, xs[j]),
            None => forall|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].eliciting ==> !outstanding(h, cfg, l, a, xs[j]),
        },
    decreases xs.len(),
{
    hide(outstanding);
    if xs.len() > 0 {
        let ys = xs.drop_last();
        lemma_last_is(h, cfg, l, a, ys, k);
        assert forall|j: int| 0 <= j < ys.len() implies ys[j] == #[trigger] xs[j] by {}
        if xs.last().k == k && xs.last().eliciting && outstanding(h, cfg, l, a, xs.last()) {
            assert(xs[xs.len() - 1] == xs.last());
        } else if let Some(x) = last_eliciting(h, cfg, l, a, ys, k) {
            let i = choose|i: int| 0 <= i < ys.len() && #[trigger] ys[i] == x && x.k == k && x.eliciting && outstanding(h, cfg, l, a, x) && forall|j: int|
                i < j < ys.len() && (#[trigger] ys[j]).k == k && ys[j].eliciting ==> !outstanding(h, cfg, l, a, ys[j]);
            assert(xs[i] == x);
        }
    }
}

/// An ack-eliciting packet of a space in use is outstanding while it is in flight.
#[verifier::spinoff_prover]
proof fn lemma_open_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind, i: int)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        !given_up(r.now_state(), k),
        0 <= i < pkts(h, a).len(),
        pkts(h, a)[i].k == k,
        pkts(h, a)[i].counts || pkts(h, a)[i].eliciting,
    ensures
        pkts(h, a)[i].counts && pkts(h, a)[i].eliciting,
        outstanding(h, cfg, l, a, pkts(h, a)[i]) == aloft(r.now_state().fl[sp(k)], pkts(h, a)[i], 0),
{
    let n = r.steps.len() as int;
    lemma_slot_zero();
    assert(stands(h, a, r, n, m, 0, x) && !discarded(h, cfg, l, a, k)) by {
        reveal(seen_all);
        assert(discarded(h, cfg, l, a, k) == given_up(r.now_state(), k));
    }
    crate::fated::lemma_eliciting_counts(h, a);
    assert(pkts(h, a)[i].counts);
    lemma_stands_pkts(h, a, r, n, m, 0, x);
    lemma_aloft_is(h, a, r, n, m, 0, x, k, i);
}

/// The last in flight, among the packets sent.
#[verifier::spinoff_prover]
proof fn lemma_end_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind) -> (j: int)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        r.now_state().fl[sp(k)].len() > 0,
    ensures
        0 <= j < pkts(h, a).len(),
        pkts(h, a)[j].k == k && pkts(h, a)[j].counts,
        rec_is(r.now_state().fl[sp(k)].last(), pkts(h, a)[j], 0),
{
    let (xs, n, f) = (pkts(h, a), r.steps.len() as int, r.now_state().fl[sp(k)]);
    lemma_slot_zero();
    assert(stands(h, a, r, n, m, 0, x)) by {
        reveal(seen_all);
    }
    let w = f.len() - 1;
    lemma_aloft_from(h, a, r, n, m, 0, x, k, w);
    choose|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].counts && rec_is(f[w], xs[j], 0)
}

/// The numbers rise, of the packets sent and of those in flight.
proof fn lemma_orders(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind)
    requires
        seen_all(h, cfg, l, a, r, m, x),
    ensures
        numbers_rise(h, Life { acts: a, ..l }),
        in_order(r.now_state().fl[sp(k)]),
{
    reveal(seen_all);
    assert(ld_ok(r)) by {
        reveal(stands);
    }
    lemma_flight(r, r.steps.len() as int, k);
}

/// It is the last in flight.
#[verifier::spinoff_prover]
proof fn lemma_last_aloft(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        !given_up(r.now_state(), k),
    ensures
        last_eliciting(h, cfg, l, a, pkts(h, a), k) matches Some(y) ==> r.now_state().fl[sp(k)].len() > 0 && r.now_state().fl[sp(k)].last().time
            == y.time,
        last_eliciting(h, cfg, l, a, pkts(h, a), k) is None ==> r.now_state().fl[sp(k)].len() == 0,
{
    hide(outstanding);
    hide(last_eliciting);
    hide(LdRun::now_state);
    let (xs, f) = (pkts(h, a), r.now_state().fl[sp(k)]);
    let e = last_eliciting(h, cfg, l, a, xs, k);
    lemma_last_is(h, cfg, l, a, xs, k);
    if f.len() > 0 {
        let j = lemma_end_is(h, cfg, l, a, r, m, x, k);
        assert(aloft(f, xs[j], 0)) by {
            assert(rec_is(f[f.len() - 1], xs[j], 0));
        }
        lemma_open_is(h, cfg, l, a, r, m, x, k, j);
        assert(e is Some);
        let y = e->0;
        let i = choose|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == y && y.k == k && y.eliciting && outstanding(h, cfg, l, a, y) && forall|j: int|
            i < j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].eliciting ==> !outstanding(h, cfg, l, a, xs[j]);
        lemma_open_is(h, cfg, l, a, r, m, x, k, i);
        let v = choose|v: int| 0 <= v < f.len() && rec_is(#[trigger] f[v], xs[i], 0);
        assert(i == j) by {
            lemma_orders(h, cfg, l, a, r, m, x, k);
            assert(f[v].pn <= f[f.len() - 1].pn);
            if j < i {
                assert(xs[j].pn < xs[i].pn);
            }
        }
    } else if e is Some {
        let y = e->0;
        let i = choose|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == y && y.k == k && y.eliciting && outstanding(h, cfg, l, a, y) && forall|j: int|
            i < j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].eliciting ==> !outstanding(h, cfg, l, a, xs[j]);
        lemma_open_is(h, cfg, l, a, r, m, x, k, i);
    }
}

/// With no loss time set no packet is due to be declared lost.
#[verifier::spinoff_prover]
proof fn lemma_none_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        singles(a),
        unhurried(r.now_state(), hs_complete(h, cfg, l, a)),
    ensures
        forall|t: int| !#[trigger] lost_at(h, cfg, l, a, t),
{
    let (xs, n, s) = (pkts(h, a), r.steps.len() as int, r.now_state());
    lemma_slot_zero();
    reveal(seen_all);
    assert forall|t: int| !#[trigger] lost_at(h, cfg, l, a, t) by {
        if lost_at(h, cfg, l, a, t) {
            let i = choose|i: int| 0 <= i < xs.len() && #[trigger] xs[i].counts && outstanding(h, cfg, l, a, xs[i]) && (loss_wait(h, cfg, l, a, xs[i].k)
                matches Some((v, d)) && xs[i].pn < v && t == xs[i].time + d);
            let k = xs[i].k;
            assert(!discarded(h, cfg, l, a, k));
            assert(!given_up(s, k));
            let v = (loss_wait(h, cfg, l, a, k)->0).0;
            assert(past(s, k, v)) by {
                reveal(crate::home_wait::waits);
                assert(waits_in(h, cfg, l, a, s, k));
            }
            lemma_aloft_is(h, a, r, n, m, 0, x, k, i);
            let w = choose|w: int| 0 <= w < s.fl[sp(k)].len() && rec_is(#[trigger] s.fl[sp(k)][w], xs[i], 0);
            assert(k is OneRtt ==> hs_complete(h, cfg, l, a));
            assert(s.v.loss_time[sp(k)] is None);
            assert(false);
        }
    }
}

/// The probe timeout of a view.
#[verifier::spinoff_prover]
pub proof fn lemma_pto_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        singles(a),
    ensures
        ({
            let s = r.now_state();
            let z = probe_at(s, k, their_mad(tls(h, cfg, l, a).1));
            &&& unhurried(s, hs_complete(h, cfg, l, a)) && probing(s, k, hs_complete(h, cfg, l, a)) ==> pto_at(h, cfg, l, a, k) == Some(z)
            &&& pto_at(h, cfg, l, a, k) matches Some(t) ==> probing(s, k, hs_complete(h, cfg, l, a)) && (s.v.loss_time[sp(k)] is None ==> t == z)
        }),
{
    hide(lost_at);
    hide(hs_complete);
    let s = r.now_state();
    lemma_slot_zero();
    lemma_last_is(h, cfg, l, a, pkts(h, a), k);
    assert(discarded(h, cfg, l, a, k) == given_up(s, k) && timed_in(s, k) && s.v.rtt[0] == rtt(h, cfg, l, a, x) && current_path(h, cfg, l, a) == x
        && s.v.pto_count == pto_count(h, cfg, l, a)) by {
        reveal(seen_all);
    }
    if !given_up(s, k) {
        lemma_last_aloft(h, cfg, l, a, r, m, x, k);
    }
    if unhurried(s, hs_complete(h, cfg, l, a)) {
        lemma_none_lost(h, cfg, l, a, r, m, x);
    }
}

// =====================================================================================================================
// A view of the run
// =====================================================================================================================

/// What the view alone says: the packets the life sent, and where recovery stands.
#[verifier::spinoff_prover]
proof fn lemma_view_stands(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        recs_told(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        homebody(h, w.ls[w.who[c]].acts, x),
        l.tp == w.ls[w.who[c]].tp,
        home_slot(h, cfg, l, s.slots[c], fs[w.who[c]], s.last_now, x),
    ensures
        stands(h, fs[w.who[c]], s.slots[c].q.h3s.conn.ld, s.slots[c].q.h3s.conn.ld.steps.len() as int, s.slots[c].addrs, 0, x),
        waits(h, cfg, l, fs[w.who[c]], s.slots[c].q.h3s.conn.ld.now_state()),
{
    let j = w.who[c];
    let (a, r) = (fs[j], s.slots[c].q.h3s.conn.ld);
    lemma_before_unit(h, cfg, l, s, w, fs, c, x);
    lemma_told_last(h, s, w, c);
    lemma_whole_flights(h, w.ls, fs, j);
    lemma_slot_zero();
    assert(waits(h, cfg, l, a, r.now_state()) && a.len() > 0 && (a[0] is Opened || a[0] is Refused) && unreset(r) && homed(r, 0) && one_addr(
        s.slots[c].addrs,
        0,
        x,
    )) by {
        reveal(home_slot);
        reveal(sync);
    }
    let n = r.steps.len() as int;
    assert(r.steps.take(n) =~= r.steps);
    assert(agrees(a, r, n)) by {
        reveal(judged_at);
    }
    assert(ld_ok(r));
    assert(tied(sents(r.steps), flights(h, a), s.slots[c].addrs));
    lemma_stand(h, a, r, s.slots[c].addrs, x);
}

pub proof fn lemma_stand(h: Seq<Ev>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        one_addr(m, 0, x),
        tied(sents(r.steps), crate::recs::flights(h, a), m),
        r.steps.take(r.steps.len() as int) == r.steps,
        agrees(a, r, r.steps.len() as int),
        homebody(h, a, x),
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
        apart_all(pkts(h, a)),
    ensures
        stands(h, a, r, r.steps.len() as int, m, 0, x),
{
    lemma_slot_zero();
    reveal(stands);
}

proof fn lemma_view_rises(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, j: int)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        0 <= j < w.ls.len(),
    ensures
        numbers_rise(h, Life { acts: fs[j], ..l }),
{
    let a = fs[j];
    assert(strip(a) == strip(w.ls[j].acts) && starts(a)) by {
        reveal(wholes);
    }
    assert(starts(w.ls[j].acts)) by {
        assert(ticks_ok(s.hist, w.ls[j]));
    }
    lemma_blind(h, a);
    lemma_blind(h, w.ls[j].acts);
    crate::numbers::lemma_numbers_rise(h, w.ls[j]);
}

/// Before the handshake is complete no ACK frame names a 1-RTT packet.
#[verifier::spinoff_prover]
proof fn lemma_view_app(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        l.tp == w.ls[w.who[c]].tp,
        home_slot(h, cfg, l, s.slots[c], fs[w.who[c]], s.last_now, x),
        !(tls(h, cfg, l, fs[w.who[c]]).0.phase is Failed),
        forall|k: PacketKind| #[trigger] discarded(h, cfg, l, fs[w.who[c]], k) == given_up(s.slots[c].q.h3s.conn.ld.now_state(), k),
    ensures
        s.slots[c].q.h3s.conn.ld.now_state().la[sp(PacketKind::OneRtt)] is Some ==> hs_complete(h, cfg, l, fs[w.who[c]]),
{
    let j = w.who[c];
    assert(s.slots[c].q.h3s.conn.ld.now_state().la[sp(PacketKind::OneRtt)] == top_named(frames_in(h, fs[j]), PacketKind::OneRtt)) by {
        reveal(home_slot);
        reveal(sync);
    }
    assert(spaces_told(h, cfg, l, fs[j], s.slots[c].q.h3s.conn.ld)) by {
        reveal(spaces_told);
    }
    lemma_app_told(h, cfg, l, s, w, fs, c);
}

/// Of slot `c` at view `k`, its client at `x`.
#[verifier::spinoff_prover]
pub proof fn lemma_seen_all(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            &&& 0 <= j < ls.len()
            &&& seen_all(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].addrs, x)
            &&& time_of(h, whole_of(run, units, k)[j]) == run[k].last_now
        }),
{
    hide(server_ok_run);
    let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k]);
    let j = w.who[c];
    let l = ls[j];
    lemma_home_rtt(h, cfg, ls, run, units, k, c, x);
    lemma_home_tally(h, cfg, ls, run, units, k, c);
    lemma_home_upto(h, cfg, ls, run, units, k, x);
    lemma_seen_at(h, cfg, run, units, k);
    lemma_view_in(h, cfg, run, units, k);
    assert(0 <= j < w.ls.len() && w.ls[j].tp == l.tp) by {
        assert(w.ls[j].tp == ls[j].tp);
    }
    assert(home_slot(h, cfg, l, s.slots[c], fs[j], s.last_now, x)) by {
        reveal(home_at);
    }
    assert(homebody(h, w.ls[j].acts, x)) by {
        reveal(stayed);
    }
    lemma_view_stands(h, cfg, l, s, w, fs, c, x);
    lemma_view_rises(h, cfg, l, s, w, fs, j);
    lemma_view_app(h, cfg, l, s, w, fs, c, x);
    reveal(seen_all);
}

pub proof fn lemma_view_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        run[k].hist.is_prefix_of(h),
        world_ok(run[k], led_of(run, units, k).0),
        recs_told(run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    lemma_hist_in(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    if k < units.len() {
        lemma_led_recs(h, cfg, run, units, k);
    } else if k > 0 {
        lemma_led_recs(h, cfg, run, units, k - 1);
    } else {
        reveal(server_ok_run);
    }
}

/// At view `k`, when each probe timeout of the life that slot `c` leads expires, by its connection's loss recovery.
#[verifier::spinoff_prover]
pub proof fn lemma_home_pto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, kd: PacketKind)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        singles(whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (a, s) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state());
            let z = probe_at(s, kd, their_mad(tls(h, cfg, ls[j], a).1));
            &&& 0 <= j < ls.len()
            &&& unhurried(s, hs_complete(h, cfg, ls[j], a)) && probing(s, kd, hs_complete(h, cfg, ls[j], a)) ==> pto_at(h, cfg, ls[j], a, kd) == Some(z)
            &&& pto_at(h, cfg, ls[j], a, kd) matches Some(t) ==> probing(s, kd, hs_complete(h, cfg, ls[j], a)) && (s.v.loss_time[sp(kd)] is None
                ==> t == z)
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    lemma_pto_is(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].addrs, x, kd);
}

} // verus!
