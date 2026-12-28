//! When a probe timeout expires (`master::pto_at`; RFC 9002 §6.2.1, A.8), of a connection that may have several paths: what
//! `home_pto::lemma_pto_is` has of a client with one address (row mm-rec-paths, docs/areas/cl-recpaths.md). The period is the round
//! trip's of the path the connection is on.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_pto::{probing, unhurried};
use crate::home_wait::{waits, waits_in};
use crate::master::*;
use crate::paths_fated::{aloft_at, aloft_tab, of_tab, rec_at};
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_base, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::{past, timed, timed_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
use quic::api_spec::ld_run::{LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::{in_order, lemma_flight};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use vstd::arithmetic::power2::pow2;

verus! {

/// When the probe timeout of `k` expires by recovery's state on path `w`: the last packet's time and the period, backed off.
pub open spec fn probe_on(s: LdState, k: PacketKind, mad: u64, w: PathId) -> int {
    s.v.last_sent[sp(k)] + rtt_base(s.v.rtt[w], mad, k) * pow2(s.v.pto_count as nat)
}

/// What a view says of an open slot's life `l` with the whole acts `a`, of its recovery `r` and its table `m`, `w` the path it is on.
#[verifier::opaque]
pub open spec fn pto_view(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, w: PathId) -> bool {
    let s = r.now_state();
    &&& ld_ok(r) && timed(s)
    // the road: the path recovery takes for the current one is to where the acts have the connection
    &&& m.contains_key(w) && m[w] == current_path(h, cfg, l, a)
    &&& s.v.rtt[w] == rtt(h, cfg, l, a, m[w])
    &&& s.v.pto_count == pto_count(h, cfg, l, a)
    &&& waits(h, cfg, l, a, s)
    &&& numbers_rise(h, Life { acts: a, ..l })
    &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == given_up(s, k)
    &&& s.la[sp(PacketKind::OneRtt)] is Some ==> hs_complete(h, cfg, l, a)
    &&& forall|i: int| 0 <= i < pkts(h, a).len() && ((#[trigger] pkts(h, a)[i]).counts || pkts(h, a)[i].eliciting) ==> pkts(h, a)[i].counts && pkts(h, a)[i].eliciting
}

/// In each space in use, the records in flight are the tracked packets that are outstanding.
pub open spec fn flight_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, k: PacketKind) -> bool {
    aloft_tab(h, a, k, r.now_state(), m, |x: Pkt| outstanding(h, cfg, l, a, x))
}

/// An ack-eliciting packet of a space in use is outstanding while it is in flight.
proof fn lemma_open_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, w: PathId, k: PacketKind, i: int)
    requires
        pto_view(h, cfg, l, a, r, m, w),
        flight_told(h, cfg, l, a, r, m, k),
        0 <= i < pkts(h, a).len(),
        pkts(h, a)[i].k == k,
        pkts(h, a)[i].counts || pkts(h, a)[i].eliciting,
    ensures
        pkts(h, a)[i].counts && pkts(h, a)[i].eliciting,
        outstanding(h, cfg, l, a, pkts(h, a)[i]) == aloft_at(r.now_state().fl[sp(k)], pkts(h, a)[i], m),
{
    assert(pkts(h, a)[i].counts && pkts(h, a)[i].eliciting) by {
        reveal(pto_view);
    }
    let open = |x: Pkt| outstanding(h, cfg, l, a, x);
    assert(open(pkts(h, a)[i]) == aloft_at(r.now_state().fl[sp(k)], pkts(h, a)[i], m));
}

/// The last in flight is one of the packets sent.
proof fn lemma_end_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, k: PacketKind) -> (j: int)
    requires
        flight_told(h, cfg, l, a, r, m, k),
        r.now_state().fl[sp(k)].len() > 0,
    ensures
        0 <= j < pkts(h, a).len(),
        pkts(h, a)[j].k == k && pkts(h, a)[j].counts,
        rec_at(r.now_state().fl[sp(k)].last(), pkts(h, a)[j], m),
{
    let (xs, s) = (pkts(h, a), r.now_state());
    let y = s.fl[sp(k)].len() - 1;
    assert(of_tab(h, a, k, s, m, y));
    reveal(of_tab);
    choose|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].counts && rec_at(s.fl[sp(k)][y], xs[j], m)
}

/// The last packet the probe timeout waits for is the last in flight.
#[verifier::spinoff_prover]
proof fn lemma_last_aloft(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, w: PathId, k: PacketKind)
    requires
        pto_view(h, cfg, l, a, r, m, w),
        flight_told(h, cfg, l, a, r, m, k),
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
    crate::home_pto::lemma_last_is(h, cfg, l, a, xs, k);
    if f.len() > 0 {
        let j = lemma_end_is(h, cfg, l, a, r, m, k);
        assert(aloft_at(f, xs[j], m)) by {
            assert(rec_at(f[f.len() - 1], xs[j], m));
        }
        lemma_open_is(h, cfg, l, a, r, m, w, k, j);
        assert(e is Some);
        let y = e->0;
        let i = choose|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == y && y.k == k && y.eliciting && outstanding(h, cfg, l, a, y) && forall|j: int|
            i < j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].eliciting ==> !outstanding(h, cfg, l, a, xs[j]);
        lemma_open_is(h, cfg, l, a, r, m, w, k, i);
        let v = choose|v: int| 0 <= v < f.len() && rec_at(#[trigger] f[v], xs[i], m);
        assert(i == j) by {
            assert(numbers_rise(h, Life { acts: a, ..l }) && ld_ok(r)) by {
                reveal(pto_view);
            }
            assert(in_order(f)) by {
                reveal(LdRun::now_state);
                lemma_flight(r, r.steps.len() as int, k);
            }
            assert(f[v].pn <= f[f.len() - 1].pn);
            if j < i {
                assert(xs[j].pn < xs[i].pn);
            }
        }
    } else if e is Some {
        let y = e->0;
        let i = choose|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == y && y.k == k && y.eliciting && outstanding(h, cfg, l, a, y) && forall|j: int|
            i < j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].eliciting ==> !outstanding(h, cfg, l, a, xs[j]);
        lemma_open_is(h, cfg, l, a, r, m, w, k, i);
    }
}

/// With no loss time set no packet is due to be declared lost.
#[verifier::spinoff_prover]
proof fn lemma_none_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, w: PathId)
    requires
        pto_view(h, cfg, l, a, r, m, w),
        forall|k: PacketKind| !given_up(r.now_state(), k) ==> #[trigger] flight_told(h, cfg, l, a, r, m, k),
        unhurried(r.now_state(), hs_complete(h, cfg, l, a)),
    ensures
        forall|t: int| !#[trigger] lost_at(h, cfg, l, a, t),
{
    let (xs, s) = (pkts(h, a), r.now_state());
    assert forall|t: int| !#[trigger] lost_at(h, cfg, l, a, t) by {
        if lost_at(h, cfg, l, a, t) {
            let i = choose|i: int| 0 <= i < xs.len() && #[trigger] xs[i].counts && outstanding(h, cfg, l, a, xs[i]) && (loss_wait(h, cfg, l, a, xs[i].k)
                matches Some((v, d)) && xs[i].pn < v && t == xs[i].time + d);
            let k = xs[i].k;
            assert(!discarded(h, cfg, l, a, k));
            assert(!given_up(s, k) && s.la[sp(PacketKind::OneRtt)] is Some ==> hs_complete(h, cfg, l, a)) by {
                reveal(pto_view);
            }
            assert(!given_up(s, k)) by {
                reveal(pto_view);
            }
            let v = (loss_wait(h, cfg, l, a, k)->0).0;
            assert(past(s, k, v)) by {
                reveal(pto_view);
                reveal(waits);
                assert(waits_in(h, cfg, l, a, s, k));
            }
            assert(flight_told(h, cfg, l, a, r, m, k));
            lemma_open_is(h, cfg, l, a, r, m, w, k, i);
            let y = choose|y: int| 0 <= y < s.fl[sp(k)].len() && rec_at(#[trigger] s.fl[sp(k)][y], xs[i], m);
            assert(k is OneRtt ==> hs_complete(h, cfg, l, a));
            assert(s.v.loss_time[sp(k)] is None);
            assert(false);
        }
    }
}

/// The probe timeout of a view.
#[verifier::spinoff_prover]
pub proof fn lemma_tab_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, w: PathId, k: PacketKind)
    requires
        pto_view(h, cfg, l, a, r, m, w),
        forall|k: PacketKind| !given_up(r.now_state(), k) ==> #[trigger] flight_told(h, cfg, l, a, r, m, k),
    ensures
        ({
            let s = r.now_state();
            let z = probe_on(s, k, their_mad(tls(h, cfg, l, a).1), w);
            &&& unhurried(s, hs_complete(h, cfg, l, a)) && probing(s, k, hs_complete(h, cfg, l, a)) ==> pto_at(h, cfg, l, a, k) == Some(z)
            &&& pto_at(h, cfg, l, a, k) matches Some(t) ==> probing(s, k, hs_complete(h, cfg, l, a)) && (s.v.loss_time[sp(k)] is None ==> t == z)
        }),
{
    hide(lost_at);
    hide(hs_complete);
    let s = r.now_state();
    crate::home_pto::lemma_last_is(h, cfg, l, a, pkts(h, a), k);
    assert(discarded(h, cfg, l, a, k) == given_up(s, k) && timed_in(s, k) && s.v.rtt[w] == rtt(h, cfg, l, a, current_path(h, cfg, l, a))
        && s.v.pto_count == pto_count(h, cfg, l, a)) by {
        reveal(pto_view);
    }
    if !given_up(s, k) {
        assert(flight_told(h, cfg, l, a, r, m, k));
        lemma_last_aloft(h, cfg, l, a, r, m, w, k);
    }
    if unhurried(s, hs_complete(h, cfg, l, a)) {
        lemma_none_lost(h, cfg, l, a, r, m, w);
    }
}

} // verus!
