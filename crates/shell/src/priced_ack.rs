//! A packet's ACK frames leave each batch of theirs priced (`priced`): the frame that declares a packet lost has sampled, and the duration the
//! batch keeps is that of the estimate it left.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::{agrees, all_judged, decided};
use crate::doomed::*;
use crate::home::sync;
use crate::home_ack::{apart_all, lemma_nth_flown, stands};
use crate::judged_run::lemma_judged_add;
use crate::late::lemma_rec_idle;
use crate::master::*;
use crate::priced::*;
use crate::recs::flights;
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{pc_duration, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::holds;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::detects;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::lemma_aloft_sent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, lemma_homed, rx_step, unreset};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_step;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// What the first frames decided of a packet, more of them leave so.
proof fn lemma_fate_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, m: int, n: int, x: Pkt)
    requires
        0 <= m <= n <= o->Opened_p.frames.len(),
        fate(h, cfg, l, q, o, m, x) is Some,
    ensures
        fate(h, cfg, l, q, o, n, x) == fate(h, cfg, l, q, o, m, x),
    decreases n - m,
{
    if m < n {
        lemma_fate_kept(h, cfg, l, q, o, m, n - 1, x);
        reveal_with_fuel(fate, 1);
    }
}

/// So one frame alone is the one that declared a packet lost.
proof fn lemma_frame_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, m: int, j: int, x: Pkt)
    requires
        lost_by_frame(h, cfg, l, q, o, x, m),
        lost_by_frame(h, cfg, l, q, o, x, j),
    ensures
        m == j,
{
    if m < j {
        lemma_fate_kept(h, cfg, l, q, o, m, j - 1, x);
    }
    if j < m {
        lemma_fate_kept(h, cfg, l, q, o, j, m - 1, x);
    }
}

/// The frame that the statement chooses left the estimate `rt`.
proof fn lemma_frame_chosen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, x: Addr, p: Pkt, rt: quic::api_spec::conn_api::SpecPathRtt)
    requires
        y is Opened,
        exists|m: int| #[trigger] lost_by_frame(h, cfg, l, a, y, p, m) && rtt_acked(h, cfg, l, a, y, m, x) == rt,
    ensures
        fate(h, cfg, l, a, y, y->Opened_p.frames.len() as int, p) == Some(true),
        rtt_acked(h, cfg, l, a, y, choose|j: int| #[trigger] lost_by_frame(h, cfg, l, a, y, p, j), x) == rt,
{
    hide(fate);
    hide(rtt_acked);
    let n = y->Opened_p.frames.len() as int;
    let m = choose|m: int| #[trigger] lost_by_frame(h, cfg, l, a, y, p, m) && rtt_acked(h, cfg, l, a, y, m, x) == rt;
    reveal(lost_by_frame);
    lemma_fate_kept(h, cfg, l, a, y, m, n, p);
    let j = choose|j: int| #[trigger] lost_by_frame(h, cfg, l, a, y, p, j);
    lemma_frame_one(h, cfg, l, a, y, m, j, p);
}

proof fn lemma_opened_keeps(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        y is Opened,
    ensures
        pkts(h, a.push(y)) == pkts(h, a),
        tls(h, cfg, l, a.push(y)) == tls(h, cfg, l, a),
{
    assert(a.push(y).drop_last() =~= a);
    assert(pkts(h, a.push(y)) =~= pkts(h, a));
}

/// The round trip of a loss that the last packet's frames found.
proof fn lemma_rtt_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Seq<Act>, a: Seq<Act>, y: Act, p: Pkt, x: Addr, rt: quic::api_spec::conn_api::SpecPathRtt)
    requires
        latest_opened(d) == Some(a.len() as int),
        d.take(a.len() as int) == a,
        d[a.len() as int] == y,
        fate(h, cfg, l, a, y, y->Opened_p.frames.len() as int, p) == Some(true),
        rtt_acked(h, cfg, l, a, y, choose|j: int| #[trigger] lost_by_frame(h, cfg, l, a, y, p, j), x) == rt,
    ensures
        lost_rtt(h, cfg, l, d, p, x) == rt,
{
    hide(fate);
    hide(rtt);
    hide(rtt_acked);
    hide(lost_by_frame);
}

#[verifier::spinoff_prover]
proof fn lemma_duration_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, d: Seq<Act>, k: PacketKind, pn: u64, x: Addr, p: Pkt, rt: quic::api_spec::conn_api::SpecPathRtt, mad: u64)
    requires
        d == c.take(lost_first(c, k, pn)),
        find_pkt(pkts(h, d), k, pn) == Some(p),
        p.counts,
        lost_rtt(h, cfg, l, d, p, x) == rt,
        their_mad(tls(h, cfg, l, d).1) == mad,
    ensures
        lost_duration(h, cfg, l, c, k, pn, x) == pc_duration(rt, mad),
{
    hide(is_lost);
    hide(lost_rtt);
    hide(rtt);
    hide(tls);
    hide(pkts);
    hide(find_pkt);
}

/// The duration of a packet that the frames of `y` declared lost, after the losses `ys` of it and before it.
#[verifier::spinoff_prover]
proof fn lemma_frame_price(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, ys: Seq<Act>, k: PacketKind, pn: u64, x: Addr, p: Pkt, rt: quic::api_spec::conn_api::SpecPathRtt)
    requires
        y is Opened,
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
        is_lost(a.push(y) + ys, k, pn),
        !is_lost(a.push(y), k, pn),
        find_pkt(pkts(h, a), k, pn) == Some(p),
        p.counts,
        exists|m: int| #[trigger] lost_by_frame(h, cfg, l, a, y, p, m) && rtt_acked(h, cfg, l, a, y, m, x) == rt,
    ensures
        lost_duration(h, cfg, l, a.push(y) + ys, k, pn, x) == pc_duration(rt, their_mad(tls(h, cfg, l, a).1)),
{
    hide(their_mad);
    hide(lost_rtt);
    hide(fate);
    hide(rtt);
    hide(tls);
    hide(rtt_acked);
    hide(pkts);
    hide(find_pkt);
    hide(lost_by_frame);
    let b = a.push(y);
    let c = b + ys;
    let f = lemma_lost_at(c, k, pn);
    if f < b.len() {
        assert(b[f] == c[f]);
        assert(is_lost(b, k, pn));
    }
    let zs = ys.take(f - b.len());
    let d = c.take(f);
    assert(d =~= b + zs);
    assert forall|i: int| 0 <= i < zs.len() implies is_rec(#[trigger] zs[i]) by {
        assert(zs[i] == ys[i]);
    }
    lemma_rec_idle(h, b, zs);
    lemma_latest_rec(b, zs);
    assert(b.drop_last() =~= a);
    assert(latest_opened(d) == Some(a.len() as int));
    assert(d.take(a.len() as int) =~= a);
    assert(d[a.len() as int] == y);
    assert forall|i: int| 0 <= i < zs.len() implies !((#[trigger] zs[i]) is Tls) by {
        assert(is_rec(zs[i]));
    }
    lemma_tls_rec(h, cfg, l, b, zs);
    lemma_opened_keeps(h, cfg, l, a, y);
    lemma_frame_chosen(h, cfg, l, a, y, x, p, rt);
    lemma_rtt_of(h, cfg, l, d, a, y, p, x, rt);
    lemma_duration_of(h, cfg, l, c, d, k, pn, x, p, rt, their_mad(tls(h, cfg, l, a).1));
}

/// The frames' price of a packet, after the losses `us` and `ys` of the packet `y`.
proof fn lemma_price_after(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, us: Seq<Act>, ys: Seq<Act>, k: PacketKind, pn: u64, x: Addr, e: Pkt, rt: quic::api_spec::conn_api::SpecPathRtt, mad: u64)
    requires
        y is Opened,
        forall|t: int| 0 <= t < (us + ys).len() ==> is_rec(#[trigger] (us + ys)[t]),
        is_lost(a.push(y) + us + ys, k, pn),
        !is_lost(a.push(y), k, pn),
        find_pkt(pkts(h, a), k, pn) == Some(e),
        e.counts,
        exists|m: int| #[trigger] lost_by_frame(h, cfg, l, a, y, e, m) && rtt_acked(h, cfg, l, a, y, m, x) == rt,
        mad == their_mad(tls(h, cfg, l, a).1),
    ensures
        pc_duration(rt, mad) == lost_duration(h, cfg, l, a.push(y) + us + ys, k, pn, x),
{
    hide(rtt);
    hide(tls);
    hide(rtt_acked);
    hide(pkts);
    hide(find_pkt);
    hide(lost_by_frame);
    vstd::seq_lib::assert_seqs_equal!(a.push(y) + us + ys == a.push(y) + (us + ys));
    lemma_frame_price(h, cfg, l, a, y, us + ys, k, pn, x, e, rt);
}

/// Recovery's acts of the steps, and more losses, are all recovery's.
proof fn lemma_losses_rec(r: LdRun, addrs: Map<PathId, Addr>, i: int, w: int, ys: Seq<Act>)
    requires
        forall|t: int| 0 <= t < ys.len() ==> (#[trigger] ys[t]) is Lost,
    ensures
        forall|t: int| 0 <= t < (run_acts(r, addrs, i, w) + ys).len() ==> is_rec(#[trigger] (run_acts(r, addrs, i, w) + ys)[t]),
{
    let u = run_acts(r, addrs, i, w);
    lemma_steps_rec(r, addrs, i, w);
    assert forall|t: int| 0 <= t < (u + ys).len() implies is_rec(#[trigger] (u + ys)[t]) by {
        if t < u.len() {
            assert((u + ys)[t] == u[t] && is_rec(u[t]));
        } else {
            assert((u + ys)[t] == ys[t - u.len()]);
            assert(ys[t - u.len()] is Lost);
        }
    }
}

proof fn lemma_stands_ok(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, addrs: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        stands(h, a, r, i, addrs, p, x),
    ensures
        ld_ok(r),
        0 <= i <= r.steps.len(),
{
    reveal(stands);
}

/// One packet of a step's losses.
/// The packet of one of a step's losses: known to the acts, not yet lost in them, and dated by one of the frames.
#[verifier::spinoff_prover]
proof fn lemma_one_dated(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, w: int, addrs: Map<PathId, Addr>, p: PathId, x: Addr, q: int) -> (e: Pkt)
    requires
        y is Opened,
        stands(h, a, r, i, addrs, p, x),
        i <= w < r.steps.len(),
        r.steps[w].act is Lost,
        r.at(w).v.rtt.contains_key(path_slot(p)),
        doom_at(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(w), r.steps[w].act),
        agrees(a.push(y) + run_acts(r, addrs, i, w), r, w),
        0 <= q < r.steps[w].act->Lost_n <= r.at(w).fl[sp(r.steps[w].act->Lost_k)].len(),
    ensures
        ({
            let k = r.steps[w].act->Lost_k;
            let c = a.push(y) + run_acts(r, addrs, i, w) + step_acts(r.at(w), r.steps[w].act, r.steps[w].to, addrs);
            let pn = r.at(w).fl[sp(k)][q].pn;
            &&& is_lost(c, k, pn) && !is_lost(a.push(y), k, pn)
            &&& r.steps[w].act->Lost_mad == their_mad(tls(h, cfg, l, a).1)
            &&& find_pkt(pkts(h, a), k, pn) == Some(e) && e.counts
            &&& exists|m: int| #[trigger] lost_by_frame(h, cfg, l, a, y, e, m) && rtt_acked(h, cfg, l, a, y, m, x) == r.at(w).v.rtt[path_slot(p)]
        }),
{
    hide(fate);
    hide(rtt);
    hide(tls);
    hide(rtt_acked);
    hide(pkts);
    hide(find_pkt);
    hide(lost_by_frame);
    hide(run_acts);
    let (s, act, t, z) = (r.at(w), r.steps[w].act, r.at(w + 1), path_slot(p));
    let (k, n, mad) = (act->Lost_k, act->Lost_n, act->Lost_mad);
    let c = a.push(y) + run_acts(r, addrs, i, w);
    let ys = step_acts(s, act, r.steps[w].to, addrs);
    assert(ys =~= lost_acts(k, s.fl[sp(k)], n));
    let pn = s.fl[sp(k)][q].pn;
    assert((c + ys)[c.len() + q] == (Act::Lost { k, pn }));
    assert(holds(s.fl[sp(k)], pn));
    assert(!decided(c, k, pn)) by {
        reveal(agrees);
    }
    assert(!is_lost(a.push(y), k, pn)) by {
        if is_lost(a.push(y), k, pn) {
            let e = a.push(y);
            let f = choose|f: int| 0 <= f < e.len() && ((#[trigger] e[f]) matches Act::Lost { k: k2, pn: m } && k2 == k && m == pn);
            assert(c[f] == e[f]);
        }
    }
    let (e, j) = lemma_known(h, a, r, i, w, addrs, p, x, k, q);
    let d = detects(s, act);
    assert(d.len() == n && d[q].r == s.fl[sp(k)][q] && d[q].lost && d[q].space == sp(k));
    assert(doom(h, cfg, l, a, y, y->Opened_p.frames.len() as int, d[q]));
    assert(dated(h, cfg, l, a, y, y->Opened_p.frames.len() as int, s.v.rtt, d[q]));
    assert(k == y->Opened_p.kind);
    assert(pkts(h, a)[j].to == x);
    e
}

#[verifier::spinoff_prover]
proof fn lemma_priced_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, w: int, addrs: Map<PathId, Addr>, p: PathId, x: Addr, q: int)
    requires
        y is Opened,
        stands(h, a, r, i, addrs, p, x),
        i <= w < r.steps.len(),
        r.steps[w].act is Lost,
        r.at(w).v.rtt.contains_key(path_slot(p)),
        doom_at(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(w), r.steps[w].act),
        agrees(a.push(y) + run_acts(r, addrs, i, w), r, w),
        0 <= q < r.steps[w].act->Lost_n <= r.at(w).fl[sp(r.steps[w].act->Lost_k)].len(),
    ensures
        ({
            let (k, mad) = (r.steps[w].act->Lost_k, r.steps[w].act->Lost_mad);
            let c = a.push(y) + run_acts(r, addrs, i, w) + step_acts(r.at(w), r.steps[w].act, r.steps[w].to, addrs);
            let pn = r.at(w).fl[sp(k)][q].pn;
            is_lost(c, k, pn) && pc_duration(r.at(w).v.rtt[path_slot(p)], mad) == lost_duration(h, cfg, l, c, k, pn, x)
        }),
{
    hide(rtt);
    hide(tls);
    hide(rtt_acked);
    hide(pkts);
    hide(find_pkt);
    hide(lost_by_frame);
    hide(run_acts);
    hide(doom_at);
    let (s, act, z) = (r.at(w), r.steps[w].act, path_slot(p));
    let k = act->Lost_k;
    let c = a.push(y) + run_acts(r, addrs, i, w);
    let ys = step_acts(s, act, r.steps[w].to, addrs);
    let pn = s.fl[sp(k)][q].pn;
    let e = lemma_one_dated(h, cfg, l, a, y, r, i, w, addrs, p, x, q);
    assert(ys =~= lost_acts(k, s.fl[sp(k)], act->Lost_n));
    let u = run_acts(r, addrs, i, w);
    lemma_losses_rec(r, addrs, i, w, ys);
    lemma_price_after(h, cfg, l, a, y, u, ys, k, pn, x, e, s.v.rtt[z], act->Lost_mad);
}

#[verifier::spinoff_prover]
proof fn lemma_priced_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, w: int, addrs: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        y is Opened,
        stands(h, a, r, i, addrs, p, x),
        i <= w < r.steps.len(),
        r.steps[w].act is Lost,
        r.at(w).v.rtt.contains_key(path_slot(p)),
        doom_at(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(w), r.steps[w].act),
        agrees(a.push(y) + run_acts(r, addrs, i, w), r, w),
        0 <= r.steps[w].act->Lost_n <= r.at(w).fl[sp(r.steps[w].act->Lost_k)].len(),
    ensures
        ({
            let (k, n, mad) = (r.steps[w].act->Lost_k, r.steps[w].act->Lost_n, r.steps[w].act->Lost_mad);
            let c = a.push(y) + run_acts(r, addrs, i, w) + step_acts(r.at(w), r.steps[w].act, r.steps[w].to, addrs);
            forall|q: int|
                0 <= q < n && r.at(w).fl[sp(k)][q].ack_eliciting ==> {
                    let pn = (#[trigger] r.at(w).fl[sp(k)][q]).pn;
                    is_lost(c, k, pn) && pc_duration(r.at(w).v.rtt[path_slot(p)], mad) == lost_duration(h, cfg, l, c, k, pn, x)
                }
        }),
{
    hide(doom_at);
    hide(run_acts);
    hide(step_acts);
    let (k, n, mad) = (r.steps[w].act->Lost_k, r.steps[w].act->Lost_n, r.steps[w].act->Lost_mad);
    let c = a.push(y) + run_acts(r, addrs, i, w) + step_acts(r.at(w), r.steps[w].act, r.steps[w].to, addrs);
    assert forall|q: int| 0 <= q < n && r.at(w).fl[sp(k)][q].ack_eliciting implies {
        let pn = (#[trigger] r.at(w).fl[sp(k)][q]).pn;
        is_lost(c, k, pn) && pc_duration(r.at(w).v.rtt[path_slot(p)], mad) == lost_duration(h, cfg, l, c, k, pn, x)
    } by {
        lemma_priced_one(h, cfg, l, a, y, r, i, w, addrs, p, x, q);
    }
}

/// One step's losses.
#[verifier::spinoff_prover]
proof fn lemma_priced_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, w: int, addrs: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        y is Opened,
        stands(h, a, r, i, addrs, p, x),
        i <= w < r.steps.len(),
        r.steps[w].act is Lost,
        r.at(w).v.rtt.contains_key(path_slot(p)),
        doom_at(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(w), r.steps[w].act),
        agrees(a.push(y) + run_acts(r, addrs, i, w), r, w),
        priced(h, cfg, l, a.push(y) + run_acts(r, addrs, i, w), r.at(w), path_slot(p), x),
    ensures
        priced(h, cfg, l, a.push(y) + run_acts(r, addrs, i, w) + step_acts(r.at(w), r.steps[w].act, r.steps[w].to, addrs), r.at(w + 1), path_slot(p), x),
{
    hide(doom_at);
    hide(run_acts);
    let (s, act, t, z) = (r.at(w), r.steps[w].act, r.at(w + 1), path_slot(p));
    let (k, n, mad) = (act->Lost_k, act->Lost_n, act->Lost_mad);
    let c = a.push(y) + run_acts(r, addrs, i, w);
    let ys = step_acts(s, act, r.steps[w].to, addrs);
    lemma_stands_ok(h, a, r, i, addrs, p, x);
    quic::api_spec::ld_thm::lemma_at(r, w);
    quic::api_spec::ld_thm::lemma_shaped(r, w);
    quic::api_spec::ld_fate::lemma_picks(s, act, t);
    assert(0 <= n <= s.fl[sp(k)].len());
    lemma_priced_all(h, cfg, l, a, y, r, i, w, addrs, p, x);
    lemma_priced_lost(h, cfg, l, c, ys, s, act, t, z, x);
}

/// The packet of a record in flight.
proof fn lemma_known(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, w: int, addrs: Map<PathId, Addr>, p: PathId, x: Addr, k: PacketKind, q: int) -> (e: (Pkt, int))
    requires
        stands(h, a, r, i, addrs, p, x),
        0 <= w < r.steps.len(),
        0 <= q < r.at(w).fl[sp(k)].len(),
    ensures
        ({
            let (e, j) = e;
            &&& 0 <= j < pkts(h, a).len() && pkts(h, a)[j] == e
            &&& find_pkt(pkts(h, a), k, r.at(w).fl[sp(k)][q].pn) == Some(e)
            &&& e.k == k && e.pn == r.at(w).fl[sp(k)][q].pn && e.counts && e.to == x
        }),
{
    assert(ld_ok(r) && apart_all(pkts(h, a)) && homed(r, path_slot(p)) && unreset(r)) by {
        reveal(stands);
    }
    let n = lemma_aloft_sent(r, w, k, q);
    let j = lemma_nth_flown(h, a, r, i, addrs, p, x, n);
    let e = pkts(h, a)[j];
    let pn = r.at(w).fl[sp(k)][q].pn;
    crate::fated::lemma_find(pkts(h, a), k, pn);
    let got = find_pkt(pkts(h, a), k, pn)->0;
    let j2 = choose|j2: int| 0 <= j2 < pkts(h, a).len() && #[trigger] pkts(h, a)[j2] == got;
    assert(j2 == j) by {
        reveal(apart_all);
    }
    (e, j)
}

/// Every step of the packet's keeps it: `v` is where its last ACK frame's end.
pub proof fn lemma_priced_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, v: int, addrs: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        y is Opened,
        stands(h, a, r, i, addrs, p, x),
        all_judged(h, a),
        priced(h, cfg, l, a, r.at(i), path_slot(p), x),
        i <= v <= r.steps.len(),
        doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        forall|w: int| i <= w < v ==> !((#[trigger] r.steps[w]).act is Pump),
    ensures
        priced(h, cfg, l, a.push(y) + run_acts(r, addrs, i, v), r.at(v), path_slot(p), x),
    decreases v - i,
{
    let z = path_slot(p);
    let b = a.push(y);
    if v == i {
        lemma_priced_more(h, cfg, l, a, seq![y], r.at(i), z, x);
        assert(a + seq![y] =~= b);
        assert(b + run_acts(r, addrs, i, v) =~= b);
    } else {
        let w = v - 1;
        assert(doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, w) && doom_at(
            h,
            cfg,
            l,
            a,
            y,
            y->Opened_p.frames.len() as int,
            r.at(w),
            r.steps[w].act,
        )) by {
            reveal(doomed);
        }
        lemma_priced_packet(h, cfg, l, a, y, r, i, w, addrs, p, x);
        let c = b + run_acts(r, addrs, i, w);
        let ys = step_acts(r.at(w), r.steps[w].act, r.steps[w].to, addrs);
        assert(ld_ok(r) && 0 <= i) by {
            reveal(stands);
        }
        assert(b + run_acts(r, addrs, i, v) =~= c + ys);
        quic::api_spec::ld_thm::lemma_at(r, w);
        if r.steps[w].act is Lost {
            assert(homed(r, z)) by {
                reveal(stands);
            }
            lemma_homed(r, z, w);
            lemma_agrees_at(h, a, y, r, i, w, addrs, p, x);
            lemma_priced_at(h, cfg, l, a, y, r, i, w, addrs, p, x);
        } else {
            lemma_priced_keep(h, cfg, l, c, ys, r.at(w), r.steps[w].act, r.at(v), z, x);
        }
    }
}

/// So after the packet, where its last ACK frame's steps end.
pub proof fn lemma_packet_priced(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, v: int, addrs: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        y is Opened,
        stands(h, a, r, i, addrs, p, x),
        all_judged(h, a),
        sync(h, cfg, l, a, r.at(i), path_slot(p), x),
        i <= v <= r.steps.len(),
        doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        forall|w: int| i <= w < v ==> rx_step((#[trigger] r.steps[w]).act),
    ensures
        priced(h, cfg, l, a.push(y) + run_acts(r, addrs, i, v), r.at(v), path_slot(p), x),
{
    assert(priced(h, cfg, l, a, r.at(i), path_slot(p), x)) by {
        reveal(sync);
    }
    assert forall|w: int| i <= w < v implies !((#[trigger] r.steps[w]).act is Pump) by {
        assert(rx_step(r.steps[w].act));
    }
    lemma_priced_packet(h, cfg, l, a, y, r, i, v, addrs, p, x);
}

proof fn lemma_agrees_at(h: Seq<Ev>, a: Seq<Act>, y: Act, r: LdRun, i: int, w: int, addrs: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        y is Opened,
        stands(h, a, r, i, addrs, p, x),
        all_judged(h, a),
        i <= w <= r.steps.len(),
    ensures
        agrees(a.push(y) + run_acts(r, addrs, i, w), r, w),
{
    crate::home_ack::lemma_packet_judged(h, a, y, r, i, w, addrs, p, x);
}

} // verus!
