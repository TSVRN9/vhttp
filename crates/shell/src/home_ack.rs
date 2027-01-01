//! A packet with ACK frames in the life of a client that stays at one address (`home`): what recovery holds before it is what the acts so
//! far say is in flight, so `fated` says how its frames move both alike.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fated::*;
use crate::home::*;
use crate::decided::{agrees, all_judged, all_there, decided, lemma_agrees_as, lemma_idle_acts, sent_by};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, lemma_gone_step};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::doomed::*;
use crate::ruling::*;
use crate::late::*;
use crate::home_wait::*;
use crate::home_near::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, lemma_sents_grow, sent_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, elic, flying, in_flight};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::out_packet_len;
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// `f` left in flight as `y`.
pub open spec fn flew_as(f: Flown, y: Pkt) -> bool {
    y.counts && f.p.kind == y.k && f.p.pn == y.pn && f.t == y.time && f.to == y.to && elic(f.p) == y.eliciting && y.size == out_packet_len(f.p)
        && y.probe == path_probe(f.p.frames)
}

pub proof fn lemma_flying_at(ps: Seq<SpecOutPacket>, i: int) -> (m: int)
    requires
        0 <= i < ps.len(),
        in_flight(ps[i]),
    ensures
        0 <= m < flying(ps).len(),
        flying(ps)[m] == ps[i],
    decreases ps.len(),
{
    if i == ps.len() - 1 {
        flying(ps).len() - 1
    } else {
        assert(ps.drop_last()[i] == ps[i]);
        lemma_flying_at(ps.drop_last(), i)
    }
}

pub proof fn lemma_flying_from(ps: Seq<SpecOutPacket>, m: int) -> (i: int)
    requires
        0 <= m < flying(ps).len(),
    ensures
        0 <= i < ps.len(),
        ps[i] == flying(ps)[m],
        in_flight(ps[i]),
    decreases ps.len(),
{
    let d = ps.drop_last();
    if m < flying(d).len() {
        let i = lemma_flying_from(d, m);
        assert(d[i] == ps[i]);
        i
    } else {
        ps.len() - 1
    }
}

pub proof fn lemma_as_pkt(p: SpecOutPacket, t: u64, to: Addr)
    ensures
        pkt_of(t, to, p).counts ==> in_flight(p) && flew_as(Flown { p, t, to }, pkt_of(t, to, p)),
        elic(p) ==> pkt_of(t, to, p).counts,
{
    assert(elic(p) == eliciting(p.frames));
}

/// A packet that counts left in flight.
pub proof fn lemma_pkt_flown(h: Seq<Ev>, a: Seq<Act>, i: int) -> (m: int)
    requires
        0 <= i < pkts(h, a).len(),
        pkts(h, a)[i].counts,
    ensures
        0 <= m < flights(h, a).len(),
        flew_as(flights(h, a)[m], pkts(h, a)[i]),
    decreases a.len(),
{
    let b = a.drop_last();
    if i < pkts(h, b).len() {
        assert(pkts(h, a)[i] == pkts(h, b)[i]);
        let m = lemma_pkt_flown(h, b, i);
        assert(flights(h, a)[m] == flights(h, b)[m]);
        m
    } else {
        let ps = a.last()->Sent_ps;
        let at = a.last()->Sent_at;
        lemma_as_pkt(ps[i - pkts(h, b).len()], ev_now(h[at]), ev_peer(h[at]));
        let m = lemma_flying_at(ps, i - pkts(h, b).len());
        assert(flights(h, a)[flights(h, b).len() + m] == flown(h[at], ps)[m]);
        flights(h, b).len() + m
    }
}

/// ... and an ack-eliciting packet that left in flight counts.
pub proof fn lemma_flown_pkt(h: Seq<Ev>, a: Seq<Act>, m: int) -> (i: int)
    requires
        0 <= m < flights(h, a).len(),
        elic(flights(h, a)[m].p),
    ensures
        0 <= i < pkts(h, a).len(),
        flew_as(flights(h, a)[m], pkts(h, a)[i]),
    decreases a.len(),
{
    let b = a.drop_last();
    if m < flights(h, b).len() {
        let i = lemma_flown_pkt(h, b, m);
        assert(pkts(h, a)[i] == pkts(h, b)[i]);
        i
    } else {
        let ps = a.last()->Sent_ps;
        let at = a.last()->Sent_at;
        let i = lemma_flying_from(ps, m - flights(h, b).len());
        lemma_as_pkt(ps[i], ev_now(h[at]), ev_peer(h[at]));
        assert(pkts(h, a)[pkts(h, b).len() + i] == pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[i]));
        assert(flights(h, a)[m] == flown(h[at], ps)[m - flights(h, b).len()]);
        pkts(h, b).len() + i
    }
}

/// No two packets of a space have one number.
pub open spec fn apart_all(xs: Seq<Pkt>) -> bool {
    forall|i: int, j: int| 0 <= i < j < xs.len() ==> !((#[trigger] xs[i]).k == (#[trigger] xs[j]).k && xs[i].pn == xs[j].pn)
}

/// The connection has path `p` alone, to `x`.
pub open spec fn one_addr(m: Map<PathId, Addr>, p: PathId, x: Addr) -> bool {
    m.contains_key(p) && m[p] == x && forall|q: PathId| #[trigger] m.contains_key(q) ==> q == p
}

/// The history `r` of a connection on path `p` to `x` alone, whose life sent just what `a` says, stands at step `i` where `a` does.
#[verifier::opaque]
pub open spec fn stands(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr) -> bool {
    &&& ld_ok(r)
    &&& homed(r, path_slot(p))
    &&& unreset(r)
    &&& 0 <= i <= r.steps.len()
    &&& one_addr(m, p, x)
    &&& tied(sents(r.steps), flights(h, a), m)
    &&& sents(r.steps.take(i)) == sents(r.steps)
    &&& agrees(a, r, i)
    &&& homebody(h, a, x)
    &&& a.len() > 0
    &&& a[0] is Opened || a[0] is Refused
    &&& apart_all(pkts(h, a))
}

/// The packet sent `n`th.
pub proof fn lemma_nth_flown(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr, n: int) -> (j: int)
    requires
        stands(h, a, r, i, m, p, x),
        0 <= n < sents(r.steps).len(),
    ensures
        n < flights(h, a).len(),
        0 <= j < pkts(h, a).len(),
        flew_as(flights(h, a)[n], pkts(h, a)[j]),
        ({
            let (s, y) = (sents(r.steps)[n], pkts(h, a)[j]);
            s.0 == y.k && s.1.pn == y.pn && s.1.time == y.time && s.1.path == path_slot(p) && y.to == x && y.eliciting
        }),
{
    reveal(stands);
    reveal(tied);
    assert(recorded(sents(r.steps)[n], flights(h, a)[n], m));
    lemma_sents_eliciting(r, i);
    assert(sents(r.steps.take(i))[n].1.ack_eliciting);
    lemma_flown_pkt(h, a, n)
}

/// All that `a` sent in flight went to `x` and asks for an ACK.
pub proof fn lemma_stands_pkts(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        stands(h, a, r, i, m, p, x),
    ensures
        forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).counts ==> pkts(h, a)[j].to == x && pkts(h, a)[j].eliciting,
{
    assert forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).counts implies pkts(h, a)[j].to == x && pkts(h, a)[j].eliciting by {
        let n = lemma_pkt_flown(h, a, j);
        assert(n < sents(r.steps).len()) by {
            reveal(stands);
            reveal(tied);
        }
        let j2 = lemma_nth_flown(h, a, r, i, m, p, x, n);
        assert(j2 == j) by {
            reveal(stands);
        }
    }
}

/// What is in flight in a space not given up is what the acts say is.
pub proof fn lemma_aloft_is(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr, k: PacketKind, j: int)
    requires
        stands(h, a, r, i, m, p, x),
        r.at(i).v.space_gen[sp(k)] == 0,
        0 <= j < pkts(h, a).len(),
        pkts(h, a)[j].k == k && pkts(h, a)[j].counts,
    ensures
        !decided(a, k, pkts(h, a)[j].pn) == aloft(r.at(i).fl[sp(k)], pkts(h, a)[j], path_slot(p)),
{
    let (y, fl) = (pkts(h, a)[j], r.at(i).fl[sp(k)]);
    if decided(a, k, y.pn) {
        reveal(stands);
        reveal(agrees);
        assert(!holds(fl, y.pn));
        if aloft(fl, y, path_slot(p)) {
            let w = choose|w: int| 0 <= w < fl.len() && rec_is(#[trigger] fl[w], y, path_slot(p));
            assert(fl[w].pn == y.pn);
        }
    } else {
        let n = lemma_pkt_flown(h, a, j);
        assert(n < sents(r.steps).len()) by {
            reveal(stands);
            reveal(tied);
        }
        let j2 = lemma_nth_flown(h, a, r, i, m, p, x, n);
        assert(holds(fl, y.pn) && ld_ok(r) && 0 <= i <= r.steps.len() && apart_all(pkts(h, a))) by {
            reveal(stands);
            assert(sents(r.steps.take(i))[n].0 == k && sents(r.steps.take(i))[n].1.pn == y.pn);
            assert(sent_in(r, i, k, y.pn));
            reveal(agrees);
            reveal(all_there);
        }
        let w = choose|w: int| 0 <= w < fl.len() && (#[trigger] fl[w]).pn == y.pn;
        let n3 = lemma_aloft_sent(r, i, k, w);
        let j3 = lemma_nth_flown(h, a, r, i, m, p, x, n3);
        assert(j3 == j);
        assert(rec_is(fl[w], y, path_slot(p)));
    }
}

pub proof fn lemma_aloft_from(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr, k: PacketKind, w: int)
    requires
        stands(h, a, r, i, m, p, x),
        0 <= w < r.at(i).fl[sp(k)].len(),
    ensures
        of_pkt(pkts(h, a), k, r.at(i), path_slot(p), w),
{
    assert(ld_ok(r) && 0 <= i <= r.steps.len() && homed(r, path_slot(p)) && unreset(r)) by {
        reveal(stands);
    }
    let n = lemma_aloft_sent(r, i, k, w);
    let j = lemma_nth_flown(h, a, r, i, m, p, x, n);
    lemma_unreset(r, path_slot(p), i);
    assert(rec_is(r.at(i).fl[sp(k)][w], pkts(h, a)[j], path_slot(p)));
}

/// Where a packet with ACK frames begins, `fated::mid` holds.
pub proof fn lemma_mid_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        stands(h, a, r, i, m, p, x),
        sync(h, cfg, l, a, r.at(i), path_slot(p), x),
        o is Opened,
        home_act(h, o, x),
        r.at(i).v.space_gen[sp(o->Opened_p.kind)] == 0,
    ensures
        mid(h, cfg, l, a, o, 0, r.at(i), path_slot(p), x),
        one_home(h, cfg, l, a, o, x),
{
    let (z, s, q, xs) = (path_slot(p), r.at(i), o->Opened_p, pkts(h, a));
    let k = q.kind;
    assert(ld_ok(r) && 0 <= i <= r.steps.len() && homed(r, z) && homebody(h, a, x) && a.len() > 0 && (a[0] is Opened || a[0] is Refused) && apart_all(xs)) by {
        reveal(stands);
    }
    lemma_homed(r, z, i);
    assert forall|n: int| 0 <= n <= q.frames.len() implies !#[trigger] confirms(h, a.push(cut_to(o, n)), x) by {
        lemma_cut_home(h, a, o, n, x);
    }
    lemma_stands_pkts(h, a, r, i, m, p, x);
    lemma_home_path(h, cfg, l, a, x);
    assert forall|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).counts implies xs[j].to == x && !too_old(h, a, xs[j]) by {
        lemma_home_old(h, a, x, xs[j]);
    }
    let open = |y: Pkt| fate(h, cfg, l, a, o, 0, y) is None;
    assert forall|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].counts implies open(xs[j]) == aloft(s.fl[sp(k)], xs[j], z) by {
        lemma_aloft_is(h, a, r, i, m, p, x, k, j);
    }
    assert forall|w: int| 0 <= w < s.fl[sp(k)].len() implies #[trigger] of_pkt(xs, k, s, z, w) by {
        lemma_aloft_from(h, a, r, i, m, p, x, k, w);
    }
    assert(alone(s, z)) by {
        assert(s.v.rtt.dom().contains(z) && s.v.cc.dom().contains(z));
        assert forall|v: PathId| #[trigger] s.v.rtt.contains_key(v) implies v == z by {
            assert(s.v.rtt.dom().contains(v));
        }
    }
    assert(s.la[sp(k)] == top_after(h, a, o, 0)) by {
        reveal(sync);
        assert(q.frames.take(0) =~= Seq::<SpecFrame>::empty());
        assert(frs(k, q.pn, 0, arbitrary(), q.frames.take(0)) =~= Seq::<Fr>::empty());
    }
    assert(s.v.rtt[z] == rtt_acked(h, cfg, l, a, o, 0, x)) by {
        reveal(sync);
        assert(!confirms(h, a.push(cut_to(o, 0)), x));
    }
    reveal(mid);
}

// =====================================================================================================================
// A packet
// =====================================================================================================================

pub(crate) proof fn lemma_top_cat(fs: Seq<Fr>, gs: Seq<Fr>, k: PacketKind)
    ensures
        top_named(fs + gs, k) == top_of(top_named(fs, k), top_named(gs, k)),
    decreases gs.len(),
{
    if gs.len() == 0 {
        assert(fs + gs =~= fs);
    } else {
        lemma_top_cat(fs, gs.drop_last(), k);
        assert((fs + gs).drop_last() =~= fs + gs.drop_last());
        assert((fs + gs).last() == gs.last());
    }
}

/// The largest number that a packet's ACK frames name: whatever the packet's number, time and sender.
pub(crate) proof fn lemma_top_frs(k: PacketKind, k2: PacketKind, pn: u64, t: u64, p: Addr, t2: u64, p2: Addr, fs: Seq<SpecFrame>)
    ensures
        top_named(frs(k, pn, t, p, fs), k2) == top_named(frs(k, pn, t2, p2, fs), k2),
        k2 != k ==> top_named(frs(k, pn, t, p, fs), k2) is None,
        (forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]) is Ack)) ==> top_named(frs(k, pn, t, p, fs), k2) is None,
    decreases fs.len(),
{
    if fs.len() > 0 {
        let gs = fs.drop_last();
        lemma_top_frs(k, k2, pn, t, p, t2, p2, gs);
        assert(frs(k, pn, t, p, fs).drop_last() =~= frs(k, pn, t, p, gs));
        assert(frs(k, pn, t2, p2, fs).drop_last() =~= frs(k, pn, t2, p2, gs));
        if forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]) is Ack) {
            assert forall|i: int| 0 <= i < gs.len() implies !((#[trigger] gs[i]) is Ack) by {
                assert(gs[i] == fs[i]);
            }
            assert(!(fs[fs.len() - 1] is Ack));
        }
    }
}

pub proof fn lemma_opened_tops(h: Seq<Ev>, a: Seq<Act>, y: Act, k2: PacketKind)
    requires
        y is Opened,
    ensures
        ({
            let p = y->Opened_p;
            let t = top_named(frames_in(h, a.push(y)), k2);
            &&& k2 == p.kind ==> t == top_after(h, a, y, p.frames.len() as int)
            &&& k2 != p.kind || (forall|i: int| 0 <= i < p.frames.len() ==> !((#[trigger] p.frames[i]) is Ack)) ==> t == top_named(frames_in(h, a), k2)
        }),
{
    let (p, b) = (y->Opened_p, a.push(y));
    assert(b.drop_last() =~= a);
    let gs = frs(p.kind, p.pn, time_of(h, b), ev_peer(h[y->Opened_at]), p.frames);
    lemma_top_cat(frames_in(h, a), gs, k2);
    lemma_top_frs(p.kind, k2, p.pn, time_of(h, b), ev_peer(h[y->Opened_at]), 0, arbitrary(), p.frames);
    assert(p.frames.take(p.frames.len() as int) =~= p.frames);
}

/// No frame of the packet `y` is an ACK, so it leaves the round trip.
pub proof fn lemma_quiet_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, n: int, x: Addr)
    requires
        y is Opened,
        homebody(h, a, x),
        home_act(h, y, x),
        0 <= n <= y->Opened_p.frames.len(),
        forall|i: int| 0 <= i < y->Opened_p.frames.len() ==> !((#[trigger] y->Opened_p.frames[i]) is Ack),
    ensures
        rtt_acked(h, cfg, l, a, y, n, x) == rtt(h, cfg, l, a, x),
    decreases n,
{
    lemma_cut_home(h, a, y, n, x);
    if n > 0 {
        lemma_quiet_rtt(h, cfg, l, a, y, n - 1, x);
        assert(!(y->Opened_p.frames[n - 1] is Ack));
    }
}

/// The first `n` frames of `y` confirm no address either.
proof fn lemma_cut_home(h: Seq<Ev>, a: Seq<Act>, y: Act, n: int, x: Addr)
    requires
        y is Opened,
        homebody(h, a, x),
        home_act(h, y, x),
        0 <= n <= y->Opened_p.frames.len(),
    ensures
        !confirms(h, a.push(cut_to(y, n)), x),
{
    let fs = y->Opened_p.frames;
    assert(no_reply(fs.take(n))) by {
        assert forall|v: int| 0 <= v < n implies !((#[trigger] fs.take(n)[v]) is PathResponse) by {
            assert(fs.take(n)[v] == fs[v]);
        }
    }
    lemma_home_push(h, a, cut_to(y, n), x);
    lemma_home_confirms(h, a.push(cut_to(y, n)), x, x);
}

/// Steps `i` to `m`, then to `j`.
pub proof fn lemma_run_split(r: LdRun, addrs: Map<PathId, Addr>, i: int, m: int, j: int)
    requires
        0 <= i <= m <= j <= r.steps.len(),
    ensures
        run_acts(r, addrs, i, j) == run_acts(r, addrs, i, m) + run_acts(r, addrs, m, j),
    decreases j - m,
{
    if m == j {
        assert(run_acts(r, addrs, i, m) + run_acts(r, addrs, m, j) =~= run_acts(r, addrs, i, j));
    } else {
        lemma_run_split(r, addrs, i, m, j - 1);
        assert(run_acts(r, addrs, i, j) =~= run_acts(r, addrs, i, m) + run_acts(r, addrs, m, j));
    }
}

/// Steps of no frame make no acts.
pub proof fn lemma_run_idle(r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    requires
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> no_frames((#[trigger] r.steps[v]).act),
    ensures
        run_acts(r, addrs, i, j) == Seq::<Act>::empty(),
    decreases j - i,
{
    if i < j {
        lemma_run_idle(r, addrs, i, j - 1);
        assert(no_frames(r.steps[j - 1].act));
        assert(run_acts(r, addrs, i, j) =~= Seq::<Act>::empty());
    }
}

/// The acts of a packet's steps acknowledge packets or lose them.
proof fn lemma_run_mute(r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    requires
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> rx_step((#[trigger] r.steps[v]).act),
    ensures
        forall|v: int| 0 <= v < run_acts(r, addrs, i, j).len() ==> mute_act(#[trigger] run_acts(r, addrs, i, j)[v]),
    decreases j - i,
{
    if i < j {
        lemma_run_mute(r, addrs, i, j - 1);
        let (xs, ys) = (run_acts(r, addrs, i, j - 1), step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs));
        assert(rx_step(r.steps[j - 1].act));
        assert forall|v: int| 0 <= v < run_acts(r, addrs, i, j).len() implies mute_act(#[trigger] run_acts(r, addrs, i, j)[v]) by {
            if v < xs.len() {
                assert(run_acts(r, addrs, i, j)[v] == xs[v]);
            } else {
                assert(run_acts(r, addrs, i, j)[v] == ys[v - xs.len()]);
            }
        }
    }
}

/// The frames of the packet `y` took the history from `e0` to `e1`, both on the way to `r`.
pub open spec fn took(r: LdRun, e0: LdRun, e1: LdRun, y: Act, now: u64, tp: AckTp) -> bool {
    &&& y is Opened
    &&& ld_ok(r)
    &&& e1.grew(e0)
    &&& r.grew(e1)
    &&& ld_frames(e0, e1, of_kind(y->Opened_p.kind, y->Opened_p.frames), now, tp)
}

pub proof fn lemma_took(r: LdRun, e0: LdRun, e1: LdRun, y: Act, now: u64, tp: AckTp)
    requires
        took(r, e0, e1, y, now, tp),
    ensures
        0 <= e0.steps.len() <= e1.steps.len() <= r.steps.len(),
        r.grew(e0),
        ld_ok(e0) && ld_ok(e1),
        r.at(e0.steps.len() as int) == e0.now_state(),
        r.at(e1.steps.len() as int) == e1.now_state(),
        forall|i: int| 0 <= i < e1.steps.len() ==> (#[trigger] e1.steps[i]) == r.steps[i],
{
    lemma_before(e0, e1, r);
    quic::api_spec::ld_run::lemma_grew_trans(e0, e1, r);
    quic::api_spec::ld_run::lemma_grew_refl(e0);
    lemma_before(e0, e0, r);
    lemma_steps_kept(e0, e1, r);
}

/// A packet with no ACK frame.
pub proof fn lemma_packet_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, e0: LdRun, e1: LdRun, addrs: Map<PathId, Addr>, z: PathId, x: Addr, now: u64, tp: AckTp)
    requires
        took(r, e0, e1, y, now, tp),
        homed(r, z),
        homebody(h, a, x),
        home_act(h, y, x),
        slot_addr(addrs, z) == x,
        sync(h, cfg, l, a, r.at(e0.steps.len() as int), z, x),
        forall|i: int| 0 <= i < y->Opened_p.frames.len() ==> !((#[trigger] y->Opened_p.frames[i]) is Ack),
    ensures
        ld_idle(e0, e1),
        sync(h, cfg, l, a.push(y) + run_acts(r, addrs, e0.steps.len() as int, e1.steps.len() as int), r.at(e1.steps.len() as int), z, x),
{
    let (p, b) = (y->Opened_p, a.push(y));
    let xs = of_kind(p.kind, p.frames);
    lemma_took(r, e0, e1, y, now, tp);
    assert(no_answer(xs) && ackless(xs)) by {
        assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]).1 is PathResponse) && !(xs[i].1 is Ack) by {
            assert(!(p.frames[i] is Ack) && !(p.frames[i] is PathResponse));
        }
    }
    lemma_ackless(e0, e1, xs, now, tp);
    assert(sync(h, cfg, l, b, r.at(e0.steps.len() as int), z, x)) by {
        reveal(sync);
        lemma_waits_quiet(h, cfg, l, a, y, r.at(e0.steps.len() as int));
        lemma_nears_quiet(h, cfg, l, a, y, r.at(e0.steps.len() as int), x);
        lemma_rulings_quiet(h, cfg, l, x, a, y);
        assert(a + seq![y] =~= b);
        lemma_quiet_rtt(h, cfg, l, a, y, p.frames.len() as int, x);
        assert(b.drop_last() =~= a);
        assert forall|k: PacketKind| #[trigger] r.at(e0.steps.len() as int).la[sp(k)] == top_named(frames_in(h, b), k) by {
            lemma_opened_tops(h, a, y, k);
        }
    }
    assert forall|v: int| e0.steps.len() <= v < e1.steps.len() implies !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Sample)
        && !(r.steps[v].act is Reset) && !(r.steps[v].act is Acked) && !(r.steps[v].act is Lost) && !(r.steps[v].act is Evicted)
        && !(r.steps[v].act is Pump) by {
        reveal(ld_idle);
        assert(no_frames(e1.steps[v].act));
    }
    lemma_timely_none(h, cfg, l, b, r, e0.steps.len() as int, e1.steps.len() as int);
    lemma_calm_range(h, cfg, l, b, r, e0.steps.len() as int, e1.steps.len() as int, addrs, z, x);
}

/// The steps of a packet with ACK frames: they are its own, no path's, and the space was there.
proof fn lemma_packet_steps(r: LdRun, e0: LdRun, e1: LdRun, z: PathId, y: Act, now: u64, tp: AckTp)
    requires
        took(r, e0, e1, y, now, tp),
        homed(r, z),
        no_reply(y->Opened_p.frames),
        exists|i: int| 0 <= i < y->Opened_p.frames.len() && (#[trigger] y->Opened_p.frames[i]) is Ack,
    ensures
        r.at(e0.steps.len() as int).v.space_gen[sp(y->Opened_p.kind)] == 0,
        one_path(e0, e1),
        forall|w: int| e0.steps.len() <= w < e1.steps.len() ==> rx_step((#[trigger] r.steps[w]).act),
        forall|w: int| e0.steps.len() <= w < e1.steps.len() ==> ((#[trigger] r.steps[w]).act matches LdAct::Named { k, .. } ==> k == y->Opened_p.kind),
{
    let q = y->Opened_p;
    let xs = of_kind(q.kind, q.frames);
    let (i, j) = (e0.steps.len() as int, e1.steps.len() as int);
    lemma_took(r, e0, e1, y, now, tp);
    assert(no_answer(xs)) by {
        assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]).1 is PathResponse) by {
            assert(!(q.frames[i] is PathResponse));
        }
    }
    assert(!ackless(xs)) by {
        let i = choose|i: int| 0 <= i < q.frames.len() && (#[trigger] q.frames[i]) is Ack;
        assert(xs[i].1 is Ack);
    }
    lemma_frames_of(e0, e1, q.kind, xs, now, tp);
    lemma_frames_led(e0, e1, xs, now, tp);
    lemma_homed(r, z, i);
    assert forall|v: int| i <= v < j implies !((#[trigger] e1.steps[v]).act is Path) && !(e1.steps[v].act is Reset) by {
        lemma_homed(r, z, v);
        assert(rx_step(e1.steps[v].act));
        assert(e1.steps[v] == r.steps[v]);
    }
    assert forall|w: int| i <= w < j implies rx_step((#[trigger] r.steps[w]).act) && (r.steps[w].act matches LdAct::Named { k, .. } ==> k == q.kind) by {
        assert(e1.steps[w] == r.steps[w]);
    }
}

/// `fated::lemma_mid_upto` over all the frames of a packet: `m` is where its last ACK frame's steps end.
pub proof fn lemma_packet_mid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, e0: LdRun, e1: LdRun, addrs: Map<PathId, Addr>, p: PathId, x: Addr, now: u64, tp: AckTp) -> (v: int)
    requires
        took(r, e0, e1, y, now, tp),
        stands(h, a, r, e0.steps.len() as int, addrs, p, x),
        home_act(h, y, x),
        slot_addr(addrs, path_slot(p)) == x,
        sync(h, cfg, l, a, r.at(e0.steps.len() as int), path_slot(p), x),
        tp_is(h, cfg, l, a, tp),
        clamped(now, e0.now_state().clock) == time_of(h, a.push(y)),
        exists|i: int| 0 <= i < y->Opened_p.frames.len() && (#[trigger] y->Opened_p.frames[i]) is Ack,
    ensures
        e0.steps.len() <= v <= e1.steps.len(),
        mid(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(v), path_slot(p), x),
        lately(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(v)),
        set_by(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(e0.steps.len() as int), r.at(v), path_slot(p)),
        doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, e0.steps.len() as int, v),
        parted(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, e0.steps.len() as int, v),
        unspent(r.at(v), y->Opened_p.kind),
        forall|w: int| v <= w < e1.steps.len() ==> no_frames((#[trigger] r.steps[w]).act),
{
    let (q, z) = (y->Opened_p, path_slot(p));
    let n = q.frames.len() as int;
    assert(homed(r, z)) by {
        reveal(stands);
    }
    lemma_took(r, e0, e1, y, now, tp);
    lemma_packet_steps(r, e0, e1, z, y, now, tp);
    lemma_mid_first(h, cfg, l, a, y, r, e0.steps.len() as int, addrs, p, x);
    assert(q.frames.take(n) =~= q.frames);
    let m = lemma_mid_upto(h, cfg, l, a, y, n, e0, e1, z, x, now, tp);
    quic::api_spec::ld_run::lemma_grew_trans(m, e1, r);
    lemma_before(e0, m, r);
    lemma_steps_kept(e0, m, e1);
    let v = m.steps.len() as int;
    lemma_doomed_in(h, cfg, l, a, y, n, e0.steps.len() as int, m, r);
    lemma_parted_in(h, cfg, l, a, y, n, e0.steps.len() as int, m, r);
    assert forall|w: int| v <= w < e1.steps.len() implies no_frames((#[trigger] r.steps[w]).act) by {
        reveal(ld_idle);
        assert(no_frames(e1.steps[w].act));
        assert(e1.steps[w] == r.steps[w]);
    }
    v
}

/// Steps that no frame decides.
proof fn lemma_idle_tail(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, r: LdRun, v: int, j: int, addrs: Map<PathId, Addr>, z: PathId, x: Addr)
    requires
        ld_ok(r),
        homed(r, z),
        0 <= v <= j <= r.steps.len(),
        sync(h, cfg, l, c, r.at(v), z, x),
        slot_addr(addrs, z) == x,
        forall|w: int| v <= w < j ==> no_frames((#[trigger] r.steps[w]).act),
    ensures
        sync(h, cfg, l, c + run_acts(r, addrs, v, j), r.at(j), z, x),
{
    assert forall|w: int| v <= w < j implies !((#[trigger] r.steps[w]).act is Named) && !(r.steps[w].act is Sample) && !(r.steps[w].act is Reset)
        && !(r.steps[w].act is Acked) && !(r.steps[w].act is Lost) && !(r.steps[w].act is Evicted) by {
        assert(no_frames(r.steps[w].act));
    }
    lemma_timely_none(h, cfg, l, c, r, v, j);
    lemma_calm_range(h, cfg, l, c, r, v, j, addrs, z, x);
}

/// A packet with ACK frames: the acts so far, `a`, stand where its first step begins.
#[verifier::spinoff_prover]
pub proof fn lemma_packet_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, e0: LdRun, e1: LdRun, addrs: Map<PathId, Addr>, p: PathId, x: Addr, now: u64, tp: AckTp)
    requires
        took(r, e0, e1, y, now, tp),
        stands(h, a, r, e0.steps.len() as int, addrs, p, x),
        home_act(h, y, x),
        slot_addr(addrs, path_slot(p)) == x,
        sync(h, cfg, l, a, r.at(e0.steps.len() as int), path_slot(p), x),
        all_judged(h, a),
        tp_is(h, cfg, l, a, tp),
        clamped(now, e0.now_state().clock) == time_of(h, a.push(y)),
        exists|i: int| 0 <= i < y->Opened_p.frames.len() && (#[trigger] y->Opened_p.frames[i]) is Ack,
    ensures
        sync(h, cfg, l, a.push(y) + run_acts(r, addrs, e0.steps.len() as int, e1.steps.len() as int), r.at(e1.steps.len() as int), path_slot(p), x),
{
    let (b, z) = (a.push(y), path_slot(p));
    let (i, j) = (e0.steps.len() as int, e1.steps.len() as int);
    lemma_took(r, e0, e1, y, now, tp);
    assert(homed(r, z)) by {
        reveal(stands);
    }
    lemma_packet_steps(r, e0, e1, z, y, now, tp);
    let v = lemma_packet_mid(h, cfg, l, a, y, r, e0, e1, addrs, p, x, now, tp);
    assert(rulings(h, cfg, l, x, a)) by {
        reveal(sync);
    }
    let c = b + run_acts(r, addrs, i, v);
    lemma_packet_delays(h, cfg, l, a, y, r, e0, e1, now, tp, v);
    lemma_acked_ruled(h, cfg, l, a, y, r, i, v, addrs, p, x);
    lemma_acked_sync(h, cfg, l, a, y, r, i, v, addrs, z, x);
    lemma_idle_tail(h, cfg, l, c, r, v, j, addrs, z, x);
    lemma_run_split(r, addrs, i, v, j);
    assert(c + run_acts(r, addrs, v, j) =~= b + run_acts(r, addrs, i, j));
}

/// And such a packet's acts keep the list looked (`home_look`).
#[verifier::spinoff_prover]
pub proof fn lemma_packet_looked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, e0: LdRun, e1: LdRun, addrs: Map<PathId, Addr>, p: PathId, x: Addr, now: u64, tp: AckTp)
    requires
        took(r, e0, e1, y, now, tp),
        stands(h, a, r, e0.steps.len() as int, addrs, p, x),
        home_act(h, y, x),
        slot_addr(addrs, path_slot(p)) == x,
        sync(h, cfg, l, a, r.at(e0.steps.len() as int), path_slot(p), x),
        tp_is(h, cfg, l, a, tp),
        clamped(now, e0.now_state().clock) == time_of(h, a.push(y)),
        exists|i: int| 0 <= i < y->Opened_p.frames.len() && (#[trigger] y->Opened_p.frames[i]) is Ack,
        crate::home_look::looked(h, cfg, l, a),
    ensures
        crate::home_look::looked(h, cfg, l, a.push(y) + run_acts(r, addrs, e0.steps.len() as int, e1.steps.len() as int)),
        crate::home_look::swept(h, cfg, l, a.push(y) + run_acts(r, addrs, e0.steps.len() as int, e1.steps.len() as int)),
{
    let z = path_slot(p);
    let (i, j) = (e0.steps.len() as int, e1.steps.len() as int);
    lemma_took(r, e0, e1, y, now, tp);
    assert(homed(r, z) && ld_ok(r) && apart_all(pkts(h, a))) by {
        reveal(stands);
    }
    lemma_packet_steps(r, e0, e1, z, y, now, tp);
    let v = lemma_packet_mid(h, cfg, l, a, y, r, e0, e1, addrs, p, x, now, tp);
    lemma_frames_looked(h, cfg, l, a, y, r, addrs, i, v);
    assert forall|u: int| v <= u < j implies step_acts(r.at(u), (#[trigger] r.steps[u]).act, r.steps[u].to, addrs) == Seq::<Act>::empty() by {
        assert(no_frames(r.steps[u].act));
    }
    lemma_no_acts(r, addrs, v, j);
    lemma_run_split(r, addrs, i, v, j);
    assert(run_acts(r, addrs, i, j) =~= run_acts(r, addrs, i, v));
}

/// The acts of the steps to the end of its ACK frames.
#[verifier::spinoff_prover]
proof fn lemma_frames_looked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, addrs: Map<PathId, Addr>, i: int, v: int)
    requires
        crate::home_look::looked(h, cfg, l, a),
        y is Opened,
        ld_ok(r),
        0 <= i <= v <= r.steps.len(),
        apart_all(pkts(h, a)),
        doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        parted(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        forall|u: int| i <= u < v ==> rx_step((#[trigger] r.steps[u]).act),
    ensures
        crate::home_look::looked(h, cfg, l, a.push(y) + run_acts(r, addrs, i, v)),
        crate::home_look::swept(h, cfg, l, a.push(y) + run_acts(r, addrs, i, v)),
{
    assert forall|u: int| i <= u < v implies !((#[trigger] r.steps[u]).act is Evicted) && crate::ruling::picks_in(r.at(u), r.steps[u].act) by {
        assert(rx_step(r.steps[u].act));
        quic::api_spec::ld_thm::lemma_at(r, u);
        quic::api_spec::ld_thm::lemma_shaped(r, u);
        quic::api_spec::ld_fate::lemma_picks(r.at(u), r.steps[u].act, r.steps[u].to);
    }
    crate::home_look::lemma_looked_frames(h, cfg, l, a, y, r, addrs, i, v);
    crate::home_look::lemma_swept_frames(h, cfg, l, a, y, r, addrs, i, v);
}

proof fn lemma_no_acts(r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    requires
        forall|u: int| i <= u < j ==> step_acts(r.at(u), (#[trigger] r.steps[u]).act, r.steps[u].to, addrs) == Seq::<Act>::empty(),
    ensures
        run_acts(r, addrs, i, j) == Seq::<Act>::empty(),
    decreases j - i,
{
    if !(j <= i || j <= 0 || j > r.steps.len()) {
        lemma_no_acts(r, addrs, i, j - 1);
        assert(step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs) == Seq::<Act>::empty());
        assert(run_acts(r, addrs, i, j) =~= Seq::<Act>::empty());
    }
}

/// The steps of its ACK frames go by the delay that TLS has.
#[verifier::spinoff_prover]
proof fn lemma_packet_delays(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, e0: LdRun, e1: LdRun, now: u64, tp: AckTp, v: int)
    requires
        took(r, e0, e1, y, now, tp),
        tp_is(h, cfg, l, a, tp),
        v <= e1.steps.len(),
    ensures
        crate::late::delays_as(h, cfg, l, a, r, e0.steps.len() as int, v),
{
    let (i, j) = (e0.steps.len() as int, e1.steps.len() as int);
    lemma_took(r, e0, e1, y, now, tp);
    quic::api_spec::ld_frames::lemma_frames_mads(e0, e1, of_kind(y->Opened_p.kind, y->Opened_p.frames), now, tp);
    assert forall|w: int| i <= w < v implies (((#[trigger] r.steps[w]).act is Lost || r.steps[w].act is Evicted) ==> crate::woven::act_mad(r.steps[w].act)
        == their_mad(tls(h, cfg, l, a).1)) by {
        assert(r.steps[w] == e1.steps[w]);
        reveal(quic::api_spec::ld_late::mads_by);
    }
    reveal(crate::late::delays_as);
}

/// There, the acts acknowledged and lost what the packet decided, and all of it.
#[verifier::spinoff_prover]
proof fn lemma_acked_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, v: int, addrs: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        y is Opened,
        stands(h, a, r, i, addrs, p, x),
        home_act(h, y, x),
        crate::late::delays_as(h, cfg, l, a, r, i, v),
        all_judged(h, a),
        rulings(h, cfg, l, x, a),
        i <= v <= r.steps.len(),
        r.at(i).v.space_gen[sp(y->Opened_p.kind)] == 0,
        unspent(r.at(v), y->Opened_p.kind),
        mid(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(v), path_slot(p), x),
        doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        forall|w: int| i <= w < v ==> rx_step((#[trigger] r.steps[w]).act),
    ensures
        rulings(h, cfg, l, x, a.push(y) + run_acts(r, addrs, i, v)),
{
    reveal(crate::late::delays_as);
    let (k, n, b, ys) = (y->Opened_p.kind, r.steps.len() as int, a.push(y), run_acts(r, addrs, i, v));
    let c = b + ys;
    let fs = flights(h, a);
    assert(ld_ok(r) && 0 <= i) by {
        reveal(stands);
    }
    assert(current_path(h, cfg, l, a) == x) by {
        reveal(stands);
        lemma_home_path(h, cfg, l, a, x);
    }
    lemma_ruled_run(h, cfg, l, x, a, y, r, addrs, i, v);
    lemma_steps_rec(r, addrs, i, v);
    lemma_idle_acts(h, a, seq![y]);
    assert(a + seq![y] =~= b);
    assert(b.drop_last() =~= a && b.last() == y);
    assert(flights(h, b) =~= fs && pkts(h, b) =~= pkts(h, a));
    assert(agrees(b, r, i)) by {
        reveal(stands);
        lemma_agrees_as(a, b, r, i);
    }
    lemma_sents_grow(r.steps, i, v);
    lemma_sents_grow(r.steps, v, n);
    assert(r.steps.take(n) =~= r.steps);
    assert(sents(r.steps.take(v)) =~= sents(r.steps)) by {
        reveal(stands);
        let e = sents(r.steps.take(v));
        assert(e.take(e.len() as int) =~= e);
        assert(sents(r.steps).take(e.len() as int) =~= sents(r.steps));
    }
    assert(sent_by(h, b, r, v, fs, addrs)) by {
        reveal(stands);
        reveal(tied);
        assert(fs.take(fs.len() as int) =~= fs);
    }
    lemma_judged_add(h, b, r, addrs, i, v, fs, addrs);
    lemma_fated_rec(h, cfg, l, a, y, ys);
    assert(stands(h, c, r, v, addrs, p, x)) by {
        lemma_home_push(h, a, y, x);
        assert(homebody(h, b, x)) by {
            reveal(stands);
        }
        lemma_home_rec(h, b, ys, x);
        assert(c[0] == a[0]) by {
            reveal(stands);
        }
        reveal(stands);
    }
    lemma_app_kept(r, i, v);
    assert(r.at(v).v.space_gen[sp(k)] == 0);
    assert forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).k == k && pkts(h, a)[j].counts implies !decided(c, k, pkts(h, a)[j].pn)
        == aloft(r.at(v).fl[sp(k)], pkts(h, a)[j], path_slot(p)) by {
        lemma_aloft_is(h, c, r, v, addrs, p, x, k, j);
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] decided(a, k, pn) implies decided(c, k, pn) by {
        lemma_decided_more(b, ys, k, pn);
    }
    lemma_over_packet(h, cfg, l, a, y, ys, r.at(v), path_slot(p), x);
}

/// No packet gives up the 1-RTT space.
proof fn lemma_app_kept(r: LdRun, i: int, v: int)
    requires
        ld_ok(r),
        0 <= i <= v <= r.steps.len(),
        forall|w: int| i <= w < v ==> rx_step((#[trigger] r.steps[w]).act),
    ensures
        given_up(r.at(v), PacketKind::OneRtt) == given_up(r.at(i), PacketKind::OneRtt),
    decreases v - i,
{
    if i < v {
        lemma_app_kept(r, i, v - 1);
        assert(rx_step(r.steps[v - 1].act));
        lemma_gone_step(r, v - 1, PacketKind::OneRtt);
    }
}

proof fn lemma_decided_more(a: Seq<Act>, ys: Seq<Act>, k: PacketKind, pn: u64)
    ensures
        decided(a, k, pn) ==> decided(a + ys, k, pn),
{
    let b = a + ys;
    if is_acked(a, k, pn) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
        assert(b[i] == a[i]);
    }
    if is_lost(a, k, pn) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn);
        assert(b[i] == a[i]);
    }
}

proof fn lemma_home_rec(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, x: Addr)
    requires
        homebody(h, a, x),
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]) && !(ys[i] is Path),
    ensures
        homebody(h, a + ys, x),
{
    reveal(homebody);
    let b = a + ys;
    assert forall|i: int| 0 <= i < b.len() implies home_act(h, #[trigger] b[i], x) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        } else {
            assert(b[i] == ys[i - a.len()]);
        }
    }
}

/// Where its last ACK frame's steps end.
proof fn lemma_acked_sync(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, v: int, addrs: Map<PathId, Addr>, z: PathId, x: Addr)
    requires
        y is Opened,
        ld_ok(r),
        0 <= i <= v <= r.steps.len(),
        sync(h, cfg, l, a, r.at(i), z, x),
        rulings(h, cfg, l, x, a.push(y) + run_acts(r, addrs, i, v)),
        mid(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(v), z, x),
        lately(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(v)),
        set_by(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(i), r.at(v), z),
        forall|w: int| i <= w < v ==> rx_step((#[trigger] r.steps[w]).act),
        forall|w: int| i <= w < v ==> ((#[trigger] r.steps[w]).act matches LdAct::Named { k, .. } ==> k == y->Opened_p.kind),
    ensures
        sync(h, cfg, l, a.push(y) + run_acts(r, addrs, i, v), r.at(v), z, x),
{
    let b = a.push(y);
    assert(b.drop_last() =~= a);
    lemma_run_mute(r, addrs, i, v);
    lemma_mute_add(h, cfg, l, b, run_acts(r, addrs, i, v), x);
    reveal(sync);
    lemma_opened_tops(h, a, y, y->Opened_p.kind);
    lemma_waits_packet(h, cfg, l, a, y, r, i, v);
    lemma_waits_add(h, cfg, l, b, run_acts(r, addrs, i, v), r.at(v));
    assert(r.at(v).v.rtt[z] == rtt(h, cfg, l, b, x)) by {
        reveal(mid);
    }
    lemma_nears_packet(h, cfg, l, a, y, r.at(i), r.at(v), z, x);
    lemma_nears_add(h, cfg, l, b, run_acts(r, addrs, i, v), r.at(v), x);
    assert(a + seq![y] =~= b);
    reveal(mid);
    assert forall|k: PacketKind| #[trigger] r.at(v).la[sp(k)] == top_named(frames_in(h, b), k) by {
        lemma_opened_tops(h, a, y, k);
        if k != y->Opened_p.kind {
            lemma_rest_range(r, i, v, k);
            assert(r.at(i).la[sp(k)] == top_named(frames_in(h, a), k));
        }
    }
}

} // verus!
