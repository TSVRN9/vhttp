//! `master::gone_took` of the server's own lives, with loss recovery's acts: a connection that ended for a packet it took was kept for three probe
//! timeouts from then on (RFC 9000 §10.2), by a probe timeout that the packet's first frames gave (`kept_cut`). Which frames those are is
//! told by the call (quictls `took_first`), and what they made of the round trip and of the backoff is the acts' (`fated`, `doomed`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::*;
use crate::doomed::*;
use crate::fated::*;
use crate::home::*;
use crate::home_ack::*;
use crate::master::*;
use crate::recs::*;
use crate::theorem::*;
use crate::woven::slot_addr;
use quic::api::recovery::{rtt_base, sp, AckTp};
use quic::api_spec::evict::path_slot;
use quic::api_spec::ld_after::*;
use quic::api_spec::ld_fate::{holds, lemma_flight_step, lemma_sents_grow};
use quic::api_spec::ld_fold::{detects, Fate};
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_gone::{lemma_paired_count, lemma_paired_frames, lemma_paired_idle, paired, some_early, some_taken, takes};
use quic::api_spec::ld_path::*;
use quic::api_spec::ld_rtt::*;
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents, LdAct, LdRun, LdState};
use quic::api_spec::ld_thm::{lemma_spent, spent};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

// =====================================================================================================================
// A packet cut short
// =====================================================================================================================

/// What the first `i` frames of a packet do is the same whether it has more frames than `n` or not.
#[verifier::opaque]
pub open spec fn cut_like(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, i: int) -> bool {
    let c = cut_to(o, n);
    &&& forall|x: Pkt| #[trigger] fate(h, cfg, l, q, c, i, x) == fate(h, cfg, l, q, o, i, x)
    &&& forall|to: Addr| #[trigger] rtt_acked(h, cfg, l, q, c, i, to) == rtt_acked(h, cfg, l, q, o, i, to)
}

proof fn lemma_cut_frames(o: Act, n: int, i: int)
    requires
        o is Opened,
        0 <= i <= n <= o->Opened_p.frames.len(),
    ensures
        cut_to(cut_to(o, n), i) == cut_to(o, i),
        cut_to(o, n)->Opened_p.frames.take(i) == o->Opened_p.frames.take(i),
        i > 0 ==> cut_to(o, n)->Opened_p.frames[i - 1] == o->Opened_p.frames[i - 1],
{
    assert(cut_to(o, n)->Opened_p.frames.take(i) =~= o->Opened_p.frames.take(i));
}

/// Frame `i` of both.
proof fn lemma_cut_news(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, i: int)
    requires
        o is Opened,
        0 <= i < n <= o->Opened_p.frames.len(),
        cut_like(h, cfg, l, q, o, n, i),
    ensures
        news(h, cfg, l, q, cut_to(o, n), i) == news(h, cfg, l, q, o, i),
        news_eliciting(h, cfg, l, q, cut_to(o, n), i) == news_eliciting(h, cfg, l, q, o, i),
{
    reveal(cut_like);
    let (c, xs) = (cut_to(o, n), pkts(h, q));
    assert(c->Opened_p.frames[i] == o->Opened_p.frames[i]);
    if news(h, cfg, l, q, o, i) {
        let j = choose|j: int| 0 <= j < xs.len() && #[trigger] xs[j].counts && names_pkt(o->Opened_p.frames[i], o->Opened_p.kind, xs[j]) && fate(
            h, cfg, l, q, o, i, xs[j]) is None;
        assert(fate(h, cfg, l, q, c, i, xs[j]) is None);
    }
    if news(h, cfg, l, q, c, i) {
        let j = choose|j: int| 0 <= j < xs.len() && #[trigger] xs[j].counts && names_pkt(o->Opened_p.frames[i], o->Opened_p.kind, xs[j]) && fate(
            h, cfg, l, q, c, i, xs[j]) is None;
        assert(fate(h, cfg, l, q, o, i, xs[j]) is None);
    }
    if news_eliciting(h, cfg, l, q, o, i) {
        let j = choose|j: int| 0 <= j < xs.len() && #[trigger] xs[j].eliciting && names_pkt(o->Opened_p.frames[i], o->Opened_p.kind, xs[j]) && fate(
            h, cfg, l, q, o, i, xs[j]) is None;
        assert(fate(h, cfg, l, q, c, i, xs[j]) is None);
    }
    if news_eliciting(h, cfg, l, q, c, i) {
        let j = choose|j: int| 0 <= j < xs.len() && #[trigger] xs[j].eliciting && names_pkt(o->Opened_p.frames[i], o->Opened_p.kind, xs[j]) && fate(
            h, cfg, l, q, c, i, xs[j]) is None;
        assert(fate(h, cfg, l, q, o, i, xs[j]) is None);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_cut_like(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, i: int)
    requires
        o is Opened,
        0 <= i <= n <= o->Opened_p.frames.len(),
    ensures
        cut_like(h, cfg, l, q, o, n, i),
    decreases i,
{
    let c = cut_to(o, n);
    lemma_cut_frames(o, n, i);
    assert(q.push(c).drop_last() =~= q && q.push(o).drop_last() =~= q);
    assert(time_of(h, q.push(c)) == time_of(h, q.push(o)));
    if i > 0 {
        lemma_cut_like(h, cfg, l, q, o, n, i - 1);
        lemma_cut_news(h, cfg, l, q, o, n, i - 1);
        assert forall|to: Addr| #[trigger] rtt_acked(h, cfg, l, q, c, i, to) == rtt_acked(h, cfg, l, q, o, i, to) by {
            reveal(cut_like);
            assert(rtt_acked(h, cfg, l, q, c, i - 1, to) == rtt_acked(h, cfg, l, q, o, i - 1, to));
            let x = o->Opened_p.frames[i - 1];
            if x is Ack {
                if let Some(y) = find_pkt(pkts(h, q), o->Opened_p.kind, x->Ack_0.largest) {
                    assert(fate(h, cfg, l, q, c, i - 1, y) == fate(h, cfg, l, q, o, i - 1, y));
                }
            }
        }
        assert forall|x: Pkt| #[trigger] fate(h, cfg, l, q, c, i, x) == fate(h, cfg, l, q, o, i, x) by {
            reveal(cut_like);
            assert(fate(h, cfg, l, q, c, i - 1, x) == fate(h, cfg, l, q, o, i - 1, x));
            let to = current_path(h, cfg, l, q);
            assert(rtt_acked(h, cfg, l, q, c, i, to) == rtt_acked(h, cfg, l, q, o, i, to));
        }
    }
    reveal(cut_like);
}

// =====================================================================================================================
// What the frames made of recovery
// =====================================================================================================================

/// `x` was acknowledged by one of the first `n` frames: that frame was news.
proof fn lemma_news_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, j: int)
    requires
        o is Opened,
        0 <= n <= o->Opened_p.frames.len(),
        0 <= j < pkts(h, q).len() && pkts(h, q)[j].counts,
        fate(h, cfg, l, q, o, 0, pkts(h, q)[j]) is None,
        fate(h, cfg, l, q, o, n, pkts(h, q)[j]) == Some(false),
    ensures
        exists|i: int| 0 <= i < n && #[trigger] news(h, cfg, l, q, o, i),
    decreases n,
{
    let x = pkts(h, q)[j];
    if n > 0 {
        if fate(h, cfg, l, q, o, n - 1, x) is Some {
            lemma_news_at(h, cfg, l, q, o, n - 1, j);
        } else {
            assert(names_pkt(o->Opened_p.frames[n - 1], o->Opened_p.kind, x));
            assert(news(h, cfg, l, q, o, n - 1));
        }
    }
}

/// A packet in flight at step `w`, whose number was used by step `i`, was in flight there.
proof fn lemma_flew_before(r: LdRun, i: int, w: int, k: PacketKind, pn: u64)
    requires
        ld_ok(r),
        0 <= i <= w <= r.steps.len(),
        spent(r, i, k, pn),
        holds(r.at(w).fl[sp(k)], pn),
    ensures
        holds(r.at(i).fl[sp(k)], pn),
    decreases w - i,
{
    if i < w {
        lemma_spent(r, i, w - 1, k, pn);
        lemma_flight_step(r, w - 1, k, pn);
        lemma_flew_before(r, i, w - 1, k, pn);
    }
}

/// An ACK's step took a packet: a frame of `y` was news.
#[verifier::spinoff_prover]
proof fn lemma_taken_news(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, e: LdRun, z: LdRun, m: Map<PathId, Addr>, x: Addr, v: int, w: int)
    requires
        y is Opened,
        stands(h, q, z, e.steps.len() as int, m, 0, x),
        e.steps.len() <= w < v <= z.steps.len(),
        doomed(h, cfg, l, q, y, y->Opened_p.frames.len() as int, z, e.steps.len() as int, v),
        takes(z.steps[w].act),
    ensures
        exists|i: int| 0 <= i < y->Opened_p.frames.len() && #[trigger] news(h, cfg, l, q, y, i),
{
    let (s, n) = (z.at(w), y->Opened_p.frames.len() as int);
    let act = z.steps[w].act;
    let (k, a, b) = (act->Acked_k, act->Acked_i, act->Acked_j);
    assert(ld_ok(z)) by {
        reveal(stands);
    }
    quic::api_spec::ld_thm::lemma_at(z, w);
    quic::api_spec::ld_thm::lemma_shaped(z, w);
    let fl = s.fl[sp(k)];
    let d = detects(s, act);
    assert(0 <= a < b <= fl.len());
    assert(d.len() > 0 && !d[0].lost && d[0].space == sp(k) && d[0].r == fl[a]);
    let c = lemma_aloft_sent(z, w, k, a);
    let j = lemma_nth_flown(h, q, z, e.steps.len() as int, m, 0, x, c);
    let p = pkts(h, q)[j];
    assert(p.counts && p.k == k && p.pn == fl[a].pn);
    assert(doom_at(h, cfg, l, q, y, n, s, act)) by {
        reveal(doomed);
    }
    assert(doom(h, cfg, l, q, y, n, d[0]));
    assert(p.k == y->Opened_p.kind);
    assert(fate(h, cfg, l, q, y, n, p) == Some(false));
    if decided(q, k, p.pn) {
        assert(spent(z, e.steps.len() as int, k, p.pn) && !holds(z.at(e.steps.len() as int).fl[sp(k)], p.pn)) by {
            reveal(stands);
            reveal(agrees);
        }
        assert(holds(fl, p.pn));
        lemma_flew_before(z, e.steps.len() as int, w, k, p.pn);
    }
    assert(fate(h, cfg, l, q, y, 0, p) is None);
    lemma_news_at(h, cfg, l, q, y, n, j);
}

/// The history `e` that the acts `q` stand for goes on to `z`, and nothing was sent.
#[verifier::spinoff_prover]
pub proof fn lemma_stands_on(h: Seq<Ev>, q: Seq<Act>, e: LdRun, z: LdRun, m: Map<PathId, Addr>, x: Addr)
    requires
        stands(h, q, e, e.steps.len() as int, m, 0, x),
        ld_ok(z),
        z.grew(e),
        homed(z, 0),
        unreset(z),
        sents(z.steps) == sents(e.steps),
    ensures
        stands(h, q, z, e.steps.len() as int, m, 0, x),
{
    let i = e.steps.len() as int;
    lemma_grew_refl(e);
    lemma_before(e, e, z);
    lemma_steps_kept(e, e, z);
    assert(z.steps.take(i) =~= e.steps);
    assert(e.steps.take(i) =~= e.steps);
    assert(z.at(i) == e.at(i));
    reveal(stands);
    assert(agrees(q, z, i)) by {
        lemma_agrees_run(q, e, z, i);
    }
}

proof fn lemma_agrees_run(q: Seq<Act>, e: LdRun, z: LdRun, i: int)
    requires
        agrees(q, e, i),
        i == e.steps.len(),
        z.steps.take(i) == e.steps,
        e.steps.take(i) == e.steps,
        z.at(i) == e.at(i),
    ensures
        agrees(q, z, i),
{
    reveal(agrees);
    assert forall|k: PacketKind, pn: u64| #[trigger] decided(q, k, pn) implies spent(z, i, k, pn) && !holds(z.at(i).fl[sp(k)], pn) by {
        assert(spent(e, i, k, pn));
    }
    assert(all_there(q, z, i)) by {
        reveal(all_there);
        assert forall|k: PacketKind, pn: u64| #[trigger] quic::api_spec::ld_fate::sent_in(z, i, k, pn) && z.at(i).v.space_gen[sp(k)] == 0 implies decided(q, k, pn)
            || holds(z.at(i).fl[sp(k)], pn) by {
            assert(quic::api_spec::ld_fate::sent_in(e, i, k, pn));
        }
    }
}

/// The packet `y`, all its frames, took recovery from `e`, where the acts `q` stand, to `z`: the round trip is the acts', and if the backoff
/// got lower a frame was news, or a space was given up.
#[verifier::opaque]
pub open spec fn left_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, e: LdRun, z: LdRun, x: Addr) -> bool {
    let n = y->Opened_p.frames.len() as int;
    &&& z.now_state().v.rtt[0] == rtt_acked(h, cfg, l, q, y, n, x)
    &&& z.now_state().v.pto_count == e.now_state().v.pto_count || some_early(e.now_state(), z.now_state()) || exists|i: int|
        0 <= i < n && #[trigger] news(h, cfg, l, q, y, i)
}

/// Where its last ACK frame's steps end, at `v`, `fated::mid` holds.
#[verifier::spinoff_prover]
proof fn lemma_left_mid(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, e: LdRun, z: LdRun, m: Map<PathId, Addr>, x: Addr, v: int)
    requires
        y is Opened,
        ld_ok(z),
        paired(e, z),
        stands(h, q, z, e.steps.len() as int, m, 0, x),
        e.steps.len() <= v <= z.steps.len(),
        mid(h, cfg, l, q, y, y->Opened_p.frames.len() as int, z.at(v), 0, x),
        doomed(h, cfg, l, q, y, y->Opened_p.frames.len() as int, z, e.steps.len() as int, v),
        forall|w: int| v <= w < z.steps.len() ==> no_frames((#[trigger] z.steps[w]).act),
    ensures
        left_by(h, cfg, l, q, y, e, z, x),
{
    let (i, j) = (e.steps.len() as int, z.steps.len() as int);
    assert(z.at(v).v.rtt[0] == rtt_acked(h, cfg, l, q, y, y->Opened_p.frames.len() as int, x)) by {
        reveal(mid);
    }
    assert(homed(z, path_slot(0))) by {
        reveal(stands);
    }
    crate::home_run::lemma_slot_zero();
    lemma_idle_rtt(z, v, j);
    lemma_paired_count(e, z);
    if some_taken(z.steps, i, j) {
        let w = choose|w: int| i <= w < j && takes((#[trigger] z.steps[w]).act);
        assert(w < v) by {
            assert(w >= v ==> no_frames(z.steps[w].act));
        }
        lemma_taken_news(h, cfg, l, q, y, e, z, m, x, v, w);
    }
    reveal(left_by);
}

#[verifier::spinoff_prover]
pub proof fn lemma_left_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, e: LdRun, z: LdRun, m: Map<PathId, Addr>, x: Addr, now: u64, tp: AckTp)
    requires
        took(z, e, z, y, now, tp),
        stands(h, q, z, e.steps.len() as int, m, 0, x),
        home_act(h, y, x),
        slot_addr(m, 0) == x,
        sync(h, cfg, l, q, z.at(e.steps.len() as int), 0, x),
        tp_is(h, cfg, l, q, tp),
        clamped(now, e.now_state().clock) == time_of(h, q.push(y)),
        exists|i: int| 0 <= i < y->Opened_p.frames.len() && (#[trigger] y->Opened_p.frames[i]) is Ack,
    ensures
        left_by(h, cfg, l, q, y, e, z, x),
{
    crate::home_run::lemma_slot_zero();
    lemma_took(z, e, z, y, now, tp);
    let v = lemma_packet_mid(h, cfg, l, q, y, z, e, z, m, 0, x, now, tp);
    lemma_paired_frames(e, z, of_kind(y->Opened_p.kind, y->Opened_p.frames), now, tp);
    lemma_left_mid(h, cfg, l, q, y, e, z, m, x, v);
}

/// Steps that no frame decides leave the round trip.
proof fn lemma_idle_rtt(r: LdRun, v: int, j: int)
    requires
        ld_ok(r),
        homed(r, 0),
        0 <= v <= j <= r.steps.len(),
        forall|w: int| v <= w < j ==> no_frames((#[trigger] r.steps[w]).act),
    ensures
        r.at(j).v.rtt[0] == r.at(v).v.rtt[0],
    decreases j - v,
{
    if v < j {
        lemma_idle_rtt(r, v, j - 1);
        lemma_homed(r, 0, j - 1);
        quic::api_spec::ld_thm::lemma_at(r, j - 1);
        assert(no_frames(r.steps[j - 1].act));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_left_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, e: LdRun, z: LdRun, x: Addr, now: u64, tp: AckTp)
    requires
        took(z, e, z, y, now, tp),
        homed(z, 0),
        homebody(h, q, x),
        home_act(h, y, x),
        sync(h, cfg, l, q, z.at(e.steps.len() as int), 0, x),
        forall|i: int| 0 <= i < y->Opened_p.frames.len() ==> !((#[trigger] y->Opened_p.frames[i]) is Ack),
    ensures
        left_by(h, cfg, l, q, y, e, z, x),
{
    let (p, i, j) = (y->Opened_p, e.steps.len() as int, z.steps.len() as int);
    let xs = of_kind(p.kind, p.frames);
    lemma_took(z, e, z, y, now, tp);
    assert(no_answer(xs) && ackless(xs)) by {
        assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]).1 is PathResponse) && !(xs[i].1 is Ack) by {
            assert(!(p.frames[i] is Ack) && !(p.frames[i] is PathResponse));
        }
    }
    lemma_ackless(e, z, xs, now, tp);
    assert forall|w: int| i <= w < j implies no_frames((#[trigger] z.steps[w]).act) by {
        reveal(ld_idle);
    }
    lemma_idle_rtt(z, i, j);
    lemma_quiet_rtt(h, cfg, l, q, y, p.frames.len() as int, x);
    assert(z.at(i).v.rtt[0] == rtt(h, cfg, l, q, x)) by {
        reveal(sync);
    }
    lemma_paired_idle(e, z);
    lemma_paired_count(e, z);
    if some_taken(z.steps, i, j) {
        let w = choose|w: int| i <= w < j && takes((#[trigger] z.steps[w]).act);
        assert(no_frames(z.steps[w].act));
    }
    reveal(left_by);
}

/// The first frames of a packet send nothing and reset no path.
#[verifier::spinoff_prover]
proof fn lemma_frames_mute(e: LdRun, z: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(e, z, xs, now, tp),
        no_answer(xs),
    ensures
        z.grew(e),
        e.steps.len() <= z.steps.len(),
        sents(z.steps) == sents(e.steps),
        unreset(e) ==> unreset(z),
{
    lemma_frames_led(e, z, xs, now, tp);
    if unreset(e) {
        assert forall|i: int| e.steps.len() <= i < z.steps.len() implies !((#[trigger] z.steps[i]).act is Reset) by {
            assert(rx_step(z.steps[i].act));
        }
        lemma_unreset_on(e, z);
    }
    lemma_grew_refl(e);
    lemma_steps_kept(e, e, z);
    assert(z.steps.take(e.steps.len() as int) =~= e.steps);
    lemma_mute_to(z, e.steps.len() as int, z.steps.len() as int);
    assert(z.steps.take(z.steps.len() as int) =~= z.steps);
}

proof fn lemma_mute_to(z: LdRun, i: int, j: int)
    requires
        0 <= i <= j <= z.steps.len(),
        forall|v: int| i <= v < z.steps.len() ==> rx_step((#[trigger] z.steps[v]).act),
    ensures
        sents(z.steps.take(j)) == sents(z.steps.take(i)),
    decreases j - i,
{
    if i < j {
        lemma_mute_to(z, i, j - 1);
        quic::api_spec::ld_fate::lemma_sents_take(z.steps, j - 1);
        assert(rx_step(z.steps[j - 1].act));
        assert(sents(z.steps.take(j - 1)) + quic::api_spec::ld_run::act_sent(z.steps[j - 1].act) =~= sents(z.steps.take(j - 1)));
    }
}

/// What such a view gives.
proof fn lemma_view_flat(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, e: LdRun, m: Map<PathId, Addr>, x: Addr)
    requires
        crate::home_pto::seen_all(h, cfg, l, q, e, m, x),
    ensures
        stands(h, q, e, e.steps.len() as int, m, 0, x),
        ld_ok(e) && unreset(e) && homebody(h, q, x),
        slot_addr(m, 0) == x,
        q.len() > 0 && (q[0] is Opened || q[0] is Refused),
{
    reveal(crate::home_pto::seen_all);
    reveal(stands);
    crate::home_run::lemma_slot_zero();
    assert(crate::woven::holds_slot(m, 0, 0));
}

/// The packet `y` cut to its first `n` frames is from `x` too, and is taken when it came.
proof fn lemma_cut_there(h: Seq<Ev>, q: Seq<Act>, y: Act, n: int, x: Addr, now: u64)
    requires
        y is Opened,
        home_act(h, y, x),
        0 <= n <= y->Opened_p.frames.len(),
        q.len() > 0,
        time_of(h, q) == now,
    ensures
        home_act(h, cut_to(y, n), x),
        time_of(h, q.push(cut_to(y, n))) == now,
        no_answer(of_kind(y->Opened_p.kind, y->Opened_p.frames.take(n))),
{
    let (c, fs) = (cut_to(y, n), y->Opened_p.frames);
    assert(q.push(c).drop_last() =~= q);
    assert forall|v: int| 0 <= v < n implies !((#[trigger] fs.take(n)[v]) is PathResponse) by {
        assert(!(fs[v] is PathResponse));
    }
}

/// `left_by` of the first `n` frames of `y`, from a view where the acts `q` are recovery's.
#[verifier::spinoff_prover]
pub proof fn lemma_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: int, e: LdRun, z: LdRun, m: Map<PathId, Addr>, x: Addr, now: u64, tp: AckTp)
    requires
        y is Opened,
        home_act(h, y, x),
        0 <= n <= y->Opened_p.frames.len(),
        ld_frames(e, z, of_kind(y->Opened_p.kind, y->Opened_p.frames.take(n)), now, tp),
        ld_ok(z),
        homed(z, 0),
        crate::home_pto::seen_all(h, cfg, l, q, e, m, x),
        sync(h, cfg, l, q, e.now_state(), 0, x),
        tp_is(h, cfg, l, q, tp),
        e.now_state().clock <= now,
        time_of(h, q) == now,
    ensures
        left_by(h, cfg, l, q, cut_to(y, n), e, z, x),
{
    hide(time_of);
    hide(tp_is);
    hide(home_act);
    hide(slot_addr);
    let (c, i) = (cut_to(y, n), e.steps.len() as int);
    lemma_view_flat(h, cfg, l, q, e, m, x);
    lemma_cut_there(h, q, y, n, x, now);
    lemma_frames_mute(e, z, of_kind(y->Opened_p.kind, y->Opened_p.frames.take(n)), now, tp);
    lemma_grew_refl(z);
    assert(took(z, e, z, c, now, tp));
    lemma_took(z, e, z, c, now, tp);
    if exists|v: int| 0 <= v < c->Opened_p.frames.len() && (#[trigger] c->Opened_p.frames[v]) is Ack {
        lemma_stands_on(h, q, e, z, m, x);
        lemma_left_ack(h, cfg, l, q, c, e, z, m, x, now, tp);
    } else {
        lemma_left_quiet(h, cfg, l, q, c, e, z, x, now, tp);
    }
}

/// How often the backoff doubles the least time that `kept_cut` allows.
pub open spec fn cut_backoff(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: int) -> nat {
    if ends_initial(h, cfg, l, q, y) { 0 } else { count_cut(h, cfg, l, q, y, n) }
}

/// The backoff that the frames left is no less than that.
#[verifier::spinoff_prover]
pub proof fn lemma_left_count(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: int, e: LdRun, z: LdRun, x: Addr)
    requires
        y is Opened,
        0 <= n <= y->Opened_p.frames.len(),
        left_by(h, cfg, l, q, cut_to(y, n), e, z, x),
        e.now_state().v.pto_count == pto_count(h, cfg, l, q),
        some_early(e.now_state(), z.now_state()) ==> ends_initial(h, cfg, l, q, y),
    ensures
        cut_backoff(h, cfg, l, q, y, n) <= z.now_state().v.pto_count,
        cut_backoff(h, cfg, l, q, y, n) <= e.now_state().v.pto_count,
{
    let c = cut_to(y, n);
    reveal(left_by);
    if exists|i: int| 0 <= i < n && #[trigger] news(h, cfg, l, q, c, i) {
        let i = choose|i: int| 0 <= i < n && #[trigger] news(h, cfg, l, q, c, i);
        lemma_cut_like(h, cfg, l, q, y, n, i);
        lemma_cut_news(h, cfg, l, q, y, n, i);
        assert(news(h, cfg, l, q, y, i));
    }
}

/// `kept_cut` of a client at `x`, by the estimate that the frames left.
#[verifier::spinoff_prover]
pub proof fn lemma_left_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: int, e: LdRun, z: LdRun, x: Addr)
    requires
        y is Opened,
        home_act(h, y, x),
        homebody(h, q, x),
        q.len() > 0,
        q[0] is Opened || q[0] is Refused,
        0 <= n <= y->Opened_p.frames.len(),
        left_by(h, cfg, l, q, cut_to(y, n), e, z, x),
    ensures
        kept_cut(h, cfg, l, q.push(y), n, false) == (3 * rtt_base(z.now_state().v.rtt[0], their_mad(tls(h, cfg, l, q).1), PacketKind::OneRtt)) * pow2(
            cut_backoff(h, cfg, l, q, y, n),
        ),
{
    let (a, c) = (q.push(y), cut_to(y, n));
    let b = q.push(c);
    assert(a.drop_last() =~= q && a.last() == y && b.drop_last() =~= q && b.last() == c);
    crate::home::lemma_home_push(h, q, y, x);
    lemma_home_path(h, cfg, l, q, x);
    lemma_home_path(h, cfg, l, a, x);
    assert(rtt(h, cfg, l, b, x) == rtt_acked(h, cfg, l, q, c, n, x));
    assert(tls(h, cfg, l, b) == tls(h, cfg, l, q));
    reveal(left_by);
    reveal(kept_cut);
}

} // verus!
