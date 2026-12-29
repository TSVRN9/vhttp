//! What `gone_lead` needs to measure a packet by acts that are not quite those loss recovery is at: an ACK frame is judged by what the acts
//! say of packets of its own space alone (RFC 9002 A.7), and frames of other spaces leave a space's packets in flight where they were.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::decided::*;
use crate::home::*;
use crate::home_ack::*;
use crate::master::*;
use crate::recs::*;
use crate::theorem::*;
use quic::api::recovery::{sp, AckTp};
use quic::api_spec::ld_after::{lemma_before, lemma_frame_grew, lemma_frames_grew, lemma_idle_grew, lemma_told, ack_told};
use quic::api_spec::ld_fate::{holds, lemma_sents_grow, sent_in};
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_gone::{given_up, lemma_gone_range, lemma_gone_step};
use quic::api_spec::ld_heard::{ld_acked, space_kept};
use quic::api_spec::ld_path::{homed, homely, no_answer};
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_trans, sents, LdAct, LdRun, LdState};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

// =====================================================================================================================
// What an ACK frame reads of the acts
// =====================================================================================================================

/// A packet that elicits an acknowledgement counts as in flight (RFC 9002 §2).
pub proof fn lemma_eliciting_counts(h: Seq<Ev>, a: Seq<Act>, i: int)
    requires
        0 <= i < pkts(h, a).len(),
        pkts(h, a)[i].eliciting,
    ensures
        pkts(h, a)[i].counts,
    decreases a.len(),
{
    let b = a.drop_last();
    if i < pkts(h, b).len() {
        assert(pkts(h, a)[i] == pkts(h, b)[i]);
        lemma_eliciting_counts(h, b, i);
    }
}

proof fn lemma_found(xs: Seq<Pkt>, k: PacketKind, pn: u64) -> (i: int)
    requires
        find_pkt(xs, k, pn) is Some,
    ensures
        0 <= i < xs.len(),
        xs[i] == find_pkt(xs, k, pn)->Some_0,
        xs[i].k == k,
    decreases xs.len(),
{
    if xs.last().k == k && xs.last().pn == pn {
        xs.len() - 1
    } else {
        let i = lemma_found(xs.drop_last(), k, pn);
        assert(xs[i] == xs.drop_last()[i]);
        i
    }
}

/// Two lists of acts that an ACK frame of a packet of space `k` cannot tell apart.
#[verifier::opaque]
pub open spec fn alike(h: Seq<Ev>, cfg: SpecConfig, l: Life, q1: Seq<Act>, q2: Seq<Act>, k: PacketKind, x: Addr) -> bool {
    &&& homebody(h, q1, x) && homebody(h, q2, x)
    &&& q1.len() > 0 && (q1[0] is Opened || q1[0] is Refused)
    &&& q2.len() > 0 && (q2[0] is Opened || q2[0] is Refused)
    &&& rtt(h, cfg, l, q1, x) == rtt(h, cfg, l, q2, x)
    &&& pkts(h, q1) == pkts(h, q2)
    &&& top_named(frames_in(h, q1), k) == top_named(frames_in(h, q2), k)
    &&& tls(h, cfg, l, q1) == tls(h, cfg, l, q2)
    &&& time_of(h, q1) == time_of(h, q2)
    &&& forall|i: int| 0 <= i < pkts(h, q1).len() && (#[trigger] pkts(h, q1)[i]).counts && pkts(h, q1)[i].k == k ==> is_acked(q1, k, pkts(h, q1)[i].pn)
        == is_acked(q2, k, pkts(h, q1)[i].pn) && is_lost(q1, k, pkts(h, q1)[i].pn) == is_lost(q2, k, pkts(h, q1)[i].pn)
}

/// The first `n` frames of a packet that confirm no address leave none confirmed.
proof fn lemma_cut_unconfirmed(h: Seq<Ev>, a: Seq<Act>, o: Act, n: int, x: Addr)
    requires
        o is Opened,
        homebody(h, a, x),
        home_act(h, o, x),
        0 <= n <= o->Opened_p.frames.len(),
    ensures
        !confirms(h, a.push(cut_to(o, n)), x),
{
    let c = cut_to(o, n);
    let fs = o->Opened_p.frames;
    assert(no_reply(fs.take(n))) by {
        assert forall|v: int| 0 <= v < n implies !((#[trigger] fs.take(n)[v]) is PathResponse) by {
            assert(fs.take(n)[v] == fs[v]);
        }
    }
    assert(home_act(h, c, x));
    lemma_home_push(h, a, c, x);
    lemma_home_confirms(h, a.push(c), x, x);
}

/// What the first `n` frames of a packet decide, and the round trip they leave, are the same after either.
pub proof fn lemma_alike(h: Seq<Ev>, cfg: SpecConfig, l: Life, q1: Seq<Act>, q2: Seq<Act>, o1: Act, o2: Act, n: int, x: Addr)
    requires
        o1 is Opened && o2 is Opened && o1->Opened_p == o2->Opened_p,
        home_act(h, o1, x) && home_act(h, o2, x),
        0 <= n <= o1->Opened_p.frames.len(),
        alike(h, cfg, l, q1, q2, o1->Opened_p.kind, x),
    ensures
        rtt_acked(h, cfg, l, q1, o1, n, x) == rtt_acked(h, cfg, l, q2, o2, n, x),
        forall|i: int| 0 <= i < pkts(h, q1).len() && (#[trigger] pkts(h, q1)[i]).counts && pkts(h, q1)[i].k == o1->Opened_p.kind ==> fate(h, cfg, l, q1, o1, n,
            pkts(h, q1)[i]) == fate(h, cfg, l, q2, o2, n, pkts(h, q1)[i]),
    decreases n,
{
    if n > 0 {
        lemma_alike(h, cfg, l, q1, q2, o1, o2, n - 1, x);
    }
    lemma_alike_rtt(h, cfg, l, q1, q2, o1, o2, n, x);
    assert forall|i: int| 0 <= i < pkts(h, q1).len() && (#[trigger] pkts(h, q1)[i]).counts && pkts(h, q1)[i].k == o1->Opened_p.kind implies fate(h, cfg, l, q1,
        o1, n, pkts(h, q1)[i]) == fate(h, cfg, l, q2, o2, n, pkts(h, q1)[i]) by {
        lemma_alike_fate(h, cfg, l, q1, q2, o1, o2, n, i, x);
    }
}

/// ... of the frame `n`, given those before it.
proof fn lemma_alike_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, q1: Seq<Act>, q2: Seq<Act>, o1: Act, o2: Act, n: int, x: Addr)
    requires
        o1 is Opened && o2 is Opened && o1->Opened_p == o2->Opened_p,
        home_act(h, o1, x) && home_act(h, o2, x),
        0 <= n <= o1->Opened_p.frames.len(),
        alike(h, cfg, l, q1, q2, o1->Opened_p.kind, x),
        n > 0 ==> rtt_acked(h, cfg, l, q1, o1, n - 1, x) == rtt_acked(h, cfg, l, q2, o2, n - 1, x),
        n > 0 ==> forall|i: int| 0 <= i < pkts(h, q1).len() && (#[trigger] pkts(h, q1)[i]).counts && pkts(h, q1)[i].k == o1->Opened_p.kind ==> fate(h, cfg, l,
            q1, o1, n - 1, pkts(h, q1)[i]) == fate(h, cfg, l, q2, o2, n - 1, pkts(h, q1)[i]),
    ensures
        rtt_acked(h, cfg, l, q1, o1, n, x) == rtt_acked(h, cfg, l, q2, o2, n, x),
{
    reveal(alike);
    lemma_cut_unconfirmed(h, q1, o1, n, x);
    lemma_cut_unconfirmed(h, q2, o2, n, x);
    let p = o1->Opened_p;
    if 0 < n {
        assert(time_of(h, q1.push(o1)) == time_of(h, q1) && time_of(h, q2.push(o2)) == time_of(h, q2)) by {
            assert(q1.push(o1).drop_last() =~= q1 && q2.push(o2).drop_last() =~= q2);
        }
        match p.frames[n - 1] {
            SpecFrame::Ack(a) => {
                if find_pkt(pkts(h, q1), p.kind, a.largest) is Some {
                    let i = lemma_found(pkts(h, q1), p.kind, a.largest);
                    let y = pkts(h, q1)[i];
                    lemma_home_old(h, q1, x, y);
                    lemma_home_old(h, q2, x, y);
                    if y.counts {
                        lemma_alike_news(h, cfg, l, q1, q2, o1, o2, n - 1, x);
                    }
                }
            },
            _ => {},
        }
    }
}

/// Frame `n` is news, or news of one that elicits, after either.
proof fn lemma_alike_news(h: Seq<Ev>, cfg: SpecConfig, l: Life, q1: Seq<Act>, q2: Seq<Act>, o1: Act, o2: Act, n: int, x: Addr)
    requires
        o1 is Opened && o2 is Opened && o1->Opened_p == o2->Opened_p,
        0 <= n < o1->Opened_p.frames.len(),
        alike(h, cfg, l, q1, q2, o1->Opened_p.kind, x),
        forall|i: int| 0 <= i < pkts(h, q1).len() && (#[trigger] pkts(h, q1)[i]).counts && pkts(h, q1)[i].k == o1->Opened_p.kind ==> fate(h, cfg, l, q1, o1, n,
            pkts(h, q1)[i]) == fate(h, cfg, l, q2, o2, n, pkts(h, q1)[i]),
    ensures
        news(h, cfg, l, q1, o1, n) == news(h, cfg, l, q2, o2, n),
        news_eliciting(h, cfg, l, q1, o1, n) == news_eliciting(h, cfg, l, q2, o2, n),
{
    reveal(alike);
    let (f, k) = (o1->Opened_p.frames[n], o1->Opened_p.kind);
    let xs = pkts(h, q1);
    assert(pkts(h, q2) == xs);
    if news(h, cfg, l, q1, o1, n) {
        let i = choose|i: int| 0 <= i < xs.len() && #[trigger] xs[i].counts && names_pkt(f, k, xs[i]) && fate(h, cfg, l, q1, o1, n, xs[i]) is None;
        assert(pkts(h, q2)[i].counts && names_pkt(f, k, pkts(h, q2)[i]));
    }
    if news(h, cfg, l, q2, o2, n) {
        let i = choose|i: int| 0 <= i < pkts(h, q2).len() && #[trigger] pkts(h, q2)[i].counts && names_pkt(f, k, pkts(h, q2)[i]) && fate(h, cfg, l, q2, o2, n,
            pkts(h, q2)[i]) is None;
        assert(xs[i].counts && names_pkt(f, k, xs[i]));
    }
    if news_eliciting(h, cfg, l, q1, o1, n) {
        let i = choose|i: int| 0 <= i < xs.len() && #[trigger] xs[i].eliciting && names_pkt(f, k, xs[i]) && fate(h, cfg, l, q1, o1, n, xs[i]) is None;
        lemma_eliciting_counts(h, q1, i);
        assert(pkts(h, q2)[i].eliciting && names_pkt(f, k, pkts(h, q2)[i]));
    }
    if news_eliciting(h, cfg, l, q2, o2, n) {
        let i = choose|i: int| 0 <= i < pkts(h, q2).len() && #[trigger] pkts(h, q2)[i].eliciting && names_pkt(f, k, pkts(h, q2)[i]) && fate(h, cfg, l, q2, o2,
            n, pkts(h, q2)[i]) is None;
        lemma_eliciting_counts(h, q1, i);
        assert(xs[i].eliciting && names_pkt(f, k, xs[i]));
    }
}

/// What the first `n` frames decided of the packet `i`.
proof fn lemma_alike_fate(h: Seq<Ev>, cfg: SpecConfig, l: Life, q1: Seq<Act>, q2: Seq<Act>, o1: Act, o2: Act, n: int, i: int, x: Addr)
    requires
        o1 is Opened && o2 is Opened && o1->Opened_p == o2->Opened_p,
        0 <= n <= o1->Opened_p.frames.len(),
        alike(h, cfg, l, q1, q2, o1->Opened_p.kind, x),
        0 <= i < pkts(h, q1).len() && pkts(h, q1)[i].counts && pkts(h, q1)[i].k == o1->Opened_p.kind,
        rtt_acked(h, cfg, l, q1, o1, n, x) == rtt_acked(h, cfg, l, q2, o2, n, x),
        n > 0 ==> forall|v: int| 0 <= v < pkts(h, q1).len() && (#[trigger] pkts(h, q1)[v]).counts && pkts(h, q1)[v].k == o1->Opened_p.kind ==> fate(h, cfg, l,
            q1, o1, n - 1, pkts(h, q1)[v]) == fate(h, cfg, l, q2, o2, n - 1, pkts(h, q1)[v]),
    ensures
        fate(h, cfg, l, q1, o1, n, pkts(h, q1)[i]) == fate(h, cfg, l, q2, o2, n, pkts(h, q1)[i]),
{
    let y = pkts(h, q1)[i];
    assert(is_acked(q1, y.k, y.pn) == is_acked(q2, y.k, y.pn) && is_lost(q1, y.k, y.pn) == is_lost(q2, y.k, y.pn) && pkts(h, q2) == pkts(h, q1)
        && top_named(frames_in(h, q1), y.k) == top_named(frames_in(h, q2), y.k)) by {
        reveal(alike);
    }
    assert(current_path(h, cfg, l, q1) == x && current_path(h, cfg, l, q2) == x && time_of(h, q1.push(o1)) == time_of(h, q2.push(o2))) by {
        reveal(alike);
        lemma_home_path(h, cfg, l, q1, x);
        lemma_home_path(h, cfg, l, q2, x);
        assert(q1.push(o1).drop_last() =~= q1 && q2.push(o2).drop_last() =~= q2);
    }
    if n > 0 {
        lemma_alike_news(h, cfg, l, q1, q2, o1, o2, n - 1, x);
        assert(fate(h, cfg, l, q1, o1, n - 1, y) == fate(h, cfg, l, q2, o2, n - 1, y));
    }
}

// =====================================================================================================================
// What a history did to the packets in flight of one space
// =====================================================================================================================

/// What a history of path 0 alone went through is so too.
pub proof fn lemma_part(o: LdRun, n: LdRun)
    requires
        n.grew(o),
        ld_ok(n),
        homed(n, 0),
    ensures
        ld_ok(o),
        homed(o, 0),
        o.steps.len() <= n.steps.len(),
        n.at(o.steps.len() as int) == o.now_state(),
{
    quic::api_spec::ld_run::lemma_grew_refl(o);
    lemma_before(o, o, n);
    reveal(homed);
    reveal(LdRun::grew);
    let c = o.steps.len() as int;
    assert(o.first == n.first);
    assert forall|i: int| 0 <= i < c implies homely((#[trigger] o.steps[i]).act, 0) by {
        assert(n.steps.subrange(0, c)[i] == n.steps[i]);
        assert(o.steps[i] == n.steps[i]);
    }
}

/// The 1-RTT space is never given up.
pub proof fn lemma_one_rtt_kept(r: LdRun, i: int)
    requires
        ld_ok(r),
        homed(r, 0),
        0 <= i <= r.steps.len(),
    ensures
        !given_up(r.at(i), PacketKind::OneRtt),
    decreases i,
{
    if i == 0 {
        assert(!given_up(r.at(0), PacketKind::OneRtt)) by {
            reveal(ld_ok);
        }
    } else {
        lemma_one_rtt_kept(r, i - 1);
        lemma_gone_step(r, i - 1, PacketKind::OneRtt);
        assert(homely(r.steps[i - 1].act, 0)) by {
            reveal(homed);
        }
    }
}

/// Steps that no frame decides leave what is in flight in a space not given up.
proof fn lemma_idle_fl(o: LdRun, n: LdRun, k: PacketKind, i: int)
    requires
        ld_ok(n),
        ld_idle(o, n),
        !given_up(n.now_state(), k),
        o.steps.len() <= i <= n.steps.len(),
    ensures
        n.at(i).fl[sp(k)] == n.now_state().fl[sp(k)],
        !given_up(n.at(i), k),
    decreases n.steps.len() - i,
{
    lemma_gone_range(n, i, n.steps.len() as int, k);
    assert(n.at(n.steps.len() as int) == n.now_state());
    if i < n.steps.len() {
        lemma_idle_fl(o, n, k, i + 1);
        quic::api_spec::ld_thm::lemma_at(n, i);
        quic::api_spec::ld_thm::lemma_shaped(n, i);
        lemma_gone_step(n, i, k);
        assert(no_frames(n.steps[i].act)) by {
            reveal(ld_idle);
        }
    }
}

/// ... from before them to after.
pub proof fn lemma_idle_kept(o: LdRun, n: LdRun, k: PacketKind)
    requires
        ld_ok(n),
        homed(n, 0),
        ld_idle(o, n),
        !given_up(n.now_state(), k),
    ensures
        o.now_state().fl[sp(k)] == n.now_state().fl[sp(k)],
        !given_up(o.now_state(), k),
        ld_ok(o),
        homed(o, 0),
{
    lemma_idle_grew(o, n);
    lemma_part(o, n);
    lemma_idle_fl(o, n, k, o.steps.len() as int);
}

/// ... and so do frames with no PATH_RESPONSE whose ACK frames are of other spaces.
pub proof fn lemma_frames_kept(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, k: PacketKind, now: u64, tp: AckTp)
    requires
        ld_ok(n),
        homed(n, 0),
        ld_frames(o, n, xs, now, tp),
        no_answer(xs),
        forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).1 is Ack ==> xs[i].0 != k,
        !given_up(n.now_state(), k),
    ensures
        o.now_state().fl[sp(k)] == n.now_state().fl[sp(k)],
        !given_up(o.now_state(), k),
        ld_ok(o),
        homed(o, 0),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_idle_kept(o, n, k);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_idle_kept(b, n, k);
        lemma_one_kept(a, b, xs.last(), k, now, tp);
        let d = xs.drop_last();
        assert(no_answer(d)) by {
            assert forall|i: int| 0 <= i < d.len() implies !((#[trigger] d[i]).1 is PathResponse) by {
                assert(d[i] == xs[i]);
            }
        }
        assert forall|i: int| 0 <= i < d.len() && (#[trigger] d[i]).1 is Ack implies d[i].0 != k by {
            assert(d[i] == xs[i]);
        }
        lemma_frames_kept(o, a, d, k, now, tp);
    }
}

proof fn lemma_one_kept(a: LdRun, b: LdRun, x: (PacketKind, SpecFrame), k: PacketKind, now: u64, tp: AckTp)
    requires
        ld_ok(b),
        homed(b, 0),
        ld_frame(a, b, x, now, tp),
        !(x.1 is PathResponse),
        x.1 is Ack ==> x.0 != k,
        !given_up(b.now_state(), k),
    ensures
        a.now_state().fl[sp(k)] == b.now_state().fl[sp(k)],
        !given_up(a.now_state(), k),
        ld_ok(a),
        homed(a, 0),
{
    lemma_frame_grew(a, b, x, now, tp);
    lemma_part(a, b);
    lemma_gone_range(b, a.steps.len() as int, b.steps.len() as int, k);
    assert(b.at(b.steps.len() as int) == b.now_state());
    if let SpecFrame::Ack(f) = x.1 {
        let t = clamped(now, a.now_state().clock);
        let q = lemma_told(a, b, x.0, f, t, tp);
        reveal(ack_told);
        assert(sp(x.0) != sp(k));
        assert(0 <= sp(k) < 3);
    }
}

/// A space whose ACK frame was taken had not been given up before the frames.
pub proof fn lemma_frames_live(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp, i: int)
    requires
        ld_ok(n),
        homed(n, 0),
        ld_frames(o, n, xs, now, tp),
        0 <= i < xs.len() && xs[i].1 is Ack,
    ensures
        !given_up(o.now_state(), xs[i].0),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    let k = xs[i].0;
    let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
    lemma_idle_grew(b, n);
    lemma_part(b, n);
    lemma_frame_grew(a, b, xs.last(), now, tp);
    lemma_part(a, b);
    lemma_frames_grew(o, a, xs.drop_last(), now, tp);
    lemma_part(o, a);
    if i < xs.len() - 1 {
        assert(xs.drop_last()[i] == xs[i]);
        lemma_frames_live(o, a, xs.drop_last(), now, tp, i);
    } else {
        lemma_gone_range(a, o.steps.len() as int, a.steps.len() as int, k);
        assert(a.at(a.steps.len() as int) == a.now_state());
        if k is OneRtt {
            lemma_one_rtt_kept(o, o.steps.len() as int);
            assert(o.at(o.steps.len() as int) == o.now_state());
        }
    }
}

// =====================================================================================================================
// What the acts beyond have decided
// =====================================================================================================================

/// The acts `w` go on from `q`, sent nothing, and stand at `r`, where space `k`'s packets in flight are those of `e`, at which `q` stands: they say of
/// each packet of space `k` what `q` says.
#[verifier::spinoff_prover]
pub proof fn lemma_no_more(h: Seq<Ev>, q: Seq<Act>, w: Seq<Act>, e: LdRun, r: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind, i: int)
    requires
        stands(h, q, e, e.steps.len() as int, m, 0, x),
        stands(h, w, r, r.steps.len() as int, m, 0, x),
        all_judged(h, w),
        w.len() >= q.len() && w.take(q.len() as int) == q,
        !given_up(e.now_state(), k),
        e.now_state().fl[sp(k)] == r.now_state().fl[sp(k)],
        0 <= i < pkts(h, q).len() && pkts(h, q)[i].counts && pkts(h, q)[i].k == k,
    ensures
        is_acked(w, k, pkts(h, q)[i].pn) == is_acked(q, k, pkts(h, q)[i].pn),
        is_lost(w, k, pkts(h, q)[i].pn) == is_lost(q, k, pkts(h, q)[i].pn),
{
    let pn = pkts(h, q)[i].pn;
    let n = e.steps.len() as int;
    let f = lemma_pkt_flown(h, q, i);
    assert(sent_in(e, n, k, pn)) by {
        reveal(stands);
        reveal(tied);
        assert(sents(e.steps).len() == flights(h, q).len());
        assert(recorded(sents(e.steps)[f], flights(h, q)[f], m));
        assert(sents(e.steps.take(n))[f] == sents(e.steps)[f]);
    }
    assert(decided(q, k, pn) || holds(e.at(n).fl[sp(k)], pn)) by {
        reveal(stands);
        reveal(agrees);
        reveal(all_there);
        assert(e.at(n) == e.now_state());
    }
    assert(is_acked(q, k, pn) ==> is_acked(w, k, pn)) by {
        if is_acked(q, k, pn) {
            let v = choose|v: int| 0 <= v < q.len() && ((#[trigger] q[v]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
            assert(w.take(q.len() as int)[v] == w[v]);
        }
    }
    assert(is_lost(q, k, pn) ==> is_lost(w, k, pn)) by {
        if is_lost(q, k, pn) {
            let v = choose|v: int| 0 <= v < q.len() && ((#[trigger] q[v]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn);
            assert(w.take(q.len() as int)[v] == w[v]);
        }
    }
    if decided(q, k, pn) {
        // what is decided is not decided again
        assert forall|v: int| q.len() <= v < w.len() implies !decides(#[trigger] w[v], k, pn) by {
            if decides(w[v], k, pn) {
                assert(judged(h, w.take(v), w[v])) by {
                    reveal(all_judged);
                }
                let a = w.take(v);
                assert(decided(a, k, pn)) by {
                    if is_acked(q, k, pn) {
                        let u = choose|u: int| 0 <= u < q.len() && ((#[trigger] q[u]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
                        assert(w.take(q.len() as int)[u] == w[u]);
                        assert(a[u] == w[u]);
                    } else {
                        let u = choose|u: int| 0 <= u < q.len() && ((#[trigger] q[u]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn);
                        assert(w.take(q.len() as int)[u] == w[u]);
                        assert(a[u] == w[u]);
                    }
                }
            }
        }
        assert(is_acked(w, k, pn) ==> is_acked(q, k, pn)) by {
            if is_acked(w, k, pn) {
                let v = choose|v: int| 0 <= v < w.len() && ((#[trigger] w[v]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
                assert(decides(w[v], k, pn));
                assert(w.take(q.len() as int)[v] == w[v]);
            }
        }
        assert(is_lost(w, k, pn) ==> is_lost(q, k, pn)) by {
            if is_lost(w, k, pn) {
                let v = choose|v: int| 0 <= v < w.len() && ((#[trigger] w[v]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn);
                assert(decides(w[v], k, pn));
                assert(w.take(q.len() as int)[v] == w[v]);
            }
        }
    } else {
        assert(!decided(w, k, pn)) by {
            reveal(stands);
            reveal(agrees);
            assert(r.at(r.steps.len() as int) == r.now_state());
        }
    }
}

} // verus!
