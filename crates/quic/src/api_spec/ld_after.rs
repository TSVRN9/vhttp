//! What one ACK frame makes of loss recovery's state (RFC 9002 A.7), said as a function of the state before it: which packets
//! in flight it leaves, and each estimate and timer. `ld_heard` says which steps the frame may cause; this is what they come to,
//! for the layers above that read a history by its frames.
use super::ld_fold::detects;
use super::ld_frames::{ld_frame, ld_frames, ld_idle, no_frames};
use super::ld_heard::*;
use super::ld_run::*;
use crate::ack::{ack_contains, ack_range, SpecAck};
use crate::api::recovery::*;
use crate::api_spec::conn_api::{SpecPathRtt, SpecRecBatch, SpecRecord, SpecRecovery};
use crate::datagram::PathId;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use vstd::map::*;
use vstd::prelude::*;

verus! {

/// `s` holds the packet `r`, whether marked as following an acknowledged one or not.
pub open spec fn has(s: Seq<SpecRecord>, r: SpecRecord) -> bool {
    exists|y: int| 0 <= y < s.len() && same_pkt(#[trigger] s[y], r)
}

pub open spec fn same_pkt(p: SpecRecord, r: SpecRecord) -> bool {
    p == (SpecRecord { acked_before: p.acked_before, ..r })
}

/// The Largest Acknowledged once a frame naming `x` came.
pub open spec fn top(l: Option<u64>, x: u64) -> u64 {
    match l { Some(m) => if m > x { m } else { x }, None => x }
}

/// The estimates after the frame: its sample taken, if one is due, by the packet `r` it is of.
pub open spec fn rtt_told(s: LdState, m: Map<PathId, SpecPathRtt>, k: PacketKind, a: SpecAck, t: u64, tp: AckTp) -> bool {
    if acks_new(s, k, a) && sample_due(s, k, a) {
        forall|x: int| 0 <= x < s.fl[sp(k)].len() && (#[trigger] s.fl[sp(k)][x]).pn == a.largest ==> {
            let r = s.fl[sp(k)][x];
            m == s.v.rtt.insert(r.path, rtt_update(s.v.rtt[r.path], sub0(t, r.time), rtt_ack_delay(k, ack_delay_us(a.delay, tp.exp), tp.mad), t))
        }
    } else {
        m == s.v.rtt
    }
}

/// The packet in flight `r` leaves: the frame acknowledges it, or by path `q`'s estimate it is lost (RFC 9002 §6.1).
pub open spec fn leaves(s: LdState, n: LdState, k: PacketKind, a: SpecAck, t: u64, q: PathId, r: SpecRecord) -> bool {
    ack_contains(a, r.pn) || acks_new(s, k, a) && rfc_lost(r, top(s.la[sp(k)], a.largest), t, loss_delay_spec(n.v.rtt[q]))
}

/// The ACK frame `a` of space `k` taken at `t`, with path `q` active, led from the state `s` to `n`.
#[verifier::opaque]
pub open spec fn ack_told(s: LdState, n: LdState, k: PacketKind, a: SpecAck, t: u64, tp: AckTp, q: PathId) -> bool {
    let (i, w) = (sp(k), acks_new(s, k, a));
    &&& n.la == s.la.update(i, Some(top(s.la[i], a.largest)))
    &&& n.next == s.next && n.clock == s.clock
    &&& rtt_told(s, n.v.rtt, k, a, t, tp)
    &&& forall|j: int| 0 <= j < 3 && j != i ==> #[trigger] n.fl[j] == s.fl[j]
    &&& forall|x: int| 0 <= x < s.fl[i].len() ==> has(n.fl[i], #[trigger] s.fl[i][x]) == !leaves(s, n, k, a, t, q, s.fl[i][x])
    &&& forall|y: int| 0 <= y < n.fl[i].len() ==> has(s.fl[i], #[trigger] n.fl[i][y])
    &&& w ==> n.v.rtt.contains_key(q)
    &&& n.v == (SpecRecovery {
        backlog: n.v.backlog,
        rtt: n.v.rtt,
        acked_at: n.v.acked_at,
        acked_sent: n.v.acked_sent,
        pto_count: if w { 0 } else { s.v.pto_count },
        loss_time: if w { s.v.loss_time.update(i, rfc_loss_at(n.fl[i], n.la[i], loss_delay_spec(n.v.rtt[q]))) } else { s.v.loss_time },
        ..s.v
    })
}

/// From `s`, whose Largest Acknowledged is raised, ranges of `a` alone led to `m`.
spec fn ranged(s: LdState, m: LdState, k: PacketKind, a: SpecAck) -> bool {
    let i = sp(k);
    &&& m.la == s.la && m.next == s.next && m.clock == s.clock && m.fl.len() == s.fl.len()
    &&& forall|j: int| 0 <= j < 3 && j != i ==> #[trigger] m.fl[j] == s.fl[j]
    &&& forall|x: int| 0 <= x < s.fl[i].len() ==> has(m.fl[i], #[trigger] s.fl[i][x]) || ack_contains(a, s.fl[i][x].pn)
    &&& forall|y: int| 0 <= y < m.fl[i].len() ==> has(s.fl[i], #[trigger] m.fl[i][y])
    &&& m.v == (SpecRecovery { backlog: m.v.backlog, acked_sent: m.v.acked_sent, ..s.v })
}

proof fn lemma_has(s: Seq<SpecRecord>, y: int, r: SpecRecord)
    requires
        0 <= y < s.len(),
        same_pkt(s[y], r),
    ensures
        has(s, r),
{
}

proof fn lemma_has_trans(s: Seq<SpecRecord>, m: Seq<SpecRecord>, r: SpecRecord)
    requires
        has(m, r),
        forall|y: int| 0 <= y < m.len() ==> has(s, #[trigger] m[y]),
    ensures
        has(s, r),
{
    let y = choose|y: int| 0 <= y < m.len() && same_pkt(#[trigger] m[y], r);
    let z = choose|z: int| 0 <= z < s.len() && same_pkt(#[trigger] s[z], m[y]);
    lemma_has(s, z, r);
}

proof fn lemma_range_one(s: LdState, m: LdState, n: LdState, k: PacketKind, a: SpecAck, act: LdAct)
    requires
        s.fl.len() == 3,
        ranged(s, m, k, a),
        ld_step(m, act, n),
        act matches LdAct::Acked { k: k2, lo, hi, i, j } && k2 == k && forall|p: u64| lo <= p <= hi ==> #[trigger] ack_contains(a, p),
    ensures
        ranged(s, n, k, a),
{
    let (lo, hi, i, j) = match act { LdAct::Acked { lo, hi, i, j, .. } => (lo, hi, i, j), _ => arbitrary() };
    let e = m.fl[sp(k)];
    let f = n.fl[sp(k)];
    let tail = e.subrange(j, e.len() as int);
    assert(f == e.subrange(0, i) + first_after_acked(tail));
    assert forall|y: int| 0 <= y < f.len() implies has(e, #[trigger] f[y]) by {
        lemma_has(e, if y < i { y } else { y + j - i }, f[y]);
    }
    assert forall|y: int| 0 <= y < f.len() implies has(s.fl[sp(k)], #[trigger] f[y]) by {
        lemma_has_trans(s.fl[sp(k)], e, f[y]);
    }
    assert forall|x: int| 0 <= x < s.fl[sp(k)].len() implies has(f, #[trigger] s.fl[sp(k)][x]) || ack_contains(a, s.fl[sp(k)][x].pn) by {
        let r = s.fl[sp(k)][x];
        if has(e, r) {
            let y = choose|y: int| 0 <= y < e.len() && same_pkt(#[trigger] e[y], r);
            if y < i {
                lemma_has(f, y, r);
            } else if y >= j {
                assert(tail[y - j] == e[y]);
                lemma_has(f, y - j + i, r);
            } else {
                assert(lo <= e[y].pn <= hi);
            }
        }
    }
}

proof fn lemma_ranges(r: LdRun, i0: int, i: int, k: PacketKind, a: SpecAck, now: u64, q: PathId, mad: u64)
    requires
        ld_ok(r),
        r.at(i0).fl.len() == 3,
        0 <= i0 <= i <= r.steps.len(),
        forall|x: int| i0 <= x < i ==> (#[trigger] r.steps[x]).act is Acked && caused(LdCause::Ack { k, a, now, q, mad }, r.steps[x].act),
    ensures
        ranged(r.at(i0), r.at(i), k, a),
    decreases i,
{
    hide(ranged);
    hide(ld_step);
    hide(caused);
    let s = r.at(i0);
    if i == i0 {
        reveal(ranged);
        assert forall|x: int| 0 <= x < s.fl[sp(k)].len() implies has(s.fl[sp(k)], #[trigger] s.fl[sp(k)][x]) by {
            lemma_has(s.fl[sp(k)], x, s.fl[sp(k)][x]);
        }
    } else {
        lemma_ranges(r, i0, i - 1, k, a, now, q, mad);
        let act = r.steps[i - 1].act;
        assert(act is Acked && caused(LdCause::Ack { k, a, now, q, mad }, act));
        assert(act matches LdAct::Acked { k: k2, lo, hi, i, j } && k2 == k && forall|p: u64| lo <= p <= hi ==> #[trigger] ack_contains(a, p)) by {
            reveal(caused);
        }
        lemma_step_at(r, i - 1);
        lemma_range_one(s, r.at(i - 1), r.at(i), k, a, r.steps[i - 1].act);
    }
}

pub proof fn lemma_step_at(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        ld_step(r.at(i), r.steps[i].act, r.at(i + 1)),
{
    reveal(ld_ok);
    assert(r.steps[i].to == r.at(i + 1));
}

/// The history's states each have three spaces.
pub proof fn lemma_three(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        r.at(i).fl.len() == 3 && r.at(i).la.len() == 3 && r.at(i).next.len() == 3 && r.at(i).mark.len() == 3,
    decreases i,
{
    hide(ld_step);
    if i > 0 {
        lemma_three(r, i - 1);
        lemma_step_at(r, i - 1);
        lemma_three_step(r.at(i - 1), r.steps[i - 1].act, r.at(i));
    } else {
        reveal(ld_ok);
    }
}

proof fn lemma_three_step(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        a.fl.len() == 3 && a.la.len() == 3 && a.next.len() == 3 && a.mark.len() == 3,
    ensures
        b.fl.len() == 3 && b.la.len() == 3 && b.next.len() == 3 && b.mark.len() == 3,
{
}

/// A frame that acknowledges nothing in flight only names its Largest Acknowledged.
proof fn lemma_told_still(s: LdState, b: LdState, n: LdState, k: PacketKind, a: SpecAck, t: u64, tp: AckTp, q: PathId)
    requires
        s.fl.len() == 3 && s.la.len() == 3,
        named_step(s, b, k, a.largest),
        ranged(b, n, k, a),
        !acks_new(s, k, a),
    ensures
        ack_told(s, n, k, a, t, tp, q),
{
    reveal(ack_told);
    assert(n.v.loss_time == s.v.loss_time);
}

/// After the ranges (`m`): the sample if one is due (`c`), the backoff's reset (`d`), the loss pass (`e`) and the loss time (`n`).
#[verifier::spinoff_prover]
proof fn lemma_told_moved(s: LdState, b: LdState, m: LdState, c: LdState, d: LdState, e: LdState, n: LdState, k: PacketKind, a: SpecAck, t: u64, tp: AckTp, q: PathId, cnt: int, mad: u64)
    requires
        s.fl.len() == 3 && s.la.len() == 3,
        named_step(s, b, k, a.largest),
        ranged(b, m, k, a),
        acks_new(s, k, a),
        rtt_told(s, c.v.rtt, k, a, t, tp),
        c == (LdState { v: SpecRecovery { rtt: c.v.rtt, ..m.v }, ..m }),
        ld_step(c, LdAct::Newly { k, now: t }, d),
        ld_step(d, LdAct::Lost { k, now: t, q, n: cnt, mad }, e),
        ld_step(e, LdAct::LossTime { k, q }, n),
        forall|y: int| 0 <= y < n.fl[sp(k)].len() ==> !ack_contains(a, (#[trigger] n.fl[sp(k)][y]).pn),
    ensures
        ack_told(s, n, k, a, t, tp, q),
{
    reveal(ack_told);
    let i = sp(k);
    let (f, g) = (m.fl[i], n.fl[i]);
    let la = top(s.la[i], a.largest);
    let delay = loss_delay_spec(n.v.rtt[q]);
    assert(m.la[i] == Some(la));
    assert(g == f.skip(cnt));
    assert forall|y: int| 0 <= y < g.len() implies has(s.fl[i], #[trigger] g[y]) by {
        assert(g[y] == f[y + cnt]);
    }
    assert forall|x: int| 0 <= x < s.fl[i].len() implies has(g, #[trigger] s.fl[i][x]) == !leaves(s, n, k, a, t, q, s.fl[i][x]) by {
        let r = s.fl[i][x];
        if has(g, r) {
            let y = choose|y: int| 0 <= y < g.len() && same_pkt(#[trigger] g[y], r);
            assert(g[y] == f[y + cnt]);
            assert(!rfc_lost(f[y + cnt], la, t, delay));
        } else if !ack_contains(a, r.pn) {
            assert(has(f, r));
            let y = choose|y: int| 0 <= y < f.len() && same_pkt(#[trigger] f[y], r);
            if y >= cnt {
                assert(g[y - cnt] == f[y]);
                lemma_has(g, y - cnt, r);
            }
            assert(rfc_lost(f[y], la, t, delay));
        }
    }
    assert(n.v.loss_time == s.v.loss_time.update(i, rfc_loss_at(n.fl[i], n.la[i], delay)));
}

/// An ACK frame's steps come to `told`, by the time threshold of some path.
#[verifier::spinoff_prover]
pub proof fn lemma_told(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, t: u64, tp: AckTp) -> (q: PathId)
    requires
        ld_ok(o),
        ld_ack(o, n, k, a, t, tp.mad),
        ld_ran(o, n, k, a, t, tp),
    ensures
        ld_ok(n),
        n.grew(o),
        ack_told(o.now_state(), n.now_state(), k, a, t, tp, q),
{
    reveal(ld_ack);
    reveal(ld_ran);
    reveal(ld_by);
    let (m, p) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now: t, q, mad: tp.mad })
        && did_one(o, m, LdAct::Named { k, largest: a.largest });
    lemma_heard_one_grew(o, m, LdAct::Named { k, largest: a.largest });
    lemma_grew_trans(o, m, n);
    let s = o.now_state();
    let (l, z) = (o.steps.len() as int, n.steps.len() as int);
    let cut = z - tail_len(s, k, a);
    assert(n.at(l) == s && n.at(l + 1) == m.now_state() && n.steps[l].act == LdAct::Named { k, largest: a.largest }) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m.steps.len() as int)[l] == m.steps[l]);
        if l > 0 {
            assert(n.steps.subrange(0, l)[l - 1] == o.steps[l - 1]);
        }
    }
    let b = n.at(l + 1);
    lemma_three(n, l);
    lemma_three(n, l + 1);
    assert(named_step(s, b, k, a.largest)) by {
        reveal(ld_ok);
        assert(ld_step(n.at(l), n.steps[l].act, n.steps[l].to));
    }
    assert forall|x: int| l + 1 <= x < cut implies (#[trigger] n.steps[x]).act is Acked && caused(
        LdCause::Ack { k, a, now: t, q: p, mad: tp.mad }, n.steps[x].act) by {}
    lemma_ranges(n, l + 1, cut, k, a, t, p, tp.mad);
    if acks_new(s, k, a) {
        let q = choose|q: u64| #[trigger] ended(n.steps, k, t, q);
        lemma_tail(n, s, b, cut, k, a, t, tp, q);
        q
    } else {
        lemma_told_still(s, b, n.now_state(), k, a, t, tp, p);
        p
    }
}

/// `lemma_told` by the path `w` whose time threshold every loss pass from `o` to `n` is by (`ld_heard::ld_on`): with nothing newly
/// acknowledged no threshold is read, and otherwise the steps end with `w`'s loss time.
#[verifier::spinoff_prover]
pub proof fn lemma_told_on(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, t: u64, tp: AckTp, w: PathId)
    requires
        ld_ok(o),
        ld_ack(o, n, k, a, t, tp.mad),
        ld_ran(o, n, k, a, t, tp),
        ld_on(o, n, w),
    ensures
        ld_ok(n),
        n.grew(o),
        ack_told(o.now_state(), n.now_state(), k, a, t, tp, w),
{
    reveal(ld_ack);
    reveal(ld_ran);
    reveal(ld_by);
    let (m, p) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now: t, q, mad: tp.mad })
        && did_one(o, m, LdAct::Named { k, largest: a.largest });
    lemma_heard_one_grew(o, m, LdAct::Named { k, largest: a.largest });
    lemma_grew_trans(o, m, n);
    let s = o.now_state();
    let (l, z) = (o.steps.len() as int, n.steps.len() as int);
    let cut = z - tail_len(s, k, a);
    assert(n.at(l) == s && n.at(l + 1) == m.now_state() && n.steps[l].act == LdAct::Named { k, largest: a.largest }) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m.steps.len() as int)[l] == m.steps[l]);
        if l > 0 {
            assert(n.steps.subrange(0, l)[l - 1] == o.steps[l - 1]);
        }
    }
    let b = n.at(l + 1);
    lemma_three(n, l);
    lemma_three(n, l + 1);
    assert(named_step(s, b, k, a.largest)) by {
        reveal(ld_ok);
        assert(ld_step(n.at(l), n.steps[l].act, n.steps[l].to));
    }
    assert forall|x: int| l + 1 <= x < cut implies (#[trigger] n.steps[x]).act is Acked && caused(
        LdCause::Ack { k, a, now: t, q: p, mad: tp.mad }, n.steps[x].act) by {}
    lemma_ranges(n, l + 1, cut, k, a, t, p, tp.mad);
    if acks_new(s, k, a) {
        let q = choose|q: u64| #[trigger] ended(n.steps, k, t, q);
        assert(q == w) by {
            assert(act_on(n.steps[z - 1].act, w));
        }
        lemma_tail(n, s, b, cut, k, a, t, tp, w);
    } else {
        lemma_told_still(s, b, n.now_state(), k, a, t, tp, w);
    }
}

/// `lemma_told` past the ranges.
proof fn lemma_tail(n: LdRun, s: LdState, b: LdState, cut: int, k: PacketKind, a: SpecAck, t: u64, tp: AckTp, q: PathId)
    requires
        ld_ok(n),
        s.fl.len() == 3 && s.la.len() == 3,
        named_step(s, b, k, a.largest),
        ranged(b, n.at(cut), k, a),
        acks_new(s, k, a),
        0 <= cut == n.steps.len() - tail_len(s, k, a),
        ended(n.steps, k, t, q),
        sample_due(s, k, a) ==> forall|x: int| 0 <= x < s.fl[sp(k)].len() && (#[trigger] s.fl[sp(k)][x]).pn == a.largest ==> sampled(
            n.steps, n.steps.len() - 4, k, a, t, tp, sent_as(s.fl[sp(k)][x])),
        forall|y: int| 0 <= y < n.now_state().fl[sp(k)].len() ==> !ack_contains(a, (#[trigger] n.now_state().fl[sp(k)][y]).pn),
    ensures
        ack_told(s, n.now_state(), k, a, t, tp, q),
{
    let z = n.steps.len() as int;
    let (m, c, d, e) = (n.at(cut), n.at(z - 3), n.at(z - 2), n.at(z - 1));
    let cnt = match n.steps[z - 2].act { LdAct::Lost { n, .. } => n, _ => 0 };
    let mad = match n.steps[z - 2].act { LdAct::Lost { mad, .. } => mad, _ => 0 };
    assert(ld_step(c, n.steps[z - 3].act, d) && ld_step(d, n.steps[z - 2].act, e) && ld_step(e, n.steps[z - 1].act, n.now_state())) by {
        reveal(ld_ok);
        assert(n.steps[z - 3].to == d && n.steps[z - 2].to == e);
        assert(n.steps[z - 1].to == n.now_state());
    }
    assert(rtt_told(s, c.v.rtt, k, a, t, tp) && c == (LdState { v: SpecRecovery { rtt: c.v.rtt, ..m.v }, ..m })) by {
        if sample_due(s, k, a) {
            assert(ld_step(m, n.steps[z - 4].act, c)) by {
                reveal(ld_ok);
                assert(n.steps[z - 4].to == c);
            }
            let y = choose|x: int| 0 <= x < s.fl[sp(k)].len() && (#[trigger] s.fl[sp(k)][x]).pn == a.largest
                && s.fl[sp(k)][x].epoch == s.v.cc[s.fl[sp(k)][x].path].epoch;
            assert(sampled(n.steps, z - 4, k, a, t, tp, sent_as(s.fl[sp(k)][y])));
        }
    }
    lemma_told_moved(s, b, m, c, d, e, n.now_state(), k, a, t, tp, q, cnt, mad);
}

/// The steps since `o` neither start a path nor start one again.
pub open spec fn one_path(o: LdRun, n: LdRun) -> bool {
    forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Path) && !(n.steps[i].act is Reset)
}

/// What steps that no frame decides leave alone: the times and the estimates, and what is in flight in a space not given up.
pub open spec fn still(s: LdState, n: LdState, k: PacketKind) -> bool {
    &&& n.la == s.la && n.clock == s.clock && n.v.rtt == s.v.rtt
    &&& n.v.cc.dom() == s.v.cc.dom()
    &&& forall|q: PathId| #[trigger] n.v.cc.contains_key(q) ==> n.v.cc[q].epoch == s.v.cc[q].epoch
    &&& (k is OneRtt || n.v.space_gen[sp(k)] == 0) ==> n.fl[sp(k)] == s.fl[sp(k)] && (k is OneRtt || s.v.space_gen[sp(k)] == 0)
}

proof fn lemma_still_one(s: LdState, n: LdState, act: LdAct, k: PacketKind)
    requires
        s.fl.len() == 3,
        ld_step(s, act, n),
        no_frames(act) && !(act is Path),
        s.v.space_gen.len() == 3,
    ensures
        still(s, n, k),
        n.v.space_gen.len() == 3,
{
    assert(n.v.cc.dom() =~= s.v.cc.dom());
}

pub proof fn lemma_still(o: LdRun, n: LdRun, k: PacketKind, j: int)
    requires
        ld_ok(n),
        ld_idle(o, n),
        one_path(o, n),
        o.steps.len() <= j <= n.steps.len(),
    ensures
        still(o.now_state(), n.at(j), k),
    decreases j,
{
    reveal(ld_idle);
    let l = o.steps.len() as int;
    assert(n.at(l) == o.now_state()) by {
        if l > 0 {
            assert(n.steps.take(l)[l - 1] == o.steps[l - 1]);
        }
    }
    if j > l {
        lemma_still(o, n, k, j - 1);
        lemma_three(n, j - 1);
        lemma_gens(n, j - 1);
        lemma_step_at(n, j - 1);
        assert(no_frames(n.steps[j - 1].act));
        lemma_still_one(n.at(j - 1), n.at(j), n.steps[j - 1].act, k);
    }
}

proof fn lemma_gens(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        r.at(i).v.space_gen.len() == 3,
{
    if i > 0 {
        reveal(ld_ok);
        reveal(ld_fit);
        assert(ld_fit(r.steps[i - 1].to));
    }
}

/// Every record of every batch that waits for the controller is of a path that `on` has.
pub open spec fn batches_on(b: Seq<SpecRecBatch>, on: spec_fn(PathId) -> bool) -> bool {
    forall|i: int, j: int| 0 <= i < b.len() && 0 <= j < b[i].records.len() ==> on(#[trigger] b[i].records[j].path)
}

/// A step adds to the queue only what it detects.
#[verifier::spinoff_prover]
pub proof fn lemma_batches_on(a: LdState, act: LdAct, b: LdState, on: spec_fn(PathId) -> bool)
    requires
        ld_step(a, act, b),
        batches_on(a.v.backlog, on),
        forall|n: int| 0 <= n < detects(a, act).len() ==> on(#[trigger] detects(a, act)[n].r.path),
    ensures
        batches_on(b.v.backlog, on),
{
    let (x, y) = (a.v.backlog, b.v.backlog);
    if y.len() > x.len() {
        assert forall|i: int, j: int| 0 <= i < y.len() && 0 <= j < y[i].records.len() implies on(#[trigger] y[i].records[j].path) by {
            if i < x.len() {
                assert(y[i] == x[i]);
            } else {
                assert(detects(a, act)[j].r == y[i].records[j]);
            }
        }
    } else if act is Pump && a.v.teardown == 0 && x.len() > 0 {
        assert forall|i: int, j: int| 0 <= i < y.len() && 0 <= j < y[i].records.len() implies on(#[trigger] y[i].records[j].path) by {
            if y.len() < x.len() {
                assert(y[i] == x[i + 1]);
                assert(x[i + 1].records[j] == y[i].records[j]);
            } else {
                assert(y[i].records == x[i].records);
                assert(x[i].records[j] == y[i].records[j]);
            }
        }
    } else {
        assert(y =~= x);
    }
}

/// The paths of recovery's state change by `Path` alone.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_dom(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        a.v.space_gen.len() == 3,
    ensures
        b.v.space_gen.len() == 3,
        act is Path ==> b.v.rtt.dom() == a.v.rtt.dom().insert(act->Path_q) && b.v.cc.dom() == a.v.cc.dom().insert(act->Path_q),
        !(act is Path) && a.v.rtt.dom() == a.v.cc.dom() ==> b.v.rtt.dom() == a.v.rtt.dom() && b.v.cc.dom() == a.v.cc.dom(),
        !(act is Discard && act->Discard_k is OneRtt) ==> b.v.space_gen[2] == a.v.space_gen[2],
{
    match act {
        LdAct::Path { q } => {
            assert(b.v.rtt.dom() =~= a.v.rtt.dom().insert(q));
            assert(b.v.cc.dom() =~= a.v.cc.dom().insert(q));
        },
        LdAct::Sent { .. } => { assert(a.v.rtt.dom() == a.v.cc.dom() ==> b.v.cc.dom() =~= a.v.cc.dom()); },
        LdAct::Limited { .. } => { assert(a.v.rtt.dom() == a.v.cc.dom() ==> b.v.cc.dom() =~= a.v.cc.dom()); },
        LdAct::Pump { .. } => {
            if a.v.teardown == 0 && a.v.backlog.len() > 0 {
                let b = a.v.backlog[0];
                assert(a.v.cc.contains_key(b.records[b.next as int].path));
            }
            assert(a.v.rtt.dom() == a.v.cc.dom() ==> b.v.cc.dom() =~= a.v.cc.dom()); },
        LdAct::Pto { .. } => { assert(a.v.rtt.dom() == a.v.cc.dom() ==> b.v.cc.dom() =~= a.v.cc.dom()); },
        _ => {
            if a.v.rtt.dom() == a.v.cc.dom() {
                assert(b.v.rtt.dom() =~= a.v.rtt.dom());
                assert(b.v.cc.dom() =~= a.v.cc.dom());
            }
        },
    }
}

/// The estimators and controllers are of the same slots all along.
proof fn lemma_doms(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        r.at(i).v.rtt.dom() == r.at(i).v.cc.dom(),
        r.at(i).v.space_gen.len() == 3,
    decreases i,
{
    if i == 0 {
        assert(r.at(0).v.rtt.dom() =~= r.at(0).v.cc.dom());
    } else {
        lemma_doms(r, i - 1);
        crate::api_spec::ld_thm::lemma_at(r, i - 1);
        super::ld_fate::lemma_fit(r, i - 1);
        lemma_moved_dom(r.at(i - 1), r.steps[i - 1].act, r.at(i));
    }
}

/// No step takes a slot's controller away.
pub proof fn lemma_slot_kept(r: LdRun, i: int, j: int, s: PathId)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        r.at(i).v.cc.contains_key(s),
    ensures
        r.at(j).v.cc.contains_key(s),
    decreases j - i,
{
    if i < j {
        lemma_slot_kept(r, i, j - 1, s);
        lemma_doms(r, j - 1);
        crate::api_spec::ld_thm::lemma_at(r, j - 1);
        super::ld_fate::lemma_fit(r, j - 1);
        lemma_moved_dom(r.at(j - 1), r.steps[j - 1].act, r.at(j));
        assert(r.at(j - 1).v.cc.dom().contains(s));
        assert(r.at(j).v.cc.dom().contains(s));
    }
}

/// Steps that leave recovery with no slot's controller it had not: none of them starts a path (a start is of a slot without).
pub proof fn lemma_no_start(o: LdRun, n: LdRun)
    requires
        ld_ok(n),
        n.grew(o),
        forall|s: PathId| #[trigger] n.now_state().v.cc.contains_key(s) ==> o.now_state().v.cc.contains_key(s),
    ensures
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Path),
{
    reveal(LdRun::grew);
    let l = o.steps.len() as int;
    assert(n.at(l) == o.now_state()) by {
        if l > 0 {
            assert(n.steps.take(l)[l - 1] == o.steps[l - 1]);
        }
    }
    assert forall|i: int| l <= i < n.steps.len() implies !((#[trigger] n.steps[i]).act is Path) by {
        if n.steps[i].act is Path {
            let q = n.steps[i].act->Path_q;
            crate::api_spec::ld_thm::lemma_at(n, i);
            lemma_doms(n, i);
            super::ld_fate::lemma_fit(n, i);
            lemma_moved_dom(n.at(i), n.steps[i].act, n.at(i + 1));
            assert(!n.at(i).v.cc.contains_key(q));
            assert(n.at(i + 1).v.cc.dom().contains(q));
            lemma_slot_kept(n, i + 1, n.steps.len() as int, q);
            assert(n.at(n.steps.len() as int) == n.now_state()) by {
                assert(n.steps.len() > 0);
            }
            assert(n.now_state().v.cc.contains_key(q));
            lemma_slot_kept(n, l, i, q);
        }
    }
}

pub proof fn lemma_idle_grew(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
    ensures
        n.grew(o),
{
    reveal(ld_idle);
    reveal(LdRun::grew);
    assert(n.steps.subrange(0, o.steps.len() as int) =~= n.steps.take(o.steps.len() as int));
}

/// A frame's steps come after those before it.
pub proof fn lemma_frame_grew(o: LdRun, n: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: AckTp)
    requires
        ld_frame(o, n, x, now, tp),
    ensures
        n.grew(o),
{
    lemma_grew_refl(o);
    match x.1 {
        SpecFrame::Ack(a) => {
            reveal(ld_ack);
            reveal(ld_by);
            let t = clamped(now, o.now_state().clock);
            let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k: x.0, a, now: t, q, mad: tp.mad })
                && did_one(o, m, LdAct::Named { k: x.0, largest: a.largest });
            lemma_heard_one_grew(o, m, LdAct::Named { k: x.0, largest: a.largest });
            lemma_grew_trans(o, m, n);
        },
        SpecFrame::PathResponse(_) => if n != o {
            let q = choose|q: u64| #[trigger] did_one(o, n, LdAct::Reset { q });
            lemma_heard_one_grew(o, n, LdAct::Reset { q });
        },
        _ => {},
    }
}

pub proof fn lemma_frames_grew(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
    ensures
        n.grew(o),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_idle_grew(o, n);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_grew(o, a, xs.drop_last(), now, tp);
        lemma_frame_grew(a, b, xs.last(), now, tp);
        lemma_idle_grew(b, n);
        lemma_grew_trans(o, a, b);
        lemma_grew_trans(o, b, n);
    }
}

/// What holds of a history's steps holds of those before a point of it, and the state there is one it went through.
pub proof fn lemma_before(o: LdRun, m: LdRun, n: LdRun)
    requires
        m.grew(o),
        n.grew(m),
    ensures
        o.steps.len() <= m.steps.len() <= n.steps.len(),
        n.at(m.steps.len() as int) == m.now_state(),
        ld_ok(n) ==> ld_ok(m),
        one_path(o, n) ==> one_path(o, m) && one_path(m, n),
{
    reveal(LdRun::grew);
    let l = m.steps.len() as int;
    assert(n.steps.subrange(0, l) == m.steps);
    assert(o.steps.len() <= l <= n.steps.len());
    assert forall|i: int| 0 <= i < l implies m.steps[i] == #[trigger] n.steps[i] by {
        assert(n.steps.subrange(0, l)[i] == n.steps[i]);
    }
    if one_path(o, n) {
        assert forall|i: int| o.steps.len() <= i < l implies !((#[trigger] m.steps[i]).act is Path) && !(m.steps[i].act is Reset) by {
            assert(m.steps[i] == n.steps[i]);
        }
    }
    if ld_ok(n) {
        reveal(ld_ok);
        assert forall|i: int| 0 <= i < l implies ready(m.steps.take(i), (#[trigger] m.steps[i]).act) && ld_step(m.at(i), m.steps[i].act, m.steps[i].to)
            && ld_fit(m.steps[i].to) by {
            assert(m.steps[i] == n.steps[i]);
            assert(m.at(i) == n.at(i));
            assert(m.steps.take(i) =~= n.steps.take(i));
        }
    }
}

/// Its Largest Acknowledged in flight is newly acknowledged by the frame.
pub proof fn lemma_due_new(s: LdState, k: PacketKind, a: SpecAck)
    requires
        sample_due(s, k, a),
    ensures
        acks_new(s, k, a),
{
    let x = choose|x: int| 0 <= x < s.fl[sp(k)].len() && (#[trigger] s.fl[sp(k)][x]).pn == a.largest
        && s.fl[sp(k)][x].epoch == s.v.cc[s.fl[sp(k)][x].path].epoch;
    assert(ack_range(a, -1).0 <= a.largest <= ack_range(a, -1).1);
    assert(ack_contains(a, s.fl[sp(k)][x].pn));
}

} // verus!
