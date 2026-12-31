//! Persistent congestion over a whole history (RFC 9002 §7.6.2): when the controller declares it (`declares`), two packets that one step
//! declared lost were ack-eliciting, sent after the first RTT sample and more than the duration apart, and no packet of any space sent
//! from the one to the other had been acknowledged (`theorem_persistent`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_fence::*;
use super::ld_floor::*;
use super::ld_due::lemma_times_rise;
use super::ld_last::lemma_sized;
use super::ld_gone::given_up;
use super::ld_fate::lemma_fit;
use super::ld_rtt::declares;
use super::ld_run::*;
use super::ld_thm::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::*;
use crate::datagram::PathId;
use crate::payload::PacketKind;

verus! {

/// Step `v` declared packet `x` in flight in space `k` lost, or gave it up.
pub open spec fn loses_at(r: LdRun, v: int, k: PacketKind, x: int) -> bool {
    detected_at(r, v, k, x) && !(r.steps[v].act is Acked)
}

/// The batch `b` is of the packets of `k` that step `u` declared lost.
pub open spec fn batch_of(r: LdRun, b: SpecRecBatch, u: int, k: PacketKind) -> bool {
    &&& 0 <= u < r.steps.len()
    &&& sp(k) == b.space
    &&& lot_lo(r.steps[u].act) + b.records.len() <= r.at(u).fl[sp(k)].len()
    &&& b.est == r.at(u).v.rtt
    // a loss pass's prefix, or the lot after the oldest that an eviction took
    &&& b.records == r.at(u).fl[sp(k)].subrange(lot_lo(r.steps[u].act), lot_lo(r.steps[u].act) + b.records.len())
    &&& forall|x: int| lot_lo(r.steps[u].act) <= x < lot_lo(r.steps[u].act) + b.records.len() ==> #[trigger] loses_at(r, u, k, x)
}

/// Where a lost batch that waits came from.
pub proof fn lemma_batch_lost(r: LdRun, n: int, m: int) -> (z: (int, PacketKind))
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
        0 <= m < r.at(n).v.backlog.len(),
        r.at(n).v.backlog[m].lost,
    ensures
        z.0 < n,
        batch_of(r, r.at(n).v.backlog[m], z.0, z.1),
        pushed(r.at(z.0), r.steps[z.0].act, r.at(n).v.backlog[m]),
    decreases n,
{
    if n == 0 {
        assert(false);
        arbitrary()
    } else {
        let i = n - 1;
        let (a, act, b) = (r.at(i), r.steps[i].act, r.at(n));
        let c = b.v.backlog[m];
        lemma_at(r, i);
        lemma_shaped(r, i);
        lemma_queue_from(a, act, b);
        if exists|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c) {
            let j = choose|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c);
            let z = lemma_batch_lost(r, i, j);
            z
        } else {
            assert(pushed(a, act, c));
            match act {
                LdAct::Lost { k, n: w, .. } => {
                    assert(c.records.len() == w);
                    (i, k)
                },
                LdAct::Evicted { k, .. } => (i, k),
                _ => arbitrary(),
            }
        }
    }
}

/// No packet of `k` acknowledged is one that a step lost.
pub(crate) proof fn lemma_not_both(r: LdRun, n: int, k: PacketKind, u: int, y: int)
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
        0 <= u < n,
        loses_at(r, u, k, y),
    ensures
        !acked(r, n, k).contains(r.at(u).fl[sp(k)][y].pn),
{
    let pn = r.at(u).fl[sp(k)][y].pn;
    if acked(r, n, k).contains(pn) {
        let (v, x) = choose|v: int, x: int| 0 <= v < n && #[trigger] acks_at(r, v, k, x) && r.at(v).fl[sp(k)][x].pn == pn;
        if v < u {
            theorem_detected_once(r, v, u, k, x, y);
        } else if u < v {
            theorem_detected_once(r, u, v, k, y, x);
        }
    }
}

/// Two packets of the batch that step `u` lost, `y` and `z` of those in flight in `k`: persistent congestion on path `q`, as judged by step `v`
/// with the first sample of `rt` and the duration `dur`.
pub open spec fn persists(r: LdRun, v: int, q: PathId, rt: SpecPathRtt, dur: u64, u: int, k: PacketKind, y: int, z: int) -> bool {
    let (a, b) = (r.at(u).fl[sp(k)][y], r.at(u).fl[sp(k)][z]);
    &&& 0 <= u < v && y < z
    &&& loses_at(r, u, k, y) && loses_at(r, u, k, z)
    &&& a.path == q && a.ack_eliciting && !a.path_datagram
    &&& b.path == q && b.ack_eliciting && !b.path_datagram
    &&& rt.first_sample_time matches Some(f) && f < a.time
    &&& b.time - a.time > dur
    &&& forall|p: u64| a.pn <= p <= b.pn ==> !#[trigger] acked(r, v, k).contains(p)
    &&& forall|j: PacketKind, w: int, x: int| 0 <= w < v && #[trigger] acks_at(r, w, j, x) && j != k ==> r.at(w).fl[sp(j)][x].time < a.time
}

/// `acked_sent` of `k` is past the send time of every packet of `k` acknowledged: each was in a batch pushed, and it only rises.
proof fn lemma_sent_stamped(r: LdRun, n: int, k: PacketKind, w: int, x: int)
    requires
        ld_ok(r),
        0 <= w < n <= r.steps.len(),
        acks_at(r, w, k, x),
    ensures
        r.at(n).v.acked_sent.len() == 3,
        r.at(w).fl[sp(k)][x].time <= r.at(n).v.acked_sent[sp(k)],
    decreases n,
{
    let i = n - 1;
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(n));
    lemma_at(r, i);
    lemma_sized(r, i);
    assert(a.v.acked_sent.len() == 3) by {
        reveal(ld_ok);
        reveal(ld_fit);
        reveal(rec_inv);
        if i > 0 {
            assert(ld_fit(r.steps[i - 1].to));
        }
    }
    if act is Pump {
        super::ld_fence::lemma_pump_from(a.v, b.v, act->Pump_mad, act->Pump_now);
    }
    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    assert(b.v.acked_sent.len() == 3 && b.v.acked_sent[sp(k)] >= a.v.acked_sent[sp(k)]);
    if w < i {
        lemma_sent_stamped(r, i, k, w, x);
    } else {
        let (from, to) = (act->Acked_i, act->Acked_j);
        let recs = a.fl[sp(k)].subrange(from, to);
        assert(recs.len() > 0 && recs.last() == a.fl[sp(k)][to - 1]);
        lemma_times_rise(r, i, k, x, to - 1);
    }
}

/// Which spaces an ACK frame came in tells which are given up: those before.
pub open spec fn ordered(s: LdState) -> bool {
    forall|k: PacketKind, j: PacketKind| sp(k) < sp(j) && (#[trigger] s.la[sp(j)]) is Some ==> #[trigger] given_up(s, k)
}

/// A batch lost was of a space then in use.
proof fn lemma_batch_gen(r: LdRun, n: int, m: int)
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
        0 <= m < r.at(n).v.backlog.len(),
        big(r.at(n).v.backlog[m]),
    ensures
        r.at(n).v.backlog[m].gen == 0,
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        let (a, act, b) = (r.at(i), r.steps[i].act, r.at(n));
        let c = b.v.backlog[m];
        lemma_at(r, i);
        lemma_shaped(r, i);
        lemma_queue_from(a, act, b);
        if exists|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c) {
            let j = choose|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c);
            lemma_batch_gen(r, i, j);
        } else {
            assert(pushed(a, act, c));
            assert(act is Lost || act is Evicted);
            let j = if act is Lost { act->Lost_k } else { act->Evicted_k };
            assert(a.fl[sp(j)].len() > 0);
            super::ld_late::lemma_flight_live(r, i, j);
        }
    }
}

pub proof fn theorem_persistent(r: LdRun, v: int, q: PathId, w: SpecRecovery) -> (o: (int, PacketKind, int, int))
    requires
        ld_ok(r),
        0 <= v < r.steps.len(),
        declares(r.at(v), r.steps[v].act, w, q),
        floored(r, v),
        forall|j: PacketKind| #[trigger] stamped(r, v, j),
        ordered(r.at(v)),
    ensures
        persists(r, v, q, w.rtt[q], est_dur(r.at(o.0).v.rtt, q, r.at(v).v.backlog[0].mad), o.0, o.1, o.2, o.3),
        // ... and it keeps the max_ack_delay of the step that declared it
        pushed(r.at(o.0), r.steps[o.0].act, r.at(v).v.backlog[0]),
        // the two are of the batch whose packet the step takes, and for a discardable space, or another path than the first, the later is that packet
        r.at(v).v.backlog[0].space < 2 || q != 0 ==> o.3 == lot_lo(r.steps[o.0].act) + r.at(v).v.backlog[0].next,
        r.at(v).v.backlog[0].space == sp(o.1),
        lot_lo(r.steps[o.0].act) <= o.2,
        o.3 < lot_lo(r.steps[o.0].act) + r.at(v).v.backlog[0].records.len(),
        r.at(v).v.backlog[0].records[o.2 - lot_lo(r.steps[o.0].act)] == r.at(o.0).fl[sp(o.1)][o.2],
        r.at(v).v.backlog[0].records[o.3 - lot_lo(r.steps[o.0].act)] == r.at(o.0).fl[sp(o.1)][o.3],
        // and of the path's current epoch (RFC 9000 §9.4)
        r.at(v).v.backlog[0].records[o.2 - lot_lo(r.steps[o.0].act)].epoch == w.cc[q].epoch,
        r.at(v).v.backlog[0].records[o.3 - lot_lo(r.steps[o.0].act)].epoch == w.cc[q].epoch,
{
    let s = r.at(v);
    let b = s.v.backlog[0];
    let mad = b.mad;
    let (rt, dur) = (pc_rtt(w.rtt[q], b.floor), est_dur(b.est, q, mad));
    let c = w.cc[q];
    let up = pc_upto(b);
    lemma_fit(r, v);
    assert(b.next < b.records.len()) by {
        reveal(rec_inv);
    }
    let (y, z) = choose|y: int, z: int|
        0 <= y < z < up.len() && pc_eligible(#[trigger] up[y], q, c, rt) && pc_eligible(#[trigger] up[z], q, c, rt)
            && up[z].time - up[y].time > dur && forall|l: int| y < l <= z ==> !(#[trigger] up[l]).acked_before;
    assert(up[y] == b.records[y] && up[z] == b.records[z]);
    if (b.space < 2 || q != 0) && z < b.next {
        let before = pc_before(b, q);
        assert(before[y] == up[y] && before[z] == up[z]);
        assert forall|l: int| y < l <= z implies !(#[trigger] before[l]).acked_before by {
            assert(before[l] == up[l]);
        }
        assert(pc_declared(before, q, c, rt, dur));
    }
    assert forall|l: int| y < l <= z implies !(#[trigger] b.records[l]).acked_before by {
        assert(up[l] == b.records[l]);
    }
    assert(big(b));
    let (u, k) = lemma_batch_lost(r, v, 0);
    lemma_batch_gen(r, v, 0);
    let fl = r.at(u).fl[sp(k)];
    let lo = lot_lo(r.steps[u].act);
    assert(b.records[y] == fl[lo + y] && b.records[z] == fl[lo + z]);
    assert(loses_at(r, u, k, lo + y) && loses_at(r, u, k, lo + z));
    let ac = acked(r, v, k);
    theorem_fenced(r, v, k);
    assert(fenced(b.records, ac)) by {
        reveal(all_fenced);
        assert(batch_fenced(s.v.backlog[0], k, s.fl[sp(k)], ac));
    }
    assert forall|p: u64| fl[lo + y].pn <= p <= fl[lo + z].pn implies !#[trigger] ac.contains(p) by {
        assert forall|x: int| y <= x <= z && ac.contains(p) implies (#[trigger] b.records[x]).pn != p by {
            assert(b.records[x] == fl[lo + x]);
            assert(loses_at(r, u, k, lo + x));
            lemma_not_both(r, v, k, u, lo + x);
        }
        if ac.contains(p) {
            assert(b.records[y].pn != p && b.records[z].pn != p);
            lemma_no_ack_between(b.records, ac, y, z, p);
        }
    }
    assert(floor_ok(r, v, b)) by {
        reveal(floored);
        assert(big(s.v.backlog[0]));
    }
    // a space in use has no later one's ACK frame; a discarded space's batch is judged only while no packet acknowledged in another space left after its floor
    let live = b.gen == s.v.space_gen[b.space as int];
    if live {
        assert(!later(s, b.space)) by {
            if later(s, b.space) {
                let j = choose|j: PacketKind| sp(j) > b.space && (#[trigger] s.la[sp(j)]) is Some;
                assert(given_up(s, k));
            }
        }
    }
    assert forall|j: PacketKind, g: int, x: int| 0 <= g < v && #[trigger] acks_at(r, g, j, x) && j != k implies r.at(g).fl[sp(j)][x].time < fl[lo + y].time by {
        assert(sp(j) != b.space);
        assert(b.records[y].time > b.floor);
        if live {
            reveal(floor_ok);
        } else {
            assert(sent_floor(s.v, k) <= b.floor);
            lemma_sent_stamped(r, v, j, g, x);
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
    }
    (u, k, lo + y, lo + z)
}

} // verus!
