//! Persistent congestion is declared where it is due (RFC 9002 §7.6.2), the converse of `ld_persist::theorem_persistent`: a packet lost says
//! `acked_before` only if an ACK frame named a number between the packet lost before it and it (`theorem_flagged`), so when the controller takes
//! the last packet of a lost batch, two packets of it far enough apart with no record so flagged between are found (`theorem_judged`).
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::pc_due;

use super::ld_fence::*;
use super::ld_fate::lemma_fit;
use super::ld_rtt::declares;
use super::ld_run::*;
use super::ld_thm::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::*;
use crate::datagram::PathId;
use crate::payload::PacketKind;

verus! {

/// Step `v` read a range of an ACK frame of `k` that has the number `p`.
pub open spec fn names_at(r: LdRun, v: int, k: PacketKind, p: u64) -> bool {
    0 <= v < r.steps.len() && (r.steps[v].act matches LdAct::Acked { k: j, lo, hi, .. } && j == k && lo <= p <= hi)
}

/// The numbers of `k` that the ACK frames of the first `n` steps named.
pub open spec fn told_nums(r: LdRun, n: int, k: PacketKind) -> ISet<u64> {
    ISet::new(|p: u64| exists|v: int| 0 <= v < n && #[trigger] names_at(r, v, k, p))
}

pub open spec fn between(nm: ISet<u64>, a: u64, b: int) -> bool {
    exists|p: u64| #[trigger] nm.contains(p) && a < p < b
}

/// A packet of `s` that says it follows one acknowledged does.
#[verifier::opaque]
pub open spec fn flagged(s: Seq<SpecRecord>, nm: ISet<u64>) -> bool {
    forall|x: int| 1 <= x < s.len() && (#[trigger] s[x]).acked_before ==> between(nm, s[x - 1].pn, s[x].pn as int)
}

/// So will the next one sent, which goes out under a number of `next` at least.
pub open spec fn marked(s: Seq<SpecRecord>, nm: ISet<u64>, mark: bool, next: int) -> bool {
    mark && s.len() > 0 ==> between(nm, s.last().pn, next)
}

/// The least number the next packet of `k` may have.
pub open spec fn next_num(r: LdRun, n: int, k: PacketKind) -> int {
    r.at(n).next[sp(k)] - if numbered(r.steps.take(n), k) { 1int } else { 0 }
}

pub open spec fn all_flagged(r: LdRun, n: int, k: PacketKind) -> bool {
    let (s, nm) = (r.at(n), told_nums(r, n, k));
    &&& flagged(s.fl[sp(k)], nm)
    &&& marked(s.fl[sp(k)], nm, s.mark[sp(k)], next_num(r, n, k))
    &&& forall|i: int| 0 <= i < s.v.backlog.len() && s.v.backlog[i].lost && s.v.backlog[i].space == sp(k) ==> flagged((#[trigger] s.v.backlog[i]).records, nm)
}

pub proof fn lemma_told_more(r: LdRun, n: int, k: PacketKind)
    requires
        0 <= n < r.steps.len(),
    ensures
        forall|p: u64| #[trigger] told_nums(r, n, k).contains(p) ==> told_nums(r, n + 1, k).contains(p),
        forall|p: u64| #[trigger] names_at(r, n, k, p) ==> told_nums(r, n + 1, k).contains(p),
{
    assert forall|p: u64| #[trigger] told_nums(r, n, k).contains(p) implies told_nums(r, n + 1, k).contains(p) by {
        let v = choose|v: int| 0 <= v < n && #[trigger] names_at(r, v, k, p);
        assert(names_at(r, v, k, p));
    }
}

proof fn lemma_between_more(nm: ISet<u64>, nn: ISet<u64>, a: u64, b: int, c: u64, d: int)
    requires
        between(nm, a, b),
        c <= a,
        b <= d,
        forall|p: u64| #[trigger] nm.contains(p) ==> nn.contains(p),
    ensures
        between(nn, c, d),
{
    let p = choose|p: u64| #[trigger] nm.contains(p) && a < p < b;
    assert(nn.contains(p));
}

proof fn lemma_flagged_more(s: Seq<SpecRecord>, nm: ISet<u64>, nn: ISet<u64>, i: int, j: int)
    requires
        flagged(s, nm),
        0 <= i <= j <= s.len(),
        forall|p: u64| #[trigger] nm.contains(p) ==> nn.contains(p),
    ensures
        flagged(s.subrange(i, j), nn),
{
    reveal(flagged);
    let f = s.subrange(i, j);
    assert forall|x: int| 1 <= x < f.len() && (#[trigger] f[x]).acked_before implies between(nn, f[x - 1].pn, f[x].pn as int) by {
        assert(f[x] == s[i + x] && f[x - 1] == s[i + x - 1]);
        lemma_between_more(nm, nn, s[i + x - 1].pn, s[i + x].pn as int, f[x - 1].pn, f[x].pn as int);
    }
}

/// The range `[lo, hi]` of an ACK frame takes `[i, j)` out of the packets in flight.
#[verifier::spinoff_prover]
proof fn lemma_flag_hole(g: Seq<SpecRecord>, nm: ISet<u64>, nn: ISet<u64>, mark: bool, lo: u64, hi: u64, i: int, j: int, next: int)
    requires
        flagged(g, nm),
        marked(g, nm, mark, next),
        in_order(g),
        in_range(g, lo, hi, i, j),
        lo <= hi < next,
        forall|p: u64| #[trigger] nm.contains(p) ==> nn.contains(p),
        forall|p: u64| lo <= p <= hi ==> #[trigger] nn.contains(p),
    ensures
        ({
            let f = g.subrange(0, i) + first_after_acked(g.subrange(j, g.len() as int));
            flagged(f, nn) && marked(f, nn, mark || j == g.len(), next)
        }),
{
    let t = g.subrange(j, g.len() as int);
    let f = g.subrange(0, i) + first_after_acked(t);
    reveal(flagged);
    assert(nn.contains(lo));
    assert forall|x: int| 1 <= x < f.len() && (#[trigger] f[x]).acked_before implies between(nn, f[x - 1].pn, f[x].pn as int) by {
        if x < i {
            assert(f[x] == g[x] && f[x - 1] == g[x - 1]);
            lemma_between_more(nm, nn, g[x - 1].pn, g[x].pn as int, f[x - 1].pn, f[x].pn as int);
        } else if x == i {
            assert(f[x - 1] == g[i - 1]);
            assert(f[x].pn == g[j].pn);
            assert(g[i - 1].pn < lo && hi < g[j].pn);
        } else {
            let y = x - i + j;
            assert(f[x] == t[x - i] && t[x - i] == g[y]);
            assert(f[x - 1].pn == t[x - i - 1].pn && t[x - i - 1] == g[y - 1]);
            lemma_between_more(nm, nn, g[y - 1].pn, g[y].pn as int, f[x - 1].pn, f[x].pn as int);
        }
    }
    if f.len() > 0 && (mark || j == g.len()) {
        if j == g.len() {
            assert(f.last() == g[i - 1]);
            assert(g[i - 1].pn < lo);
        } else {
            assert(f.last().pn == g.last().pn);
            lemma_between_more(nm, nn, g.last().pn, next, f.last().pn, next);
        }
    }
}

/// An eviction takes the `n` packets after the oldest: an `acked_before` among them passes to the one after, and what made it true
/// still lies between that one and the oldest.
#[verifier::spinoff_prover]
proof fn lemma_flag_evict(g: Seq<SpecRecord>, nm: ISet<u64>, nn: ISet<u64>, mark: bool, n: int, next: int)
    requires
        flagged(g, nm),
        marked(g, nm, mark, next),
        in_order(g),
        0 <= n,
        g.len() >= n + 2,
        forall|p: u64| #[trigger] nm.contains(p) ==> nn.contains(p),
    ensures
        flagged(evict_recs(g, n), nn),
        marked(evict_recs(g, n), nn, mark, next),
{
    let f = evict_recs(g, n);
    lemma_evict_recs(g, n);
    reveal(flagged);
    assert forall|x: int| 1 <= x < f.len() && (#[trigger] f[x]).acked_before implies between(nn, f[x - 1].pn, f[x].pn as int) by {
        if x >= 2 {
            assert(f[x].pn == g[x + n].pn && f[x - 1].pn == g[x - 1 + n].pn);
            assert(f[x].acked_before == g[x + n].acked_before) by {
                reveal(evict_recs);
                assert(g.skip(1 + n)[x - 1] == g[x + n]);
            }
            lemma_between_more(nm, nn, g[x + n - 1].pn, g[x + n].pn as int, f[x - 1].pn, f[x].pn as int);
        } else {
            assert(f[1].pn == g[1 + n].pn && f[0].pn == g[0].pn);
            if lot_marked(g, n) {
                let y = choose|y: int| 1 <= y < 1 + n && (#[trigger] g[y]).acked_before;
                assert(g[0].pn <= g[y - 1].pn);
                lemma_between_more(nm, nn, g[y - 1].pn, g[y].pn as int, f[0].pn, f[1].pn as int);
            } else {
                assert(g[1 + n].acked_before) by {
                    reveal(evict_recs);
                    assert(g.skip(1 + n)[0] == g[1 + n]);
                }
                assert(g[0].pn <= g[n].pn);
                lemma_between_more(nm, nn, g[n].pn, g[1 + n].pn as int, f[0].pn, f[1].pn as int);
            }
        }
    }
    if mark && f.len() > 0 {
        assert(f.last().pn == g.last().pn);
        lemma_between_more(nm, nn, g.last().pn, next, f.last().pn, next);
    }
}

/// An ACK frame's number is of a packet that left before it came.
proof fn lemma_named_past(r: LdRun, n: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
    ensures
        r.at(n).la[sp(k)] matches Some(l) ==> l < next_num(r, n, k),
    decreases n,
{
    hide(rec_step_sent);
    hide(rec_step_push);
    hide(rec_step_discard);
    hide(rec_act);
    lemma_shaped(r, n);
    if n > 0 {
        let i = n - 1;
        lemma_named_past(r, i, k);
        lemma_at(r, i);
        lemma_shaped(r, i);
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        assert(r.at(n) == r.steps[i].to);
        assert(numbered(r.steps.take(n), k) == numbered_by(r.steps[i].act, k, numbered(r.steps.take(i), k)));
    } else {
        reveal(numbered);
    }
}

/// How a step moves `next_num`.
proof fn lemma_num_step(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        next_num(r, i, k) <= next_num(r, i + 1, k),
        r.steps[i].act is Sent && r.steps[i].act->Sent_k == k ==> r.steps[i].act->Sent_r.pn == next_num(r, i, k),
{
    hide(rec_step_sent);
    hide(rec_step_push);
    hide(rec_step_discard);
    hide(rec_act);
    lemma_shaped(r, i);
    lemma_at(r, i);
    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    assert(numbered(r.steps.take(i + 1), k) == numbered_by(r.steps[i].act, k, numbered(r.steps.take(i), k)));
}

/// `theorem_flagged`'s step: the packets in flight.
#[verifier::spinoff_prover]
proof fn lemma_flags_grow(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        all_flagged(r, i, k),
        in_order(r.at(i).fl[sp(k)]),
        !(r.steps[i].act matches LdAct::Acked { k: j, .. } && j == k),
        !(r.steps[i].act is Sent && r.steps[i].act->Sent_k == k),
    ensures
        flagged(r.at(i + 1).fl[sp(k)], told_nums(r, i + 1, k)),
        marked(r.at(i + 1).fl[sp(k)], told_nums(r, i + 1, k), r.at(i + 1).mark[sp(k)], next_num(r, i + 1, k)),
{
    hide(rec_step_sent);
    hide(rec_step_push);
    hide(rec_step_discard);
    hide(rec_act);
    lemma_shaped(r, i);
    lemma_at(r, i);
    lemma_num_step(r, i, k);
    lemma_told_more(r, i, k);
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (g, f) = (a.fl[sp(k)], b.fl[sp(k)]);
    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    let d: int = match act {
        LdAct::Lost { k: j, n, .. } if j == k => n,
        LdAct::Discard { k: j } if j == k => g.len() as int,
        _ => 0,
    };
    assert(b.mark[sp(k)] == a.mark[sp(k)]);
    if act matches LdAct::Evicted { k: j, .. } && j == k {
        assert(f == evict_recs(g, evict_n(a, k)));
        lemma_flag_evict(g, told_nums(r, i, k), told_nums(r, i + 1, k), a.mark[sp(k)], evict_n(a, k), next_num(r, i, k));
        if b.mark[sp(k)] && f.len() > 0 {
            lemma_between_more(told_nums(r, i + 1, k), told_nums(r, i + 1, k), f.last().pn, next_num(r, i, k), f.last().pn, next_num(r, i + 1, k));
        }
    } else {
        assert(f =~= g.subrange(d, g.len() as int));
        lemma_flagged_more(g, told_nums(r, i, k), told_nums(r, i + 1, k), d, g.len() as int);
        if b.mark[sp(k)] && f.len() > 0 {
            assert(f.last() == g.last());
            lemma_between_more(told_nums(r, i, k), told_nums(r, i + 1, k), g.last().pn, next_num(r, i, k), f.last().pn, next_num(r, i + 1, k));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_flag_sent(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        all_flagged(r, i, k),
        r.steps[i].act is Sent && r.steps[i].act->Sent_k == k,
    ensures
        flagged(r.at(i + 1).fl[sp(k)], told_nums(r, i + 1, k)),
        marked(r.at(i + 1).fl[sp(k)], told_nums(r, i + 1, k), r.at(i + 1).mark[sp(k)], next_num(r, i + 1, k)),
{
    hide(rec_step_sent);
    hide(may_send);
    lemma_shaped(r, i);
    lemma_at(r, i);
    lemma_num_step(r, i, k);
    lemma_told_more(r, i, k);
    let (g, f, p) = (r.at(i).fl[sp(k)], r.at(i + 1).fl[sp(k)], r.steps[i].act->Sent_r);
    let (nm, nn) = (told_nums(r, i, k), told_nums(r, i + 1, k));
    assert(f == g.push(p));
    assert(p.acked_before == r.at(i).mark[sp(k)]);
    lemma_flagged_more(g, nm, nn, 0, g.len() as int);
    assert(g.subrange(0, g.len() as int) =~= g);
    reveal(flagged);
    assert forall|x: int| 1 <= x < f.len() && (#[trigger] f[x]).acked_before implies between(nn, f[x - 1].pn, f[x].pn as int) by {
        assert(f[x - 1] == g[x - 1]);
        if x < g.len() {
            assert(f[x] == g[x]);
        } else {
            lemma_between_more(nm, nn, g.last().pn, next_num(r, i, k), f[x - 1].pn, f[x].pn as int);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_flag_acked(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        all_flagged(r, i, k),
        in_order(r.at(i).fl[sp(k)]),
        r.steps[i].act matches LdAct::Acked { k: j, .. } && j == k,
    ensures
        flagged(r.at(i + 1).fl[sp(k)], told_nums(r, i + 1, k)),
        marked(r.at(i + 1).fl[sp(k)], told_nums(r, i + 1, k), r.at(i + 1).mark[sp(k)], next_num(r, i + 1, k)),
{
    hide(rec_step_push);
    lemma_shaped(r, i);
    lemma_at(r, i);
    lemma_num_step(r, i, k);
    lemma_told_more(r, i, k);
    lemma_named_past(r, i, k);
    let act = r.steps[i].act;
    if let LdAct::Acked { lo, hi, i: u, j: v, .. } = act {
        let g = r.at(i).fl[sp(k)];
        assert forall|p: u64| lo <= p <= hi implies #[trigger] told_nums(r, i + 1, k).contains(p) by {
            assert(names_at(r, i, k, p));
        }
        let next = next_num(r, i, k);
        lemma_flag_hole(g, told_nums(r, i, k), told_nums(r, i + 1, k), r.at(i).mark[sp(k)], lo, hi, u, v, next);
        let f = r.at(i + 1).fl[sp(k)];
        if r.at(i + 1).mark[sp(k)] && f.len() > 0 {
            lemma_between_more(told_nums(r, i + 1, k), told_nums(r, i + 1, k), f.last().pn, next, f.last().pn, next_num(r, i + 1, k));
        }
    }
}

/// A packet in flight or lost says it follows one acknowledged only if an ACK frame named a number between the one before it and it.
pub proof fn theorem_flagged(r: LdRun, n: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
    ensures
        all_flagged(r, n, k),
    decreases n,
{
    if n == 0 {
        reveal(flagged);
    } else {
        let i = n - 1;
        theorem_flagged(r, i, k);
        lemma_at(r, i);
        lemma_shaped(r, i);
        lemma_flight(r, i, k);
        let (a, act, b) = (r.at(i), r.steps[i].act, r.at(n));
        if act matches LdAct::Acked { k: j, .. } && j == k {
            lemma_flag_acked(r, i, k);
        } else if act is Sent && act->Sent_k == k {
            lemma_flag_sent(r, i, k);
        } else {
            lemma_flags_grow(r, i, k);
        }
        lemma_told_more(r, i, k);
        lemma_queue_from(a, act, b);
        let (nm, nn) = (told_nums(r, i, k), told_nums(r, n, k));
        assert forall|m: int| 0 <= m < b.v.backlog.len() && b.v.backlog[m].lost && b.v.backlog[m].space == sp(k) implies flagged(
            (#[trigger] b.v.backlog[m]).records,
            nn,
        ) by {
            let c = b.v.backlog[m];
            let z = c.records.len() as int;
            if exists|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c) {
                let j = choose|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c);
                lemma_flagged_more(a.v.backlog[j].records, nm, nn, 0, z);
                assert(c.records.subrange(0, z) =~= c.records);
            } else {
                assert(pushed(a, act, c));
                let g = a.fl[sp(k)];
                let lo = lot_lo(act);
                lemma_flagged_more(g, nm, nn, lo, lo + z);
                assert(c.records =~= g.subrange(lo, lo + z));
            }
        }
    }
}

/// Two packets of the lost batch `b` that show persistent congestion on path `q`, by the controller `c`, the first sample at `first` and
/// the duration `dur`, with no record between them that says it follows one acknowledged (`theorem_flagged`: none does unless a number
/// between them was named when it was flagged).
pub open spec fn shows(b: SpecRecBatch, q: PathId, c: SpecPathCc, first: Option<u64>, dur: u64, y: int, z: int) -> bool {
    let (s, t) = (b.records[y], b.records[z]);
    &&& 0 <= y < z < b.records.len()
    &&& s.path == q && s.ack_eliciting && !s.path_datagram && s.epoch == c.epoch
    &&& t.path == q && t.ack_eliciting && !t.path_datagram && t.epoch == c.epoch
    &&& first matches Some(f) && f < s.time
    &&& b.floor < s.time
    &&& t.time - s.time > dur
    &&& forall|l: int| y < l <= z ==> !(#[trigger] b.records[l]).acked_before
}

/// A take that judges (`pc_takes`: any of a space that can be discarded, the last of the 1-RTT space) declares the persistent congestion that
/// two packets taken show (`pc_due`), where those taken before it showed none. So a lot declares it once on a path, at the take of the
/// second packet of the first pair that shows it, and of the 1-RTT space at its last.
pub proof fn theorem_judged(r: LdRun, v: int, q: PathId, w: SpecRecovery, k: PacketKind, y: int, z: int)
    requires
        ld_ok(r),
        0 <= v < r.steps.len(),
        r.steps[v].act is Pump,
        r.at(v).v.teardown == 0,
        r.at(v).v.backlog.len() > 0,
        ({
            let b = r.at(v).v.backlog[0];
            &&& b.lost && b.space == sp(k) && pc_due(r.at(v).v, b) && pc_takes(b)
            &&& shows(b, q, w.cc[q], w.rtt[q].first_sample_time, est_dur(b.est, q, b.mad), y, z) && z <= b.next
            &&& !pc_declared(pc_before(b), q, w.cc[q], pc_rtt(w.rtt[q], b.floor), est_dur(b.est, q, b.mad))
        }),
    ensures
        declares(r.at(v), r.steps[v].act, w, q),
{
    let b = r.at(v).v.backlog[0];
    let rt = pc_rtt(w.rtt[q], b.floor);
    assert(b.records[y].time > rt.first_sample_time->0 && b.records[z].time > rt.first_sample_time->0);
    let up = pc_upto(b);
    lemma_fit(r, v);
    assert(b.next < b.records.len()) by {
        reveal(rec_inv);
    }
    assert(up[y] == b.records[y] && up[z] == b.records[z]);
    assert forall|l: int| y < l <= z implies !(#[trigger] up[l]).acked_before by {
        assert(up[l] == b.records[l]);
    }
    assert(pc_eligible(up[y], q, w.cc[q], rt) && pc_eligible(up[z], q, w.cc[q], rt));
}

} // verus!
