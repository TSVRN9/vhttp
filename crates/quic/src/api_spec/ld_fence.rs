//! Between two packets of one lost batch with no `acked_before` after the first, no packet number of their space was acknowledged
//! (RFC 9002 §7.6.2, D10): an acknowledged range marks the packet in flight that follows it, or the next one sent (`theorem_fenced`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_fold::lemma_queue_kept;
use super::ld_persist::{lemma_not_both, loses_at};
use super::ld_run::*;
use super::ld_thm::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::*;
use crate::payload::PacketKind;

verus! {

/// Step `v` acknowledged packet `x` in flight in space `k`.
pub open spec fn acks_at(r: LdRun, v: int, k: PacketKind, x: int) -> bool {
    detected_at(r, v, k, x) && r.steps[v].act is Acked
}

/// The numbers of the packets of `k` in flight that the first `n` steps acknowledged.
pub open spec fn acked(r: LdRun, n: int, k: PacketKind) -> ISet<u64> {
    ISet::new(|pn: u64| exists|v: int, x: int| 0 <= v < n && #[trigger] acks_at(r, v, k, x) && r.at(v).fl[sp(k)][x].pn == pn)
}

/// A packet of `s` that follows one acknowledged says so.
#[verifier::opaque]
pub open spec fn fenced(s: Seq<SpecRecord>, ac: ISet<u64>) -> bool {
    forall|x: int, p: u64| 1 <= x < s.len() && #[trigger] ac.contains(p) && s[x - 1].pn < p < (#[trigger] s[x]).pn ==> s[x].acked_before
}

/// So will the next one sent.
#[verifier::opaque]
pub open spec fn capped(s: Seq<SpecRecord>, ac: ISet<u64>, mark: bool) -> bool {
    s.len() > 0 ==> forall|p: u64| #[trigger] ac.contains(p) && s.last().pn < p ==> mark
}

/// The batch's packets were sent before those of `s`.
#[verifier::opaque]
pub open spec fn under(b: Seq<SpecRecord>, s: Seq<SpecRecord>) -> bool {
    forall|x: int, y: int| 0 <= x < b.len() && 0 <= y < s.len() ==> (#[trigger] b[x]).pn < (#[trigger] s[y]).pn
}

/// A batch of one packet has nothing between two of its own: it need not lie below those in flight (an evicted
/// packet lies above the oldest).
pub open spec fn batch_fenced(b: SpecRecBatch, k: PacketKind, s: Seq<SpecRecord>, ac: ISet<u64>) -> bool {
    b.lost && b.space == sp(k) ==> fenced(b.records, ac) && (b.records.len() > 1 ==> under(b.records, s))
}

#[verifier::opaque]
pub open spec fn all_fenced(s: LdState, k: PacketKind, ac: ISet<u64>) -> bool {
    &&& fenced(s.fl[sp(k)], ac)
    &&& capped(s.fl[sp(k)], ac, s.mark[sp(k)])
    &&& forall|i: int| 0 <= i < s.v.backlog.len() ==> batch_fenced(#[trigger] s.v.backlog[i], k, s.fl[sp(k)], ac)
}

proof fn lemma_acked_step(r: LdRun, n: int, k: PacketKind)
    requires
        0 <= n < r.steps.len(),
    ensures
        forall|p: u64| #[trigger] acked(r, n + 1, k).contains(p) <==> acked(r, n, k).contains(p) || exists|x: int| #[trigger] acks_at(r, n, k, x) && r.at(n).fl[sp(
            k,
        )][x].pn == p,
{
    assert forall|p: u64| #[trigger] acked(r, n + 1, k).contains(p) implies acked(r, n, k).contains(p) || exists|x: int| #[trigger] acks_at(r, n, k, x)
        && r.at(n).fl[sp(k)][x].pn == p by {
        let (v, x) = choose|v: int, x: int| 0 <= v < n + 1 && #[trigger] acks_at(r, v, k, x) && r.at(v).fl[sp(k)][x].pn == p;
        if v < n {
            assert(acked(r, n, k).contains(p));
        }
    }
    assert forall|p: u64| acked(r, n, k).contains(p) || (exists|x: int| #[trigger] acks_at(r, n, k, x) && r.at(n).fl[sp(k)][x].pn == p) implies #[trigger] acked(
        r,
        n + 1,
        k,
    ).contains(p) by {
        if acked(r, n, k).contains(p) {
            let (v, x) = choose|v: int, x: int| 0 <= v < n && #[trigger] acks_at(r, v, k, x) && r.at(v).fl[sp(k)][x].pn == p;
            assert(acks_at(r, v, k, x));
        }
    }
}

/// A packet acknowledged is spent.
proof fn lemma_acked_spent(r: LdRun, n: int, k: PacketKind, p: u64)
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
        acked(r, n, k).contains(p),
    ensures
        spent(r, n, k, p),
{
    let (v, x) = choose|v: int, x: int| 0 <= v < n && #[trigger] acks_at(r, v, k, x) && r.at(v).fl[sp(k)][x].pn == p;
    lemma_flight(r, v, k);
    lemma_spent(r, v, n, k, p);
}

/// Part of a sequence.
proof fn lemma_part(s: Seq<SpecRecord>, ac: ISet<u64>, n: int)
    requires
        fenced(s, ac),
        0 <= n <= s.len(),
    ensures
        fenced(s.take(n), ac),
        fenced(s.skip(n), ac),
{
    reveal(fenced);
    let (a, b) = (s.take(n), s.skip(n));
    assert forall|x: int, p: u64| 1 <= x < a.len() && #[trigger] ac.contains(p) && a[x - 1].pn < p < (#[trigger] a[x]).pn implies a[x].acked_before by {
        assert(a[x] == s[x] && a[x - 1] == s[x - 1]);
    }
    assert forall|x: int, p: u64| 1 <= x < b.len() && #[trigger] ac.contains(p) && b[x - 1].pn < p < (#[trigger] b[x]).pn implies b[x].acked_before by {
        assert(b[x] == s[n + x] && b[x - 1] == s[n + x - 1]);
    }
}

/// The first `n` packets in flight are detected lost.
proof fn lemma_shed(s: LdState, k: PacketKind, ac: ISet<u64>, n: int, b: SpecRecBatch)
    requires
        all_fenced(s, k, ac),
        in_order(s.fl[sp(k)]),
        0 <= n <= s.fl[sp(k)].len(),
        b.records == s.fl[sp(k)].take(n),
    ensures
        ({
            let f = s.fl[sp(k)].skip(n);
            &&& fenced(f, ac) && capped(f, ac, s.mark[sp(k)])
            &&& batch_fenced(b, k, f, ac)
            &&& forall|i: int| 0 <= i < s.v.backlog.len() ==> batch_fenced(#[trigger] s.v.backlog[i], k, f, ac)
        }),
{
    reveal(all_fenced);
    let g = s.fl[sp(k)];
    let f = g.skip(n);
    lemma_part(g, ac, n);
    reveal(capped);
    if f.len() > 0 {
        assert(f.last() == g.last());
    }
    reveal(under);
    assert forall|x: int, y: int| 0 <= x < b.records.len() && 0 <= y < f.len() implies (#[trigger] b.records[x]).pn < (#[trigger] f[y]).pn by {
        assert(b.records[x] == g[x] && f[y] == g[n + y]);
    }
    assert forall|i: int| 0 <= i < s.v.backlog.len() implies batch_fenced(#[trigger] s.v.backlog[i], k, f, ac) by {
        let c = s.v.backlog[i];
        if c.lost && c.space == sp(k) && c.records.len() > 1 {
            assert forall|x: int, y: int| 0 <= x < c.records.len() && 0 <= y < f.len() implies (#[trigger] c.records[x]).pn < (#[trigger] f[y]).pn by {
                assert(f[y] == g[n + y]);
            }
        }
    }
}

/// The second packet in flight is evicted.
#[verifier::spinoff_prover]
proof fn lemma_evict(s: LdState, k: PacketKind, ac: ISet<u64>, b: SpecRecBatch)
    requires
        all_fenced(s, k, ac),
        in_order(s.fl[sp(k)]),
        s.fl[sp(k)].len() >= 3,
        !ac.contains(s.fl[sp(k)][1].pn),
        b.records == s.fl[sp(k)].subrange(1, 2),
    ensures
        ({
            let f = evict_recs(s.fl[sp(k)]);
            &&& fenced(f, ac) && capped(f, ac, s.mark[sp(k)])
            &&& batch_fenced(b, k, f, ac)
            &&& forall|i: int| 0 <= i < s.v.backlog.len() ==> batch_fenced(#[trigger] s.v.backlog[i], k, f, ac)
        }),
{
    reveal(all_fenced);
    let g = s.fl[sp(k)];
    let f = evict_recs(g);
    lemma_evict_recs(g);
    let at = |x: int| if x < 1 { x } else { x + 1 };
    assert forall|x: int| 0 <= x < f.len() implies 0 <= #[trigger] at(x) < g.len() && f[x].pn == g[at(x)].pn && (g[at(x)].acked_before
        ==> f[x].acked_before) && (x == 1 && g[1].acked_before ==> f[x].acked_before) by {
        let t = f[x];
    }
    reveal(fenced);
    reveal(capped);
    assert forall|x: int, p: u64| 1 <= x < f.len() && #[trigger] ac.contains(p) && f[x - 1].pn < p < (#[trigger] f[x]).pn implies f[x].acked_before by {
        assert(f[x].pn == g[at(x)].pn && f[x - 1].pn == g[at(x - 1)].pn);
        if x >= 2 {
            assert(at(x) == at(x - 1) + 1);
            assert(g[at(x)].acked_before);
        } else {
            assert(at(x) == 2 && at(x - 1) == 0);
            assert(p != g[1].pn);
            if p < g[1].pn {
                assert(g[1].acked_before);
            } else {
                assert(g[2].acked_before);
            }
        }
    }
    assert(f.last().pn == g[at(f.len() - 1)].pn && at(f.len() - 1) == g.len() - 1);
    assert forall|i: int| 0 <= i < s.v.backlog.len() implies batch_fenced(#[trigger] s.v.backlog[i], k, f, ac) by {
        let c = s.v.backlog[i];
        if c.lost && c.space == sp(k) && c.records.len() > 1 {
            reveal(under);
            assert forall|x: int, y: int| 0 <= x < c.records.len() && 0 <= y < f.len() implies (#[trigger] c.records[x]).pn < (#[trigger] f[y]).pn by {
                assert(f[y].pn == g[at(y)].pn);
                assert(c.records[x].pn < g[at(y)].pn);
            }
        }
    }
}

/// The numbers of `f` are among those of `g`.
#[verifier::opaque]
pub open spec fn drawn(f: Seq<SpecRecord>, g: Seq<SpecRecord>) -> bool {
    forall|y: int| 0 <= y < f.len() ==> has_pn(g, (#[trigger] f[y]).pn)
}

pub open spec fn has_pn(g: Seq<SpecRecord>, pn: u64) -> bool {
    exists|z: int| 0 <= z < g.len() && (#[trigger] g[z]).pn == pn
}

/// A range `[i, j)` of the packets in flight is acknowledged.
#[verifier::spinoff_prover]
proof fn lemma_hole(g: Seq<SpecRecord>, ac: ISet<u64>, ad: ISet<u64>, mark: bool, i: int, j: int)
    requires
        fenced(g, ac),
        capped(g, ac, mark),
        in_order(g),
        0 <= i <= j <= g.len(),
        forall|p: u64| #[trigger] ad.contains(p) ==> ac.contains(p) || exists|x: int| i <= x < j && (#[trigger] g[x]).pn == p,
    ensures
        ({
            let f = g.subrange(0, i) + first_after_acked(g.subrange(j, g.len() as int));
            &&& fenced(f, ad)
            &&& capped(f, ad, mark || j == g.len())
            &&& drawn(f, g)
        }),
{
    let f = g.subrange(0, i) + first_after_acked(g.subrange(j, g.len() as int));
    let at = |x: int| if x < i { x } else { x - i + j };
    assert forall|x: int| 0 <= x < f.len() implies 0 <= #[trigger] at(x) < g.len() && f[x].pn == g[at(x)].pn && (g[at(x)].acked_before || x == i
        ==> f[x].acked_before) by {
        if x >= i {
            assert(g.subrange(j, g.len() as int)[x - i] == g[x - i + j]);
        }
    }
    reveal(fenced);
    reveal(capped);
    assert forall|x: int, p: u64| 1 <= x < f.len() && #[trigger] ad.contains(p) && f[x - 1].pn < p < (#[trigger] f[x]).pn implies f[x].acked_before by {
        assert(f[x].pn == g[at(x)].pn && f[x - 1].pn == g[at(x - 1)].pn);
        if x != i {
            assert(at(x) == at(x - 1) + 1);
            if !ac.contains(p) {
                let z = choose|z: int| i <= z < j && (#[trigger] g[z]).pn == p;
                assert(z <= at(x - 1) || at(x) <= z);
                assert(z == at(x - 1) || z == at(x) || g[z].pn < g[at(x - 1)].pn || g[at(x)].pn < g[z].pn);
                assert(false);
            }
            assert(g[at(x)].pn == f[x].pn && g[at(x) - 1].pn < p);
            assert(g[at(x)].acked_before);
        }
    }
    if f.len() > 0 && j < g.len() {
        assert(f.last().pn == g[at(f.len() - 1)].pn);
        assert(at(f.len() - 1) == g.len() - 1);
        assert forall|p: u64| #[trigger] ad.contains(p) && f.last().pn < p implies mark by {
            if !ac.contains(p) {
                let z = choose|z: int| i <= z < j && (#[trigger] g[z]).pn == p;
                assert(g[z].pn < g[g.len() - 1].pn);
            }
        }
    }
    reveal(drawn);
    assert forall|y: int| 0 <= y < f.len() implies has_pn(g, (#[trigger] f[y]).pn) by {
        assert(g[at(y)].pn == f[y].pn);
    }
}

/// Acknowledging packets in flight leaves the lost ones as they were.
proof fn lemma_batch_hole(c: SpecRecBatch, k: PacketKind, g: Seq<SpecRecord>, f: Seq<SpecRecord>, ac: ISet<u64>, ad: ISet<u64>)
    requires
        batch_fenced(c, k, g, ac),
        forall|p: u64| #[trigger] ad.contains(p) ==> ac.contains(p) || exists|x: int| 0 <= x < g.len() && (#[trigger] g[x]).pn == p,
        drawn(f, g),
    ensures
        batch_fenced(c, k, f, ad),
{
    if c.lost && c.space == sp(k) {
        reveal(under);
        reveal(drawn);
        reveal(fenced);
        let s = c.records;
        assert forall|x: int, p: u64| 1 <= x < s.len() && #[trigger] ad.contains(p) && s[x - 1].pn < p < (#[trigger] s[x]).pn implies s[x].acked_before by {
            if !ac.contains(p) {
                let z = choose|z: int| 0 <= z < g.len() && (#[trigger] g[z]).pn == p;
                assert(s[x].pn < g[z].pn);
            }
        }
        if s.len() > 1 {
            assert forall|x: int, y: int| 0 <= x < s.len() && 0 <= y < f.len() implies (#[trigger] s[x]).pn < (#[trigger] f[y]).pn by {
                assert(has_pn(g, f[y].pn));
                let z = choose|z: int| 0 <= z < g.len() && (#[trigger] g[z]).pn == f[y].pn;
                assert(s[x].pn < g[z].pn);
            }
        }
    }
}

/// Before an acknowledgement, a packet leaves.
proof fn lemma_joined(g: Seq<SpecRecord>, ac: ISet<u64>, mark: bool, p: SpecRecord)
    requires
        fenced(g, ac),
        capped(g, ac, mark),
        p.acked_before == mark,
        forall|q: u64| #[trigger] ac.contains(q) ==> q < p.pn,
    ensures
        fenced(g.push(p), ac),
        capped(g.push(p), ac, false),
{
    reveal(fenced);
    reveal(capped);
    let f = g.push(p);
    assert forall|x: int, q: u64| 1 <= x < f.len() && #[trigger] ac.contains(q) && f[x - 1].pn < q < (#[trigger] f[x]).pn implies f[x].acked_before by {
        if x < g.len() {
            assert(f[x] == g[x] && f[x - 1] == g[x - 1]);
        } else {
            assert(f[x - 1] == g.last());
        }
    }
}

/// What the lost batches hold is spent.
#[verifier::opaque]
pub open spec fn batches_spent(r: LdRun, n: int, k: PacketKind) -> bool {
    forall|i: int, x: int| 0 <= i < r.at(n).v.backlog.len() && r.at(n).v.backlog[i].space == sp(k) && 0 <= x < r.at(n).v.backlog[i].records.len()
        ==> spent(r, n, k, (#[trigger] r.at(n).v.backlog[i].records[x]).pn)
}

/// The backlog after a step: what it held, or one batch more, or what the controller left of it.
pub open spec fn queue_from(a: LdState, act: LdAct, b: LdState) -> bool {
    forall|i: int| 0 <= i < b.v.backlog.len() ==> {
        let c = #[trigger] b.v.backlog[i];
        ||| exists|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c)
        ||| pushed(a, act, c)
    }
}

/// The same packets, perhaps with one more taken.
pub open spec fn same_batch(c: SpecRecBatch, d: SpecRecBatch) -> bool {
    d == (SpecRecBatch { next: d.next, ..c })
}

/// Batch `c` is what step `act` detected.
pub open spec fn pushed(a: LdState, act: LdAct, c: SpecRecBatch) -> bool {
    match act {
        LdAct::Acked { k, i, j, .. } => !c.lost && c.space == sp(k) && c.records == a.fl[sp(k)].subrange(i, j),
        LdAct::Lost { k, n, .. } => c.lost && c.space == sp(k) && c.records == a.fl[sp(k)].take(n) && c.floor == pc_floor(a.v, k) && c.est == a.v.rtt && c.gen == a.v.space_gen[sp(k)],
        LdAct::Evicted { k } => c.lost && c.space == sp(k) && c.records == a.fl[sp(k)].subrange(1, 2) && c.est == a.v.rtt,
        _ => false,
    }
}

pub proof fn lemma_queue_from(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
    ensures
        queue_from(a, act, b),
{
    if act is Acked || act is Lost || act is Evicted {
        assert forall|i: int| 0 <= i < b.v.backlog.len() implies ({
            let c = #[trigger] b.v.backlog[i];
            ||| exists|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c)
            ||| pushed(a, act, c)
        }) by {
            if i < a.v.backlog.len() {
                assert(same_batch(a.v.backlog[i], b.v.backlog[i]));
            }
        }
    } else if act is Pump {
        lemma_pump_from(a.v, b.v, act->Pump_mad, act->Pump_now);
        assert forall|i: int| 0 <= i < b.v.backlog.len() implies ({
            let c = #[trigger] b.v.backlog[i];
            ||| exists|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c)
            ||| pushed(a, act, c)
        }) by {
            let j = choose|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], b.v.backlog[i]);
            assert(same_batch(a.v.backlog[j], b.v.backlog[i]));
        }
    } else {
        lemma_queue_kept(a, act, b);
        assert forall|i: int| 0 <= i < b.v.backlog.len() implies same_batch(a.v.backlog[i], #[trigger] b.v.backlog[i]) by {}
    }
}

pub proof fn lemma_pump_from(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_step_pump(v, w, mad, now),
    ensures
        forall|i: int| 0 <= i < w.backlog.len() ==> exists|j: int| 0 <= j < v.backlog.len() && same_batch(#[trigger] v.backlog[j], #[trigger] w.backlog[i]),
        w.acked_at == v.acked_at,
{
    assert forall|i: int| 0 <= i < w.backlog.len() implies exists|j: int| 0 <= j < v.backlog.len() && same_batch(
        #[trigger] v.backlog[j],
        #[trigger] w.backlog[i],
    ) by {
        if v.teardown == 0 && v.backlog[0].next + 1 >= v.backlog[0].records.len() {
            assert(w.backlog[i] == v.backlog[i + 1]);
            assert(same_batch(v.backlog[i + 1], w.backlog[i]));
        } else {
            assert(same_batch(v.backlog[i], w.backlog[i]));
        }
    }
}

proof fn lemma_batches_spent(r: LdRun, n: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
    ensures
        batches_spent(r, n, k),
    decreases n,
{
    reveal(batches_spent);
    if n > 0 {
        let i = n - 1;
        lemma_batches_spent(r, i, k);
        lemma_at(r, i);
        lemma_queue_from(r.at(i), r.steps[i].act, r.at(n));
        lemma_flight(r, i, k);
        let (p, q) = (r.at(i).v.backlog, r.at(n).v.backlog);
        assert forall|m: int, x: int| 0 <= m < q.len() && q[m].space == sp(k) && 0 <= x < q[m].records.len() implies spent(r, n, k, (#[trigger] q[m].records[x]).pn) by {
            let c = q[m];
            let pn = c.records[x].pn;
            if exists|j: int| 0 <= j < p.len() && same_batch(#[trigger] p[j], c) {
                let j = choose|j: int| 0 <= j < p.len() && same_batch(#[trigger] p[j], c);
                assert(p[j].records[x] == c.records[x]);
            } else {
                assert(pushed(r.at(i), r.steps[i].act, c));
                let f = r.at(i).fl[sp(k)];
                assert(exists|y: int| 0 <= y < f.len() && #[trigger] f[y] == c.records[x]) by {
                    match r.steps[i].act {
                        LdAct::Acked { i: u, .. } => {
                            assert(f[u + x] == c.records[x]);
                        },
                        LdAct::Evicted { .. } => {
                            assert(f[1 + x] == c.records[x]);
                        },
                        _ => {
                            assert(f[x] == c.records[x]);
                        },
                    }
                }
            }
            lemma_spent(r, i, n, k, pn);
        }
    }
}

/// What the lost packets of `k` say of those acknowledged between them, at every step.
pub proof fn theorem_fenced(r: LdRun, n: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
    ensures
        all_fenced(r.at(n), k, acked(r, n, k)),
    decreases n,
{
    if n == 0 {
        reveal(all_fenced);
        reveal(fenced);
        reveal(capped);
    } else {
        let i = n - 1;
        theorem_fenced(r, i, k);
        lemma_at(r, i);
        lemma_shaped(r, i);
        lemma_flight(r, i, k);
        lemma_acked_step(r, i, k);
        let (a, act, b) = (r.at(i), r.steps[i].act, r.at(n));
        let (ac, ad) = (acked(r, i, k), acked(r, n, k));
        if !(act is Acked && act->Acked_k == k) {
            assert forall|x: int| !#[trigger] acks_at(r, i, k, x) by {}
            assert(ad =~= ac);
        }
        lemma_queue_from(a, act, b);
        if act is Sent && act->Sent_k == k {
            assert forall|q: u64| #[trigger] ac.contains(q) implies q < act->Sent_r.pn by {
                lemma_acked_spent(r, i, k, q);
            }
            lemma_batches_spent(r, i, k);
        }
        if act matches LdAct::Evicted { k: k3 } && k3 == k {
            assert(loses_at(r, i, k, 1));
            lemma_not_both(r, n, k, i, 1);
            assert(ad == ac);
        }
        lemma_fence_step(r, i, k, ac, ad);
    }
}

/// `lemma_fence_step`, an ACK's range out of the space.
#[verifier::spinoff_prover]
proof fn lemma_fence_acked(r: LdRun, i: int, k: PacketKind, ac: ISet<u64>, ad: ISet<u64>)
    requires
        0 <= i < r.steps.len(),
        ld_step(r.at(i), r.steps[i].act, r.at(i + 1)),
        ready(r.steps.take(i), r.steps[i].act),
        shaped(r.at(i)),
        in_order(r.at(i).fl[sp(k)]),
        all_fenced(r.at(i), k, ac),
        queue_from(r.at(i), r.steps[i].act, r.at(i + 1)),
        r.steps[i].act is Acked && r.steps[i].act->Acked_k == k || ad == ac,
        forall|p: u64| #[trigger] ad.contains(p) ==> ac.contains(p) || exists|x: int| #[trigger] acks_at(r, i, k, x) && r.at(i).fl[sp(k)][x].pn == p,
        r.steps[i].act is Sent && r.steps[i].act->Sent_k == k ==> batches_spent(r, i, k) && forall|q: u64| #[trigger] ac.contains(q) ==> q < r.steps[i].act->Sent_r.pn,
        r.steps[i].act is Acked && r.steps[i].act->Acked_k == k,
    ensures
        ({
            let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
            let f = b.fl[sp(k)];
            fenced(f, ad) && capped(f, ad, b.mark[sp(k)]) && (forall|m: int| 0 <= m < a.v.backlog.len() ==> batch_fenced(#[trigger] a.v.backlog[m], k, f, ad)) && (
            forall|c: SpecRecBatch| #[trigger] pushed(a, act, c) ==> batch_fenced(c, k, f, ad))
        }),
{
    hide(rec_step_sent);
    hide(rec_step_push);
    hide(rec_step_discard);
    hide(rec_act);
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (g, f) = (a.fl[sp(k)], b.fl[sp(k)]);
    reveal(all_fenced);
    match act {
        LdAct::Acked { k: k2, i: u, j: v, .. } if k2 == k => {
            assert forall|p: u64| #[trigger] ad.contains(p) implies ac.contains(p) || exists|x: int| u <= x < v && (#[trigger] g[x]).pn == p by {
                if !ac.contains(p) {
                    let x = choose|x: int| #[trigger] acks_at(r, i, k, x) && g[x].pn == p;
                    assert(u <= x < v && g[x].pn == p);
                }
            }
            lemma_hole(g, ac, ad, a.mark[sp(k)], u, v);
            assert forall|p: u64| #[trigger] ad.contains(p) implies ac.contains(p) || exists|x: int| 0 <= x < g.len() && (#[trigger] g[x]).pn == p by {
                if !ac.contains(p) {
                    let x = choose|x: int| u <= x < v && (#[trigger] g[x]).pn == p;
                    assert(0 <= x < g.len() && g[x].pn == p);
                }
            }
            assert forall|m: int| 0 <= m < a.v.backlog.len() implies batch_fenced(#[trigger] a.v.backlog[m], k, f, ad) by {
                lemma_batch_hole(a.v.backlog[m], k, g, f, ac, ad);
            }
        },
        _ => {},
    }
}

/// `lemma_fence_step`, packets of the space lost or given up.
#[verifier::spinoff_prover]
proof fn lemma_fence_lost(r: LdRun, i: int, k: PacketKind, ac: ISet<u64>, ad: ISet<u64>)
    requires
        0 <= i < r.steps.len(),
        ld_step(r.at(i), r.steps[i].act, r.at(i + 1)),
        ready(r.steps.take(i), r.steps[i].act),
        shaped(r.at(i)),
        in_order(r.at(i).fl[sp(k)]),
        all_fenced(r.at(i), k, ac),
        queue_from(r.at(i), r.steps[i].act, r.at(i + 1)),
        r.steps[i].act is Acked && r.steps[i].act->Acked_k == k || ad == ac,
        forall|p: u64| #[trigger] ad.contains(p) ==> ac.contains(p) || exists|x: int| #[trigger] acks_at(r, i, k, x) && r.at(i).fl[sp(k)][x].pn == p,
        r.steps[i].act is Sent && r.steps[i].act->Sent_k == k ==> batches_spent(r, i, k) && forall|q: u64| #[trigger] ac.contains(q) ==> q < r.steps[i].act->Sent_r.pn,
        r.steps[i].act matches LdAct::Evicted { k: k3 } && k3 == k ==> !ac.contains(r.at(i).fl[sp(k)][1].pn),
        (r.steps[i].act matches LdAct::Lost { k: k2, .. } && k2 == k) || (r.steps[i].act matches LdAct::Evicted { k: k2 } && k2 == k),
    ensures
        ({
            let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
            let f = b.fl[sp(k)];
            fenced(f, ad) && capped(f, ad, b.mark[sp(k)]) && (forall|m: int| 0 <= m < a.v.backlog.len() ==> batch_fenced(#[trigger] a.v.backlog[m], k, f, ad)) && (
            forall|c: SpecRecBatch| #[trigger] pushed(a, act, c) ==> batch_fenced(c, k, f, ad))
        }),
{
    hide(rec_step_sent);
    hide(rec_step_push);
    hide(rec_step_discard);
    hide(rec_act);
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (g, f) = (a.fl[sp(k)], b.fl[sp(k)]);
    reveal(all_fenced);
    match act {
        LdAct::Lost { k: k2, n, .. } if k2 == k => {
            assert forall|c: SpecRecBatch| #[trigger] pushed(a, act, c) implies batch_fenced(c, k, f, ad) by {
                lemma_shed(a, k, ac, n, c);
            }
            lemma_shed(a, k, ac, n, SpecRecBatch { lost: true, space: 0, gen: 0, records: g.take(n), next: 0, floor: 0, est: Map::empty() });
        },
        LdAct::Evicted { k: k2 } if k2 == k => {
            assert forall|c: SpecRecBatch| #[trigger] pushed(a, act, c) implies batch_fenced(c, k, f, ad) by {
                lemma_evict(a, k, ac, c);
            }
            lemma_evict(a, k, ac, SpecRecBatch { lost: true, space: 0, gen: 0, records: g.subrange(1, 2), next: 0, floor: 0, est: Map::empty() });
        },
        _ => {},
    }
}

/// `lemma_fence_step`, a packet of the space sent.
#[verifier::spinoff_prover]
proof fn lemma_fence_sent(r: LdRun, i: int, k: PacketKind, ac: ISet<u64>, ad: ISet<u64>)
    requires
        0 <= i < r.steps.len(),
        ld_step(r.at(i), r.steps[i].act, r.at(i + 1)),
        ready(r.steps.take(i), r.steps[i].act),
        shaped(r.at(i)),
        in_order(r.at(i).fl[sp(k)]),
        all_fenced(r.at(i), k, ac),
        queue_from(r.at(i), r.steps[i].act, r.at(i + 1)),
        r.steps[i].act is Acked && r.steps[i].act->Acked_k == k || ad == ac,
        forall|p: u64| #[trigger] ad.contains(p) ==> ac.contains(p) || exists|x: int| #[trigger] acks_at(r, i, k, x) && r.at(i).fl[sp(k)][x].pn == p,
        r.steps[i].act is Sent && r.steps[i].act->Sent_k == k ==> batches_spent(r, i, k) && forall|q: u64| #[trigger] ac.contains(q) ==> q < r.steps[i].act->Sent_r.pn,
        r.steps[i].act is Sent && r.steps[i].act->Sent_k == k,
    ensures
        ({
            let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
            let f = b.fl[sp(k)];
            fenced(f, ad) && capped(f, ad, b.mark[sp(k)]) && (forall|m: int| 0 <= m < a.v.backlog.len() ==> batch_fenced(#[trigger] a.v.backlog[m], k, f, ad)) && (
            forall|c: SpecRecBatch| #[trigger] pushed(a, act, c) ==> batch_fenced(c, k, f, ad))
        }),
{
    hide(rec_step_sent);
    hide(rec_step_push);
    hide(rec_step_discard);
    hide(rec_act);
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (g, f) = (a.fl[sp(k)], b.fl[sp(k)]);
    reveal(all_fenced);
    match act {
        LdAct::Sent { k: k2, r: p, .. } if k2 == k => {
            lemma_joined(g, ac, a.mark[sp(k)], p);
            assert forall|m: int| 0 <= m < a.v.backlog.len() implies batch_fenced(#[trigger] a.v.backlog[m], k, f, ad) by {
                let c = a.v.backlog[m];
                if c.lost && c.space == sp(k) && c.records.len() > 1 {
                    reveal(under);
                    reveal(batches_spent);
                    assert forall|x: int, y: int| 0 <= x < c.records.len() && 0 <= y < f.len() implies (#[trigger] c.records[x]).pn < (#[trigger] f[y]).pn by {
                        assert(spent(r, i, k, a.v.backlog[m].records[x].pn));
                        if y < g.len() {
                            assert(f[y] == g[y]);
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_fence_step(r: LdRun, i: int, k: PacketKind, ac: ISet<u64>, ad: ISet<u64>)
    requires
        0 <= i < r.steps.len(),
        ld_step(r.at(i), r.steps[i].act, r.at(i + 1)),
        ready(r.steps.take(i), r.steps[i].act),
        shaped(r.at(i)),
        in_order(r.at(i).fl[sp(k)]),
        all_fenced(r.at(i), k, ac),
        queue_from(r.at(i), r.steps[i].act, r.at(i + 1)),
        r.steps[i].act is Acked && r.steps[i].act->Acked_k == k || ad == ac,
        forall|p: u64| #[trigger] ad.contains(p) ==> ac.contains(p) || exists|x: int| #[trigger] acks_at(r, i, k, x) && r.at(i).fl[sp(k)][x].pn == p,
        r.steps[i].act is Sent && r.steps[i].act->Sent_k == k ==> batches_spent(r, i, k) && forall|q: u64| #[trigger] ac.contains(q) ==> q < r.steps[i].act->Sent_r.pn,
        r.steps[i].act matches LdAct::Evicted { k: k3 } && k3 == k ==> !ac.contains(r.at(i).fl[sp(k)][1].pn),
    ensures
        all_fenced(r.at(i + 1), k, ad),
{
    hide(rec_step_sent);
    hide(rec_step_push);
    hide(rec_step_discard);
    hide(rec_act);
    hide(crate::api_spec::ld_run::may_send);
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (g, f) = (a.fl[sp(k)], b.fl[sp(k)]);
    reveal(all_fenced);
    assert(fenced(f, ad) && capped(f, ad, b.mark[sp(k)]) && (forall|m: int| 0 <= m < a.v.backlog.len() ==> batch_fenced(#[trigger] a.v.backlog[m], k, f, ad)) && (
    forall|c: SpecRecBatch| #[trigger] pushed(a, act, c) ==> batch_fenced(c, k, f, ad))) by {
        match act {
            LdAct::Acked { k: k2, .. } if k2 == k => { lemma_fence_acked(r, i, k, ac, ad); },
            LdAct::Lost { k: k2, .. } if k2 == k => { lemma_fence_lost(r, i, k, ac, ad); },
            LdAct::Evicted { k: k2 } if k2 == k => { lemma_fence_lost(r, i, k, ac, ad); },
            LdAct::Sent { k: k2, .. } if k2 == k => { lemma_fence_sent(r, i, k, ac, ad); },
            LdAct::Discard { k: k2 } if k2 == k => {
                reveal(fenced);
                reveal(capped);
                reveal(under);
            },
            _ => {
                assert(f == g && b.mark[sp(k)] == a.mark[sp(k)]) by {
                    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                }
                assert forall|c: SpecRecBatch| #[trigger] pushed(a, act, c) implies batch_fenced(c, k, f, ad) by {
                    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                }
            },
        }
    }
    assert forall|m: int| 0 <= m < b.v.backlog.len() implies batch_fenced(#[trigger] b.v.backlog[m], k, f, ad) by {
        let c = b.v.backlog[m];
        if exists|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c) {
            let j = choose|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c);
            assert(batch_fenced(a.v.backlog[j], k, f, ad));
        }
    }
}

/// Of a run of a lost batch without a mark, no packet between its ends was acknowledged.
pub proof fn lemma_no_ack_between(s: Seq<SpecRecord>, ac: ISet<u64>, i: int, j: int, p: u64)
    requires
        fenced(s, ac),
        0 <= i < j < s.len(),
        forall|l: int| i < l <= j ==> !(#[trigger] s[l]).acked_before,
        ac.contains(p),
        s[i].pn < p < s[j].pn,
        forall|x: int| i <= x <= j ==> (#[trigger] s[x]).pn != p,
    ensures
        false,
    decreases j - i,
{
    reveal(fenced);
    assert(s[j - 1].pn != p);
    if s[j - 1].pn < p {
        assert(!s[j].acked_before);
    } else {
        assert(i < j - 1);
        lemma_no_ack_between(s, ac, i, j - 1, p);
    }
}

} // verus!
