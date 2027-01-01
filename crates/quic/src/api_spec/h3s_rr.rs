//! `H3ServerApi`'s round-robin vocabulary (rulings H34F-R18, H34F-R19, H34F6-R1): `flush` serves the pending queue
//! round robin, so every queued entry is written in turn. An entry never moves back in the queue between flushes while
//! it stays queued (`pq_path`: a push goes to the back, a removal moves the back entry into the hole), and each flush
//! writes the first `F_CALLS` entries and moves the rest `F_CALLS` places forward (`pq_rr_flush`). So an entry `r`
//! places from the front is written within `r / F_CALLS + 1` flushes: within `ceil(H3S_PENDING_CAP / F_CALLS) = 7`
//! (`lemma_rr_live`, `lemma_rr_bound`). Each glue call that changes the queue ensures `pq_call` over the view's
//! `pending` (H34F6-R1: the view is the trace's home across calls), and `lemma_h3s_rr_calls` is the bound a caller of
//! `H3ServerApi` alone draws from seven of them. Spec and proof only.
use vstd::prelude::*;

use super::h3s_view::SpecPending;
use crate::h3_server_api::H3S_PENDING_CAP;

verus! {

/// The most connection writes one flush makes: the first `F_CALLS` entries are written each flush.
pub const F_CALLS: usize = 16;

/// Some entry is stream `id`'s.
pub open spec fn pq_has(p: Seq<SpecPending>, id: u64) -> bool {
    exists|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == id
}

/// Entry `k` of `p` is stream `id`'s.
pub open spec fn pq_at(p: Seq<SpecPending>, k: int, id: u64) -> bool {
    0 <= k < p.len() && p[k].id == id
}

/// One flush: `att` are the streams it wrote, in order; the first `F_CALLS` entries (or all) were written, and the
/// entries after them moved `F_CALLS` places forward.
pub open spec fn pq_rr_flush(v0: Seq<SpecPending>, v1: Seq<SpecPending>, att: Seq<u64>) -> bool {
    &&& forall|j: int| 0 <= j < v0.len() && j < F_CALLS ==> j < att.len() && #[trigger] att[j] == v0[j].id
    &&& forall|k: int| F_CALLS <= k < v0.len() ==> k - F_CALLS < v1.len() && #[trigger] v1[k - F_CALLS] == v0[k]
}

/// What is left to hand over: each entry's bytes, and one for the entry.
pub open spec fn pq_left(p: Seq<SpecPending>) -> int
    decreases p.len(),
{
    if p.len() == 0 {
        0
    } else {
        p[0].data.len() - p[0].off + 1 + pq_left(p.skip(1))
    }
}

pub proof fn lemma_left_push(p: Seq<SpecPending>, x: SpecPending)
    ensures
        pq_left(p.push(x)) == pq_left(p) + x.data.len() - x.off + 1,
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p.push(x).skip(1) =~= Seq::<SpecPending>::empty());
        assert(pq_left(Seq::<SpecPending>::empty()) == 0);
    } else {
        assert(p.push(x).skip(1) =~= p.skip(1).push(x));
        lemma_left_push(p.skip(1), x);
    }
}

/// Every entry has something left to count.
pub proof fn lemma_left_some(p: Seq<SpecPending>)
    requires
        p.len() > 0,
        forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]).off <= p[i].data.len(),
    ensures
        pq_left(p) > 0,
    decreases p.len(),
{
    if p.len() > 1 {
        assert forall|i: int| 0 <= i < p.skip(1).len() implies (#[trigger] p.skip(1)[i]).off <= p.skip(1)[i].data.len() by {
            assert(p.skip(1)[i] == p[i + 1]);
        }
        lemma_left_some(p.skip(1));
    } else {
        assert(p.skip(1).len() == 0);
        assert(pq_left(p.skip(1)) == 0);
    }
}

/// Any other change of the queue: an entry still queued is no further from the front.
pub open spec fn pq_kept_order(v0: Seq<SpecPending>, v1: Seq<SpecPending>) -> bool {
    forall|k: int, j: int, id: u64| #[trigger] pq_at(v0, k, id) && #[trigger] pq_at(v1, j, id) ==> j <= k
}

/// `path` runs from `v0` to `v1` by single queue operations, each keeping the order (a glue call may remove an entry
/// and push one of the same stream later, so two states alone do not say the entry stayed).
pub open spec fn pq_path(v0: Seq<SpecPending>, v1: Seq<SpecPending>, path: Seq<Seq<SpecPending>>) -> bool {
    &&& path.len() >= 1
    &&& path[0] == v0
    &&& path.last() == v1
    &&& forall|i: int| 0 <= i < path.len() - 1 ==> pq_kept_order(#[trigger] path[i], path[i + 1])
}

/// A change of the queue between two states of a trace: a flush with the streams it wrote, or other operations.
pub enum RrStep {
    Flush(Seq<u64>),
    Other(Seq<Seq<SpecPending>>),
}

pub open spec fn rr_ok(v0: Seq<SpecPending>, v1: Seq<SpecPending>, s: RrStep) -> bool {
    match s {
        RrStep::Flush(att) => pq_rr_flush(v0, v1, att),
        RrStep::Other(path) => pq_path(v0, v1, path),
    }
}

/// Stream `id` is queued in every state the steps pass through.
pub open spec fn rr_stays(st: Seq<RrStep>, id: u64) -> bool {
    forall|i: int, m: int|
        0 <= i < st.len() && #[trigger] st[i] is Other && 0 <= m < st[i]->Other_0.len() ==> pq_has(
            #[trigger] st[i]->Other_0[m],
            id,
        )
}

/// The flushes among the steps.
pub open spec fn rr_flushes(st: Seq<RrStep>) -> nat
    decreases st.len(),
{
    if st.len() == 0 {
        0
    } else {
        rr_flushes(st.drop_last()) + if st.last() is Flush {
            1nat
        } else {
            0nat
        }
    }
}

/// Stream `id` was written by none of the flushes.
pub open spec fn rr_unwritten(st: Seq<RrStep>, id: u64) -> bool {
    forall|i: int, j: int|
        0 <= i < st.len() && #[trigger] st[i] is Flush && 0 <= j < st[i]->Flush_0.len() ==> #[trigger] st[i]->Flush_0[j]
            != id
}

/// The trace: `qs[i + 1]` follows `qs[i]` by `st[i]`, the ids stay distinct, and stream `id` stays queued.
pub open spec fn rr_trace(qs: Seq<Seq<SpecPending>>, st: Seq<RrStep>, id: u64) -> bool {
    &&& qs.len() == st.len() + 1
    &&& forall|i: int| 0 <= i < st.len() ==> rr_ok(#[trigger] qs[i], qs[i + 1], st[i])
    &&& forall|i: int| 0 <= i < qs.len() ==> pq_has(#[trigger] qs[i], id)
    &&& rr_stays(st, id)
}

/// Along a path where stream `id` stays queued, its entry moves no further from the front.
pub proof fn lemma_path_order(path: Seq<Seq<SpecPending>>, id: u64, k: int)
    requires
        path.len() >= 1,
        forall|i: int| 0 <= i < path.len() - 1 ==> pq_kept_order(#[trigger] path[i], path[i + 1]),
        forall|m: int| 0 <= m < path.len() ==> pq_has(#[trigger] path[m], id),
        pq_at(path[0], k, id),
    ensures
        exists|j: int| j <= k && pq_at(path.last(), j, id),
    decreases path.len(),
{
    if path.len() == 1 {
        assert(pq_at(path.last(), k, id));
    } else {
        let p0 = path.drop_last();
        assert forall|i: int| 0 <= i < p0.len() - 1 implies pq_kept_order(#[trigger] p0[i], p0[i + 1]) by {
            assert(pq_kept_order(path[i], path[i + 1]));
        }
        assert forall|m: int| 0 <= m < p0.len() implies pq_has(#[trigger] p0[m], id) by {
            assert(pq_has(path[m], id));
        }
        lemma_path_order(p0, id, k);
        let j = choose|j: int| j <= k && pq_at(p0.last(), j, id);
        let n = path.len() - 1;
        assert(p0.last() == path[n - 1]);
        assert(pq_kept_order(path[n - 1], path[n]));
        assert(pq_has(path[n], id));
        let q = choose|q: int| 0 <= q < path[n].len() && (#[trigger] path[n][q]).id == id;
        assert(pq_at(path[n - 1], j, id) && pq_at(path[n], q, id));
        assert(pq_at(path.last(), q, id));
    }
}

/// One order-keeping operation is a path.
pub proof fn lemma_path_one(v0: Seq<SpecPending>, v1: Seq<SpecPending>)
    requires
        pq_kept_order(v0, v1),
    ensures
        pq_path(v0, v1, seq![v0, v1]),
{
    let p = seq![v0, v1];
    assert forall|i: int| 0 <= i < p.len() - 1 implies pq_kept_order(#[trigger] p[i], p[i + 1]) by {
        assert(i == 0);
    }
}

/// No operation is a path.
pub proof fn lemma_path_refl(v: Seq<SpecPending>)
    ensures
        pq_path(v, v, seq![v]),
{
}

/// Paths compose.
pub proof fn lemma_path_cat(
    a: Seq<SpecPending>,
    b: Seq<SpecPending>,
    c: Seq<SpecPending>,
    p1: Seq<Seq<SpecPending>>,
    p2: Seq<Seq<SpecPending>>,
)
    requires
        pq_path(a, b, p1),
        pq_path(b, c, p2),
    ensures
        pq_path(a, c, p1 + p2.skip(1)),
{
    let p = p1 + p2.skip(1);
    let n1 = p1.len();
    assert forall|i: int| 0 <= i < p.len() - 1 implies pq_kept_order(#[trigger] p[i], p[i + 1]) by {
        if i < n1 - 1 {
            assert(p[i] == p1[i] && p[i + 1] == p1[i + 1]);
        } else {
            let m = i - n1 + 1;
            assert(p[i] == p2[m]) by {
                if i == n1 - 1 {
                    assert(p[i] == p1.last());
                } else {
                    assert(p[i] == p2.skip(1)[i - n1]);
                }
            }
            assert(p[i + 1] == p2.skip(1)[i + 1 - n1]);
            assert(pq_kept_order(p2[m], p2[m + 1]));
        }
    }
    if p2.len() == 1 {
        assert(p =~= p1);
    } else {
        assert(p.last() == p2.skip(1).last());
    }
}

/// The round-robin lemma: an entry `r` places from the front that stays queued and is never written has seen at most
/// `r / F_CALLS` flushes; it ends at most `r - F_CALLS * flushes` places from the front.
pub proof fn lemma_rr_live(qs: Seq<Seq<SpecPending>>, st: Seq<RrStep>, id: u64, r: int)
    requires
        rr_trace(qs, st, id),
        rr_unwritten(st, id),
        pq_at(qs[0], r, id),
    ensures
        exists|p: int| pq_at(qs.last(), p, id) && p + F_CALLS * rr_flushes(st) <= r,
    decreases st.len(),
{
    if st.len() == 0 {
        assert(pq_at(qs.last(), r, id));
    } else {
        let n = st.len() - 1;
        let qs0 = qs.drop_last();
        let st0 = st.drop_last();
        assert forall|i: int| 0 <= i < st0.len() implies rr_ok(#[trigger] qs0[i], qs0[i + 1], st0[i]) by {
            assert(rr_ok(qs[i], qs[i + 1], st[i]));
        }
        assert forall|i: int| 0 <= i < qs0.len() implies pq_has(#[trigger] qs0[i], id) by {
            assert(pq_has(qs[i], id));
        }
        assert forall|i: int, m: int|
            0 <= i < st0.len() && #[trigger] st0[i] is Other && 0 <= m < st0[i]->Other_0.len() implies pq_has(
            #[trigger] st0[i]->Other_0[m],
            id,
        ) by {
            assert(st[i] == st0[i]);
        }
        assert forall|i: int, j: int|
            0 <= i < st0.len() && #[trigger] st0[i] is Flush && 0 <= j < st0[i]->Flush_0.len() implies #[trigger] st0[i]->Flush_0[j]
            != id by {
            assert(st[i] == st0[i]);
        }
        lemma_rr_live(qs0, st0, id, r);
        let p = choose|p: int| pq_at(qs0.last(), p, id) && p + F_CALLS * rr_flushes(st0) <= r;
        let v0 = qs[n];
        let v1 = qs[n + 1];
        assert(qs0.last() == v0);
        assert(qs.last() == v1);
        assert(rr_ok(v0, v1, st[n]));
        match st[n] {
            RrStep::Flush(att) => {
                if p < F_CALLS {
                    assert(att[p] == v0[p].id);
                    assert(st[n] is Flush && st[n]->Flush_0[p] == id);
                    assert(false);
                }
                assert(v1[p - F_CALLS] == v0[p]);
                assert(pq_at(v1, p - F_CALLS, id));
                assert(rr_flushes(st) == rr_flushes(st0) + 1);
                assert(F_CALLS * rr_flushes(st) == F_CALLS * rr_flushes(st0) + F_CALLS) by (nonlinear_arith)
                    requires rr_flushes(st) == rr_flushes(st0) + 1;
            },
            RrStep::Other(path) => {
                assert forall|m: int| 0 <= m < path.len() implies pq_has(#[trigger] path[m], id) by {
                    assert(st[n] is Other && st[n]->Other_0[m] == path[m]);
                }
                lemma_path_order(path, id, p);
                let j = choose|j: int| j <= p && pq_at(path.last(), j, id);
                assert(rr_flushes(st) == rr_flushes(st0));
                assert(pq_at(qs.last(), j, id));
            },
        }
    }
}

/// So within 7 flushes every entry of a queue the glue can hold (fewer than `H3S_PENDING_CAP` entries,
/// `lemma_pend_count`) is written or no longer queued: 7 flushes move an entry `7 * F_CALLS = 112` places.
pub proof fn lemma_rr_bound(qs: Seq<Seq<SpecPending>>, st: Seq<RrStep>, id: u64, r: int)
    requires
        rr_trace(qs, st, id),
        pq_at(qs[0], r, id),
        qs[0].len() <= H3S_PENDING_CAP,
        rr_flushes(st) >= 7,
    ensures
        !rr_unwritten(st, id),
{
    if rr_unwritten(st, id) {
        lemma_rr_live(qs, st, id, r);
        assert(F_CALLS * rr_flushes(st) >= 112) by (nonlinear_arith)
            requires
                rr_flushes(st) >= 7,
                F_CALLS == 16,
        ;
    }
}

/// One glue call's change of the queue: order-keeping operations, then one flush.
pub open spec fn pq_call(v0: Seq<SpecPending>, v1: Seq<SpecPending>) -> bool {
    exists|m: Seq<SpecPending>, path: Seq<Seq<SpecPending>>, att: Seq<u64>|
        #![trigger pq_path(v0, m, path), pq_rr_flush(m, v1, att)]
        pq_path(v0, m, path) && pq_rr_flush(m, v1, att)
}

pub proof fn lemma_call_of(v0: Seq<SpecPending>, m: Seq<SpecPending>, v1: Seq<SpecPending>, path: Seq<Seq<SpecPending>>, att: Seq<u64>)
    requires
        pq_path(v0, m, path),
        pq_rr_flush(m, v1, att),
    ensures
        pq_call(v0, v1),
{
}

/// Operations, then a call: one call.
pub proof fn lemma_call_after(v0: Seq<SpecPending>, m: Seq<SpecPending>, v1: Seq<SpecPending>, path: Seq<Seq<SpecPending>>)
    requires
        pq_path(v0, m, path),
        pq_call(m, v1),
    ensures
        pq_call(v0, v1),
{
    let (m2, p2, att) = choose|m2: Seq<SpecPending>, p2: Seq<Seq<SpecPending>>, att: Seq<u64>| #[trigger] pq_path(m, m2, p2) && #[trigger] pq_rr_flush(m2, v1, att);
    lemma_path_cat(v0, m, m2, path, p2);
    lemma_call_of(v0, m2, v1, path + p2.skip(1), att);
}

/// The trace of seven glue calls (`pq_call` each, its witnesses `ms`, `paths`, `atts`): each call's order-keeping path,
/// then its flush.
pub open spec fn rr_calls_qs(vs: Seq<Seq<SpecPending>>, ms: Seq<Seq<SpecPending>>) -> Seq<Seq<SpecPending>> {
    Seq::new(15, |t: int| if t % 2 == 0 { vs[t / 2] } else { ms[t / 2] })
}

pub open spec fn rr_calls_st(paths: Seq<Seq<Seq<SpecPending>>>, atts: Seq<Seq<u64>>) -> Seq<RrStep> {
    Seq::new(14, |t: int| if t % 2 == 0 { RrStep::Other(paths[t / 2]) } else { RrStep::Flush(atts[t / 2]) })
}

/// One call served stream `id`: its flush wrote it, or it left the queue on the call's path.
pub open spec fn rr_served(path: Seq<Seq<SpecPending>>, att: Seq<u64>, id: u64) -> bool {
    (exists|j: int| 0 <= j < att.len() && #[trigger] att[j] == id) || (exists|j: int|
        0 <= j < path.len() && !pq_has(#[trigger] path[j], id))
}

/// A flush that does not write stream `id` keeps it queued.
proof fn lemma_flush_keeps(v0: Seq<SpecPending>, v1: Seq<SpecPending>, att: Seq<u64>, id: u64)
    requires
        pq_rr_flush(v0, v1, att),
        pq_has(v0, id),
        !(exists|j: int| 0 <= j < att.len() && #[trigger] att[j] == id),
    ensures
        pq_has(v1, id),
{
    let p = choose|p: int| 0 <= p < v0.len() && (#[trigger] v0[p]).id == id;
    if p < F_CALLS {
        assert(att[p] == v0[p].id);
    }
    assert(v1[p - F_CALLS] == v0[p]);
}

/// Steps alternating other operations and flushes hold one flush per two steps.
proof fn lemma_flushes_alt(st: Seq<RrStep>)
    requires
        forall|t: int| 0 <= t < st.len() ==> (#[trigger] st[t] is Flush) == (t % 2 == 1),
    ensures
        rr_flushes(st) == st.len() / 2,
    decreases st.len(),
{
    if st.len() > 0 {
        let s0 = st.drop_last();
        assert forall|t: int| 0 <= t < s0.len() implies (#[trigger] s0[t] is Flush) == (t % 2 == 1) by {
            assert(s0[t] == st[t]);
        }
        lemma_flushes_alt(s0);
        assert(st.last() == st[st.len() - 1]);
    }
}

/// Fairness as a caller of `H3ServerApi` sees it (ruling H34F6-R1; interface-only, H34F-R12): over seven consecutive
/// calls that each change the queue by `pq_call` (pump, on_datagram, on_timeout, shutdown, and send_response and
/// send_body when they queue), whatever witnesses the calls admit, an entry queued at the start (the view's `pending`
/// holds at most `H3S_PENDING_CAP`, `h3s_inv`) is written by some call's flush or leaves the queue on the way.
pub proof fn lemma_h3s_rr_calls(
    vs: Seq<Seq<SpecPending>>,
    ms: Seq<Seq<SpecPending>>,
    paths: Seq<Seq<Seq<SpecPending>>>,
    atts: Seq<Seq<u64>>,
    id: u64,
    r: int,
)
    requires
        vs.len() == 8,
        ms.len() == 7,
        paths.len() == 7,
        atts.len() == 7,
        forall|i: int| 0 <= i < 7 ==> pq_path(#[trigger] vs[i], ms[i], paths[i]) && pq_rr_flush(ms[i], vs[i + 1], atts[i]),
        pq_at(vs[0], r, id),
        vs[0].len() <= H3S_PENDING_CAP,
    ensures
        exists|i: int| 0 <= i < 7 && #[trigger] rr_served(paths[i], atts[i], id),
{
    let qs = rr_calls_qs(vs, ms);
    let st = rr_calls_st(paths, atts);
    if !(exists|i: int| 0 <= i < 7 && #[trigger] rr_served(paths[i], atts[i], id)) {
        assert forall|t: int| 0 <= t < st.len() implies (#[trigger] st[t] is Flush) == (t % 2 == 1) by {}
        lemma_flushes_alt(st);
        assert forall|t: int| 0 <= t < st.len() implies rr_ok(#[trigger] qs[t], qs[t + 1], st[t]) by {
            let i = t / 2;
            assert(pq_path(vs[i], ms[i], paths[i]) && pq_rr_flush(ms[i], vs[i + 1], atts[i]));
            if t % 2 == 1 {
                assert((t + 1) / 2 == i + 1);
            }
        }
        assert forall|i: int, m: int|
            0 <= i < st.len() && #[trigger] st[i] is Other && 0 <= m < st[i]->Other_0.len() implies pq_has(
            #[trigger] st[i]->Other_0[m],
            id,
        ) by {
            assert(i % 2 == 0);
            assert(st[i]->Other_0 == paths[i / 2]);
            assert(!rr_served(paths[i / 2], atts[i / 2], id));
        }
        assert forall|i: int, j: int|
            0 <= i < st.len() && #[trigger] st[i] is Flush && 0 <= j < st[i]->Flush_0.len() implies #[trigger] st[i]->Flush_0[j]
            != id by {
            assert(st[i]->Flush_0 == atts[i / 2]);
            assert(!rr_served(paths[i / 2], atts[i / 2], id));
        }
        // Every state holds the entry: a path's ends are its states, and a flush that does not write it keeps it.
        assert forall|t: int| 0 <= t < qs.len() implies pq_has(#[trigger] qs[t], id) by {
            let i = t / 2;
            if t == 0 {
                assert(pq_at(vs[0], r, id));
                assert(vs[0][r].id == id);
            } else if t % 2 == 1 {
                assert(paths[i].last() == ms[i]);
                assert(!rr_served(paths[i], atts[i], id));
                assert(pq_has(paths[i][paths[i].len() - 1], id));
            } else {
                let k = i - 1;
                assert(paths[k].last() == ms[k]);
                assert(!rr_served(paths[k], atts[k], id));
                assert(pq_has(paths[k][paths[k].len() - 1], id));
                let mk = ms[k];
                assert(pq_has(mk, id));
                let ak = atts[k];
                let vk = vs[k + 1];
                assert(pq_rr_flush(mk, vk, ak));
                assert(!(exists|j: int| 0 <= j < ak.len() && #[trigger] ak[j] == id));
                lemma_flush_keeps(mk, vk, ak, id);
                assert(qs[t] == vk);
            }
        }
        assert(rr_trace(qs, st, id));
        assert(qs[0] == vs[0]);
        lemma_rr_bound(qs, st, id, r);
    }
}

} // verus!
