//! RFC 9002 §7.6.2's persistent congestion as an O(1) fold per record (wt-6 D8): walking a lost batch in order, each
//! path keeps the earliest send time of the candidates in the current run (a record with `acked_before` starts a new
//! run) and the largest gap between a candidate and an earlier one of its run. `lemma_fold_declared` proves the fold's
//! gap exceeds the duration exactly when `pc_declared` holds, so `pump_step` applies `pc_apply` with no walk.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::recovery::*;
use crate::api_spec::conn_api::{SpecPathCc, SpecPathRtt, SpecRecord};
use crate::datagram::PathId;

verus! {

/// The fold's state on one path: the earliest candidate time of the current run, and the largest gap so far (0: none).
pub struct SpecRun {
    pub min: Option<u64>,
    pub best: u64,
}

pub open spec fn run_empty() -> SpecRun {
    SpecRun { min: None, best: 0 }
}

/// One record: an acknowledged gap below it ends the run; a candidate extends the gap and the run's minimum.
pub open spec fn run_step(f: SpecRun, r: SpecRecord, el: bool) -> SpecRun {
    let m0 = if r.acked_before {
        None
    } else {
        f.min
    };
    if el {
        let best = match m0 {
            Some(m) => if r.time > m && (r.time - m) as u64 > f.best {
                (r.time - m) as u64
            } else {
                f.best
            },
            None => f.best,
        };
        let nm = match m0 {
            Some(m) => if r.time < m {
                r.time
            } else {
                m
            },
            None => r.time,
        };
        SpecRun { min: Some(nm), best }
    } else {
        SpecRun { min: m0, best: f.best }
    }
}

pub open spec fn pc_fold(s: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt) -> SpecRun
    decreases s.len(),
{
    if s.len() == 0 {
        run_empty()
    } else {
        run_step(pc_fold(s.drop_last(), q, c, rt), s.last(), pc_eligible(s.last(), q, c, rt))
    }
}

/// No acknowledged gap between `i` and `j` (`i` itself may start the run).
pub open spec fn run_ok(s: Seq<SpecRecord>, i: int, j: int) -> bool {
    forall|l: int| i < l <= j ==> !(#[trigger] s[l]).acked_before
}

/// A candidate of the fold on `q`.
pub open spec fn cand(s: Seq<SpecRecord>, i: int, q: PathId, c: SpecPathCc, rt: SpecPathRtt) -> bool {
    0 <= i < s.len() && pc_eligible(s[i], q, c, rt)
}

/// (1) Every candidate pair of a run has its gap at most `best`.
pub open spec fn fold_p1(s: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt) -> bool {
    forall|i: int, j: int|
        i < j && #[trigger] cand(s, i, q, c, rt) && #[trigger] cand(s, j, q, c, rt) && run_ok(s, i, j) && s[j].time
            > s[i].time ==> pc_fold(s, q, c, rt).best >= s[j].time - s[i].time
}

/// (2) A positive `best` is some candidate pair's gap.
pub open spec fn fold_p2(s: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt) -> bool {
    pc_fold(s, q, c, rt).best > 0 ==> exists|i: int, j: int|
        i < j && #[trigger] cand(s, i, q, c, rt) && #[trigger] cand(s, j, q, c, rt) && run_ok(s, i, j) && s[j].time
            - s[i].time == pc_fold(s, q, c, rt).best
}

/// (3) The minimum is the time of a candidate whose run reaches the end.
pub open spec fn fold_p3(s: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt) -> bool {
    pc_fold(s, q, c, rt).min matches Some(m) ==> exists|i: int|
        #[trigger] cand(s, i, q, c, rt) && run_ok(s, i, s.len() - 1) && s[i].time == m
}

/// (4) Every candidate whose run reaches the end is at or above the minimum.
pub open spec fn fold_p4(s: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt) -> bool {
    forall|i: int|
        #[trigger] cand(s, i, q, c, rt) && run_ok(s, i, s.len() - 1) ==> (pc_fold(s, q, c, rt).min matches Some(m) && m
            <= s[i].time)
}

/// `s` against its prefix `p = s.drop_last()`: same records below `n`, the same runs inside `p`, and a run reaching
/// the last record is one reaching `p`'s end with the last record unmarked.
proof fn lemma_run_push(s: Seq<SpecRecord>)
    requires
        s.len() > 0,
    ensures
        ({
            let p = s.drop_last();
            let n = p.len() as int;
            &&& forall|i: int| 0 <= i < n ==> #[trigger] s[i] == p[i]
            &&& forall|i: int, j: int| 0 <= i <= j < n ==> #[trigger] run_ok(s, i, j) == #[trigger] run_ok(p, i, j)
            &&& forall|i: int| 0 <= i < n ==> #[trigger] run_ok(s, i, n) == (run_ok(p, i, n - 1) && !s[n].acked_before)
            &&& run_ok(s, n, n)
        }),
{
    let p = s.drop_last();
    let n = p.len() as int;
    assert forall|i: int, j: int| 0 <= i <= j < n implies #[trigger] run_ok(s, i, j) == #[trigger] run_ok(p, i, j) by {
        if run_ok(p, i, j) {
            assert forall|l: int| i < l <= j implies !(#[trigger] s[l]).acked_before by {
                assert(s[l] == p[l]);
            }
        }
        if run_ok(s, i, j) {
            assert forall|l: int| i < l <= j implies !(#[trigger] p[l]).acked_before by {
                assert(s[l] == p[l]);
            }
        }
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] run_ok(s, i, n) == (run_ok(p, i, n - 1)
        && !s[n].acked_before) by {
        if run_ok(s, i, n) {
            assert forall|l: int| i < l <= n - 1 implies !(#[trigger] p[l]).acked_before by {
                assert(s[l] == p[l]);
            }
        }
        if run_ok(p, i, n - 1) && !s[n].acked_before {
            assert forall|l: int| i < l <= n implies !(#[trigger] s[l]).acked_before by {
                if l < n {
                    assert(s[l] == p[l]);
                }
            }
        }
    }
}

proof fn lemma_fold_p4(s: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt)
    ensures
        fold_p4(s, q, c, rt),
    decreases s.len(),
{
    if s.len() == 0 {
        return;
    }
    let p = s.drop_last();
    let n = p.len() as int;
    lemma_fold_p4(p, q, c, rt);
    lemma_run_push(s);
    assert forall|i: int| #[trigger] cand(s, i, q, c, rt) && run_ok(s, i, s.len() - 1) implies (pc_fold(
        s,
        q,
        c,
        rt,
    ).min matches Some(m) && m <= s[i].time) by {
        if i < n {
            assert(cand(p, i, q, c, rt));
        }
    }
}

proof fn lemma_fold_p3(s: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt)
    ensures
        fold_p3(s, q, c, rt),
    decreases s.len(),
{
    if s.len() == 0 {
        return;
    }
    let p = s.drop_last();
    let n = p.len() as int;
    lemma_fold_p3(p, q, c, rt);
    lemma_run_push(s);
    let fp = pc_fold(p, q, c, rt);
    let f = pc_fold(s, q, c, rt);
    let r = s[n];
    let el = pc_eligible(r, q, c, rt);
    let m0 = if r.acked_before {
        None
    } else {
        fp.min
    };
    if f.min is Some {
        if m0 is Some && (!el || m0->Some_0 <= r.time) {
            let m = m0->Some_0;
            let i = choose|i: int| #[trigger] cand(p, i, q, c, rt) && run_ok(p, i, p.len() - 1) && p[i].time == m;
            assert(cand(s, i, q, c, rt) && run_ok(s, i, n));
        } else {
            assert(cand(s, n, q, c, rt));
        }
    }
}

proof fn lemma_fold_p1(s: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt)
    ensures
        fold_p1(s, q, c, rt),
    decreases s.len(),
{
    if s.len() == 0 {
        return;
    }
    let p = s.drop_last();
    let n = p.len() as int;
    lemma_fold_p1(p, q, c, rt);
    lemma_fold_p4(p, q, c, rt);
    lemma_run_push(s);
    assert forall|i: int, j: int|
        i < j && #[trigger] cand(s, i, q, c, rt) && #[trigger] cand(s, j, q, c, rt) && run_ok(s, i, j) && s[j].time
            > s[i].time implies pc_fold(s, q, c, rt).best >= s[j].time - s[i].time by {
        assert(cand(p, i, q, c, rt));
        if j < n {
            assert(cand(p, j, q, c, rt));
        }
    }
}

proof fn lemma_fold_p2(s: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt)
    ensures
        fold_p2(s, q, c, rt),
    decreases s.len(),
{
    if s.len() == 0 {
        return;
    }
    let p = s.drop_last();
    let n = p.len() as int;
    lemma_fold_p2(p, q, c, rt);
    lemma_fold_p3(p, q, c, rt);
    lemma_run_push(s);
    let fp = pc_fold(p, q, c, rt);
    let f = pc_fold(s, q, c, rt);
    if f.best > 0 {
        if f.best == fp.best {
            let (i, j) = choose|i: int, j: int|
                i < j && #[trigger] cand(p, i, q, c, rt) && #[trigger] cand(p, j, q, c, rt) && run_ok(p, i, j)
                    && p[j].time - p[i].time == fp.best;
            assert(cand(s, i, q, c, rt) && cand(s, j, q, c, rt) && run_ok(s, i, j));
        } else {
            let m = fp.min->Some_0;
            let i = choose|i: int| #[trigger] cand(p, i, q, c, rt) && run_ok(p, i, p.len() - 1) && p[i].time == m;
            assert(cand(s, i, q, c, rt) && run_ok(s, i, n) && cand(s, n, q, c, rt));
        }
    }
}

/// The fold decides `pc_declared` (§7.6.2) for every duration.
pub proof fn lemma_fold_declared(s: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt, dur: u64)
    ensures
        pc_declared(s, q, c, rt, dur) == (pc_fold(s, q, c, rt).best > dur),
{
    lemma_fold_p1(s, q, c, rt);
    lemma_fold_p2(s, q, c, rt);
    let f = pc_fold(s, q, c, rt);
    if pc_declared(s, q, c, rt, dur) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < j < s.len() && pc_eligible(#[trigger] s[i], q, c, rt) && pc_eligible(#[trigger] s[j], q, c, rt)
                && s[j].time - s[i].time > dur && forall|l: int| i < l <= j ==> !(#[trigger] s[l]).acked_before;
        assert(run_ok(s, i, j));
        assert(cand(s, i, q, c, rt) && cand(s, j, q, c, rt));
    }
    if f.best > dur {
        let (i, j) = choose|i: int, j: int|
            i < j && #[trigger] cand(s, i, q, c, rt) && #[trigger] cand(s, j, q, c, rt) && run_ok(s, i, j) && s[j].time
                - s[i].time == f.best;
        assert(forall|l: int| i < l <= j ==> !(#[trigger] s[l]).acked_before);
    }
}

/// The fold reads the controller and estimator only through eligibility.
pub proof fn lemma_fold_congr(
    s: Seq<SpecRecord>,
    q: PathId,
    c: SpecPathCc,
    rt: SpecPathRtt,
    c2: SpecPathCc,
    rt2: SpecPathRtt,
)
    requires
        forall|j: int| 0 <= j < s.len() ==> pc_eligible(#[trigger] s[j], q, c, rt) == pc_eligible(s[j], q, c2, rt2),
    ensures
        pc_fold(s, q, c, rt) == pc_fold(s, q, c2, rt2),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|j: int| 0 <= j < p.len() implies pc_eligible(#[trigger] p[j], q, c, rt) == pc_eligible(
            p[j],
            q,
            c2,
            rt2,
        ) by {
            assert(p[j] == s[j]);
        }
        lemma_fold_congr(p, q, c, rt, c2, rt2);
    }
}

/// With no candidate, the fold is empty.
pub proof fn lemma_fold_none(s: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt)
    requires
        forall|j: int| 0 <= j < s.len() ==> !pc_eligible(#[trigger] s[j], q, c, rt),
    ensures
        pc_fold(s, q, c, rt).best == 0,
        pc_fold(s, q, c, rt).min is None,
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|j: int| 0 <= j < p.len() implies !pc_eligible(#[trigger] p[j], q, c, rt) by {
            assert(p[j] == s[j]);
        }
        lemma_fold_none(p, q, c, rt);
        assert(!pc_eligible(s[s.len() - 1], q, c, rt));
    }
}

/// The fold over one more record.
pub proof fn lemma_fold_push(s: Seq<SpecRecord>, r: SpecRecord, q: PathId, c: SpecPathCc, rt: SpecPathRtt)
    ensures
        pc_fold(s.push(r), q, c, rt) == run_step(pc_fold(s, q, c, rt), r, pc_eligible(r, q, c, rt)),
{
    assert(s.push(r).drop_last() =~= s);
}

/// The fold's exec state on one path.
#[derive(Clone, Copy)]
pub struct PcRun {
    min: Option<u64>,
    best: u64,
}

impl View for PcRun {
    type V = SpecRun;

    closed spec fn view(&self) -> SpecRun {
        SpecRun { min: self.min, best: self.best }
    }
}

impl PcRun {
    pub fn new() -> (r: PcRun)
        ensures
            r@ == run_empty(),
    {
        PcRun { min: None, best: 0 }
    }

    pub fn best(&self) -> (r: u64)
        ensures
            r == self@.best,
    {
        self.best
    }

    pub fn step(&mut self, time: u64, acked_before: bool, el: bool, Ghost(r): Ghost<SpecRecord>)
        requires
            r.time == time,
            r.acked_before == acked_before,
        ensures
            final(self)@ == run_step(old(self)@, r, el),
    {
        let m0 = if acked_before {
            None
        } else {
            self.min
        };
        if el {
            match m0 {
                Some(m) => {
                    if time > m && time - m > self.best {
                        self.best = time - m;
                    }
                    self.min = Some(
                        if time < m {
                            time
                        } else {
                            m
                        },
                    );
                },
                None => {
                    self.min = Some(time);
                },
            }
        } else {
            self.min = m0;
        }
    }
}

} // verus!
