//! What a full record of received packet numbers says (RFC 9000 §12.3, §13.2.3): `MAX_ACK_RANGES` separate runs of numbers were
//! received. The minimum below which a number is refused rises over such runs alone (`runs_above`), and only such a record is ever held
//! for an ACK that is due (`RecvPns::lemma_held_why`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::ack_track::*;
use crate::codes::*;
use crate::payload::*;

verus! {

/// `lows` begin `MAX_ACK_RANGES` separate runs of numbers of `s`.
pub open spec fn runs_of(s: Set<u64>, lows: Seq<u64>) -> bool {
    &&& lows.len() == MAX_ACK_RANGES
    &&& forall|i: int, j: int| 0 <= i < j < lows.len() ==> #[trigger] lows[i] < #[trigger] lows[j]
    &&& forall|i: int| 0 <= i < lows.len() ==> s.contains(#[trigger] lows[i]) && (lows[i] == 0 || !s.contains((lows[i] - 1) as u64))
}

/// `MAX_ACK_RANGES` separate runs of numbers of `s` lie above `u`.
pub open spec fn fell_below(s: Set<u64>, u: u64) -> bool {
    exists|lows: Seq<u64>| #[trigger] runs_of(s, lows) && u < lows[0]
}

/// `pn` would begin a run of its own beside those of `s`: neither neighbour is there.
pub open spec fn new_run(s: Set<u64>, pn: u64) -> bool {
    (pn == 0 || !s.contains((pn - 1) as u64)) && (pn == u64::MAX || !s.contains((pn + 1) as u64))
}

/// `lows` begin the separate runs of `s`, a full record's, and the lowest holds `u`, which `unrep` has: no ACK has told of it yet. No
/// more runs lie above it.
pub open spec fn held_by(s: Set<u64>, unrep: Set<u64>, lows: Seq<u64>, u: u64) -> bool {
    &&& runs_of(s, lows)
    &&& lows[0] <= u
    &&& forall|q: u64| lows[0] <= q <= u ==> #[trigger] s.contains(q)
    &&& unrep.contains(u)
    &&& !fell_below(s, u)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# The data required for detecting duplicates can be limited by
//# maintaining a minimum packet number below which all packets are
//# immediately dropped.
/// `MAX_ACK_RANGES` separate runs of numbers of `s` are at or above `m`: the minimum may rise to `m`.
pub open spec fn runs_above(s: Set<u64>, m: u64) -> bool {
    exists|lows: Seq<u64>| #[trigger] runs_of(s, lows) && m <= lows[0]
}

/// Where the run of numbers of `s` that `v` ends begins.
pub open spec fn low_of_run(s: Set<u64>, v: u64) -> u64
    decreases v,
{
    if v == 0 || !s.contains((v - 1) as u64) {
        v
    } else {
        low_of_run(s, (v - 1) as u64)
    }
}

pub proof fn lemma_low_of_run(s: Set<u64>, v: u64)
    requires
        s.contains(v),
    ensures
        low_of_run(s, v) <= v,
        low_of_run(s, v) == 0 || !s.contains((low_of_run(s, v) - 1) as u64),
        forall|q: u64| low_of_run(s, v) <= q <= v ==> #[trigger] s.contains(q),
    decreases v,
{
    if v > 0 && s.contains((v - 1) as u64) {
        lemma_low_of_run(s, (v - 1) as u64);
    }
}

/// The number below a range was not received, but perhaps where the floor touches the lowest.
pub proof fn lemma_low_new(r: Seq<(u64, u64)>, floor: u64, seen: Set<u64>, i: int)
    requires
        ranges_wf(r, floor, seen),
        forall|p: u64| #[trigger] seen.contains(p) ==> p <= PN_MAX,
        0 <= i < r.len(),
        i < r.len() - 1 || r[i].0 > floor,
    ensures
        !seen.contains((r[i].0 - 1) as u64),
{
    let q = (r[i].0 - 1) as u64;
    if i < r.len() - 1 {
        lemma_ranges_below(r, i, i + 1);
        assert(r[i + 1].0 >= floor);
        assert(r[i + 1].0 <= r[i + 1].1);
    }
    if seen.contains(q) {
        assert(in_ranges(r, q));
        let j = choose|j: int| #![trigger r[j]] 0 <= j < r.len() && r[j].0 <= q <= r[j].1;
        if j < i {
            lemma_ranges_below(r, j, i);
        } else if j > i {
            lemma_ranges_below(r, i, j);
        }
    }
}

/// Where the runs of a full record begin.
pub open spec fn lows_of(r: Seq<(u64, u64)>, seen: Set<u64>) -> Seq<u64> {
    Seq::new(r.len(), |i: int| if i == 0 { low_of_run(seen, r.last().0) } else { r[r.len() - 1 - i].0 })
}

pub proof fn lemma_low_in(r: Seq<(u64, u64)>, floor: u64, seen: Set<u64>, i: int)
    requires
        ranges_wf(r, floor, seen),
        0 <= i < r.len(),
    ensures
        seen.contains(r[i].0),
{
    lemma_range_in(r, floor, seen, i, r[i].0);
}

/// Every number of a range was received.
pub proof fn lemma_range_in(r: Seq<(u64, u64)>, floor: u64, seen: Set<u64>, i: int, q: u64)
    requires
        ranges_wf(r, floor, seen),
        0 <= i < r.len(),
        r[i].0 <= q <= r[i].1 || q == r[i].0,
    ensures
        seen.contains(q),
{
    assert(r[i].0 <= q <= r[i].1);
    assert(in_ranges(r, q));
}

pub proof fn lemma_lows_fall(r: Seq<(u64, u64)>, floor: u64, seen: Set<u64>, i: int, j: int)
    requires
        ranges_wf(r, floor, seen),
        0 <= i < j < r.len(),
    ensures
        r[j].0 < r[i].0,
{
    lemma_ranges_below(r, i, j);
    assert(r[j].0 <= r[j].1);
}

/// The ranges of a full record begin separate runs, the lowest perhaps lower than its range.
#[verifier::spinoff_prover]
pub proof fn lemma_lows(r: Seq<(u64, u64)>, floor: u64, seen: Set<u64>)
    requires
        ranges_wf(r, floor, seen),
        r.len() == MAX_ACK_RANGES,
        forall|p: u64| #[trigger] seen.contains(p) ==> p <= PN_MAX,
    ensures
        runs_of(seen, lows_of(r, seen)),
        lows_of(r, seen)[0] == low_of_run(seen, r.last().0),
        low_of_run(seen, r.last().0) <= r.last().0,
        r.last().0 > floor ==> low_of_run(seen, r.last().0) == r.last().0,
{
    hide(ranges_wf);
    let n = r.len() as int;
    let lows = lows_of(r, seen);
    let a = r.last().0;
    assert(a == r[n - 1].0);
    lemma_low_in(r, floor, seen, n - 1);
    lemma_low_of_run(seen, a);
    if a > floor {
        lemma_low_new(r, floor, seen, n - 1);
    }
    assert forall|i: int| 0 <= i < lows.len() implies seen.contains(#[trigger] lows[i]) && (lows[i] == 0 || !seen.contains((lows[i] - 1) as u64)) by {
        if i == 0 {
            assert(seen.contains(low_of_run(seen, a)));
        } else {
            lemma_low_in(r, floor, seen, n - 1 - i);
            lemma_low_new(r, floor, seen, n - 1 - i);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < lows.len() implies #[trigger] lows[i] < #[trigger] lows[j] by {
        lemma_lows_fall(r, floor, seen, n - 1 - j, n - 1 - i);
    }
}

/// No number in the ranges lies below the last of them.
pub proof fn lemma_low_least(r: Seq<(u64, u64)>, u: u64)
    requires
        ranges_ok(r),
        in_ranges(r, u),
    ensures
        r.last().0 <= u,
{
    let n = r.len() - 1;
    let j = choose|j: int| #![trigger r[j]] 0 <= j < r.len() && r[j].0 <= u <= r[j].1;
    if j < n {
        lemma_ranges_below(r, j, n);
        assert(r[n].0 <= r[n].1);
    }
}

/// The lowest run of a full record holds every number up to `u`, one of its lowest range's.
pub proof fn lemma_low_run(r: Seq<(u64, u64)>, floor: u64, seen: Set<u64>, u: u64)
    requires
        ranges_wf(r, floor, seen),
        r.len() > 0,
        in_ranges(r, u),
        u <= r.last().1,
    ensures
        low_of_run(seen, r.last().0) <= u,
        forall|q: u64| low_of_run(seen, r.last().0) <= q <= u ==> #[trigger] seen.contains(q),
{
    let n = r.len() - 1;
    assert(r[n] == r.last());
    lemma_low_least(r, u);
    lemma_low_in(r, floor, seen, n);
    lemma_low_of_run(seen, r.last().0);
    assert forall|q: u64| low_of_run(seen, r.last().0) <= q <= u implies #[trigger] seen.contains(q) by {
        if q > r.last().0 {
            lemma_range_in(r, floor, seen, n, q);
        }
    }
}

/// A range further down the list lies lower.
pub proof fn lemma_ranges_below(r: Seq<(u64, u64)>, i: int, j: int)
    requires
        ranges_ok(r),
        0 <= i < j < r.len(),
    ensures
        r[j].1 + 1 < r[i].0,
    decreases j - i,
{
    if i + 1 < j {
        lemma_ranges_below(r, i, j - 1);
        assert(r[j].1 + 1 < r[j - 1].0);
        assert(r[j - 1].0 <= r[j - 1].1);
    }
}

/// Run `i` of `lows`, all above `u`, is a range at least `i + 1` above `u`'s, `n`: which one.
proof fn lemma_run_at(r: Seq<(u64, u64)>, floor: u64, seen: Set<u64>, lows: Seq<u64>, u: u64, n: int, i: int) -> (j: int)
    requires
        ranges_wf(r, floor, seen),
        runs_of(seen, lows),
        0 <= n < r.len() && r[n].0 <= u <= r[n].1,
        u < lows[0],
        0 <= i < lows.len(),
    ensures
        0 <= j < n - i,
        r[j].0 <= lows[i] <= r[j].1,
    decreases i,
{
    let x = lows[i];
    assert(u < x && r[n].0 >= floor) by {
        if i > 0 {
            assert(lows[0] < lows[i]);
        }
    }
    assert(in_ranges(r, x));
    let j = choose|j: int| #![trigger r[j]] 0 <= j < r.len() && r[j].0 <= x <= r[j].1;
    // what comes before a run was not received, so the run is no part of the range of a number below it
    let (y, m) = if i == 0 { (u, n) } else { (lows[i - 1], lemma_run_at(r, floor, seen, lows, u, n, i - 1)) };
    assert(y < x && r[m].0 <= y <= r[m].1);
    if j == m {
        assert(in_ranges(r, (x - 1) as u64));
    } else if j > m {
        lemma_ranges_below(r, m, j);
    }
    j
}

/// Above a number of a range lie fewer runs than there are ranges.
pub proof fn lemma_few_above(r: Seq<(u64, u64)>, floor: u64, seen: Set<u64>, u: u64)
    requires
        ranges_wf(r, floor, seen),
        in_ranges(r, u),
    ensures
        !fell_below(seen, u),
{
    if fell_below(seen, u) {
        let lows = choose|lows: Seq<u64>| #[trigger] runs_of(seen, lows) && u < lows[0];
        let n = choose|n: int| #![trigger r[n]] 0 <= n < r.len() && r[n].0 <= u <= r[n].1;
        let j = lemma_run_at(r, floor, seen, lows, u, n, lows.len() - 1);
    }
}

/// The ranges `r` are full and `u` lies in the lowest.
#[verifier::opaque]
pub open spec fn held_at(r: Seq<(u64, u64)>, floor: u64, seen: Set<u64>, u: u64) -> bool {
    &&& ranges_wf(r, floor, seen)
    &&& r.len() == MAX_ACK_RANGES
    &&& forall|p: u64| #[trigger] seen.contains(p) ==> p <= PN_MAX
    &&& in_ranges(r, u) && u <= r.last().1
}

/// The runs of a held record, and that the lowest goes on to `u` (`RecvPns::lemma_held_why`).
pub proof fn lemma_held_runs(r: Seq<(u64, u64)>, floor: u64, seen: Set<u64>, u: u64)
    requires
        held_at(r, floor, seen, u),
    ensures
        runs_of(seen, lows_of(r, seen)),
        lows_of(r, seen)[0] <= u,
        forall|q: u64| lows_of(r, seen)[0] <= q <= u ==> #[trigger] seen.contains(q),
{
    hide(ranges_wf);
    reveal(held_at);
    lemma_lows(r, floor, seen);
    lemma_low_run(r, floor, seen, u);
}

} // verus!
