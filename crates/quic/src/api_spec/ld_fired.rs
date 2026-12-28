//! When the loss detection timer lets a PTO expire (RFC 9002 §6.2.1, A.8, A.9): with no loss time set in any space in use, at the last
//! ack-eliciting packet's time and the backed-off period, by the round trip then (`theorem_fired`). And a history cut at a step (`cut`).
#![allow(unused_imports)]
use vstd::arithmetic::power2::{lemma_pow2_unfold, pow2};
use vstd::prelude::*;

use super::ld_frames::*;
use super::ld_gone::{given_up, lemma_calm_count};
use super::ld_last::*;
use super::ld_late::*;
use super::ld_path::*;
use super::ld_rtt::lemma_steps_kept;
use super::ld_run::*;
use super::ld_sane::*;
use super::ld_thm::lemma_at;
use super::ld_fate::lemma_fit;
use crate::api::ld_timer::*;
use crate::api::recovery::*;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use crate::recovery::{sat_add, sat_shl};

verus! {

/// The history up to step `i`.
pub open spec fn cut(r: LdRun, i: int) -> LdRun {
    LdRun { first: r.first, steps: r.steps.take(i) }
}

pub proof fn lemma_cut(o: LdRun, r: LdRun, i: int)
    requires
        ld_ok(r),
        r.grew(o),
        o.steps.len() <= i <= r.steps.len(),
    ensures
        ld_ok(cut(r, i)),
        r.grew(cut(r, i)),
        cut(r, i).grew(o),
        cut(r, i).steps.len() == i,
        cut(r, i).now_state() == r.at(i),
        forall|v: int| 0 <= v <= i ==> #[trigger] cut(r, i).at(v) == r.at(v),
        forall|v: int| 0 <= v < i ==> #[trigger] cut(r, i).steps[v] == r.steps[v],
        forall|z: u64| #[trigger] homed(r, z) ==> homed(cut(r, i), z),
        forall|t: u64| #[trigger] lost_by(r, o.steps.len() as int, t) ==> lost_by(cut(r, i), o.steps.len() as int, t),
        calm(o, r) ==> calm(o, cut(r, i)),
{
    let p = cut(r, i);
    assert(ld_ok(p)) by {
        reveal(ld_ok);
        assert forall|v: int| 0 <= v < p.steps.len() implies ready(p.steps.take(v), (#[trigger] p.steps[v]).act) && ld_step(p.at(v), p.steps[v].act, p.steps[v].to)
            && ld_fit(p.steps[v].to) by {
            assert(p.steps[v] == r.steps[v]);
            assert(p.steps.take(v) =~= r.steps.take(v));
            assert(p.at(v) == r.at(v));
        }
    }
    reveal(LdRun::grew);
    assert(p.steps.subrange(0, o.steps.len() as int) =~= r.steps.subrange(0, o.steps.len() as int));
    assert(r.steps.subrange(0, i) =~= p.steps);
    reveal(homed);
    reveal(lost_by);
    if calm(o, r) {
        reveal(calm);
    }
}

pub proof fn lemma_shl_exact(b: u64, n: nat)
    ensures
        sat_shl(b, n) < u64::MAX ==> sat_shl(b, n) == b * pow2(n),
        pow2(n) > 0,
    decreases n,
{
    if n == 0 {
        vstd::arithmetic::power2::lemma2_to64();
    } else {
        lemma_shl_exact(b, (n - 1) as nat);
        lemma_pow2_unfold(n);
        let p = pow2((n - 1) as nat);
        assert(b * (2 * p) == b * p + b * p) by (nonlinear_arith);
    }
}

/// The probe timeout of `k` in state `s`, the round trip slot 0's (RFC 9002 A.8).
pub open spec fn fires_at(s: LdState, k: PacketKind, mad: u64) -> int {
    s.v.last_sent[sp(k)] + rtt_base(s.v.rtt[0], mad, k) * pow2(s.v.pto_count as nat)
}

/// What the timer reads of the spaces is what `s` gave up; the last is in use if `full`.
pub open spec fn env_of(e: LdEnv, s: LdState, full: bool) -> bool {
    &&& e.live.len() == 3
    &&& e.live[0] == !given_up(s, PacketKind::Initial)
    &&& e.live[1] == !given_up(s, PacketKind::Handshake)
    &&& e.live[2] == full
}

/// A PTO of space `k` expires at `t`. A loss time that saturated is none: no timer is set for it (`rfc_loss_time`).
pub open spec fn fired(s: LdState, k: PacketKind, mad: u64, full: bool, t: u64) -> bool {
    &&& !given_up(s, k) && s.fl[sp(k)].len() > 0 && (k is OneRtt ==> full)
    &&& fires_at(s, k, mad) <= t
    &&& forall|j: PacketKind| !given_up(s, j) && (j is OneRtt ==> full) ==> (#[trigger] s.v.loss_time[sp(j)] matches Some(x) ==> x == u64::MAX)
}

/// A PTO of the timer's steps from `o` to `r`, `i` the step, at any clock but the last value of `u64`: there a deadline that saturated is met.
/// Short of `long_time` no loss time saturated, and none is set.
#[verifier::spinoff_prover]
pub proof fn theorem_fired(o: LdRun, r: LdRun, e: LdEnv, t: u64, i: int, full: bool, now: u64) -> (k: PacketKind)
    requires
        ld_ok(r),
        ld_by(o, r, LdCause::Timer { e, t }),
        o.now_state().v.pto_count <= MAX_PTO_SHIFT,
        o.steps.len() <= i < r.steps.len(),
        r.steps[i].act is Pto,
        homed(r, 0),
        e.active == 0,
        env_of(e, o.now_state(), full),
        sampled_by(r, now),
        r.now_state().clock <= now < u64::MAX && t <= now,
    ensures
        r.steps[i].act == (LdAct::Pto { e, t }),
        rfc_pto_time_and_space(r.at(i).v, e) matches Some(x) && x.1 == k,
        fired(r.at(i), k, e.mad, full, t),
        now < long_time() ==> forall|j: PacketKind| !given_up(r.at(i), j) && (j is OneRtt ==> full) ==> #[trigger] r.at(i).v.loss_time[sp(j)] is None,
{
    let s = r.at(i);
    assert(r.grew(o) && r.steps[i].act == (LdAct::Pto { e, t })) by {
        reveal(ld_by);
        assert(caused(LdCause::Timer { e, t }, r.steps[i].act));
    }
    lemma_calm_timed(o, r, e, t);
    lemma_cut(o, r, i);
    lemma_calm_count(o, cut(r, i));
    lemma_at(r, i);
    assert(pto_step(s.v, r.at(i + 1).v, e, t));
    lemma_fit(r, i);
    let x = rfc_pto_time_and_space(s.v, e)->0;
    let k = x.1;
    assert(rfc_pto_time(s.v, e, k) == Some(x.0));
    assert(s.fl[sp(k)].len() > 0) by {
        assert(ld_fit(s)) by {
            reveal(ld_ok);
            if i > 0 {
                assert(ld_fit(r.steps[i - 1].to));
            } else {
                lemma_ld_init_fit(r.first);
            }
        }
        assert(crate::rec_link::store_link(s.v, k, s.fl[sp(k)])) by {
            reveal(ld_fit);
        }
    }
    lemma_flight_live(r, i, k);
    lemma_shl_exact(rtt_base(s.v.rtt[0], e.mad, k), s.v.pto_count as nat);
    assert(sp(PacketKind::Initial) == 0 && sp(PacketKind::Handshake) == 1 && sp(PacketKind::OneRtt) == 2);
    assert forall|j: PacketKind| !given_up(s, j) && (j is OneRtt ==> full) implies (#[trigger] s.v.loss_time[sp(j)] matches Some(y)
        ==> y == u64::MAX) by {
        assert(given_up(cut(r, i).now_state(), j) == given_up(o.now_state(), j));
        assert(e.live[sp(j)]);
        assert(rfc_loss_time(s.v, e, j) is None);
    }
    if now < long_time() {
        theorem_sane(r, i, now);
        reveal(sane);
    }
    k
}

} // verus!
