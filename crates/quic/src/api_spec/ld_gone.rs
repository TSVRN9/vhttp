//! What happens to the packet number spaces and to the PTO backoff over many of loss recovery's steps (RFC 9002 §6.2.1, §6.2.2): a
//! space is given up once and for all, and with no PTO between two states the backoff is the same, or 0 if an ACK acknowledged a
//! packet in flight or a space was given up. For the layers above, which know what was acknowledged and not each step.
use super::ld_last::{lemma_timed_on, lemma_timed_range, takes_in, timed, timed_in};
use super::ld_fold::lemma_backoff_step;
use super::ld_frames::*;
use super::ld_heard::*;
use super::ld_rtt::lemma_steps_kept;
use super::ld_run::*;
use super::ld_thm::*;
use super::ld_after::*;
use crate::ack::{ack_contains, SpecAck};
use crate::api::recovery::*;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// Space `k` is given up at `s`.
pub open spec fn given_up(s: LdState, k: PacketKind) -> bool {
    s.v.space_gen[sp(k)] != 0
}

/// The step acknowledges a packet in flight.
pub open spec fn takes(act: LdAct) -> bool {
    act matches LdAct::Acked { i, j, .. } && i < j
}

pub open spec fn some_newly(s: Seq<LdStep>, i: int, j: int) -> bool {
    exists|v: int| i <= v < j && (#[trigger] s[v]).act is Newly
}

pub open spec fn some_taken(s: Seq<LdStep>, i: int, j: int) -> bool {
    exists|v: int| i <= v < j && takes((#[trigger] s[v]).act)
}

proof fn lemma_gone_one(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        a.v.space_gen.len() == 3,
    ensures
        act matches LdAct::Discard { k: k2 } ==> !given_up(a, k2) && given_up(b, k2) && (k2 != k ==> given_up(b, k) == given_up(a, k)),
        !(act is Discard) ==> given_up(b, k) == given_up(a, k),
{
}

pub proof fn lemma_gone_step(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        r.steps[i].act matches LdAct::Discard { k: k2 } ==> !given_up(r.at(i), k2) && given_up(r.at(i + 1), k2) && (k2 != k ==> given_up(r.at(i + 1), k) == given_up(
            r.at(i),
            k,
        )),
        !(r.steps[i].act is Discard) ==> given_up(r.at(i + 1), k) == given_up(r.at(i), k),
{
    super::ld_last::lemma_sized(r, i);
    lemma_at(r, i);
    lemma_gone_one(r.at(i), r.steps[i].act, r.at(i + 1), k);
}

/// A space given up stays so; one that no step gives up is not.
pub proof fn lemma_gone_range(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
    ensures
        given_up(r.at(i), k) ==> given_up(r.at(j), k),
        (forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Discard)) ==> given_up(r.at(j), k) == given_up(r.at(i), k),
    decreases j - i,
{
    if i < j {
        lemma_gone_range(r, i, j - 1, k);
        lemma_gone_step(r, j - 1, k);
    }
}

/// Some space is given up between the steps.
pub open spec fn some_gone(r: LdRun, i: int, j: int) -> bool {
    exists|k: PacketKind| !given_up(r.at(i), k) && #[trigger] given_up(r.at(j), k)
}

/// The backoff over steps with no PTO.
pub proof fn lemma_backoff_range(r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Pto),
    ensures
        r.at(j).v.pto_count == if some_newly(r.steps, i, j) || some_gone(r, i, j) { 0 } else { r.at(i).v.pto_count },
    decreases j - i,
{
    if i < j {
        let m = j - 1;
        lemma_backoff_range(r, i, m);
        lemma_at(r, m);
        lemma_backoff_step(r.at(m), r.steps[m].act, r.at(j));
        assert forall|k: PacketKind| given_up(r.at(i), k) implies #[trigger] given_up(r.at(m), k) by {
            lemma_gone_range(r, i, m, k);
        }
        assert forall|k: PacketKind| given_up(r.at(m), k) implies #[trigger] given_up(r.at(j), k) by {
            lemma_gone_step(r, m, k);
        }
        if some_newly(r.steps, i, m) {
            let v = choose|v: int| i <= v < m && (#[trigger] r.steps[v]).act is Newly;
            assert(r.steps[v].act is Newly);
        }
        if some_gone(r, i, m) {
            let k = choose|k: PacketKind| !given_up(r.at(i), k) && #[trigger] given_up(r.at(m), k);
            assert(given_up(r.at(j), k));
        }
        match r.steps[m].act {
            LdAct::Newly { .. } => {},
            LdAct::Discard { k } => {
                lemma_gone_step(r, m, k);
                assert(!given_up(r.at(i), k) && given_up(r.at(j), k));
            },
            _ => {
                if some_gone(r, i, j) {
                    let k = choose|k: PacketKind| !given_up(r.at(i), k) && #[trigger] given_up(r.at(j), k);
                    lemma_gone_step(r, m, k);
                    assert(given_up(r.at(m), k));
                }
                if some_newly(r.steps, i, j) {
                    let v = choose|v: int| i <= v < j && (#[trigger] r.steps[v]).act is Newly;
                    assert(v < m);
                }
            },
        }
    }
}

/// How many PTOs expired between the steps.
pub open spec fn ptos(s: Seq<LdStep>, i: int, j: int) -> nat
    decreases j - i,
{
    if i >= j {
        0
    } else {
        ptos(s, i, j - 1) + if s[j - 1].act is Pto { 1nat } else { 0 }
    }
}

/// The backoff over steps that reset none.
pub proof fn lemma_backoff_calm(r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Newly) && !(r.steps[v].act is Discard),
        r.at(i).v.pto_count <= MAX_PTO_SHIFT,
    ensures
        r.at(j).v.pto_count == if r.at(i).v.pto_count + ptos(r.steps, i, j) < MAX_PTO_SHIFT {
            r.at(i).v.pto_count + ptos(r.steps, i, j)
        } else {
            MAX_PTO_SHIFT as int
        },
    decreases j - i,
{
    if i < j {
        lemma_backoff_calm(r, i, j - 1);
        lemma_at(r, j - 1);
        lemma_backoff_step(r.at(j - 1), r.steps[j - 1].act, r.at(j));
    }
}

// =====================================================================================================================
// An ACK resets the backoff just when it takes a packet
// =====================================================================================================================

/// Ranges that take no packet leave all in flight there.
proof fn lemma_empty_ranges(r: LdRun, i: int, j: int, k: PacketKind, pn: u64)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> (#[trigger] r.steps[v]).act is Acked && !takes(r.steps[v].act),
        exists|x: int| 0 <= x < r.at(i).fl[sp(k)].len() && (#[trigger] r.at(i).fl[sp(k)][x]).pn == pn,
    ensures
        exists|x: int| 0 <= x < r.at(j).fl[sp(k)].len() && (#[trigger] r.at(j).fl[sp(k)][x]).pn == pn,
    decreases j - i,
{
    if i < j {
        let m = j - 1;
        lemma_empty_ranges(r, i, m, k, pn);
        lemma_shaped(r, m);
        lemma_at(r, m);
        assert(r.steps[m].act is Acked && !takes(r.steps[m].act));
        lemma_empty_one(r.at(m), r.steps[m].act, r.at(j), k, pn);
    }
}

proof fn lemma_empty_one(a: LdState, act: LdAct, b: LdState, k: PacketKind, pn: u64)
    requires
        ld_step(a, act, b),
        shaped(a),
        act is Acked && !takes(act),
        exists|x: int| 0 <= x < a.fl[sp(k)].len() && (#[trigger] a.fl[sp(k)][x]).pn == pn,
    ensures
        exists|x: int| 0 <= x < b.fl[sp(k)].len() && (#[trigger] b.fl[sp(k)][x]).pn == pn,
{
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    let x = choose|x: int| 0 <= x < s.len() && (#[trigger] s[x]).pn == pn;
    match act {
        LdAct::Acked { k: k2, i, j, .. } => {
            if sp(k2) == sp(k) {
                assert(i == j);
                assert(t[x].pn == s[x].pn);
            } else {
                assert(t == s);
            }
        },
        _ => {},
    }
}

/// The steps of one frame.
#[verifier::spinoff_prover]
pub proof fn lemma_paired_ack(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, tp: AckTp)
    requires
        ld_ok(o),
        ld_acked(o, n, k, a, now, tp),
    ensures
        some_newly(n.steps, o.steps.len() as int, n.steps.len() as int) == some_taken(n.steps, o.steps.len() as int, n.steps.len() as int),
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Pto) && !(n.steps[v].act is Discard) && !(n.steps[v].act is Limited),
        timed(o.now_state()) ==> timed(n.now_state()),
{
    let t = clamped(now, o.now_state().clock);
    let q0 = lemma_told(o, n, k, a, t, tp);
    reveal(ld_ack);
    reveal(ld_ran);
    let (m, p) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now: t, q, mad: tp.mad })
        && did_one(o, m, LdAct::Named { k, largest: a.largest });
    let s = o.now_state();
    let (l, z) = (o.steps.len() as int, n.steps.len() as int);
    let cut = z - tail_len(s, k, a);
    assert(n.at(l + 1) == m.now_state() && n.at(l) == s && n.steps[l].act == LdAct::Named { k, largest: a.largest }) by {
        lemma_heard_one_grew(o, m, LdAct::Named { k, largest: a.largest });
        reveal(ld_by);
        lemma_before(o, m, n);
        lemma_grew_refl(o);
        lemma_grew_trans(o, m, n);
        lemma_before(o, o, n);
        lemma_steps_kept(o, m, n);
        assert(n.steps[l] == m.steps[l]);
    }
    lemma_shaped(n, l);
    lemma_at(n, l);
    assert(n.at(l + 1).fl == s.fl);
    assert forall|x: int| l + 1 <= x < z implies caused(LdCause::Ack { k, a, now: t, q: p, mad: tp.mad }, (#[trigger] n.steps[x]).act) by {
        reveal(ld_by);
    }
    assert forall|k2: PacketKind| timed(s) && !(sp(k2) == sp(k) && acks_new(s, k, a)) implies #[trigger] timed_in(n.now_state(), k2) by {
        assert(timed_in(s, k2));
        assert forall|v: int| l <= v < z implies !takes_in((#[trigger] n.steps[v]).act, k2) by {
            if v > l && !acks_new(s, k, a) {
                lemma_idle_ranges(n, l + 1, v, k, a, t, p, tp.mad);
            }
        }
        lemma_timed_range(n, l, z, k2);
    }
    if acks_new(s, k, a) {
        assert forall|k2: PacketKind| sp(k2) == sp(k) implies #[trigger] timed_in(n.now_state(), k2) by {
            let q = choose|q: u64| #[trigger] ended(n.steps, k, t, q);
            lemma_timed_on(n, z, k2);
        }
        let q = choose|q: u64| #[trigger] ended(n.steps, k, t, q);
        assert(n.steps[z - 3].act is Newly);
        assert(some_newly(n.steps, l, z));
        if !some_taken(n.steps, l, z) {
            assert forall|v: int| l + 1 <= v < cut implies (#[trigger] n.steps[v]).act is Acked && !takes(n.steps[v].act) by {}
            let x = choose|x: int| 0 <= x < s.fl[sp(k)].len() && ack_contains(a, (#[trigger] s.fl[sp(k)][x]).pn);
            assert(n.at(l + 1).fl[sp(k)][x].pn == s.fl[sp(k)][x].pn);
            lemma_empty_ranges(n, l + 1, cut, k, s.fl[sp(k)][x].pn);
        }
    } else {
        assert forall|v: int| l <= v < z implies !((#[trigger] n.steps[v]).act is Newly) by {}
        assert forall|v: int| l <= v < z implies !takes((#[trigger] n.steps[v]).act) by {
            if v > l {
                lemma_idle_ranges(n, l + 1, v, k, a, t, p, tp.mad);
            }
        }
    }
}

/// Of a frame that acknowledges nothing in flight, no range takes a packet.
proof fn lemma_idle_ranges(n: LdRun, i: int, v: int, k: PacketKind, a: SpecAck, t: u64, p: u64, mad: u64)
    requires
        ld_ok(n),
        0 <= i <= v < n.steps.len(),
        !acks_new(n.at(i), k, a),
        forall|x: int| i <= x <= v ==> (#[trigger] n.steps[x]).act is Acked && caused(LdCause::Ack { k, a, now: t, q: p, mad }, n.steps[x].act),
    ensures
        !takes(n.steps[v].act),
        n.at(v + 1).fl[sp(k)].len() > 0 ==> !acks_new(n.at(v + 1), k, a),
        !acks_new(n.at(v), k, a),
    decreases v - i,
{
    if v > i {
        lemma_idle_ranges(n, i, v - 1, k, a, t, p, mad);
    }
    lemma_shaped(n, v);
    lemma_at(n, v);
    assert(n.steps[v].act is Acked && caused(LdCause::Ack { k, a, now: t, q: p, mad }, n.steps[v].act));
    lemma_idle_range(n.at(v), n.steps[v].act, n.at(v + 1), k, a, LdCause::Ack { k, a, now: t, q: p, mad });
}

proof fn lemma_idle_range(s: LdState, act: LdAct, u: LdState, k: PacketKind, a: SpecAck, c: LdCause)
    requires
        ld_step(s, act, u),
        shaped(s),
        act is Acked,
        c is Ack && c->Ack_k == k && c->Ack_a == a,
        caused(c, act),
        !acks_new(s, k, a),
    ensures
        !takes(act),
        !acks_new(u, k, a),
{
    let f = s.fl[sp(k)];
    match act {
        LdAct::Acked { k: k2, lo, hi, i, j } => {
            if i < j {
                assert(lo <= f[i].pn <= hi);
                assert(ack_contains(a, f[i].pn));
            }
            let g = u.fl[sp(k)];
            assert forall|x: int| 0 <= x < g.len() implies !ack_contains(a, (#[trigger] g[x]).pn) by {
                assert(g[x].pn == f[x].pn);
            }
        },
        _ => {},
    }
}

/// `i`, `m`, `j`: both halves have it, so the whole does.
pub proof fn lemma_paired_cat(s: Seq<LdStep>, i: int, m: int, j: int)
    requires
        i <= m <= j,
        some_newly(s, i, m) == some_taken(s, i, m),
        some_newly(s, m, j) == some_taken(s, m, j),
    ensures
        some_newly(s, i, j) == some_taken(s, i, j),
{
    if some_newly(s, i, j) {
        let v = choose|v: int| i <= v < j && (#[trigger] s[v]).act is Newly;
        if v < m {
            assert(some_newly(s, i, m));
            let w = choose|w: int| i <= w < m && takes((#[trigger] s[w]).act);
            assert(takes(s[w].act));
        } else {
            assert(some_newly(s, m, j));
            let w = choose|w: int| m <= w < j && takes((#[trigger] s[w]).act);
            assert(takes(s[w].act));
        }
    }
    if some_taken(s, i, j) {
        let v = choose|v: int| i <= v < j && takes((#[trigger] s[v]).act);
        if v < m {
            assert(some_taken(s, i, m));
            let w = choose|w: int| i <= w < m && (#[trigger] s[w]).act is Newly;
            assert(s[w].act is Newly);
        } else {
            assert(some_taken(s, m, j));
            let w = choose|w: int| m <= w < j && (#[trigger] s[w]).act is Newly;
            assert(s[w].act is Newly);
        }
    }
}

/// What a stretch of heard steps has: no PTO, no end of the 1-RTT space, no mark on the window, and a reset of the backoff just when a packet was acknowledged.
#[verifier::opaque]
pub open spec fn paired(o: LdRun, n: LdRun) -> bool {
    let (i, j) = (o.steps.len() as int, n.steps.len() as int);
    &&& n.grew(o)
    &&& some_newly(n.steps, i, j) == some_taken(n.steps, i, j)
    &&& forall|v: int| i <= v < j ==> !((#[trigger] n.steps[v]).act is Pto) && n.steps[v].act != (LdAct::Discard { k: PacketKind::OneRtt }) && !(n.steps[v].act is Limited)
    &&& ld_ok(n) && timed(o.now_state()) ==> timed(n.now_state())
}

/// `timed` over steps that take no packet.
pub proof fn lemma_timed_idle(o: LdRun, n: LdRun)
    requires
        n.grew(o),
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> !takes((#[trigger] n.steps[v]).act),
    ensures
        ld_ok(n) && timed(o.now_state()) ==> timed(n.now_state()),
{
    if ld_ok(n) && timed(o.now_state()) {
        lemma_grew_refl(o);
        lemma_before(o, o, n);
        assert forall|k: PacketKind| #[trigger] timed_in(n.now_state(), k) by {
            assert(timed_in(o.now_state(), k));
            assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !takes_in((#[trigger] n.steps[v]).act, k) by {
                assert(!takes(n.steps[v].act));
            }
            lemma_timed_range(n, o.steps.len() as int, n.steps.len() as int, k);
        }
    }
}

pub proof fn lemma_paired_trans(a: LdRun, b: LdRun, c: LdRun)
    requires
        paired(a, b),
        paired(b, c),
    ensures
        paired(a, c),
{
    reveal(paired);
    lemma_grew_trans(a, b, c);
    lemma_steps_kept(a, b, c);
    let (i, m, j) = (a.steps.len() as int, b.steps.len() as int, c.steps.len() as int);
    assert(some_newly(c.steps, i, m) == some_newly(b.steps, i, m)) by {
        if some_newly(c.steps, i, m) {
            let v = choose|v: int| i <= v < m && (#[trigger] c.steps[v]).act is Newly;
            assert(b.steps[v].act is Newly);
        }
        if some_newly(b.steps, i, m) {
            let v = choose|v: int| i <= v < m && (#[trigger] b.steps[v]).act is Newly;
            assert(c.steps[v].act is Newly);
        }
    }
    assert(some_taken(c.steps, i, m) == some_taken(b.steps, i, m)) by {
        if some_taken(c.steps, i, m) {
            let v = choose|v: int| i <= v < m && takes((#[trigger] c.steps[v]).act);
            assert(takes(b.steps[v].act));
        }
        if some_taken(b.steps, i, m) {
            let v = choose|v: int| i <= v < m && takes((#[trigger] b.steps[v]).act);
            assert(takes(c.steps[v].act));
        }
    }
    lemma_paired_cat(c.steps, i, m, j);
    lemma_before(a, b, c);
    assert forall|v: int| i <= v < j implies !((#[trigger] c.steps[v]).act is Pto) && !(c.steps[v].act is Limited) && c.steps[v].act != (LdAct::Discard {
        k: PacketKind::OneRtt,
    }) by {
        if v < m {
            assert(c.steps[v] == b.steps[v]);
        }
    }
}

pub proof fn lemma_paired_idle(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
    ensures
        paired(o, n),
{
    lemma_idle_grew(o, n);
    reveal(paired);
    reveal(ld_idle);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies no_frames((#[trigger] n.steps[v]).act) by {}
    lemma_timed_idle(o, n);
}

pub proof fn lemma_paired_refl(o: LdRun)
    ensures
        paired(o, o),
{
    lemma_grew_refl(o);
    reveal(paired);
}

pub proof fn lemma_paired_pumped(o: LdRun, n: LdRun, mad: u64)
    requires
        pumped(o, n, mad, false),
    ensures
        paired(o, n),
{
    lemma_heard_one_grew(o, n, LdAct::Pump { mad, now: o.now_state().clock });
    lemma_timed_idle(o, n);
    reveal(paired);
}

proof fn lemma_paired_frame(o: LdRun, n: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: AckTp)
    requires
        ld_ok(o),
        ld_frame(o, n, x, now, tp),
    ensures
        paired(o, n),
        ld_ok(n),
{
    match x.1 {
        SpecFrame::Ack(a) => {
            lemma_paired_ack(o, n, x.0, a, now, tp);
            let q = lemma_told(o, n, x.0, a, clamped(now, o.now_state().clock), tp);
            reveal(paired);
        },
        SpecFrame::PathResponse(_) if n != o => {
            let q = choose|q: u64| #[trigger] did_one(o, n, LdAct::Reset { q });
            lemma_heard_one_grew(o, n, LdAct::Reset { q });
            lemma_timed_idle(o, n);
            reveal(paired);
            assert(n.steps.len() == o.steps.len() + 1);
        },
        _ => {
            lemma_grew_refl(o);
            reveal(paired);
        },
    }
}

/// A packet's frames.
#[verifier::spinoff_prover]
pub proof fn lemma_paired_frames(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_ok(o) && ld_ok(n),
        ld_frames(o, n, xs, now, tp),
    ensures
        paired(o, n),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_paired_idle(o, n);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_grew(o, a, xs.drop_last(), now, tp);
        lemma_frame_grew(a, b, xs.last(), now, tp);
        lemma_idle_grew(b, n);
        lemma_grew_trans(a, b, n);
        lemma_before(o, a, n);
        lemma_paired_frames(o, a, xs.drop_last(), now, tp);
        lemma_paired_frame(a, b, xs.last(), now, tp);
        lemma_paired_idle(b, n);
        lemma_paired_trans(o, a, b);
        lemma_paired_trans(o, b, n);
    }
}

// =====================================================================================================================
// The backoff over a call
// =====================================================================================================================

/// The Initial or the Handshake space is given up from `s` to `t`.
pub open spec fn some_early(s: LdState, t: LdState) -> bool {
    ||| given_up(t, PacketKind::Initial) && !given_up(s, PacketKind::Initial)
    ||| given_up(t, PacketKind::Handshake) && !given_up(s, PacketKind::Handshake)
}

proof fn lemma_kept_range(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> (#[trigger] r.steps[v]).act != (LdAct::Discard { k }),
    ensures
        given_up(r.at(j), k) == given_up(r.at(i), k),
    decreases j - i,
{
    if i < j {
        lemma_kept_range(r, i, j - 1, k);
        lemma_gone_step(r, j - 1, k);
    }
}

proof fn lemma_no_ptos(s: Seq<LdStep>, i: int, j: int)
    requires
        forall|v: int| i <= v < j ==> !((#[trigger] s[v]).act is Pto),
    ensures
        ptos(s, i, j) == 0,
    decreases j - i,
{
    if i < j {
        lemma_no_ptos(s, i, j - 1);
    }
}

/// Over a call that hears.
pub proof fn lemma_paired_count(o: LdRun, n: LdRun)
    requires
        ld_ok(n),
        paired(o, n),
    ensures
        ({
            let (i, j) = (o.steps.len() as int, n.steps.len() as int);
            &&& i <= j
            &&& ptos(n.steps, i, j) == 0
            &&& n.now_state().v.pto_count == if some_taken(n.steps, i, j) || some_early(o.now_state(), n.now_state()) {
                0
            } else {
                o.now_state().v.pto_count
            }
            &&& given_up(n.now_state(), PacketKind::OneRtt) == given_up(o.now_state(), PacketKind::OneRtt)
            &&& timed(o.now_state()) ==> timed(n.now_state())
        }),
{
    reveal(paired);
    lemma_grew_refl(o);
    lemma_before(o, o, n);
    let (i, j) = (o.steps.len() as int, n.steps.len() as int);
    lemma_no_ptos(n.steps, i, j);
    lemma_kept_range(n, i, j, PacketKind::OneRtt);
    lemma_backoff_range(n, i, j);
    if some_gone(n, i, j) {
        let k = choose|k: PacketKind| !given_up(n.at(i), k) && #[trigger] given_up(n.at(j), k);
        assert(!(k is OneRtt));
    }
    assert(some_early(o.now_state(), n.now_state()) ==> some_gone(n, i, j));
}

/// Over any other.
pub proof fn lemma_calm_count(o: LdRun, n: LdRun)
    requires
        ld_ok(n),
        super::ld_path::calm(o, n),
        o.now_state().v.pto_count <= MAX_PTO_SHIFT,
    ensures
        ({
            let (i, j) = (o.steps.len() as int, n.steps.len() as int);
            let c = o.now_state().v.pto_count + ptos(n.steps, i, j);
            &&& i <= j
            &&& !some_taken(n.steps, i, j)
            &&& n.now_state().v.pto_count == if c < MAX_PTO_SHIFT { c } else { MAX_PTO_SHIFT as int }
            &&& forall|k: PacketKind| #[trigger] given_up(n.now_state(), k) == given_up(o.now_state(), k)
            &&& timed(o.now_state()) ==> timed(n.now_state())
        }),
{
    reveal(super::ld_path::calm);
    lemma_grew_refl(o);
    lemma_before(o, o, n);
    let (i, j) = (o.steps.len() as int, n.steps.len() as int);
    lemma_backoff_calm(n, i, j);
    lemma_timed_idle(o, n);
    assert forall|k: PacketKind| #[trigger] given_up(n.now_state(), k) == given_up(o.now_state(), k) by {
        lemma_gone_range(n, i, j, k);
    }
}

proof fn lemma_backoff_up(r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Newly),
        r.at(i).v.pto_count <= MAX_PTO_SHIFT,
        forall|k: PacketKind| #[trigger] given_up(r.at(j), k) ==> given_up(r.at(i), k),
    ensures
        r.at(i).v.pto_count <= r.at(j).v.pto_count <= MAX_PTO_SHIFT,
    decreases j - i,
{
    if i < j {
        let m = j - 1;
        assert forall|k: PacketKind| #[trigger] given_up(r.at(m), k) implies given_up(r.at(i), k) by {
            lemma_gone_step(r, m, k);
            assert(given_up(r.at(j), k));
        }
        lemma_backoff_up(r, i, m);
        lemma_at(r, m);
        lemma_backoff_step(r.at(m), r.steps[m].act, r.at(j));
        if let LdAct::Discard { k } = r.steps[m].act {
            lemma_gone_step(r, m, k);
            lemma_gone_range(r, i, m, k);
            assert(given_up(r.at(j), k));
        }
    }
}

/// Over steps that no ACK makes, none of which gives up a space: the backoff gets no lower.
pub proof fn lemma_kept_backoff(o: LdRun, n: LdRun)
    requires
        ld_ok(n),
        n.grew(o),
        o.now_state().v.pto_count <= MAX_PTO_SHIFT,
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> !super::ld_named::by_ack((#[trigger] n.steps[v]).act) && n.steps[v].act != (
            LdAct::Discard { k: PacketKind::OneRtt }),
        !some_early(o.now_state(), n.now_state()),
    ensures
        o.now_state().v.pto_count <= n.now_state().v.pto_count,
{
    lemma_grew_refl(o);
    lemma_before(o, o, n);
    lemma_kept_range(n, o.steps.len() as int, n.steps.len() as int, PacketKind::OneRtt);
    lemma_backoff_up(n, o.steps.len() as int, n.steps.len() as int);
}

} // verus!
