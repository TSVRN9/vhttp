//! When a loss is declared that no ACK frame brought: at the time of the timeout that found it (`lost_by`; RFC 9002 §6.1.2, A.9), or to make
//! room for a probe, which only a PTO owes (`lemma_owed`; §6.2.4). And a packet in flight is known by its number (`lemma_sent_apart`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_fate::*;
use super::ld_heard::{did_one, pumped};
use super::ld_rtt::lemma_steps_kept;
use super::ld_run::*;
use super::ld_thm::*;
use crate::api::ld_timer::{rfc_pto_time_and_space, LdEnv};
use crate::api::recovery::*;
use crate::payload::PacketKind;

verus! {

/// The steps of `n` from the `i`th on declare nothing lost at a time after `t`.
#[verifier::opaque]
pub open spec fn lost_by(n: LdRun, i: int, t: u64) -> bool {
    forall|v: int| i <= v < n.steps.len() ==> ((#[trigger] n.steps[v]).act matches LdAct::Lost { now, .. } ==> now <= t)
}

pub proof fn lemma_late_none(n: LdRun, i: int, t: u64)
    requires
        n.steps.len() <= i,
    ensures
        lost_by(n, i, t),
{
    reveal(lost_by);
}

pub proof fn lemma_late_trans(a: LdRun, b: LdRun, c: LdRun, t: u64)
    requires
        b.grew(a),
        c.grew(b),
        lost_by(b, a.steps.len() as int, t),
        lost_by(c, b.steps.len() as int, t),
    ensures
        lost_by(c, a.steps.len() as int, t),
{
    reveal(lost_by);
    lemma_steps_kept(a, b, c);
    assert forall|v: int| a.steps.len() <= v < c.steps.len() implies ((#[trigger] c.steps[v]).act matches LdAct::Lost { now, .. } ==> now <= t) by {
        if v < b.steps.len() {
            assert(c.steps[v] == b.steps[v]);
        }
    }
}

pub proof fn lemma_late_timed(o: LdRun, n: LdRun, e: LdEnv, t: u64)
    requires
        ld_by(o, n, LdCause::Timer { e, t }),
    ensures
        lost_by(n, o.steps.len() as int, t),
{
    reveal(lost_by);
    reveal(ld_by);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies ((#[trigger] n.steps[v]).act matches LdAct::Lost { now, .. } ==> now <= t) by {
        assert(caused(LdCause::Timer { e, t }, n.steps[v].act));
    }
}

pub proof fn lemma_late_sent(o: LdRun, n: LdRun, mad: u64, t: u64, none: bool)
    requires
        ld_polled(o, n, mad, none),
    ensures
        lost_by(n, o.steps.len() as int, t),
{
    reveal(lost_by);
    reveal(ld_polled);
}

/// The steps of `n` from the `i`th on declare nothing lost, give nothing up and mark no window.
#[verifier::opaque]
pub open spec fn lossless(n: LdRun, i: int) -> bool {
    forall|v: int| i <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Lost) && !(n.steps[v].act is Evicted) && !(n.steps[v].act is Limited)
}

pub proof fn lemma_lossless_none(n: LdRun, i: int)
    requires
        n.steps.len() <= i,
    ensures
        lossless(n, i),
{
    reveal(lossless);
}

pub proof fn lemma_lossless_pumped(o: LdRun, n: LdRun, mad: u64)
    requires
        pumped(o, n, mad, false),
    ensures
        lossless(n, o.steps.len() as int),
{
    reveal(lossless);
    super::ld_heard::lemma_heard_one_grew(o, n, LdAct::Pump { mad, now: o.now_state().clock });
}

/// No PTO expired among the steps of `n` from the `i`th on.
#[verifier::opaque]
pub open spec fn unfired(n: LdRun, i: int) -> bool {
    forall|v: int| i <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Pto)
}

pub proof fn lemma_unfired_none(n: LdRun, i: int)
    requires
        n.steps.len() <= i,
    ensures
        unfired(n, i),
{
    reveal(unfired);
}

pub proof fn lemma_unfired_trans(a: LdRun, b: LdRun, c: LdRun)
    requires
        b.grew(a),
        c.grew(b),
        unfired(b, a.steps.len() as int),
        unfired(c, b.steps.len() as int),
    ensures
        unfired(c, a.steps.len() as int),
{
    reveal(unfired);
    lemma_steps_kept(a, b, c);
    assert forall|v: int| a.steps.len() <= v < c.steps.len() implies !((#[trigger] c.steps[v]).act is Pto) by {
        if v < b.steps.len() {
            assert(c.steps[v] == b.steps[v]);
        }
    }
}

/// A poll's steps let none expire.
pub proof fn lemma_unfired_sent(o: LdRun, n: LdRun, mad: u64, none: bool)
    requires
        ld_polled(o, n, mad, none),
    ensures
        unfired(n, o.steps.len() as int),
{
    reveal(unfired);
    reveal(ld_polled);
}

/// The controller's steps of `n` from the `i`th on went by the peer's max_ack_delay `mad` (RFC 9002 §7.6.1).
#[verifier::opaque]
pub open spec fn mads_by(n: LdRun, i: int, mad: u64) -> bool {
    forall|v: int| i <= v < n.steps.len() ==> ((#[trigger] n.steps[v]).act matches LdAct::Pump { mad: m, .. } ==> m == mad)
}

pub proof fn lemma_mads_none(n: LdRun, i: int, mad: u64)
    requires
        n.steps.len() <= i,
    ensures
        mads_by(n, i, mad),
{
    reveal(mads_by);
}

pub proof fn lemma_mads_trans(a: LdRun, b: LdRun, c: LdRun, mad: u64)
    requires
        b.grew(a),
        c.grew(b),
        mads_by(b, a.steps.len() as int, mad),
        mads_by(c, b.steps.len() as int, mad),
    ensures
        mads_by(c, a.steps.len() as int, mad),
{
    reveal(mads_by);
    lemma_steps_kept(a, b, c);
    assert forall|v: int| a.steps.len() <= v < c.steps.len() implies ((#[trigger] c.steps[v]).act matches LdAct::Pump { mad: m, .. } ==> m == mad) by {
        if v < b.steps.len() {
            assert(c.steps[v] == b.steps[v]);
        }
    }
}

pub proof fn lemma_mads_sent(o: LdRun, n: LdRun, mad: u64, none: bool)
    requires
        ld_polled(o, n, mad, none),
    ensures
        mads_by(n, o.steps.len() as int, mad),
{
    reveal(mads_by);
    reveal(ld_polled);
}

pub proof fn lemma_mads_timed(o: LdRun, n: LdRun, e: LdEnv, t: u64, mad: u64)
    requires
        ld_by(o, n, LdCause::Timer { e, t }),
    ensures
        mads_by(n, o.steps.len() as int, mad),
{
    reveal(mads_by);
    reveal(ld_by);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies ((#[trigger] n.steps[v]).act matches LdAct::Pump { mad: m, .. } ==> m == mad) by {
        assert(caused(LdCause::Timer { e, t }, n.steps[v].act));
    }
}

pub proof fn lemma_mads_pumped(o: LdRun, n: LdRun, mad: u64)
    requires
        pumped(o, n, mad, false),
    ensures
        mads_by(n, o.steps.len() as int, mad),
{
    reveal(mads_by);
    super::ld_heard::lemma_heard_one_grew(o, n, LdAct::Pump { mad, now: o.now_state().clock });
}

/// A space with a packet in flight is not given up.
pub proof fn lemma_flight_live(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        r.at(i).fl[sp(k)].len() > 0,
    ensures
        !super::ld_gone::given_up(r.at(i), k),
{
    let s = r.at(i);
    assert(ld_fit(s)) by {
        reveal(ld_ok);
        if i > 0 {
            assert(ld_fit(r.steps[i - 1].to));
        } else {
            lemma_ld_init_fit(r.first);
        }
    }
    reveal(ld_fit);
    assert(crate::rec_link::store_link(s.v, k, s.fl[sp(k)]));
}

/// The step that sent the `x`th packet in flight.
pub proof fn lemma_sent_step(r: LdRun, j: int, x: int) -> (i: int)
    requires
        0 <= j <= r.steps.len(),
        0 <= x < sents(r.steps.take(j)).len(),
    ensures
        sent_at(r, i, sents(r.steps.take(j))[x].0, sents(r.steps.take(j))[x].1),
        0 <= i < j,
        sents(r.steps.take(i)).len() == x,
    decreases j,
{
    if j == 0 {
        assert(r.steps.take(0).len() == 0);
        reveal_with_fuel(sents, 1);
        0
    } else {
        lemma_sents_take(r.steps, j - 1);
        let ys = sents(r.steps.take(j - 1));
        if x < ys.len() {
            lemma_sent_step(r, j - 1, x)
        } else {
            j - 1
        }
    }
}

/// One number, one packet in flight.
pub proof fn lemma_sent_apart(r: LdRun, x: int, y: int)
    requires
        ld_ok(r),
        0 <= x < sents(r.steps).len(),
        0 <= y < sents(r.steps).len(),
        sents(r.steps)[x].0 == sents(r.steps)[y].0,
        sents(r.steps)[x].1.pn == sents(r.steps)[y].1.pn,
    ensures
        x == y,
{
    let n = r.steps.len() as int;
    assert(r.steps.take(n) =~= r.steps);
    let (i, j) = (lemma_sent_step(r, n, x), lemma_sent_step(r, n, y));
    let (p, q) = (sents(r.steps)[x], sents(r.steps)[y]);
    if i < j {
        theorem_sent_once(r, i, j, p.0, p.1, q.1);
    } else if j < i {
        theorem_sent_once(r, j, i, p.0, q.1, p.1);
    }
}

/// What makes a space owe a probe: it did already and sent none, or a PTO expired, of it or with a packet of it in flight (RFC 9002 §6.2.4). A
/// space that owes one is in use.
pub proof fn lemma_owed(r: LdRun, i: int, x: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        0 <= x < 3,
        r.at(i + 1).v.probes_owed[x] > 0,
    ensures
        r.at(i + 1).v.space_gen[x] == 0,
        !(r.steps[i].act is Pto) ==> r.at(i).v.probes_owed[x] > 0 && !(r.steps[i].act matches LdAct::Sent { k, r: f, .. } && sp(k) == x && !f.path_datagram),
        r.steps[i].act matches LdAct::Pto { e, .. } ==> r.at(i).v.probes_owed[x] > 0 || r.at(i).fl[x].len() > 0 || (rfc_pto_time_and_space(r.at(i).v, e) matches Some(y)
            && sp(y.1) == x),
{
    lemma_at(r, i);
    super::ld_fate::lemma_fit(r, i);
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    assert(ld_fit(a)) by {
        reveal(ld_ok);
        if i > 0 {
            assert(ld_fit(r.steps[i - 1].to));
        } else {
            lemma_ld_init_fit(r.first);
        }
    }
    reveal(ld_fit);
    if act is Pto {
        let k = if x == 0 {
            PacketKind::Initial
        } else if x == 1 {
            PacketKind::Handshake
        } else {
            PacketKind::OneRtt
        };
        assert(sp(k) == x);
        assert(crate::rec_link::store_link(a.v, k, a.fl[sp(k)]));
    }
    lemma_owed_step(a, act, b, x);
}

#[verifier::spinoff_prover]
proof fn lemma_owed_step(a: LdState, act: LdAct, b: LdState, x: int)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        rec_inv(b.v),
        0 <= x < 3,
        b.v.probes_owed[x] > 0,
        act is Pto ==> (a.fl[x].len() == 0 ==> !(a.v.space_count[x] > 0 && a.v.space_count[x] > bl_count(a.v, if x == 0 {
            PacketKind::Initial
        } else if x == 1 {
            PacketKind::Handshake
        } else {
            PacketKind::OneRtt
        }))),
    ensures
        b.v.space_gen[x] == 0,
        !(act is Pto) ==> a.v.probes_owed[x] > 0 && !(act matches LdAct::Sent { k, r: f, .. } && sp(k) == x && !f.path_datagram),
        act matches LdAct::Pto { e, .. } ==> a.v.probes_owed[x] > 0 || a.fl[x].len() > 0 || (rfc_pto_time_and_space(a.v, e) matches Some(y) && sp(y.1) == x),
{
}

/// A packet is given up only while a probe is owed.
pub proof fn lemma_evicted_owed(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act is Evicted,
    ensures
        probe_owed(r.at(i).v),
{
    lemma_at(r, i);
}

} // verus!
