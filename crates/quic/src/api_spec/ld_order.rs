//! What persistent congestion needs of a history besides its own steps (RFC 9002 §7.6.2): the packets sent, in the order of their times and
//! of each space's numbers (`lemma_sents_rise`); that no ACK frame's step hands the controller a packet (`lemma_frames_unpumped`); and what
//! holds at a step still holds at a later one that no frame made (`lemma_ripe`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_aloft::*;
use super::ld_cwnd::*;
use super::ld_fate::*;
use super::ld_floor::*;
use super::ld_frames::*;
use super::ld_gone::{given_up, lemma_gone_range};
use super::ld_heard::*;
use super::ld_path::no_answer;
use super::ld_persist::ordered;
use super::ld_run::*;
use super::ld_thm::*;
use super::ld_after::*;
use crate::ack::SpecAck;
use crate::api::recovery::*;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;

verus! {

proof fn lemma_next_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        a.next.len() == 3,
    ensures
        b.next.len() == 3,
        b.next[sp(k)] >= a.next[sp(k)],
        b.clock >= a.clock,
        act matches LdAct::Sent { k: j, r, .. } ==> b.clock == r.time && r.pn + 1 == b.next[sp(j)],
{
}

proof fn lemma_next_sized(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        r.at(i).next.len() == 3,
    decreases i,
{
    if i > 0 {
        lemma_next_sized(r, i - 1);
        lemma_at(r, i - 1);
        lemma_next_step(r.at(i - 1), r.steps[i - 1].act, r.at(i), PacketKind::Initial);
    }
}

/// A packet sent by step `i` left by its clock, and has a number below its space's next.
proof fn lemma_sents_under(r: LdRun, i: int, x: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        0 <= x < n_sent(r, i),
    ensures
        n_sent(r, i) <= sents(r.steps).len(),
        sents(r.steps)[x].1.time <= r.at(i).clock,
        sents(r.steps)[x].1.pn < r.at(i).next[sp(sents(r.steps)[x].0)],
    decreases i,
{
    lemma_sents_in(r, i, x);
    if i == 0 {
        assert(r.steps.take(0).len() == 0);
        reveal_with_fuel(sents, 1);
    } else {
        let j = i - 1;
        let k = sents(r.steps)[x].0;
        lemma_sents_take(r.steps, j);
        lemma_next_sized(r, j);
        lemma_at(r, j);
        lemma_next_step(r.at(j), r.steps[j].act, r.at(i), k);
        if x < n_sent(r, j) {
            lemma_sents_under(r, j, x);
        } else {
            assert(act_sent(r.steps[j].act)[x - n_sent(r, j)] == sents(r.steps)[x]);
        }
    }
}

/// Of two packets that the first `i` steps sent, the later one has no earlier time, and no smaller number if they are of one space.
pub proof fn lemma_sents_rise(r: LdRun, i: int, p: int, q: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        0 <= p <= q < n_sent(r, i),
    ensures
        n_sent(r, i) <= sents(r.steps).len(),
        sents(r.steps)[p].1.time <= sents(r.steps)[q].1.time,
        sents(r.steps)[p].0 == sents(r.steps)[q].0 ==> sents(r.steps)[p].1.pn <= sents(r.steps)[q].1.pn,
    decreases i,
{
    lemma_sents_in(r, i, q);
    if i == 0 {
        assert(r.steps.take(0).len() == 0);
        reveal_with_fuel(sents, 1);
    } else if p < q {
        let j = i - 1;
        lemma_sents_take(r.steps, j);
        if q < n_sent(r, j) {
            lemma_sents_rise(r, j, p, q);
        } else {
            let (k, s) = sents(r.steps)[q];
            assert(act_sent(r.steps[j].act)[q - n_sent(r, j)] == (k, s));
            lemma_sents_under(r, j, p);
            lemma_at(r, j);
            assert(r.at(j).clock <= s.time && s.pn + 1 == r.at(j).next[sp(k)]);
        }
    }
}

// ---- no controller step ----------------------------------------------------------------------------------------------------

/// The steps after `o` hand the controller no packet.
pub open spec fn unpumped(o: LdRun, n: LdRun) -> bool {
    forall|v: int| o.steps.len() <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Pump)
}

pub proof fn lemma_unpumped_cat(a: LdRun, b: LdRun, c: LdRun)
    requires
        b.grew(a),
        c.grew(b),
        unpumped(a, b),
        unpumped(b, c),
    ensures
        unpumped(a, c),
{
    reveal(LdRun::grew);
    assert forall|v: int| a.steps.len() <= v < c.steps.len() implies !((#[trigger] c.steps[v]).act is Pump) by {
        if v < b.steps.len() {
            assert(c.steps.subrange(0, b.steps.len() as int)[v] == b.steps[v]);
        }
    }
}

pub proof fn lemma_idle_unpumped(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
    ensures
        n.grew(o),
        unpumped(o, n),
{
    lemma_idle_grew(o, n);
    reveal(ld_idle);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Pump) by {
        assert(no_frames(n.steps[v].act));
    }
}

proof fn lemma_one_unpumped(o: LdRun, n: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: AckTp)
    requires
        ld_frame(o, n, x, now, tp),
    ensures
        n.grew(o),
        unpumped(o, n),
{
    lemma_frame_grew(o, n, x, now, tp);
    match x.1 {
        SpecFrame::Ack(a) => {
            reveal(ld_ack);
            reveal(ld_by);
            let t = clamped(now, o.now_state().clock);
            let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k: x.0, a, now: t, q, mad: tp.mad })
                && did_one(o, m, LdAct::Named { k: x.0, largest: a.largest });
            lemma_heard_one_grew(o, m, LdAct::Named { k: x.0, largest: a.largest });
            assert(unpumped(m, n)) by {
                assert forall|v: int| m.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Pump) by {
                    assert(caused(LdCause::Ack { k: x.0, a, now: t, q, mad: tp.mad }, n.steps[v].act));
                }
            }
            lemma_unpumped_cat(o, m, n);
        },
        _ => {},
    }
}

/// Frames hand it none.
pub proof fn lemma_frames_unpumped(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
    ensures
        n.grew(o),
        unpumped(o, n),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_idle_unpumped(o, n);
    } else {
        let ys = xs.drop_last();
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, ys, now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_unpumped(o, a, ys, now, tp);
        lemma_one_unpumped(a, b, xs.last(), now, tp);
        lemma_idle_unpumped(b, n);
        lemma_grew_trans(o, a, b);
        lemma_unpumped_cat(o, a, b);
        lemma_grew_trans(o, b, n);
        lemma_unpumped_cat(o, b, n);
    }
}

// ---- a step that no frame made ---------------------------------------------------------------------------------------------

/// The floors of the history `o`, and the order of its spaces, are those of step `v` of `r`, which went on from it by no ACK frame.
pub proof fn lemma_ripe(o: LdRun, r: LdRun, v: int)
    requires
        ld_ok(r),
        r.grew(o),
        floors(o),
        ordered(o.now_state()),
        o.steps.len() <= v <= r.steps.len(),
        forall|n: int| o.steps.len() <= n < v ==> !((#[trigger] r.steps[n]).act is Named) && !(r.steps[n].act is Acked),
    ensures
        floored(r, v),
        forall|k: PacketKind| #[trigger] stamped(r, v, k),
        ordered(r.at(v)),
{
    let i = o.steps.len() as int;
    lemma_floors_cut(o, r, v);
    assert forall|k: PacketKind, j: PacketKind| sp(k) < sp(j) && (#[trigger] r.at(v).la[sp(j)]) is Some implies #[trigger] given_up(r.at(v), k) by {
        assert(r.at(v).la[sp(j)] == o.now_state().la[sp(j)]);
        assert(given_up(o.now_state(), k));
        lemma_gone_range(r, i, v, k);
    }
}

} // verus!
