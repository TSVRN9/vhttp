//! A connection that has numbered no packet: it has sent none, so an ACK frame names a packet never sent (RFC 9000 §13.1, "An endpoint
//! SHOULD treat receipt of an acknowledgment for a packet it did not send as a connection error of type PROTOCOL_VIOLATION"), and loss
//! recovery takes no step for it. What frames without a PATH_RESPONSE ran of its history is then what no frame decides.
use super::ld_after::{lemma_before, lemma_frames_grew, lemma_idle_grew};
use super::ld_frames::*;
use super::ld_heard::*;
use super::ld_run::*;
use crate::api::recovery::AckTp;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// No packet number was taken, in any space.
pub open spec fn unnumbered(s: LdState) -> bool {
    s.next[0] == 0 && s.next[1] == 0 && s.next[2] == 0
}

/// Nor does one such step.
proof fn lemma_step_next(a: LdState, act: LdAct, b: LdState)
    requires
        no_frames(act),
        ld_step(a, act, b),
    ensures
        b.next == a.next,
{
}

/// The states after `o`'s up to the `i`th have `o`'s numbers.
proof fn lemma_idle_at(o: LdRun, n: LdRun, i: int)
    requires
        o.first == n.first,
        o.steps.len() <= i <= n.steps.len(),
        n.steps.take(o.steps.len() as int) == o.steps,
        forall|k: int| o.steps.len() <= k < n.steps.len() ==> no_frames((#[trigger] n.steps[k]).act),
        ld_ok(n),
    ensures
        n.at(i).next == o.now_state().next,
    decreases i,
{
    if i > o.steps.len() {
        lemma_idle_at(o, n, i - 1);
        assert(ld_step(n.at(i - 1), n.steps[i - 1].act, n.steps[i - 1].to)) by {
            reveal(ld_ok);
        }
        assert(no_frames(n.steps[i - 1].act));
        lemma_step_next(n.at(i - 1), n.steps[i - 1].act, n.steps[i - 1].to);
    } else if i > 0 {
        assert(n.steps.take(o.steps.len() as int)[i - 1] == n.steps[i - 1]);
    }
}

/// Steps that no frame decides take no packet number.
pub proof fn lemma_idle_next(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
        ld_ok(n),
    ensures
        n.now_state().next == o.now_state().next,
{
    reveal(ld_idle);
    lemma_idle_at(o, n, n.steps.len() as int);
}

/// An ACK frame has no step to take then.
proof fn lemma_no_ack(a: LdRun, b: LdRun, k: PacketKind, x: (PacketKind, SpecFrame), now: u64, tp: AckTp)
    requires
        x.0 == k,
        x.1 is Ack,
        ld_frame(a, b, x, now, tp),
        unnumbered(a.now_state()),
        ld_ok(b),
    ensures
        false,
{
    let f = x.1->Ack_0;
    let t = clamped(now, a.now_state().clock);
    assert(ld_ack(a, b, k, f, t, tp.mad));
    reveal(ld_ack);
    let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, b, LdCause::Ack { k, a: f, now: t, q, mad: tp.mad }) && did_one(a, m, LdAct::Named { k, largest: f.largest });
    assert(m.grew(a)) by {
        reveal(LdRun::grew);
        assert(m.steps.subrange(0, a.steps.len() as int) =~= a.steps);
    }
    assert(b.grew(m)) by {
        reveal(ld_by);
    }
    lemma_before(a, m, b);
    reveal(ld_ok);
    let i = a.steps.len() as int;
    assert(m.steps[i].act == LdAct::Named { k, largest: f.largest });
    assert(m.at(i) == a.now_state()) by {
        if i > 0 {
            assert(m.steps[i - 1] == a.steps[i - 1]);
        }
    }
    assert(ld_step(m.at(i), m.steps[i].act, m.steps[i].to));
}

/// The frames `xs` of a connection that numbered no packet, none a PATH_RESPONSE, took no step that a frame decides.
pub proof fn lemma_unsent_frames(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]).1 is PathResponse),
        unnumbered(o.now_state()),
        ld_ok(n),
    ensures
        ld_idle(o, n),
        unnumbered(n.now_state()),
    decreases xs.len(),
{
    lemma_frames_grew(o, n, xs, now, tp);
    reveal_with_fuel(ld_frames, 1);
    if xs.len() > 0 {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_grew(o, a, xs.drop_last(), now, tp);
        lemma_idle_grew(b, n);
        assert(xs.last() == xs[xs.len() - 1]);
        lemma_frame_pre(a, b, n, xs.last(), now, tp);
        lemma_before(o, a, n);
        assert forall|i: int| 0 <= i < xs.drop_last().len() implies !((#[trigger] xs.drop_last()[i]).1 is PathResponse) by {
            assert(xs.drop_last()[i] == xs[i]);
        }
        lemma_unsent_frames(o, a, xs.drop_last(), now, tp);
        if xs.last().1 is Ack {
            lemma_before(a, b, n);
            lemma_no_ack(a, b, xs.last().0, xs.last(), now, tp);
        }
        assert(b == a);
        lemma_idle_cat(o, a, n);
    }
    lemma_idle_next(o, n);
}

/// The history that goes on from a frame's goes on from what came before the frame.
proof fn lemma_frame_pre(a: LdRun, b: LdRun, n: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: AckTp)
    requires
        ld_frame(a, b, x, now, tp),
        n.grew(b),
        !(x.1 is PathResponse),
    ensures
        b.grew(a),
        n.grew(a),
{
    super::ld_after::lemma_frame_grew(a, b, x, now, tp);
    lemma_grew_trans(a, b, n);
}

/// ... and so with the first few of them alone.
pub proof fn lemma_unsent_upto(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_upto(o, n, xs, now, tp),
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]).1 is PathResponse),
        unnumbered(o.now_state()),
        ld_ok(n),
    ensures
        ld_idle(o, n),
{
    reveal(ld_upto);
    let f = choose|f: int| 0 <= f <= xs.len() && ld_frames(o, n, #[trigger] xs.take(f), now, tp);
    let ys = xs.take(f);
    assert forall|i: int| 0 <= i < ys.len() implies !((#[trigger] ys[i]).1 is PathResponse) by {
        assert(ys[i] == xs[i]);
    }
    lemma_unsent_frames(o, n, ys, now, tp);
}

} // verus!
