//! Each step of loss recovery's history that an ACK frame decides belongs to that frame (RFC 9002 A.7): every frame taken has one step
//! `Named`, and what is acknowledged, sampled or reset between it and the next is what that frame causes. So a list of the ACK
//! frames a connection took tells which of them acknowledged a packet (`acked_by`).
use super::ld_frames::*;
use super::ld_heard::{did_one, ld_ack, ld_acked, pumped};
use super::ld_run::*;
use crate::ack::SpecAck;
use crate::api::ld_timer::LdEnv;
use crate::api::recovery::AckTp;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// The ACK frames of `xs`, each with its packet's space.
pub open spec fn acks(xs: Seq<(PacketKind, SpecFrame)>) -> Seq<(PacketKind, SpecAck)>
    decreases xs.len(),
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        match xs.last().1 {
            SpecFrame::Ack(a) => acks(xs.drop_last()).push((xs.last().0, a)),
            _ => acks(xs.drop_last()),
        }
    }
}

/// How many ACK frames the steps `s` have begun.
pub open spec fn nameds(s: Seq<LdStep>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        nameds(s.drop_last()) + if s.last().act is Named {
            1nat
        } else {
            0
        }
    }
}

/// A step that only an ACK frame causes.
pub open spec fn by_ack(act: LdAct) -> bool {
    act is Acked || act is Sample || act is Newly
}

pub open spec fn ack_did(x: (PacketKind, SpecAck), act: LdAct) -> bool {
    exists|now: u64, q: u64, mad: u64| #[trigger] caused(LdCause::Ack { k: x.0, a: x.1, now, q, mad }, act)
}

/// The history `r` took the ACK frames `ks`, one `Named` for each, and each step that an ACK frame causes is the latest's.
#[verifier::opaque]
pub open spec fn acked_by(r: LdRun, ks: Seq<(PacketKind, SpecAck)>) -> bool {
    &&& nameds(r.steps) == ks.len()
    &&& forall|i: int| 0 <= i < r.steps.len() && by_ack(#[trigger] r.steps[i].act) ==> {
        let c = nameds(r.steps.take(i)) as int;
        0 < c <= ks.len() && ack_did(ks[c - 1], r.steps[i].act)
    }
}

/// No fewer later; as many where no frame began between.
pub proof fn lemma_nameds_on(s: Seq<LdStep>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        nameds(s.take(i)) <= nameds(s.take(j)),
        (forall|x: int| i <= x < j ==> !((#[trigger] s[x]).act is Named)) ==> nameds(s.take(i)) == nameds(s.take(j)),
    decreases j - i,
{
    if i < j {
        lemma_nameds_on(s, i, j - 1);
        assert(s.take(j).drop_last() =~= s.take(j - 1));
        assert(s.take(j).last() == s[j - 1]);
    }
}

pub proof fn lemma_named_none(q: LdRun)
    requires
        q.steps.len() == 0,
    ensures
        acked_by(q, Seq::empty()),
{
    reveal(acked_by);
}

/// Steps that no ACK frame begins or causes.
pub proof fn lemma_named_quiet(o: LdRun, n: LdRun, ks: Seq<(PacketKind, SpecAck)>)
    requires
        acked_by(o, ks),
        n.grew(o),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Named) && !by_ack(n.steps[i].act),
    ensures
        acked_by(n, ks),
{
    reveal(acked_by);
    reveal(LdRun::grew);
    let m = o.steps.len() as int;
    let s = n.steps;
    assert(s.take(m) =~= o.steps);
    assert(s.take(s.len() as int) =~= s);
    lemma_nameds_on(s, m, s.len() as int);
    assert forall|i: int| 0 <= i < s.len() && by_ack(#[trigger] s[i].act) implies ({
        let c = nameds(s.take(i)) as int;
        0 < c <= ks.len() && ack_did(ks[c - 1], s[i].act)
    }) by {
        assert(s[i] == o.steps[i]);
        assert(s.take(i) =~= o.steps.take(i));
    }
}

pub proof fn lemma_named_idle(o: LdRun, n: LdRun, ks: Seq<(PacketKind, SpecAck)>)
    requires
        acked_by(o, ks),
        ld_idle(o, n),
    ensures
        acked_by(n, ks),
{
    reveal(ld_idle);
    assert(n.grew(o)) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, o.steps.len() as int) =~= n.steps.take(o.steps.len() as int));
    }
    lemma_named_quiet(o, n, ks);
}

pub proof fn lemma_named_one(o: LdRun, n: LdRun, act: LdAct, ks: Seq<(PacketKind, SpecAck)>)
    requires
        acked_by(o, ks),
        did_one(o, n, act),
        !(act is Named) && !by_ack(act),
    ensures
        acked_by(n, ks),
{
    super::ld_heard::lemma_heard_one_grew(o, n, act);
    lemma_named_quiet(o, n, ks);
}

pub proof fn lemma_named_pumped(o: LdRun, n: LdRun, mad: u64, closed: bool, ks: Seq<(PacketKind, SpecAck)>)
    requires
        acked_by(o, ks),
        pumped(o, n, mad, closed),
    ensures
        acked_by(n, ks),
{
    let m = choose|m: LdRun| #[trigger] did_one(o, m, LdAct::Pump { mad, now: o.now_state().clock })
        && (n == m || closed && did_one(m, n, LdAct::Discard { k: PacketKind::OneRtt }));
    lemma_named_one(o, m, LdAct::Pump { mad, now: o.now_state().clock }, ks);
    if n != m {
        lemma_named_one(m, n, LdAct::Discard { k: PacketKind::OneRtt }, ks);
    }
}

/// A timer's steps.
pub proof fn lemma_named_timed(o: LdRun, n: LdRun, e: LdEnv, t: u64, ks: Seq<(PacketKind, SpecAck)>)
    requires
        acked_by(o, ks),
        ld_by(o, n, LdCause::Timer { e, t }),
    ensures
        acked_by(n, ks),
{
    reveal(ld_by);
    lemma_named_quiet(o, n, ks);
}

/// A poll's.
pub proof fn lemma_named_sent(o: LdRun, n: LdRun, mad: u64, ks: Seq<(PacketKind, SpecAck)>, none: bool)
    requires
        acked_by(o, ks),
        ld_polled(o, n, mad, none),
    ensures
        acked_by(n, ks),
{
    reveal(ld_polled);
    lemma_named_quiet(o, n, ks);
}

/// An ACK frame's steps are its own first, and those it causes.
pub proof fn lemma_ack_acts(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, mad: u64)
    requires
        ld_ack(o, n, k, a, now, mad),
    ensures
        n.grew(o),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> (#[trigger] n.steps[i]).act is Named || n.steps[i].act is LossTime || n.steps[i].act is Lost
            || by_ack(n.steps[i].act),
        n.steps.len() > o.steps.len() && n.steps[o.steps.len() as int].act == (LdAct::Named { k, largest: a.largest }),
        forall|i: int| o.steps.len() < i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Named),
{
    reveal(ld_ack);
    reveal(ld_by);
    let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now, q, mad }) && did_one(o, m, LdAct::Named { k, largest: a.largest });
    super::ld_heard::lemma_heard_one_grew(o, m, LdAct::Named { k, largest: a.largest });
    super::ld_run::lemma_grew_trans(o, m, n);
    let l = o.steps.len() as int;
    assert(m.steps =~= o.steps.push(m.steps.last()));
    assert(n.steps.len() > l) by {
        reveal(LdRun::grew);
    }
    assert(n.steps[l] == m.steps[l]) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, l + 1)[l] == n.steps[l]);
    }
    assert forall|i: int| l < i < n.steps.len() implies !((#[trigger] n.steps[i]).act is Named) by {
        assert(caused(LdCause::Ack { k, a, now, q, mad }, n.steps[i].act));
    }
    assert forall|i: int| l <= i < n.steps.len() implies (#[trigger] n.steps[i]).act is Named || n.steps[i].act is LossTime || n.steps[i].act is Lost
        || by_ack(n.steps[i].act) by {
        if i > l {
            assert(caused(LdCause::Ack { k, a, now, q, mad }, n.steps[i].act));
        }
    }
}

/// One ACK frame.
#[verifier::spinoff_prover]
proof fn lemma_named_ack(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, mad: u64, ks: Seq<(PacketKind, SpecAck)>)
    requires
        acked_by(o, ks),
        ld_ack(o, n, k, a, now, mad),
    ensures
        acked_by(n, ks.push((k, a))),
{
    reveal(ld_ack);
    reveal(ld_by);
    let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now, q, mad }) && did_one(o, m, LdAct::Named { k, largest: a.largest });
    let (s, l) = (n.steps, o.steps.len() as int);
    let c = LdCause::Ack { k, a, now, q, mad };
    assert(m.steps =~= o.steps.push(m.steps.last()));
    assert(s.take(l + 1) =~= m.steps && s.len() > l) by {
        reveal(LdRun::grew);
        assert(s.subrange(0, l + 1) =~= s.take(l + 1));
    }
    assert(m.steps.drop_last() =~= o.steps);
    assert(s.take(l) =~= o.steps) by {
        assert(s.take(l) =~= s.take(l + 1).take(l));
        assert(m.steps.take(l) =~= o.steps);
    }
    assert(s.take(s.len() as int) =~= s);
    assert forall|x: int| l < x < s.len() implies !((#[trigger] s[x]).act is Named) by {
        assert(caused(c, s[x].act));
    }
    lemma_nameds_on(s, l + 1, s.len() as int);
    reveal(acked_by);
    let k2 = ks.push((k, a));
    assert forall|i: int| 0 <= i < s.len() && by_ack(#[trigger] s[i].act) implies ({
        let c = nameds(s.take(i)) as int;
        0 < c <= k2.len() && ack_did(k2[c - 1], s[i].act)
    }) by {
        if i < l {
            assert(s.take(l)[i] == s[i]);
            assert(s.take(i) =~= o.steps.take(i));
            assert(by_ack(o.steps[i].act));
            let c = nameds(o.steps.take(i)) as int;
            assert(k2[c - 1] == ks[c - 1]);
        } else if i == l {
            assert(s.take(l + 1)[l] == s[l]);
        } else {
            lemma_nameds_on(s, l + 1, i);
            assert(caused(c, s[i].act));
        }
    }
}

/// The frames `xs`, one after the other.
#[verifier::spinoff_prover]
pub proof fn lemma_named_frames(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp, ks: Seq<(PacketKind, SpecAck)>)
    requires
        acked_by(o, ks),
        ld_frames(o, n, xs, now, tp),
    ensures
        acked_by(n, ks + acks(xs)),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_named_idle(o, n, ks);
        assert(ks + acks(xs) =~= ks);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        let k2 = ks + acks(xs.drop_last());
        lemma_named_frames(o, a, xs.drop_last(), now, tp, ks);
        match xs.last().1 {
            SpecFrame::Ack(f) => {
                lemma_named_ack(a, b, xs.last().0, f, clamped(now, a.now_state().clock), tp.mad, k2);
                assert(k2.push((xs.last().0, f)) =~= ks + acks(xs));
            },
            SpecFrame::PathResponse(_) => if b != a {
                let q = choose|q: u64| #[trigger] did_one(a, b, LdAct::Reset { q });
                lemma_named_one(a, b, LdAct::Reset { q }, k2);
            },
            _ => {},
        }
        lemma_named_idle(b, n, ks + acks(xs));
    }
}

/// What the invariant gives of an acknowledged packet: the frame that names it, among the first `c` if no more than `c` began before.
pub proof fn lemma_named_at(r: LdRun, ks: Seq<(PacketKind, SpecAck)>, i: int, p: u64) -> (x: int)
    requires
        acked_by(r, ks),
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act matches LdAct::Acked { lo, hi, .. } && lo <= p <= hi,
    ensures
        0 <= x < ks.len(),
        x == nameds(r.steps.take(i)) - 1,
        ks[x].0 == r.steps[i].act->Acked_k,
        crate::ack::ack_contains(ks[x].1, p),
{
    reveal(acked_by);
    assert(by_ack(r.steps[i].act));
    let x = nameds(r.steps.take(i)) - 1;
    let (now, q, mad) = choose|now: u64, q: u64, mad: u64| #[trigger] caused(LdCause::Ack { k: ks[x].0, a: ks[x].1, now, q, mad }, r.steps[i].act);
    x
}

} // verus!
