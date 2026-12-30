//! What a received datagram does to the history of loss recovery (`ld_run`): each of its events is a step of it, and an
//! ACK frame's steps are that frame's (RFC 9002 A.7).
use super::ld_run::*;
use crate::ack::{ack_contains, SpecAck};
use crate::api::recovery::{ack_delay_us, sp, AckTp};
use crate::api_spec::conn_api::{SpecRecord, SpecRecovery};
use crate::conn::{lemma_rx_rec_steps_unfold, rx_frame, rx_paths_ok, rx_rec_chain, rx_rec_ev_ok, rx_rec_steps, RecSt, RxPaths, RxRecEv, RxRecReq};
use crate::datagram::{PathId, SpecPlain};
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// The history went on from `o` to `n` by the one step `act`.
pub open spec fn did_one(o: LdRun, n: LdRun, act: LdAct) -> bool {
    n.steps.len() > 0 && n == o.then(act, n.steps.last().to) && ok_kept(o, n)
}

/// One detected packet declared, or a discarded one freed; then, only on a `closed` connection, the 1-RTT space may be
/// discarded.
pub open spec fn pumped(o: LdRun, n: LdRun, mad: u64, closed: bool) -> bool {
    exists|m: LdRun| #[trigger] did_one(o, m, LdAct::Pump { mad, now: o.now_state().clock })
        && (n == m || closed && did_one(m, n, LdAct::Discard { k: PacketKind::OneRtt }))
}

/// The ACK frame `a` of space `k` processed at `now`, the peer's `mad`, took the history from `o` to `n`: first its
/// Largest Acknowledged, once, then only what the frame causes, and no packet in flight that it acknowledges is left.
#[verifier::opaque]
pub open spec fn ld_ack(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, mad: u64) -> bool {
    &&& exists|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now, q, mad }) && did_one(o, m, LdAct::Named { k, largest: a.largest })
    &&& forall|x: int| 0 <= x < n.now_state().fl[sp(k)].len() ==> !ack_contains(a, (#[trigger] n.now_state().fl[sp(k)][x]).pn)
}

/// The loss pass of space `k` at `now`, by path `q`'s time threshold, then its loss time, led from `o` to `n`.
pub open spec fn passed(o: LdRun, n: LdRun, k: PacketKind, now: u64, q: PathId) -> bool {
    let i = o.steps.len() as int;
    &&& n.steps.len() == i + 2
    &&& n.steps.take(i) == o.steps
    &&& n.steps[i].act matches LdAct::Lost { k: k2, now: t, q: q2, .. } && k2 == k && t == now && q2 == q
    &&& n.steps[i + 1].act == LdAct::LossTime { k, q }
}

/// The steps `s` end with the PTO backoff's reset, the loss pass and the loss time of space `k` (RFC 9002 A.7).
pub open spec fn ended(s: Seq<LdStep>, k: PacketKind, now: u64, q: PathId) -> bool {
    let i = s.len() - 3;
    &&& i >= 0
    &&& s[i].act == LdAct::Newly { k, now }
    &&& s[i + 1].act matches LdAct::Lost { k: k2, now: t, q: q2, .. } && k2 == k && t == now && q2 == q
    &&& s[i + 2].act == LdAct::LossTime { k, q }
}

/// Step `i` of `s` is the RTT sample of the ACK frame `a`: its Largest Acknowledged's, less the delay it reports. That packet
/// was sent at `of.0`, on path `of.1`, in its epoch `of.2`.
pub open spec fn sampled(s: Seq<LdStep>, i: int, k: PacketKind, a: SpecAck, now: u64, tp: AckTp, of: (u64, PathId, u32)) -> bool {
    0 <= i < s.len() && (s[i].act matches LdAct::Sample { k: k2, r, ack_delay, mad, now: t } && k2 == k && r.pn == a.largest
        && (r.time, r.path, r.epoch) == of
        && ack_delay == ack_delay_us(a.delay, tp.exp) && mad == tp.mad && t == now)
}

/// The frame acknowledges a packet of space `k` in flight.
pub open spec fn acks_new(s: LdState, k: PacketKind, a: SpecAck) -> bool {
    exists|x: int| 0 <= x < s.fl[sp(k)].len() && ack_contains(a, (#[trigger] s.fl[sp(k)][x]).pn)
}

/// Its Largest Acknowledged is in flight, sent in its path's current epoch (RFC 9000 §9.4).
pub open spec fn sample_due(s: LdState, k: PacketKind, a: SpecAck) -> bool {
    exists|x: int| 0 <= x < s.fl[sp(k)].len() && (#[trigger] s.fl[sp(k)][x]).pn == a.largest
        && s.fl[sp(k)][x].epoch == s.v.cc[s.fl[sp(k)][x].path].epoch
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-5.1
//# An endpoint generates an RTT sample on receiving an ACK frame that
//# meets the following two conditions:
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO backoff factor is reset when an acknowledgment is received,
//# except in the following case.
/// What the frame `a` obliges: once it acknowledges a packet in flight, the RTT sample if one is due, the PTO backoff's
/// reset, then the packets §6.1 names declared lost and the loss time set. Before these its ranges are taken, and nothing else
/// is done: at most one sample, and one loss pass. The ranges take every packet in flight that the frame acknowledges, so the
/// loss pass finds none of them.
#[verifier::opaque]
pub open spec fn ld_ran(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, tp: AckTp) -> bool {
    &&& acks_new(o.now_state(), k, a) ==> {
        &&& exists|q: u64| #[trigger] ended(n.steps, k, now, q)
        &&& sample_due(o.now_state(), k, a) ==> forall|x: int| 0 <= x < o.now_state().fl[sp(k)].len() && (#[trigger] o.now_state().fl[sp(k)][x]).pn
            == a.largest ==> sampled(n.steps, n.steps.len() - 4, k, a, now, tp, sent_as(o.now_state().fl[sp(k)][x]))
    }
    &&& only_ranges(n.steps, (o.steps.len() + 1) as int, n.steps.len() - tail_len(o.now_state(), k, a))
    &&& none_left(n.at(n.steps.len() - tail_len(o.now_state(), k, a)), k, a)
}

/// No packet in flight in space `k` is one the frame `a` acknowledges.
pub open spec fn none_left(s: LdState, k: PacketKind, a: SpecAck) -> bool {
    forall|x: int| 0 <= x < s.fl[sp(k)].len() ==> !ack_contains(a, (#[trigger] s.fl[sp(k)][x]).pn)
}

/// When, on which path and in which of its epochs `r` was sent.
pub open spec fn sent_as(r: SpecRecord) -> (u64, PathId, u32) {
    (r.time, r.path, r.epoch)
}

/// How many steps follow the ranges of the frame `a`: the sample if one is due, the backoff's reset, the loss pass, the loss time.
pub open spec fn tail_len(s: LdState, k: PacketKind, a: SpecAck) -> int {
    if !acks_new(s, k, a) { 0 } else if sample_due(s, k, a) { 4 } else { 3 }
}

/// Steps `[i, j)` of `s` each take a range of an ACK frame.
pub open spec fn only_ranges(s: Seq<LdStep>, i: int, j: int) -> bool {
    &&& 0 <= i <= j <= s.len()
    &&& forall|x: int| i <= x < j ==> (#[trigger] s[x]).act is Acked
}

/// The history went on from `o` to `n` by ranges alone, if by any.
#[verifier::opaque]
pub open spec fn ranges_on(o: LdRun, n: LdRun) -> bool {
    n.grew(o) && only_ranges(n.steps, o.steps.len() as int, n.steps.len() as int)
}

pub proof fn lemma_ranges_one(o: LdRun, n: LdRun, act: LdAct)
    requires
        did_one(o, n, act),
        act is Acked,
    ensures
        ranges_on(o, n),
{
    reveal(ranges_on);
    lemma_heard_one_grew(o, n, act);
}

pub proof fn lemma_ranges_cat(a: LdRun, b: LdRun, c: LdRun)
    requires
        ranges_on(a, b),
        ranges_on(b, c),
    ensures
        ranges_on(a, c),
{
    reveal(ranges_on);
    reveal(LdRun::grew);
    lemma_grew_trans(a, b, c);
    assert forall|x: int| a.steps.len() <= x < c.steps.len() implies (#[trigger] c.steps[x]).act is Acked by {
        if x < b.steps.len() {
            assert(c.steps.subrange(0, b.steps.len() as int)[x] == b.steps[x]);
        }
    }
}

/// A frame's steps: `o` to `m` its Largest Acknowledged, `m` to `r` its ranges, `r` to `n` what follows them, `d` steps.
pub proof fn lemma_only_ranges(o: LdRun, m: LdRun, r: LdRun, n: LdRun, act: LdAct, d: int)
    requires
        did_one(o, m, act),
        ranges_on(m, r),
        n.grew(r),
        n.steps.len() == r.steps.len() + d,
    ensures
        only_ranges(n.steps, (o.steps.len() + 1) as int, n.steps.len() - d),
{
    reveal(ranges_on);
    reveal(LdRun::grew);
    assert forall|x: int| o.steps.len() + 1 <= x < n.steps.len() - d implies (#[trigger] n.steps[x]).act is Acked by {
        assert(n.steps.subrange(0, r.steps.len() as int)[x] == r.steps[x]);
    }
}

/// Space `k`'s keys are not discarded; the 1-RTT keys never are while the connection is open.
pub open spec fn space_kept(o: LdRun, k: PacketKind) -> bool {
    k is OneRtt || o.now_state().v.space_gen[sp(k)] == 0
}

/// `ld_ack` and `ld_ran` at the call's time `now`, or at the latest send's if the clock went back.
pub open spec fn ld_acked(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, tp: AckTp) -> bool {
    let t = clamped(now, o.now_state().clock);
    ld_ack(o, n, k, a, t, tp.mad) && ld_ran(o, n, k, a, t, tp)
}

/// `act`, if it reads a path's time threshold, reads `q`'s.
pub open spec fn act_on(act: LdAct, q: PathId) -> bool {
    match act {
        LdAct::Lost { q: q2, .. } => q2 == q,
        LdAct::LossTime { q: q2, .. } => q2 == q,
        _ => true,
    }
}

/// Every loss pass and loss time from `o` to `n` is by path `q`'s time threshold.
pub open spec fn ld_on(o: LdRun, n: LdRun, q: PathId) -> bool {
    forall|x: int| o.steps.len() <= x < n.steps.len() ==> act_on((#[trigger] n.steps[x]).act, q)
}

/// A frame processed with `q` active: its first step, then only what it causes.
pub proof fn lemma_ld_on(o: LdRun, m: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, q: PathId, mad: u64)
    requires
        did_one(o, m, LdAct::Named { k, largest: a.largest }),
        ld_by(m, n, LdCause::Ack { k, a, now, q, mad }),
    ensures
        ld_on(o, n, q),
{
    reveal(ld_by);
    reveal(LdRun::grew);
    assert forall|x: int| o.steps.len() <= x < n.steps.len() implies act_on((#[trigger] n.steps[x]).act, q) by {
        assert(n.steps.subrange(0, m.steps.len() as int)[x] == m.steps[x] || x >= m.steps.len());
        if x >= m.steps.len() {
            assert(caused(LdCause::Ack { k, a, now, q, mad }, n.steps[x].act));
        }
    }
}

/// An ACK whose processing ran a loss pass or set a loss time by a path other than the active one is refused.
proof fn lemma_ack_other_path_rejects(o: RecSt, n: RecSt, i: nat, j: nat, x: int, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId)
    requires
        o.ld.steps.len() <= x < n.ld.steps.len(),
        !act_on(n.ld.steps[x].act, super::evict::path_slot(at)),
    ensures
        !rx_rec_ev_ok(o, n, RxRecEv::Ack(i, j), path, packets, now, tp, at),
{
}

/// The end of a frame's steps, from its last calls: `s` had the sample or not, then `m` the reset, then the pass.
pub proof fn lemma_ended(s: LdRun, m: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, q: PathId, tp: AckTp, of: (u64, PathId, u32))
    requires
        did_one(s, m, LdAct::Newly { k, now }),
        passed(m, n, k, now, q),
    ensures
        ended(n.steps, k, now, q),
        sampled(s.steps, s.steps.len() - 1, k, a, now, tp, of) ==> sampled(n.steps, n.steps.len() - 4, k, a, now, tp, of),
{
    let i = m.steps.len() as int;
    assert(n.steps.take(i)[i - 1] == m.steps[i - 1]);
    if s.steps.len() > 0 {
        assert(n.steps.take(i)[i - 2] == m.steps[i - 2]);
    }
}

pub proof fn lemma_ld_ack(o: LdRun, m: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, q: u64, mad: u64)
    requires
        did_one(o, m, LdAct::Named { k, largest: a.largest }),
        ld_by(m, n, LdCause::Ack { k, a, now, q, mad }),
        forall|x: int| 0 <= x < n.now_state().fl[sp(k)].len() ==> !ack_contains(a, (#[trigger] n.now_state().fl[sp(k)][x]).pn),
    ensures
        ld_ack(o, n, k, a, now, mad),
{
    reveal(ld_ack);
}

/// Frame `j` of packet `i` is an ACK frame that `act` begins with, or that causes it at some time.
pub open spec fn ack_causes(packets: Seq<SpecPlain>, i: nat, j: nat, act: LdAct) -> bool {
    rx_frame(packets, i, j) matches Some(SpecFrame::Ack(a)) && (act == (LdAct::Named { k: packets[i as int].kind, largest: a.largest }) || exists|now: u64, q: PathId, mad: u64| #[trigger]
        caused(LdCause::Ack { k: packets[i as int].kind, a, now, q, mad }, act))
}

/// A step that the datagram `packets` may make loss recovery take: a path's start or restart, the Initial space's discard,
/// a new burst allowance, or one that an ACK frame of it causes.
pub open spec fn heard(packets: Seq<SpecPlain>, act: LdAct) -> bool {
    ||| act is Path || act is Reset || act is Burst
    ||| act == LdAct::Discard { k: PacketKind::Initial }
    ||| exists|i: nat, j: nat| #[trigger] ack_causes(packets, i, j, act)
}

/// The history went on from `o` to `n` by steps heard in `packets` and no other.
pub open spec fn all_heard(o: LdRun, n: LdRun, packets: Seq<SpecPlain>) -> bool {
    &&& n.grew(o)
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> heard(packets, (#[trigger] n.steps[i]).act)
}

proof fn lemma_heard_cat(a: LdRun, b: LdRun, c: LdRun, packets: Seq<SpecPlain>)
    requires
        all_heard(a, b, packets),
        all_heard(b, c, packets),
    ensures
        all_heard(a, c, packets),
{
    reveal(LdRun::grew);
    lemma_grew_trans(a, b, c);
    assert forall|i: int| a.steps.len() <= i < c.steps.len() implies heard(packets, (#[trigger] c.steps[i]).act) by {
        if i < b.steps.len() {
            assert(c.steps.subrange(0, b.steps.len() as int)[i] == b.steps[i]);
        }
    }
}

pub proof fn lemma_heard_one_grew(o: LdRun, n: LdRun, act: LdAct)
    requires
        did_one(o, n, act),
    ensures
        n.grew(o),
{
    reveal(LdRun::grew);
    assert(n.steps.subrange(0, o.steps.len() as int) =~= o.steps);
}

/// What the PTO reads of loss recovery went on from `v` to `w` with no estimate moved and the backoff no higher.
pub open spec fn pto_less(v: SpecRecovery, w: SpecRecovery) -> bool {
    &&& w.pto_count <= v.pto_count
    &&& forall|q: PathId| #[trigger] v.rtt.contains_key(q) ==> w.rtt.contains_key(q) && w.rtt[q].smoothed == v.rtt[q].smoothed && w.rtt[q].var
        == v.rtt[q].var
}

/// A step of the backlog, or a space given up.
proof fn lemma_one_pto(o: LdRun, n: LdRun, act: LdAct)
    requires
        ld_ok(o),
        did_one(o, n, act),
        act is Pump || act is Discard,
    ensures
        ld_ok(n),
        pto_less(o.now_state().v, n.now_state().v),
{
    let i = o.steps.len() as int;
    super::ld_thm::lemma_at(n, i);
    assert(n.at(i) == o.now_state()) by {
        if i > 0 {
            assert(n.steps[i - 1] == o.steps[i - 1]);
        }
    }
    assert(n.steps[i].act == act);
    assert(ld_step(o.now_state(), act, n.now_state()));
}

/// A step of the backlog leaves the PTO as it was, or lower.
pub proof fn lemma_pumped_pto(o: LdRun, n: LdRun, mad: u64, closed: bool)
    requires
        ld_ok(o),
        pumped(o, n, mad, closed),
    ensures
        pto_less(o.now_state().v, n.now_state().v),
{
    let act = LdAct::Pump { mad, now: o.now_state().clock };
    let m = choose|m: LdRun| #[trigger] did_one(o, m, act) && (n == m || closed && did_one(m, n, LdAct::Discard { k: PacketKind::OneRtt }));
    lemma_one_pto(o, m, act);
    if n != m {
        lemma_one_pto(m, n, LdAct::Discard { k: PacketKind::OneRtt });
    }
}

proof fn lemma_heard_one(o: LdRun, n: LdRun, act: LdAct, packets: Seq<SpecPlain>)
    requires
        did_one(o, n, act),
        heard(packets, act),
    ensures
        all_heard(o, n, packets),
{
    reveal(LdRun::grew);
    assert(n.steps.subrange(0, o.steps.len() as int) =~= o.steps);
}

proof fn lemma_heard_ev(o: RecSt, n: RecSt, e: RxRecEv, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId)
    requires
        rx_rec_ev_ok(o, n, e, path, packets, now, tp, at),
    ensures
        all_heard(o.ld, n.ld, packets),
{
    let act = n.ld.steps.last().act;
    match e {
        RxRecEv::Ack(i, j) => {
            reveal(ld_ack);
            reveal(ld_by);
            let a = rx_frame(packets, i, j)->0->Ack_0;
            let k = packets[i as int].kind;
            let t = clamped(now, o.ld.now_state().clock);
            let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n.ld, LdCause::Ack { k, a, now: t, q, mad: tp.mad })
                && did_one(o.ld, m, LdAct::Named { k, largest: a.largest });
            assert(n.ld.grew(o.ld)) by {
                lemma_heard_one_grew(o.ld, m, LdAct::Named { k, largest: a.largest });
                lemma_grew_trans(o.ld, m, n.ld);
            }
            assert forall|x: int| o.ld.steps.len() <= x < n.ld.steps.len() implies heard(packets, (#[trigger] n.ld.steps[x]).act) by {
                if x == o.ld.steps.len() {
                    reveal(LdRun::grew);
                    assert(n.ld.steps.subrange(0, m.steps.len() as int)[x] == m.steps[x]);
                } else {
                    assert(caused(LdCause::Ack { k, a, now: t, q, mad: tp.mad }, n.ld.steps[x].act));
                }
                assert(ack_causes(packets, i, j, n.ld.steps[x].act));
            }
        },
        // No recovery event: a PATH_CHALLENGE.
        RxRecEv::Challenge(_, _) => {
            lemma_grew_refl(o.ld);
        },
        // Nor a move.
        RxRecEv::Moved(_, _) => {
            lemma_grew_refl(o.ld);
        },
        _ => {
            assert(did_one(o.ld, n.ld, act));
            lemma_heard_one(o.ld, n.ld, act, packets);
        },
    }
}

proof fn lemma_heard_chain(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, t: Seq<RecSt>, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId, req: RxRecReq, x: int)
    requires
        rx_rec_chain(o, n, evs, t, path, packets, now, tp, at, req),
        0 <= x <= evs.len(),
    ensures
        all_heard(o.ld, t[x].ld, packets),
    decreases x,
{
    if x > 0 {
        lemma_heard_chain(o, n, evs, t, path, packets, now, tp, at, req, x - 1);
        lemma_heard_ev(t[x - 1], t[x], evs[x - 1], path, packets, now, tp, at);
        lemma_heard_cat(o.ld, t[x - 1].ld, t[x].ld, packets);
    } else {
        lemma_grew_refl(o.ld);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-2
//# Packets are considered in flight when they are ack-eliciting or
//# contain a PADDING frame, and they have been sent but are not
//# acknowledged, declared lost, or discarded along with old keys.
/// Whatever a received datagram makes loss recovery do, a frame of it asked for: a packet is acknowledged only by an ACK
/// frame of its space that names its range, and one is declared lost only on such a frame.
pub proof fn theorem_heard_rfc9002_2(
    o: SpecRecovery,
    n: SpecRecovery,
    ol: LdRun,
    nl: LdRun,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: AckTp,
    req: RxRecReq,
    w: RxPaths,
)
    requires
        rx_rec_steps(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w),
    ensures
        all_heard(ol, nl, packets),
{
    lemma_rx_rec_steps_unfold(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w);
    let (a, b) = (RecSt { v: o, ld: ol, active: w.a.active_spec() }, RecSt { v: n, ld: nl, active: w.b.active_spec() });
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(a, b, evs, t, path, packets, now, tp, w.a.active_spec(), req)
        && rx_paths_ok(w, evs, path, packets, now, tp);
    lemma_heard_chain(a, b, evs, t, path, packets, now, tp, w.a.active_spec(), req, evs.len() as int);
    assert(t[evs.len() as int] == b);
}

/// Every loss pass and loss time of one event is by path `at`'s threshold.
proof fn lemma_on_ev(o: RecSt, n: RecSt, e: RxRecEv, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId)
    requires
        rx_rec_ev_ok(o, n, e, path, packets, now, tp, at),
    ensures
        ld_on(o.ld, n.ld, super::evict::path_slot(at)),
{
    let q = super::evict::path_slot(at);
    if !(e is Ack) && !(e is Challenge) && !(e is Moved) {
        let act = n.ld.steps.last().act;
        assert(did_one(o.ld, n.ld, act) && !(act is Lost) && !(act is LossTime));
        assert forall|x: int| o.ld.steps.len() <= x < n.ld.steps.len() implies act_on((#[trigger] n.ld.steps[x]).act, q) by {
            assert(n.ld.steps.len() == o.ld.steps.len() + 1);
        }
    }
}

proof fn lemma_on_chain(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, t: Seq<RecSt>, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId, req: RxRecReq, x: int)
    requires
        rx_rec_chain(o, n, evs, t, path, packets, now, tp, at, req),
        0 <= x <= evs.len(),
    ensures
        t[x].ld.grew(o.ld),
        ld_on(o.ld, t[x].ld, super::evict::path_slot(at)),
    decreases x,
{
    if x > 0 {
        let q = super::evict::path_slot(at);
        lemma_on_chain(o, n, evs, t, path, packets, now, tp, at, req, x - 1);
        lemma_on_ev(t[x - 1], t[x], evs[x - 1], path, packets, now, tp, at);
        lemma_heard_ev(t[x - 1], t[x], evs[x - 1], path, packets, now, tp, at);
        let (a, b, c) = (o.ld, t[x - 1].ld, t[x].ld);
        lemma_grew_trans(a, b, c);
        reveal(LdRun::grew);
        assert forall|i: int| a.steps.len() <= i < c.steps.len() implies act_on((#[trigger] c.steps[i]).act, q) by {
            if i < b.steps.len() {
                assert(c.steps.subrange(0, b.steps.len() as int)[i] == b.steps[i]);
            }
        }
    } else {
        lemma_grew_refl(o.ld);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.2
//# max(kTimeThreshold * max(smoothed_rtt, latest_rtt), kGranularity)
/// A received datagram's loss passes and loss times are all by the time threshold of one path: the one the connection was on
/// as the datagram arrived.
pub proof fn theorem_heard_on_rfc9002_6_1_2(
    o: SpecRecovery,
    n: SpecRecovery,
    ol: LdRun,
    nl: LdRun,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: AckTp,
    req: RxRecReq,
    w: RxPaths,
)
    requires
        rx_rec_steps(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w),
    ensures
        nl.grew(ol),
        ld_on(ol, nl, super::evict::path_slot(w.a.active_spec())),
{
    lemma_rx_rec_steps_unfold(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w);
    let (a, b) = (RecSt { v: o, ld: ol, active: w.a.active_spec() }, RecSt { v: n, ld: nl, active: w.b.active_spec() });
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(a, b, evs, t, path, packets, now, tp, w.a.active_spec(), req)
        && rx_paths_ok(w, evs, path, packets, now, tp);
    lemma_on_chain(a, b, evs, t, path, packets, now, tp, w.a.active_spec(), req, evs.len() as int);
    assert(t[evs.len() as int] == b);
}

} // verus!
