//! RFC 9001 §6.1, §6.6: the converse of `ld_told.rs`. While a connection is open, every ACK frame of a packet processed has had its
//! Largest Acknowledged taken by loss recovery (`acks_named`), so the largest number acknowledged in a space is no less than any that such
//! a frame names (`theorem_acked_all_rfc9001_6_1`). A key update that waits for an acknowledgment so waits for one that has not come, and
//! with `ld_told` the number a packet's own is encoded by (RFC 9000 §17.1) is the largest one named (`theorem_largest_told_rfc9000_17_1`).
use super::conn_view::{RxPkt, SpecConn};
use super::ld_after::{lemma_frame_grew, lemma_idle_grew};
use super::ld_frames::{ld_frame, ld_frames, ld_idle, of_kind, taken_kinds};
use crate::api::recovery::AckTp;
use super::ld_run::*;
use crate::ack::SpecAck;
use crate::api::recovery::sp;
use crate::conn::conn_ld_ok;
use crate::datagram::{PathId, SpecPlain};
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use crate::rfc_conn::{conn_took_logged, marked_pkts, rx_time};
use vstd::prelude::*;

verus! {

/// Loss recovery took `n` as a Largest Acknowledged of space `k`.
pub open spec fn step_names(r: LdRun, k: PacketKind, n: u64) -> bool {
    exists|i: int| 0 <= i < r.steps.len() && (#[trigger] r.steps[i]).act == (LdAct::Named { k, largest: n })
}

/// Each ACK frame of the packets of `l` is one that `r` took, in its packet's space.
pub open spec fn all_named(l: Seq<RxPkt>, r: LdRun) -> bool {
    forall|j: int, a: SpecAck| 0 <= j < l.len() && #[trigger] l[j].p.frames.contains(SpecFrame::Ack(a)) ==> step_names(r, l[j].p.kind, a.largest)
}

/// While the connection is open, loss recovery has taken every ACK frame of the packets processed.
#[verifier::opaque]
pub open spec fn acks_named(v: SpecConn) -> bool {
    v.v_phase_spec() is Open ==> all_named(v.rx_log, v.ld)
}

/// The packets of `l` have no ACK frame.
pub open spec fn ackless(l: Seq<RxPkt>) -> bool {
    forall|j: int, i: int| 0 <= j < l.len() && 0 <= i < l[j].p.frames.len() ==> !(#[trigger] l[j].p.frames[i] is Ack)
}

/// No ACK frame processed yet.
pub proof fn lemma_acked_new(v: SpecConn)
    requires
        ackless(v.rx_log),
    ensures
        acks_named(v),
{
    reveal(acks_named);
    assert forall|j: int, a: SpecAck| 0 <= j < v.rx_log.len() && #[trigger] v.rx_log[j].p.frames.contains(SpecFrame::Ack(a)) implies step_names(
        v.ld, v.rx_log[j].p.kind, a.largest) by {
        let i = choose|i: int| 0 <= i < v.rx_log[j].p.frames.len() && v.rx_log[j].p.frames[i] == SpecFrame::Ack(a);
        assert(!(v.rx_log[j].p.frames[i] is Ack));
    }
}

pub proof fn lemma_names_on(o: LdRun, n: LdRun, k: PacketKind, x: u64)
    requires
        n.grew(o),
        step_names(o, k, x),
    ensures
        step_names(n, k, x),
{
    reveal(LdRun::grew);
    let i = choose|i: int| 0 <= i < o.steps.len() && (#[trigger] o.steps[i]).act == (LdAct::Named { k, largest: x });
    assert(n.steps.subrange(0, o.steps.len() as int)[i] == n.steps[i]);
}

/// Every call that processes no packet.
pub proof fn lemma_acked_kept(o: SpecConn, n: SpecConn)
    requires
        acks_named(o),
        n.ld.grew(o.ld),
        n.rx_log == o.rx_log,
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
    ensures
        acks_named(n),
{
    reveal(acks_named);
    if n.v_phase_spec() is Open {
        assert forall|j: int, a: SpecAck| 0 <= j < n.rx_log.len() && #[trigger] n.rx_log[j].p.frames.contains(SpecFrame::Ack(a)) implies step_names(
            n.ld, n.rx_log[j].p.kind, a.largest) by {
            assert(o.rx_log[j].p.frames.contains(SpecFrame::Ack(a)));
            lemma_names_on(o.ld, n.ld, n.rx_log[j].p.kind, a.largest);
        }
    }
}

/// Each ACK frame of `xs` is taken.
proof fn lemma_frames_named(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp, i: int, k: PacketKind, f: SpecAck)
    requires
        ld_frames(o, n, xs, now, tp),
        0 <= i < xs.len(),
        xs[i] == (k, SpecFrame::Ack(f)),
    ensures
        step_names(n, k, f.largest),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    let ys = xs.drop_last();
    let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, ys, now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
    lemma_frame_grew(a, b, xs.last(), now, tp);
    lemma_idle_grew(b, n);
    if i < ys.len() {
        assert(ys[i] == xs[i]);
        lemma_frames_named(o, a, ys, now, tp, i, k, f);
        lemma_names_on(a, b, k, f.largest);
    } else {
        super::ld_named::lemma_ack_acts(a, b, k, f, clamped(now, a.now_state().clock), tp.mad);
        assert(b.steps[a.steps.len() as int].act == (LdAct::Named { k, largest: f.largest }));
    }
    lemma_names_on(b, n, k, f.largest);
}

/// The frames of a packet marked are among those taken.
proof fn lemma_marked_kind(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, j: int, f: SpecFrame) -> (i: int)
    requires
        0 <= j < marked_pkts(path, now, sent, ps, took).len(),
        marked_pkts(path, now, sent, ps, took)[j].p.frames.contains(f),
    ensures
        0 <= i < taken_kinds(ps, took).len(),
        taken_kinds(ps, took)[i] == (marked_pkts(path, now, sent, ps, took)[j].p.kind, f),
    decreases took.len(),
{
    let (t, n) = (took.drop_last(), took.len() - 1);
    let (l, r) = (marked_pkts(path, now, sent, ps, t), taken_kinds(ps, t));
    if j < l.len() {
        assert(marked_pkts(path, now, sent, ps, took)[j] == l[j]);
        lemma_marked_kind(path, now, sent, ps, t, j, f)
    } else {
        let x = choose|x: int| 0 <= x < ps[n].frames.len() && ps[n].frames[x] == f;
        assert(of_kind(ps[n].kind, ps[n].frames)[x] == (ps[n].kind, f));
        r.len() + x
    }
}

/// `on_datagram`: loss recovery took the ACK frames of the packets it processed.
pub proof fn lemma_acked_dgram(o: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        acks_named(o),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open && n.v_dgram_took(o, path, ps, took),
        conn_took_logged(o, n, path, len, now, ps, err, took),
    ensures
        acks_named(n),
{
    reveal(acks_named);
    if n.v_phase_spec() is Open {
        let m = marked_pkts(path, rx_time(o, now), o.out_log.len(), ps, took);
        assert(n.ld.grew(o.ld) && n.rx_log == o.rx_log + m) by {
            reveal(conn_took_logged);
            reveal(super::ld_from::ld_from);
        }
        super::conn_vocab::unfold::lemma_unfold_v_dgram_took(n, o, path, ps, took);
        assert forall|j: int, a: SpecAck| 0 <= j < n.rx_log.len() && #[trigger] n.rx_log[j].p.frames.contains(SpecFrame::Ack(a)) implies step_names(
            n.ld, n.rx_log[j].p.kind, a.largest) by {
            let k = n.rx_log[j].p.kind;
            if j < o.rx_log.len() {
                assert(o.rx_log[j].p.frames.contains(SpecFrame::Ack(a)));
                lemma_names_on(o.ld, n.ld, k, a.largest);
            } else {
                let i = lemma_marked_kind(path, rx_time(o, now), o.out_log.len(), ps, took, j - o.rx_log.len(), SpecFrame::Ack(a));
                lemma_frames_named(o.ld, n.ld, taken_kinds(ps, took), n.now, n.v_peer_ack_tp_spec(), i, k, a);
            }
        }
    }
}

/// One step.
proof fn lemma_la_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        a.la.len() == 3,
    ensures
        a.la[sp(k)] matches Some(y) ==> (b.la[sp(k)] matches Some(z) && y <= z),
        act matches LdAct::Named { k: k2, largest } ==> k2 == k ==> (b.la[sp(k)] matches Some(z) && largest <= z),
{
}

/// The largest number acknowledged only rises, and is no less than what step `i` names.
proof fn lemma_la_least(r: LdRun, k: PacketKind, i: int, n: int, x: u64)
    requires
        ld_ok(r),
        0 <= i < n <= r.steps.len(),
        r.steps[i].act == (LdAct::Named { k, largest: x }),
    ensures
        r.at(n).la.len() == 3,
        r.at(n).la[sp(k)] matches Some(y) && x <= y,
    decreases n,
{
    super::ld_told::lemma_shape(r, n - 1);
    super::ld_told::lemma_shape(r, n);
    assert(ld_step(r.at(n - 1), r.steps[n - 1].act, r.at(n))) by {
        reveal(ld_ok);
    }
    lemma_la_step(r.at(n - 1), r.steps[n - 1].act, r.at(n), k);
    if i < n - 1 {
        lemma_la_least(r, k, i, n - 1, x);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
/// While the connection is open the largest 1-RTT number acknowledged is no less than any that an ACK frame processed names: where it is
/// below the first of the key phase, no packet of the phase has been acknowledged.
pub proof fn theorem_acked_all_rfc9001_6_1(v: SpecConn, j: int, a: SpecAck)
    requires
        acks_named(v),
        conn_ld_ok(v),
        v.v_phase_spec() is Open,
        0 <= j < v.rx_log.len(),
        v.rx_log[j].p.kind is OneRtt,
        v.rx_log[j].p.frames.contains(SpecFrame::Ack(a)),
    ensures
        v.v_sent(PacketKind::OneRtt).largest_acked matches Some(y) && a.largest <= y,
{
    let k = PacketKind::OneRtt;
    super::conn_vocab::unfold::lemma_unfold_v_sent(v, k);
    reveal(conn_ld_ok);
    reveal(acks_named);
    assert(step_names(v.ld, k, a.largest));
    let i = choose|i: int| 0 <= i < v.ld.steps.len() && (#[trigger] v.ld.steps[i]).act == (LdAct::Named { k, largest: a.largest });
    lemma_la_least(v.ld, k, i, v.ld.steps.len() as int, a.largest);
    assert(v.ld.now_state().la[2] == v.spaces.sent_1.largest_acked);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.1
//# After an acknowledgment is received for a packet number space, the
//# sender MUST use a packet number size able to represent more than
//# twice as large a range as the difference between the largest
//# acknowledged packet number and the packet number being sent.
/// The largest number acknowledged in space `k`, by the packets processed: an ACK frame of one names it, and while the connection is open
/// none names a larger one; so there is none only where no ACK frame came, or where the connection had closed.
pub open spec fn largest_told(v: SpecConn, k: PacketKind) -> bool {
    &&& v.v_sent(k).largest_acked_spec() matches Some(n) ==> super::ld_told::named_in(v.rx_log, k, n)
    &&& v.v_phase_spec() is Open ==> forall|j: int, a: SpecAck| 0 <= j < v.rx_log.len() && v.rx_log[j].p.kind == k
        && #[trigger] v.rx_log[j].p.frames.contains(SpecFrame::Ack(a)) ==> (v.v_sent(k).largest_acked_spec() matches Some(y) && a.largest <= y)
}

pub proof fn theorem_largest_told_rfc9000_17_1(v: SpecConn, k: PacketKind)
    requires
        super::ld_told::named_told(v),
        acks_named(v),
        conn_ld_ok(v),
    ensures
        largest_told(v, k),
{
    super::conn_vocab::unfold::lemma_unfold_v_sent(v, k);
    reveal(conn_ld_ok);
    let m = v.ld.steps.len() as int;
    assert(v.ld.at(m).la[sp(k)] == v.v_sent(k).largest_acked_spec());
    if v.v_sent(k).largest_acked_spec() matches Some(n) {
        let i = super::ld_told::lemma_la_named(v.ld, k, m);
        reveal(super::ld_told::named_told);
        assert(super::ld_told::act_told(v.rx_log, v.ld.steps[i].act));
    }
    if v.v_phase_spec() is Open {
        reveal(acks_named);
        assert forall|j: int, a: SpecAck| 0 <= j < v.rx_log.len() && v.rx_log[j].p.kind == k && #[trigger] v.rx_log[j].p.frames.contains(
            SpecFrame::Ack(a)) implies (v.v_sent(k).largest_acked_spec() matches Some(y) && a.largest <= y) by {
            assert(step_names(v.ld, k, a.largest));
            let i = choose|i: int| 0 <= i < v.ld.steps.len() && (#[trigger] v.ld.steps[i]).act == (LdAct::Named { k, largest: a.largest });
            lemma_la_least(v.ld, k, i, m, a.largest);
        }
    }
}

/// What the invariant refuses: an ACK frame processed that loss recovery passed over.
pub proof fn lemma_unnamed_rejects(v: SpecConn, j: int, a: SpecAck)
    requires
        v.v_phase_spec() is Open,
        0 <= j < v.rx_log.len(),
        v.rx_log[j].p.frames.contains(SpecFrame::Ack(a)),
        !step_names(v.ld, v.rx_log[j].p.kind, a.largest),
    ensures
        !acks_named(v),
{
    reveal(acks_named);
}

} // verus!
