//! RFC 9000 §13.3: what the streams were told is acknowledged stays so. Each frame of a 1-RTT packet whose acknowledgment was reported
//! (`told_once`: recovery took the packet from its queue, `ld_fold::taken`) counts as acknowledged from then on, so it is not sent again.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::ld_anew::{drawn, lemma_begun, lemma_detected_apart, lemma_taken_grows};
#[cfg(verus_keep_ghost)]
use super::ld_fold::{detected, detects, taken, takes, theorem_declared_in_order, waiting, Fate};
use super::ld_held::*;
use super::ld_run::*;
#[cfg(verus_keep_ghost)]
use super::ld_thm::*;
#[cfg(verus_keep_ghost)]
use super::conn_marks::st_took;
use super::conn_view::SpecConn;
use crate::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use crate::sent::RecFrame;
use crate::streams::Streams;

verus! {

/// Report `f`: the client acknowledged a 1-RTT packet with `q`.
pub open spec fn tells(f: Fate, q: Claim) -> bool {
    f.space == 2 && !f.lost && bears(f.r.frames, q)
}

/// Such a report was made in the first `m` steps.
#[verifier::opaque]
pub open spec fn told_once(r: LdRun, m: int, q: Claim) -> bool {
    exists|x: int| 0 <= x < taken(r, m).len() && tells(#[trigger] taken(r, m)[x], q)
}

/// The first steps of a history that went on took what they took.
pub(super) proof fn lemma_taken_same(o: LdRun, n: LdRun, i: int)
    requires
        n.grew(o),
        0 <= i <= o.steps.len(),
    ensures
        taken(n, i) == taken(o, i),
    decreases i,
{
    if i > 0 {
        lemma_taken_same(o, n, i - 1);
        lemma_run_at(o, n, i - 1);
        assert(n.steps[i - 1] == o.steps[i - 1]) by {
            reveal(LdRun::grew);
            assert(n.steps.subrange(0, o.steps.len() as int)[i - 1] == o.steps[i - 1]);
        }
    }
}

/// Only a report takes.
proof fn lemma_taken_still(r: LdRun, i: int, m: int)
    requires
        0 <= i <= m <= r.steps.len(),
        forall|t: int| i <= t < m ==> !((#[trigger] r.steps[t]).act is Pump),
    ensures
        taken(r, m) == taken(r, i),
    decreases m - i,
{
    if i < m {
        lemma_taken_still(r, i, m - 1);
        assert(!(r.steps[m - 1].act is Pump));
        assert(taken(r, m) =~= taken(r, m - 1));
    }
}

pub(super) proof fn lemma_told_still(o: LdRun, n: LdRun, q: Claim)
    requires
        n.grew(o),
        o.steps.len() <= n.steps.len(),
        forall|t: int| o.steps.len() <= t < n.steps.len() ==> !((#[trigger] n.steps[t]).act is Pump),
        told_once(n, n.steps.len() as int, q),
    ensures
        told_once(o, o.steps.len() as int, q),
{
    let (i, m) = (o.steps.len() as int, n.steps.len() as int);
    lemma_taken_still(n, i, m);
    lemma_taken_same(o, n, i);
    reveal(told_once);
}

/// One report more: it is this one, or an earlier one.
pub(super) proof fn lemma_told_more(o: LdRun, n: LdRun, q: Claim)
    requires
        n.grew(o),
        n.steps.len() == o.steps.len() + 1,
        told_once(n, n.steps.len() as int, q),
    ensures
        ({
            let m = o.steps.len() as int;
            let t = takes(o.at(m), n.steps[m].act);
            told_once(o, m, q) || t.len() == 1 && tells(t[0], q)
        }),
{
    let m = o.steps.len() as int;
    lemma_taken_same(o, n, m);
    lemma_run_at(o, n, m);
    reveal(told_once);
    let x = choose|x: int| 0 <= x < taken(n, m + 1).len() && tells(#[trigger] taken(n, m + 1)[x], q);
    if x < taken(n, m).len() {
        assert(taken(o, m)[x] == taken(n, m + 1)[x]);
    }
}

/// Where a report's packet was acknowledged.
proof fn lemma_detected_ack(r: LdRun, m: int, x: int, q: Claim)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
        0 <= x < detected(r, m).len(),
        tells(detected(r, m)[x], q),
    ensures
        acked_once(r, m, q),
    decreases m,
{
    let n = m - 1;
    if x < detected(r, n).len() {
        lemma_detected_ack(r, n, x, q);
        reveal(acked_once);
        let (t, y) = choose|t: int, y: int| 0 <= t < n && #[trigger] acks_rec(r, t, y) && bears(r.at(t).fl[2][y].frames, q);
        assert(acks_rec(r, t, y) && t < m);
    } else {
        let y = x - detected(r, n).len();
        lemma_at(r, n);
        assert(detects(r.at(n), r.steps[n].act)[y] == detected(r, m)[x]);
        reveal(acked_once);
        match r.steps[n].act {
            LdAct::Acked { k, i, j, .. } => {
                assert(k is OneRtt);
                assert(acks_rec(r, n, i + y));
            },
            _ => {},
        }
    }
}

/// What was told was acknowledged.
pub proof fn lemma_told_acked(r: LdRun, m: int, q: Claim)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
        told_once(r, m, q),
    ensures
        acked_once(r, m, q),
{
    reveal(told_once);
    theorem_declared_in_order(r, m);
    let x = choose|x: int| 0 <= x < taken(r, m).len() && tells(#[trigger] taken(r, m)[x], q);
    assert(detected(r, m)[x] == taken(r, m)[x]);
    lemma_detected_ack(r, m, x, q);
}

/// The place, among all packets detected, of packet `y` of those that step `t` acknowledged.
proof fn lemma_ack_place(r: LdRun, t: int, y: int, m: int) -> (x: int)
    requires
        ld_ok(r),
        0 <= t < m <= r.steps.len(),
        acks_rec(r, t, y),
    ensures
        0 <= x < detected(r, m).len(),
        detected(r, m)[x].space == 2,
        !detected(r, m)[x].lost,
        detected(r, m)[x].r == r.at(t).fl[2][y],
    decreases m,
{
    if t == m - 1 {
        lemma_at(r, t);
        let i = r.steps[t].act->Acked_i;
        detected(r, t).len() + (y - i)
    } else {
        lemma_ack_place(r, t, y, m - 1)
    }
}

/// Recovery took a packet that was acknowledged: that was the report of it.
pub proof fn lemma_drawn_told(r: LdRun, m: int, t: int, y: int, q: Claim)
    requires
        ld_ok(r),
        0 <= t < m <= r.steps.len(),
        acks_rec(r, t, y),
        bears(r.at(t).fl[2][y].frames, q),
        drawn(r, m, PacketKind::OneRtt, r.at(t).fl[2][y].pn),
    ensures
        told_once(r, m, q),
{
    let pn = r.at(t).fl[2][y].pn;
    let x = lemma_ack_place(r, t, y, m);
    let z = choose|z: int| 0 <= z < taken(r, m).len() && (#[trigger] taken(r, m)[z]).space == crate::api::recovery::sp(PacketKind::OneRtt) && taken(r, m)[z].r.pn == pn;
    theorem_declared_in_order(r, m);
    assert(detected(r, m)[z] == taken(r, m)[z]);
    if x < z {
        lemma_detected_apart(r, m, x, z);
    } else if z < x {
        lemma_detected_apart(r, m, z, x);
    }
    reveal(told_once);
    assert(tells(taken(r, m)[z], q));
}

/// What an acknowledged packet's record says of the first byte of a STREAM frame, or of its stream's end if the frame has none.
pub open spec fn first_said(f: SpecFrame) -> Claim {
    match f {
        SpecFrame::Stream { stream_id, offset, data, .. } => if data.len() > 0 {
            Claim::Byte { id: stream_id, at: offset as int }
        } else {
            Claim::End { id: stream_id }
        },
        _ => Claim::Crypto { at: 0 },
    }
}

/// The first `m` steps reported the acknowledgement of a RESET_STREAM of stream `id`.
pub open spec fn cut_once(r: LdRun, m: int, id: u64) -> bool {
    exists|code: u64, final_size: u64| told_once(r, m, #[trigger] crate::streams::is(RecFrame::ResetStream { id, code, final_size }))
}

/// ... or of the `n` bytes of the stream and its end.
#[verifier::opaque]
pub open spec fn through_once(r: LdRun, m: int, id: u64, n: nat) -> bool {
    cut_once(r, m, id) || told_once(r, m, Claim::End { id }) && forall|o: nat| o < n ==> told_once(r, m, #[trigger] crate::streams::byte(id, o))
}

/// It stays so.
pub proof fn lemma_through_later(r: LdRun, i: int, j: int, id: u64, n: nat)
    requires
        0 <= i <= j <= r.steps.len(),
        through_once(r, i, id, n),
    ensures
        through_once(r, j, id, n),
{
    reveal(through_once);
    if cut_once(r, i, id) {
        let (code, final_size) = choose|code: u64, final_size: u64| told_once(r, i, #[trigger] crate::streams::is(RecFrame::ResetStream { id, code, final_size }));
        lemma_told_later(r, i, j, crate::streams::is(RecFrame::ResetStream { id, code, final_size }));
    } else {
        lemma_told_later(r, i, j, Claim::End { id });
        assert forall|o: nat| o < n implies told_once(r, j, #[trigger] crate::streams::byte(id, o)) by {
            lemma_told_later(r, i, j, crate::streams::byte(id, o));
        }
    }
}

/// The streams were told of it: they know the stream is over.
proof fn lemma_through_heard(r: LdRun, st: Option<Streams>, id: u64, n: nat)
    requires
        super::ld_caught::caught(r, st),
        st is Some,
        r.now_state().v.space_gen[2] == 0,
        through_once(r, r.steps.len() as int, id, n),
    ensures
        crate::streams::over_heard(id, n, st->0.marks_spec()),
{
    reveal(through_once);
    let m = r.steps.len() as int;
    if cut_once(r, m, id) {
        let (code, final_size) = choose|code: u64, final_size: u64| told_once(r, m, #[trigger] crate::streams::is(RecFrame::ResetStream { id, code, final_size }));
        let q = crate::streams::is(RecFrame::ResetStream { id, code, final_size });
        super::ld_caught::lemma_caught_told(r, st, q);
        assert(st->0.marks_spec().heard.contains(q));
    } else {
        super::ld_caught::lemma_caught_told(r, st, Claim::End { id });
        assert forall|o: nat| o < n implies st->0.marks_spec().heard.contains(#[trigger] crate::streams::byte(id, o)) by {
            super::ld_caught::lemma_caught_told(r, st, crate::streams::byte(id, o));
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# A sender SHOULD avoid retransmitting information from packets once
//# they are acknowledged.
/// Frame `f` is not one that begins with what the first `m` steps reported acknowledged, nor a RESET_STREAM of a stream they reported over
/// (RFC 9000 §3.3).
pub open spec fn frame_anew(r: LdRun, m: int, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { .. } => !told_once(r, m, first_said(f)),
        SpecFrame::ResetStream { stream_id, final_size, .. } => !through_once(r, m, stream_id, final_size as nat),
        _ => true,
    }
}

/// `frame_anew` of each frame of the datagram `d`, by recovery's history `r` up to it.
#[verifier::opaque]
pub open spec fn dgram_anew(r: LdRun, d: SpecOutDatagram) -> bool {
    r.now_state().v.space_gen[2] == 0 ==> forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> frame_anew(r, r.steps.len() as int, #[trigger] d.packets[i].frames[j])
}

proof fn lemma_through_still(o: LdRun, n: LdRun, id: u64, z: nat)
    requires
        n.grew(o),
        o.steps.len() <= n.steps.len(),
        forall|t: int| o.steps.len() <= t < n.steps.len() ==> !((#[trigger] n.steps[t]).act is Pump),
        through_once(n, n.steps.len() as int, id, z),
    ensures
        through_once(o, o.steps.len() as int, id, z),
{
    reveal(through_once);
    let m = n.steps.len() as int;
    if cut_once(n, m, id) {
        let (code, final_size) = choose|code: u64, final_size: u64| told_once(n, m, #[trigger] crate::streams::is(RecFrame::ResetStream { id, code, final_size }));
        lemma_told_still(o, n, crate::streams::is(RecFrame::ResetStream { id, code, final_size }));
    } else {
        lemma_told_still(o, n, Claim::End { id });
        assert forall|x: nat| x < z implies told_once(o, o.steps.len() as int, #[trigger] crate::streams::byte(id, x)) by {
            lemma_told_still(o, n, crate::streams::byte(id, x));
        }
    }
}

/// `dgram_anew` of what a poll of an open connection sent; and its packets below 1-RTT carried CRYPTO data alone.
pub open spec fn poll_anew(n: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    r matches Some(d) ==> n.v_phase_spec() is Open ==> dgram_anew(n.ld, d) && super::ld_caught::all_low(n.ld)
}

/// So it is of a datagram whose frames the streams `st` gave, nothing reported since.
#[verifier::spinoff_prover]
pub proof fn lemma_dgram_anew(o: LdRun, n: LdRun, st: Option<Streams>, d: SpecOutDatagram)
    requires
        ld_ok(n),
        ld_dry(o, n),
        super::ld_caught::caught(o, st),
        forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> crate::streams::frame_written(st, #[trigger] d.packets[i].frames[j]),
    ensures
        dgram_anew(n, d),
{
    reveal(dgram_anew);
    reveal(ld_dry);
    let m = n.steps.len() as int;
    if n.now_state().v.space_gen[2] == 0 {
        assert(o.steps.len() <= m) by {
            reveal(LdRun::grew);
        }
        lemma_gen_back(n, o.steps.len() as int, m);
        lemma_run_at(o, n, o.steps.len() as int);
        assert forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies frame_anew(n, m, #[trigger] d.packets[i].frames[j]) by {
            let q = first_said(d.packets[i].frames[j]);
            assert(crate::streams::frame_written(st, d.packets[i].frames[j]));
            if let SpecFrame::ResetStream { stream_id, final_size, .. } = d.packets[i].frames[j] {
                if through_once(n, m, stream_id, final_size as nat) {
                    lemma_through_still(o, n, stream_id, final_size as nat);
                    lemma_through_heard(o, st, stream_id, final_size as nat);
                }
            } else if d.packets[i].frames[j] is Stream && told_once(n, m, q) {
                lemma_told_still(o, n, q);
                super::ld_caught::lemma_caught_told(o, st, q);
                assert(st_took(st, q));
            }
        }
    }
}

/// What an acknowledged packet's record says of the first byte of a frame with descriptor `g`, or of its stream's end if it has none.
pub open spec fn first_of(g: RecFrame) -> Claim {
    match g {
        RecFrame::Stream { id, off, len, .. } => if len > 0 {
            Claim::Byte { id, at: off as int }
        } else {
            Claim::End { id }
        },
        _ => Claim::Crypto { at: 0 },
    }
}

/// `frame_anew` of the frame with descriptor `g`.
pub open spec fn rec_anew(r: LdRun, m: int, g: RecFrame) -> bool {
    match g {
        RecFrame::Stream { .. } => !told_once(r, m, first_of(g)),
        RecFrame::ResetStream { id, final_size, .. } => !through_once(r, m, id, final_size as nat),
        _ => true,
    }
}

/// Step `t` sends below 1-RTT CRYPTO data alone, and in 1-RTT no STREAM frame that begins with what was reported acknowledged, nor a
/// RESET_STREAM of a stream reported over.
pub open spec fn step_anew(r: LdRun, t: int) -> bool {
    r.steps[t].act matches LdAct::Sent { k, r: p, .. } ==> sends_low(r.steps[t].act) && forall|i: int|
        0 <= i < p.frames.len() ==> rec_anew(r, t, #[trigger] p.frames[i])
}

/// So does each step from the `i`th on.
#[verifier::opaque]
pub open spec fn sends_anew(r: LdRun, i: int) -> bool {
    forall|t: int| i <= t < r.steps.len() ==> #[trigger] step_anew(r, t)
}

/// What was reported stays so.
pub proof fn lemma_told_later(r: LdRun, i: int, j: int, q: Claim)
    requires
        0 <= i <= j <= r.steps.len(),
        told_once(r, i, q),
    ensures
        told_once(r, j, q),
{
    lemma_taken_grows(r, i, j);
    reveal(told_once);
    let x = choose|x: int| 0 <= x < taken(r, i).len() && tells(#[trigger] taken(r, i)[x], q);
    assert(taken(r, j)[x] == taken(r, i)[x]);
}

/// A step of a history is the same in a longer one.
proof fn lemma_step_anew_on(o: LdRun, n: LdRun, t: int)
    requires
        n.grew(o),
        0 <= t < o.steps.len(),
        step_anew(o, t),
    ensures
        step_anew(n, t),
{
    lemma_taken_same(o, n, t);
    assert(n.steps[t] == o.steps[t]) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, o.steps.len() as int)[t] == o.steps[t]);
    }
    assert forall|q: Claim| #[trigger] told_once(n, t, q) == told_once(o, t, q) by {
        reveal(told_once);
    }
    assert forall|id: u64, z: nat| #[trigger] through_once(n, t, id, z) implies through_once(o, t, id, z) by {
        reveal(through_once);
        if cut_once(n, t, id) {
            let (code, final_size) = choose|code: u64, final_size: u64| told_once(n, t, #[trigger] crate::streams::is(RecFrame::ResetStream { id, code, final_size }));
            assert(told_once(o, t, crate::streams::is(RecFrame::ResetStream { id, code, final_size })));
        }
    }
}

pub proof fn lemma_anew_then(a: LdRun, b: LdRun, c: LdRun)
    requires
        sends_anew(b, a.steps.len() as int),
        c.grew(b),
        sends_anew(c, b.steps.len() as int),
    ensures
        sends_anew(c, a.steps.len() as int),
{
    reveal(sends_anew);
    assert forall|t: int| a.steps.len() <= t < c.steps.len() implies #[trigger] step_anew(c, t) by {
        if t < b.steps.len() {
            assert(step_anew(b, t));
            lemma_step_anew_on(b, c, t);
        }
    }
}

/// The history after one poll's datagram `d`.
#[verifier::spinoff_prover]
pub proof fn lemma_sends_anew(o: LdRun, n: LdRun, d: SpecOutDatagram, q: PathId, now: u64)
    requires
        ld_ok(n),
        n.grew(o),
        dgram_anew(n, d),
        super::ld_caught::all_low(n),
        super::ld_sent::sent_more(sents(o.steps), sents(n.steps), d.packets, q, now),
        forall|t: int| o.steps.len() <= t < n.steps.len() ==> !((#[trigger] n.steps[t]).act is Discard),
    ensures
        sends_anew(n, o.steps.len() as int),
{
    reveal(sends_anew);
    let (i, m) = (o.steps.len() as int, n.steps.len() as int);
    assert(i <= m && n.steps.take(i) =~= o.steps) by {
        reveal(LdRun::grew);
    }
    assert(n.steps.take(m) =~= n.steps);
    assert forall|t: int| i <= t < m implies #[trigger] step_anew(n, t) by {
        if let LdAct::Sent { k, r: p, .. } = n.steps[t].act {
            assert(sends_low(n.steps[t].act)) by {
                reveal(super::ld_caught::all_low);
            }
            let x = sents(n.steps.take(t)).len() as int;
            super::ld_fate::lemma_sents_take(n.steps, t);
            super::ld_fate::lemma_sents_grow(n.steps, i, t);
            super::ld_fate::lemma_sents_grow(n.steps, t + 1, m);
            assert(sents(n.steps.take(t + 1))[x] == (k, p));
            assert(sents(n.steps)[x] == sents(n.steps).take(sents(n.steps.take(t + 1)).len() as int)[x]);
            let fs = super::ld_sent::flying(d.packets);
            let e = x - sents(o.steps).len();
            assert(sents(n.steps).len() == sents(o.steps).len() + fs.len()) by {
                reveal(super::ld_sent::sent_more);
            }
            assert(super::ld_sent::carries((k, p), fs[e], q, now)) by {
                reveal(super::ld_sent::sent_more);
            }
            let y = super::ld_sized::lemma_sent_in(n, t);
            super::ld_sized::lemma_packet_fits(fs[e]);
            let j = lemma_flying_of(d.packets, e);
            assert forall|z: int| 0 <= z < p.frames.len() implies rec_anew(n, t, #[trigger] p.frames[z]) by {
                let g = p.frames[z];
                if g is Stream || g is ResetStream {
                    let w = lemma_descs_of(fs[e].frames, z);
                    let f = d.packets[j].frames[w];
                    assert(crate::rec_frames::frame_fits(fs[e].frames[w]));
                    assert(k is OneRtt) by {
                        assert(!(p.frames[z] is Crypto));
                    }
                    super::ld_thm::lemma_at(n, t);
                    assert(n.at(t).v.space_gen[2] == 0);
                    super::ld_gone::lemma_gone_range(n, t, m, PacketKind::OneRtt);
                    assert(n.at(m) == n.now_state());
                    assert(frame_anew(n, m, f)) by {
                        reveal(dgram_anew);
                    }
                    if let RecFrame::ResetStream { id, final_size, .. } = g {
                        if through_once(n, t, id, final_size as nat) {
                            lemma_through_later(n, t, m, id, final_size as nat);
                        }
                    } else {
                        assert(first_of(g) == first_said(f));
                        if told_once(n, t, first_said(f)) {
                            lemma_told_later(n, t, m, first_said(f));
                        }
                    }
                }
            }
        }
    }
}

/// A history that sent nothing more.
pub proof fn lemma_none_anew(o: LdRun, n: LdRun)
    requires
        n.grew(o),
        sents(n.steps) == sents(o.steps),
    ensures
        sends_anew(n, o.steps.len() as int),
{
    reveal(sends_anew);
    let (i, m) = (o.steps.len() as int, n.steps.len() as int);
    assert(i <= m && n.steps.take(i) =~= o.steps) by {
        reveal(LdRun::grew);
    }
    assert(n.steps.take(m) =~= n.steps);
    assert forall|t: int| i <= t < m implies #[trigger] step_anew(n, t) by {
        super::ld_fate::lemma_sents_take(n.steps, t);
        super::ld_fate::lemma_sents_grow(n.steps, i, t);
        super::ld_fate::lemma_sents_grow(n.steps, t + 1, m);
    }
}

/// A packet in flight is one of the datagram's.
proof fn lemma_flying_of(ps: Seq<SpecOutPacket>, e: int) -> (j: int)
    requires
        0 <= e < super::ld_sent::flying(ps).len(),
    ensures
        0 <= j < ps.len(),
        ps[j] == super::ld_sent::flying(ps)[e],
    decreases ps.len(),
{
    let qs = super::ld_sent::flying(ps.drop_last());
    if e < qs.len() {
        let j = lemma_flying_of(ps.drop_last(), e);
        assert(ps.drop_last()[j] == ps[j]);
        j
    } else {
        ps.len() - 1
    }
}

/// A descriptor is of a frame.
proof fn lemma_descs_of(fs: Seq<SpecFrame>, z: int) -> (w: int)
    requires
        0 <= z < crate::rec_frames::descs(fs).len(),
    ensures
        0 <= w < fs.len(),
        crate::rec_frames::desc_spec(fs[w]) == Some(crate::rec_frames::descs(fs)[z]),
    decreases fs.len(),
{
    let ds = crate::rec_frames::descs(fs.drop_last());
    if z < ds.len() {
        let w = lemma_descs_of(fs.drop_last(), z);
        assert(fs.drop_last()[w] == fs[w]);
        w
    } else {
        fs.len() - 1
    }
}

/// What it refuses: a byte sent again after the report that it is acknowledged.
pub proof fn lemma_sent_again_rejects(r: LdRun, d: SpecOutDatagram, i: int, j: int)
    requires
        r.now_state().v.space_gen[2] == 0,
        0 <= i < d.packets.len(),
        0 <= j < d.packets[i].frames.len(),
        d.packets[i].frames[j] is Stream,
        told_once(r, r.steps.len() as int, first_said(d.packets[i].frames[j])),
    ensures
        !dgram_anew(r, d),
{
    reveal(dgram_anew);
}

} // verus!
