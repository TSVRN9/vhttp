//! RFC 9002 A.7, RFC 9001 §6.1: whose ACK frames loss recovery took. `ld_from`: over a datagram, whatever an ACK frame decides (a
//! packet acknowledged or declared lost, a sample, the largest number acknowledged) is by a frame of a packet processed,
//! also where the datagram closed the connection.
use super::ld_heard::{did_one, ld_ack};
use super::conn_view::SpecConn;
use super::ld_run::*;
use crate::ack::SpecAck;
use crate::api::recovery::AckTp;
use crate::conn::{rx_frame, rx_rec_ev_ok, rx_sound, rx_sound_t, RecSt, RxCx, RxRecEv};
use crate::datagram::{PathId, SpecPlain};
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use crate::rfc_conn::{conn_took_logged, marked_pkts, rx_time};
use vstd::prelude::*;

verus! {

/// The packets of `ps` that `took` marks.
pub open spec fn took_set(ps: Seq<SpecPlain>, took: Seq<bool>) -> ISet<SpecPlain> {
    ISet::new(|p: SpecPlain| exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i] == p)
}

/// The packet `p`, if it was processed (`t`).
pub open spec fn took_if(p: SpecPlain, t: bool) -> ISet<SpecPlain> {
    ISet::new(|x: SpecPlain| t && x == p)
}

/// An ACK frame of `p` causes `act`, its own first step `Named` included (`ld_ack`).
pub open spec fn frame_did(p: SpecPlain, act: LdAct) -> bool {
    exists|a: SpecAck| #[trigger] p.frames.contains(SpecFrame::Ack(a)) && (act == (LdAct::Named { k: p.kind, largest: a.largest })
        || exists|now: u64, q: PathId, mad: u64| #[trigger] caused(LdCause::Ack { k: p.kind, a, now, q, mad }, act))
}

/// `act` is one that no frame decides, or an ACK frame of a packet of `src` causes it.
pub open spec fn act_from(act: LdAct, src: ISet<SpecPlain>) -> bool {
    ||| act is Path || act is Reset || act is Burst
    ||| act == LdAct::Discard { k: PacketKind::Initial }
    ||| exists|p: SpecPlain| #[trigger] src.contains(p) && frame_did(p, act)
}

/// The history went on from `o` to `n`, and each step that an ACK frame causes is by one of a packet of `src`.
#[verifier::opaque]
pub open spec fn ld_from(o: LdRun, n: LdRun, src: ISet<SpecPlain>) -> bool {
    &&& n.grew(o)
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> act_from((#[trigger] n.steps[i]).act, src)
}

pub proof fn lemma_from_refl(o: LdRun, src: ISet<SpecPlain>)
    ensures
        ld_from(o, o, src),
{
    reveal(ld_from);
    lemma_grew_refl(o);
}

pub proof fn lemma_from_cat(a: LdRun, b: LdRun, c: LdRun, s1: ISet<SpecPlain>, s2: ISet<SpecPlain>, src: ISet<SpecPlain>)
    requires
        ld_from(a, b, s1),
        ld_from(b, c, s2),
        forall|p: SpecPlain| #[trigger] s1.contains(p) ==> src.contains(p),
        forall|p: SpecPlain| #[trigger] s2.contains(p) ==> src.contains(p),
    ensures
        ld_from(a, c, src),
{
    reveal(ld_from);
    lemma_grew_trans(a, b, c);
    assert forall|i: int| a.steps.len() <= i < c.steps.len() implies act_from((#[trigger] c.steps[i]).act, src) by {
        if i < b.steps.len() {
            reveal(LdRun::grew);
            assert(c.steps.subrange(0, b.steps.len() as int)[i] == b.steps[i]);
            assert(act_from(b.steps[i].act, s1));
        } else {
            assert(act_from(c.steps[i].act, s2));
        }
    }
}

/// An event that is no ACK frame's, or one of packet `i`.
pub open spec fn ev_of(e: RxRecEv, i: int) -> bool {
    e matches RxRecEv::Ack(x, _) ==> x == i
}

pub proof fn lemma_from_one(o: LdRun, n: LdRun, act: LdAct, src: ISet<SpecPlain>)
    requires
        did_one(o, n, act),
        act_from(act, src),
    ensures
        ld_from(o, n, src),
{
    reveal(ld_from);
    reveal(LdRun::grew);
    assert(n.steps.subrange(0, o.steps.len() as int) =~= o.steps);
}

proof fn lemma_from_ev(o: RecSt, n: RecSt, e: RxRecEv, cx: RxCx, i: int, src: ISet<SpecPlain>)
    requires
        rx_rec_ev_ok(o, n, e, cx.path, cx.packets, cx.now, cx.tp, cx.at),
        ev_of(e, i),
        e is Ack ==> src.contains(cx.packets[i]),
    ensures
        ld_from(o.ld, n.ld, src),
{
    match e {
        RxRecEv::Ack(x, j) => {
            reveal(ld_ack);
            reveal(ld_by);
            reveal(ld_from);
            let a = rx_frame(cx.packets, x, j)->0->Ack_0;
            let p = cx.packets[i];
            let t = clamped(cx.now, o.ld.now_state().clock);
            let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n.ld, LdCause::Ack { k: p.kind, a, now: t, q, mad: cx.tp.mad })
                && did_one(o.ld, m, LdAct::Named { k: p.kind, largest: a.largest });
            assert(p.frames[j as int] == SpecFrame::Ack(a));
            assert(p.frames.contains(SpecFrame::Ack(a)));
            lemma_from_one(o.ld, m, LdAct::Named { k: p.kind, largest: a.largest }, src);
            assert(m.grew(o.ld) && n.ld.grew(m));
            lemma_grew_trans(o.ld, m, n.ld);
            assert forall|y: int| o.ld.steps.len() <= y < n.ld.steps.len() implies act_from((#[trigger] n.ld.steps[y]).act, src) by {
                if y < m.steps.len() {
                    reveal(LdRun::grew);
                    assert(n.ld.steps.subrange(0, m.steps.len() as int)[y] == m.steps[y]);
                } else {
                    assert(caused(LdCause::Ack { k: p.kind, a, now: t, q, mad: cx.tp.mad }, n.ld.steps[y].act));
                }
                assert(frame_did(p, n.ld.steps[y].act));
            }
        },
        // No recovery event: a PATH_CHALLENGE, or a move of the connection.
        RxRecEv::Challenge(_, _) | RxRecEv::Moved(_, _) => lemma_from_refl(o.ld, src),
        _ => lemma_from_one(o.ld, n.ld, n.ld.steps.last().act, src),
    }
}

/// What the events `evs` did to the history is by packet `i`, if every ACK frame among them is of it.
pub proof fn lemma_from_evs(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, cx: RxCx, i: int, src: ISet<SpecPlain>)
    requires
        rx_sound(o, n, evs, cx),
        forall|x: int| 0 <= x < evs.len() ==> ev_of(#[trigger] evs[x], i) && (evs[x] is Ack ==> src.contains(cx.packets[i])),
    ensures
        ld_from(o.ld, n.ld, src),
{
    let t = choose|t: Seq<RecSt>| #[trigger] rx_sound_t(o, n, evs, t, cx);
    lemma_from_upto(o, n, evs, t, cx, i, src, evs.len() as int);
}

proof fn lemma_from_upto(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, t: Seq<RecSt>, cx: RxCx, i: int, src: ISet<SpecPlain>, x: int)
    requires
        rx_sound_t(o, n, evs, t, cx),
        forall|x: int| 0 <= x < evs.len() ==> ev_of(#[trigger] evs[x], i) && (evs[x] is Ack ==> src.contains(cx.packets[i])),
        0 <= x <= evs.len(),
    ensures
        ld_from(o.ld, t[x].ld, src),
    decreases x,
{
    if x == 0 {
        lemma_from_refl(o.ld, src);
    } else {
        lemma_from_upto(o, n, evs, t, cx, i, src, x - 1);
        let e = evs[x - 1];
        assert(rx_rec_ev_ok(t[x - 1], t[x - 1 + 1], e, cx.path, cx.packets, cx.now, cx.tp, cx.at));
        lemma_from_ev(t[x - 1], t[x], e, cx, i, src);
        lemma_from_cat(o.ld, t[x - 1].ld, t[x].ld, src, src, src);
    }
}

/// One packet more, processed or not.
pub proof fn lemma_from_push(a: LdRun, b: LdRun, c: LdRun, ps: Seq<SpecPlain>, took: Seq<bool>, t: bool)
    requires
        took.len() < ps.len(),
        ld_from(a, b, took_set(ps, took)),
        ld_from(b, c, took_if(ps[took.len() as int], t)),
    ensures
        ld_from(a, c, took_set(ps, took.push(t))),
{
    let w = took.push(t);
    assert forall|p: SpecPlain| #[trigger] took_set(ps, took).contains(p) implies took_set(ps, w).contains(p) by {
        let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i] == p;
        assert(w[i] && ps[i] == p);
    }
    if t {
        assert(w[took.len() as int]);
    }
    lemma_from_cat(a, b, c, took_set(ps, took), took_if(ps[took.len() as int], t), took_set(ps, w));
}

/// More packets, whether processed or not, with no step.
pub proof fn lemma_from_pad(a: LdRun, b: LdRun, ps: Seq<SpecPlain>, took: Seq<bool>, more: Seq<bool>)
    requires
        ld_from(a, b, took_set(ps, took)),
    ensures
        ld_from(a, b, took_set(ps, took + more)),
{
    assert forall|p: SpecPlain| #[trigger] took_set(ps, took).contains(p) implies took_set(ps, took + more).contains(p) by {
        let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i] == p;
        assert((took + more)[i] && ps[i] == p);
    }
    lemma_from_refl(b, ISet::empty());
    lemma_from_cat(a, b, b, took_set(ps, took), ISet::empty(), took_set(ps, took + more));
}

/// The largest number acknowledged is one that an ACK frame of a packet of `src` names.
pub proof fn lemma_from_named(o: LdRun, n: LdRun, src: ISet<SpecPlain>, i: int) -> (r: (SpecPlain, SpecAck))
    requires
        ld_from(o, n, src),
        o.steps.len() <= i < n.steps.len(),
        n.steps[i].act is Named,
    ensures
        src.contains(r.0),
        r.0.frames.contains(SpecFrame::Ack(r.1)),
        n.steps[i].act == (LdAct::Named { k: r.0.kind, largest: r.1.largest }),
{
    reveal(ld_from);
    let act = n.steps[i].act;
    assert(act_from(act, src));
    let p = choose|p: SpecPlain| #[trigger] src.contains(p) && frame_did(p, act);
    let a = choose|a: SpecAck| #[trigger] p.frames.contains(SpecFrame::Ack(a)) && (act == (LdAct::Named { k: p.kind, largest: a.largest })
        || exists|now: u64, q: PathId, mad: u64| #[trigger] caused(LdCause::Ack { k: p.kind, a, now, q, mad }, act));
    (p, a)
}

/// A packet marked is in what the log grew by.
proof fn lemma_marked_logged(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, p: SpecPlain) -> (k: int)
    requires
        took_set(ps, took).contains(p),
    ensures
        0 <= k < marked_pkts(path, now, sent, ps, took).len(),
        marked_pkts(path, now, sent, ps, took)[k].p == p,
    decreases took.len(),
{
    let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i] == p;
    let t = took.drop_last();
    if i == took.len() - 1 {
        marked_pkts(path, now, sent, ps, t).len() as int
    } else {
        assert(t[i] && ps[i] == p);
        lemma_marked_logged(path, now, sent, ps, t, p)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
/// The step `i` that a datagram added to the history names the largest number acknowledged: the packet whose ACK frame does so is
/// among those the datagram added to `rx_log`, whether or not it also closed the connection.
pub proof fn theorem_named_logged_rfc9001_6_1(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>,
    took: Seq<bool>, i: int) -> (r: (int, SpecAck))
    requires
        conn_took_logged(old, new, path, len, now, ps, err, took),
        old.ld.steps.len() <= i < new.ld.steps.len(),
        new.ld.steps[i].act is Named,
    ensures
        old.rx_log.len() <= r.0 < new.rx_log.len(),
        new.rx_log[r.0].p.frames.contains(SpecFrame::Ack(r.1)),
        new.ld.steps[i].act == (LdAct::Named { k: new.rx_log[r.0].p.kind, largest: r.1.largest }),
{
    reveal(conn_took_logged);
    let (p, a) = lemma_from_named(old.ld, new.ld, took_set(ps, took), i);
    let k = lemma_marked_logged(path, rx_time(old, now), old.out_log.len(), ps, took, p);
    (old.rx_log.len() + k, a)
}

} // verus!
