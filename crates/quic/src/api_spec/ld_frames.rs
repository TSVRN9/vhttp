//! What a datagram's processed packets make loss recovery do, frame by frame (RFC 9002 A.7): the recovery's history takes the
//! ACK frames of exactly those packets, each once and in order; between two frames it takes only what no frame decides.
use super::ld_heard::{did_one, ld_ack, ld_acked, space_kept};
#[allow(unused_imports)]
use super::ld_run::lemma_grew_trans;
use super::ld_run::*;
use crate::ack::SpecAck;
use crate::api::recovery::AckTp;
use super::conn_view::SpecConn;
use crate::conn::{conn_ld_closed, conn_ld_completed, conn_rec_same, ld_drops, ld_emptied};
use crate::conn::{rx_ev_pos, rx_frame, rx_frame_has, rx_rec_ev_ok, rx_sound, rx_sound_t, RecSt, RxCx, RxRecEv};
use crate::datagram::SpecPlain;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// The frames `fs` of a packet of space `k`.
pub open spec fn of_kind(k: PacketKind, fs: Seq<SpecFrame>) -> Seq<(PacketKind, SpecFrame)> {
    fs.map_values(|f: SpecFrame| (k, f))
}

/// The frames of the packets of `ps` that `took` marks, in order, each with its packet's space.
pub open spec fn taken_kinds(ps: Seq<SpecPlain>, took: Seq<bool>) -> Seq<(PacketKind, SpecFrame)>
    decreases took.len(),
{
    if took.len() == 0 {
        Seq::empty()
    } else {
        let n = took.len() - 1;
        let r = taken_kinds(ps, took.drop_last());
        if took[n] { r + of_kind(ps[n].kind, ps[n].frames) } else { r }
    }
}

/// What no frame decides: a new path's start, a space given up with its keys (never 1-RTT's), a new burst allowance.
pub open spec fn no_frames(act: LdAct) -> bool {
    act is Path || act is Burst || (act matches LdAct::Discard { k } && !(k is OneRtt))
}

/// The history went on from `o` to `n` by such steps alone, if by any.
#[verifier::opaque]
pub open spec fn ld_idle(o: LdRun, n: LdRun) -> bool {
    &&& n.first == o.first
    &&& o.steps.len() <= n.steps.len()
    &&& n.steps.take(o.steps.len() as int) == o.steps
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> no_frames((#[trigger] n.steps[i]).act)
}

/// Frame `x.1`, of a packet of space `x.0`, processed at `now`: an ACK does what RFC 9002 A.7 says, a PATH_RESPONSE may
/// start a path's controller and RTT estimate again (RFC 9000 §9.4), and no other frame does anything. The space's keys were
/// still there: nothing discards them amid a packet's frames.
pub open spec fn ld_frame(o: LdRun, n: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: AckTp) -> bool {
    match x.1 {
        SpecFrame::Ack(a) => ld_acked(o, n, x.0, a, now, tp) && space_kept(o, x.0),
        SpecFrame::PathResponse(_) => n == o || exists|q: u64| #[trigger] did_one(o, n, LdAct::Reset { q }),
        _ => n == o,
    }
}

/// The frames `xs`, processed at `now` in this order, took the history from `o` to `n`.
#[verifier::opaque]
pub open spec fn ld_frames(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp) -> bool
    decreases xs.len(),
{
    if xs.len() == 0 {
        ld_idle(o, n)
    } else {
        exists|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n)
    }
}

/// Processing frames, each loss by an ACK among them keeps the peer's `max_ack_delay` that the frames were processed by.
pub proof fn lemma_frames_mads(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
    ensures
        n.grew(o),
        super::ld_late::mads_by(n, o.steps.len() as int, tp.mad),
    decreases xs.len(),
{
    reveal(ld_frames);
    if xs.len() == 0 {
        lemma_idle_mads(o, n, tp.mad);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_mads(o, a, xs.drop_last(), now, tp);
        lemma_frame_mads(a, b, xs.last(), now, tp);
        lemma_idle_mads(b, n, tp.mad);
        lemma_grew_trans(o, a, b);
        lemma_grew_trans(o, b, n);
        super::ld_late::lemma_mads_trans(o, a, b, tp.mad);
        super::ld_late::lemma_mads_trans(o, b, n, tp.mad);
    }
}

proof fn lemma_idle_mads(o: LdRun, n: LdRun, mad: u64)
    requires
        ld_idle(o, n),
    ensures
        n.grew(o),
        super::ld_late::mads_by(n, o.steps.len() as int, mad),
{
    reveal(ld_idle);
    reveal(LdRun::grew);
    reveal(super::ld_late::mads_by);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Pump) && !(n.steps[v].act is Lost) && !(n.steps[v].act is Evicted) by {
        assert(no_frames(n.steps[v].act));
    }
}

proof fn lemma_frame_mads(o: LdRun, n: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: AckTp)
    requires
        ld_frame(o, n, x, now, tp),
    ensures
        n.grew(o),
        super::ld_late::mads_by(n, o.steps.len() as int, tp.mad),
{
    reveal(super::ld_late::mads_by);
    reveal(LdRun::grew);
    match x.1 {
        SpecFrame::Ack(a) => {
            reveal(super::ld_heard::ld_ack);
            let t = clamped(now, o.now_state().clock);
            let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k: x.0, a, now: t, q, mad: tp.mad }) && did_one(o, m, LdAct::Named { k: x.0, largest: a.largest });
            reveal(ld_by);
            assert(m.steps == o.steps.push(m.steps.last()));
            assert forall|v: int| o.steps.len() <= v < n.steps.len() implies ((#[trigger] n.steps[v]).act matches LdAct::Pump { mad: g, .. } ==> g == tp.mad) && (n.steps[v].act matches LdAct::Lost { mad: g, .. } ==> g == tp.mad)
                && (n.steps[v].act matches LdAct::Evicted { mad: g, .. } ==> g == tp.mad) by {
                if v < m.steps.len() {
                    assert(n.steps[v] == m.steps[v]);
                } else {
                    assert(caused(LdCause::Ack { k: x.0, a, now: t, q, mad: tp.mad }, n.steps[v].act));
                }
            }
        },
        SpecFrame::PathResponse(_) => {
            if n != o {
                let q = choose|q: u64| #[trigger] did_one(o, n, LdAct::Reset { q });
                assert(n.steps == o.steps.push(n.steps.last()));
            }
        },
        _ => {},
    }
}

/// ... by giving up spaces with their keys alone (never 1-RTT's): what TLS's and the glue's steps do of it.
#[verifier::opaque]
pub open spec fn ld_shed(o: LdRun, n: LdRun) -> bool {
    ld_idle(o, n) && forall|i: int| o.steps.len() <= i < n.steps.len() ==> (#[trigger] n.steps[i]).act is Discard
}

pub proof fn lemma_shed_idle(o: LdRun, n: LdRun)
    requires
        ld_shed(o, n),
    ensures
        ld_idle(o, n),
{
    reveal(ld_shed);
}

pub proof fn lemma_shed_refl(o: LdRun)
    ensures
        ld_shed(o, o),
{
    reveal(ld_shed);
    lemma_idle_refl(o);
}

pub proof fn lemma_shed_cat(a: LdRun, b: LdRun, c: LdRun)
    requires
        ld_shed(a, b),
        ld_shed(b, c),
    ensures
        ld_shed(a, c),
{
    reveal(ld_shed);
    lemma_idle_cat(a, b, c);
    reveal(ld_idle);
    let j = b.steps.len() as int;
    assert forall|x: int| a.steps.len() <= x < c.steps.len() implies (#[trigger] c.steps[x]).act is Discard by {
        if x < j {
            assert(c.steps.take(j)[x] == b.steps[x]);
        }
    }
}

pub proof fn lemma_idle_refl(o: LdRun)
    ensures
        ld_idle(o, o),
{
    reveal(ld_idle);
    assert(o.steps.take(o.steps.len() as int) =~= o.steps);
}

pub proof fn lemma_idle_one(o: LdRun, n: LdRun, act: LdAct)
    requires
        did_one(o, n, act),
        no_frames(act),
    ensures
        ld_idle(o, n),
{
    reveal(ld_idle);
    assert(n.steps.take(o.steps.len() as int) =~= o.steps);
}

pub proof fn lemma_idle_cat(a: LdRun, b: LdRun, c: LdRun)
    requires
        ld_idle(a, b),
        ld_idle(b, c),
    ensures
        ld_idle(a, c),
{
    reveal(ld_idle);
    let (i, j) = (a.steps.len() as int, b.steps.len() as int);
    assert(c.steps.take(i) =~= c.steps.take(j).take(i));
    assert forall|x: int| i <= x < c.steps.len() implies no_frames((#[trigger] c.steps[x]).act) by {
        if x < j {
            assert(c.steps.take(j)[x] == b.steps[x]);
        }
    }
}

/// No frame.
pub proof fn lemma_frames_nil(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_idle(o, n),
        xs.len() == 0,
    ensures
        ld_frames(o, n, xs, now, tp),
{
    reveal(ld_frames);
}

pub proof fn lemma_frames_one(o: LdRun, n: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: AckTp)
    requires
        ld_frame(o, n, x, now, tp),
    ensures
        ld_frames(o, n, seq![x], now, tp),
{
    let xs = seq![x];
    lemma_idle_refl(o);
    lemma_idle_refl(n);
    lemma_frames_nil(o, o, xs.drop_last(), now, tp);
    assert(ld_frame(o, n, xs.last(), now, tp));
    reveal_with_fuel(ld_frames, 1);
}

/// The calls that leave loss recovery alone, or give up spaces, take no other steps.
pub proof fn lemma_shed_op(o: SpecConn, n: SpecConn)
    requires
        conn_rec_same(o, n) || conn_ld_completed(o, n) || conn_ld_closed(o, n),
    ensures
        ld_shed(o.ld, n.ld),
{
    if n.ld == o.ld {
        lemma_shed_refl(o.ld);
    } else {
        let (a, b, li, lh) = (o.ld, n.ld, o.live.live_i, o.live.live_h);
        assert(ld_emptied(a, b, li, lh));
        let m = choose|m: LdRun| #[trigger] ld_drops(a, m, PacketKind::Initial, li) && ld_drops(m, b, PacketKind::Handshake, lh);
        lemma_shed_drop(a, m, PacketKind::Initial, li);
        lemma_shed_drop(m, b, PacketKind::Handshake, lh);
        lemma_shed_cat(a, m, b);
    }
}

proof fn lemma_shed_drop(o: LdRun, n: LdRun, k: PacketKind, live: bool)
    requires
        ld_drops(o, n, k, live),
        !(k is OneRtt),
    ensures
        ld_shed(o, n),
{
    if live {
        lemma_idle_one(o, n, LdAct::Discard { k });
        reveal(ld_shed);
    } else {
        lemma_shed_refl(o);
    }
}

/// The frames `xs` and `ys`: the history between them.
pub proof fn lemma_frames_split(a: LdRun, c: LdRun, xs: Seq<(PacketKind, SpecFrame)>, ys: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp) -> (b: LdRun)
    requires
        ld_frames(a, c, xs + ys, now, tp),
    ensures
        ld_frames(a, b, xs, now, tp),
        ld_frames(b, c, ys, now, tp),
    decreases ys.len(),
{
    let zs = xs + ys;
    if ys.len() == 0 {
        assert(zs =~= xs);
        lemma_idle_refl(c);
        lemma_frames_nil(c, c, ys, now, tp);
        c
    } else {
        reveal_with_fuel(ld_frames, 1);
        let (m, r) = choose|m: LdRun, r: LdRun| ld_frames(a, m, zs.drop_last(), now, tp) && #[trigger] ld_frame(m, r, zs.last(), now, tp) && ld_idle(r, c);
        assert(zs.drop_last() =~= xs + ys.drop_last());
        assert(zs.last() == ys.last());
        lemma_frames_split(a, m, xs, ys.drop_last(), now, tp)
    }
}

/// Steps of no frame after the last.
pub proof fn lemma_frames_idle(a: LdRun, b: LdRun, c: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(a, b, xs, now, tp),
        ld_idle(b, c),
    ensures
        ld_frames(a, c, xs, now, tp),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_idle_cat(a, b, c);
    } else {
        let (m, r) = choose|m: LdRun, r: LdRun| ld_frames(a, m, xs.drop_last(), now, tp) && #[trigger] ld_frame(m, r, xs.last(), now, tp) && ld_idle(r, b);
        lemma_idle_cat(r, b, c);
    }
}

/// The frames `xs`, then `ys`.
pub proof fn lemma_frames_cat(a: LdRun, b: LdRun, c: LdRun, xs: Seq<(PacketKind, SpecFrame)>, ys: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(a, b, xs, now, tp),
        ld_frames(b, c, ys, now, tp),
    ensures
        ld_frames(a, c, xs + ys, now, tp),
    decreases ys.len(),
{
    let zs = xs + ys;
    if ys.len() == 0 {
        assert(ld_idle(b, c)) by { reveal(ld_frames); }
        lemma_frames_idle(a, b, c, xs, now, tp);
        assert(zs =~= xs);
    } else {
        reveal_with_fuel(ld_frames, 1);
        let (m, r) = choose|m: LdRun, r: LdRun| ld_frames(b, m, ys.drop_last(), now, tp) && #[trigger] ld_frame(m, r, ys.last(), now, tp) && ld_idle(r, c);
        lemma_frames_cat(a, b, m, xs, ys.drop_last(), now, tp);
        assert(zs.drop_last() =~= xs + ys.drop_last());
        assert(zs.last() == ys.last());
    }
}

/// The first of the frames `xs`, however many, took the history from `o` to `n`: a frame that ends the connection stops the rest, and an ACK
/// that breaks a rule does nothing.
#[verifier::opaque]
pub open spec fn ld_upto(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp) -> bool {
    exists|f: int| 0 <= f <= xs.len() && ld_frames(o, n, #[trigger] xs.take(f), now, tp)
}

/// The first `f` of them did.
pub proof fn lemma_upto_first(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, f: int, now: u64, tp: AckTp)
    requires
        0 <= f <= xs.len(),
        ld_frames(o, n, xs.take(f), now, tp),
    ensures
        ld_upto(o, n, xs, now, tp),
{
    reveal(ld_upto);
}

/// None of them did.
pub proof fn lemma_upto_none(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_idle(o, n),
    ensures
        ld_upto(o, n, xs, now, tp),
{
    assert(xs.take(0) =~= Seq::<(PacketKind, SpecFrame)>::empty());
    lemma_frames_nil(o, n, xs.take(0), now, tp);
    lemma_upto_first(o, n, xs, 0, now, tp);
}

/// All of them did.
pub proof fn lemma_upto_all(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
    ensures
        ld_upto(o, n, xs, now, tp),
{
    assert(xs.take(xs.len() as int) =~= xs);
    lemma_upto_first(o, n, xs, xs.len() as int, now, tp);
}

/// Steps of no frame before and after.
pub proof fn lemma_upto_idle(a: LdRun, b: LdRun, c: LdRun, d: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_idle(a, b),
        ld_upto(b, c, xs, now, tp),
        ld_idle(c, d),
    ensures
        ld_upto(a, d, xs, now, tp),
{
    reveal(ld_upto);
    let e = Seq::<(PacketKind, SpecFrame)>::empty();
    let f = choose|f: int| 0 <= f <= xs.len() && ld_frames(b, c, #[trigger] xs.take(f), now, tp);
    lemma_frames_idle(b, c, d, xs.take(f), now, tp);
    lemma_frames_nil(a, b, e, now, tp);
    lemma_frames_cat(a, b, d, e, xs.take(f), now, tp);
    assert(e + xs.take(f) =~= xs.take(f));
}

/// The packets of `ps` that `took` marks took the history from `o` to `n`: all their frames, but of the last packet perhaps only the first few,
/// as it may have ended the connection.
#[verifier::opaque]
pub open spec fn kinds_upto(o: LdRun, n: LdRun, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp) -> bool
    decreases took.len(),
{
    if took.len() == 0 {
        ld_idle(o, n)
    } else {
        let (t, p) = (took.drop_last(), ps[took.len() - 1]);
        if took.last() {
            exists|m: LdRun| #[trigger] ld_frames(o, m, taken_kinds(ps, t), now, tp) && ld_upto(m, n, of_kind(p.kind, p.frames), now, tp)
        } else {
            kinds_upto(o, n, ps, t, now, tp)
        }
    }
}

/// All the frames of all of them did.
pub proof fn lemma_kinds_all(o: LdRun, n: LdRun, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, taken_kinds(ps, took), now, tp),
    ensures
        kinds_upto(o, n, ps, took, now, tp),
    decreases took.len(),
{
    reveal_with_fuel(kinds_upto, 1);
    if took.len() == 0 {
        reveal(ld_frames);
    } else {
        let (t, p) = (took.drop_last(), ps[took.len() - 1]);
        if took.last() {
            let m = lemma_frames_split(o, n, taken_kinds(ps, t), of_kind(p.kind, p.frames), now, tp);
            lemma_upto_all(m, n, of_kind(p.kind, p.frames), now, tp);
        } else {
            lemma_kinds_all(o, n, ps, t, now, tp);
        }
    }
}

/// None is marked, or none did anything.
pub proof fn lemma_kinds_none(o: LdRun, n: LdRun, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp)
    requires
        ld_idle(o, n),
        forall|i: int| 0 <= i < took.len() ==> !#[trigger] took[i],
    ensures
        kinds_upto(o, n, ps, took, now, tp),
{
    assert(Seq::<bool>::empty() + took =~= took);
    lemma_kinds_pad(ps, Seq::empty(), took);
    lemma_frames_nil(o, n, taken_kinds(ps, took), now, tp);
    lemma_kinds_all(o, n, ps, took, now, tp);
}

/// None of the packets taken: no step a frame decides.
pub proof fn lemma_kinds_still(o: LdRun, n: LdRun, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp)
    requires
        kinds_upto(o, n, ps, took, now, tp),
        forall|i: int| 0 <= i < took.len() ==> !#[trigger] took[i],
    ensures
        ld_idle(o, n),
    decreases took.len(),
{
    reveal_with_fuel(kinds_upto, 1);
    if took.len() > 0 {
        let t = took.drop_last();
        assert(!took[took.len() - 1]);
        assert forall|i: int| 0 <= i < t.len() implies !#[trigger] t[i] by {
            assert(t[i] == took[i]);
        }
        lemma_kinds_still(o, n, ps, t, now, tp);
    }
}

/// The last packet, taken.
proof fn lemma_kinds_last(o: LdRun, m: LdRun, n: LdRun, ps: Seq<SpecPlain>, w: Seq<bool>, now: u64, tp: AckTp)
    requires
        w.len() > 0 && w.last(),
        ld_frames(o, m, taken_kinds(ps, w.drop_last()), now, tp),
        ld_upto(m, n, of_kind(ps[w.len() - 1].kind, ps[w.len() - 1].frames), now, tp),
    ensures
        kinds_upto(o, n, ps, w, now, tp),
{
    let (t, p) = (w.drop_last(), ps[w.len() - 1]);
    assert(exists|x: LdRun| #[trigger] ld_frames(o, x, taken_kinds(ps, t), now, tp) && ld_upto(x, n, of_kind(p.kind, p.frames), now, tp));
    reveal_with_fuel(kinds_upto, 1);
}

/// The packets `took` marks, then packet `took.len()`, taken (`t`) or not.
pub proof fn lemma_kinds_next(o: LdRun, m: LdRun, n: LdRun, ps: Seq<SpecPlain>, took: Seq<bool>, t: bool, now: u64, tp: AckTp)
    requires
        took.len() < ps.len(),
        ld_frames(o, m, taken_kinds(ps, took), now, tp),
        ld_upto(m, n, if t { of_kind(ps[took.len() as int].kind, ps[took.len() as int].frames) } else { Seq::empty() }, now, tp),
    ensures
        kinds_upto(o, n, ps, took.push(t), now, tp),
{
    let w = took.push(t);
    assert(w.drop_last() =~= took && w.last() == t && w.len() - 1 == took.len());
    reveal_with_fuel(kinds_upto, 1);
    if t {
        lemma_kinds_last(o, m, n, ps, w, now, tp);
    } else {
        let e = Seq::<(PacketKind, SpecFrame)>::empty();
        assert(ld_idle(m, n)) by {
            reveal(ld_upto);
            reveal(ld_frames);
            assert(forall|f: int| 0 <= f <= 0 ==> #[trigger] e.take(f) =~= e);
        }
        lemma_frames_idle(o, m, n, taken_kinds(ps, took), now, tp);
        lemma_kinds_all(o, n, ps, took, now, tp);
        assert(kinds_upto(o, n, ps, w.drop_last(), now, tp));
    }
}

/// Steps of no frame after the last.
pub proof fn lemma_kinds_idle(o: LdRun, m: LdRun, n: LdRun, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp)
    requires
        kinds_upto(o, m, ps, took, now, tp),
        ld_idle(m, n),
    ensures
        kinds_upto(o, n, ps, took, now, tp),
    decreases took.len(),
{
    reveal_with_fuel(kinds_upto, 1);
    if took.len() == 0 {
        lemma_idle_cat(o, m, n);
    } else {
        let (t, p) = (took.drop_last(), ps[took.len() - 1]);
        if took.last() {
            let x = choose|x: LdRun| #[trigger] ld_frames(o, x, taken_kinds(ps, t), now, tp) && ld_upto(x, m, of_kind(p.kind, p.frames), now, tp);
            lemma_idle_refl(x);
            lemma_upto_idle(x, x, m, n, of_kind(p.kind, p.frames), now, tp);
        } else {
            lemma_kinds_idle(o, m, n, ps, t, now, tp);
        }
    }
}

/// More packets, none taken.
pub proof fn lemma_kinds_more(o: LdRun, n: LdRun, ps: Seq<SpecPlain>, took: Seq<bool>, more: Seq<bool>, now: u64, tp: AckTp)
    requires
        kinds_upto(o, n, ps, took, now, tp),
        forall|i: int| 0 <= i < more.len() ==> !#[trigger] more[i],
    ensures
        kinds_upto(o, n, ps, took + more, now, tp),
    decreases more.len(),
{
    if more.len() == 0 {
        assert(took + more =~= took);
    } else {
        let w = took + more;
        assert(w.drop_last() =~= took + more.drop_last());
        assert(w[w.len() - 1] == more[more.len() - 1]);
        lemma_kinds_more(o, n, ps, took, more.drop_last(), now, tp);
        reveal_with_fuel(kinds_upto, 1);
    }
}

/// Packets not taken add no frame.
pub proof fn lemma_kinds_pad(ps: Seq<SpecPlain>, took: Seq<bool>, more: Seq<bool>)
    requires
        forall|i: int| 0 <= i < more.len() ==> !#[trigger] more[i],
    ensures
        taken_kinds(ps, took + more) == taken_kinds(ps, took),
    decreases more.len(),
{
    if more.len() == 0 {
        assert(took + more =~= took);
    } else {
        let w = took + more;
        assert(w.drop_last() =~= took + more.drop_last());
        assert(w[w.len() - 1] == more[more.len() - 1]);
        lemma_kinds_pad(ps, took, more.drop_last());
    }
}

/// Packet `took.len()`, taken (`t`) or not.
pub proof fn lemma_kinds_push(ps: Seq<SpecPlain>, took: Seq<bool>, t: bool)
    requires
        took.len() < ps.len(),
    ensures
        taken_kinds(ps, took.push(t)) == taken_kinds(ps, took) + (if t {
            of_kind(ps[took.len() as int].kind, ps[took.len() as int].frames)
        } else {
            Seq::empty()
        }),
{
    assert(took.push(t).drop_last() =~= took);
    assert(taken_kinds(ps, took) + Seq::<(PacketKind, SpecFrame)>::empty() =~= taken_kinds(ps, took));
}

/// Frame `j` of packet `i`: its event, if it has one, is all that recovery did for it.
pub proof fn lemma_frame_did(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, cx: RxCx, i: int, j: int)
    requires
        0 <= i < cx.packets.len(),
        0 <= j < cx.packets[i].frames.len(),
        rx_sound(o, n, evs, cx),
        evs.len() <= 1,
        forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]) == (i, j),
        rx_frame_has(evs, cx.packets[i].frames[j], i as nat, j as nat),
    ensures
        ld_frame(o.ld, n.ld, (cx.packets[i].kind, cx.packets[i].frames[j]), cx.now, cx.tp),
{
    let f = cx.packets[i].frames[j];
    let t = choose|t: Seq<RecSt>| #[trigger] rx_sound_t(o, n, evs, t, cx);
    assert(rx_frame(cx.packets, i as nat, j as nat) == Some(f));
    if evs.len() == 0 {
        assert(!evs.contains(RxRecEv::Ack(i as nat, j as nat)));
        assert(t.len() == 1 && n == o);
    } else {
        let e = evs[0];
        assert(t[1] == n);
        assert(rx_ev_pos(cx.packets, e) == (i, j));
        assert(rx_rec_ev_ok(o, n, e, cx.path, cx.packets, cx.now, cx.tp, cx.at));
        if f is Ack {
            let y = choose|y: int| 0 <= y < evs.len() && evs[y] == RxRecEv::Ack(i as nat, j as nat);
            assert(y == 0);
        }
    }
}

/// Frame `j` of packet `i`, which may have failed: recovery took it whole, or not at all.
pub proof fn lemma_frame_cut(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, cx: RxCx, i: int, j: int)
    requires
        0 <= i < cx.packets.len(),
        0 <= j < cx.packets[i].frames.len(),
        rx_sound(o, n, evs, cx),
        evs.len() <= 1,
        forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]) == (i, j),
    ensures
        n.ld == o.ld || ld_frame(o.ld, n.ld, (cx.packets[i].kind, cx.packets[i].frames[j]), cx.now, cx.tp),
{
    let f = cx.packets[i].frames[j];
    let t = choose|t: Seq<RecSt>| #[trigger] rx_sound_t(o, n, evs, t, cx);
    assert(rx_frame(cx.packets, i as nat, j as nat) == Some(f));
    if evs.len() == 0 {
        assert(t.len() == 1 && n == o);
    } else {
        let e = evs[0];
        assert(t[1] == n);
        assert(rx_ev_pos(cx.packets, e) == (i, j));
        assert(rx_rec_ev_ok(o, n, e, cx.path, cx.packets, cx.now, cx.tp, cx.at));
        assert(e is Ack || e is Challenge || e is Validated || e is Moved);
    }
}

/// Events that are no frame's.
pub proof fn lemma_idle_did(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, cx: RxCx)
    requires
        rx_sound(o, n, evs, cx),
        forall|x: int| 0 <= x < evs.len() ==> (#[trigger] evs[x]) is Burst || evs[x] is DiscardInitial || evs[x] is Moved,
    ensures
        ld_idle(o.ld, n.ld),
{
    let t = choose|t: Seq<RecSt>| #[trigger] rx_sound_t(o, n, evs, t, cx);
    lemma_idle_upto(o, n, evs, t, cx, evs.len() as int);
}

proof fn lemma_idle_upto(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, t: Seq<RecSt>, cx: RxCx, x: int)
    requires
        rx_sound_t(o, n, evs, t, cx),
        0 <= x <= evs.len(),
        forall|x: int| 0 <= x < evs.len() ==> (#[trigger] evs[x]) is Burst || evs[x] is DiscardInitial || evs[x] is Moved,
    ensures
        ld_idle(o.ld, t[x].ld),
    decreases x,
{
    if x == 0 {
        lemma_idle_refl(o.ld);
    } else {
        lemma_idle_upto(o, n, evs, t, cx, x - 1);
        let e = evs[x - 1];
        assert(rx_rec_ev_ok(t[x - 1], t[x - 1 + 1], e, cx.path, cx.packets, cx.now, cx.tp, cx.at));
        if !(e is Moved) {
            lemma_idle_one(t[x - 1].ld, t[x].ld, if e is Burst { LdAct::Burst } else { LdAct::Discard { k: PacketKind::Initial } });
            lemma_idle_cat(o.ld, t[x - 1].ld, t[x].ld);
        }
    }
}

} // verus!
