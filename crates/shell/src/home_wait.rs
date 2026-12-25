//! No overdue packet goes unnoticed (RFC 9002 §6.1.2, A.8; master clause B7): an ACK that is news sets recovery's loss time by the
//! largest number acknowledged, so while none is set no packet in flight is below that number. `master::loss_wait` keeps the number,
//! `ld_last::past` says it of recovery (`waits`). Of acts whose packets hold one ACK frame each: of a packet with more, the model takes
//! the largest number of all its frames, and the code that of the last frame that was news (row mm-loss-frames).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fated::*;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, lemma_gone_range};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::acks_new;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
use quic::api_spec::ld_run::{LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_told::{told, top};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
use quic::api::recovery::AckTp;
use quic::ack::SpecAck;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// At most one of the frames is an ACK.
pub open spec fn one_ack(fs: Seq<SpecFrame>) -> bool {
    forall|i: int, j: int| 0 <= i < j < fs.len() ==> !((#[trigger] fs[i]) is Ack && (#[trigger] fs[j]) is Ack)
}

/// Each packet that `a` opened has at most one ACK frame.
#[verifier::opaque]
pub open spec fn singles(a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { p, .. } ==> one_ack(p.frames))
}

/// In each space not given up: with no loss time set in `s`, nothing in flight is below the number that `loss_wait` keeps.
pub open spec fn waits_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, k: PacketKind) -> bool {
    !given_up(s, k) ==> (loss_wait(h, cfg, l, a, k) matches Some((m, _)) ==> past(s, k, m))
}

#[verifier::opaque]
pub open spec fn waits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState) -> bool {
    singles(a) ==> forall|k: PacketKind| #[trigger] waits_in(h, cfg, l, a, s, k)
}

pub proof fn lemma_singles_push(a: Seq<Act>, y: Act)
    ensures
        singles(a.push(y)) == (singles(a) && (y matches Act::Opened { p, .. } ==> one_ack(p.frames))),
{
    reveal(singles);
    let b = a.push(y);
    if singles(b) {
        assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Opened { p, .. } ==> one_ack(p.frames)) by {
            assert(b[i] == a[i]);
        }
        assert(b[a.len() as int] == y);
    }
}

pub proof fn lemma_waits_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: LdState)
    ensures
        waits(h, cfg, l, Seq::empty(), s),
{
    reveal(waits);
}

/// An act that is no news keeps the number.
proof fn lemma_waits_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, s: LdState)
    requires
        waits(h, cfg, l, a, s),
        forall|k: PacketKind| !#[trigger] has_news(h, cfg, l, a.push(y), k),
    ensures
        waits(h, cfg, l, a.push(y), s),
{
    reveal(waits);
    let b = a.push(y);
    assert(b.drop_last() =~= a);
    lemma_singles_push(a, y);
    if singles(b) {
        assert forall|k: PacketKind| #[trigger] waits_in(h, cfg, l, b, s, k) by {
            assert(waits_in(h, cfg, l, a, s, k));
            assert(!has_news(h, cfg, l, b, k));
        }
    }
}

pub proof fn lemma_waits_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, s: LdState)
    requires
        waits(h, cfg, l, a, s),
        forall|i: int| 0 <= i < ys.len() ==> !((#[trigger] ys[i]) is Opened),
    ensures
        waits(h, cfg, l, a + ys, s),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies !((#[trigger] zs[i]) is Opened) by {
            assert(zs[i] == ys[i]);
        }
        lemma_waits_add(h, cfg, l, a, zs, s);
        assert(a + ys =~= (a + zs).push(ys.last()));
        assert(!(ys[ys.len() - 1] is Opened));
        lemma_waits_push(h, cfg, l, a + zs, ys.last(), s);
    }
}

/// A packet with no ACK frame is no news.
pub proof fn lemma_waits_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, s: LdState)
    requires
        waits(h, cfg, l, a, s),
        y is Opened,
        forall|i: int| 0 <= i < y->Opened_p.frames.len() ==> !((#[trigger] y->Opened_p.frames[i]) is Ack),
    ensures
        waits(h, cfg, l, a.push(y), s),
{
    assert forall|k: PacketKind| !#[trigger] has_news(h, cfg, l, a.push(y), k) by {
        assert(a.push(y).drop_last() =~= a);
        assert forall|n: int| !#[trigger] news(h, cfg, l, a, y, n) by {}
    }
    lemma_waits_push(h, cfg, l, a, y, s);
}

/// Recovery's steps keep it.
pub proof fn lemma_waits_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int)
    requires
        waits(h, cfg, l, a, r.at(i)),
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
    ensures
        waits(h, cfg, l, a, r.at(j)),
{
    reveal(waits);
    if singles(a) {
        assert forall|k: PacketKind| #[trigger] waits_in(h, cfg, l, a, r.at(j), k) by {
            assert(waits_in(h, cfg, l, a, r.at(i), k));
            lemma_gone_range(r, i, j, k);
            if let Some((m, _)) = loss_wait(h, cfg, l, a, k) {
                if !given_up(r.at(j), k) {
                    lemma_past_on(r, i, j, k, m);
                }
            }
        }
    }
}

// =====================================================================================================================
// A packet, frame by frame
// =====================================================================================================================

/// One of the first `n` frames of the packet that `o` opened was news, and it has one ACK frame: so `s` has no more in flight below
/// the largest number acknowledged, or a loss time set.
#[verifier::opaque]
pub open spec fn lately(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState) -> bool {
    one_ack(o->Opened_p.frames) && (exists|m: int| m < n && #[trigger] news(h, cfg, l, q, o, m)) ==> (top_after(h, q, o, n) matches Some(t)
        && past(s, o->Opened_p.kind, t))
}

pub proof fn lemma_lately_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, s: LdState)
    ensures
        lately(h, cfg, l, q, o, 0, s),
{
    reveal(lately);
}

/// A frame that is no ACK.
pub proof fn lemma_lately_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState)
    requires
        lately(h, cfg, l, q, o, n, s),
        0 <= n < o->Opened_p.frames.len(),
        !(o->Opened_p.frames[n] is Ack),
        top_after(h, q, o, n + 1) == top_after(h, q, o, n),
    ensures
        lately(h, cfg, l, q, o, n + 1, s),
{
    reveal(lately);
    assert(!news(h, cfg, l, q, o, n));
    if exists|m: int| m < n + 1 && #[trigger] news(h, cfg, l, q, o, m) {
        let m = choose|m: int| m < n + 1 && #[trigger] news(h, cfg, l, q, o, m);
        assert(m < n && news(h, cfg, l, q, o, m));
    }
}

/// An ACK frame `x`, frame `n`, from `a` to `b`: it is the packet's one.
pub proof fn lemma_lately_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, a: LdRun, b: LdRun, x: SpecAck, t: u64, tp: AckTp, w: PathId)
    requires
        0 <= n < o->Opened_p.frames.len(),
        o->Opened_p.frames[n] == SpecFrame::Ack(x),
        ld_ok(a) && ld_ok(b),
        told(a.now_state(), b.now_state(), o->Opened_p.kind, x, t, tp, w),
        news(h, cfg, l, q, o, n) ==> acks_new(a.now_state(), o->Opened_p.kind, x),
        top_after(h, q, o, n + 1) == Some(top(a.now_state().la[sp(o->Opened_p.kind)], x.largest)),
    ensures
        lately(h, cfg, l, q, o, n + 1, b.now_state()),
{
    reveal(lately);
    let fs = o->Opened_p.frames;
    if one_ack(fs) && exists|m: int| m < n + 1 && #[trigger] news(h, cfg, l, q, o, m) {
        let m = choose|m: int| m < n + 1 && #[trigger] news(h, cfg, l, q, o, m);
        assert(fs[m] is Ack);
        assert(m == n);
        lemma_past_ran(a, b, o->Opened_p.kind, x, t, tp, w);
    }
}

/// The packet `y` with its frames taken: from step `i`, where `a` stood, to step `v`.
pub proof fn lemma_waits_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, v: int)
    requires
        waits(h, cfg, l, a, r.at(i)),
        y is Opened,
        ld_ok(r),
        0 <= i <= v <= r.steps.len(),
        lately(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r.at(v)),
        top_named(frames_in(h, a.push(y)), y->Opened_p.kind) == top_after(h, a, y, y->Opened_p.frames.len() as int),
    ensures
        waits(h, cfg, l, a.push(y), r.at(v)),
{
    lemma_waits_on(h, cfg, l, a, r, i, v);
    let b = a.push(y);
    let p = y->Opened_p;
    assert(b.drop_last() =~= a);
    lemma_singles_push(a, y);
    reveal(waits);
    if singles(b) {
        assert forall|k: PacketKind| #[trigger] waits_in(h, cfg, l, b, r.at(v), k) by {
            assert(waits_in(h, cfg, l, a, r.at(v), k));
            if has_news(h, cfg, l, b, k) {
                reveal(lately);
                let n = choose|n: int| #[trigger] news(h, cfg, l, a, y, n);
                assert(n < p.frames.len());
            }
        }
    }
}

} // verus!
