//! No overdue packet is slept over (RFC 9002 §6.1.2, A.8; master clause B7): recovery's loss time is no later than any packet in flight of
//! the space was sent, and the threshold after that `master::loss_wait` keeps (`span`; `ld_due::near` says it of recovery, `nears` of all
//! spaces). `home_wait` is the other half: while a packet is behind, a loss time is set.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fated::*;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{loss_delay_spec, sp};
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::{ack_told, lemma_before, lemma_still, still};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_due::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_idle, no_frames};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::acks_new;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::lemma_sized;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::homed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, lemma_grew_refl};
use quic::api_spec::ld_run::{LdRun, LdState};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// The longest time threshold of the client's address `x` since an ACK was last news in space `k`: `loss_wait`'s, of a connection that
/// never left it.
pub open spec fn span(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, x: Addr) -> Option<u64>
    decreases a.len(),
{
    let e = loss_delay_spec(rtt(h, cfg, l, a, x));
    if a.len() == 0 {
        None
    } else if has_news(h, cfg, l, a, k) {
        Some(e)
    } else {
        match span(h, cfg, l, a.drop_last(), k, x) {
            Some(d) => Some(if d > e { d } else { e }),
            None => None,
        }
    }
}

pub open spec fn nears_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, x: Addr, k: PacketKind) -> bool {
    span(h, cfg, l, a, k, x) matches Some(d) ==> near(s, k, d)
}

/// In each space the loss time of `s` is no later than its packets in flight allow.
#[verifier::opaque]
pub open spec fn nears(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, x: Addr) -> bool {
    forall|k: PacketKind| #[trigger] nears_in(h, cfg, l, a, s, x, k)
}

pub proof fn lemma_nears_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: LdState, x: Addr)
    ensures
        nears(h, cfg, l, Seq::empty(), s, x),
{
    reveal(nears);
}

/// It covers the threshold there is.
proof fn lemma_span_now(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, x: Addr)
    ensures
        span(h, cfg, l, a, k, x) matches Some(d) ==> loss_delay_spec(rtt(h, cfg, l, a, x)) <= d,
{
}

proof fn lemma_nears_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, s: LdState, x: Addr)
    requires
        nears(h, cfg, l, a, s, x),
        forall|k: PacketKind| !#[trigger] has_news(h, cfg, l, a.push(y), k),
    ensures
        nears(h, cfg, l, a.push(y), s, x),
{
    reveal(nears);
    let b = a.push(y);
    assert(b.drop_last() =~= a);
    assert forall|k: PacketKind| #[trigger] nears_in(h, cfg, l, b, s, x, k) by {
        assert(nears_in(h, cfg, l, a, s, x, k));
        assert(!has_news(h, cfg, l, b, k));
    }
}

pub proof fn lemma_nears_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, s: LdState, x: Addr)
    requires
        nears(h, cfg, l, a, s, x),
        forall|i: int| 0 <= i < ys.len() ==> !((#[trigger] ys[i]) is Opened),
    ensures
        nears(h, cfg, l, a + ys, s, x),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies !((#[trigger] zs[i]) is Opened) by {
            assert(zs[i] == ys[i]);
        }
        lemma_nears_add(h, cfg, l, a, zs, s, x);
        assert(a + ys =~= (a + zs).push(ys.last()));
        assert(!(ys[ys.len() - 1] is Opened));
        lemma_nears_push(h, cfg, l, a + zs, ys.last(), s, x);
    }
}

/// A packet with no ACK frame is no news.
pub proof fn lemma_nears_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, s: LdState, x: Addr)
    requires
        nears(h, cfg, l, a, s, x),
        y is Opened,
        forall|i: int| 0 <= i < y->Opened_p.frames.len() ==> !((#[trigger] y->Opened_p.frames[i]) is Ack),
    ensures
        nears(h, cfg, l, a.push(y), s, x),
{
    assert forall|k: PacketKind| !#[trigger] has_news(h, cfg, l, a.push(y), k) by {
        assert(a.push(y).drop_last() =~= a);
        assert forall|n: int| !#[trigger] news(h, cfg, l, a, y, n) by {}
    }
    lemma_nears_push(h, cfg, l, a, y, s, x);
}

/// A step of recovery keeps it, the round trip being the acts' own.
pub proof fn lemma_nears_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, z: PathId, x: Addr)
    requires
        nears(h, cfg, l, a, r.at(i), x),
        ld_ok(r),
        homed(r, z),
        0 <= i < r.steps.len(),
        r.at(i).v.rtt[z] == rtt(h, cfg, l, a, x),
    ensures
        nears(h, cfg, l, a, r.at(i + 1), x),
{
    reveal(nears);
    assert forall|k: PacketKind| #[trigger] nears_in(h, cfg, l, a, r.at(i + 1), x, k) by {
        assert(nears_in(h, cfg, l, a, r.at(i), x, k));
        lemma_span_now(h, cfg, l, a, k, x);
        if let Some(d) = span(h, cfg, l, a, k, x) {
            lemma_near_on(r, i, k, z, d);
        }
    }
}

// =====================================================================================================================
// A packet, frame by frame
// =====================================================================================================================

/// One of the first `n` frames of the packet that `o` opened after `q` is news.
pub open spec fn any_news(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int) -> bool {
    exists|m: int| 0 <= m < n && #[trigger] news(h, cfg, l, q, o, m)
}

/// The first `n` frames of the packet that `o` opened led recovery, with its path in slot `z`, from `c` to `s`: news set the loss time of
/// their space by the threshold there is now, and nothing else moved one.
#[verifier::opaque]
pub open spec fn set_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, c: LdState, s: LdState, z: PathId) -> bool {
    let i = o->Opened_p.kind;
    &&& forall|k: PacketKind, d: u64| near(c, k, d) && (k == i ==> !any_news(h, cfg, l, q, o, n)) ==> #[trigger] near(s, k, d)
    &&& any_news(h, cfg, l, q, o, n) ==> near(s, i, loss_delay_spec(s.v.rtt[z]))
}

pub proof fn lemma_fresh_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, s: LdState, z: PathId)
    ensures
        set_by(h, cfg, l, q, o, 0, s, s, z),
{
    reveal(set_by);
}

proof fn lemma_any_next(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int)
    requires
        0 <= n,
    ensures
        any_news(h, cfg, l, q, o, n + 1) == (any_news(h, cfg, l, q, o, n) || news(h, cfg, l, q, o, n)),
{
    if any_news(h, cfg, l, q, o, n) {
        let m = choose|m: int| 0 <= m < n && #[trigger] news(h, cfg, l, q, o, m);
        assert(news(h, cfg, l, q, o, m) && 0 <= m < n + 1);
    }
}

/// A frame that is no ACK.
pub proof fn lemma_fresh_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, c: LdState, s: LdState, z: PathId)
    requires
        set_by(h, cfg, l, q, o, n, c, s, z),
        0 <= n < o->Opened_p.frames.len(),
        !(o->Opened_p.frames[n] is Ack),
    ensures
        set_by(h, cfg, l, q, o, n + 1, c, s, z),
{
    reveal(set_by);
    lemma_any_next(h, cfg, l, q, o, n);
    assert(!news(h, cfg, l, q, o, n));
}

/// Steps that no frame decides.
proof fn lemma_fresh_idle(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, c: LdState, m: LdRun, a: LdRun, z: PathId)
    requires
        set_by(h, cfg, l, q, o, n, c, m.now_state(), z),
        ld_ok(a),
        ld_idle(m, a),
        a.now_state().v.rtt == m.now_state().v.rtt,
    ensures
        set_by(h, cfg, l, q, o, n, c, a.now_state(), z),
{
    reveal(set_by);
    let (i, j) = (m.steps.len() as int, a.steps.len() as int);
    let (s, t) = (m.now_state(), a.now_state());
    assert(i <= j && a.at(i) == s) by {
        reveal(ld_idle);
        if i > 0 {
            assert(a.steps.take(i)[i - 1] == m.steps[i - 1]);
        }
    }
    assert forall|k: PacketKind, d: u64| near(s, k, d) implies #[trigger] near(t, k, d) by {
        assert forall|v: int| i <= v < j implies !sets((#[trigger] a.steps[v]).act, k) by {
            reveal(ld_idle);
            assert(no_frames(a.steps[v].act));
        }
        lemma_near_still(a, i, j, k, d);
    }
    let e = loss_delay_spec(s.v.rtt[z]);
    assert(near(s, o->Opened_p.kind, e) ==> near(t, o->Opened_p.kind, e));
}

/// An ACK frame `x`, frame `n`, from `a` to `b`, after `m`, where the frames before it left recovery.
pub proof fn lemma_fresh_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, c: LdState, m: LdRun, a: LdRun, b: LdRun, z: PathId, x: SpecAck, t: u64, tp: AckTp, w: PathId)
    requires
        0 <= n < o->Opened_p.frames.len(),
        ld_ok(a) && ld_ok(b),
        ld_idle(m, a),
        a.now_state().v.rtt == m.now_state().v.rtt,
        set_by(h, cfg, l, q, o, n, c, m.now_state(), z),
        ack_told(a.now_state(), b.now_state(), o->Opened_p.kind, x, t, tp, w),
        news(h, cfg, l, q, o, n) == acks_new(a.now_state(), o->Opened_p.kind, x),
        forall|p: PathId| #[trigger] b.now_state().v.rtt.contains_key(p) ==> p == z,
    ensures
        set_by(h, cfg, l, q, o, n + 1, c, b.now_state(), z),
{
    lemma_fresh_idle(h, cfg, l, q, o, n, c, m, a, z);
    lemma_any_next(h, cfg, l, q, o, n);
    let (i, s, u) = (o->Opened_p.kind, a.now_state(), b.now_state());
    lemma_sized(a, a.steps.len() as int);
    lemma_sized(b, b.steps.len() as int);
    reveal(set_by);
    assert forall|k: PacketKind, d: u64| near(s, k, d) && (k == i ==> !news(h, cfg, l, q, o, n)) implies #[trigger] near(u, k, d) by {
        lemma_near_told(s, u, i, x, t, tp, w, k, d);
    }
    if news(h, cfg, l, q, o, n) {
        lemma_aged(b, b.steps.len() as int, i);
        lemma_near_news(s, u, i, x, t, tp, w);
        assert(w == z) by {
            reveal(ack_told);
        }
    } else {
        assert(u.v.rtt == s.v.rtt) by {
            reveal(ack_told);
        }
        let e = loss_delay_spec(s.v.rtt[z]);
        assert(near(s, i, e) ==> near(u, i, e));
    }
}

/// The packet `y` with its frames taken, from `c` to `s`.
pub proof fn lemma_nears_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, c: LdState, s: LdState, z: PathId, x: Addr)
    requires
        nears(h, cfg, l, a, c, x),
        y is Opened,
        set_by(h, cfg, l, a, y, y->Opened_p.frames.len() as int, c, s, z),
        s.v.rtt[z] == rtt(h, cfg, l, a.push(y), x),
    ensures
        nears(h, cfg, l, a.push(y), s, x),
{
    let (b, i, n) = (a.push(y), y->Opened_p.kind, y->Opened_p.frames.len() as int);
    assert(b.drop_last() =~= a);
    reveal(nears);
    reveal(set_by);
    assert forall|k: PacketKind| #[trigger] nears_in(h, cfg, l, b, s, x, k) by {
        assert(nears_in(h, cfg, l, a, c, x, k));
        if has_news(h, cfg, l, b, k) {
            let m = choose|m: int| #[trigger] news(h, cfg, l, a, y, m);
            assert(0 <= m < n && k == i);
            assert(any_news(h, cfg, l, a, y, n));
        } else {
            assert(k == i ==> !any_news(h, cfg, l, a, y, n));
            if let Some(d) = span(h, cfg, l, a, k, x) {
                assert(near(s, k, d));
            }
        }
    }
}

} // verus!
