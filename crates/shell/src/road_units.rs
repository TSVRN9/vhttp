//! The road step of the units that move no path (row mm-path-act item 4; docs/areas/cl-recpaths5.md). Their acts are quiet: they open no
//! packet and name no path, so the acts' path moves only if it failed validation, and one that had failed has still failed it.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]

use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::road_upto::{failed_by, lemma_failed_is, lemma_failed_to};
use crate::theorem::*;
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::frame::SpecFrame;
use quic::datagram::SpecOutPacket;
use quic::payload::PacketKind;

verus! {

/// `e`, put after the acts `b`, says nothing new of the path to `x`: it opens no packet, names no path, and a challenge it sends `x`
/// has no answer among the frames got already. (The spec counts a PATH_RESPONSE that came before its challenge went out; only data
/// drawn twice makes one: open row in docs/areas/cl-recpaths5.md.)
pub open spec fn quiet(h: Seq<Ev>, b: Seq<Act>, e: Act, x: Addr) -> bool {
    match e {
        Act::Opened { .. } | Act::Refused { .. } | Act::Path { .. } | Act::Dropped { .. } => false,
        Act::Tick { at } => time_of(h, b) <= ev_now(h[at]),
        Act::Sent { at, ps, .. } => ev_peer(h[at]) == x ==> forall|i: int|
            0 <= i < frames_of(0, x, ps).len() ==> ((#[trigger] frames_of(0, x, ps)[i]).f matches SpecFrame::PathChallenge(d) ==> times_in(
                frames_in(h, b),
                SpecFrame::PathResponse(d),
            ) == 0),
        _ => true,
    }
}

proof fn lemma_times_add(s: Seq<Fr>, t: Seq<Fr>, f: SpecFrame)
    ensures
        times_in(s + t, f) == times_in(s, f) + times_in(t, f),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(s + t =~= s);
    } else {
        lemma_times_add(s, t.drop_last(), f);
        assert((s + t).drop_last() =~= s + t.drop_last());
        assert((s + t).last() == t.last());
    }
}

/// How often a packet's frames hold `f` says nothing of when they came.
proof fn lemma_times_when(k: PacketKind, pn: u64, t: u64, u: u64, peer: Addr, fs: Seq<SpecFrame>, f: SpecFrame)
    ensures
        times_in(frs(k, pn, t, peer, fs), f) == times_in(frs(k, pn, u, peer, fs), f),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_times_when(k, pn, t, u, peer, fs.drop_last(), f);
        assert(frs(k, pn, t, peer, fs).drop_last() =~= frs(k, pn, t, peer, fs.drop_last()));
        assert(frs(k, pn, u, peer, fs).drop_last() =~= frs(k, pn, u, peer, fs.drop_last()));
    }
}

/// The frames of a datagram are the same whenever it went.
proof fn lemma_frames_when(t: u64, to: Addr, ps: Seq<SpecOutPacket>)
    ensures
        frames_of(t, to, ps).len() == frames_of(0, to, ps).len(),
        forall|i: int| 0 <= i < frames_of(0, to, ps).len() ==> (#[trigger] frames_of(t, to, ps)[i]).f == frames_of(0, to, ps)[i].f,
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_frames_when(t, to, ps.drop_last());
    }
}

/// What came since `x` was forgotten came.
proof fn lemma_since_heard(h: Seq<Ev>, b: Seq<Act>, x: Addr, f: SpecFrame)
    requires
        times_in(frames_in(h, since_drop(b, x)), f) > 0,
    ensures
        times_in(frames_in(h, b), f) > 0,
    decreases b.len(),
{
    if b.len() > 0 && b.last() != (Act::Dropped { to: x }) {
        let (p, s) = (b.drop_last(), since_drop(b.drop_last(), x));
        let c = s.push(b.last());
        assert(since_drop(b, x) == c);
        assert(c.drop_last() =~= s);
        match b.last() {
            Act::Opened { at, p: pkt, .. } => {
                let (t, u) = (time_of(h, c), time_of(h, b));
                lemma_times_add(frames_in(h, s), frs(pkt.kind, pkt.pn, t, ev_peer(h[at]), pkt.frames), f);
                lemma_times_add(frames_in(h, p), frs(pkt.kind, pkt.pn, u, ev_peer(h[at]), pkt.frames), f);
                lemma_times_when(pkt.kind, pkt.pn, t, u, ev_peer(h[at]), pkt.frames, f);
            },
            _ => {
                assert(frames_in(h, c) =~= frames_in(h, s));
                assert(frames_in(h, b) =~= frames_in(h, p));
            },
        }
        if times_in(frames_in(h, s), f) > 0 {
            lemma_since_heard(h, p, x, f);
        }
    }
}

/// A quiet act got no frame, and forgot no path.
proof fn lemma_quiet_frames(h: Seq<Ev>, b: Seq<Act>, e: Act, x: Addr)
    requires
        !(e is Opened),
        !(e is Dropped),
    ensures
        frames_in(h, b.push(e)) == frames_in(h, b),
        since_drop(b.push(e), x) == since_drop(b, x).push(e),
        frames_in(h, since_drop(b, x).push(e)) == frames_in(h, since_drop(b, x)),
        frames_out(h, since_drop(b, x).push(e)) == frames_out(h, since_drop(b, x)) + match e {
            Act::Sent { at, ps, .. } => frames_of(ev_now(h[at]), ev_peer(h[at]), ps),
            _ => Seq::<Fr>::empty(),
        },
{
    let a = b.push(e);
    let s = since_drop(b, x);
    assert(a.drop_last() =~= b);
    assert(s.push(e).drop_last() =~= s);
    assert(frames_in(h, a) =~= frames_in(h, b));
    assert(frames_in(h, s.push(e)) =~= frames_in(h, s));
    if !(e is Sent) {
        assert(frames_out(h, s.push(e)) =~= frames_out(h, s));
        assert(frames_out(h, s) + Seq::<Fr>::empty() =~= frames_out(h, s));
    }
}

/// An address answered after a quiet act had answered before it.
proof fn lemma_quiet_answered(h: Seq<Ev>, b: Seq<Act>, e: Act, x: Addr)
    requires
        quiet(h, b, e, x),
        answered_in(h, since_drop(b.push(e), x), x),
    ensures
        answered_in(h, since_drop(b, x), x),
{
    lemma_quiet_frames(h, b, e, x);
    let s = since_drop(b, x);
    let (old, new) = (frames_out(h, s), frames_out(h, s.push(e)));
    let got = frames_in(h, s);
    let (i, j) = choose|i: int, j: int|
        #![trigger new[i], got[j]]
        0 <= i < new.len() && 0 <= j < got.len() && new[i].peer == x && (new[i].f matches SpecFrame::PathChallenge(d) && got[j].f
            == SpecFrame::PathResponse(d));
    if i < old.len() {
        assert(new[i] == old[i]);
    } else {
        let at = e->Sent_at;
        let ps = e->Sent_ps;
        let to = ev_peer(h[at]);
        let fs = frames_of(ev_now(h[at]), to, ps);
        lemma_frames_when(ev_now(h[at]), to, ps);
        lemma_frames_peer(ev_now(h[at]), to, ps);
        let n = i - old.len();
        assert(new[i] == fs[n]);
        assert(to == x);
        let d = new[i].f->PathChallenge_0;
        assert(frames_of(0, x, ps)[n].f == SpecFrame::PathChallenge(d));
        lemma_has_times(got, j);
        lemma_since_heard(h, b, x, SpecFrame::PathResponse(d));
    }
}

proof fn lemma_frames_peer(t: u64, to: Addr, ps: Seq<SpecOutPacket>)
    ensures
        forall|i: int| 0 <= i < frames_of(t, to, ps).len() ==> (#[trigger] frames_of(t, to, ps)[i]).peer == to,
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_frames_peer(t, to, ps.drop_last());
    }
}

proof fn lemma_has_times(fs: Seq<Fr>, j: int)
    requires
        0 <= j < fs.len(),
    ensures
        times_in(fs, fs[j].f) > 0,
    decreases fs.len(),
{
    if j < fs.len() - 1 {
        lemma_has_times(fs.drop_last(), j);
        assert(fs.drop_last()[j] == fs[j]);
    }
}

/// A quiet act validates no address and carries 1200 bytes to none.
proof fn lemma_quiet_valid(h: Seq<Ev>, b: Seq<Act>, e: Act, x: Addr)
    requires
        quiet(h, b, e, x),
    ensures
        validated(h, b.push(e), x) ==> validated(h, b, x),
        carried_full(h, b.push(e), x) ==> carried_full(h, b, x),
{
    let a = b.push(e);
    lemma_quiet_frames(h, b, e, x);
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] a[i] == b[i] by {}
    assert(a[b.len() as int] == e);
    if validated(h, a, x) {
        if answered_in(h, since_drop(a, x), x) {
            lemma_quiet_answered(h, b, e, x);
        } else {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
                && ev_peer(h[at]) == x);
            assert(a[i] == b[i]);
        }
    }
    if carried_full(h, a, x) {
        if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
                && ev_peer(h[at]) == x);
            assert(a[i] == b[i]);
        } else {
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] challenged(h, a, i, x, true) && ev_data(h[a[i]->Sent_at]).len() >= 1200
                && forall|m: int| i < m < a.len() ==> #[trigger] a[m] != (Act::Dropped { to: x });
            assert(challenged(h, a, i, x, true));
            lemma_quiet_unanswered(h, b, e, x, i);
            assert(a[i] == b[i]);
            assert(challenged(h, b, i, x, true));
            assert forall|m: int| i < m < b.len() implies #[trigger] b[m] != (Act::Dropped { to: x }) by {
                assert(a[m] == b[m]);
            }
        }
    }
}

/// An answered challenge after a quiet act was sent before it.
proof fn lemma_quiet_unanswered(h: Seq<Ev>, b: Seq<Act>, e: Act, x: Addr, i: int)
    requires
        quiet(h, b, e, x),
        0 <= i < b.len() + 1,
        challenged(h, b.push(e), i, x, true),
    ensures
        i < b.len(),
        challenged(h, b, i, x, true),
{
    let a = b.push(e);
    lemma_quiet_frames(h, b, e, x);
    if i == b.len() {
        assert(a[i] == e);
        let ps = e->Sent_ps;
        let k = choose|k: int| 0 <= k < frames_of(0, x, ps).len() && ((#[trigger] frames_of(0, x, ps)[k]).f matches SpecFrame::PathChallenge(d)
            && (times_in(frames_in(h, a), SpecFrame::PathResponse(d)) > 0) == true);
        assert(frames_of(0, x, ps)[k].f is PathChallenge);
        assert(false);
    } else {
        assert(a[i] == b[i]);
    }
}

/// No act after a challenge says more of it for a quiet one.
proof fn lemma_quiet_silent(h: Seq<Ev>, b: Seq<Act>, e: Act, x: Addr, n: int, t: int)
    requires
        quiet(h, b, e, x),
        0 <= n < b.len(),
        forall|i: int| n < i < b.len() ==> !#[trigger] challenged(h, b, i, x, true) && !came_from(h, b, i, x, t),
    ensures
        forall|i: int| n < i < b.push(e).len() ==> !#[trigger] challenged(h, b.push(e), i, x, true) && !came_from(h, b.push(e), i, x, t),
{
    let a = b.push(e);
    assert forall|i: int| n < i < b.push(e).len() implies !#[trigger] challenged(h, b.push(e), i, x, true) && !came_from(
        h,
        b.push(e),
        i,
        x,
        t,
    ) by {
        lemma_quiet_at(h, b, e, x, n, i, t);
    }
}

proof fn lemma_quiet_at(h: Seq<Ev>, b: Seq<Act>, e: Act, x: Addr, n: int, i: int, t: int)
    requires
        quiet(h, b, e, x),
        0 <= n < i < b.len() + 1,
        forall|m: int| n < m < b.len() ==> !#[trigger] challenged(h, b, m, x, true) && !came_from(h, b, m, x, t),
    ensures
        !challenged(h, b.push(e), i, x, true),
        !came_from(h, b.push(e), i, x, t),
{
    let a = b.push(e);
    if challenged(h, a, i, x, true) {
        lemma_quiet_unanswered(h, b, e, x, i);
    }
    if i < b.len() {
        assert(a[i] == b[i] && a.take(i + 1) =~= b.take(i + 1));
        assert(!challenged(h, b, i, x, true));
        assert(!came_from(h, b, i, x, t));
    } else {
        assert(a[i] == e);
    }
}

/// The challenge that says a path failed says so still after a quiet act.
#[verifier::spinoff_prover]
proof fn lemma_quiet_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, e: Act, x: Addr, n: int)
    requires
        failed_by(h, cfg, l, b, n, x),
        quiet(h, b, e, x),
    ensures
        failed_by(h, cfg, l, b.push(e), n, x),
{
    hide(challenged);
    hide(waits_until);
    hide(validated);
    hide(carried_full);
    hide(came_from);
    lemma_failed_parts(h, cfg, l, b, n, x);
    let a = b.push(e);
    let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
    assert(a.drop_last() =~= b);
    assert(a[n] == b[n] && a.take(n) =~= b.take(n));
    assert(time_of(h, b) <= time_of(h, a));
    lemma_quiet_valid(h, b, e, x);
    lemma_quiet_keeps(h, b, e, x, n);
    lemma_quiet_silent(h, b, e, x, n, t);
    lemma_failed_is(h, cfg, l, a, n, x);
}

/// A challenge without its answer has none after a quiet act.
proof fn lemma_quiet_keeps(h: Seq<Ev>, b: Seq<Act>, e: Act, x: Addr, n: int)
    requires
        quiet(h, b, e, x),
        0 <= n < b.len(),
        challenged(h, b, n, x, false),
    ensures
        challenged(h, b.push(e), n, x, false),
{
    lemma_quiet_frames(h, b, e, x);
    assert(b.push(e)[n] == b[n]);
}

proof fn lemma_failed_parts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        failed_by(h, cfg, l, a, n, x),
    ensures
        0 <= n < a.len(),
        challenged(h, a, n, x, false),
        ({
            let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
            &&& t <= time_of(h, a)
            &&& forall|i: int| n < i < a.len() ==> !#[trigger] challenged(h, a, i, x, true) && !came_from(h, a, i, x, t)
            &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
        }),
{
    reveal(failed_by);
}

/// A path that had failed validation has failed it after a quiet act.
#[verifier::spinoff_prover]
proof fn lemma_quiet_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, e: Act, x: Addr)
    requires
        path_failed(h, cfg, l, b, x),
        quiet(h, b, e, x),
    ensures
        path_failed(h, cfg, l, b.push(e), x),
{
    if !path_failed(h, cfg, l, b.push(e), x) {
        assert forall|n: int| 0 <= n < b.len() && #[trigger] challenged(h, b, n, x, false) && {
            let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
            &&& t <= time_of(h, b)
            &&& forall|i: int| n < i < b.len() ==> !#[trigger] challenged(h, b, i, x, true) && !came_from(h, b, i, x, t)
            &&& !validated(h, b, x) || !carried_full(h, b, x) && ev_data(h[b[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
        } implies false by {
            lemma_failed_is(h, cfg, l, b, n, x);
            lemma_quiet_by(h, cfg, l, b, e, x, n);
            lemma_failed_to(h, cfg, l, b.push(e), n, x);
        }
    }
}

/// `road_view`'s word on `x` outlasts a quiet act.
pub proof fn lemma_quiet_road(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, e: Act, x: Addr)
    requires
        b.len() > 0,
        quiet(h, b, e, x),
        x == current_path(h, cfg, l, b) || path_failed(h, cfg, l, b, x),
    ensures
        x == current_path(h, cfg, l, b.push(e)) || path_failed(h, cfg, l, b.push(e), x),
{
    let a = b.push(e);
    assert(a.drop_last() =~= b);
    assert(a.last() == e);
    if path_failed(h, cfg, l, b, x) {
        lemma_quiet_failed(h, cfg, l, b, e, x);
    }
}

} // verus!
