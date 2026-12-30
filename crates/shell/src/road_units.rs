//! The road step of the units that move no path (row mm-path-act item 4; docs/areas/cl-recpaths5.md). Their acts are quiet: they open no
//! packet and name no path, so the acts' path moves only if it failed validation, and one that had failed has still failed it.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]

use crate::challenged::lemma_leader;
use crate::exact::*;
use crate::gone_paths::open_one;
use crate::home_rtt::{lemma_next_pathed, lemma_same_who};
use crate::home_unit::acts_as;
use crate::judged_run::unit_at;
use crate::road_held::holds_active;
use crate::paths_run::lemma_was_open;
use crate::road_held::{lemma_moved_active, lemma_part_active};
use crate::road_upto::{lemma_active_address, lemma_seen_time};
use crate::roads::{lemma_road_facts, road_facts};
use crate::woven::*;
use crate::h3_told::{is_said, lemma_said_kind};
use crate::pathed::*;
use crate::road_upto::road_view;
use quictls::api_spec::qs_view::SpecQuicServer;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::{qs_aead_close, qs_tx_kp, qs_updated};
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_step_transmit;
use quic::datagram::SpecOutDatagram;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::paths_sent;
use quic::api_spec::h3s_view::SpecH3Server;
use crate::lives::*;
use crate::master::*;
use crate::road_upto::{failed_by, lemma_failed_is, lemma_failed_to};
use crate::theorem::*;
use crate::wrote::leader;
use crate::strip::is_rec;
use quic::api_spec::conn_api::{SpecRecBatch, SpecRecovery};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;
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

/// Without what went to `x`, the frames received are as many.
proof fn lemma_unsent_heard(h: Seq<Ev>, b: Seq<Act>, x: Addr, f: SpecFrame)
    ensures
        times_in(frames_in(h, unsent_to(h, b, x)), f) == times_in(frames_in(h, b), f),
    decreases b.len(),
{
    reveal_with_fuel(unsent_to, 2);
    if b.len() > 0 {
        let (p, s) = (b.drop_last(), unsent_to(h, b.drop_last(), x));
        lemma_unsent_heard(h, p, x, f);
        let c = s.push(b.last());
        assert(c.drop_last() =~= s);
        match b.last() {
            Act::Sent { at, ps, .. } => {
                assert(frames_in(h, b) =~= frames_in(h, p));
                assert(frames_in(h, c) =~= frames_in(h, s));
            },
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
    }
}

/// What came since `x` was forgotten came.
proof fn lemma_since_heard(h: Seq<Ev>, b: Seq<Act>, x: Addr, f: SpecFrame)
    requires
        times_in(frames_in(h, since_drop(h, b, x)), f) > 0,
    ensures
        times_in(frames_in(h, b), f) > 0,
    decreases b.len(),
{
    if b.len() > 0 && b.last() == (Act::Dropped { to: x }) {
        lemma_unsent_heard(h, b.drop_last(), x, f);
        assert(frames_in(h, b) =~= frames_in(h, b.drop_last()));
    } else if b.len() > 0 {
        let (p, s) = (b.drop_last(), since_drop(h, b.drop_last(), x));
        let c = s.push(b.last());
        assert(since_drop(h, b, x) == c);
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
        since_drop(h, b.push(e), x) == since_drop(h, b, x).push(e),
        frames_in(h, since_drop(h, b, x).push(e)) == frames_in(h, since_drop(h, b, x)),
        frames_out(h, since_drop(h, b, x).push(e)) == frames_out(h, since_drop(h, b, x)) + match e {
            Act::Sent { at, ps, .. } => frames_of(ev_now(h[at]), ev_peer(h[at]), ps),
            _ => Seq::<Fr>::empty(),
        },
{
    let a = b.push(e);
    let s = since_drop(h, b, x);
    assert(a.drop_last() =~= b);
    assert(s.push(e).drop_last() =~= s);
    assert(frames_in(h, a) =~= frames_in(h, b));
    assert(frames_in(h, s.push(e)) =~= frames_in(h, s));
    if !(e is Sent) {
        assert(frames_out(h, s.push(e)) =~= frames_out(h, s));
        assert(frames_out(h, s) + Seq::<Fr>::empty() =~= frames_out(h, s));
    }
}

/// An address answered after a quiet act had answered before it: an answer is in a packet opened, and a quiet act adds no frame.
proof fn lemma_quiet_answered(h: Seq<Ev>, b: Seq<Act>, e: Act, x: Addr, full: bool)
    requires
        quiet(h, b, e, x),
        answered_in(h, since_drop(h, b.push(e), x), x, full),
    ensures
        answered_in(h, since_drop(h, b, x), x, full),
{
    lemma_quiet_frames(h, b, e, x);
    let a = b.push(e);
    assert(a.drop_last() =~= b);
    assert(frames_in(h, a) == frames_in(h, b));
    assert forall|d: Seq<u8>| !#[trigger] answered_by(e, d) by {
        if answered_by(e, d) {
            let p = e->Opened_p;
            assert(p.frames.len() > 0);
            assert(frames_in(h, a).len() == frames_in(h, b).len() + p.frames.len());
        }
    }
    crate::counted::lemma_answered_push(h, since_drop(h, b, x), e, x, full);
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
        if answered_in(h, since_drop(h, a, x), x, false) {
            lemma_quiet_answered(h, b, e, x, false);
        } else {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
                && ev_peer(h[at]) == x);
            assert(a[i] == b[i]);
        }
    }
    if carried_full(h, a, x) {
        if answered_in(h, since_drop(h, a, x), x, true) {
            lemma_quiet_answered(h, b, e, x, true);
        } else {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
                && ev_peer(h[at]) == x);
            assert(a[i] == b[i]);
        }
    }
}

/// An answered challenge after a quiet act was sent before it.
proof fn lemma_quiet_unanswered(h: Seq<Ev>, b: Seq<Act>, e: Act, x: Addr, i: int)
    requires
        quiet(h, b, e, x),
        0 <= i < b.len() + 1,
        ask_met(h, b.push(e), i, x, true),
    ensures
        i < b.len(),
        ask_met(h, b, i, x, true),
{
    let a = b.push(e);
    lemma_quiet_frames(h, b, e, x);
    crate::counted::lemma_taken_same(h, b, e, x);
    if i == b.len() {
        assert(a[i] == e);
        let ps = e->Sent_ps;
        let k = choose|k: int| 0 <= k < frames_of(0, x, ps).len() && ((#[trigger] frames_of(0, x, ps)[k]).f matches SpecFrame::PathChallenge(d)
            && taken_for(h, a, x, d) == true);
        assert(frames_of(0, x, ps)[k].f is PathChallenge);
        crate::counted::lemma_taken_silent(h, b, x, frames_of(0, x, ps)[k].f->PathChallenge_0);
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
        forall|i: int| n < i < b.len() ==> !#[trigger] ask_met(h, b, i, x, true) && !came_from(h, b, i, x, t),
    ensures
        forall|i: int| n < i < b.push(e).len() ==> !#[trigger] ask_met(h, b.push(e), i, x, true) && !came_from(h, b.push(e), i, x, t),
{
    let a = b.push(e);
    assert forall|i: int| n < i < b.push(e).len() implies !#[trigger] ask_met(h, b.push(e), i, x, true) && !came_from(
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
        forall|m: int| n < m < b.len() ==> !#[trigger] ask_met(h, b, m, x, true) && !came_from(h, b, m, x, t),
    ensures
        !ask_met(h, b.push(e), i, x, true),
        !came_from(h, b.push(e), i, x, t),
{
    let a = b.push(e);
    if ask_met(h, a, i, x, true) {
        lemma_quiet_unanswered(h, b, e, x, i);
    }
    if i < b.len() {
        assert(a[i] == b[i] && a.take(i + 1) =~= b.take(i + 1));
        assert(!ask_met(h, b, i, x, true));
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
    hide(ask_met);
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
        ask_met(h, b, n, x, false),
    ensures
        ask_met(h, b.push(e), n, x, false),
{
    crate::counted::lemma_taken_same(h, b, e, x);
    assert(b.push(e)[n] == b[n]);
}

proof fn lemma_failed_parts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        failed_by(h, cfg, l, a, n, x),
    ensures
        0 <= n < a.len(),
        ask_met(h, a, n, x, false),
        ({
            let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
            &&& t <= time_of(h, a)
            &&& forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t)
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
        assert forall|n: int| 0 <= n < b.len() && #[trigger] ask_met(h, b, n, x, false) && {
            let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
            &&& t <= time_of(h, b)
            &&& forall|i: int| n < i < b.len() ==> !#[trigger] ask_met(h, b, i, x, true) && !came_from(h, b, i, x, t)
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

// =====================================================================================================================
// Runs of quiet acts
// =====================================================================================================================

/// `e` is quiet after any acts that got the frames `got`: it is no clock read either.
pub open spec fn calm(h: Seq<Ev>, got: Seq<Fr>, e: Act, x: Addr) -> bool {
    match e {
        Act::Opened { .. } | Act::Refused { .. } | Act::Path { .. } | Act::Dropped { .. } | Act::Tick { .. } => false,
        Act::Sent { at, ps, .. } => ev_peer(h[at]) == x ==> forall|i: int|
            0 <= i < frames_of(0, x, ps).len() ==> ((#[trigger] frames_of(0, x, ps)[i]).f matches SpecFrame::PathChallenge(d) ==> times_in(
                got,
                SpecFrame::PathResponse(d),
            ) == 0),
        _ => true,
    }
}

/// `a` is `b` and calm acts after it.
pub open spec fn calms(h: Seq<Ev>, got: Seq<Fr>, b: Seq<Act>, a: Seq<Act>, x: Addr) -> bool {
    &&& b.len() <= a.len()
    &&& a.take(b.len() as int) == b
    &&& forall|i: int| b.len() <= i < a.len() ==> calm(h, got, #[trigger] a[i], x)
}

pub proof fn lemma_calms_same(h: Seq<Ev>, got: Seq<Fr>, b: Seq<Act>, x: Addr)
    ensures
        calms(h, got, b, b, x),
{
    assert(b.take(b.len() as int) =~= b);
}

pub proof fn lemma_calms_push(h: Seq<Ev>, got: Seq<Fr>, b: Seq<Act>, a: Seq<Act>, e: Act, x: Addr)
    requires
        calms(h, got, b, a, x),
        calm(h, got, e, x),
    ensures
        calms(h, got, b, a.push(e), x),
{
    let c = a.push(e);
    assert(c.take(b.len() as int) =~= a.take(b.len() as int));
    assert forall|i: int| b.len() <= i < c.len() implies calm(h, got, #[trigger] c[i], x) by {
        if i < a.len() {
            assert(c[i] == a[i]);
        }
    }
}

pub proof fn lemma_calms_add(h: Seq<Ev>, got: Seq<Fr>, b: Seq<Act>, a: Seq<Act>, ys: Seq<Act>, x: Addr)
    requires
        calms(h, got, b, a, x),
        forall|i: int| 0 <= i < ys.len() ==> calm(h, got, #[trigger] ys[i], x),
    ensures
        calms(h, got, b, a + ys, x),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies calm(h, got, #[trigger] zs[i], x) by {
            assert(zs[i] == ys[i]);
        }
        lemma_calms_add(h, got, b, a, zs, x);
        assert(calm(h, got, ys[ys.len() - 1], x));
        lemma_calms_push(h, got, b, a + zs, ys.last(), x);
        assert((a + zs).push(ys.last()) =~= a + ys);
    }
}

/// `road_view`'s word on `x` outlasts calm acts.
pub proof fn lemma_calm_road(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, x: Addr)
    requires
        b.len() > 0,
        calms(h, frames_in(h, b), b, a, x),
        x == current_path(h, cfg, l, b) || path_failed(h, cfg, l, b, x),
    ensures
        x == current_path(h, cfg, l, a) || path_failed(h, cfg, l, a, x),
        frames_in(h, a) == frames_in(h, b),
    decreases a.len(),
{
    if a.len() == b.len() {
        assert(a =~= b) by {
            assert(a.take(b.len() as int) =~= a);
        }
    } else {
        let (c, e) = (a.drop_last(), a.last());
        assert(c.take(b.len() as int) =~= a.take(b.len() as int));
        assert forall|i: int| b.len() <= i < c.len() implies calm(h, frames_in(h, b), #[trigger] c[i], x) by {
            assert(c[i] == a[i]);
        }
        lemma_calm_road(h, cfg, l, b, c, x);
        assert(calm(h, frames_in(h, b), a[a.len() - 1], x));
        assert(c.push(e) =~= a);
        lemma_quiet_frames(h, c, e, x);
        lemma_quiet_road(h, cfg, l, c, e, x);
    }
}

// =====================================================================================================================
// Recovery's acts
// =====================================================================================================================

/// Recovery's acts are calm: none of them is a packet or names a path the connection is on.
pub proof fn lemma_run_calm(h: Seq<Ev>, got: Seq<Fr>, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int, x: Addr)
    ensures
        forall|m: int| 0 <= m < run_acts(r, addrs, i, j).len() ==> calm(h, got, #[trigger] run_acts(r, addrs, i, j)[m], x),
    decreases j - i,
{
    if !(j <= i || j <= 0 || j > r.steps.len()) {
        lemma_run_calm(h, got, r, addrs, i, j - 1, x);
        let p = run_acts(r, addrs, i, j - 1);
        let s = step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs);
        lemma_step_calm(h, got, r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs, x);
        assert forall|m: int| 0 <= m < (p + s).len() implies calm(h, got, #[trigger] (p + s)[m], x) by {
            if m < p.len() {
                assert((p + s)[m] == p[m]);
            } else {
                assert((p + s)[m] == s[m - p.len()]);
            }
        }
    }
}

proof fn lemma_step_calm(h: Seq<Ev>, got: Seq<Fr>, a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>, x: Addr)
    ensures
        forall|m: int| 0 <= m < step_acts(a, act, b, addrs).len() ==> calm(h, got, #[trigger] step_acts(a, act, b, addrs)[m], x),
{
    if let LdAct::Pump { mad, .. } = act {
        lemma_pumped_calm(h, got, a.v, b.v, mad, addrs, x);
    }
}

proof fn lemma_pumped_calm(h: Seq<Ev>, got: Seq<Fr>, v: SpecRecovery, w: SpecRecovery, mad: u64, addrs: Map<PathId, Addr>, x: Addr)
    ensures
        forall|m: int| 0 <= m < pump_acts(v, w, mad, addrs).len() ==> calm(h, got, #[trigger] pump_acts(v, w, mad, addrs)[m], x),
{
    if !(v.teardown > 0 || v.backlog.len() == 0 || v.backlog[0].gen != v.space_gen[v.backlog[0].space as int]) {
        let b = v.backlog[0];
        lemma_persist_calm(h, got, w, b, mad, addrs, b.records.len() as int, x);
        let ys = persist_acts(w, b, mad, addrs, b.records.len() as int);
        let a = pump_acts(v, w, mad, addrs);
        assert forall|m: int| 0 <= m < a.len() implies calm(h, got, #[trigger] a[m], x) by {
            if m > 0 {
                assert(a[m] == ys[m - 1]);
            }
        }
    }
}

proof fn lemma_persist_calm(h: Seq<Ev>, got: Seq<Fr>, v: SpecRecovery, b: SpecRecBatch, mad: u64, addrs: Map<PathId, Addr>, n: int, x: Addr)
    ensures
        forall|m: int| 0 <= m < persist_acts(v, b, mad, addrs, n).len() ==> calm(h, got, #[trigger] persist_acts(v, b, mad, addrs, n)[m], x),
    decreases n,
{
    if n > 0 {
        lemma_persist_calm(h, got, v, b, mad, addrs, n - 1, x);
        let xs = persist_acts(v, b, mad, addrs, n - 1);
        let ys = persist_acts(v, b, mad, addrs, n);
        assert(ys == xs || ys == xs.push(Act::Persist { to: slot_addr(addrs, b.records[n - 1].path) }));
        assert forall|m: int| 0 <= m < ys.len() implies calm(h, got, #[trigger] ys[m], x) by {
            if m < xs.len() {
                assert(ys[m] == xs[m]);
            }
        }
    }
}

// =====================================================================================================================
// The weave
// =====================================================================================================================

/// Calm acts woven with recovery's are calm.
pub proof fn lemma_weave_calm(h: Seq<Ev>, got: Seq<Fr>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int, x: Addr)
    requires
        b.len() > 0,
        0 <= n <= xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> calm(h, got, #[trigger] xs[i], x),
    ensures
        calms(h, got, b, weave(r, addrs, tx, o, b, xs, n), x),
    decreases n,
{
    lemma_calms_same(h, got, b, x);
    if n <= 0 {
        let ys = run_acts(r, addrs, o, stop(r, tx, o, xs, 0));
        lemma_run_calm(h, got, r, addrs, o, stop(r, tx, o, xs, 0), x);
        lemma_calms_add(h, got, b, b, ys, x);
    } else {
        lemma_weave_calm(h, got, r, addrs, tx, o, b, xs, n - 1, x);
        let a = weave(r, addrs, tx, o, b, xs, n - 1);
        let e = xs[n - 1];
        assert(calm(h, got, e, x));
        if !is_rec(e) {
            assert(moved(a, e) == e);
            lemma_calms_push(h, got, b, a, e, x);
        }
        let (i, j) = (stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n));
        lemma_run_calm(h, got, r, addrs, i, j, x);
        lemma_calms_add(h, got, b, put(a, e), run_acts(r, addrs, i, j), x);
    }
}

/// ... and the steps after the last.
pub proof fn lemma_woven_calm(h: Seq<Ev>, got: Seq<Fr>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, x: Addr)
    requires
        b.len() > 0,
        forall|i: int| 0 <= i < xs.len() ==> calm(h, got, #[trigger] xs[i], x),
    ensures
        calms(h, got, b, woven(r, addrs, tx, o, b, xs), x),
{
    let n = xs.len() as int;
    lemma_weave_calm(h, got, r, addrs, tx, o, b, xs, n, x);
    let a = weave(r, addrs, tx, o, b, xs, n);
    lemma_run_calm(h, got, r, addrs, stop(r, tx, o, xs, n), r.steps.len() as int, x);
    lemma_calms_add(h, got, b, a, run_acts(r, addrs, stop(r, tx, o, xs, n), r.steps.len() as int), x);
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// What HTTP/3 read and answered, and a reset, are calm.
pub proof fn lemma_said_calm(h: Seq<Ev>, got: Seq<Fr>, p: Option<SpecQuicServer>, q: SpecQuicServer, a: Seq<Act>, at: Option<(int, Seq<u8>)>, x: Addr)
    ensures
        forall|i: int| 0 <= i < said_acts(p, q, a, at).len() ==> calm(h, got, #[trigger] said_acts(p, q, a, at)[i], x),
{
    lemma_said_kind(p, q, a, at);
    assert forall|i: int| 0 <= i < said_acts(p, q, a, at).len() implies calm(h, got, #[trigger] said_acts(p, q, a, at)[i], x) by {
        assert(is_said(said_acts(p, q, a, at)[i]));
    }
}

/// The whole acts of a connection that stayed open: after calm acts of its own, calm ones, and no act that says where it is.
pub proof fn lemma_whole_calm(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, xs: Seq<Act>, x: Addr)
    requires
        b.len() > 0,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !strays(old, u, new, c),
        forall|i: int| 0 <= i < xs.len() ==> calm(h, frames_in(h, b), #[trigger] xs[i], x),
    ensures
        calms(h, frames_in(h, b), b, whole_one(old, u, new, c, b, xs), x),
{
    let q = new.slots[c].q.h3s.conn;
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    let a = woven(q.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
    lemma_woven_calm(h, frames_in(h, b), q.ld, new.slots[c].addrs, u is Transmit, o, b, xs, x);
    let n = b.len() as int;
    lemma_last_opened(a, n);
    assert(last_opened(a, n) == 0) by {
        if last_opened(a, n) != 0 {
            assert(calm(h, frames_in(h, b), a[last_opened(a, n) - 1], x));
        }
    }
    reveal(pathed);
}

/// The road step, of a unit that left slot `c`'s path as it was and put only calm acts after its connection's.
#[verifier::spinoff_prover]
pub proof fn lemma_view_calm(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int)
    requires
        0 <= k < units.len(),
        j == led_of(run, units, k).0.who[c],
        led_of(run, units, k + 1).0.who[c] == j,
        road(run[k + 1], c) == road(run[k], c),
        run[k + 1].slots[c].addrs.contains_key(run[k + 1].slots[c].q.h3s.conn.paths.paths.active_spec()),
        road_view(h, cfg, ls, run, units, k, c),
        whole_of(run, units, k)[j].len() > 0,
        calms(h, frames_in(h, whole_of(run, units, k)[j]), whole_of(run, units, k)[j], whole_of(run, units, k + 1)[j], road(run[k], c)),
    ensures
        road_view(h, cfg, ls, run, units, k + 1, c),
{
    lemma_calm_road(h, cfg, ls[j], whole_of(run, units, k)[j], whole_of(run, units, k + 1)[j], road(run[k], c));
}

/// A unit that takes no datagram up, pumps none, sends nothing and sees no event puts nothing after a connection's acts but what
/// HTTP/3 read and answered.
#[verifier::opaque]
pub open spec fn said_only(u: Unit) -> bool {
    u is Timer || u is Slot || u is Part || u is Deferred || u is Dropped
}

#[verifier::spinoff_prover]
proof fn lemma_said_moved(h: Seq<Ev>, got: Seq<Fr>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        said_only(u),
        unit_at(h, old, u, new, w, w2),
        u matches Unit::Slot { c: d } ==> old.slots.contains_key(d),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c),
        new.slots.contains_key(c),
    ensures
        ({
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            forall|i: int| 0 <= i < xs.len() ==> calm(h, got, #[trigger] xs[i], x)
        }),
{
    reveal(said_only);
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    let j = w.who[c];
    let m = moved_next(old, u, new, w);
    let g = said_next(old, new, m);
    assert(acts_next(old, u, new, w) == g) by {
        reveal(acts_next);
    }
    lemma_leader(old, w, c);
    assert(m.who.contains_key(c) && m.who[c] == j && m.ls.len() == w.ls.len() && m.ls[j] == w.ls[j] && led(m, j) && leader(m, j) == c) by {
        reveal(moved_next);
        match u {
            Unit::Slot { c: d } if !new.slots.contains_key(d) => {
                assert(m == gone_next(old, w, d));
                assert(d != c);
                assert(w.who.contains_key(d)) by {
                    assert(old.slots.dom().contains(d));
                }
                assert(w.who[d] != j);
                assert(m.who == w.who.remove(d));
                assert(m.who.contains_key(c));
                assert forall|e: ConnId| #[trigger] m.who.contains_key(e) && m.who[e] == j implies e == c by {}
                            },
            _ => {
                assert(m == w);
            },
        }
    }
    assert(w2.ls[j].acts == g.ls[j].acts);
    let p = conn_in(old, c);
    let q = new.slots[c].q;
    let at = taken_up(old, new);
    let ys = said_acts(p, q, w.ls[j].acts, at);
    assert(g.ls[j].acts == w.ls[j].acts + ys);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(xs =~= ys);
    lemma_said_calm(h, got, p, q, w.ls[j].acts, at, x);
}

/// ... so its whole acts grew by calm ones.
#[verifier::spinoff_prover]
proof fn lemma_said_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        said_only(units[k]),
        units[k] matches Unit::Slot { c: d } ==> run[k].slots.contains_key(d),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        road(run[k + 1], c) == road(run[k], c),
    ensures
        open_one(run, units, k, c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        ({
            let j = led_of(run, units, k).0.who[c];
            let b = whole_of(run, units, k)[j];
            &&& b.len() > 0
            &&& calms(h, frames_in(h, b), b, whole_of(run, units, k + 1)[j], road(run[k], c))
        }),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let fs = whole_of(run, units, k);
    lemma_said_lives(h, cfg, run, units, k, c);
    lemma_seen_time(h, cfg, run, units, k, c);
    let j = w.who[c];
    let b = fs[j];
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_said_moved(h, frames_in(h, b), old, u, new, w, w2, c, road(old, c));
    lemma_whole_calm(h, old, u, new, c, b, xs, road(old, c));
}

/// What `road_facts` says of the lives and of who leads `c`.
#[verifier::spinoff_prover]
proof fn lemma_unit_parts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        old.slots.contains_key(c),
    ensures
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c),
{
    reveal(road_facts);
    assert(unit_at(h, old, u, new, w, w2));
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    assert(old.slots.dom().contains(c));
}

/// The same life leads `c` after the unit. (`lemma_same_who` says far more, which a caller pays for.)
#[verifier::spinoff_prover]
proof fn lemma_who_kept(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
    ensures
        w2.who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
{
    lemma_same_who(h, old, u, new, w, w2, c);
}

/// The whole acts of the life that `c` led before the unit and leads after it, its connection open.
#[verifier::spinoff_prover]
proof fn lemma_next_one(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        w2.who[c] == j,
        0 <= j < w.ls.len(),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        whole_next(old, u, new, w, w2, fs)[j] == whole_one(old, u, new, c, fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int)),
{
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
}

/// What the two views of such a unit say of the life that `c` leads.
#[verifier::spinoff_prover]
proof fn lemma_said_lives(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
    ensures
        ({
            let (old, u, new) = (run[k], units[k], run[k + 1]);
            let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
            let j = w.who[c];
            &&& open_one(run, units, k, c)
            &&& acts_as(w2, acts_next(old, u, new, w))
            &&& unit_at(h, old, u, new, w, w2)
            &&& w.who.contains_key(c)
            &&& w2.who[c] == j
            &&& new.slots.contains_key(c)
            &&& new.slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& whole_of(run, units, k + 1)[j] == whole_one(old, u, new, c, whole_of(run, units, k)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))
        }),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_road_facts(h, cfg, run, units, k);
    lemma_unit_parts(h, old, u, new, w, w2, whole_of(run, units, k), c);
    lemma_who_kept(h, old, u, new, w, w2, c);
    lemma_was_open(h, cfg, run, units, k, c);
    assert(0 <= w.who[c] < w.ls.len()) by {
        assert(world_ok(old, w)) by {
            reveal(unit_at);
        }
    }
    lemma_next_one(h, old, u, new, w, w2, whole_of(run, units, k), c, w.who[c]);
}

/// The road step, of such a unit that left the connection's path where it was. (A timer may not: a path fails validation there.)
#[verifier::spinoff_prover]
pub proof fn lemma_road_said(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        said_only(units[k]),
        units[k] matches Unit::Slot { c: d } ==> run[k].slots.contains_key(d),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        open_one(run, units, k, c) ==> road_view(h, cfg, ls, run, units, k, c),
        road(run[k + 1], c) == road(run[k], c),
        run[k + 1].slots[c].addrs.contains_key(run[k + 1].slots[c].q.h3s.conn.paths.paths.active_spec()),
    ensures
        road_view(h, cfg, ls, run, units, k + 1, c),
{
    lemma_said_step(h, cfg, run, units, k, c);
    lemma_view_calm(h, cfg, ls, run, units, k, c, led_of(run, units, k).0.who[c]);
}

/// Such a call leaves the connection's path, and the address of it.
#[verifier::spinoff_prover]
proof fn lemma_shell_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Slot || units[k] is Part || units[k] is Deferred || units[k] is Dropped,
        unit_step(run[k], units[k], run[k + 1]),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.has(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
    ensures
        road(run[k + 1], c) == road(run[k], c),
        run[k + 1].slots[c].addrs.contains_key(run[k + 1].slots[c].q.h3s.conn.paths.paths.active_spec()),
        units[k] matches Unit::Slot { c: d } ==> run[k].slots.contains_key(d),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    lemma_active_address(h, cfg, run, units, k, c);
    let q = old.slots[c].q;
    assert(holds_active(q));
    match u {
        Unit::Slot { c: d } => {
            if d == c {
                assert(new.slots.contains_key(c)) by {
                    lemma_road_facts(h, cfg, run, units, k);
                    let w2 = led_of(run, units, k + 1).0;
                    assert(world_ok(new, w2)) by {
                        reveal(road_facts);
                        reveal(unit_at);
                    }
                    assert(w2.who.dom().contains(c));
                }
                lemma_moved_active(q, new.slots[c].q);
            }
        },
        Unit::Part { c: d, end, now } => {
            if d == c {
                lemma_part_active(q, end, now, new.slots[c].q);
            }
        },
        _ => {},
    }
    assert(u matches Unit::Slot { c: d } ==> old.slots.contains_key(d)) by {
        reveal(unit_step);
    }
}

/// The shell's own calls on a connection, and the parts of its stop, leave its path.
#[verifier::spinoff_prover]
pub proof fn lemma_road_shell(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Slot || units[k] is Part || units[k] is Deferred || units[k] is Dropped,
        unit_step(run[k], units[k], run[k + 1]),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.has(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
        open_one(run, units, k, c) ==> road_view(h, cfg, ls, run, units, k, c),
    ensures
        road_view(h, cfg, ls, run, units, k + 1, c),
{
    lemma_shell_path(h, cfg, run, units, k, c);
    assert(said_only(units[k])) by {
        reveal(said_only);
    }
    lemma_road_said(h, cfg, ls, run, units, k, c);
}

// =====================================================================================================================
// A transmit
// =====================================================================================================================

/// The connection's poll leaves the active path where it was (`path_heard::paths_sent`).
#[verifier::spinoff_prover]
proof fn lemma_poll_active(a: SpecH3Server, b: SpecH3Server, now: u64, dg: Option<SpecOutDatagram>)
    requires
        h3s_step_transmit(a, b, now, dg),
    ensures
        b.conn.paths.paths.active_spec() == a.conn.paths.paths.active_spec(),
{
    reveal(h3s_step_transmit);
    reveal(paths_sent);
}

/// Nor does the key update, or the close at the AEAD's limit.
#[verifier::spinoff_prover]
proof fn lemma_closed_active(a: SpecQuicServer, m: SpecQuicServer, now: u64, sends: bool)
    requires
        qs_aead_close(qs_updated(a, now, sends), m, now),
    ensures
        m.h3s.conn.paths.paths == a.h3s.conn.paths.paths,
{
    let v = qs_updated(a, now, sends);
    assert(v.h3s == a.h3s);
    if m != v {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_paths_kept(m.h3s.conn, v.h3s.conn);
    }
}

/// The two halves of a send.
#[verifier::spinoff_prover]
proof fn lemma_send_mid(a: SpecQuicServer, now: u64, b: SpecQuicServer, p: Option<PathId>, out: Seq<u8>) -> (m: SpecQuicServer)
    requires
        transmit_step(a, now, b, p, out),
    ensures
        qs_aead_close(qs_updated(a, now, p is Some), m, now),
        qs_tx_kp(m, now, b, p, out),
{
    reveal(transmit_step);
    choose|m: SpecQuicServer| #[trigger] qs_aead_close(qs_updated(a, now, p is Some), m, now) && qs_tx_kp(m, now, b, p, out)
}

#[verifier::spinoff_prover]
proof fn lemma_kp_active(m: SpecQuicServer, now: u64, b: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        qs_tx_kp(m, now, b, p, out),
    ensures
        b.h3s.conn.paths.paths.active_spec() == m.h3s.conn.paths.paths.active_spec(),
{
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, b.h3s, now, dg) && (p is Some <==> dg is Some) && (dg matches Some(x)
        ==> p == Some(x.path));
    lemma_poll_active(m.h3s, b.h3s, now, dg);
}

/// A send leaves the active path where it was.
proof fn lemma_send_active(a: SpecQuicServer, now: u64, b: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(a, now, b, p, out),
    ensures
        b.h3s.conn.paths.paths.active_spec() == a.h3s.conn.paths.paths.active_spec(),
{
    let m = lemma_send_mid(a, now, b, p, out);
    lemma_closed_active(a, m, now, p is Some);
    lemma_kp_active(m, now, b, p, out);
}

/// ... and so do those of a chain.
proof fn lemma_chain_active(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int)
    requires
        0 <= i <= k < chain.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, j),
    ensures
        chain[i].h3s.conn.paths.paths.active_spec() == chain[0].h3s.conn.paths.paths.active_spec(),
    decreases i,
{
    if i > 0 {
        lemma_chain_active(h, n0, s0, now, paths, chain, k, i - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, i - 1));
        lemma_send_active(chain[i - 1], now, chain[i - 1 + 1], Some(paths[i - 1]), ev_data(h[n0 + i - 1]));
    }
}

/// A transmit leaves the slot's path, and the address of it.
#[verifier::spinoff_prover]
proof fn lemma_transmit_path(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
    ensures
        new.slots[slot].addrs == old.slots[slot].addrs,
        new.slots[slot].q.h3s.conn.paths.paths.active_spec() == old.slots[slot].q.h3s.conn.paths.paths.active_spec(),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_active(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k, k);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        lemma_send_active(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

/// Open (row in docs/areas/cl-recpaths5.md): what the unit `k` put after the acts of `c`'s life is calm for the path `c` is on, that
/// is, no PATH_CHALLENGE it sent there has a response among the frames the life had got.
pub open spec fn sends_calm(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let j = w.who[c];
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    forall|i: int| 0 <= i < xs.len() ==> calm(h, frames_in(h, whole_of(run, units, k)[j]), #[trigger] xs[i], road(run[k], c))
}

/// The road step, of a transmit.
#[verifier::spinoff_prover]
pub proof fn lemma_road_transmit(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Transmit,
        sent_ok(run[k], units[k]->Transmit_slot, units[k]->Transmit_now, run[k + 1]),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.has(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
        open_one(run, units, k, c) ==> road_view(h, cfg, ls, run, units, k, c),
        sends_calm(h, run, units, k, c),
    ensures
        road_view(h, cfg, ls, run, units, k + 1, c),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    lemma_active_address(h, cfg, run, units, k, c);
    let slot = u->Transmit_slot;
    if slot == c {
        lemma_transmit_path(old, slot, u->Transmit_now, new);
    } else {
        assert(new.slots[c] == old.slots[c]);
    }
    lemma_sent_step(h, cfg, run, units, k, c);
    lemma_view_calm(h, cfg, ls, run, units, k, c, led_of(run, units, k).0.who[c]);
}

/// ... whose whole acts grew by calm ones.
#[verifier::spinoff_prover]
proof fn lemma_sent_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        sends_calm(h, run, units, k, c),
        units[k] is Transmit,
    ensures
        open_one(run, units, k, c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        ({
            let j = led_of(run, units, k).0.who[c];
            let b = whole_of(run, units, k)[j];
            &&& b.len() > 0
            &&& calms(h, frames_in(h, b), b, whole_of(run, units, k + 1)[j], road(run[k], c))
        }),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_said_lives(h, cfg, run, units, k, c);
    lemma_seen_time(h, cfg, run, units, k, c);
    let j = w.who[c];
    let b = whole_of(run, units, k)[j];
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_whole_calm(h, old, u, new, c, b, xs, road(old, c));
}

} // verus!
