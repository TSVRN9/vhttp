//! Which addresses the client has proved, which carry a QUIC packet, and in what order they were proved, by the acts of a connection's whole
//! life (RFC 9000 §8.2.3, §8.2.4, §9.3.2, §14.2; carryover mm-path-act). `master::path_back` asks it: what a server may take from the acts
//! (`proven`, `too_small`) and what it must (`proven_sure`, `small_sure`). `conn_proved` ties both to the paths of the connection; this file
//! says so of a unit that sends nothing, `proved_run.rs` of the others and of the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::answered::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::roads::plains;
use crate::waited::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{ahead, hist_ran, is_note, noted, restarts, size_open, starts_by, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_out::*;
use quic::api_spec::path_run::*;
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::path::PathState;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::followed::rx_ends;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// Path `p` has the address `x`.
pub open spec fn on_addr(m: Map<PathId, Addr>, p: PathId, x: Addr) -> bool {
    m.contains_key(p) && m[p] == x
}

/// What path `p` of `k` came to.
pub open spec fn val(k: SpecConn, p: PathId) -> PathVal {
    val_run(tr(k.paths.paths, p))
}

/// It waits for the answer to a challenge with the data `d`, one in 1200 bytes if `full`.
pub open spec fn waits_for(v: PathVal, d: Seq<u8>, full: bool) -> bool {
    !v.owed && (v.challenge matches Some(c) && c.0@ == d && (full ==> c.2))
}

/// A challenge that the server has to wait for, it waits for.
#[verifier::opaque]
pub open spec fn sure_waits(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    forall|i: int, d: Seq<u8>, x: Addr| #[trigger] sure_out(h, f, i, d, x) ==> exists|p: PathId| #[trigger] on_addr(m, p, x) && waits_for(val(k, p), d, full_dgram(h, f[i]))
}

/// A validated path's address was proved.
#[verifier::opaque]
pub open spec fn valid_told(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) && val(k, p).state is Validated ==> proven(h, f, m[p])
}

/// The addresses it has to take for proved are those of validated paths ...
#[verifier::opaque]
pub open spec fn sure_proved(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    forall|x: Addr| #[trigger] proven_sure(h, f, x) ==> exists|p: PathId| #[trigger] on_addr(m, p, x) && val(k, p).state is Validated
}

/// ... and those it has to know to carry 1200 bytes are of paths that did.
#[verifier::opaque]
pub open spec fn sure_full(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    forall|x: Addr| #[trigger] carried_sure(h, f, x) ==> exists|p: PathId| #[trigger] on_addr(m, p, x) && val(k, p).mtu_ok
}

/// A path that carried 1200 bytes did so by the acts.
#[verifier::opaque]
pub open spec fn full_told(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) && val(k, p).mtu_ok ==> carried_full(h, f, m[p])
}

/// A path found too small was found so by an act ...
#[verifier::opaque]
pub open spec fn small_told(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) && val(k, p).mtu_failed ==> exists|n: int| #[trigger] small_at(h, f, n, m[p])
}

/// ... and an address that the acts say it must have found too small is that of such a path.
#[verifier::opaque]
pub open spec fn small_known(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    forall|x: Addr| #[trigger] small_sure(h, f, x) ==> exists|p: PathId| #[trigger] on_addr(m, p, x) && val(k, p).mtu_failed
}

/// Each act that the server had to take for a proof of `x` stands no later than one that proved `y`.
#[verifier::opaque]
pub open spec fn proved_by(h: Seq<Ev>, f: Seq<Act>, x: Addr, y: Addr) -> bool {
    forall|n: int| #[trigger] proves_sure(h, f, n, x) ==> exists|i: int| i >= n && #[trigger] proves_at(h, f, i, y)
}

/// The order of the validation history is the acts'.
#[verifier::opaque]
pub open spec fn in_order(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    forall|p: PathId, q: PathId| #[trigger] ahead(k.paths.paths.hist_spec(), p, q) ==> m.contains_key(p) && m.contains_key(q) && proved_by(h, f, m[p], m[q])
}

/// A challenge in 1200 bytes that it waits on is out by the acts.
#[verifier::opaque]
pub open spec fn full_waits(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) && !val(k, p).owed && (val(k, p).challenge matches Some(c) && c.2) ==> full_out(h, f, (val(k, p).challenge->0).0@, m[p])
}

/// A challenge with the data `d` is out to `x` in 1200 bytes.
#[verifier::opaque]
pub open spec fn full_out(h: Seq<Ev>, f: Seq<Act>, d: Seq<u8>, x: Addr) -> bool {
    exists|i: int| #[trigger] out_at(h, f, i, d, x) && full_dgram(h, f[i])
}

/// The slot has two addresses.
pub open spec fn two_known(m: Map<PathId, Addr>) -> bool {
    exists|p: PathId, q: PathId| #[trigger] m.contains_key(p) && #[trigger] m.contains_key(q) && m[p] != m[q]
}

/// A connection asks for an answer only once it knows two addresses.
#[verifier::opaque]
pub open spec fn starts_two(k: SpecConn, m: Map<PathId, Addr>) -> bool {
    forall|p: PathId, n: int| 0 <= n < tr(k.paths.paths, p).len() && #[trigger] tr(k.paths.paths, p)[n] is Started ==> two_known(m)
}

/// All of it, of the connection `k` whose paths have the addresses `m`, after the acts `f`.
pub open spec fn conn_proved(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    &&& sure_waits(h, k, m, f)
    &&& valid_told(h, k, m, f)
    &&& sure_proved(h, k, m, f)
    &&& sure_full(h, k, m, f)
    &&& full_told(h, k, m, f)
    &&& small_told(h, k, m, f)
    &&& small_known(h, k, m, f)
    &&& in_order(h, k, m, f)
    &&& full_waits(h, k, m, f)
    &&& starts_two(k, m)
}

// =====================================================================================================================
// The acts: more of them, and fewer
// =====================================================================================================================

/// The first acts are the same.
pub proof fn lemma_cut(b: Seq<Act>, g: Seq<Act>, n: int)
    requires
        b.is_prefix_of(g),
        0 <= n <= b.len(),
    ensures
        g.take(n) == b.take(n),
        n < b.len() ==> g[n] == b[n],
{
    assert(g.take(b.len() as int) == b);
    assert(g.take(n) =~= b.take(n));
    if n < b.len() {
        assert(g.take(b.len() as int)[n] == g[n]);
    }
}

proof fn lemma_off_cut(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, m: int, x: Addr)
    requires
        b.is_prefix_of(g),
        0 <= m < b.len(),
    ensures
        moves_off(h, b, m, x) == moves_off(h, g, m, x),
{
    lemma_cut(b, g, m);
    lemma_cut(b, g, m + 1);
}

/// What the server has to wait for still, it had to before.
pub proof fn lemma_sure_cut(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, i: int, d: Seq<u8>, x: Addr)
    requires
        b.is_prefix_of(g),
        i < b.len(),
        sure_out(h, g, i, d, x),
    ensures
        sure_out(h, b, i, d, x),
        b[i] == g[i],
{
    lemma_cut(b, g, i);
    assert(asks_at(h, b, i, d, x));
    assert(!answered_since(b, i, d)) by {
        if answered_since(b, i, d) {
            let n = choose|n: int| i < n < b.len() && answered_by(#[trigger] b[n], d);
            lemma_cut(b, g, n);
            assert(answered_by(g[n], d));
            assert(answered_since(g, i, d));
        }
    }
    assert(!asks_else(h, b, d, x)) by {
        if asks_else(h, b, d, x) {
            lemma_else_grows(h, b, g, d, x);
        }
    }
    assert forall|m: int| i < m < b.len() implies !ends_wait(#[trigger] b[m], x) by {
        lemma_cut(b, g, m);
        assert(!ends_wait(g[m], x));
    }
    assert forall|m: int| i < m < b.len() implies !#[trigger] moves_off(h, b, m, x) by {
        lemma_off_cut(h, b, g, m, x);
        assert(!moves_off(h, g, m, x));
    }
}

pub proof fn lemma_else_grows(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, d: Seq<u8>, x: Addr)
    requires
        b.is_prefix_of(g),
        asks_else(h, b, d, x),
    ensures
        asks_else(h, g, d, x),
{
    let (n, y) = choose|n: int, y: Addr| y != x && #[trigger] asks_at(h, b, n, d, y);
    lemma_cut(b, g, n);
    assert(asks_at(h, g, n, d, y));
}

/// So is a proof that it had to take.
pub proof fn lemma_answer_cut(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, n: int, i: int, d: Seq<u8>, x: Addr)
    requires
        b.is_prefix_of(g),
        n < b.len(),
        sure_answer(h, g, n, i, d, x),
    ensures
        sure_answer(h, b, n, i, d, x),
        b[i] == g[i],
{
    lemma_cut(b, g, n);
    lemma_cut(b, g, i);
    lemma_off_cut(h, b, g, n, x);
    if n + 1 < b.len() {
        lemma_cut(b, g, n + 1);
        lemma_off_cut(h, b, g, n + 1, x);
    }
}

pub proof fn lemma_proof_cut(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, n: int, x: Addr)
    requires
        b.is_prefix_of(g),
        n < b.len(),
        proves_sure(h, g, n, x),
    ensures
        proves_sure(h, b, n, x),
{
    lemma_cut(b, g, n);
    assert forall|m: int| n < m < b.len() implies #[trigger] b[m] != (Act::Dropped { to: x }) by {
        lemma_cut(b, g, m);
        assert(g[m] != (Act::Dropped { to: x }));
    }
    if exists|i: int, d: Seq<u8>| #[trigger] sure_answer(h, g, n, i, d, x) {
        let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] sure_answer(h, g, n, i, d, x);
        lemma_answer_cut(h, b, g, n, i, d, x);
    }
}

pub proof fn lemma_proves_grows(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, n: int, x: Addr)
    requires
        b.is_prefix_of(g),
        n < b.len(),
    ensures
        proves_at(h, b, n, x) == proves_at(h, g, n, x),
{
    if 0 <= n {
        lemma_cut(b, g, n);
    }
}

/// None of the acts from the `n`th on forgets a path.
pub open spec fn undropped(g: Seq<Act>, n: int) -> bool {
    forall|i: int| n <= i < g.len() ==> !((#[trigger] g[i]) is Dropped)
}

proof fn lemma_frames_grow(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>)
    requires
        b.is_prefix_of(g),
    ensures
        frames_in(h, b).is_prefix_of(frames_in(h, g)),
    decreases g.len(),
{
    if b.len() == g.len() {
        assert(b =~= g);
        assert(frames_in(h, g).take(frames_in(h, g).len() as int) =~= frames_in(h, g));
    } else {
        let c = g.drop_last();
        assert(b.is_prefix_of(c)) by {
            assert(c.take(b.len() as int) =~= g.take(b.len() as int));
        }
        lemma_frames_grow(h, b, c);
        let (r, s, t) = (frames_in(h, b), frames_in(h, c), frames_in(h, g));
        assert(t.take(s.len() as int) =~= s);
        assert(t.take(r.len() as int) =~= s.take(r.len() as int));
    }
}

/// An answer opened is among the frames that came.
pub proof fn lemma_answer_in(h: Seq<Ev>, a: Seq<Act>, n: int, d: Seq<u8>)
    requires
        0 <= n < a.len(),
        answered_by(a[n], d),
    ensures
        times_in(frames_in(h, a), SpecFrame::PathResponse(d)) > 0,
{
    let b = a.take(n + 1);
    let r = SpecFrame::PathResponse(d);
    lemma_frames_grow(h, b, a);
    assert(b.last() == a[n]);
    if let Act::Opened { at, p, .. } = a[n] {
        let s = frs(p.kind, p.pn, time_of(h, b), ev_peer(h[at]), p.frames);
        let j = choose|j: int| 0 <= j < p.frames.len() && p.frames[j] == r;
        assert(s[j].f == r);
        let o = frames_in(h, b.drop_last()).len();
        assert(frames_in(h, b)[o + j] == s[j]);
        assert(frames_in(h, a).take(frames_in(h, b).len() as int)[o + j] == frames_in(h, a)[o + j]);
        crate::reason_ids::lemma_times_some(frames_in(h, a), r, o + j);
    }
}

pub proof fn lemma_full_grows(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, x: Addr)
    requires
        b.is_prefix_of(g),
        undropped(g, b.len() as int),
        carried_full(h, b, x),
    ensures
        carried_full(h, g, x),
{
    if exists|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
        let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x);
        lemma_cut(b, g, i);
        assert(g[i] == b[i]);
    } else {
        let i = choose|i: int| 0 <= i < b.len() && #[trigger] challenged(h, b, i, x, true) && ev_data(h[b[i]->Sent_at]).len() >= 1200
            && forall|m: int| i < m < b.len() ==> #[trigger] b[m] != (Act::Dropped { to: x });
        lemma_cut(b, g, i);
        lemma_frames_grow(h, b, g);
        let (r, t) = (frames_in(h, b), frames_in(h, g));
        assert(challenged(h, g, i, x, true)) by {
            let fs = frames_of(0, x, b[i]->Sent_ps);
            let v = choose|v: int| 0 <= v < fs.len() && ((#[trigger] fs[v]).f matches SpecFrame::PathChallenge(d) && times_in(r, SpecFrame::PathResponse(d)) > 0);
            let e = SpecFrame::PathResponse(fs[v].f->PathChallenge_0);
            let z = crate::client_reset::lemma_times_in(r, e);
            assert(t.take(r.len() as int)[z] == t[z]);
            crate::reason_ids::lemma_times_some(t, e, z);
        }
        assert forall|m: int| i < m < g.len() implies #[trigger] g[m] != (Act::Dropped { to: x }) by {
            if m < b.len() {
                lemma_cut(b, g, m);
                assert(b[m] != (Act::Dropped { to: x }));
            }
        }
    }
}

pub proof fn lemma_small_grows(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, n: int, x: Addr)
    requires
        b.is_prefix_of(g),
        small_at(h, b, n, x),
    ensures
        small_at(h, g, n, x),
{
    lemma_cut(b, g, n);
    let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] out_at(h, b.take(n), i, d, x) && ev_data(h[b[i]->Sent_at]).len() >= 1200;
    assert(b.take(n)[i] == b[i]);
    lemma_cut(b, g, i);
}

/// What the server had to find of the size before the act `n`, it had to then.
pub proof fn lemma_small_cut(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, n: int, x: Addr)
    requires
        b.is_prefix_of(g),
        undropped(g, b.len() as int),
        n < b.len(),
        small_sure_at(h, g, n, x),
    ensures
        small_sure_at(h, b, n, x),
{
    lemma_cut(b, g, n);
    let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] sure_out(h, g.take(n), i, d, x) && full_dgram(h, g[i]);
    assert(g.take(n)[i] == g[i]);
    lemma_cut(b, g, i);
    assert(sure_out(h, b.take(n), i, d, x) && full_dgram(h, b[i]));
    if carried_full(h, b, x) {
        lemma_full_grows(h, b, g, x);
    }
    assert forall|m: int| n < m implies !#[trigger] proves_at(h, b, m, x) by {
        if m < b.len() {
            lemma_proves_grows(h, b, g, m, x);
            assert(!proves_at(h, g, m, x));
        }
    }
}

// =====================================================================================================================
// Where the connection is
// =====================================================================================================================

/// It did not move away from `x`, act by act.
pub proof fn lemma_never_off(h: Seq<Ev>, g: Seq<Act>, lo: int, hi: int, x: Addr)
    requires
        0 <= lo <= hi <= g.len(),
        on_path(h, g.take(lo)) == x,
        forall|m: int| lo <= m < hi ==> !#[trigger] moves_off(h, g, m, x),
    ensures
        on_path(h, g.take(hi)) == x,
    decreases hi,
{
    if lo < hi {
        lemma_never_off(h, g, lo, hi - 1, x);
        assert(!moves_off(h, g, hi - 1, x));
    }
}

/// Acts that open no packet and name no path leave it where it is.
pub proof fn lemma_on_still(h: Seq<Ev>, g: Seq<Act>, lo: int, hi: int)
    requires
        0 < lo <= hi <= g.len(),
        forall|m: int| lo <= m < hi ==> !((#[trigger] g[m]) is Opened) && !(g[m] is Path),
    ensures
        on_path(h, g.take(hi)) == on_path(h, g.take(lo)),
    decreases hi,
{
    if lo < hi {
        lemma_on_still(h, g, lo, hi - 1);
        let a = g.take(hi);
        assert(a.last() == g[hi - 1]);
        assert(a.drop_last() =~= g.take(hi - 1));
    }
}

} // verus!
