//! RFC 9000 §8.2.1: a datagram with a PATH_CHALLENGE or a PATH_RESPONSE has 1200 bytes, unless the anti-amplification limit does not let them
//! go (master clause B, `full_fits`). quic says it by what each path's history counts (`conn_counted::lemma_path_sized`). Here that count is no
//! less than the bytes of the datagrams from the path's address of which the life opened a packet: a path's history begins with the
//! datagram whose packet added it, and counts every datagram the connection is given there since, opened or not (`path_room`). By induction
//! over the run (docs/areas/cl-actok.md).
//!
//! Nor is the address `validated` where one is smaller. quic sends it only as the first datagram of a path it did not validate: so no
//! PATH_CHALLENGE went there that could have been answered, in time or late (docs/rca/2026-12-28-late-path-response.md), and no Handshake
//! packet came from there, for one validates the path (`hs_at_home`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::*;
use crate::amps::rest_kept;
use crate::amps_low::{counting, lemma_counted_before};
use crate::drain_told::lemma_as_over;
use quictls::ends::lemma_over_transmit;
use crate::blind_rest::{alike, lemma_act_in};
use crate::credit::{lemma_none_sent, lemma_step_of};
use crate::exact::*;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::opened_from::*;
use crate::outs::*;
use crate::recs::{addrs_grew, recs_told};
use crate::slot_paths::{lemma_slots_on_paths, slots_on_paths};
use crate::strip::*;
use crate::theorem::*;
use crate::when_came::*;
use quic::amp::{lacks_room, recv_sum, sent_sum, validated_in, AmpEv};
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::conn_counted::*;
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_on::of_send;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::p10a::tp_for;
use quic::api_spec::path_heard::{tr, tr_grew};
use quic::conn::carries_path_frame;
use quic::datagram::{out_datagram_len, PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_acts::got_pkts;
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{stash_on_path, SpecQuicServer, SpecRand};
use quictls::glue::TlsCall;
use quictls::qsg::feds::*;
use quictls::qsg::newpath::lemma_stash_held;
use quictls::qsg::recs::last_dgram;
use quictls::qsg::sends::lemma_sent_transmit;

verus! {

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// Of the packets `ps` of the datagram `h[at]`, sent after the acts `a`: with a path frame it is of full size, or goes to an address not validated
/// with no room for it to be.
#[verifier::opaque]
pub open spec fn sized(h: Seq<Ev>, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    (exists|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (ps[i].frames[j] is PathChallenge || ps[i].frames[j] is PathResponse))
        ==> ev_data(h[at]).len() >= quic::codes::MIN_INITIAL_DATAGRAM || !(validated(h, a, ev_peer(h[at])) || full_fits(
            h,
            a,
            at as nat,
            ev_peer(h[at]),
        ))
}

pub open spec fn act_sized(h: Seq<Ev>, a: Seq<Act>, x: Act) -> bool {
    x matches Act::Sent { at, ps, .. } ==> sized(h, a, at, ps)
}

#[verifier::opaque]
pub open spec fn lives_sized(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() ==> act_sized(h, ls[j].acts.take(i), #[trigger] ls[j].acts[i])
}

// =====================================================================================================================
// What a path's history counts
// =====================================================================================================================

/// The bytes that life `j` received from `from` in the events from `f` to `n`.
pub open spec fn sum_from(h: Seq<Ev>, o: Map<int, int>, j: int, f: int, n: int, from: Addr) -> nat
    decreases n,
{
    if n <= 0 || n <= f || n > h.len() {
        0
    } else {
        sum_from(h, o, j, f, n - 1, from) + match h[n - 1] {
            Ev::Recv { from: x, bytes, .. } if x == from && o.contains_key(n - 1) && o[n - 1] == j => bytes.len(),
            _ => 0,
        }
    }
}

/// The history `t` of a path to `from` counts all that life `j` received from there since `h[f]`, of the `n` events so far, and is all it sent
/// there; every packet from there that opened came since, and so did the datagram `d`, if it is kept.
pub open spec fn path_room(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, t: Seq<AmpEv>, from: Addr, d: Option<Seq<u8>>, f: int) -> bool {
    &&& 0 <= f <= n
    &&& sum_from(h, o, j, f, n, from) <= recv_sum(t)
    &&& sent_sum(t) == bytes_to(h, a, from)
    &&& forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == from ==> f <= at)
    &&& d matches Some(x) ==> exists|y: int| f <= y < n && #[trigger] held_at(h, o, j, x, y) && ev_peer(h[y]) == from
}

/// No datagram sent is empty.
#[verifier::opaque]
pub open spec fn sends_some(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Sent { at, .. } ==> ev_data(h[at]).len() > 0)
}

proof fn lemma_some_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        sends_some(h, a),
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Sent { at, .. } ==> ev_data(h[at]).len() > 0),
    ensures
        sends_some(h, b),
{
    reveal(sends_some);
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { at, .. } ==> ev_data(h[at]).len() > 0) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        }
    }
}

proof fn lemma_frames_to(now: u64, to: Addr, ps: Seq<SpecOutPacket>)
    ensures
        forall|z: int| 0 <= z < frames_of(now, to, ps).len() ==> (#[trigger] frames_of(now, to, ps)[z]).peer == to,
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_frames_to(now, to, ps.drop_last());
    }
}

/// Without what went to `to`, no frame went there.
proof fn lemma_unsent_out(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    ensures
        forall|i: int| 0 <= i < frames_out(h, unsent_to(h, a, to)).len() ==> (#[trigger] frames_out(h, unsent_to(h, a, to))[i]).peer != to,
    decreases a.len(),
{
    reveal_with_fuel(unsent_to, 2);
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_unsent_out(h, b, to);
        let s = unsent_to(h, b, to);
        assert(s.push(a.last()).drop_last() =~= s);
        if let Act::Sent { at, ps, .. } = a.last() {
            lemma_frames_to(ev_now(h[at]), ev_peer(h[at]), ps);
        }
    }
}

/// Where no byte went, no frame did.
#[verifier::spinoff_prover]
proof fn lemma_none_out(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        sends_some(h, a),
        bytes_to(h, a, to) == 0,
    ensures
        forall|i: int| 0 <= i < frames_out(h, since_drop(h, a, to)).len() ==> (#[trigger] frames_out(h, since_drop(h, a, to))[i]).peer != to,
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert(sends_some(h, b)) by {
            reveal(sends_some);
            assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { at, .. } ==> ev_data(h[at]).len() > 0) by {
                assert(a[i] == b[i]);
            }
        }
        lemma_none_out(h, b, to);
        if a.last() == (Act::Dropped { to }) {
            lemma_unsent_out(h, b, to);
        } else {
            let s = since_drop(h, b, to);
            assert(s.push(a.last()).drop_last() =~= s);
            if let Act::Sent { at, ps, .. } = a.last() {
                assert(ev_data(h[at]).len() > 0) by {
                    reveal(sends_some);
                    assert(a[a.len() - 1] is Sent);
                }
                lemma_frames_to(ev_now(h[at]), ev_peer(h[at]), ps);
            }
        }
    }
}

/// An act that sent `to` no frame adds no PATH_CHALLENGE sent there.
#[verifier::spinoff_prover]
proof fn lemma_no_ask_last(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0,
        forall|i: int| 0 <= i < frames_out(h, a).len() ==> (#[trigger] frames_out(h, a)[i]).peer != to,
    ensures
        asks_sent_to(h, a, to) =~= asks_sent_to(h, a.drop_last(), to),
        forall|i: int| 0 <= i < frames_out(h, a.drop_last()).len() ==> (#[trigger] frames_out(h, a.drop_last())[i]).peer != to,
{
    let q = a.drop_last();
    let e = match a.last() {
        Act::Sent { at, ps, .. } => frames_of(ev_now(h[at]), ev_peer(h[at]), ps),
        _ => Seq::empty(),
    };
    assert(frames_out(h, a) =~= frames_out(h, q) + e);
    assert forall|i: int| 0 <= i < frames_out(h, q).len() implies (#[trigger] frames_out(h, q)[i]).peer != to by {
        assert(frames_out(h, a)[i] == frames_out(h, q)[i]);
    }
    if let Act::Sent { at, ps, .. } = a.last() {
        if ev_peer(h[at]) == to {
            lemma_frames_to(ev_now(h[at]), to, ps);
            if e.len() > 0 {
                assert(frames_out(h, a)[frames_out(h, q).len() as int] == e[0]);
            }
            assert(e =~= Seq::empty());
        }
    }
}

/// Where no frame went, no PATH_CHALLENGE did, at any time.
#[verifier::spinoff_prover]
proof fn lemma_no_asks(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        forall|i: int| 0 <= i < frames_out(h, a).len() ==> (#[trigger] frames_out(h, a)[i]).peer != to,
    ensures
        forall|i: int| 0 <= i <= a.len() ==> asks_sent_to(h, #[trigger] a.take(i), to).len() == 0,
    decreases a.len(),
{
    let q = a.drop_last();
    if a.len() > 0 {
        lemma_no_ask_last(h, a, to);
        lemma_no_asks(h, q, to);
        assert(q.take(q.len() as int) =~= q);
    }
    assert forall|i: int| 0 <= i <= a.len() implies asks_sent_to(h, #[trigger] a.take(i), to).len() == 0 by {
        if i < a.len() {
            assert(a.take(i) =~= q.take(i));
        } else {
            assert(a.take(i) =~= a);
        }
    }
}

/// So nothing sent there was answered; and with no Handshake packet from there either, the address is not validated.
proof fn lemma_not_valid(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        sends_some(h, a),
        bytes_to(h, a, to) == 0,
        !hs_from(h, a, to),
    ensures
        !validated(h, a, to),
{
    reveal(answered_in);
    lemma_none_out(h, a, to);
    let t = since_drop(h, a, to);
    lemma_no_asks(h, t, to);
    assert(!answered_in(h, t, to, false)) by {
        assert forall|i: int, d: Seq<u8>| 0 <= i < t.len() implies !#[trigger] answer_counts(h, t.take(i), to, d, false) by {
            assert(asks_sent_to(h, t.take(i), to).len() == 0);
        }
    }
    assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to) by {
        assert(!is_hs_from(h, a[i], to));
    }
}

/// Every packet opened is of a datagram that life `j` received.
pub open spec fn acts_owned(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at, .. } ==> 0 <= at < n && h[at] is Recv && o.contains_key(at) && o[at] == j)
}

/// The datagram kept that came on path `p`.
pub open spec fn kept_on(q: SpecQuicServer, p: PathId) -> Option<Seq<u8>> {
    match q.stash {
        Some((d, x)) if x == p => Some(d),
        _ => None,
    }
}

pub open spec fn has_room_at(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, p: PathId) -> bool {
    m.contains_key(p) && exists|f: int| #[trigger] path_room(h, o, j, n, a, tr(q.h3s.conn.paths.paths, p), m[p], kept_on(q, p), f)
}

/// Each path that the connection holds has it, while it is open or closing (a closing connection counts what comes too).
#[verifier::opaque]
pub open spec fn room_told(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>) -> bool {
    &&& acts_owned(h, o, j, n, a)
    &&& sends_some(h, a)
    &&& counting(q) ==> forall|p: PathId| #[trigger] q.h3s.conn.paths.paths.has(p) ==> has_room_at(h, o, j, n, a, q, m, p)
}

pub open spec fn slot_room(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId) -> bool {
    room_told(h, w.owner, w.who[c], s.hist.len() as int, w.ls[w.who[c]].acts, s.slots[c].q, s.slots[c].addrs)
}

#[verifier::opaque]
pub open spec fn rooms_told(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> slot_room(h, s, w, c)
}

// ---- Counting.

/// Between `n` and `n2` life `j` received the datagram `h[at]` of `len` bytes, or it reads that one again and received none.
pub open spec fn given(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, n2: int, at: int, len: nat) -> bool {
    &&& o.submap_of(o2) && 0 <= n <= n2 <= h.len()
    &&& forall|y: int| 0 <= y < n && h[y] is Recv && #[trigger] o2.contains_key(y) && o2[y] == j ==> o.contains_key(y)
    &&& 0 <= at < n2 && h[at] is Recv && o2.contains_key(at) && o2[at] == j
    &&& n2 == n + 1 && at == n && len == ev_data(h[n]).len() || n2 == n && len == 0
}

proof fn lemma_sum_same(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, f: int, n: int, n2: int, from: Addr)
    requires
        o.submap_of(o2),
        0 <= f <= n <= n2 <= h.len(),
        forall|y: int| 0 <= y < n2 && h[y] is Recv && #[trigger] o2.contains_key(y) && o2[y] == j ==> y < n && o.contains_key(y),
    ensures
        sum_from(h, o2, j, f, n2, from) == sum_from(h, o, j, f, n, from),
    decreases n2,
{
    if n2 > f {
        let y = n2 - 1;
        if n2 > n {
            lemma_sum_same(h, o, o2, j, f, n, y, from);
            assert(!(h[y] is Recv && o2.contains_key(y) && o2[y] == j));
        } else {
            assert(o.dom().contains(y) ==> o2.contains_key(y) && o2[y] == o[y]);
            assert(h[y] is Recv && o2.contains_key(y) && o2[y] == j ==> o.contains_key(y));
            if y >= f {
                lemma_sum_still(h, o, o2, j, f, y, from);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sum_still(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, f: int, n: int, from: Addr)
    requires
        o.submap_of(o2),
        0 <= f <= n <= h.len(),
        forall|y: int| 0 <= y < n && h[y] is Recv && #[trigger] o2.contains_key(y) && o2[y] == j ==> o.contains_key(y),
    ensures
        sum_from(h, o2, j, f, n, from) == sum_from(h, o, j, f, n, from),
    decreases n,
{
    if n > f {
        let y = n - 1;
        assert forall|k: int| #[trigger] o.dom().contains(k) implies o2.dom().contains(k) && o2[k] == o[k] by {}
        assert(o.contains_key(y) ==> o2.contains_key(y) && o2[y] == o[y]);
        assert(h[y] is Recv && o2.contains_key(y) && o2[y] == j ==> o.contains_key(y));
        lemma_sum_still(h, o, o2, j, f, y, from);
    }
}

proof fn lemma_sum_given(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, f: int, n: int, n2: int, at: int, len: nat, from: Addr)
    requires
        given(h, o, o2, j, n, n2, at, len),
        0 <= f <= n,
    ensures
        sum_from(h, o2, j, f, n2, from) == sum_from(h, o, j, f, n, from) + if from == ev_peer(h[at]) { len } else { 0 },
{
    lemma_sum_still(h, o, o2, j, f, n, from);
    if n2 == n + 1 {
        assert(sum_from(h, o2, j, f, n2, from) == sum_from(h, o2, j, f, n, from) + if ev_peer(h[n]) == from { ev_data(h[n]).len() } else { 0 });
    }
}

/// Events that send nothing count nothing as sent.
proof fn lemma_sent_still(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        forall|i: int| t.len() <= i < u.len() ==> !of_send(#[trigger] u[i]),
    ensures
        sent_sum(u) == sent_sum(t),
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(u =~= t);
    } else {
        let d = u.drop_last();
        assert(!of_send(u[u.len() - 1]));
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] d[i] == t[i] by {
            assert(u[i] == t[i]);
        }
        assert forall|i: int| t.len() <= i < d.len() implies !of_send(#[trigger] d[i]) by {
            assert(d[i] == u[i]);
        }
        lemma_sent_still(t, d);
    }
}

/// What opened is no more than what came since the first of it.
proof fn lemma_opened_least(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, from: Addr, f: int, k: int)
    requires
        acts_owned(h, o, j, n, a),
        0 <= f <= n <= h.len(),
        0 <= k <= h.len(),
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == from ==> f <= at),
    ensures
        bytes_opened(h, a, k as nat, from) <= sum_from(h, o, j, f, if k < n { k } else { n }, from),
    decreases k,
{
    if k > 0 {
        let y = k - 1;
        lemma_opened_least(h, o, j, n, a, from, f, y);
        if h[y] is Recv && ev_peer(h[y]) == from && exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, .. } && at == y) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, .. } && at == y);
            assert(a[i] is Opened && a[i]->Opened_at == y);
            assert(f <= y < n);
        }
    }
}

// =====================================================================================================================
// One connection
// =====================================================================================================================

#[verifier::spinoff_prover]
proof fn lemma_owned_on(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, n2: int, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        acts_owned(h, o, j, n, a),
        a.is_prefix_of(b),
        o.submap_of(o2),
        n <= n2,
        forall|i: int| a.len() <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Opened { at: x, .. } ==> x == at && 0 <= at < n2 && h[at] is Recv
            && o2.contains_key(at) && o2[at] == j),
    ensures
        acts_owned(h, o2, j, n2, b),
{
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { at, .. } ==> 0 <= at < n2 && h[at] is Recv && o2.contains_key(at)
        && o2[at] == j) by {
        if i < a.len() {
            assert(b[i] == a[i]);
            if let Act::Opened { at: x, .. } = a[i] {
                assert(o.dom().contains(x));
                assert(o2.dom().contains(x));
                assert(o2[x] == o[x]);
            }
        } else {
            let e = b[i];
            if let Act::Opened { at: x, .. } = e {
                assert(x == at && 0 <= at < n2 && h[at] is Recv && o2.contains_key(at) && o2[at] == j);
            }
        }
    }
}

/// A step that takes no datagram and sends none.
#[verifier::spinoff_prover]
proof fn lemma_room_quiet(h: Seq<Ev>, h0: Seq<Ev>, h1: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, a: Seq<Act>, b: Seq<Act>, q: SpecQuicServer,
    q2: SpecQuicServer, m: Map<PathId, Addr>)
    requires
        room_told(h, o, j, h0.len() as int, a, q, m),
        none_given(h0, h1, o, o2, j),
        h1.is_prefix_of(h),
        conn_fed(q.h3s.conn, q2.h3s.conn, None, 0),
        q2.stash == q.stash,
        counting(q2) ==> counting(q),
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Opened),
        unsent_from(b, a.len() as int),
    ensures
        room_told(h, o2, j, h1.len() as int, b, q2, m),
{
    let (n, n2) = (h0.len() as int, h1.len() as int);
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    reveal(room_told);
    assert forall|y: int| 0 <= y < n2 && h[y] is Recv && #[trigger] o2.contains_key(y) && o2[y] == j implies y < n && o.contains_key(y) by {
        assert(h1[y] == h[y]);
    }
    lemma_owned_on(h, o, o2, j, n, n2, a, b, 0);
    lemma_some_on(h, a, b);
    if counting(q2) {
        assert forall|p: PathId| #[trigger] c2.paths.paths.has(p) implies has_room_at(h, o2, j, n2, b, q2, m, p) by {
            let (t, u) = (tr(c.paths.paths, p), tr(c2.paths.paths, p));
            assert(c.paths.paths.has(p) && tr_grew(t, u) && (forall|i: int| t.len() <= i < u.len() ==> !of_send(#[trigger] u[i]))) by {
                reveal(conn_fed);
            }
            assert(has_room_at(h, o, j, n, a, q, m, p));
            let f = choose|f: int| #[trigger] path_room(h, o, j, n, a, t, m[p], kept_on(q, p), f);
            lemma_sum_grew(t, u);
            lemma_sent_still(t, u);
            lemma_sum_same(h, o, o2, j, f, n, n2, m[p]);
            lemma_to_idle(h, a, b, m[p]);
            lemma_since_on(h, a, b, m[p], f, 0);
            if let Some(d) = kept_on(q, p) {
                lemma_kept_since(h, o, o2, j, d, f, n, n2, m[p]);
            }
            assert(path_room(h, o2, j, n2, b, u, m[p], kept_on(q2, p), f));
        }
    }
}

proof fn lemma_open_was(c: SpecConn, c2: SpecConn, path: Option<PathId>, len: nat)
    requires
        conn_fed(c, c2, path, len),
        c2.v_phase_spec() is Open,
    ensures
        c.v_phase_spec() is Open,
{
    reveal(conn_fed);
    reveal(quic::api_spec::echoes::echoes_fed);
}

proof fn lemma_kept_since(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, d: Seq<u8>, f: int, n: int, n2: int, from: Addr)
    requires
        exists|y: int| f <= y < n && #[trigger] held_at(h, o, j, d, y) && ev_peer(h[y]) == from,
        o.submap_of(o2),
        n <= n2,
    ensures
        exists|y: int| f <= y < n2 && #[trigger] held_at(h, o2, j, d, y) && ev_peer(h[y]) == from,
{
    let y = choose|y: int| f <= y < n && #[trigger] held_at(h, o, j, d, y) && ev_peer(h[y]) == from;
    assert(o.dom().contains(y));
    assert(held_at(h, o2, j, d, y));
}

/// The new packets opened, all of `h[at]`, came since `h[f]` if that did.
proof fn lemma_since_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, from: Addr, f: int, at: int)
    requires
        a.is_prefix_of(b),
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == from ==> f <= at),
        forall|i: int| a.len() <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Opened { at: x, .. } ==> x == at && (ev_peer(h[at]) == from ==> f <= at)),
    ensures
        forall|i: int| 0 <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == from ==> f <= at),
{
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == from ==> f <= at) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        }
    }
}

/// What a call that read the datagram `h[at]`, new or kept, is of the slot: `path` is the one of its address, if there is one.
pub open spec fn read_at(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, n2: int, a: Seq<Act>, b: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer,
    m: Map<PathId, Addr>, m2: Map<PathId, Addr>, path: PathId, at: int) -> bool {
    let (c, c2, from) = (q.h3s.conn, q2.h3s.conn, ev_peer(h[at]));
    // the slot holds an address for each path of its connection
    &&& forall|p: PathId| #[trigger] c.paths.paths.has(p) == m.contains_key(p)
    &&& forall|p: PathId| #[trigger] c2.paths.paths.has(p) == m2.contains_key(p)
    &&& addrs_grew(m, m2) && addrs_apart(m2)
    &&& forall|p: PathId| #[trigger] m2.contains_key(p) ==> (m2[p] == from <==> p == path)
    &&& stash_on_path(q)
    // the acts are the packets of the datagram
    &&& a.is_prefix_of(b) && unsent_from(b, a.len() as int)
    &&& forall|i: int| a.len() <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Opened { at: x, .. } ==> x == at)
    // the datagram is new, and may be kept; or it is the one kept, the last such
    &&& n2 == n + 1 && (q2.stash is None || q2.stash == q.stash || q2.stash == Some((ev_data(h[at]), path))) || n2 == n && (q2.stash is None || q2.stash
        == q.stash) && c.paths.paths.has(path) && (q.stash matches Some((d, p)) && p == path && forall|y: int|
        0 <= y < n && #[trigger] held_at(h, o, j, d, y) && ev_peer(h[y]) == from ==> y <= at)
}

#[verifier::spinoff_prover]
proof fn lemma_room_read(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, n2: int, a: Seq<Act>, b: Seq<Act>, q: SpecQuicServer,
    q2: SpecQuicServer, m: Map<PathId, Addr>, m2: Map<PathId, Addr>, path: PathId, len: nat, at: int)
    requires
        room_told(h, o, j, n, a, q, m),
        heard_from(h, a, q.h3s.conn, m),
        forall|to: Addr| addr_free(m, to) ==> #[trigger] bytes_to(h, a, to) == 0,
        conn_fed(q.h3s.conn, q2.h3s.conn, Some(path), len),
        given(h, o, o2, j, n, n2, at, len),
        read_at(h, o, j, n, n2, a, b, q, q2, m, m2, path, at),
        counting(q2) ==> counting(q),
    ensures
        room_told(h, o2, j, n2, b, q2, m2),
{
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    reveal(room_told);
    lemma_owned_on(h, o, o2, j, n, n2, a, b, at);
    lemma_some_on(h, a, b);
    if counting(q2) {
        assert forall|p: PathId| #[trigger] c2.paths.paths.has(p) implies has_room_at(h, o2, j, n2, b, q2, m2, p) by {
            if c.paths.paths.has(p) {
                lemma_room_old(h, o, o2, j, n, n2, a, b, q, q2, m, m2, path, len, at, p);
            } else {
                lemma_room_new(h, o, o2, j, n, n2, a, b, q, q2, m, m2, path, len, at, p);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_room_old(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, n2: int, a: Seq<Act>, b: Seq<Act>, q: SpecQuicServer,
    q2: SpecQuicServer, m: Map<PathId, Addr>, m2: Map<PathId, Addr>, path: PathId, len: nat, at: int, p: PathId)
    requires
        has_room_at(h, o, j, n, a, q, m, p),
        counting(q),
        q.h3s.conn.paths.paths.has(p),
        q2.h3s.conn.paths.paths.has(p),
        conn_fed(q.h3s.conn, q2.h3s.conn, Some(path), len),
        given(h, o, o2, j, n, n2, at, len),
        read_at(h, o, j, n, n2, a, b, q, q2, m, m2, path, at),
    ensures
        has_room_at(h, o2, j, n2, b, q2, m2, p),
{
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    let (t, u) = (tr(c.paths.paths, p), tr(c2.paths.paths, p));
    assert(tr_grew(t, u) && (forall|i: int| t.len() <= i < u.len() ==> !of_send(#[trigger] u[i]))) by {
        reveal(conn_fed);
    }
    let f = choose|f: int| #[trigger] path_room(h, o, j, n, a, t, m[p], kept_on(q, p), f);
    lemma_sum_grew(t, u);
    lemma_sent_still(t, u);
    assert(p == path ==> recv_sum(u) >= recv_sum(t) + len) by {
        reveal(conn_fed);
        reveal(counted_fed);
    }
    lemma_sum_given(h, o, o2, j, f, n, n2, at, len, m[p]);
    lemma_to_idle(h, a, b, m[p]);
    if p == path && n2 == n {
        let d = kept_on(q, p)->0;
        let y = choose|y: int| f <= y < n && #[trigger] held_at(h, o, j, d, y) && ev_peer(h[y]) == m[p];
        assert(y <= at);
    }
    lemma_since_on(h, a, b, m[p], f, at);
    if let Some(d) = kept_on(q2, p) {
        if q2.stash == q.stash {
            lemma_kept_since(h, o, o2, j, d, f, n, n2, m[p]);
        } else {
            assert(held_at(h, o2, j, d, at));
        }
    }
    assert(path_room(h, o2, j, n2, b, u, m2[p], kept_on(q2, p), f));
}

/// A path that the datagram adds: nothing opened from its address before.
#[verifier::spinoff_prover]
proof fn lemma_room_new(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, n2: int, a: Seq<Act>, b: Seq<Act>, q: SpecQuicServer,
    q2: SpecQuicServer, m: Map<PathId, Addr>, m2: Map<PathId, Addr>, path: PathId, len: nat, at: int, p: PathId)
    requires
        heard_from(h, a, q.h3s.conn, m),
        forall|to: Addr| addr_free(m, to) ==> #[trigger] bytes_to(h, a, to) == 0,
        !q.h3s.conn.paths.paths.has(p),
        q2.h3s.conn.paths.paths.has(p),
        conn_fed(q.h3s.conn, q2.h3s.conn, Some(path), len),
        given(h, o, o2, j, n, n2, at, len),
        read_at(h, o, j, n, n2, a, b, q, q2, m, m2, path, at),
    ensures
        has_room_at(h, o2, j, n2, b, q2, m2, p),
{
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    let (t, u) = (tr(c.paths.paths, p), tr(c2.paths.paths, p));
    assert(tr_grew(t, u) && (forall|i: int| t.len() <= i < u.len() ==> !of_send(#[trigger] u[i])) && p == path && !c.paths.paths.ever(p)) by {
        reveal(conn_fed);
    }
    assert(t.len() == 0);
    lemma_sent_still(t, u);
    assert(recv_sum(u) >= len) by {
        reveal(conn_fed);
        reveal(counted_fed);
    }
    assert(bytes_to(h, b, m2[p]) == 0) by {
        assert forall|r: PathId| #[trigger] m.contains_key(r) implies m[r] != m2[p] by {
            assert(m2.contains_key(r) && m2[r] == m[r]);
            assert(c.paths.paths.has(r));
        }
        assert(addr_free(m, m2[p]));
        lemma_to_idle(h, a, b, m2[p]);
    }
    assert(n2 == n + 1);
    assert(sum_from(h, o2, j, n, n2, m2[p]) == len) by {
        assert(sum_from(h, o2, j, n, n, m2[p]) == 0);
    }
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == m2[p] ==> n <= at) by {
        if a[i] is Opened && ev_peer(h[a[i]->Opened_at]) == m2[p] {
            reveal(heard_from);
            let r = choose|r: PathId| #[trigger] m.contains_key(r) && m[r] == ev_peer(h[a[i]->Opened_at]);
            assert(m2.contains_key(r) && m2[r] == m2[p]);
            assert(r == p);
            assert(false);
        }
    }
    lemma_since_on(h, a, b, m2[p], n, at);
    if let Some(d) = kept_on(q2, p) {
        if q2.stash == q.stash {
            assert(quictls::api_spec::qs_view::qs_paths(q).contains(p));
            quic::api_spec::conn_paths::lemma_conn_paths(q.v_conn_spec());
            assert(c.paths.paths.has(p));
        } else {
            assert(held_at(h, o2, j, d, at));
        }
    }
    assert(path_room(h, o2, j, n2, b, u, m2[p], kept_on(q2, p), n));
}

/// Where the Handshake packets came from, after a datagram sent.
#[verifier::spinoff_prover]
proof fn lemma_home_step(h: Seq<Ev>, a: Seq<Act>, x: Act, q: SpecQuicServer, q2: SpecQuicServer, m: Map<PathId, Addr>, now: u64, p: PathId, out: Seq<u8>)
    requires
        hs_at_home(h, a, q.h3s.conn, m),
        transmit_step(q, now, q2, Some(p), out),
        x is Sent,
    ensures
        hs_at_home(h, a.push(x), q2.h3s.conn, m),
{
    let (z, r) = lemma_feds_transmit(q, now, q2, Some(p), out);
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    assert(z.rx_log == c.rx_log) by {
        reveal(conn_fed);
        if z.rx_log.len() > c.rx_log.len() {
            assert(None == Some(z.rx_log[c.rx_log.len() as int].path));
        }
        assert(z.rx_log.take(c.rx_log.len() as int) =~= z.rx_log);
    }
    if c2.v_phase_spec() is Open {
        lemma_open_was(c, z, None, 0);
        assert(z.hs.hs_path == c.hs.hs_path) by {
            reveal(conn_fed);
            reveal(quic::api_spec::hs_home::hs_fed);
        }
    }
    lemma_home_sent(h, a, x, c, c2, m);
}

/// No send opens a connection, or has one that was over close again.
#[verifier::spinoff_prover]
proof fn lemma_send_counting(q: SpecQuicServer, now: u64, q2: SpecQuicServer, to: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(q, now, q2, to, out),
    ensures
        counting(q2) ==> counting(q),
{
    lemma_over_transmit(q, now, q2, to, out);
    lemma_as_over(q.h3s.conn, q2.h3s.conn, None, false, false);
}

/// One datagram sent: it has its size, and is counted.
#[verifier::spinoff_prover]
proof fn lemma_room_sent(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer, m: Map<PathId, Addr>, now: u64,
    p: PathId, at: int, gens: Seq<nat>)
    requires
        room_told(h, o, j, n, a, q, m),
        transmit_step(q, now, q2, Some(p), ev_data(h[at])),
        0 <= n <= at < h.len(),
        m.contains_key(p),
        ev_peer(h[at]) == m[p],
        addrs_apart(m),
        hs_at_home(h, a, q.h3s.conn, m),
        q.h3s.conn.rs is Some,
    ensures
        ({
            let x = Act::Sent { at, ps: last_dgram(q2).packets, gens };
            room_told(h, o, j, n, a.push(x), q2, m) && act_sized(h, a, x) && hs_at_home(h, a.push(x), q2.h3s.conn, m)
        }),
{
    let dg = last_dgram(q2);
    let x = Act::Sent { at, ps: dg.packets, gens };
    let b = a.push(x);
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    crate::sent_known::lemma_step_len(q, now, q2, p, ev_data(h[at]));
    let (z, r) = lemma_feds_transmit(q, now, q2, Some(p), ev_data(h[at]));
    lemma_transmit_rx(q, now, q2, Some(p), ev_data(h[at]));
    lemma_poll_counts(z, c2, dg, c2.now);
    lemma_home_step(h, a, x, q, q2, m, now, p, ev_data(h[at]));
    quictls::polled::lemma_step_some(q, now, q2, p, ev_data(h[at]));
    assert(b.drop_last() =~= a);
    reveal(room_told);
    assert(a.is_prefix_of(b)) by {
        assert(b.take(a.len() as int) =~= a);
    }
    lemma_owned_on(h, o, o, j, n, n, a, b, 0);
    lemma_some_on(h, a, b);
    lemma_send_counting(q, now, q2, Some(p), ev_data(h[at]));
    if counting(q2) {
        assert forall|e: PathId| #[trigger] c2.paths.paths.has(e) implies has_room_at(h, o, j, n, b, q2, m, e) by {
            let (t, y, u) = (tr(c.paths.paths, e), tr(z.paths.paths, e), tr(c2.paths.paths, e));
            assert(z.paths.paths.has(e));
            assert(c.paths.paths.has(e) && tr_grew(t, y) && (forall|i: int| t.len() <= i < y.len() ==> !of_send(#[trigger] y[i]))) by {
                reveal(conn_fed);
            }
            assert(has_room_at(h, o, j, n, a, q, m, e));
            let f = choose|f: int| #[trigger] path_room(h, o, j, n, a, t, m[e], kept_on(q, e), f);
            lemma_sum_grew(t, y);
            lemma_sent_still(t, y);
            if e != p {
                assert(u == y) by {
                    reveal(quic::api_spec::path_heard::paths_sent);
                }
                assert(m[e] != m[p]);
            }
            lemma_since_on(h, a, b, m[e], f, 0);
            assert(path_room(h, o, j, n, b, u, m[e], kept_on(q2, e), f));
        }
    }
    lemma_room_sized(h, o, j, n, a, q, q2, m, now, p, at);
}

#[verifier::spinoff_prover]
proof fn lemma_room_sized(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer, m: Map<PathId, Addr>, now: u64,
    p: PathId, at: int)
    requires
        room_told(h, o, j, n, a, q, m),
        transmit_step(q, now, q2, Some(p), ev_data(h[at])),
        0 <= n <= at < h.len(),
        m.contains_key(p),
        ev_peer(h[at]) == m[p],
        addrs_apart(m),
        hs_at_home(h, a, q.h3s.conn, m),
    ensures
        sized(h, a, at, last_dgram(q2).packets),
{
    let dg = last_dgram(q2);
    reveal(sized);
    crate::sent_known::lemma_step_len(q, now, q2, p, ev_data(h[at]));
    if carries_path_frame(dg) && ev_data(h[at]).len() < 1200 {
        quictls::polled::lemma_step_sized(q, now, q2, p, ev_data(h[at]));
        reveal(room_told);
        let t = tr(q.h3s.conn.paths.paths, p);
        assert(has_room_at(h, o, j, n, a, q, m, p));
        let f = choose|f: int| #[trigger] path_room(h, o, j, n, a, t, m[p], kept_on(q, p), f);
        lemma_opened_least(h, o, j, n, a, m[p], f, at);
        assert(!full_fits(h, a, at as nat, m[p]));
        assert(!hs_from(h, a, m[p])) by {
            reveal(hs_at_home);
        }
        lemma_not_valid(h, a, m[p]);
    } else {
        assert forall|i: int, k: int| #![trigger dg.packets[i].frames[k]]
            0 <= i < dg.packets.len() && 0 <= k < dg.packets[i].frames.len() && (dg.packets[i].frames[k] is PathChallenge || dg.packets[i].frames[k]
                is PathResponse) implies carries_path_frame(dg) by {
        }
    }
}

/// A transmit unit's datagrams, `i` of them.
#[verifier::spinoff_prover]
proof fn lemma_room_chain(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, h1: Seq<Ev>, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>,
    k: int, a: Seq<Act>, gs: Seq<Seq<nat>>, i: int)
    requires
        0 <= i <= k,
        chain[0] == s0.q,
        forall|x: int| 0 <= x < k ==> #[trigger] sent_at(h1, n, s0, now, paths, chain, x),
        room_told(h, o, j, n, a, s0.q, s0.addrs),
        s0.q.h3s.conn.rs is Some,
        addrs_apart(s0.addrs),
        hs_at_home(h, a, s0.q.h3s.conn, s0.addrs),
        h1.is_prefix_of(h),
        0 <= n && h1.len() == n + k,
    ensures
        room_told(h, o, j, n, a + sent_acts(n, s0.q, chain[i], i, gs), chain[i], s0.addrs),
        chain[i].h3s.conn.rs is Some,
        hs_at_home(h, a + sent_acts(n, s0.q, chain[i], i, gs), chain[i].h3s.conn, s0.addrs),
        forall|x: int| 0 <= x < i ==> act_sized(h, a + sent_acts(n, s0.q, chain[i], i, gs).take(x), #[trigger] sent_acts(n, s0.q, chain[i], i, gs)[x]),
    decreases i,
{
    if i == 0 {
        assert(a + sent_acts(n, s0.q, chain[0], 0, gs) =~= a);
    } else {
        let y = i - 1;
        lemma_room_chain(h, o, j, n, h1, s0, now, paths, chain, k, a, gs, y);
        assert(sent_at(h1, n, s0, now, paths, chain, y));
        assert(h1[n + y] == h[n + y]);
        let (xs, ys) = (sent_acts(n, s0.q, chain[y], y, gs), sent_acts(n, s0.q, chain[i], i, gs));
        lemma_chain_log(h1, n, s0, now, paths, chain, k, y);
        lemma_chain_log(h1, n, s0, now, paths, chain, k, i);
        lemma_sent_transmit(chain[y], now, chain[i], Some(paths[y]), ev_data(h[n + y]));
        let (p, q) = (chain[y].h3s.conn.v_out_log(), chain[i].h3s.conn.v_out_log());
        assert(q == p.push(q.last()));
        let x = Act::Sent { at: n + y, ps: q.last().packets, gens: gs[y] };
        assert(ys =~= xs.push(x));
        let _ = lemma_poll_same(chain[y], now, chain[i], paths[y], ev_data(h[n + y]));
        lemma_room_sent(h, o, j, n, a + xs, chain[y], chain[i], s0.addrs, now, paths[y], n + y, gs[y]);
        assert((a + xs).push(x) =~= a + ys);
        assert forall|z: int| 0 <= z < i implies act_sized(h, a + ys.take(z), #[trigger] ys[z]) by {
            if z < y {
                assert(ys.take(z) =~= xs.take(z) && ys[z] == xs[z]);
                assert(act_sized(h, a + xs.take(z), xs[z]));
            } else {
                assert(ys.take(z) =~= xs);
            }
        }
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The unit, of slots that hold it before.
#[verifier::opaque]
pub open spec fn turn_room(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    &&& unit_at(h, cfg, old, u, new, w, w2)
    &&& world_ok(new, w2)
    &&& rooms_told(h, old, w)
    &&& slots_on_paths(new)
    &&& old.hist.is_prefix_of(new.hist)
}

/// What `lemma_room_rest` takes of the phases.
#[verifier::spinoff_prover]
proof fn lemma_rest_counting(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, e: Option<ConnId>)
    requires
        turn_room(h, cfg, old, u, new, w, w2),
        rest_kept(old, new, w, w2, e),
    ensures
        forall|c: ConnId| #[trigger] w2.who.contains_key(c) && e != Some(c) && counting(new.slots[c].q) ==> counting(old.slots[c].q),
{
    assert(unit_ok(old, u, new) && world_ok(old, w) && world_ok(new, w2) && old.hist.is_prefix_of(new.hist)) by {
        reveal(turn_room);
        reveal(unit_at);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && e != Some(c) && counting(new.slots[c].q) implies counting(old.slots[c].q) by {
        assert(new.slots.dom().contains(c)) by {
            assert(w2.who.dom().contains(c));
        }
        assert(old.slots.dom().contains(c)) by {
            assert(w.who.contains_key(c));
            assert(w.who.dom().contains(c));
        }
        lemma_counted_before(old, u, new, c);
    }
}

/// The slots but `e`'s took no datagram and sent none.
#[verifier::spinoff_prover]
proof fn lemma_room_rest(h: Seq<Ev>, old: SpecServer, new: SpecServer, w: World, w2: World, e: Option<ConnId>)
    requires
        rooms_told(h, old, w),
        rest_kept(old, new, w, w2, e),
        new.hist.is_prefix_of(h),
        // no unit opens a connection, or has one that was over close again
        forall|c: ConnId| #[trigger] w2.who.contains_key(c) && e != Some(c) && counting(new.slots[c].q) ==> counting(old.slots[c].q),
        forall|c: ConnId| #[trigger] w2.who.contains_key(c) && e != Some(c) ==> none_given(old.hist, new.hist, w.owner, w2.owner, w.who[c]),
        e matches Some(c) ==> w2.who.contains_key(c) ==> slot_room(h, new, w2, c),
    ensures
        rooms_told(h, new, w2),
{
    reveal(rooms_told);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies slot_room(h, new, w2, c) by {
        if e != Some(c) {
            let j = w.who[c];
            assert(slot_room(h, old, w, c));
            lemma_room_quiet(h, old.hist, new.hist, w.owner, w2.owner, j, w.ls[j].acts, w2.ls[j].acts, old.slots[c].q, new.slots[c].q, old.slots[c].addrs);
        }
    }
}

/// A slot of the unit, before it.
#[verifier::spinoff_prover]
proof fn lemma_room_at(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        turn_room(h, cfg, old, u, new, w, w2),
        old.slots.contains_key(c),
    ensures
        w.who.contains_key(c),
        slot_room(h, old, w, c),
        world_ok(old, w) && unit_ok(old, u, new) && new.hist.is_prefix_of(h) && acts_as(w2, moved_next(old, u, new, w)),
        old.slots[c].q.h3s.conn.rs is Some,
        rx_told(old.slots[c].q),
        crate::amps::addrs_apart(old.slots[c].addrs),
        heard_from(h, w.ls[w.who[c]].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs),
        hs_at_home(h, w.ls[w.who[c]].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs),
        forall|to: Addr| addr_free(old.slots[c].addrs, to) ==> #[trigger] bytes_to(h, w.ls[w.who[c]].acts, to) == 0,
        stash_on_path(old.slots[c].q),
        forall|p: PathId| #[trigger] old.slots[c].q.h3s.conn.paths.paths.has(p) == old.slots[c].addrs.contains_key(p),
        stash_told(old.hist, w.owner, w.who[c], old.slots[c]),
{
    reveal(turn_room);
    reveal(unit_at);
    assert(old.slots.dom().contains(c));
    assert(w.who.dom().contains(c));
    reveal(amps_told);
    assert(slot_amp(h, old, w, c));
    reveal(amp_told);
    reveal(rooms_told);
    lemma_held_addr(old, c);
    reveal(heard_ok);
    reveal(heard_from);
}

/// The paths a connection holds are those its slot has an address for.
proof fn lemma_held_addr(s: SpecServer, c: ConnId)
    requires
        slots_on_paths(s),
        s.slots.contains_key(c),
    ensures
        stash_on_path(s.slots[c].q),
        forall|p: PathId| #[trigger] s.slots[c].q.h3s.conn.paths.paths.has(p) == s.slots[c].addrs.contains_key(p),
{
    reveal(slots_on_paths);
    let v = s.slots[c].q.v_conn_spec();
    quic::api_spec::conn_paths::lemma_conn_paths(v);
    assert forall|p: PathId| #[trigger] s.slots[c].q.h3s.conn.paths.paths.has(p) == s.slots[c].addrs.contains_key(p) by {
        assert(quic::api_spec::conn_paths::conn_paths(v).contains(p) == v.paths.paths.has(p));
        assert(s.slots[c].addrs.dom().contains(p) == quic::api_spec::conn_paths::conn_paths(v).contains(p));
    }
}

/// Slot `c` read the datagram `h[at]`.
#[verifier::spinoff_prover]
proof fn lemma_heard_room(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, at: int, r: int, path: PathId,
    len: nat)
    requires
        turn_room(h, cfg, old, u, new, w, w2),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        units_frame(old, new, Some(c)),
        acts_as(w2, heard_next(old, new, w, c, at, r)),
        conn_fed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, Some(path), len),
        given(h, w.owner, w2.owner, w.who[c], old.hist.len() as int, new.hist.len() as int, at, len),
        read_at(h, w.owner, w.who[c], old.hist.len() as int, new.hist.len() as int, w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts, old.slots[c].q, new.slots[c].q,
            old.slots[c].addrs, new.slots[c].addrs, path, at),
    ensures
        rooms_told(h, new, w2),
{
    let j = w.who[c];
    lemma_room_at(h, cfg, old, u, new, w, w2, c);
    assert(rooms_told(h, old, w) && old.hist.is_prefix_of(new.hist)) by {
        reveal(turn_room);
    }
    let xs = heard_more(w.ls[j], old.slots[c].q.log, new.slots[c].q.log, at, r);
    lemma_touched_rest(old, new, w, w2, c, xs);
    lemma_touched_given(old, new, w, w2, c, xs);
    assert(unit_ok(old, u, new)) by {
        reveal(turn_room);
        reveal(unit_at);
    }
    if counting(new.slots[c].q) {
        lemma_counted_before(old, u, new, c);
    }
    lemma_room_read(h, w.owner, w2.owner, j, old.hist.len() as int, new.hist.len() as int, w.ls[j].acts, w2.ls[j].acts, old.slots[c].q, new.slots[c].q,
        old.slots[c].addrs, new.slots[c].addrs, path, len, at);
    assert(slot_room(h, new, w2, c));
    lemma_rest_counting(h, cfg, old, u, new, w, w2, Some(c));
    lemma_room_rest(h, old, new, w, w2, Some(c));
}

/// The acts of a log are the packets of its datagram.
proof fn lemma_more_heard(l: Life, l2: Life, a: Seq<TlsCall>, b: Seq<TlsCall>, at: int, r: int)
    requires
        l2.acts == l.acts + heard_more(l, a, b, at, r),
    ensures
        l.acts.is_prefix_of(l2.acts),
        unsent_from(l2.acts, l.acts.len() as int),
        forall|i: int| l.acts.len() <= i < l2.acts.len() ==> ((#[trigger] l2.acts[i]) matches Act::Opened { at: x, .. } ==> x == at),
{
    let xs = heard_more(l, a, b, at, r);
    assert(xs == log_acts(b, a.len() as int, b.len() as int, at, r, l.acts.len()));
    lemma_log_kinds(b, a.len() as int, b.len() as int, at, r, l.acts.len());
    lemma_log_at(b, a.len() as int, b.len() as int, at, r, l.acts.len());
    assert(l2.acts.take(l.acts.len() as int) =~= l.acts);
    assert forall|i: int| l.acts.len() <= i < l2.acts.len() implies l2.acts[i] == #[trigger] xs[i - l.acts.len()] by {
    }
    assert forall|i: int| l.acts.len() <= i < l2.acts.len() implies !((#[trigger] l2.acts[i]) is Sent) by {
        assert(l2.acts[i] == xs[i - l.acts.len()]);
    }
    assert forall|i: int| l.acts.len() <= i < l2.acts.len() implies ((#[trigger] l2.acts[i]) matches Act::Opened { at: x, .. } ==> x == at) by {
        assert(l2.acts[i] == xs[i - l.acts.len()]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_delivered_room(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        turn_room(h, cfg, old, u, new, w, w2),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        u matches Unit::Datagram { d, from, now, rnd } && delivered(old, c, d, from, now, rnd, new) && new.hist == old.hist.push(
            Ev::Recv { now, from, bytes: d },
        ),
        acts_as(w2, heard_next(old, new, w, c, old.hist.len() as int, draw_ix(old.hist))),
    ensures
        rooms_told(h, new, w2),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (q, q2, n) = (old.slots[c].q, new.slots[c].q, old.hist.len() as int);
    let (m, m2) = (old.slots[c].addrs, new.slots[c].addrs);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_room_at(h, cfg, old, u, new, w, w2, c);
    let j = w.who[c];
    assert(h[n] == new.hist[n]);
    assert(w2.ls[j].acts == w.ls[j].acts + heard_more(w.ls[j], q.log, q2.log, n, draw_ix(old.hist)) && given(h, w.owner, w2.owner, j, n, n + 1, n, d.len())) by {
        assert(vstd::set_lib::set_int_range(n, n + 1).contains(n));
        assert forall|y: int| 0 <= y < n && h[y] is Recv && #[trigger] w2.owner.contains_key(y) && w2.owner[y] == j implies w.owner.contains_key(y) by {
            assert(!vstd::set_lib::set_int_range(n, n + 1).contains(y));
        }
        assert(!w.owner.contains_key(n));
    }
    lemma_more_heard(w.ls[j], w2.ls[j], q.log, q2.log, n, draw_ix(old.hist));
    lemma_feds_receive(q, d, path, now, rnd, q2, ev);
    lemma_stash_held(q, d, path, now, rnd, q2, ev);
    lemma_path_apart(old.slots[c], from, path, new.slots[c]);
    assert(slots_on_paths(new)) by {
        reveal(turn_room);
    }
    lemma_held_addr(new, c);
    lemma_path_only(old.slots[c], from, path, new.slots[c]);
    lemma_heard_room(h, cfg, old, u, new, w, w2, c, n, draw_ix(old.hist), path, d.len());
}

/// Among the addresses held after a datagram, its own is its path's.
proof fn lemma_path_only(old: SpecSlot, from: Addr, path: PathId, new: SpecSlot)
    requires
        path_of(old, from, path, new),
        crate::amps::addrs_apart(old.addrs),
    ensures
        forall|p: PathId| #[trigger] new.addrs.contains_key(p) ==> (new.addrs[p] == from <==> p == path),
{
    assert forall|p: PathId| #[trigger] new.addrs.contains_key(p) implies (new.addrs[p] == from <==> p == path) by {
        if p != path {
            assert(old.addrs.contains_key(p) && new.addrs[p] == old.addrs[p]);
            if old.addrs.contains_key(path) {
                assert(old.addrs[path] == from);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_pump_room(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        u is Pump,
        turn_room(h, cfg, old, u, new, w, w2),
    ensures
        rooms_told(h, new, w2),
{
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    assert(unit_ok(old, u, new) && acts_as(w2, moved_next(old, u, new, w)) && rooms_told(h, old, w) && slots_on_paths(new) && new.hist.is_prefix_of(h)) by {
        reveal(turn_room);
        reveal(unit_at);
    }
    let (c, ev, prog) = lemma_pump_which(old, u, new);
    let (q, q2) = (old.slots[c].q, new.slots[c].q);
    let m = old.slots[c].addrs;
    lemma_room_at(h, cfg, old, u, new, w, w2, c);
    lemma_held_addr(new, c);
    let (j, n) = (w.who[c], old.hist.len() as int);
    let at = stash_ix(old.hist, w.owner, j, old.slots[c]);
    let xs = heard_more(w.ls[j], q.log, q2.log, at, draw_ix(old.hist));
    assert(acts_as(w2, heard_next(old, new, w, c, at, draw_ix(old.hist)))) by {
        reveal(moved_next);
    }
    assert(old.hist.is_prefix_of(new.hist)) by {
        assert(new.hist.take(n) =~= old.hist);
    }
    lemma_touched_rest(old, new, w, w2, c, xs);
    lemma_touched_given(old, new, w, w2, c, xs);
    lemma_feds_pump(q, now, rnd, q2, ev, prog);
    lemma_told_steps(q, Seq::empty(), 0, now, rnd, q2, ev, prog, arbitrary(), Seq::empty());
    lemma_pump_rx(q, now, rnd, q2, ev, prog);
    if q.stash is Some {
        lemma_pump_again(h, cfg, old, u, new, w, w2, c);
    } else {
        lemma_pump_quiet(h, cfg, old, u, new, w, w2, c, ev, prog);
    }
}

/// `lemma_pump_room` where no datagram was stashed.
#[verifier::spinoff_prover]
proof fn lemma_pump_quiet(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, ev: Seq<AppEvent>,
    prog: (nat, nat, nat))
    requires
        u is Pump,
        turn_room(h, cfg, old, u, new, w, w2),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        w.who.contains_key(c),
        units_frame(old, new, Some(c)),
        new.hist == old.hist,
        new.slots[c].addrs == old.slots[c].addrs,
        ({
            let (q, q2, j, at, r) = (old.slots[c].q, new.slots[c].q, w.who[c], stash_ix(old.hist, w.owner, w.who[c], old.slots[c]), draw_ix(old.hist));
            &&& pump_step(q, u->Pump_now, u->Pump_rnd, q2, ev, prog)
            &&& conn_fed(q.h3s.conn, q2.h3s.conn, None, 0)
            &&& rx_told(q)
            &&& q.stash is None
            &&& slot_room(h, old, w, c)
            &&& acts_as(w2, heard_next(old, new, w, c, at, r))
            &&& w2.ls[j].acts == w.ls[j].acts + heard_more(w.ls[j], q.log, q2.log, at, r)
            &&& none_given(old.hist, new.hist, w.owner, w2.owner, j)
        }),
    ensures
        rooms_told(h, new, w2),
{
    assert(unit_ok(old, u, new) && world_ok(old, w) && rooms_told(h, old, w) && new.hist.is_prefix_of(h) && old.hist.is_prefix_of(new.hist)) by {
        reveal(turn_room);
        reveal(unit_at);
    }
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    let (q, q2) = (old.slots[c].q, new.slots[c].q);
    let m = old.slots[c].addrs;
    let j = w.who[c];
    let at = stash_ix(old.hist, w.owner, j, old.slots[c]);
    let xs = heard_more(w.ls[j], q.log, q2.log, at, draw_ix(old.hist));
    assert(acts_as(w2, touched(old, new, w, c, xs)));
    lemma_touched_rest(old, new, w, w2, c, xs);
    lemma_touched_given(old, new, w, w2, c, xs);
    lemma_more_heard(w.ls[j], w2.ls[j], q.log, q2.log, at, draw_ix(old.hist));
    lemma_pump_plain(h, w.ls[j], w2.ls[j], q, q2, ev, now, rnd, prog, at, draw_ix(old.hist), m);
    if counting(q2) {
        lemma_counted_before(old, u, new, c);
    }
    lemma_room_quiet(h, old.hist, new.hist, w.owner, w2.owner, j, w.ls[j].acts, w2.ls[j].acts, q, q2, m);
    assert(slot_room(h, new, w2, c));
    lemma_rest_counting(h, cfg, old, u, new, w, w2, Some(c));
    lemma_room_rest(h, old, new, w, w2, Some(c));
}

/// The slot pumped.
#[verifier::spinoff_prover]
proof fn lemma_pump_which(old: SpecServer, u: Unit, new: SpecServer) -> (r: (ConnId, Seq<AppEvent>, (nat, nat, nat)))
    requires
        u is Pump,
        unit_ok(old, u, new),
    ensures
        r == pumped(old, u, new),
        old.slots.contains_key(r.0) && new.slots.contains_key(r.0),
        pump_step(old.slots[r.0].q, u->Pump_now, u->Pump_rnd, new.slots[r.0].q, r.1, r.2),
        units_frame(old, new, Some(r.0)),
        new.hist == old.hist,
        new.slots[r.0].addrs == old.slots[r.0].addrs,
{
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    crate::fed_once::lemma_pumped(old, u, new);
    let (c, ev, prog) = pumped(old, u, new);
    let (c0, ev0, prog0) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
            old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c)) && new.hist == old.hist && new.slots[c].addrs
            == old.slots[c].addrs;
    let x0 = (c0, ev0, prog0);
    assert(pump_step(old.slots[x0.0].q, now, rnd, new.slots[x0.0].q, x0.1, x0.2));
    let (q, q2) = (old.slots[c].q, new.slots[c].q);
    assert(pump_step(q, now, rnd, q2, ev, prog) && units_frame(old, new, Some(c)) && new.slots.contains_key(c));
    let m = old.slots[c].addrs;
    assert(new.slots[c].addrs == m) by {
        if c != c0 {
            assert(new.slots[c] == old.slots[c]);
        }
    }
    (c, ev, prog)
}

/// The pump read the datagram kept again.
#[verifier::spinoff_prover]
proof fn lemma_pump_again(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        turn_room(h, cfg, old, u, new, w, w2),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        units_frame(old, new, Some(c)),
        new.hist == old.hist,
        new.slots[c].addrs == old.slots[c].addrs,
        ({
            let (q, q2, j, at, r) = (old.slots[c].q, new.slots[c].q, w.who[c], stash_ix(old.hist, w.owner, w.who[c], old.slots[c]), draw_ix(old.hist));
            &&& q.stash matches Some((d, path)) && conn_fed(q.h3s.conn, q2.h3s.conn, Some(path), 0)
            &&& q2.stash is None || q2.stash == q.stash
            &&& acts_as(w2, heard_next(old, new, w, c, at, r))
            &&& w2.ls[j].acts == w.ls[j].acts + heard_more(w.ls[j], q.log, q2.log, at, r)
            &&& none_given(old.hist, new.hist, w.owner, w2.owner, j)
        }),
        forall|p: PathId| #[trigger] new.slots[c].q.h3s.conn.paths.paths.has(p) == new.slots[c].addrs.contains_key(p),
    ensures
        rooms_told(h, new, w2),
{
    let (q, q2, m) = (old.slots[c].q, new.slots[c].q, old.slots[c].addrs);
    let (j, n) = (w.who[c], old.hist.len() as int);
    let at = stash_ix(old.hist, w.owner, j, old.slots[c]);
    let (d, path) = q.stash->0;
    lemma_room_at(h, cfg, old, u, new, w, w2, c);
    lemma_more_heard(w.ls[j], w2.ls[j], q.log, q2.log, at, draw_ix(old.hist));
    lemma_stash_ix(old.hist, w.owner, j, old.slots[c]);
    assert(kept_last(old.hist, w.owner, j, old.slots[c], at));
    assert(h[at] == old.hist[at]);
    assert(none_given(old.hist, new.hist, w.owner, w2.owner, j));
    assert(w.owner.dom().contains(at));
    assert(given(h, w.owner, w2.owner, j, n, n, at, 0)) by {
        assert forall|y: int| 0 <= y < n && h[y] is Recv && #[trigger] w2.owner.contains_key(y) && w2.owner[y] == j implies w.owner.contains_key(y) by {
            assert(new.hist[y] == h[y]);
        }
    }
    assert(m[path] == ev_peer(h[at]) && m.contains_key(path));
    assert forall|y: int| 0 <= y < n && #[trigger] held_at(h, w.owner, j, d, y) && ev_peer(h[y]) == ev_peer(h[at]) implies y <= at by {
        assert(h[y] == old.hist[y]);
        assert(kept_at(old.hist, w.owner, j, old.slots[c], y));
    }
    assert(read_at(h, w.owner, j, n, n, w.ls[j].acts, w2.ls[j].acts, q, q2, m, m, path, at));
    lemma_heard_room(h, cfg, old, u, new, w, w2, c, at, draw_ix(old.hist), path, 0);
}

/// A pump with nothing kept opens nothing.
#[verifier::spinoff_prover]
proof fn lemma_pump_plain(h: Seq<Ev>, l: Life, l2: Life, q: SpecQuicServer, q2: SpecQuicServer, ev: Seq<AppEvent>, now: u64, rnd: SpecRand,
    prog: (nat, nat, nat), at: int, r: int, m: Map<PathId, Addr>)
    requires
        pump_step(q, now, rnd, q2, ev, prog),
        q.stash is None,
        conn_fed(q.h3s.conn, q2.h3s.conn, None, 0),
        rx_told(q),
        l2.acts == l.acts + heard_more(l, q.log, q2.log, at, r),
    ensures
        forall|i: int| l.acts.len() <= i < l2.acts.len() ==> !((#[trigger] l2.acts[i]) is Opened),
        q2.stash is None,
{
    lemma_told_steps(q, Seq::empty(), 0, now, rnd, q2, ev, prog, arbitrary(), Seq::empty());
    lemma_pump_rx(q, now, rnd, q2, ev, prog);
    lemma_by_prefix(q.log, q2.log, quictls::api_spec::qs_heard::stashed(q), rnd.tls);
    assert(q2.h3s.conn.rx_log.len() == q.h3s.conn.rx_log.len()) by {
        reveal(conn_fed);
        if q2.h3s.conn.rx_log.len() > q.h3s.conn.rx_log.len() {
            assert(None == Some(q2.h3s.conn.rx_log[q.h3s.conn.rx_log.len() as int].path));
        }
    }
    lemma_fresh_heard(h, l.acts, l2.acts, q, q2, q.log, m, None, 0, at, r, l.acts.len());
    reveal(fresh_from);
}

/// The connection that the datagram `h[n]` made: its first path counts it, and nothing came for it before.
#[verifier::spinoff_prover]
proof fn lemma_born_here(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer,
    ev: Seq<AppEvent>, from: Addr, a: Seq<Act>, rx: int)
    requires
        accepted_ok(d, 0, now, r, tp, Some(q), ev),
        0 <= n < h.len(),
        h[n] == (Ev::Recv { now, from, bytes: d }),
        o.contains_key(n) && o[n] == j,
        a == log_acts(q.log, 1, q.log.len() as int, n, rx, 0),
    ensures
        room_told(h, o, j, n + 1, a, q, Map::empty().insert(0, from)),
{
    let m: Map<PathId, Addr> = Map::empty().insert(0, from);
    let c0 = lemma_feds_accept(d, 0, now, r, tp, q, ev);
    lemma_accept_rx(d, 0, now, r, tp, q, ev);
    lemma_log_at(q.log, 1, q.log.len() as int, n, rx, 0);
    lemma_log_kinds(q.log, 1, q.log.len() as int, n, rx, 0);
    reveal(room_told);
    let e = Seq::<Act>::empty();
    assert(e.is_prefix_of(a));
    lemma_to_idle(h, e, a, from);
    assert(sends_some(h, e)) by {
        reveal(sends_some);
    }
    lemma_some_on(h, e, a);
    let c2 = q.h3s.conn;
    lemma_accept_counts(d, 0, now, r, tp, q, ev);
    if counting(q) {
        assert forall|p: PathId| #[trigger] c2.paths.paths.has(p) implies has_room_at(h, o, j, n + 1, a, q, m, p) by {
            let (t, u) = (tr(c0.paths.paths, p), tr(c2.paths.paths, p));
            assert(tr_grew(t, u) && (forall|i: int| t.len() <= i < u.len() ==> !of_send(#[trigger] u[i])) && p == 0) by {
                reveal(conn_fed);
            }
            assert(t.len() == 0);
            lemma_sent_still(t, u);
            assert(sum_from(h, o, j, n, n + 1, from) == d.len()) by {
                assert(sum_from(h, o, j, n, n, from) == 0);
            }
            assert(path_room(h, o, j, n + 1, a, u, m[p], kept_on(q, p), n));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_born_room(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        turn_room(h, cfg, old, u, new, w, w2),
        u matches Unit::Datagram { d, from, now, rnd } && accepted(old, d, from, now, rnd, new),
        acts_as(w2, born_next(old, w, new_slot(old, new), life_of(new.slots[new_slot(old, new)].q, u->Datagram_d, old.hist.len() as int, draw_ix(old.hist)))),
    ensures
        rooms_told(h, new, w2),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (n, rx) = (old.hist.len() as int, draw_ix(old.hist));
    let r = rand_keyed(rnd, old.cfg.reset_key);
    let (c1, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
        new.slots.contains_key(c) && !old.slots.contains_key(c) && tp_for(tp, old.cfg.params, token_od(old, d, from, now))
            && #[trigger] accepted_ok(d, 0, now, r, tp, Some(new.slots[c].q), ev)
            && new.slots[c].q.tls.cfg == old.cfg.chains && new.slots[c].addrs == Map::empty().insert(0, from) && new.slots[c].started == now
            && units_frame(old, new, Some(c));
    let c = new_slot(old, new);
    assert(new.slots.contains_key(c) && !old.slots.contains_key(c));
    assert(c == c1);
    assert(old.hist.is_prefix_of(new.hist) && world_ok(old, w) && world_ok(new, w2) && rooms_told(h, old, w) && new.hist.is_prefix_of(h)) by {
        reveal(turn_room);
        reveal(unit_at);
    }
    assert(h[n] == new.hist[n]);
    let j = w.ls.len() as int;
    let q = new.slots[c].q;
    assert(w2.who[c] == j && w2.who.contains_key(c) && w2.owner.contains_key(n) && w2.owner[n] == j);
    lemma_born_here(h, w2.owner, j, n, d, now, r, tp, q, ev, from, w2.ls[j].acts, rx);
    assert(slot_room(h, new, w2, c));
    assert(rest_kept(old, new, w, w2, Some(c)) && forall|e: ConnId| #[trigger] w2.who.contains_key(e) && Some(c) != Some(e) ==> none_given(
        old.hist,
        new.hist,
        w.owner,
        w2.owner,
        w.who[e],
    )) by {
        assert(!w.owner.contains_key(n));
        assert forall|e: ConnId| #[trigger] w2.who.contains_key(e) && Some(c) != Some(e) implies {
            &&& w.who.contains_key(e) && w2.who[e] == w.who[e]
            &&& slot_still(old, new, e)
            &&& acts_idle(w.ls[w.who[e]].acts, w2.ls[w.who[e]].acts)
            &&& unsent_from(w2.ls[w.who[e]].acts, w.ls[w.who[e]].acts.len() as int)
            &&& none_given(old.hist, new.hist, w.owner, w2.owner, w.who[e])
        } by {
            assert(w.who.contains_key(e));
            assert(old.slots.dom().contains(e));
            assert(old.slots.contains_key(e));
            lemma_same_still(old, new, e);
            let a = w.ls[w.who[e]].acts;
            assert(a.take(a.len() as int) =~= a);
        }
    }
    lemma_rest_counting(h, cfg, old, u, new, w, w2, Some(c));
    lemma_room_rest(h, old, new, w, w2, Some(c));
}

/// The acts that a unit gives the lives have their size.
pub open spec fn new_sized(h: Seq<Ev>, ls: Seq<Life>, ls2: Seq<Life>) -> bool {
    forall|j: int, i: int| 0 <= j < ls2.len() && (if j < ls.len() { ls[j].acts.len() as int } else { 0 }) <= i < ls2[j].acts.len()
        ==> act_sized(h, ls2[j].acts.take(i), #[trigger] ls2[j].acts[i])
}

/// The acts `xs` are all that the unit gives.
#[verifier::spinoff_prover]
proof fn lemma_touched_sized(h: Seq<Ev>, old: SpecServer, new: SpecServer, w: World, w2: World, c: ConnId, xs: Seq<Act>)
    requires
        world_ok(old, w),
        old.slots.contains_key(c),
        acts_as(w2, touched(old, new, w, c, xs)),
        forall|x: int| 0 <= x < xs.len() ==> act_sized(h, w.ls[w.who[c]].acts + xs.take(x), #[trigger] xs[x]),
    ensures
        new_sized(h, w.ls, w2.ls),
{
    let j = w.who[c];
    let a = w.ls[j].acts;
    assert(w.who.dom().contains(c));
    assert forall|x: int, i: int| 0 <= x < w2.ls.len() && (if x < w.ls.len() { w.ls[x].acts.len() as int } else { 0 }) <= i < w2.ls[x].acts.len()
        implies act_sized(h, w2.ls[x].acts.take(i), #[trigger] w2.ls[x].acts[i]) by {
        assert(w2.ls.len() == w.ls.len());
        if x == j {
            let z = i - a.len();
            assert(w2.ls[x].acts[i] == xs[z]);
            assert(w2.ls[x].acts.take(i) =~= a + xs.take(z));
            assert(act_sized(h, a + xs.take(z), xs[z]));
        } else {
            assert(w2.ls[x].acts == w.ls[x].acts);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_transmit_room(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        u is Transmit,
        turn_room(h, cfg, old, u, new, w, w2),
    ensures
        rooms_told(h, new, w2),
        new_sized(h, w.ls, w2.ls),
{
    let (c, now, n) = (u->Transmit_slot, u->Transmit_now, old.hist.len() as int);
    let k = new.hist.len() - n;
    let gs = crate::sealed::unit_gens(old, c, now, new);
    let (q0, q, m) = (old.slots[c].q, new.slots[c].q, old.slots[c].addrs);
    let xs = sent_acts(n, q0, q, k, gs);
    assert(unit_ok(old, u, new) && acts_as(w2, moved_next(old, u, new, w)) && world_ok(old, w) && rooms_told(h, old, w) && old.hist.is_prefix_of(new.hist)) by {
        reveal(turn_room);
        reveal(unit_at);
    }
    assert(sent_ok(old, c, now, new));
    lemma_room_at(h, cfg, old, u, new, w, w2, c);
    assert(acts_as(w2, touched(old, new, w, c, xs))) by {
        reveal(moved_next);
    }
    lemma_touched_rest(old, new, w, w2, c, xs);
    let j = w.who[c];
    let a = w.ls[j].acts;
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    assert forall|y: int| n <= y < new.hist.len() implies !(#[trigger] new.hist[y] is Recv) by {
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, y - n));
    }
    lemma_touched_given(old, new, w, w2, c, xs);
    lemma_room_chain(h, w.owner, j, n, new.hist, old.slots[c], now, paths, chain, k, a, gs, k);
    let p = chain[k];
    let b = a + sent_acts(n, q0, p, k, gs);
    assert(q == chain[k + 1]);
    if q != p {
        lemma_no_poll(p, now, q);
        lemma_sent_transmit(p, now, q, None, Seq::empty());
        assert(p.h3s.conn.v_out_log() == q.h3s.conn.v_out_log());
    } else {
        lemma_fed_kept(p.h3s.conn, q.h3s.conn, None, 0);
    }
    assert(sent_acts(n, q0, p, k, gs) =~= xs);
    assert(b.take(b.len() as int) =~= b);
    if q != p {
        lemma_send_counting(p, now, q, None, Seq::empty());
    }
    lemma_room_quiet(h, old.hist, new.hist, w.owner, w2.owner, j, b, b, p, q, m);
    assert(slot_room(h, new, w2, c));
    lemma_rest_counting(h, cfg, old, u, new, w, w2, Some(c));
    lemma_room_rest(h, old, new, w, w2, Some(c));
    lemma_touched_sized(h, old, new, w, w2, c, xs);
}

/// A unit that read no datagram and sent none.
#[verifier::spinoff_prover]
proof fn lemma_still_room(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        turn_room(h, cfg, old, u, new, w, w2),
        !(u is Transmit) && !(u is Pump),
        u is Datagram ==> new.slots.dom() == old.slots.dom() && acts_as(w2, w),
        u matches Unit::Datagram { d, from, now, rnd } ==> !(route_spec(old.route, d) matches SpecRoute::Existing(e) && old.slots.contains_key(e)
            && delivered(old, e, d, from, now, rnd, new)),
    ensures
        rooms_told(h, new, w2),
{
    reveal(turn_room);
    reveal(unit_at);
    assert(rest_kept(old, new, w, w2, None) && forall|c: ConnId| #[trigger] w2.who.contains_key(c) ==> none_given(
        old.hist,
        new.hist,
        w.owner,
        w2.owner,
        w.who[c],
    )) by {
        reveal(moved_next);
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies {
            &&& w.who.contains_key(c) && w2.who[c] == w.who[c]
            &&& slot_still(old, new, c)
            &&& acts_idle(w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts)
            &&& unsent_from(w2.ls[w.who[c]].acts, w.ls[w.who[c]].acts.len() as int)
            &&& no_drop(w.ls[w.who[c]].acts) ==> no_drop(w2.ls[w.who[c]].acts)
            &&& none_given(old.hist, new.hist, w.owner, w2.owner, w.who[c])
        } by {
            assert(w.who.contains_key(c));
            assert(old.slots.dom().contains(c));
            assert(new.slots.dom().contains(c));
            assert(old.slots.contains_key(c) && new.slots.contains_key(c));
            lemma_unit_still(old, u, new, c);
            let (a, b) = (w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts);
            assert(a.take(a.len() as int) =~= a);
            assert(b.take(a.len() as int) =~= a);
            assert(w2.owner == w.owner);
        }
    }
    lemma_rest_counting(h, cfg, old, u, new, w, w2, None);
    lemma_room_rest(h, old, new, w, w2, None);
}

#[verifier::spinoff_prover]
proof fn lemma_unit_room(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        turn_room(h, cfg, old, u, new, w, w2),
        !(u is Transmit),
    ensures
        rooms_told(h, new, w2),
{
    if u is Pump {
        lemma_pump_room(h, cfg, old, u, new, w, w2);
    } else if let Unit::Datagram { d, from, now, rnd } = u {
        assert(dispatch_ok(old, d, from, now, rnd, new) && acts_as(w2, dgram_next(old, u, new, w))) by {
            reveal(turn_room);
            reveal(unit_at);
            reveal(moved_next);
        }
        match crate::theorem::shell_route(old, d, from) {
            SpecRoute::Existing(c) if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) => {
                lemma_delivered_room(h, cfg, old, u, new, w, w2, c);
            },
            SpecRoute::NewInitial if new.slots != old.slots => {
                assert(initial_ok(old, d, from, now, rnd, new));
                assert(accepted(old, d, from, now, rnd, new));
                lemma_born_room(h, cfg, old, u, new, w, w2);
            },
            _ => {
                assert(new.slots.dom() =~= old.slots.dom());
                lemma_still_room(h, cfg, old, u, new, w, w2);
            },
        }
    } else {
        lemma_still_room(h, cfg, old, u, new, w, w2);
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// What HTTP/3 read and answered in the unit takes no datagram and sends none.
#[verifier::spinoff_prover]
proof fn lemma_said_room(h: Seq<Ev>, s: SpecServer, v: World, w: World)
    requires
        rooms_told(h, s, v),
        world_ok(s, v),
        s.hist.is_prefix_of(h),
        w.who == v.who && w.owner == v.owner,
        says(v.ls, w.ls),
    ensures
        rooms_told(h, s, w),
{
    assert(s.hist.take(s.hist.len() as int) =~= s.hist);
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies {
        &&& acts_idle(v.ls[v.who[c]].acts, w.ls[v.who[c]].acts)
        &&& unsent_from(w.ls[v.who[c]].acts, v.ls[v.who[c]].acts.len() as int)
        &&& no_drop(v.ls[v.who[c]].acts) ==> no_drop(w.ls[v.who[c]].acts)
        &&& slot_still(s, s, c)
    } by {
        let j = v.who[c];
        assert(v.who.contains_key(c));
        assert(said_on(v.ls[j], w.ls[j]));
        lemma_said_idle(v.ls[j], w.ls[j]);
        lemma_same_still(s, s, c);
    }
    lemma_room_rest(h, s, s, v, w, None);
}

proof fn lemma_rooms_as(h: Seq<Ev>, s: SpecServer, v: World, w: World)
    requires
        rooms_told(h, s, v),
        forall|c: ConnId| #[trigger] v.who.contains_key(c) ==> 0 <= v.who[c] < v.ls.len(),
        acts_as(w, v),
    ensures
        rooms_told(h, s, w),
{
    reveal(rooms_told);
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies slot_room(h, s, w, c) by {
        assert(slot_room(h, s, v, c));
        assert(w.ls[w.who[c]].acts == v.ls[v.who[c]].acts);
    }
}

/// A unit that is no transmit gives no life a send.
#[verifier::spinoff_prover]
proof fn lemma_silent_sized(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        grows(w.ls, w2.ls),
        acts_as(w2, acts_next(old, u, new, w)),
        !(u is Transmit),
    ensures
        new_sized(h, w.ls, w2.ls),
{
    crate::numbers::lemma_unit_silent(old, u, new, w);
    let v = acts_next(old, u, new, w);
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && (if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }) <= i < w2.ls[j].acts.len()
        implies act_sized(h, w2.ls[j].acts.take(i), #[trigger] w2.ls[j].acts[i]) by {
        assert(sents(v.ls[j].acts) == sents(w2.ls[j].acts));
        let a = if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() };
        if j < w.ls.len() {
            assert(life_grows(w.ls[j], w2.ls[j]));
        }
        lemma_none_sent(a, w2.ls[j].acts, i);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sized_on(h: Seq<Ev>, ls: Seq<Life>, ls2: Seq<Life>)
    requires
        lives_sized(h, ls),
        grows(ls, ls2),
        new_sized(h, ls, ls2),
    ensures
        lives_sized(h, ls2),
{
    reveal(lives_sized);
    assert forall|j: int, i: int| 0 <= j < ls2.len() && 0 <= i < ls2[j].acts.len() implies act_sized(h, ls2[j].acts.take(i), #[trigger] ls2[j].acts[i]) by {
        if j < ls.len() && i < ls[j].acts.len() {
            assert(life_grows(ls[j], ls2[j]));
            assert(ls2[j].acts[i] == ls[j].acts[i]);
            assert(ls2[j].acts.take(i) =~= ls[j].acts.take(i));
            assert(act_sized(h, ls[j].acts.take(i), ls[j].acts[i]));
        }
    }
}

/// `v` is `w` and what the unit did, `w2` the lives of the next view.
#[verifier::spinoff_prover]
proof fn lemma_room_step(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, v: World, w2: World)
    requires
        v == moved_next(old, u, new, w),
        unit_at(h, cfg, old, u, new, w, v),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.is_prefix_of(new.hist),
        slots_on_paths(new),
        grows(w.ls, w2.ls),
        rooms_told(h, old, w),
        lives_sized(h, w.ls),
    ensures
        rooms_told(h, new, w2),
        lives_sized(h, w2.ls),
{
    assert(world_ok(new, v) && world_ok(old, w) && unit_ok(old, u, new) && new.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    assert(turn_room(h, cfg, old, u, new, w, v)) by {
        reveal(turn_room);
    }
    let b = acts_next(old, u, new, w);
    lemma_moved(old, u, new, w);
    if u is Transmit {
        lemma_transmit_room(h, cfg, old, u, new, w, v);
        assert forall|j: int, i: int| 0 <= j < w2.ls.len() && (if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }) <= i < w2.ls[j].acts.len()
            implies act_sized(h, w2.ls[j].acts.take(i), #[trigger] w2.ls[j].acts[i]) by {
            assert(w2.ls[j].acts == v.ls[j].acts);
            assert(act_sized(h, v.ls[j].acts.take(i), v.ls[j].acts[i]));
        }
    } else {
        lemma_unit_room(h, cfg, old, u, new, w, v);
        lemma_silent_sized(h, old, u, new, w, w2);
    }
    lemma_sized_on(h, w.ls, w2.ls);
    lemma_said_room(h, new, v, b);
    lemma_rooms_as(h, new, b, w2);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_room_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        rooms_told(h, run[k], led_of(run, units, k).0),
        lives_sized(h, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_room_upto(h, cfg, run, units, i);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_amps_upto(h, cfg, run, units, i);
        let v = lemma_moved_at(h, cfg, run, units, i);
        lemma_step_of(h, cfg, run, units, i);
        lemma_led_acts(h, cfg, run, units, i);
        lemma_hist_at(h, cfg, run, units, k);
        lemma_slots_on_paths(h, cfg, run, units, k);
        lemma_room_step(h, cfg, run[i], units[i], run[k], w, v, w2);
    } else {
        reveal(rooms_told);
        reveal(lives_sized);
    }
}

/// Of a life of a run, each datagram.
pub proof fn lemma_lift_sized(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
    ensures
        act_sized(h, ls[j].acts.take(n), ls[j].acts[n]),
{
    hide(server_ok_run);
    lemma_room_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    reveal(lives_sized);
}

// ---- With loss recovery's acts.

/// `bytes_opened` reads none of them.
#[verifier::spinoff_prover]
proof fn lemma_opened_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: nat, from: Addr)
    requires
        alike(l, m, a, b),
    ensures
        bytes_opened(h, b, n, from) == bytes_opened(h, a, n, from),
    decreases n,
{
    if 0 < n <= h.len() {
        let y = n - 1;
        lemma_opened_same(h, cfg, l, m, a, b, y as nat, from);
        if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, .. } && at == y) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, .. } && at == y);
            let x = lemma_act_in(a, b, i);
            assert(b[x] is Opened);
        }
        if exists|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, .. } && at == y) {
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, .. } && at == y);
            let x = lemma_act_in(b, a, i);
            assert(a[x] is Opened);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_sized_blind(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, ps: Seq<SpecOutPacket>)
    requires
        alike(l, m, a, b),
        sized(h, a, at, ps),
    ensures
        sized(h, b, at, ps),
{
    reveal(sized);
    let to = ev_peer(h[at]);
    lemma_opened_same(h, cfg, l, m, a, b, at as nat, to);
    crate::blind::lemma_blind_to(h, a, to);
    crate::blind::lemma_blind_to(h, b, to);
    if validated(h, b, to) {
        crate::blind::lemma_blind_valid(h, b, a, to);
    }
}

} // verus!
