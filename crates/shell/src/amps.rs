//! RFC 9000 §8.1 over the lives (master clause B6): until the client's address is validated a life sends it at most three times the
//! bytes that came from there. quic says it of each path's own history (`trs_lawful`), quictls what each call adds to that history and
//! why (`conn_fed`, `conn_polled`). Here a slot's paths are its addresses: what a path counts as received is at most what the
//! history gave the slot's life from the path's address, what it counts as sent at least what the life sent there, and what validated
//! it are acts of the life. By induction over the run it is so of every life.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::asks::{asks_data, asks_let, asks_told, lemma_asks_fed, lemma_asks_idle, lemma_asks_none, lemma_asks_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::chals_by::{asked_data, lemma_asked_same, lemma_first_answer};
use crate::credit::*;
#[cfg(verus_keep_ghost)]
use crate::echoes::{chals_came, lemma_chals_came, lemma_replies_fed, lemma_replies_none, lemma_replies_sent, replies_told};
use crate::exact::*;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
#[cfg(verus_keep_ghost)]
use crate::recs::addrs_grew;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::amp::{recv_sum, sent_sum, validated_in, AmpEv};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::of_send;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::lemma_conn_paths;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{path_frame, path_frames, paths_sent, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::asks_wide;
#[cfg(verus_keep_ghost)]
use quic::datagram::out_datagram_len;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{got_pkts, lemma_got_push};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_credit::plain_frames;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::qs_paths;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::tp_for;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::*;

verus! {

// =====================================================================================================================
// What a life received from an address, and what validated it
// =====================================================================================================================

/// The bytes of the datagrams from `from` among the first `n` events that are life `j`'s.
pub open spec fn recv_by(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, from: Addr) -> nat
    decreases n,
{
    if n <= 0 || n > h.len() {
        0
    } else {
        recv_by(h, o, j, n - 1, from) + match h[n - 1] {
            Ev::Recv { from: f, bytes, .. } if f == from && o.contains_key(n - 1) && o[n - 1] == j => bytes.len(),
            _ => 0,
        }
    }
}

/// More owners and more events only add.
pub proof fn lemma_recv_more(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, m: int, from: Addr)
    requires
        o.submap_of(o2),
        0 <= n <= m <= h.len(),
    ensures
        recv_by(h, o, j, n, from) <= recv_by(h, o2, j, m, from),
    decreases m,
{
    if m > 0 {
        assert(o.contains_key(m - 1) ==> o2.contains_key(m - 1) && o2[m - 1] == o[m - 1]);
        if n == m {
            lemma_recv_more(h, o, o2, j, n - 1, m - 1, from);
        } else {
            lemma_recv_more(h, o, o2, j, n, m - 1, from);
        }
    }
}

/// `x` is a Handshake packet that came from `to`.
pub open spec fn is_hs_from(h: Seq<Ev>, x: Act, to: Addr) -> bool {
    x matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to
}

pub open spec fn hs_from(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> bool {
    exists|i: int| 0 <= i < a.len() && is_hs_from(h, #[trigger] a[i], to)
}

/// `x` is a packet that came from `to` under the ID `d` of ours.
pub open spec fn is_under(h: Seq<Ev>, x: Act, d: Seq<u8>, to: Addr) -> bool {
    x matches Act::Opened { at, p, .. } && p.dcid == d && ev_peer(h[at]) == to
}

pub open spec fn used_by(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, to: Addr) -> bool {
    exists|i: int| 0 <= i < a.len() && is_under(h, #[trigger] a[i], d, to)
}

/// A PATH_CHALLENGE with the data `d` went to `to`.
pub open spec fn asked_to(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, to: Addr) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).peer == to && frames_out(h, a)[i].f == SpecFrame::PathChallenge(d)
}

/// Act `x` sent a PATH_CHALLENGE with the data `d` to `to`, in a datagram of at least 1200 bytes.
pub open spec fn asks_in(h: Seq<Ev>, x: Act, d: Seq<u8>, to: Addr) -> bool {
    x matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == to && ev_data(h[at]).len() >= 1200 && exists|i: int| 0 <= i < frames_of(0, to, ps).len()
        && (#[trigger] frames_of(0, to, ps)[i]).f == SpecFrame::PathChallenge(d)
}

/// ... some act of `a` did.
pub open spec fn asked_full(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, to: Addr) -> bool {
    exists|i: int| 0 <= i < a.len() && asks_in(h, #[trigger] a[i], d, to)
}

pub open spec fn no_drop(a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Dropped)
}

pub proof fn lemma_since_all(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        no_drop(a),
    ensures
        since_drop(h, a, to) == a,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(!(a[a.len() - 1] is Dropped));
        let q = a.drop_last();
        assert(no_drop(q)) by {
            assert forall|i: int| 0 <= i < q.len() implies !((#[trigger] q[i]) is Dropped) by {
                assert(a[i] == q[i]);
            }
        }
        lemma_since_all(h, q, to);
        assert(q.push(a.last()) =~= a);
    } else {
        assert(since_drop(h, a, to) =~= a);
    }
}

/// What a life did stays, as it does more.
pub proof fn lemma_more_acts(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr)
    requires
        a.is_prefix_of(b),
    ensures
        hs_from(h, a, to) ==> hs_from(h, b, to),
        forall|d: Seq<u8>| #[trigger] used_by(h, a, d, to) ==> used_by(h, b, d, to),
        forall|d: Seq<u8>| #[trigger] asked_to(h, a, d, to) ==> asked_to(h, b, d, to),
        forall|d: Seq<u8>| #[trigger] full_to(h, a, d, to) ==> full_to(h, b, d, to),
        forall|d: Seq<u8>| #[trigger] asked_full(h, a, d, to) ==> asked_full(h, b, d, to),
{
    assert forall|d: Seq<u8>| #[trigger] asked_full(h, a, d, to) implies asked_full(h, b, d, to) by {
        let i = choose|i: int| 0 <= i < a.len() && asks_in(h, #[trigger] a[i], d, to);
        assert(b[i] == a[i]);
    }
    if hs_from(h, a, to) {
        let i = choose|i: int| 0 <= i < a.len() && is_hs_from(h, #[trigger] a[i], to);
        assert(b[i] == a[i]);
    }
    assert forall|d: Seq<u8>| #[trigger] used_by(h, a, d, to) implies used_by(h, b, d, to) by {
        let i = choose|i: int| 0 <= i < a.len() && is_under(h, #[trigger] a[i], d, to);
        assert(b[i] == a[i]);
    }
    assert forall|d: Seq<u8>| #[trigger] full_to(h, a, d, to) implies full_to(h, b, d, to) by {
        reveal(full_to);
        let i = choose|i: int| #[trigger] asks_at(h, a, i, d, to) && ev_data(h[a[i]->Sent_at]).len() >= 1200;
        assert(b[i] == a[i]);
        assert(asks_at(h, b, i, d, to));
    }
    lemma_out_prefix(h, a, b);
    assert forall|d: Seq<u8>| #[trigger] asked_to(h, a, d, to) implies asked_to(h, b, d, to) by {
        let i = choose|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).peer == to && frames_out(h, a)[i].f
            == SpecFrame::PathChallenge(d);
        assert(frames_out(h, b)[i] == frames_out(h, a)[i]);
    }
}

proof fn lemma_out_prefix(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
    ensures
        frames_out(h, a).is_prefix_of(frames_out(h, b)),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        assert(a.is_prefix_of(b.drop_last())) by {
            assert(b.drop_last().take(a.len() as int) =~= b.take(a.len() as int));
        }
        lemma_out_prefix(h, a, b.drop_last());
    }
}

/// The acts after the first `n` sent nothing.
pub open spec fn unsent_from(a: Seq<Act>, n: int) -> bool {
    forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Sent)
}

pub proof fn lemma_to_idle(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr)
    requires
        a.is_prefix_of(b),
        unsent_from(b, a.len() as int),
    ensures
        bytes_to(h, a, to) == bytes_to(h, b, to),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(!(b[b.len() - 1] is Sent));
        assert(a.is_prefix_of(q)) by {
            assert(q.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert(unsent_from(q, a.len() as int)) by {
            assert forall|i: int| a.len() <= i < q.len() implies !((#[trigger] q[i]) is Sent) by {
                assert(b[i] == q[i]);
            }
        }
        lemma_to_idle(h, a, q, to);
    }
}

// =====================================================================================================================
// One slot
// =====================================================================================================================

/// The bytes of a path to `to`.
pub open spec fn path_counts(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, t: Seq<AmpEv>, to: Addr) -> bool {
    recv_sum(t) <= recv_by(h, o, j, n, to) && bytes_to(h, a, to) == sent_sum(t)
}

/// `x` came from its path's address, under the ID it names; if it is a Handshake packet, one came from there.
pub open spec fn rx_at(h: Seq<Ev>, a: Seq<Act>, x: RxPkt, m: Map<PathId, Addr>) -> bool {
    m.contains_key(x.path) && used_by(h, a, x.p.dcid, m[x.path]) && (x.p.kind is Handshake ==> hs_from(h, a, m[x.path]))
}

/// A datagram of 1200 bytes or more, sent to `to`, carried a PATH_CHALLENGE with the data `d`.
#[verifier::opaque]
pub open spec fn full_to(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, to: Addr) -> bool {
    exists|i: int| #[trigger] asks_at(h, a, i, d, to) && ev_data(h[a[i]->Sent_at]).len() >= 1200
}

/// Event `e` of path `p`: a validation is by a packet processed, a challenge went to the path's address, a padded one in 1200 bytes.
pub open spec fn ev_at(h: Seq<Ev>, a: Seq<Act>, l: Seq<RxPkt>, p: PathId, e: AmpEv, m: Map<PathId, Addr>) -> bool {
    match e {
        AmpEv::Asked { data, padded, .. } => m.contains_key(p) && asked_to(h, a, data@, m[p]) && (padded ==> full_to(h, a, data@, m[p]) && asked_full(h, a, data@, m[p])),
        _ => backed(l, p, e),
    }
}

/// Each validation that the history of a path has as abandoned was so by the connection's clock.
pub open spec fn expired_by(c: SpecConn) -> bool {
    forall|p: PathId, i: int| 0 <= i < tr(c.paths.paths, p).len() && (#[trigger] tr(c.paths.paths, p)[i]) is Expired
        ==> tr(c.paths.paths, p)[i]->Expired_now <= c.now
}

/// A step that sends nothing keeps it.
proof fn lemma_expired_fed(c: SpecConn, c2: SpecConn, path: Option<PathId>, len: nat)
    requires
        expired_by(c),
        conn_fed(c, c2, path, len),
    ensures
        expired_by(c2),
{
    reveal(conn_fed);
    let (x, y) = (c.paths.paths, c2.paths.paths);
    assert forall|p: PathId, i: int| 0 <= i < tr(y, p).len() && (#[trigger] tr(y, p)[i]) is Expired implies tr(y, p)[i]->Expired_now <= c2.now by {
        assert(tr_grew(tr(x, p), tr(y, p)));
        if i < tr(x, p).len() {
            assert(tr(y, p)[i] == tr(x, p)[i]);
        }
    }
}

/// A datagram sent keeps it: it abandons none.
proof fn lemma_expired_sent(c: SpecConn, c2: SpecConn, dg: SpecOutDatagram)
    requires
        expired_by(c),
        conn_polled(c, c2, Some(dg), c2.now),
    ensures
        expired_by(c2),
{
    reveal(paths_sent);
    let (y, z) = (c.paths.paths, c2.paths.paths);
    assert forall|p: PathId, i: int| 0 <= i < tr(z, p).len() && (#[trigger] tr(z, p)[i]) is Expired implies tr(z, p)[i]->Expired_now <= c2.now by {
        if p != dg.path {
            assert(tr(z, p) == tr(y, p));
        } else if i < tr(y, p).len() {
            assert(tr(z, p)[i] == tr(y, p)[i]);
        } else if i < tr(z, p).len() - 1 {
            let k = i - tr(y, p).len();
            assert(quic::api_spec::path_heard::frame_out(tr(z, p)[tr(y, p).len() + k], quic::api_spec::path_heard::path_frames(dg)[k], c2.now,
                out_datagram_len(dg)));
        }
    }
}

/// Each event of each path's history was allowed when it happened (`trs_lawful`).
pub open spec fn runs_may(c: SpecConn) -> bool {
    forall|p: PathId| quic::api_spec::path_run::run_may(#[trigger] tr(c.paths.paths, p))
}

pub proof fn lemma_runs_lawful(c: SpecConn)
    requires
        trs_lawful(c),
    ensures
        runs_may(c),
{
    reveal(trs_lawful);
}

/// No path has the address `to`.
pub open spec fn addr_free(m: Map<PathId, Addr>, to: Addr) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) ==> m[p] != to
}

/// Each path has an address of its own.
pub open spec fn addrs_apart(m: Map<PathId, Addr>) -> bool {
    forall|p: PathId, q: PathId| #[trigger] m.contains_key(p) && #[trigger] m.contains_key(q) && p != q ==> m[p] != m[q]
}

/// Each datagram of the acts went to the address of a path.
#[verifier::opaque]
pub open spec fn sent_held(h: Seq<Ev>, a: Seq<Act>, m: Map<PathId, Addr>) -> bool {
    forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Sent ==> !addr_free(m, ev_peer(h[a[i]->Sent_at]))
}

/// Acts that send nothing, at paths that keep their addresses.
proof fn lemma_held_idle(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        sent_held(h, a, m),
        a.is_prefix_of(b),
        unsent_from(b, a.len() as int),
        crate::recs::addrs_grew(m, m2),
    ensures
        sent_held(h, b, m2),
{
    reveal(sent_held);
    assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Sent implies !addr_free(m2, ev_peer(h[b[i]->Sent_at])) by {
        assert(i < a.len() && b.take(a.len() as int)[i] == a[i]);
        let to = ev_peer(h[a[i]->Sent_at]);
        assert(!addr_free(m, to));
        let q = choose|q: PathId| #[trigger] m.contains_key(q) && m[q] == to;
        assert(m2.contains_key(q) && m2[q] == to);
    }
}

/// One datagram more, to the address of path `p`.
proof fn lemma_held_push(h: Seq<Ev>, a: Seq<Act>, x: Act, m: Map<PathId, Addr>, p: PathId)
    requires
        sent_held(h, a, m),
        x is Sent,
        m.contains_key(p),
        ev_peer(h[x->Sent_at]) == m[p],
    ensures
        sent_held(h, a.push(x), m),
{
    reveal(sent_held);
    let b = a.push(x);
    assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Sent implies !addr_free(m, ev_peer(h[b[i]->Sent_at])) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        } else {
            assert(m.contains_key(p) && m[p] == ev_peer(h[b[i]->Sent_at]));
        }
    }
}

/// An address that the life's connection sent to is one of its paths' (RFC 9000 §10.3.1: where its reset tokens count).
pub proof fn lemma_sent_holds(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, i: int)
    requires
        amp_told(h, o, j, n, a, q, m),
        0 <= i < a.len(),
        a[i] is Sent,
    ensures
        !addr_free(m, ev_peer(h[a[i]->Sent_at])),
{
    reveal(amp_told);
    reveal(sent_held);
}

/// Act `x` sent `to` a PATH_CHALLENGE in a datagram of less than 1200 bytes.
pub open spec fn asks_narrow(h: Seq<Ev>, x: Act, to: Addr) -> bool {
    x matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == to && ev_data(h[at]).len() < 1200 && exists|i: int| 0 <= i < frames_of(0, to, ps).len()
        && (#[trigger] frames_of(0, to, ps)[i]).f is PathChallenge
}

/// Each narrow challenge an address was sent is one that its path's history has so (§8.2.1).
#[verifier::opaque]
pub open spec fn narrow_held(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>) -> bool {
    forall|i: int, to: Addr| 0 <= i < a.len() && #[trigger] asks_narrow(h, a[i], to) ==> exists|p: PathId| #[trigger] m.contains_key(p) && m[p] == to
        && !asks_wide(tr(c.paths.paths, p))
}

/// Acts that send nothing, at paths that keep their addresses and their histories.
proof fn lemma_narrow_idle(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        narrow_held(h, a, c, m),
        a.is_prefix_of(b),
        unsent_from(b, a.len() as int),
        crate::recs::addrs_grew(m, m2),
        forall|p: PathId| #[trigger] m.contains_key(p) ==> tr_grew(tr(c.paths.paths, p), tr(c2.paths.paths, p)),
    ensures
        narrow_held(h, b, c2, m2),
{
    reveal(narrow_held);
    assert forall|i: int, to: Addr| 0 <= i < b.len() && #[trigger] asks_narrow(h, b[i], to) implies exists|p: PathId| #[trigger] m2.contains_key(p)
        && m2[p] == to && !asks_wide(tr(c2.paths.paths, p)) by {
        assert(i < a.len() && b.take(a.len() as int)[i] == a[i]);
        assert(asks_narrow(h, a[i], to));
        let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == to && !asks_wide(tr(c.paths.paths, p));
        lemma_wide_back(tr(c.paths.paths, p), tr(c2.paths.paths, p));
        assert(m2.contains_key(p) && m2[p] == to);
    }
}

proof fn lemma_wide_back(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        !asks_wide(t),
    ensures
        !asks_wide(u),
{
    let i = choose|i: int| 0 <= i < t.len() && (#[trigger] t[i]) is Asked && !t[i]->Asked_padded;
    assert(u[i] == t[i]);
}

/// One datagram more, on path `p`: a challenge in it that is narrow is in the history so (`path_heard::frame_out`).
proof fn lemma_narrow_sent(h: Seq<Ev>, a: Seq<Act>, x: Act, c: SpecConn, c2: SpecConn, m: Map<PathId, Addr>, dg: SpecOutDatagram, now: u64)
    requires
        narrow_held(h, a, c, m),
        paths_sent(c.paths.paths, c2.paths.paths, Some(dg), now),
        x is Sent,
        x->Sent_ps == dg.packets,
        ev_data(h[x->Sent_at]).len() == out_datagram_len(dg),
        m.contains_key(dg.path),
        ev_peer(h[x->Sent_at]) == m[dg.path],
    ensures
        narrow_held(h, a.push(x), c2, m),
{
    reveal(narrow_held);
    reveal(paths_sent);
    let b = a.push(x);
    let (y, z) = (c.paths.paths, c2.paths.paths);
    assert forall|i: int, to: Addr| 0 <= i < b.len() && #[trigger] asks_narrow(h, b[i], to) implies exists|p: PathId| #[trigger] m.contains_key(p)
        && m[p] == to && !asks_wide(tr(z, p)) by {
        if i < a.len() {
            assert(b[i] == a[i]);
            let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == to && !asks_wide(tr(y, p));
            if p != dg.path {
                assert(tr(z, p) == tr(y, p));
            } else {
                lemma_wide_back(tr(y, p), tr(z, p));
            }
        } else {
            let (ps, fs, n) = (dg.packets, path_frames(dg), out_datagram_len(dg));
            let k = choose|k: int| 0 <= k < frames_of(0, to, ps).len() && (#[trigger] frames_of(0, to, ps)[k]).f is PathChallenge;
            if fs.len() == 0 {
                lemma_no_path_frames(0, to, ps, k);
            }
            assert(ps.drop_last() =~= Seq::empty() && ps.last() == ps[0]);
            assert(frames_of(0, to, ps.drop_last()) =~= Seq::<Fr>::empty());
            assert(frames_of(0, to, ps) =~= frs(ps[0].kind, ps[0].pn, 0, to, fs));
            assert(frames_of(0, to, ps)[k].f == fs[k]);
            let (t, u) = (tr(y, dg.path), tr(z, dg.path));
            assert(quic::api_spec::path_heard::frame_out(u[t.len() + k], fs[k], now, n));
            assert(!asks_wide(u)) by {
                assert(u[t.len() + k] is Asked && !u[t.len() + k]->Asked_padded);
            }
        }
    }
}

/// A frame of a datagram's packets is one of one of them.
proof fn lemma_no_path_frames(now: u64, to: Addr, ps: Seq<SpecOutPacket>, k: int)
    requires
        0 <= k < frames_of(now, to, ps).len(),
        forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> !path_frame(#[trigger] ps[i].frames[j]),
    ensures
        !(frames_of(now, to, ps)[k].f is PathChallenge),
    decreases ps.len(),
{
    let q = ps.drop_last();
    let p = ps.last();
    assert(frames_of(now, to, ps) == frames_of(now, to, q) + frs(p.kind, p.pn, now, to, p.frames));
    if k < frames_of(now, to, q).len() {
        assert forall|i: int, j: int| 0 <= i < q.len() && 0 <= j < q[i].frames.len() implies !path_frame(#[trigger] q[i].frames[j]) by {
            assert(q[i] == ps[i]);
        }
        lemma_no_path_frames(now, to, q, k);
    } else {
        let j = k - frames_of(now, to, q).len();
        assert(frames_of(now, to, ps)[k].f == p.frames[j]);
        assert(!path_frame(ps[ps.len() - 1].frames[j]));
    }
}

/// The paths of connection `q`, whose life `j` did `a`, by their addresses `m`, the first `n` events being there.
#[verifier::opaque]
pub open spec fn amp_told(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>) -> bool {
    let c = q.h3s.conn;
    &&& c.rs is Some
    &&& rx_told(q) && bare(frames_in(h, a)) == plain_frames(rx_pkts(c))
    &&& no_drop(a)
    &&& addrs_apart(m)
    &&& sent_held(h, a, m)
    // §8.2.1: a narrow challenge it sent is in its path's history so
    &&& narrow_held(h, a, c, m)
    &&& forall|p: PathId| #[trigger] c.paths.paths.ever(p) ==> m.contains_key(p)
    // no path is forgotten
    &&& forall|p: PathId| #[trigger] c.paths.paths.ever(p) ==> c.paths.paths.has(p)
    &&& stash_path(q) matches Some(p) ==> m.contains_key(p)
    &&& forall|p: PathId| #[trigger] m.contains_key(p) ==> path_counts(h, o, j, n, a, tr(c.paths.paths, p), m[p])
    &&& forall|k: int| 0 <= k < c.rx_log.len() ==> rx_at(h, a, #[trigger] c.rx_log[k], m)
    &&& forall|p: PathId, i: int| 0 <= i < tr(c.paths.paths, p).len() ==> ev_at(h, a, c.rx_log, p, #[trigger] tr(c.paths.paths, p)[i], m)
    &&& forall|to: Addr| addr_free(m, to) ==> #[trigger] bytes_to(h, a, to) == 0
    // §8.2.3: a path whose history validated it has its address validated by the acts
    &&& forall|p: PathId| #[trigger] m.contains_key(p) && validated_in(tr(c.paths.paths, p)) ==> validated(h, a, m[p])
    // RFC 9000 §8.2.4: it abandoned no validation at a time its clock has not reached
    &&& expired_by(c)
    // RFC 9000 §8.2.2: the responses it sent, and the challenges they are for
    &&& replies_told(h, a, c, m)
    // §8.2.1, §13.3: the challenges it sent
    &&& asks_told(h, a, c, m)
    // RFC 9000 §8.2.2: it owes no more answers than its acts have left open
    &&& crate::echo_from::echoes_by(h, a, c, m)
    // §10.2.1: it owes a close again only for a datagram that came since the last
    &&& crate::heard_again::owes_again(h, o, j, n, a, c)
    // §8.2.3: each challenge it waits on is one that its acts sent, and none of them opened the answer
    &&& crate::asked_from::asks_by(h, a, c, m)
    // §8.2.4: the last challenge in a path's history is the newest that went to its address
    &&& crate::asked_from::newest_held(h, a, c, m)
    // §9: the addresses it holds are where packets opened from
    &&& crate::opened_from::heard_from(h, a, c, m)
    // §9.5: each datagram it sent went to the address of the path the log has it on
    &&& crate::went::outs_went(h, a, c, m)
}

/// What a step that sends nothing asks of the acts it adds.
pub open spec fn acts_fed(h: Seq<Ev>, a: Seq<Act>, a2: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer, m2: Map<PathId, Addr>) -> bool {
    &&& a.is_prefix_of(a2) && unsent_from(a2, a.len() as int) && no_drop(a2)
    &&& rx_told(q2) && bare(frames_in(h, a2)) == plain_frames(rx_pkts(q2.h3s.conn))
    &&& forall|k: int| q.h3s.conn.rx_log.len() <= k < q2.h3s.conn.rx_log.len() ==> rx_at(h, a2, #[trigger] q2.h3s.conn.rx_log[k], m2)
}

/// `amp_told`'s clause of the validated paths, across a step that sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_valid_fed(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, a2: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer,
    m: Map<PathId, Addr>, m2: Map<PathId, Addr>, path: Option<PathId>, len: nat)
    requires
        amp_told(h, o, j, n, a, q, m),
        conn_fed(q.h3s.conn, q2.h3s.conn, path, len),
        q2.h3s.conn.rx_log.len() > q.h3s.conn.rx_log.len() ==> runs_may(q2.h3s.conn),
        acts_fed(h, a, a2, q, q2, m2),
        addrs_grew(m, m2),
        asks_told(h, a2, q2.h3s.conn, m2),
        q2.h3s.conn.rx_log.len() > q.h3s.conn.rx_log.len() ==> q2.h3s.conn.paths.paths.wf(),
        forall|r: PathId| #[trigger] q2.h3s.conn.paths.paths.ever(r) ==> q2.h3s.conn.paths.paths.has(r),
    ensures
        forall|p: PathId| #[trigger] m2.contains_key(p) && validated_in(tr(q2.h3s.conn.paths.paths, p)) ==> validated(h, a2, m2[p]),
{
    reveal(amp_told);
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    let (x, y) = (c.paths.paths, c2.paths.paths);
    assert forall|p: PathId| #[trigger] m2.contains_key(p) && validated_in(tr(y, p)) implies validated(h, a2, m2[p]) by {
        if validated_in(tr(x, p)) {
            assert(x.ever(p));
            assert(m.contains_key(p));
            assert(m[p] == m2[p]);
            assert(validated(h, a, m[p]));
            lemma_valid_more(h, a, a2, m[p]);
        } else {
            lemma_fed_valid(h, a, a2, c, c2, p, len, path, m2);
        }
    }
}

/// No path is forgotten by what a connection is fed: the one new path, if any, is held.
proof fn lemma_none_forgot(c: SpecConn, c2: SpecConn, path: Option<PathId>, len: nat)
    requires
        conn_fed(c, c2, path, len),
        forall|r: PathId| #[trigger] c.paths.paths.ever(r) ==> c.paths.paths.has(r),
    ensures
        forall|r: PathId| #[trigger] c2.paths.paths.ever(r) ==> c2.paths.paths.has(r),
{
    let (x, y) = (c.paths.paths, c2.paths.paths);
    reveal(conn_fed);
    assert forall|r: PathId| #[trigger] y.ever(r) implies y.has(r) by {
        if x.ever(r) {
            assert(x.has(r));
        } else {
            assert(path == Some(r));
            assert(quic::api_spec::path_by::path_held(x, y, r, c2.rx_log.len() > c.rx_log.len()));
        }
    }
}

/// The packets logged through a step that sends nothing (`lemma_fed_on`) came from their paths' addresses.
#[verifier::spinoff_prover]
proof fn lemma_rx_fed(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, a2: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer,
    m: Map<PathId, Addr>, m2: Map<PathId, Addr>, path: Option<PathId>, len: nat)
    requires
        amp_told(h, o, j, n, a, q, m),
        conn_fed(q.h3s.conn, q2.h3s.conn, path, len),
        acts_fed(h, a, a2, q, q2, m2),
        addrs_grew(m, m2),
    ensures
        forall|k: int| 0 <= k < q2.h3s.conn.rx_log.len() ==> rx_at(h, a2, #[trigger] q2.h3s.conn.rx_log[k], m2),
{
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    assert(c2.rx_log.len() >= c.rx_log.len() && c2.rx_log.take(c.rx_log.len() as int) == c.rx_log) by {
        reveal(conn_fed);
    }
    assert forall|k: int| 0 <= k < c2.rx_log.len() implies rx_at(h, a2, #[trigger] c2.rx_log[k], m2) by {
        if k < c.rx_log.len() {
            assert(c2.rx_log.take(c.rx_log.len() as int)[k] == c.rx_log[k]);
            assert(rx_at(h, a, c.rx_log[k], m)) by {
                reveal(amp_told);
            }
            lemma_more_acts(h, a, a2, m[c.rx_log[k].path]);
        }
    }
}

/// A step that sends nothing: `path`, if any, received `len` bytes, which came from its address.
#[verifier::spinoff_prover]
proof fn lemma_fed_on(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, n2: int, a: Seq<Act>, a2: Seq<Act>, q: SpecQuicServer,
    q2: SpecQuicServer, m: Map<PathId, Addr>, m2: Map<PathId, Addr>, path: Option<PathId>, len: nat)
    requires
        amp_told(h, o, j, n, a, q, m),
        o.submap_of(o2),
        0 <= n <= n2 <= h.len(),
        conn_fed(q.h3s.conn, q2.h3s.conn, path, len),
        q2.h3s.conn.rx_log.len() > q.h3s.conn.rx_log.len() ==> runs_may(q2.h3s.conn),
        q2.h3s.conn.rx_log.len() > q.h3s.conn.rx_log.len() ==> q2.h3s.conn.paths.paths.wf(),
        forall|i: PathId, d: [u8; 8]| q2.h3s.conn.rx_log.len() > q.h3s.conn.rx_log.len() && #[trigger] quic::api_spec::echoes::asked_out(q.h3s.conn, i, d)
            ==> q.h3s.conn.paths.paths.wf(),
        acts_fed(h, a, a2, q, q2, m2),
        crate::opened_from::fresh_from(h, a, a2, q.h3s.conn, q2.h3s.conn, path, m2),
        addrs_grew(m, m2),
        addrs_apart(m2),
        path matches Some(p) ==> m2.contains_key(p) && recv_by(h, o, j, n, m2[p]) + len <= recv_by(h, o2, j, n2, m2[p]),
        stash_path(q2) is None || stash_path(q2) == stash_path(q) || stash_path(q2) == path,
        path matches Some(p) ==> chals_came(h, a, a2, q.h3s.conn, q2.h3s.conn, p, m2[p]),
        path is Some && len > 0 && closed_by_us(h, a) is Some ==> crate::heard_again::came_again(h, o2, j, n2, a),
    ensures
        amp_told(h, o2, j, n2, a2, q2, m2),
{
    assert(replies_told(h, a2, q2.h3s.conn, m2) && asks_told(h, a2, q2.h3s.conn, m2)) by {
        reveal(amp_told);
        lemma_asks_fed(h, a, a2, q.h3s.conn, q2.h3s.conn, m, m2, path, len);
        lemma_replies_fed(h, a, a2, q.h3s.conn, q2.h3s.conn, m, m2, path, len);
    }
    assert(expired_by(q2.h3s.conn)) by {
        assert(expired_by(q.h3s.conn)) by {
            reveal(amp_told);
        }
        lemma_expired_fed(q.h3s.conn, q2.h3s.conn, path, len);
    }
    lemma_rx_fed(h, o, j, n, a, a2, q, q2, m, m2, path, len);
    reveal(amp_told);
    reveal(conn_fed);
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    let (x, y) = (c.paths.paths, c2.paths.paths);
    lemma_out_idle(h, a, a2);
    lemma_held_idle(h, a, a2, m, m2);
    assert(narrow_held(h, a2, c2, m2)) by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies tr_grew(tr(x, p), tr(y, p)) by {}
        lemma_narrow_idle(h, a, a2, c, c2, m, m2);
    }
    crate::echo_from::lemma_by_fed(h, a, a2, c, c2, path, len, m, m2);
    crate::heard_again::lemma_again_fed(h, o, o2, j, n, n2, a, a2, c, c2, path, len);
    crate::asked_from::lemma_asks_on(h, a, a2, c, c2, path, len, m, m2);
    assert(crate::asked_from::newest_held(h, a2, c2, m2)) by {
        assert forall|p: PathId| #[trigger] m2.contains_key(p) && !m.contains_key(p) implies tr(x, p).len() == 0 by {
            assert(!x.ever(p));
        }
        assert forall|p: PathId, i: int| tr(x, p).len() <= i < tr(y, p).len() implies !((#[trigger] tr(y, p)[i]) is Asked) by {
            assert(!of_send(tr(y, p)[i]));
        }
        assert forall|p: PathId| tr_grew(tr(x, p), #[trigger] tr(y, p)) by {}
        crate::asked_from::lemma_newest_on(h, a, a2, c, c2, m, m2);
    }
    crate::opened_from::lemma_from_fed(h, a, a2, c, c2, path, len, m, m2);
    crate::went::lemma_went_fed(h, a, a2, c, c2, m, m2);
    assert forall|p: PathId| m.contains_key(p) implies m2.contains_key(p) && #[trigger] m[p] == m2[p] by {}
    assert(forall|r: PathId| #[trigger] x.ever(r) ==> x.has(r)) by {
        reveal(amp_told);
    }
    lemma_none_forgot(c, c2, path, len);
    lemma_valid_fed(h, o, j, n, a, a2, q, q2, m, m2, path, len);
    assert forall|to: Addr| #[trigger] bytes_to(h, a2, to) == bytes_to(h, a, to) by {
        lemma_to_idle(h, a, a2, to);
    }
    assert forall|p: PathId| #[trigger] m2.contains_key(p) implies path_counts(h, o2, j, n2, a2, tr(y, p), m2[p]) by {
        assert(tr_grew(tr(x, p), tr(y, p)));
        assert(recv_sum(tr(y, p)) <= recv_sum(tr(x, p)) + if path == Some(p) { len } else { 0 });
        lemma_recv_more(h, o, o2, j, n, n2, m2[p]);
        lemma_sent_kept(tr(x, p), tr(y, p));
        if !m.contains_key(p) {
            assert(!x.ever(p));
            assert(recv_sum(tr(x, p)) == 0);
            assert(addr_free(m, m2[p])) by {
                assert forall|r: PathId| #[trigger] m.contains_key(r) implies m[r] != m2[p] by {
                    assert(m2.contains_key(r) && m2[r] == m[r]);
                }
            }
            assert(bytes_to(h, a, m2[p]) == 0);
        }
    }
    assert forall|p: PathId, i: int| 0 <= i < tr(y, p).len() implies ev_at(h, a2, c2.rx_log, p, #[trigger] tr(y, p)[i], m2) by {
        assert(tr_grew(tr(x, p), tr(y, p)));
        if i < tr(x, p).len() {
            assert(tr(y, p)[i] == tr(x, p)[i]);
            assert(ev_at(h, a, c.rx_log, p, tr(x, p)[i], m));
            if tr(x, p)[i] is Asked {
                lemma_more_acts(h, a, a2, m[p]);
            } else {
                lemma_backed_more(c.rx_log, c2.rx_log, p, tr(x, p)[i]);
            }
        } else {
            assert(!of_send(tr(y, p)[i]));
        }
    }
    assert forall|to: Addr| addr_free(m2, to) implies #[trigger] bytes_to(h, a2, to) == 0 by {
        assert(addr_free(m, to)) by {
            assert forall|r: PathId| #[trigger] m.contains_key(r) implies m[r] != to by {
                assert(m2.contains_key(r) && m2[r] == m[r]);
            }
        }
        assert(bytes_to(h, a, to) == 0);
    }
}

/// Acts that send nothing add no frame sent.
pub proof fn lemma_out_idle(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        unsent_from(b, a.len() as int),
    ensures
        frames_out(h, b) == frames_out(h, a),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(!(b[b.len() - 1] is Sent));
        assert(a.is_prefix_of(q)) by {
            assert(q.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert(unsent_from(q, a.len() as int)) by {
            assert forall|i: int| a.len() <= i < q.len() implies !((#[trigger] q[i]) is Sent) by {
                assert(b[i] == q[i]);
            }
        }
        lemma_out_idle(h, a, q);
        assert(frames_out(h, b) =~= frames_out(h, q));
    }
}

/// What sent nothing leaves the bytes sent as they were.
proof fn lemma_sent_kept(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        forall|i: int| t.len() <= i < u.len() ==> !of_send(#[trigger] u[i]),
    ensures
        sent_sum(t) == sent_sum(u),
    decreases u.len(),
{
    if t.len() == u.len() {
        assert(t =~= u);
    } else {
        assert(!of_send(u[u.len() - 1]));
        lemma_sent_kept(t, u.drop_last());
    }
}

/// Act `x`, after `a`, sends within RFC 9000 §8.1's limit, by what life `j` received, and answers only challenges not answered before.
pub open spec fn sent_lawful(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, x: Act) -> bool {
    x matches Act::Sent { at, .. } ==> echoes_ok(h, a, x) && crate::heard_again::again_let(h, o, j, a, x) && (validated(h, a, ev_peer(h[at])) || bytes_to(h, a, ev_peer(h[at])) + ev_data(h[at]).len() <= 3 * recv_by(
        h, o, j, at, ev_peer(h[at])))
}

/// A path that its history validated has its address validated by the acts.
pub proof fn lemma_path_valid(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, p: PathId)
    requires
        amp_told(h, o, j, n, a, q, m),
        m.contains_key(p),
        validated_in(tr(q.h3s.conn.paths.paths, p)),
    ensures
        validated(h, a, m[p]),
{
    reveal(amp_told);
}

/// An address validated stays so, while no path is forgotten.
proof fn lemma_valid_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr)
    requires
        a.is_prefix_of(b),
        no_drop(a),
        no_drop(b),
        validated(h, a, to),
    ensures
        validated(h, b, to),
{
    reveal(answered_in);
    lemma_since_all(h, a, to);
    lemma_since_all(h, b, to);
    if answered_in(h, a, to, false) {
        let (i, d) = choose|i: int, d: Seq<u8>| 0 <= i < a.len() && #[trigger] answered_by(a[i], d) && answer_counts(h, a.take(i), to, d, false);
        assert(b[i] == a[i]);
        assert(b.take(i) =~= a.take(i));
        assert(answered_by(b[i], d));
        assert(answered_in(h, b, to, false));
    } else {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        assert(b[i] == a[i]);
    }
}

/// A response the acts opened past `a` is in an act past `a`.
proof fn lemma_new_answer(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, v: int, d: Seq<u8>) -> (i: int)
    requires
        a.is_prefix_of(b),
        frames_in(h, a).len() <= v < frames_in(h, b).len(),
        frames_in(h, b)[v].f == SpecFrame::PathResponse(d),
    ensures
        a.len() <= i < b.len(),
        answered_by(b[i], d),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
        0
    } else {
        let q = b.drop_last();
        assert(a.is_prefix_of(q)) by {
            assert(q.take(a.len() as int) =~= b.take(a.len() as int));
        }
        if v < frames_in(h, q).len() {
            assert(frames_in(h, b)[v] == frames_in(h, q)[v]);
            let i = lemma_new_answer(h, a, q, v, d);
            assert(b[i] == q[i]);
            i
        } else {
            let u = v - frames_in(h, q).len();
            let x = b.last();
            assert(x is Opened);
            let fs = x->Opened_p.frames;
            assert(frames_in(h, b)[v] == frs(x->Opened_p.kind, x->Opened_p.pn, time_of(h, b), ev_peer(h[x->Opened_at]), fs)[u]);
            assert(fs[u] == SpecFrame::PathResponse(d));
            b.len() - 1
        }
    }
}

/// Events that validate nothing leave a history as validated as it was.
proof fn lemma_unvalidating(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        forall|i: int| t.len() <= i < u.len() ==> !(#[trigger] u[i] is Validated || u[i] is Answered),
        validated_in(u),
    ensures
        validated_in(t),
    decreases u.len(),
{
    if t.len() == u.len() {
        assert(t =~= u);
    } else {
        assert(!(u[u.len() - 1] is Validated || u[u.len() - 1] is Answered));
        lemma_unvalidating(t, u.drop_last());
    }
}

/// The first event of `t` from `k` on that validates.
proof fn lemma_first_valid(t: Seq<AmpEv>, k: int) -> (i: int)
    requires
        0 <= k <= t.len(),
        validated_in(t),
        !validated_in(t.take(k)),
    ensures
        k <= i < t.len(),
        t[i] is Validated || t[i] is Answered,
        !validated_in(t.take(i)),
    decreases t.len() - k,
{
    if k == t.len() {
        assert(t.take(k) =~= t);
        0
    } else {
        assert(t.take(k + 1).drop_last() =~= t.take(k));
        assert(t.take(k + 1).last() == t[k]);
        if validated_in(t.take(k + 1)) {
            k
        } else {
            lemma_first_valid(t, k + 1)
        }
    }
}

/// A frame of a packet after the first `k` comes after their frames.
proof fn lemma_frame_past(ps: Seq<SpecPlain>, k: int, j: int, i: int) -> (v: int)
    requires
        0 <= k <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        plain_frames(ps.take(k)).len() <= v < plain_frames(ps).len(),
        plain_frames(ps)[v] == ps[j].frames[i],
    decreases ps.len(),
{
    let d = ps.drop_last();
    if j == ps.len() - 1 {
        lemma_frames_grow(d, k);
        assert(d.take(k) =~= ps.take(k));
        plain_frames(d).len() + i
    } else {
        assert(d.take(k) =~= ps.take(k));
        lemma_frame_past(d, k, j, i)
    }
}

proof fn lemma_frames_grow(ps: Seq<SpecPlain>, k: int)
    requires
        0 <= k <= ps.len(),
    ensures
        plain_frames(ps.take(k)).len() <= plain_frames(ps).len(),
    decreases ps.len(),
{
    if k == ps.len() {
        assert(ps.take(k) =~= ps);
    } else {
        assert(ps.drop_last().take(k) =~= ps.take(k));
        lemma_frames_grow(ps.drop_last(), k);
    }
}

/// A step that sends nothing: a path that it validated has its address validated by the packets it opened.
#[verifier::spinoff_prover]
proof fn lemma_fed_valid(h: Seq<Ev>, a: Seq<Act>, a2: Seq<Act>, c: SpecConn, c2: SpecConn, p: PathId, len: nat, path: Option<PathId>, m2: Map<PathId, Addr>)
    requires
        conn_fed(c, c2, path, len),
        a.is_prefix_of(a2) && unsent_from(a2, a.len() as int) && no_drop(a2),
        bare(frames_in(h, a)) == plain_frames(rx_pkts(c)),
        bare(frames_in(h, a2)) == plain_frames(rx_pkts(c2)),
        forall|k: int| c.rx_log.len() <= k < c2.rx_log.len() ==> rx_at(h, a2, #[trigger] c2.rx_log[k], m2),
        c2.rx_log.len() > c.rx_log.len() ==> runs_may(c2),
        validated_in(tr(c2.paths.paths, p)),
        !validated_in(tr(c.paths.paths, p)),
        m2.contains_key(p),
        crate::asks::asks_told(h, a2, c2, m2),
        c2.rx_log.len() > c.rx_log.len() ==> c2.paths.paths.wf(),
        forall|r: PathId| #[trigger] c2.paths.paths.ever(r) ==> c2.paths.paths.has(r),
    ensures
        validated(h, a2, m2[p]),
{
    reveal(conn_fed);
    let (t, u) = (tr(c.paths.paths, p), tr(c2.paths.paths, p));
    assert(tr_grew(t, u));
    assert(u.take(t.len() as int) =~= t);
    let i = lemma_first_valid(u, t.len() as int);
    let l = c2.rx_log.skip(c.rx_log.len() as int);
    assert(backed(l, p, u[i]));
    assert(l.len() > 0) by {
        if u[i] is Validated {
            let k = choose|k: int| 0 <= k < l.len() && #[trigger] hs_on(l[k], p);
        } else {
            let k = choose|k: int| 0 <= k < l.len() && #[trigger] answers(l[k], u[i]->Answered_0@);
        }
    }
    assert(quic::api_spec::path_run::run_may(u));
    lemma_since_all(h, a2, m2[p]);
    if u[i] is Validated {
        let k = choose|k: int| 0 <= k < l.len() && #[trigger] hs_on(l[k], p);
        assert(l[k] == c2.rx_log[c.rx_log.len() + k]);
        assert(rx_at(h, a2, c2.rx_log[c.rx_log.len() + k], m2));
        let z = choose|z: int| 0 <= z < a2.len() && is_hs_from(h, #[trigger] a2[z], m2[p]);
        assert(a2[z] is Opened);
    } else {
        let d = u[i]->Answered_0;
        let k = choose|k: int| 0 <= k < l.len() && #[trigger] answers(l[k], d@);
        let (ps, ps2) = (rx_pkts(c), rx_pkts(c2));
        let w = c.rx_log.len() + k;
        assert(l[k] == c2.rx_log[w]);
        assert(ps2[w] == c2.rx_log[w].p);
        assert(ps2.take(ps.len() as int) =~= ps) by {
            assert forall|z: int| 0 <= z < ps.len() implies #[trigger] ps2[z] == ps[z] by {
                assert(c2.rx_log.take(c.rx_log.len() as int)[z] == c.rx_log[z]);
            }
        }
        let f = choose|f: int| 0 <= f < ps2[w].frames.len() && ps2[w].frames[f] == SpecFrame::PathResponse(d@);
        let v = lemma_frame_past(ps2, ps.len() as int, w, f);
        assert(bare(frames_in(h, a2))[v] == SpecFrame::PathResponse(d@));
        assert(bare(frames_in(h, a)).len() == frames_in(h, a).len());
        assert(frames_in(h, a2)[v].f == SpecFrame::PathResponse(d@));
        let z = lemma_new_answer(h, a, a2, v, d@);
        let b = a2.take(z);
        assert(b.is_prefix_of(a2));
        assert forall|y: int| b.len() <= y < a2.len() implies !((#[trigger] a2[y]) is Sent) by {}
        lemma_asks_idle(h, b, a2, m2[p]);
        let e = u.take(i);
        assert(tr_grew(t, e)) by {
            assert(e.take(t.len() as int) =~= t);
        }
        assert(tr_grew(e, u));
        assert forall|y: int| t.len() <= y < u.len() implies !(#[trigger] u[y] is Asked) by {
            assert(!of_send(u[y]));
        }
        assert forall|y: int| t.len() <= y < e.len() implies !(#[trigger] e[y] is Asked) by {
            assert(e[y] == u[y]);
        }
        lemma_asked_same(t, u);
        lemma_asked_same(t, e);
        let g = lemma_first_answer(u, i);
        let s = asks_sent_to(h, b, m2[p]);
        assert(asks_data(h, a2, m2[p]) == asked_data(u)) by {
            reveal(crate::asks::asks_told);
        }
        assert(asks_data(h, b, m2[p]) == asked_data(e));
        assert(asks_data(h, b, m2[p])[g] == d@);
        assert(s[g].0 == d@);
        assert(counted_at(h, b, m2[p], d@, false));
        // the path took it alone: no other address counts it
        let ps2 = c2.paths.paths;
        assert(u[i] is Answered && !quic::path::sent_elsewhere(ps2, p, d));
        assert(no_drop(b)) by {
            assert forall|y: int| 0 <= y < b.len() implies !((#[trigger] b[y]) is Dropped) by {
                assert(b[y] == a2[y]);
            }
        }
        assert(crate::counted::claims_told(h, b, ps2, m2)) by {
            crate::counted::lemma_held_claims(h, a2, c2, m2);
            assert forall|x: Addr, e2: [u8; 8]| #[trigger] counted_at(h, b, x, e2@, false) implies exists|r: PathId| #[trigger] m2.contains_key(r) && m2[r] == x
                && ps2.has(r) && quic::path::recent(ps2.path(r), e2) by {
                lemma_asks_idle(h, b, a2, x);
                assert(counted_at(h, a2, x, e2@, false));
            }
            assert forall|r: PathId, e2: [u8; 8]| m2.contains_key(r) && ps2.has(r) && #[trigger] quic::path::recent(ps2.path(r), e2) implies counted_at(h, b, m2[r], e2@, false) by {
                lemma_asks_idle(h, b, a2, m2[r]);
                assert(counted_at(h, a2, m2[r], e2@, false));
            }
        }
        crate::counted::lemma_sole_counts(h, b, ps2, m2, p, d);
        assert(answer_counts(h, b, m2[p], d@, false));
        reveal(answered_in);
        assert(answered_in(h, a2, m2[p], false));
    }
}

/// One datagram sent.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_on(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer, m: Map<PathId, Addr>, now: u64,
    p: PathId, at: int, gens: Seq<nat>)
    requires
        amp_told(h, o, j, n, a, q, m),
        transmit_step(q, now, q2, Some(p), ev_data(h[at])),
        0 <= n <= at < h.len(),
        m.contains_key(p),
        ev_peer(h[at]) == m[p],
    ensures
        ({
            let x = Act::Sent { at, ps: q2.h3s.conn.v_out_log().last().packets, gens };
            amp_told(h, o, j, n, a.push(x), q2, m) && sent_lawful(h, o, j, a, x) && asks_let(h, a, x, q2.h3s.conn.paths.paths.chals(p))
        }),
{
    let d = ev_data(h[at]);
    let (c1, dg) = lemma_feds_transmit(q, now, q2, Some(p), d);
    let dg = dg->0;
    lemma_transmit_rx(q, now, q2, Some(p), d);
    lemma_told_steps(q, d, p, now, arbitrary(), q2, Seq::empty(), arbitrary(), arbitrary(), d);
    let q1 = SpecQuicServer { h3s: SpecH3Server { conn: c1, ..q.h3s }, ..q };
    assert(no_drop(a)) by {
        reveal(amp_told);
    }
    assert(a.is_prefix_of(a));
    lemma_quiet_on(h, o, o, j, n, n, a, a, q, q1, m);
    let c2 = q2.h3s.conn;
    let x = Act::Sent { at, ps: c2.v_out_log().last().packets, gens };
    let (t, u) = (tr(c1.paths.paths, p), tr(c2.paths.paths, p));
    let b = a.push(x);
    assert(b.drop_last() =~= a);
    lemma_poll_counts(c1, c2, dg, c2.now);
    assert(tr_grew(t, u)) by {
        reveal(paths_sent);
    }
    if validated_in(t) {
        lemma_path_valid(h, o, j, n, a, q1, m, p);
    } else {
        lemma_recv_more(h, o, o, j, n, at, m[p]);
        assert(path_counts(h, o, j, n, a, t, m[p])) by {
            reveal(amp_told);
        }
    }
    lemma_polled_on(h, o, j, n, a, q1, q2, m, now, p, at, gens, dg);
}

/// ... what it leaves.
#[verifier::spinoff_prover]
proof fn lemma_polled_on(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer, m: Map<PathId, Addr>,
    now: u64, p: PathId, at: int, gens: Seq<nat>, dg: SpecOutDatagram)
    requires
        amp_told(h, o, j, n, a, q, m),
        conn_polled(q.h3s.conn, q2.h3s.conn, Some(dg), q2.h3s.conn.now),
        trs_lawful(q2.h3s.conn),
        rx_told(q2),
        q2.stash == q.stash,
        dg.path == p,
        dg == q2.h3s.conn.v_out_log().last(),
        ev_data(h[at]).len() == out_datagram_len(dg),
        m.contains_key(p),
        ev_peer(h[at]) == m[p],
        n <= at,
    ensures
        amp_told(h, o, j, n, a.push(Act::Sent { at, ps: dg.packets, gens }), q2, m),
        crate::heard_again::again_let(h, o, j, a, Act::Sent { at, ps: dg.packets, gens }),
        echoes_ok(h, a, Act::Sent { at, ps: dg.packets, gens }),
        asks_let(h, a, Act::Sent { at, ps: dg.packets, gens }, q2.h3s.conn.paths.paths.chals(p)),
{
    let x = Act::Sent { at, ps: dg.packets, gens };
    let b = a.push(x);
    assert(replies_told(h, b, q2.h3s.conn, m) && echoes_ok(h, a, x) && asks_told(h, b, q2.h3s.conn, m) && asks_let(h, a, x, q2.h3s.conn.paths.paths.chals(p))) by {
        reveal(amp_told);
        lemma_asks_sent(h, a, q.h3s.conn, q2.h3s.conn, m, dg, at, gens);
        lemma_replies_sent(h, a, q.h3s.conn, q2.h3s.conn, m, dg, at, gens);
    }
    assert(b.drop_last() =~= a);
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    let (y, z) = (c.paths.paths, c2.paths.paths);
    lemma_poll_counts(c, c2, dg, c2.now);
    assert(crate::echo_from::echoes_by(h, b, c2, m)) by {
        reveal(amp_told);
        crate::echo_from::lemma_by_sent(h, a, x, c, c2, dg, m);
    }
    assert(crate::heard_again::owes_again(h, o, j, n, b, c2) && crate::heard_again::again_let(h, o, j, a, x)) by {
        reveal(amp_told);
        crate::heard_again::lemma_again_sent(h, o, j, n, a, c, c2, dg, c2.now, at, gens);
    }
    assert(crate::asked_from::asks_by(h, b, c2, m)) by {
        reveal(amp_told);
        crate::asked_from::lemma_asks_sent(h, a, x, c, c2, dg, m);
    }
    assert(crate::asked_from::newest_held(h, b, c2, m)) by {
        reveal(amp_told);
        crate::asked_from::lemma_newest_sent(h, a, x, c, c2, m, dg, c2.now);
    }
    assert(crate::opened_from::heard_from(h, b, c2, m)) by {
        reveal(amp_told);
        crate::opened_from::lemma_from_sent(h, a, x, c, c2, m);
    }
    assert(crate::went::outs_went(h, b, c2, m)) by {
        reveal(amp_told);
        crate::went::lemma_went_sent(h, a, x, c, c2, dg, m);
    }
    assert(sent_held(h, b, m)) by {
        reveal(amp_told);
        lemma_held_push(h, a, x, m, p);
    }
    assert forall|r: PathId| #[trigger] m.contains_key(r) && validated_in(tr(z, r)) implies validated(h, b, m[r]) by {
        assert(tr_grew(tr(y, r), tr(z, r)) && forall|i: int| tr(y, r).len() <= i < tr(z, r).len() ==> !(#[trigger] tr(z, r)[i] is Validated || tr(z, r)[i] is Answered)) by {
            reveal(paths_sent);
            if r == p {
                assert forall|i: int| tr(y, r).len() <= i < tr(z, r).len() implies !(#[trigger] tr(z, r)[i] is Validated || tr(z, r)[i] is Answered) by {
                    if i < tr(z, r).len() - 1 {
                        let k = i - tr(y, r).len();
                        assert(quic::api_spec::path_heard::frame_out(tr(z, r)[tr(y, r).len() + k], quic::api_spec::path_heard::path_frames(dg)[k], c2.now, out_datagram_len(dg)));
                    }
                }
            } else {
                assert(tr(z, r) == tr(y, r));
            }
        }
        lemma_unvalidating(tr(y, r), tr(z, r));
        assert(validated(h, a, m[r])) by {
            reveal(amp_told);
        }
        assert(no_drop(a) && no_drop(b)) by {
            reveal(amp_told);
        }
        assert(a.is_prefix_of(b)) by {
            assert(b.take(a.len() as int) =~= a);
        }
        lemma_valid_more(h, a, b, m[r]);
    }
    assert(expired_by(c2)) by {
        assert(expired_by(c)) by {
            reveal(amp_told);
        }
        lemma_expired_sent(c, c2, dg);
    }
    assert(narrow_held(h, b, c2, m)) by {
        reveal(amp_told);
        lemma_narrow_sent(h, a, x, c, c2, m, dg, c2.now);
    }
    reveal(amp_told);
    reveal(paths_sent);
    assert(c2.rs is Some) by {
        reveal(trs_lawful);
    }
    assert(frames_in(h, b) =~= frames_in(h, a));
    assert(no_drop(b));
    assert forall|r: PathId| #[trigger] m.contains_key(r) implies path_counts(h, o, j, n, b, tr(z, r), m[r]) by {
        assert(path_counts(h, o, j, n, a, tr(y, r), m[r]));
        if r != p {
            assert(tr(z, r) == tr(y, r));
            assert(m[r] != m[p]);
        }
    }
    assert(a.is_prefix_of(b)) by {
        assert(b.take(a.len() as int) =~= a);
    }
    assert forall|k: int| 0 <= k < c2.rx_log.len() implies rx_at(h, b, #[trigger] c2.rx_log[k], m) by {
        assert(rx_at(h, a, c.rx_log[k], m));
        lemma_more_acts(h, a, b, m[c.rx_log[k].path]);
    }
    assert forall|r: PathId, i: int| 0 <= i < tr(z, r).len() implies ev_at(h, b, c2.rx_log, r, #[trigger] tr(z, r)[i], m) by {
        if r != p || i < tr(y, r).len() {
            assert(tr(z, r)[i] == tr(y, r)[i]);
            assert(ev_at(h, a, c.rx_log, r, tr(y, r)[i], m));
            if tr(y, r)[i] is Asked {
                lemma_more_acts(h, a, b, m[r]);
            }
        } else if tr(z, r)[i] is Asked {
            lemma_poll_asked(c, c2, dg, c2.now, i);
            lemma_asked_now(h, a, x, tr(z, r)[i]->Asked_data@);
            if tr(z, r)[i]->Asked_padded {
                lemma_full_now(h, a, x, tr(z, r)[i]->Asked_data@);
            }
            // the event says whether the datagram was padded (`path_heard::frame_out`)
            let k = i - tr(y, r).len();
            assert(tr(z, r).last() is Sent);
            assert(quic::api_spec::path_heard::frame_out(tr(z, r)[tr(y, r).len() + k], quic::api_spec::path_heard::path_frames(dg)[k], c2.now, out_datagram_len(dg)));
            assert(tr(z, r)[i]->Asked_padded ==> out_datagram_len(dg) == 1200);
        } else if i < tr(z, r).len() - 1 {
            let k = i - tr(y, r).len();
            assert(quic::api_spec::path_heard::frame_out(tr(z, r)[tr(y, r).len() + k], quic::api_spec::path_heard::path_frames(dg)[k], c2.now, out_datagram_len(dg)));
        }
    }
    assert forall|to: Addr| addr_free(m, to) implies #[trigger] bytes_to(h, b, to) == 0 by {
        assert(bytes_to(h, a, to) == 0);
    }
}

/// ... and in a datagram of its size.
proof fn lemma_full_now(h: Seq<Ev>, a: Seq<Act>, x: Act, d: Seq<u8>)
    requires
        x is Sent,
        x->Sent_ps.len() == 1,
        x->Sent_ps[0].frames.contains(SpecFrame::PathChallenge(d)),
        ev_data(h[x->Sent_at]).len() >= 1200,
    ensures
        full_to(h, a.push(x), d, ev_peer(h[x->Sent_at])),
{
    reveal(full_to);
    let b = a.push(x);
    assert(b[a.len() as int] == x);
    assert(x->Sent_ps[0] == x->Sent_ps.last());
    assert(asks_at(h, b, a.len() as int, d, ev_peer(h[x->Sent_at])));
}

/// The PATH_CHALLENGE of a datagram of one packet went to its address.
proof fn lemma_asked_now(h: Seq<Ev>, a: Seq<Act>, x: Act, d: Seq<u8>)
    requires
        x is Sent,
        x->Sent_ps.len() == 1,
        x->Sent_ps[0].frames.contains(SpecFrame::PathChallenge(d)),
    ensures
        asked_to(h, a.push(x), d, ev_peer(h[x->Sent_at])),
        ev_data(h[x->Sent_at]).len() >= 1200 ==> asked_full(h, a.push(x), d, ev_peer(h[x->Sent_at])),
{
    let (at, ps) = (x->Sent_at, x->Sent_ps);
    let p = ps[0];
    let i = choose|i: int| 0 <= i < p.frames.len() && p.frames[i] == SpecFrame::PathChallenge(d);
    let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
    assert(ps.last() == p);
    let f = frs(p.kind, p.pn, now, to, p.frames);
    assert(frames_of(now, to, ps.drop_last()) =~= Seq::empty());
    assert(frames_of(now, to, ps) =~= f);
    let b = a.push(x);
    assert(b.drop_last() =~= a);
    let k = frames_out(h, a).len() + i;
    assert(frames_out(h, b)[k] == f[i]);
    if ev_data(h[at]).len() >= 1200 {
        let g = frs(p.kind, p.pn, 0, to, p.frames);
        assert(frames_of(0, to, ps.drop_last()) =~= Seq::empty());
        assert(frames_of(0, to, ps) =~= g);
        assert(g[i].f == SpecFrame::PathChallenge(d));
        assert(asks_in(h, b[a.len() as int], d, to));
    }
}

/// A step with no datagram and no new acts but such as received and sent nothing.
proof fn lemma_quiet_on(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, n2: int, a: Seq<Act>, a2: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer,
    m: Map<PathId, Addr>)
    requires
        amp_told(h, o, j, n, a, q, m),
        o.submap_of(o2),
        0 <= n <= n2 <= h.len(),
        conn_fed(q.h3s.conn, q2.h3s.conn, None, 0),
        rx_same(q, q2),
        acts_idle(a, a2),
        unsent_from(a2, a.len() as int),
        no_drop(a2),
    ensures
        amp_told(h, o2, j, n2, a2, q2, m),
{
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    assert(c2.rx_log =~= c.rx_log) by {
        reveal(conn_fed);
        assert(c2.rx_log.len() == c.rx_log.len()) by {
            if c2.rx_log.len() > c.rx_log.len() {
                assert(None == Some(c2.rx_log[c.rx_log.len() as int].path));
            }
        }
        assert(c2.rx_log.take(c.rx_log.len() as int) =~= c2.rx_log);
    }
    lemma_in_idle(h, a, a2);
    crate::opened_from::lemma_fresh_idle(h, a, a2, c, c2, None, m);
    assert(acts_fed(h, a, a2, q, q2, m)) by {
        reveal(amp_told);
    }
    assert(addrs_apart(m)) by {
        reveal(amp_told);
    }
    lemma_fed_on(h, o, o2, j, n, n2, a, a2, q, q2, m, m, None, 0);
}

proof fn lemma_in_idle(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        acts_idle(a, b),
    ensures
        frames_in(h, a) == frames_in(h, b),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(!is_rx(b[b.len() - 1]));
        assert(a.is_prefix_of(q)) by {
            assert(q.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert forall|i: int| a.len() <= i < q.len() implies !is_rx(#[trigger] q[i]) by {
            assert(b[i] == q[i]);
        }
        lemma_in_idle(h, a, q);
        assert(frames_in(h, b) =~= frames_in(h, q));
    }
}

// =====================================================================================================================
// The packets of a step, as acts
// =====================================================================================================================

/// Packet `k` of a log that went on from `a` is of an entry after `a`.
pub proof fn lemma_got_new(a: Seq<TlsCall>, b: Seq<TlsCall>, k: int) -> (e: int)
    requires
        a.is_prefix_of(b),
        got_pkts(a).len() <= k < got_pkts(b).len(),
    ensures
        a.len() <= e < b.len(),
        b[e] matches TlsCall::Got { p, .. } && p == got_pkts(b)[k],
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
        0
    } else {
        let q = b.drop_last();
        if k == got_pkts(b).len() - 1 && b.last() is Got {
            b.len() - 1
        } else {
            assert(a.is_prefix_of(q)) by {
                assert(q.take(a.len() as int) =~= b.take(a.len() as int));
            }
            let e = lemma_got_new(a, q, k);
            assert(q[e] == b[e]);
            e
        }
    }
}

/// A packet taken is an act of the datagram `h[at]`.
pub proof fn lemma_got_act(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, e: int) -> (i: int)
    requires
        0 <= n <= e < k <= log.len(),
        log[e] is Got,
    ensures
        0 <= i < log_acts(log, n, k, at, r, m).len(),
        log_acts(log, n, k, at, r, m)[i] matches Act::Opened { at: x, p, .. } && x == at && p == log[e]->Got_p,
    decreases k,
{
    let xs = log_acts(log, n, k - 1, at, r, m);
    if e == k - 1 {
        xs.len() as int
    } else {
        lemma_got_act(log, n, k - 1, at, r, m, e)
    }
}

/// What a log's entries are as acts: nothing sent, no path dropped.
pub proof fn lemma_log_kinds(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= k <= log.len(),
    ensures
        unsent_from(log_acts(log, n, k, at, r, m), 0),
        no_drop(log_acts(log, n, k, at, r, m)),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_kinds(log, n, k - 1, at, r, m);
    }
}

/// The new packets of a step on the datagram `h[at]`, from the address of `path`; or there are none.
#[verifier::spinoff_prover]
proof fn lemma_heard_acts_fed(h: Seq<Ev>, chains: Seq<tls::config::SpecCertChain>, l: Life, l2: Life, q: SpecQuicServer, q2: SpecQuicServer, log: Seq<TlsCall>,
    m2: Map<PathId, Addr>, path: Option<PathId>, len: nat, at: int, r: int, k0: nat)
    requires
        rx_pkts(q.h3s.conn) == got_pkts(log),
        rx_told(q2),
        log.is_prefix_of(q2.log),
        conn_fed(q.h3s.conn, q2.h3s.conn, path, len),
        l2.acts == l.acts + log_acts(q2.log, log.len() as int, q2.log.len() as int, at, r, k0),
        no_drop(l.acts),
        told_by(h, chains, l2, q2.log),
        ({
            ||| path matches Some(p) && m2.contains_key(p) && m2[p] == ev_peer(h[at])
            ||| q2.h3s.conn.rx_log.len() == q.h3s.conn.rx_log.len()
        }),
    ensures
        acts_fed(h, l.acts, l2.acts, q, q2, m2),
        crate::opened_from::fresh_from(h, l.acts, l2.acts, q.h3s.conn, q2.h3s.conn, path, m2),
{
    crate::opened_from::lemma_fresh_heard(h, l.acts, l2.acts, q, q2, log, m2, path, len, at, r, k0);
    let xs = log_acts(q2.log, log.len() as int, q2.log.len() as int, at, r, k0);
    let (a, b) = (l.acts, l2.acts);
    lemma_log_kinds(q2.log, log.len() as int, q2.log.len() as int, at, r, k0);
    assert(a.is_prefix_of(b)) by {
        assert(b.take(a.len() as int) =~= a);
    }
    assert(unsent_from(b, a.len() as int)) by {
        assert forall|i: int| a.len() <= i < b.len() implies !((#[trigger] b[i]) is Sent) by {
            assert(b[i] == xs[i - a.len()]);
        }
    }
    assert(no_drop(b)) by {
        assert forall|i: int| 0 <= i < b.len() implies !((#[trigger] b[i]) is Dropped) by {
            if i < a.len() {
                assert(b[i] == a[i]);
            } else {
                assert(b[i] == xs[i - a.len()]);
            }
        }
    }
    lemma_in_log(h, chains, l2, q2.log);
    let (x, y) = (q.h3s.conn.rx_log, q2.h3s.conn.rx_log);
    assert(x.len() == rx_pkts(q.h3s.conn).len() && y.len() == rx_pkts(q2.h3s.conn).len());
    assert forall|k: int| x.len() <= k < y.len() implies rx_at(h, b, #[trigger] y[k], m2) by {
        reveal(conn_fed);
        assert(path == Some(y[k].path));
        assert(rx_pkts(q2.h3s.conn)[k] == y[k].p);
        let e = lemma_got_new(log, q2.log, k);
        let i = lemma_got_act(q2.log, log.len() as int, q2.log.len() as int, at, r, k0, e);
        assert(b[a.len() + i] == xs[i]);
        assert(is_under(h, b[a.len() + i], y[k].p.dcid, m2[y[k].path]));
        if y[k].p.kind is Handshake {
            assert(is_hs_from(h, b[a.len() + i], m2[y[k].path]));
        }
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// Slot `c` of `s`, whose life is `w`'s.
pub open spec fn slot_amp(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId) -> bool {
    amp_told(h, w.owner, w.who[c], s.hist.len() as int, w.ls[w.who[c]].acts, s.slots[c].q, s.slots[c].addrs)
}

#[verifier::opaque]
pub open spec fn amps_told(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> slot_amp(h, s, w, c)
}

/// `w` is `v`, but for what its lives wrote and drew.
pub open spec fn acts_as(w: World, v: World) -> bool {
    &&& w.who == v.who && w.owner == v.owner && w.ls.len() == v.ls.len()
    &&& forall|j: int| 0 <= j < w.ls.len() ==> (#[trigger] w.ls[j]).acts == v.ls[j].acts
}

/// What one unit's arms start from: `w2` is `w` and what the unit did, before what HTTP/3 read and answered.
#[verifier::opaque]
pub open spec fn unit_at(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    &&& world_ok(old, w)
    &&& heard_ok(old, w)
    &&& unit_ok(old, u, new)
    &&& sends_told(old, w) && sends_told(new, w2)
    &&& new.hist.is_prefix_of(h)
    &&& new.cfg == cfg
    &&& grows(w.ls, w2.ls)
    &&& acts_as(w2, moved_next(old, u, new, w))
    &&& amps_told(h, old, w)
    &&& crate::slot_paths::slots_on_paths(old)
}

/// From `w` to `w2` on every slot but `e`'s nothing moved, but clock reads.
pub open spec fn rest_kept(old: SpecServer, new: SpecServer, w: World, w2: World, e: Option<ConnId>) -> bool {
    &&& w.owner.submap_of(w2.owner)
    &&& old.hist.len() <= new.hist.len()
    &&& forall|c: ConnId| #[trigger] w2.who.contains_key(c) && e != Some(c) ==> {
        &&& w.who.contains_key(c) && w2.who[c] == w.who[c]
        &&& slot_still(old, new, c)
        &&& acts_idle(w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts)
        &&& unsent_from(w2.ls[w.who[c]].acts, w.ls[w.who[c]].acts.len() as int)
        &&& no_drop(w.ls[w.who[c]].acts) ==> no_drop(w2.ls[w.who[c]].acts)
    }
}

/// Slot `c` took no datagram and sent none.
pub open spec fn slot_still(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    &&& conn_fed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, None, 0)
    &&& rx_same(old.slots[c].q, new.slots[c].q)
    &&& new.slots[c].addrs == old.slots[c].addrs
}

pub proof fn lemma_same_still(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        new.slots[c] == old.slots[c],
    ensures
        slot_still(old, new, c),
{
    lemma_fed_kept(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, None, 0);
}

proof fn lemma_rest(h: Seq<Ev>, old: SpecServer, new: SpecServer, w: World, w2: World, e: Option<ConnId>)
    requires
        amps_told(h, old, w),
        rest_kept(old, new, w, w2, e),
        new.hist.len() <= h.len(),
        e matches Some(c) ==> w2.who.contains_key(c) ==> slot_amp(h, new, w2, c),
    ensures
        amps_told(h, new, w2),
{
    reveal(amps_told);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies slot_amp(h, new, w2, c) by {
        if e != Some(c) {
            let j = w.who[c];
            assert(slot_amp(h, old, w, c));
            assert(no_drop(w.ls[j].acts)) by {
                reveal(amp_told);
            }
            lemma_quiet_on(h, w.owner, w2.owner, j, old.hist.len() as int, new.hist.len() as int, w.ls[j].acts, w2.ls[j].acts, old.slots[c].q,
                new.slots[c].q, old.slots[c].addrs);
        }
    }
}

/// The lives of `w2` after `touched` on slot `c`.
pub proof fn lemma_touched_rest(old: SpecServer, new: SpecServer, w: World, w2: World, c: ConnId, xs: Seq<Act>)
    requires
        world_ok(old, w),
        w.who.contains_key(c),
        acts_as(w2, touched(old, new, w, c, xs)),
        old.hist.len() <= new.hist.len(),
        units_frame(old, new, Some(c)),
    ensures
        rest_kept(old, new, w, w2, Some(c)),
        w2.who == w.who,
        w2.ls[w.who[c]].acts == w.ls[w.who[c]].acts + xs,
        forall|i: int| old.hist.len() <= i < new.hist.len() ==> #[trigger] w2.owner.contains_key(i) && w2.owner[i] == w.who[c],
{
    assert forall|e: ConnId| #[trigger] w2.who.contains_key(e) && Some(c) != Some(e) implies {
        &&& w.who.contains_key(e) && w2.who[e] == w.who[e]
        &&& slot_still(old, new, e)
        &&& acts_idle(w.ls[w.who[e]].acts, w2.ls[w.who[e]].acts)
        &&& unsent_from(w2.ls[w.who[e]].acts, w.ls[w.who[e]].acts.len() as int)
    } by {
        assert(old.slots.dom().contains(e));
        assert(old.slots.contains_key(e));
        lemma_same_still(old, new, e);
        let a = w.ls[w.who[e]].acts;
        assert(a.take(a.len() as int) =~= a);
    }
    assert(w.owner.submap_of(w2.owner));
    assert forall|i: int| old.hist.len() <= i < new.hist.len() implies #[trigger] w2.owner.contains_key(i) && w2.owner[i] == w.who[c] by {
        assert(vstd::set_lib::set_int_range(old.hist.len() as int, new.hist.len() as int).contains(i));
        assert(!w.owner.contains_key(i));
    }
}

// ---- A transmit.

pub proof fn lemma_no_poll(q: SpecQuicServer, now: u64, q2: SpecQuicServer)
    requires
        transmit_step(q, now, q2, None, Seq::empty()),
        q.h3s.conn.rs is Some,
    ensures
        conn_fed(q.h3s.conn, q2.h3s.conn, None, 0),
        rx_same(q, q2),
{
    lemma_transmit_rx(q, now, q2, None, Seq::empty());
    let (m, dg) = lemma_feds_transmit(q, now, q2, None, Seq::empty());
    let (x, y) = (m, q2.h3s.conn);
    assert(trs_lawful(q.h3s.conn)) by {
        reveal(transmit_step);
        reveal(quictls::api_spec::qs_step::both_kept);
    }
    lemma_fed_some(q.h3s.conn, m, None, 0);
    assert(quic::api_spec::path_heard::claims_kept(x.paths.paths, y.paths.paths)) by {
        reveal(paths_sent);
        reveal(quic::api_spec::path_heard::tr_same);
    }
    quic::api_spec::echoes::lemma_echoes_quiet(x, y);
    assert(y.v_phase_spec() is Open ==> quic::api_spec::conn_fed::takes_fed(x, y)) by {
        if y.v_phase_spec() is Open {
            assert(x.hs.hs_path == y.hs.hs_path);
            reveal(paths_sent);
            reveal(trs_lawful);
            quic::api_spec::conn_fed::lemma_takes_unsent(x, y);
        }
    }
    assert(conn_fed(x, y, None, 0)) by {
        reveal(close_polled);
        reveal(paths_sent);
        reveal(quic::api_spec::path_heard::tr_same);
        reveal(trs_lawful);
        reveal(conn_fed);
        quic::api_spec::conn_counted::lemma_counted_none(x, y, None);
        quic::api_spec::chals_by::lemma_chals_still(x, y);
        quic::api_spec::hs_home::lemma_hs_still(x, y);
        assert(x.rx_log.take(x.rx_log.len() as int) =~= x.rx_log);
    }
    lemma_fed_trans(q.h3s.conn, x, y, None, 0, 0);
}

/// The sends of a unit, `i` of them done.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_amp(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, h1: Seq<Ev>, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>,
    k: int, a: Seq<Act>, gs: Seq<Seq<nat>>, i: int)
    requires
        0 <= i <= k,
        chain[0] == s0.q,
        forall|x: int| 0 <= x < k ==> #[trigger] sent_at(h1, n, s0, now, paths, chain, x),
        amp_told(h, o, j, n, a, s0.q, s0.addrs),
        h1.is_prefix_of(h),
        0 <= n && h1.len() == n + k,
    ensures
        amp_told(h, o, j, n, a + sent_acts(n, s0.q, chain[i], i, gs), chain[i], s0.addrs),
        forall|x: int| 0 <= x < i ==> #[trigger] sent_lawful(h, o, j, a + sent_acts(n, s0.q, chain[i], i, gs).take(x), sent_acts(n, s0.q, chain[i], i, gs)[x]),
    decreases i,
{
    if i == 0 {
        assert(a + sent_acts(n, s0.q, chain[0], 0, gs) =~= a);
    } else {
        let y = i - 1;
        lemma_chain_amp(h, o, j, n, h1, s0, now, paths, chain, k, a, gs, y);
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
        lemma_sent_on(h, o, j, n, a + xs, chain[y], chain[i], s0.addrs, now, paths[y], n + y, gs[y]);
        assert((a + xs).push(x) =~= a + ys);
        assert forall|z: int| 0 <= z < i implies #[trigger] sent_lawful(h, o, j, a + ys.take(z), ys[z]) by {
            if z < y {
                assert(ys.take(z) =~= xs.take(z) && ys[z] == xs[z]);
                assert(sent_lawful(h, o, j, a + xs.take(z), xs[z]));
            } else {
                assert(ys.take(z) =~= xs);
            }
        }
    }
}

/// The new acts of every life send within the limit.
pub open spec fn new_lawful(h: Seq<Ev>, o: Map<int, int>, ls: Seq<Life>, ls2: Seq<Life>) -> bool {
    forall|j: int, i: int| 0 <= j < ls2.len() && (if j < ls.len() { ls[j].acts.len() as int } else { 0 }) <= i < ls2[j].acts.len()
        ==> sent_lawful(h, o, j, ls2[j].acts.take(i), #[trigger] ls2[j].acts[i])
}

/// The lives after a transmit that gave life `j` the acts `xs`, each lawful after those before it.
#[verifier::spinoff_prover]
proof fn lemma_lawful_sent(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, ls: Seq<Life>, ls2: Seq<Life>, j: int, xs: Seq<Act>)
    requires
        o.submap_of(o2),
        0 <= j < ls.len(),
        ls2.len() == ls.len(),
        ls2[j].acts == ls[j].acts + xs,
        forall|x: int| 0 <= x < ls.len() && x != j ==> (#[trigger] ls2[x]).acts == ls[x].acts,
        forall|z: int| 0 <= z < xs.len() ==> sent_lawful(h, o, j, ls[j].acts + xs.take(z), #[trigger] xs[z]),
    ensures
        new_lawful(h, o2, ls, ls2),
{
    hide(sent_lawful);
    let a = ls[j].acts;
    assert forall|x: int, i: int| 0 <= x < ls2.len() && (if x < ls.len() { ls[x].acts.len() as int } else { 0 }) <= i < ls2[x].acts.len()
        implies sent_lawful(h, o2, x, ls2[x].acts.take(i), #[trigger] ls2[x].acts[i]) by {
        if x == j {
            let z = i - a.len();
            assert(ls2[x].acts[i] == xs[z]);
            assert(ls2[x].acts.take(i) =~= a + xs.take(z));
            lemma_lawful_more(h, o, o2, j, a + xs.take(z), xs[z]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_transmit_amp(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        u is Transmit,
        unit_at(h, cfg, old, u, new, w, w2),
    ensures
        amps_told(h, new, w2),
        new_lawful(h, w2.owner, w.ls, w2.ls),
{
    reveal(unit_at);
    reveal(moved_next);
    let (c, now, n) = (u->Transmit_slot, u->Transmit_now, old.hist.len() as int);
    let k = new.hist.len() - n;
    let gs = crate::sealed::unit_gens(old, c, now, new);
    let (q0, q, m) = (old.slots[c].q, new.slots[c].q, old.slots[c].addrs);
    let xs = sent_acts(n, q0, q, k, gs);
    assert(sent_ok(old, c, now, new));
    assert(w.who.dom().contains(c)) by {
        assert(old.slots.dom().contains(c));
    }
    assert(w.who.contains_key(c));
    lemma_touched_rest(old, new, w, w2, c, xs);
    let j = w.who[c];
    let a = w.ls[j].acts;
    assert(slot_amp(h, old, w, c)) by {
        reveal(amps_told);
    }
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    lemma_chain_amp(h, w.owner, j, n, new.hist, old.slots[c], now, paths, chain, k, a, gs, k);
    let p = chain[k];
    let b = a + sent_acts(n, q0, p, k, gs);
    assert(q == chain[k + 1]);
    assert(p.h3s.conn.rs is Some && no_drop(b)) by {
        reveal(amp_told);
    }
    if q != p {
        lemma_no_poll(p, now, q);
        lemma_sent_transmit(p, now, q, None, Seq::empty());
        assert(p.h3s.conn.v_out_log() == q.h3s.conn.v_out_log());
    } else {
        lemma_fed_kept(p.h3s.conn, q.h3s.conn, None, 0);
    }
    assert(sent_acts(n, q0, p, k, gs) =~= xs);
    assert(b.take(b.len() as int) =~= b);
    lemma_quiet_on(h, w.owner, w2.owner, j, n, new.hist.len() as int, b, b, p, q, m);
    assert(slot_amp(h, new, w2, c));
    lemma_rest(h, old, new, w, w2, Some(c));
    lemma_lawful_sent(h, w.owner, w2.owner, w.ls, w2.ls, j, xs);
}

proof fn lemma_recv_grow(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, from: Addr)
    requires
        o.submap_of(o2),
    ensures
        recv_by(h, o, j, n, from) <= recv_by(h, o2, j, n, from),
{
    if 0 <= n <= h.len() {
        lemma_recv_more(h, o, o2, j, n, n, from);
    }
}

proof fn lemma_lawful_more(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, a: Seq<Act>, x: Act)
    requires
        o.submap_of(o2),
        sent_lawful(h, o, j, a, x),
    ensures
        sent_lawful(h, o2, j, a, x),
{
    if let Act::Sent { at, .. } = x {
        lemma_recv_grow(h, o, o2, j, at, ev_peer(h[at]));
        if crate::heard_again::came_again(h, o, j, at, a) {
            crate::heard_again::lemma_again_more(h, o, o2, j, at, at, a);
        }
    }
}

// ---- A datagram, and the backlog.

/// Slot `c` took packets of the datagram `h[at]`, or 1-RTT ones of the one kept.
#[verifier::spinoff_prover]
proof fn lemma_heard_amp(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, at: int, r: int,
    path: Option<PathId>, len: nat)
    requires
        unit_at(h, cfg, old, u, new, w, w2),
        w.who.contains_key(c),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        units_frame(old, new, Some(c)),
        old.hist.len() <= new.hist.len(),
        acts_as(w2, heard_next(old, new, w, c, at, r)),
        conn_fed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, path, len),
        new.slots[c].q.h3s.conn.rx_log.len() > old.slots[c].q.h3s.conn.rx_log.len() ==> runs_may(new.slots[c].q.h3s.conn),
        new.slots[c].q.h3s.conn.rx_log.len() > old.slots[c].q.h3s.conn.rx_log.len() ==> old.slots[c].q.h3s.conn.paths.paths.wf()
            && new.slots[c].q.h3s.conn.paths.paths.wf(),
        rx_told(new.slots[c].q),
        old.slots[c].q.log.is_prefix_of(new.slots[c].q.log),
        addrs_grew(old.slots[c].addrs, new.slots[c].addrs),
        addrs_apart(new.slots[c].addrs),
        path matches Some(p) ==> new.slots[c].addrs.contains_key(p) && (len == 0 || old.hist.len() < new.hist.len() && (
        h[old.hist.len() as int] matches Ev::Recv { from, bytes, .. } && from == new.slots[c].addrs[p] && bytes.len() == len)),
        ({
            ||| path matches Some(p) && new.slots[c].addrs[p] == ev_peer(h[at])
            ||| new.slots[c].q.h3s.conn.rx_log.len() == old.slots[c].q.h3s.conn.rx_log.len()
        }),
        path matches Some(p) ==> new.slots[c].addrs[p] == ev_peer(h[at]),
        stash_path(new.slots[c].q) is None || stash_path(new.slots[c].q) == stash_path(old.slots[c].q) || stash_path(new.slots[c].q) == path,
    ensures
        amps_told(h, new, w2),
{
    reveal(unit_at);
    let (j, n) = (w.who[c], old.hist.len() as int);
    let (q, q2, m, m2) = (old.slots[c].q, new.slots[c].q, old.slots[c].addrs, new.slots[c].addrs);
    let (l, l2) = (w.ls[j], w2.ls[j]);
    let xs = heard_more(l, q.log, q2.log, at, r);
    lemma_touched_rest(old, new, w, w2, c, xs);
    assert(slot_amp(h, old, w, c)) by {
        reveal(amps_told);
    }
    assert(told_by(new.hist, cfg.chains, l2, q2.log)) by {
        reveal(heard_ok);
        assert(w2.who.contains_key(c));
        assert(slot_told(new.hist, new.cfg, l2, q2));
    }
    assert(acts_idle(l2.acts, l2.acts)) by {
        assert(l2.acts.take(l2.acts.len() as int) =~= l2.acts);
    }
    lemma_told_idle(new.hist, h, cfg.chains, l2, l2, q2.log);
    assert(rx_told(q) && no_drop(l.acts)) by {
        reveal(amp_told);
    }
    lemma_heard_acts_fed(h, cfg.chains, l, l2, q, q2, q.log, m2, path, len, at, r, l.acts.len());
    if let Some(p) = path {
        lemma_chals_came(h, l.acts, q.log, q2.log, q.h3s.conn, q2.h3s.conn, p, len, m2[p], at, r, l.acts.len());
        lemma_recv_more(h, w.owner, w2.owner, j, n, n, m2[p]);
        if len > 0 {
            assert(w2.owner.contains_key(n) && w2.owner[n] == j);
            if closed_by_us(h, l.acts) is Some {
                crate::heard_again::lemma_came_now(h, old.hist, w.owner, w2.owner, l, j, new.hist.len() as int);
            }
            lemma_recv_more(h, w2.owner, w2.owner, j, n + 1, new.hist.len() as int, m2[p]);
        } else {
            lemma_recv_more(h, w2.owner, w2.owner, j, n, new.hist.len() as int, m2[p]);
        }
    }
    lemma_fed_on(h, w.owner, w2.owner, j, n, new.hist.len() as int, l.acts, l2.acts, q, q2, m, m2, path, len);
    lemma_rest(h, old, new, w, w2, Some(c));
}

#[verifier::spinoff_prover]
proof fn lemma_delivered_amp(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, cfg, old, u, new, w, w2),
        u matches Unit::Datagram { d, from, now, rnd } && delivered(old, c, d, from, now, rnd, new) && new.hist == old.hist.push(
            Ev::Recv { now, from, bytes: d },
        ),
        acts_as(w2, heard_next(old, new, w, c, old.hist.len() as int, draw_ix(old.hist))),
    ensures
        amps_told(h, new, w2),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (q, q2, n) = (old.slots[c].q, new.slots[c].q, old.hist.len() as int);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    assert(w.who.contains_key(c) && slot_amp(h, old, w, c) && h[n] == new.hist[n] && new.hist[n] == (Ev::Recv { now, from, bytes: d })) by {
        reveal(unit_at);
        reveal(amps_told);
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    assert(q.h3s.conn.rs is Some && addrs_apart(old.slots[c].addrs)) by {
        reveal(amp_told);
    }
    assert(runs_may(q2.h3s.conn)) by {
        reveal(quictls::api_spec::qs_step::receive_step);
        lemma_runs_lawful(q2.h3s.conn);
    }
    assert(q.h3s.conn.paths.paths.wf() && q2.h3s.conn.paths.paths.wf()) by {
        reveal(quictls::api_spec::qs_step::receive_step);
        reveal(amp_told);
        reveal(trs_lawful);
    }
    lemma_feds_receive(q, d, path, now, rnd, q2, ev);
    lemma_stash_path(q, d, path, now, rnd, q2, ev);
    lemma_told_steps(q, d, path, now, rnd, q2, ev, arbitrary(), arbitrary(), Seq::empty());
    lemma_receive_rx(q, d, path, now, rnd, q2, ev);
    lemma_by_prefix(q.log, q2.log, Some(d), rnd.tls);
    lemma_path_apart(old.slots[c], from, path, new.slots[c]);
    if new.slots[c].addrs.contains_key(path) {
        lemma_heard_amp(h, cfg, old, u, new, w, w2, c, n, draw_ix(old.hist), Some(path), d.len());
    } else {
        // No packet of it opened: the path is not taken, and nothing of it is counted.
        assert(!q.h3s.conn.paths.paths.ever(path)) by {
            reveal(amp_told);
        }
        lemma_conn_paths(q2.v_conn_spec());
        crate::units_g::qsg_needs::lemma_qsg_paths(q, q2, path);
        lemma_fed_off(q.h3s.conn, q2.h3s.conn, path, d.len());
        lemma_heard_amp(h, cfg, old, u, new, w, w2, c, n, draw_ix(old.hist), None, 0);
    }
}

/// The path a datagram takes leaves each path an address of its own.
pub proof fn lemma_path_apart(old: SpecSlot, from: Addr, path: PathId, new: SpecSlot)
    requires
        path_of(old, from, path, new),
        addrs_apart(old.addrs),
    ensures
        addrs_apart(new.addrs),
        addrs_grew(old.addrs, new.addrs),
{
    assert forall|p: PathId, q: PathId| #[trigger] new.addrs.contains_key(p) && #[trigger] new.addrs.contains_key(q) && p != q implies new.addrs[p]
        != new.addrs[q] by {
        assert(p != path ==> old.addrs.contains_key(p));
        assert(q != path ==> old.addrs.contains_key(q));
    }
}

pub proof fn lemma_by_prefix(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Option<Seq<u8>>, rt: Seq<u8>)
    requires
        quictls::api_spec::qs_heard::log_by(a, b, d, rt),
    ensures
        a.is_prefix_of(b),
{
    reveal(quictls::api_spec::qs_heard::log_by);
    reveal(quictls::api_spec::qs_held::log_ext);
    assert(b.take(a.len() as int) =~= a);
}

#[verifier::spinoff_prover]
proof fn lemma_pump_amp(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        u is Pump,
        unit_at(h, cfg, old, u, new, w, w2),
    ensures
        amps_told(h, new, w2),
{
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    assert(unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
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
    assert(new.slots[c].addrs == old.slots[c].addrs) by {
        if c != c0 {
            assert(new.slots[c] == old.slots[c]);
        }
    }
    let at = stash_ix(old.hist, w.owner, w.who[c], old.slots[c]);
    assert(acts_as(w2, heard_next(old, new, w, c, at, draw_ix(old.hist)))) by {
        reveal(unit_at);
        reveal(moved_next);
    }
    assert(w.who.contains_key(c) && slot_amp(h, old, w, c)) by {
        reveal(unit_at);
        reveal(amps_told);
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    assert(addrs_apart(old.slots[c].addrs) && (stash_path(q) matches Some(p) ==> old.slots[c].addrs.contains_key(p))) by {
        reveal(amp_told);
    }
    assert(quictls::api_spec::qs_view::stash_on_path(q)) by {
        reveal(unit_at);
        reveal(crate::slot_paths::slots_on_paths);
    }
    lemma_feds_pump(q, now, rnd, q2, ev, prog);
    lemma_told_steps(q, Seq::empty(), 0, now, rnd, q2, ev, prog, arbitrary(), Seq::empty());
    lemma_pump_rx(q, now, rnd, q2, ev, prog);
    lemma_by_prefix(q.log, q2.log, quictls::api_spec::qs_heard::stashed(q), rnd.tls);
    lemma_stash_from(h, cfg, old, u, new, w, w2, c);
    if q.stash is None {
        lemma_fed_silent(q.h3s.conn, q2.h3s.conn, 0);
    }
    lemma_pumped_sound(h, w.owner, w.who[c], old.hist.len() as int, w.ls[w.who[c]].acts, q, old.slots[c].addrs, now, rnd, q2, ev, prog);
    lemma_heard_amp(h, cfg, old, u, new, w, w2, c, at, draw_ix(old.hist), stash_path(q), 0);
}

/// What a pump leaves of the paths' histories, for `lemma_heard_amp` (apart for the rlimit).
proof fn lemma_pumped_sound(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, now: u64, rnd: SpecRand,
    q2: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        amp_told(h, o, j, n, a, q, m),
        quictls::api_spec::qs_step::pump_step(q, now, rnd, q2, ev, prog),
    ensures
        runs_may(q2.h3s.conn),
        q.h3s.conn.paths.paths.wf(),
        q2.h3s.conn.paths.paths.wf(),
{
    reveal(quictls::api_spec::qs_step::pump_step);
    reveal(amp_told);
    reveal(trs_lawful);
    lemma_runs_lawful(q2.h3s.conn);
}

/// The datagram kept came from the address of its path.
pub proof fn lemma_stash_from(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, cfg, old, u, new, w, w2),
        old.hist == new.hist,
        w.who.contains_key(c),
    ensures
        stash_path(old.slots[c].q) matches Some(p) ==> old.slots[c].addrs.contains_key(p) && old.slots[c].addrs[p] == ev_peer(
            h[stash_ix(old.hist, w.owner, w.who[c], old.slots[c])],
        ),
{
    let s = old.slots[c];
    assert(stash_told(old.hist, w.owner, w.who[c], s) && new.hist.is_prefix_of(h)) by {
        reveal(unit_at);
        reveal(heard_ok);
    }
    lemma_stash_ix(old.hist, w.owner, w.who[c], s);
    if s.q.stash is Some {
        let at = stash_ix(old.hist, w.owner, w.who[c], s);
        assert(kept_at(old.hist, w.owner, w.who[c], s, at));
        assert(h[at] == old.hist[at]);
    }
}

/// Without a datagram no packet is logged.
proof fn lemma_fed_silent(a: SpecConn, b: SpecConn, n: nat)
    requires
        conn_fed(a, b, None, n),
    ensures
        b.rx_log.len() == a.rx_log.len(),
{
    reveal(conn_fed);
    if b.rx_log.len() > a.rx_log.len() {
        assert(None == Some(b.rx_log[a.rx_log.len() as int].path));
    }
}

// ---- A connection made.

/// The connection that the datagram `h[n]` made.
#[verifier::spinoff_prover]
proof fn lemma_born_slot(h: Seq<Ev>, cfg: SpecConfig, o: Map<int, int>, j: int, n: int, d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams,
    q: SpecQuicServer, ev: Seq<AppEvent>, from: Addr, l: Life, rx: int)
    requires
        accepted_ok(d, 0, now, r, tp, Some(q), ev),
        0 <= n < h.len(),
        h[n] matches Ev::Recv { from: f, bytes, .. } && f == from && bytes == d,
        o.contains_key(n) && o[n] == j,
        l.acts == log_acts(q.log, 1, q.log.len() as int, n, rx, 0),
        told_by(h, cfg.chains, l, q.log),
    ensures
        amp_told(h, o, j, n + 1, l.acts, q, Map::empty().insert(0, from)),
{
    let m: Map<PathId, Addr> = Map::empty().insert(0, from);
    let c0 = lemma_feds_accept(d, 0, now, r, tp, q, ev);
    lemma_accept_rx(d, 0, now, r, tp, q, ev);
    lemma_told_steps(q, d, 0, now, r, q, ev, arbitrary(), tp, Seq::empty());
    let od = quictls::cids::initial_od(d)->0;
    let born = seq![TlsCall::Born { odcid: od }];
    assert(born.is_prefix_of(q.log)) by {
        reveal(quictls::api_spec::qs_heard::born_by);
        lemma_by_prefix(born, q.log, Some(d), r.tls);
    }
    let q0 = SpecQuicServer { h3s: SpecH3Server { conn: c0, ..q.h3s }, log: born, stash: None, ..q };
    let e = Seq::<Act>::empty();
    assert(got_pkts(born) =~= Seq::empty()) by {
        assert(born.drop_last() =~= Seq::<TlsCall>::empty());
        assert(got_pkts(born.drop_last()) =~= Seq::empty());
    }
    assert(rx_pkts(c0) =~= Seq::empty());
    assert(bare(frames_in(h, e)) =~= plain_frames(rx_pkts(c0)));
    crate::echo_from::lemma_by_none(h, c0, m);
    crate::heard_again::lemma_again_none(h, o, j, n, c0);
    crate::asked_from::lemma_asks_none(h, e, c0, m);
    crate::opened_from::lemma_from_none(h, c0, m);
    crate::went::lemma_went_none(h, c0, m);
    assert(sent_held(h, e, m)) by {
        reveal(sent_held);
    }
    assert(narrow_held(h, e, c0, m)) by {
        reveal(narrow_held);
    }
    assert(amp_told(h, o, j, n, e, q0, m)) by {
        reveal(amp_told);
        assert forall|p: PathId, i: int| 0 <= i < tr(c0.paths.paths, p).len() implies ev_at(h, e, c0.rx_log, p, #[trigger] tr(c0.paths.paths, p)[i], m) by {
        }
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies path_counts(h, o, j, n, e, tr(c0.paths.paths, p), m[p]) by {
            assert(tr(c0.paths.paths, p).len() == 0);
        }
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies crate::asked_from::last_ask(tr(c0.paths.paths, p)) is None by {
            assert(tr(c0.paths.paths, p).len() == 0);
        }
        crate::asked_from::lemma_newest_none(h, e, c0, m);
        lemma_replies_none(h, c0, m);
        lemma_asks_none(h, c0, m);
    }
    lemma_chals_came(h, e, born, q.log, c0, q.h3s.conn, 0, d.len(), from, n, rx, 0);
    let l0 = Life { acts: e, ..l };
    assert(l.acts =~= e + l.acts);
    lemma_heard_acts_fed(h, cfg.chains, l0, l, q0, q, born, m, Some(0), d.len(), n, rx, 0);
    assert(runs_may(q.h3s.conn)) by {
        reveal(quictls::api_spec::qs_step::accepted_ok);
        lemma_runs_lawful(q.h3s.conn);
    }
    assert(q.h3s.conn.paths.paths.wf()) by {
        reveal(quictls::api_spec::qs_step::accepted_ok);
        reveal(trs_lawful);
    }
    lemma_fed_on(h, o, o, j, n, n + 1, e, l.acts, q0, q, m, m, Some(0), d.len());
}

#[verifier::spinoff_prover]
proof fn lemma_born_amp(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_at(h, cfg, old, u, new, w, w2),
        u matches Unit::Datagram { d, from, now, rnd } && accepted(old, d, from, now, rnd, new),
        acts_as(w2, born_next(old, w, new_slot(old, new), life_of(new.slots[new_slot(old, new)].q, u->Datagram_d, old.hist.len() as int, draw_ix(old.hist)))),
    ensures
        amps_told(h, new, w2),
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
    reveal(unit_at);
    let j = w.ls.len() as int;
    let q = new.slots[c].q;
    assert(w2.who[c] == j && w2.who.contains_key(c));
    let l = w2.ls[j];
    assert(told_by(new.hist, cfg.chains, l, q.log)) by {
        reveal(heard_ok);
        assert(slot_told(new.hist, new.cfg, l, q));
    }
    assert(acts_idle(l.acts, l.acts)) by {
        assert(l.acts.take(l.acts.len() as int) =~= l.acts);
    }
    lemma_told_idle(new.hist, h, cfg.chains, l, l, q.log);
    assert(h[n] == new.hist[n]);
    assert(w2.owner.contains_key(n) && w2.owner[n] == j);
    lemma_born_slot(h, cfg, w2.owner, j, n, d, now, r, tp, q, ev, from, l, rx);
    assert(slot_amp(h, new, w2, c));
    assert(!w.owner.contains_key(n));
    assert(rest_kept(old, new, w, w2, Some(c))) by {
        assert forall|e: ConnId| #[trigger] w2.who.contains_key(e) && Some(c) != Some(e) implies {
            &&& w.who.contains_key(e) && w2.who[e] == w.who[e]
            &&& slot_still(old, new, e)
            &&& acts_idle(w.ls[w.who[e]].acts, w2.ls[w.who[e]].acts)
            &&& unsent_from(w2.ls[w.who[e]].acts, w.ls[w.who[e]].acts.len() as int)
        } by {
            assert(w.who.contains_key(e));
            assert(old.slots.dom().contains(e));
            assert(old.slots.contains_key(e));
            lemma_same_still(old, new, e);
            let a = w.ls[w.who[e]].acts;
            assert(a.take(a.len() as int) =~= a);
        }
    }
    lemma_rest(h, old, new, w, w2, Some(c));
}

// ---- Any other.

/// A slot that is there before and after a unit that took no packets and sent nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_still(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        !(u is Transmit) && !(u is Pump),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        u matches Unit::Datagram { d, from, now, rnd } ==> !(route_spec(old.route, d) matches SpecRoute::Existing(e) && old.slots.contains_key(e)
            && delivered(old, e, d, from, now, rnd, new)),
    ensures
        slot_still(old, new, c),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            match shell_route(old, d, from) {
                SpecRoute::Reset(e) if e == c => {
                    let tail = d.subrange(d.len() - 16, d.len() as int);
                    let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(a, tail, now, b, ev);
                    lemma_feds_reset(a, tail, now, b, ev);
                    lemma_reset_rx(a, tail, now, b, ev);
                },
                SpecRoute::NewInitial => {
                    assert(initial_ok(old, d, from, now, rnd, new));
                    lemma_same_still(old, new, c);
                },
                _ => {
                    lemma_same_still(old, new, c);
                },
            }
        },
        Unit::Told { c: e, d, from, now } => if e == c {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(a, tail, now, b, ev);
            lemma_feds_reset(a, tail, now, b, ev);
            lemma_reset_rx(a, tail, now, b, ev);
        } else {
            lemma_same_still(old, new, c);
        },
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev)
                    && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
            if e == c {
                lemma_feds_timeout(a, now, rnd.conn, b, ev);
                lemma_timeout_rx(a, now, rnd.conn, b, ev);
            } else {
                lemma_same_still(old, new, c);
            }
        },
        Unit::Slot { c: e } => if e == c {
            lemma_call_rx(a, b);
            lemma_call_fed(a, b);
        } else {
            lemma_same_still(old, new, c);
        },
        Unit::Part { c: e, end, now } => if e == c {
            lemma_part_still(a, end, now, b);
        } else {
            lemma_same_still(old, new, c);
        },
        _ => {
            lemma_same_still(old, new, c);
        },
    }
}

/// The shell's own call.
proof fn lemma_call_fed(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        feds_on(a, b, None, 0),
{
    let resp = arbitrary::<h3::message::SpecResponse>();
    let (ok, okb) = (Ok::<(), quic::h3_server_api::SendError>(()), Ok::<usize, quic::h3_server_api::SendError>(0));
    let e = Seq::<u8>::empty();
    if exists|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out);
        lemma_feds_shell(a, b, out, 0, resp, e, true, Seq::empty(), ok, okb, 0);
    } else if quictls::api::qs_retire_step(a, b) {
        lemma_feds_shell(a, b, Seq::empty(), 0, resp, e, true, Seq::empty(), ok, okb, 0);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), quic::h3_server_api::SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        lemma_feds_shell(a, b, Seq::empty(), id, resp, e, fin, ev, r, okb, 0);
    }
}

/// A part of the server's stop.
proof fn lemma_part_still(a: SpecQuicServer, end: bool, now: u64, b: SpecQuicServer)
    requires
        part_step(a, end, now, b),
    ensures
        feds_on(a, b, None, 0),
        rx_same(a, b),
{
    let ev = if exists|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_goaway_step(a, b, ev) {
        choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_goaway_step(a, b, ev)
    } else {
        Seq::empty()
    };
    lemma_feds_shell(a, b, Seq::empty(), 0, arbitrary(), Seq::empty(), true, ev, Ok(()), Ok(0), now);
}

#[verifier::spinoff_prover]
proof fn lemma_still_amp(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_at(h, cfg, old, u, new, w, w2),
        !(u is Transmit) && !(u is Pump),
        u is Datagram ==> new.slots.dom() == old.slots.dom() && acts_as(w2, w) && old.hist.len() <= new.hist.len(),
        u matches Unit::Datagram { d, from, now, rnd } ==> !(route_spec(old.route, d) matches SpecRoute::Existing(e) && old.slots.contains_key(e)
            && delivered(old, e, d, from, now, rnd, new)),
    ensures
        amps_told(h, new, w2),
{
    reveal(unit_at);
    assert(rest_kept(old, new, w, w2, None)) by {
        reveal(moved_next);
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies {
            &&& w.who.contains_key(c) && w2.who[c] == w.who[c]
            &&& slot_still(old, new, c)
            &&& acts_idle(w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts)
            &&& unsent_from(w2.ls[w.who[c]].acts, w.ls[w.who[c]].acts.len() as int)
            &&& no_drop(w.ls[w.who[c]].acts) ==> no_drop(w2.ls[w.who[c]].acts)
        } by {
            assert(w.who.contains_key(c));
            assert(old.slots.dom().contains(c));
            assert(new.slots.dom().contains(c));
            assert(old.slots.contains_key(c) && new.slots.contains_key(c));
            lemma_unit_still(old, u, new, c);
            let (a, b) = (w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts);
            assert(a.take(a.len() as int) =~= a);
            assert(b.take(a.len() as int) =~= a);
        }
    }
    lemma_rest(h, old, new, w, w2, None);
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_amp(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_at(h, cfg, old, u, new, w, w2),
        !(u is Transmit),
    ensures
        amps_told(h, new, w2),
{
    if u is Pump {
        lemma_pump_amp(h, cfg, old, u, new, w, w2);
    } else if let Unit::Datagram { d, from, now, rnd } = u {
        assert(dispatch_ok(old, d, from, now, rnd, new) && acts_as(w2, dgram_next(old, u, new, w))) by {
            reveal(unit_at);
            reveal(moved_next);
        }
        match shell_route(old, d, from) {
            SpecRoute::Existing(c) if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) => {
                lemma_delivered_amp(h, cfg, old, u, new, w, w2, c);
            },
            SpecRoute::NewInitial if new.slots != old.slots => {
                assert(initial_ok(old, d, from, now, rnd, new));
                assert(accepted(old, d, from, now, rnd, new));
                lemma_born_amp(h, cfg, old, u, new, w, w2);
            },
            _ => {
                assert(new.slots.dom() =~= old.slots.dom());
                lemma_still_amp(h, cfg, old, u, new, w, w2);
            },
        }
    } else {
        lemma_still_amp(h, cfg, old, u, new, w, w2);
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// Every life's sends are within the limit, by the datagrams that are its own.
#[verifier::opaque]
pub open spec fn lives_lawful(h: Seq<Ev>, o: Map<int, int>, ls: Seq<Life>) -> bool {
    forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() ==> sent_lawful(h, o, j, ls[j].acts.take(i), #[trigger] ls[j].acts[i])
}

/// The clause of the lives there were stays, and the new acts have it.
proof fn lemma_lawful_on(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, ls: Seq<Life>, ls2: Seq<Life>)
    requires
        lives_lawful(h, o, ls),
        o.submap_of(o2),
        grows(ls, ls2),
        new_lawful(h, o2, ls, ls2),
    ensures
        lives_lawful(h, o2, ls2),
{
    reveal(lives_lawful);
    assert forall|j: int, i: int| 0 <= j < ls2.len() && 0 <= i < ls2[j].acts.len() implies sent_lawful(h, o2, j, ls2[j].acts.take(i), #[trigger] ls2[j].acts[i]) by {
        if j < ls.len() && i < ls[j].acts.len() {
            assert(life_grows(ls[j], ls2[j]));
            assert(ls2[j].acts[i] == ls[j].acts[i]);
            assert(ls2[j].acts.take(i) =~= ls[j].acts.take(i));
            assert(sent_lawful(h, o, j, ls[j].acts.take(i), ls[j].acts[i]));
            lemma_lawful_more(h, o, o2, j, ls[j].acts.take(i), ls[j].acts[i]);
        }
    }
}

/// A unit that is no transmit gives no life a send.
#[verifier::spinoff_prover]
proof fn lemma_silent_lawful(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        grows(w.ls, w2.ls),
        acts_as(w2, acts_next(old, u, new, w)),
        !(u is Transmit),
    ensures
        new_lawful(h, w2.owner, w.ls, w2.ls),
{
    crate::numbers::lemma_unit_silent(old, u, new, w);
    let v = acts_next(old, u, new, w);
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && (if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }) <= i < w2.ls[j].acts.len()
        implies sent_lawful(h, w2.owner, j, w2.ls[j].acts.take(i), #[trigger] w2.ls[j].acts[i]) by {
        assert(sents(v.ls[j].acts) == sents(w2.ls[j].acts));
        let a = if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() };
        if j < w.ls.len() {
            assert(life_grows(w.ls[j], w2.ls[j]));
        }
        lemma_none_sent(a, w2.ls[j].acts, i);
    }
}

pub proof fn lemma_owner_on(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        world_ok(old, w),
    ensures
        w.owner.submap_of(acts_next(old, u, new, w).owner),
{
    lemma_moved(old, u, new, w);
    reveal(moved_next);
    assert(!w.owner.contains_key(old.hist.len() as int));
}

/// What HTTP/3 read and answered in the unit sends nothing and tells of no datagram.
proof fn lemma_said_amp(h: Seq<Ev>, s: SpecServer, v: World, w: World)
    requires
        amps_told(h, s, v),
        s.hist.len() <= h.len(),
        world_ok(s, v),
        w.who == v.who && w.owner == v.owner,
        says(v.ls, w.ls),
    ensures
        amps_told(h, s, w),
{
    assert(rest_kept(s, s, v, w, None)) by {
        assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies {
            &&& v.who.contains_key(c) && w.who[c] == v.who[c]
            &&& slot_still(s, s, c)
            &&& acts_idle(v.ls[v.who[c]].acts, w.ls[v.who[c]].acts)
            &&& unsent_from(w.ls[v.who[c]].acts, v.ls[v.who[c]].acts.len() as int)
            &&& no_drop(v.ls[v.who[c]].acts) ==> no_drop(w.ls[v.who[c]].acts)
        } by {
            assert(v.who.contains_key(c));
            lemma_same_still(s, s, c);
            let j = v.who[c];
            assert(said_on(v.ls[j], w.ls[j]));
            lemma_said_idle(v.ls[j], w.ls[j]);
        }
    }
    lemma_rest(h, s, s, v, w, None);
}

pub proof fn lemma_said_idle(l: Life, m: Life)
    requires
        said_on(l, m),
    ensures
        acts_idle(l.acts, m.acts),
        unsent_from(m.acts, l.acts.len() as int),
        no_drop(l.acts) ==> no_drop(m.acts),
{
    let n = l.acts.len() as int;
    let xs = m.acts.skip(n);
    assert(m.acts =~= l.acts + xs);
    assert forall|i: int| 0 <= i < xs.len() implies is_said(#[trigger] xs[i]) by {
        assert(is_said(m.acts[n + i]));
    }
    lemma_idle_more(l.acts, xs);
}

/// Neither the sends nor the counts read more of a life than its acts.
proof fn lemma_lawful_as(h: Seq<Ev>, w: World, v: World, w2: World)
    requires
        acts_as(w2, v),
        new_lawful(h, v.owner, w.ls, v.ls),
    ensures
        new_lawful(h, w2.owner, w.ls, w2.ls),
{
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && (if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }) <= i < w2.ls[j].acts.len()
        implies sent_lawful(h, w2.owner, j, w2.ls[j].acts.take(i), #[trigger] w2.ls[j].acts[i]) by {
        assert(w2.ls[j].acts == v.ls[j].acts);
        assert(sent_lawful(h, v.owner, j, v.ls[j].acts.take(i), v.ls[j].acts[i]));
    }
}

proof fn lemma_amps_as(h: Seq<Ev>, s: SpecServer, v: World, w: World)
    requires
        amps_told(h, s, v),
        forall|c: ConnId| #[trigger] v.who.contains_key(c) ==> 0 <= v.who[c] < v.ls.len(),
        acts_as(w, v),
    ensures
        amps_told(h, s, w),
{
    reveal(amps_told);
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies slot_amp(h, s, w, c) by {
        assert(slot_amp(h, s, v, c));
        assert(w.ls[w.who[c]].acts == v.ls[v.who[c]].acts);
    }
}

/// The lives of view `i` and what unit `i` did, before what HTTP/3 read and answered.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> (v: World)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        amps_told(h, run[i], led_of(run, units, i).0),
    ensures
        v == moved_next(run[i], units[i], run[i + 1], led_of(run, units, i).0),
        unit_at(h, cfg, run[i], units[i], run[i + 1], led_of(run, units, i).0, v),
        unit_ok(run[i], units[i], run[i + 1]) && unit_turn(run[i], units[i]),
        world_ok(run[i], led_of(run, units, i).0),
        sends_told(run[i + 1], v),
        grows(led_of(run, units, i).0.ls, v.ls),
        carried(led_of(run, units, i).0, v),
        sends_new(run[i], run[i + 1], led_of(run, units, i).0, v),
        units[i] is Transmit || logs_same(run[i], run[i + 1]),
        units[i] matches Unit::Transmit { slot, now } ==> acts_sent(run[i], slot, now, run[i + 1], led_of(run, units, i).0, v),
        run[i + 1].hist.is_prefix_of(h),
{
    hide(server_ok_run);
    let r = led_of(run, units, i);
    lemma_step_of(h, cfg, run, units, i);
    lemma_wrote_upto(h, cfg, run, units, i);
    assert(lives_at(run[i], drawn_to(run, units, i), r)) by {
        reveal(led_at);
    }
    lemma_lives_head(run[i], drawn_to(run, units, i), r);
    lemma_run_unit(h, cfg, run, units, i);
    let v = lemma_told_moved(run[i], units[i], run[i + 1], r.0);
    lemma_led_heard(h, cfg, run, units, i);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i);
    reveal(step_of);
    reveal(unit_at);
    v
}

/// The paths' histories after what the unit did.
pub proof fn lemma_amps_moved(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_at(h, cfg, old, u, new, w, w2),
    ensures
        amps_told(h, new, w2),
{
    if u is Transmit {
        lemma_transmit_amp(h, cfg, old, u, new, w, w2);
    } else {
        lemma_unit_amp(h, cfg, old, u, new, w, w2);
    }
}

/// One unit, over what is told of the sends: `v` is `w` and what the unit did, `w2` the lives of the next view.
proof fn lemma_amps_step(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, v: World, w2: World)
    requires
        v == moved_next(old, u, new, w),
        unit_at(h, cfg, old, u, new, w, v),
        acts_as(w2, acts_next(old, u, new, w)),
        grows(w.ls, w2.ls),
        lives_lawful(h, w.owner, w.ls),
    ensures
        amps_told(h, new, w2),
        lives_lawful(h, w2.owner, w2.ls),
{
    let a = acts_next(old, u, new, w);
    assert(world_ok(old, w) && unit_ok(old, u, new) && world_ok(new, v) && new.hist.len() <= h.len()) by {
        reveal(unit_at);
    }
    lemma_moved(old, u, new, w);
    if u is Transmit {
        lemma_transmit_amp(h, cfg, old, u, new, w, v);
        lemma_lawful_as(h, w, v, w2);
    } else {
        lemma_unit_amp(h, cfg, old, u, new, w, v);
        lemma_silent_lawful(h, cfg, old, u, new, w, w2);
    }
    lemma_said_amp(h, new, v, a);
    lemma_amps_as(h, new, a, w2);
    lemma_owner_on(old, u, new, w);
    lemma_lawful_on(h, w.owner, w2.owner, w.ls, w2.ls);
}

/// The lives of the next view.
#[verifier::spinoff_prover]
pub proof fn lemma_led_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        step_of(h, cfg, run[i], units[i], run[i + 1], led_of(run, units, i), led_of(run, units, i + 1)),
        0 <= i < units.len(),
    ensures
        grows(led_of(run, units, i).0.ls, led_of(run, units, i + 1).0.ls),
        acts_as(led_of(run, units, i + 1).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0)),
{
    assert(grows(led_of(run, units, i).0.ls, led_of(run, units, i + 1).0.ls)) by {
        reveal(step_of);
    }
    reveal(led_next);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_amps_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        amps_told(h, run[k], led_of(run, units, k).0),
        lives_lawful(h, led_of(run, units, k).0.owner, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_amps_upto(h, cfg, run, units, i);
        lemma_step_of(h, cfg, run, units, i);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_led_acts(h, cfg, run, units, i);
        let v = lemma_moved_at(h, cfg, run, units, i);
        lemma_amps_step(h, cfg, run[i], units[i], run[k], w, v, w2);
    } else {
        reveal(amps_told);
        reveal(lives_lawful);
    }
}

} // verus!
