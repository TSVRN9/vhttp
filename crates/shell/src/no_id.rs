//! `master::no_id_for` of a path that the server left with no connection ID (row mm-path-act), for a client that sends no ID of ours from two
//! addresses (RFC 9000 §9.5: "an endpoint MUST NOT reuse a connection ID when sending from more than one local address") and gives none of
//! its own twice (§5.1.1). Then no two paths share an ID of the client's, so each that a path was given and that is not retired is with that
//! path still, and `set_aside` keeps each that may go to the path left for the address of its holder. What this takes of the connection is in
//! `lemma_no_id`'s `requires`. Of another client it is false: crates/quic/tests/split_then_no_id.rs; docs/areas/cl-pathact.md.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::amps::{addrs_apart, amp_told};
#[cfg(verus_keep_ghost)]
use crate::cid_table::lemma_given_known;
#[cfg(verus_keep_ghost)]
use crate::credit::bare;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::one_road::{lemma_not_twice, lemma_rebound, lemma_used_from};
use crate::theorem::*;
use crate::went::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::cid_hist::{cid_chain, cid_held, cid_joined, cid_once, cid_tied, cid_rebound, lemma_joined_chain};
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::path::Paths;
#[cfg(verus_keep_ghost)]
use quic::rfc_cids::{given_seqs, none_evicted, peer_tied};
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{conn_tied, frames_of, rx_of};
#[cfg(verus_keep_ghost)]
use quic::rfc_dcids::{given_once, lemma_record_given, was_given};
#[cfg(verus_keep_ghost)]
use quic::rfc_given::{asks_floor, floor_asked};
#[cfg(verus_keep_ghost)]
use quic::rfc_tokens::tokens_given;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// No ID of ours came in packets from two addresses.
pub open spec fn never_rebound(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|y: Addr, z: Addr| #[trigger] one_id(h, a, y, z) ==> y == z
}

/// The client gave no connection ID under two numbers.
pub open spec fn one_number(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|c: Seq<u8>| !#[trigger] twice_given(h, a, c)
}

/// Of the connection `v`, after the acts `a`: facts of its record of the client's IDs and of its paths.
pub open spec fn ids_kept(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, m: Map<PathId, Addr>) -> bool {
    let (ps, e, rc) = (v.paths.paths, v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids());
    // number 0 on record is the ID of the client's first packet
    &&& rc.dom().contains(0) ==> rc[0].0 == first_scid(a)
    // no ID of the client's is empty, and each it issued once is some path's now
    &&& forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).1@.len() > 0
    &&& quic::api_spec::p10a::all_held(ps, e, rc)
    // a path with an ID is one a packet opened from
    &&& forall|p: PathId| #[trigger] ps.has(p) && ps.path(p).dcid is Some ==> addrs(h, a).contains(m[p])
}

/// An ID that the acts have as given and not retired is in the peer table, under its number.
proof fn lemma_in_table(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, m: Map<PathId, Addr>, c: Seq<u8>, x: Addr) -> (i: int)
    requires
        cid_for(h, a, c, x),
        v.v_phase_spec() is Open,
        conn_tied(v),
        v.cids.peer_cids.wf(),
        bare(frames_in(h, a)) == frames_of(rx_of(v.rx_log)),
        ids_kept(h, a, v, m),
    ensures
        0 <= i < v.cids.peer_cids.entries().len(),
        v.cids.peer_cids.entries()[i].1@ == c,
{
    let q = v.cids.peer_cids;
    let g = frames_in(h, a);
    let s: u64 = if c == first_scid(a) && !we_retired(h, a, 0) {
        0
    } else {
        let k = choose|k: int| 0 <= k < g.len() && ((#[trigger] g[k]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && cid == c && !we_retired(h, a, seq));
        lemma_given_known(h, a, v, k);
        g[k].f->NewConnectionId_seq
    };
    if s < q.largest_rpt_spec() {
        lemma_floor(h, a, v, s);
    }
    assert(tokens_given(v));
    assert(none_evicted(q) && (q.largest_rpt_spec() == 0 ==> q.received_cids().dom().contains(0))) by {
        reveal(quic::rfc_conn::q_tied);
        reveal(peer_tied);
        lemma_first_given(frames_of(rx_of(v.rx_log)));
    }
    assert(q.received_cids().dom().contains(s) && q.received_cids()[s].0 == c && !we_retired(h, a, s));
    q.lemma_recorded_held();
    let i = choose|i: int| 0 <= i < q.entries().len() && (#[trigger] q.entries()[i]).0 == s;
    assert(q.entries()[i].1@ == c);
    i
}

/// The frames give number 0 with the connection, whatever else.
proof fn lemma_first_given(g: Seq<SpecFrame>)
    ensures
        given_seqs(g).contains(0),
    decreases g.len(),
{
    if g.len() > 0 {
        lemma_first_given(g.drop_last());
    }
}

/// A number below Retire Prior To was retired by a frame of the acts.
proof fn lemma_floor(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, s: u64)
    requires
        v.v_phase_spec() is Open,
        tokens_given(v),
        bare(frames_in(h, a)) == frames_of(rx_of(v.rx_log)),
        s < v.cids.peer_cids.largest_rpt_spec(),
    ensures
        we_retired(h, a, s),
{
    let (g, q, l) = (frames_in(h, a), v.cids.peer_cids, v.rx_log);
    reveal(floor_asked);
    let (i, j) = choose|i: int, j: int| 0 <= i < l.len() && 0 <= j < l[i].p.frames.len() && asks_floor(#[trigger] l[i].p.frames[j], q.largest_rpt_spec());
    let k = crate::sent_ids::lemma_rx_there(l, i, j);
    assert(bare(g)[k] == g[k].f);
}

/// The ID at place `i` of the table is with one path, which holds it now.
proof fn lemma_holder(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, m: Map<PathId, Addr>, i: int) -> (r: PathId)
    requires
        0 <= i < v.cids.peer_cids.entries().len(),
        quic::api::conn::conn_inv(v),
        v.cids.peer_cids.wf(),
        v.hs.ids@.client_scid == first_scid(a),
        bare(frames_in(h, a)) == frames_of(rx_of(v.rx_log)),
        one_number(h, a),
        ids_kept(h, a, v, m),
    ensures
        cid_once(v.cids.peer_cids.received_cids(), v.cids.peer_cids.entries()[i].1@),
        v.paths.paths.has(r),
        v.paths.paths.path(r).dcid == Some(v.cids.peer_cids.entries()[i].1@),
{
    let (e, rc) = (v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids());
    let c = e[i].1@;
    lemma_not_twice(h, a, v, c);
    assert(cid_once(rc, c)) by {
        assert forall|s: u64, t: u64| #[trigger] rc.dom().contains(s) && #[trigger] rc.dom().contains(t) && rc[s].0 == c && rc[t].0 == c implies s == t by {
            assert(quic::api::conn::conn_inv(v));
            lemma_record_given(v, s);
            lemma_record_given(v, t);
            assert(was_given(v, s, c) && was_given(v, t, c));
        }
    }
    choose|r: PathId| #[trigger] v.paths.paths.has(r) && v.paths.paths.path(r).dcid == Some(e[i].1@)
}

/// Two paths that ever held an ID issued once are one: two would be joined, and their addresses with them.
proof fn lemma_one_holder(
    h: Seq<Ev>,
    o: Map<int, int>,
    j: int,
    n: int,
    a: Seq<Act>,
    q: SpecQuicServer,
    m: Map<PathId, Addr>,
    c: Seq<u8>,
    p: PathId,
    r: PathId,
)
    requires
        amp_told(h, o, j, n, a, q, m),
        quic::api::conn::conn_inv(q.h3s.conn),
        q.h3s.conn.paths.paths.wf(),
        never_rebound(h, a),
        c.len() > 0,
        cid_once(q.h3s.conn.cids.peer_cids.received_cids(), c),
        cid_held(q.h3s.conn.paths.paths, p, c),
        cid_held(q.h3s.conn.paths.paths, r, c),
    ensures
        p == r,
{
    if p != r {
        let v = q.h3s.conn;
        let ps = v.paths.paths;
        assert(quic::api_spec::p10a::ids_logged(ps, v.cids.peer_cids.received_cids(), v.v_phase_spec() is Closed, v.out_log));
        reveal(quic::api_spec::p10a::ids_logged);
        assert(cid_tied(v.cids.peer_cids.received_cids(), c));
        assert(cid_joined(ps, c));
        lemma_joined_chain(ps, c, p, r);
        let ch = choose|ch: Seq<PathId>| #[trigger] cid_chain(ps, c, ch, p, r);
        let k = lemma_leaves(ch, p);
        assert(cid_held(ps, ch[k], c) && cid_held(ps, ch[k + 1], c));
        assert(cid_rebound(ps, ch[k], ch[k + 1]));
        lemma_rebound(h, o, j, n, a, q, m, p, ch[k + 1]);
        assert(m[p] == m[ch[k + 1]]);
        reveal(amp_told);
        assert(addrs_apart(m));
        assert(m.contains_key(p) && m.contains_key(ch[k + 1]));
    }
}

/// Where a chain first leaves `p`.
proof fn lemma_leaves(ch: Seq<PathId>, p: PathId) -> (k: int)
    requires
        ch.len() > 0,
        ch[0] == p,
        ch.last() != p,
    ensures
        0 <= k && k + 1 < ch.len(),
        ch[k] == p,
        ch[k + 1] != p,
    decreases ch.len(),
{
    let s = ch.drop_last();
    if s.last() == p {
        ch.len() - 2
    } else {
        assert(s[0] == p);
        let k = lemma_leaves(s, p);
        k
    }
}

/// The path that holds the ID `c` now.
spec fn holder(ps: Paths, c: Seq<u8>) -> PathId {
    choose|r: PathId| #[trigger] ps.has(r) && ps.path(r).dcid == Some(c)
}

/// The paths to `x` have no ID: then no ID is left for `x`.
pub proof fn lemma_no_id(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, x: Addr)
    requires
        amp_told(h, o, j, n, a, q, m),
        quic::api::conn::conn_inv(q.h3s.conn),
        q.h3s.conn.v_phase_spec() is Open,
        conn_tied(q.h3s.conn),
        q.h3s.conn.cids.peer_cids.wf(),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.hs.ids@.client_scid == first_scid(a),
        bare(frames_in(h, a)) == frames_of(rx_of(q.h3s.conn.rx_log)),
        ids_kept(h, a, q.h3s.conn, m),
        never_rebound(h, a),
        one_number(h, a),
        forall|p: PathId| #[trigger] q.h3s.conn.paths.paths.has(p) && m[p] == x ==> q.h3s.conn.paths.paths.path(p).dcid is None,
    ensures
        no_id_for(h, a, x),
{
    let v = q.h3s.conn;
    let (ps, e, rc) = (v.paths.paths, v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids());
    let table = e.map_values(|y: quic::cid::PeerEntry| y.1@).to_set();
    let keys = table.filter(|c: Seq<u8>| cid_for(h, a, c, x) && counts_for(h, a, c, x));
    let w = Map::new(keys, |c: Seq<u8>| m[holder(ps, c)]);
    assert forall|c: Seq<u8>| #[trigger] cid_for(h, a, c, x) && counts_for(h, a, c, x) implies c.len() > 0 && w.contains_key(c) && w[c] != x
        && addrs(h, a).contains(w[c]) && without_id(h, a, w[c]) by {
        lemma_kept_for(h, o, j, n, a, q, m, x, c);
        let i = lemma_in_table(h, a, v, m, c, x);
        assert(e.map_values(|y: quic::cid::PeerEntry| y.1@)[i] == c);
        assert(keys.contains(c));
    }
    assert(w.is_injective()) by {
        assert forall|c: Seq<u8>, d: Seq<u8>| w.dom().contains(c) && w.dom().contains(d) && c != d implies #[trigger] w[c] != #[trigger] w[d] by {
            let i = lemma_in_table(h, a, v, m, c, x);
            let k = lemma_in_table(h, a, v, m, d, x);
            let r = lemma_holder(h, a, v, m, i);
            let s = lemma_holder(h, a, v, m, k);
            assert(ps.has(holder(ps, c)) && ps.path(holder(ps, c)).dcid == Some(c));
            assert(ps.has(holder(ps, d)) && ps.path(holder(ps, d)).dcid == Some(d));
            let (t, u) = (holder(ps, c), holder(ps, d));
            assert(t != u);
            assert(ps.ever(t) && ps.ever(u));
            reveal(amp_told);
            assert(addrs_apart(m));
            assert(m.contains_key(t) && m.contains_key(u));
        }
    }
    assert(set_aside(h, a, x, w));
}

/// Of one ID that counts against `x`: its holder's address is another than `x`, one the client came from, with no ID.
proof fn lemma_kept_for(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, x: Addr, c: Seq<u8>)
    requires
        cid_for(h, a, c, x),
        counts_for(h, a, c, x),
        amp_told(h, o, j, n, a, q, m),
        quic::api::conn::conn_inv(q.h3s.conn),
        q.h3s.conn.v_phase_spec() is Open,
        conn_tied(q.h3s.conn),
        q.h3s.conn.cids.peer_cids.wf(),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.hs.ids@.client_scid == first_scid(a),
        bare(frames_in(h, a)) == frames_of(rx_of(q.h3s.conn.rx_log)),
        ids_kept(h, a, q.h3s.conn, m),
        never_rebound(h, a),
        one_number(h, a),
        forall|p: PathId| #[trigger] q.h3s.conn.paths.paths.has(p) && m[p] == x ==> q.h3s.conn.paths.paths.path(p).dcid is None,
    ensures
        c.len() > 0,
        ({
            let y = m[holder(q.h3s.conn.paths.paths, c)];
            y != x && addrs(h, a).contains(y) && without_id(h, a, y)
        }),
{
    let v = q.h3s.conn;
    let (ps, e, rc) = (v.paths.paths, v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids());
    assert(quic::api_spec::p10a::ids_logged(ps, rc, v.v_phase_spec() is Closed, v.out_log));
    reveal(quic::api_spec::p10a::ids_logged);
    let i = lemma_in_table(h, a, v, m, c, x);
    let r0 = lemma_holder(h, a, v, m, i);
    let r = holder(ps, c);
    assert(ps.has(r) && ps.path(r).dcid == Some(c));
    let y = m[r];
    assert forall|k: int, d: Seq<u8>| 0 <= k < a.len() && #[trigger] sent_with(h, a[k], d, y) implies !cid_for(h, a, d, y) by {
        if cid_for(h, a, d, y) {
            assert(a[k] is Sent);
            assert(outs_went(h, a, v, m)) by {
                reveal(amp_told);
            }
            reveal(outs_went);
            let z = choose|z: int| #[trigger] went_at(h, a[k], v.out_log, m, z);
            let p = v.out_log[z].path;
            assert(v.out_log[z].packets[0].dcid == d);
            let id = lemma_in_table(h, a, v, m, d, y);
            assert(d.len() > 0);
            assert(cid_held(ps, p, d));
            assert(ps.ever(p) ==> ps.has(p) && m.contains_key(p) && m.contains_key(r)) by {
                reveal(amp_told);
            }
            assert(addrs_apart(m)) by {
                reveal(amp_told);
            }
            assert(p == r);
            let rd = lemma_holder(h, a, v, m, id);
            assert(cid_held(ps, rd, d));
            lemma_one_holder(h, o, j, n, a, q, m, d, p, rd);
            assert(d == c);
            // `c` went to `y`, so to count against `x` it went to `x` too, or to one `x` shares an ID of ours with: `y == x`
            assert(!twice_given(h, a, c));
            let (k2, w) = choose|k2: int, w: Addr| 0 <= k2 < a.len() && #[trigger] sent_with(h, a[k2], c, w) && (w == x || one_id(h, a, x, w));
            assert(w == x);
            assert(a[k2] is Sent);
            let z2 = choose|z2: int| #[trigger] went_at(h, a[k2], v.out_log, m, z2);
            let p2 = v.out_log[z2].path;
            assert(v.out_log[z2].packets[0].dcid == c);
            assert(cid_held(ps, p2, c));
            assert(cid_held(ps, r, c));
            lemma_one_holder(h, o, j, n, a, q, m, c, p2, r);
            assert(false);
        }
    }
    assert(y != x) by {
        if y == x {
            assert(ps.path(r).dcid is None);
        }
    }
}

} // verus!
