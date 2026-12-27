//! RFC 9000 §9.5 over the lives (the second half of `master::cid_for`): under one connection ID of the client's, datagrams go to two addresses
//! only if the client's own packets lead from the one to the other (`master::same_id`). quic says it of the paths of its log
//! (`cid_hist::cid_reuse_ok`, `rfc_dcids::lemma_one_chain`); a path's address is where its datagrams went (`went.rs`), and each ID of ours used
//! on a path came there in a packet opened (`path_run::used_ids`, `amps::ev_at`). docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::amps::{amp_told, ev_at, is_under, rx_at, used_by};
use crate::blind_rest::*;
#[cfg(verus_keep_ghost)]
use crate::credit::bare;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::went::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::cid_hist::{cid_chain, cid_held, cid_rebound};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{backed, came_under, trs_lawful};
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
use quic::datagram::*;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::rfc_cids::{gave, gives};
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{frames_of, rx_of};
#[cfg(verus_keep_ghost)]
use quic::rfc_dcids::{given_once, lemma_one_chain, was_given};
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// The client's ID `c` leads to `to`: whatever went under it before, went there too, or to where the client's packets lead from there.
#[verifier::opaque]
pub open spec fn road_let(h: Seq<Ev>, a: Seq<Act>, to: Addr, c: Seq<u8>) -> bool {
    forall|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) ==> y == to || c.len() == 0 || same_id(h, a, to, y) || twice_given(h, a, c)
}

// =====================================================================================================================
// From the connection
// =====================================================================================================================

/// An ID of ours used on path `p` came from its address in a packet opened.
#[verifier::spinoff_prover]
proof fn lemma_used_from(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, p: PathId, x: Seq<u8>)
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.paths.paths.ever(p),
        q.h3s.conn.paths.paths.path(p).peer_dcids.contains(x),
    ensures
        m.contains_key(p),
        used_by(h, a, x, m[p]),
{
    reveal(amp_told);
    let c = q.h3s.conn;
    let ps = c.paths.paths;
    ps.lemma_wf();
    let y = ps.path(p);
    assert(quic::path::path_ok(y));
    reveal(quic::api_spec::path_run::path_ran);
    let i = quic::api_spec::path_run::lemma_used_at(y.amp_trace, x);
    assert(tr(ps, p) == y.amp_trace);
    assert(ev_at(h, a, c.rx_log, p, tr(ps, p)[i], m));
    assert(backed(c.rx_log, p, tr(ps, p)[i]));
    let k = choose|k: int| 0 <= k < c.rx_log.len() && #[trigger] came_under(c.rx_log[k], p, x);
    assert(rx_at(h, a, c.rx_log[k], m));
}

/// One step of a chain.
pub proof fn lemma_rebound(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, p: PathId, r: PathId)
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.paths.paths.ever(p) && q.h3s.conn.paths.paths.ever(r),
        cid_rebound(q.h3s.conn.paths.paths, p, r),
    ensures
        one_id(h, a, m[p], m[r]),
{
    let ps = q.h3s.conn.paths.paths;
    let x = choose|x: Seq<u8>| #[trigger] ps.path(p).peer_dcids.contains(x) && ps.path(r).peer_dcids.contains(x);
    lemma_used_from(h, o, j, n, a, q, m, p, x);
    lemma_used_from(h, o, j, n, a, q, m, r, x);
    let i = choose|i: int| 0 <= i < a.len() && is_under(h, #[trigger] a[i], x, m[p]);
    let k = choose|k: int| 0 <= k < a.len() && is_under(h, #[trigger] a[k], x, m[r]);
    assert(a[i]->Opened_p.dcid == a[k]->Opened_p.dcid);
}

/// The chain of paths, as one of addresses.
#[verifier::spinoff_prover]
proof fn lemma_chain_addrs(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, c: Seq<u8>, ch: Seq<PathId>, p: PathId, r: PathId)
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        cid_chain(q.h3s.conn.paths.paths, c, ch, p, r),
    ensures
        same_id(h, a, m[p], m[r]),
{
    let s = ch.map_values(|x: PathId| m[x]);
    assert forall|i: int, k: int| 0 <= i && k == i + 1 && k < s.len() implies one_id(h, a, #[trigger] s[i], #[trigger] s[k]) by {
        let ps = q.h3s.conn.paths.paths;
        assert(cid_held(ps, ch[i], c) && cid_held(ps, ch[k], c));
        assert(cid_rebound(ps, ch[i], ch[k]));
        lemma_rebound(h, o, j, n, a, q, m, ch[i], ch[k]);
    }
    assert(id_chain(h, a, s));
}

/// An ID not given twice by the acts was given once by the log.
pub proof fn lemma_not_twice(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, c: Seq<u8>)
    requires
        !twice_given(h, a, c),
        v.hs.ids@.client_scid == first_scid(a),
        bare(frames_in(h, a)) == frames_of(rx_of(v.rx_log)),
    ensures
        given_once(v, c),
{
    let g = frames_in(h, a);
    assert forall|s: u64| #[trigger] was_given(v, s, c) implies is_seq(g, a, s, c) by {
        let t = choose|t: Option<Seq<u8>>| #[trigger] gave(v.hs.ids@.client_scid, frames_of(rx_of(v.rx_log)), s, c, t);
        if !(s == 0 && c == first_scid(a)) {
            let i = choose|i: int| 0 <= i < bare(g).len() && t is Some && gives(#[trigger] bare(g)[i], s, c, t->0);
            assert(g[i].f == bare(g)[i]);
        }
    }
    assert forall|s: u64, t: u64| #[trigger] was_given(v, s, c) && #[trigger] was_given(v, t, c) implies s == t by {
        assert(is_seq(g, a, s, c) && is_seq(g, a, t, c));
    }
}

/// Opened acts are not sends: `same_id` before a send, and after it.
proof fn lemma_same_before(h: Seq<Ev>, a: Seq<Act>, x: Act, y: Addr, z: Addr)
    requires
        same_id(h, a.push(x), y, z),
        x is Sent,
    ensures
        same_id(h, a, y, z),
{
    let b = a.push(x);
    let s = choose|s: Seq<Addr>| #[trigger] id_chain(h, b, s) && s[0] == y && s.last() == z;
    assert forall|i: int, k: int| 0 <= i && k == i + 1 && k < s.len() implies one_id(h, a, #[trigger] s[i], #[trigger] s[k]) by {
        assert(one_id(h, b, s[i], s[k]));
        let (u, v) = choose|u: int, v: int| #![trigger b[u]->Opened_p, b[v]->Opened_p] 0 <= u < b.len() && 0 <= v < b.len() && b[u] is Opened && b[v] is Opened
            && ev_peer(h[b[u]->Opened_at]) == s[i] && ev_peer(h[b[v]->Opened_at]) == s[k] && b[u]->Opened_p.dcid == b[v]->Opened_p.dcid;
        assert(b[a.len() as int] == x);
        assert(a[u] == b[u] && a[v] == b[v]);
        assert(a[u]->Opened_p.dcid == a[v]->Opened_p.dcid);
    }
    assert(id_chain(h, a, s));
}

/// The datagram `x` sent after the acts `a`, by the connection `q` that they left with it.
#[verifier::spinoff_prover]
pub proof fn lemma_road_let(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, x: Act, q: SpecQuicServer, m: Map<PathId, Addr>, d: SpecOutDatagram, k: int)
    requires
        amp_told(h, o, j, n, a.push(x), q, m),
        trs_lawful(q.h3s.conn),
        quic::api::conn::conn_inv(q.h3s.conn),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.hs.ids@.client_scid == first_scid(a),
        bare(frames_in(h, a)) == frames_of(rx_of(q.h3s.conn.rx_log)),
        q.h3s.conn.out_log.len() > 0 && q.h3s.conn.out_log.last() == d,
        x is Sent,
        m.contains_pair(d.path, ev_peer(h[x->Sent_at])),
        0 <= k < d.packets.len(),
    ensures
        road_let(h, a, ev_peer(h[x->Sent_at]), d.packets[k].dcid),
{
    reveal(road_let);
    let (v, b, c, to) = (q.h3s.conn, a.push(x), d.packets[k].dcid, ev_peer(h[x->Sent_at]));
    assert forall|i: int, y: Addr| 0 <= i < a.len() && #[trigger] sent_with(h, a[i], c, y) implies y == to || c.len() == 0 || same_id(h, a, to, y) || twice_given(
        h,
        a,
        c,
    ) by {
        if y != to && c.len() > 0 && !twice_given(h, a, c) {
            assert(b[i] == a[i]);
            assert(outs_went(h, b, v, m)) by {
                reveal(amp_told);
            }
            reveal(outs_went);
            let e = choose|e: int| #[trigger] went_at(h, b[i], v.out_log, m, e);
            let z = v.out_log.len() - 1;
            assert(v.out_log[z] == d);
            assert(v.out_log[e].packets[0].dcid == v.out_log[z].packets[k].dcid);
            assert(v.out_log[e].path != d.path);
            lemma_not_twice(h, a, v, c);
            let ch = lemma_one_chain(v, z, k, e, 0);
            assert(v.paths.paths.wf()) by {
                reveal(trs_lawful);
            }
            lemma_chain_addrs(h, o, j, n, b, q, m, c, ch, d.path, v.out_log[e].path);
            lemma_same_before(h, a, x, to, y);
        }
    }
}

// =====================================================================================================================
// With loss recovery's acts
// =====================================================================================================================

proof fn lemma_same_strip(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, y: Addr, z: Addr)
    requires
        strip(a) == strip(b),
        same_id(h, a, y, z),
    ensures
        same_id(h, b, y, z),
{
    let s = choose|s: Seq<Addr>| #[trigger] id_chain(h, a, s) && s[0] == y && s.last() == z;
    assert forall|i: int, k: int| 0 <= i && k == i + 1 && k < s.len() implies one_id(h, b, #[trigger] s[i], #[trigger] s[k]) by {
        assert(one_id(h, a, s[i], s[k]));
        let (u, v) = choose|u: int, v: int| #![trigger a[u]->Opened_p, a[v]->Opened_p] 0 <= u < a.len() && 0 <= v < a.len() && a[u] is Opened && a[v] is Opened
            && ev_peer(h[a[u]->Opened_at]) == s[i] && ev_peer(h[a[v]->Opened_at]) == s[k] && a[u]->Opened_p.dcid == a[v]->Opened_p.dcid;
        let u2 = lemma_place(b, a, u);
        let v2 = lemma_place(b, a, v);
        assert(b[u2]->Opened_p.dcid == b[v2]->Opened_p.dcid);
    }
    assert(id_chain(h, b, s));
}

/// The clause reads none of them.
#[verifier::spinoff_prover]
pub proof fn lemma_road_strip(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr, c: Seq<u8>)
    requires
        strip(a) == strip(b),
        frames_in(h, a) == frames_in(h, b),
        first_scid(a) == first_scid(b),
        road_let(h, a, to, c),
    ensures
        road_let(h, b, to, c),
{
    reveal(road_let);
    assert forall|i: int, y: Addr| 0 <= i < b.len() && #[trigger] sent_with(h, b[i], c, y) implies y == to || c.len() == 0 || same_id(h, b, to, y) || twice_given(
        h,
        b,
        c,
    ) by {
        let n = lemma_place(a, b, i);
        assert(sent_with(h, a[n], c, y));
        if same_id(h, a, to, y) {
            lemma_same_strip(h, a, b, to, y);
        }
        if twice_given(h, a, c) {
            let (u, v) = choose|u: u64, v: u64| u != v && #[trigger] is_seq(frames_in(h, a), a, u, c) && #[trigger] is_seq(frames_in(h, a), a, v, c);
            assert(is_seq(frames_in(h, b), b, u, c) && is_seq(frames_in(h, b), b, v, c));
        }
    }
}

// =====================================================================================================================
// What the clause refuses
// =====================================================================================================================

/// An ID gone to another address, though no packet of the client came from there.
pub proof fn lemma_road_rejects(h: Seq<Ev>, a: Seq<Act>, to: Addr, y: Addr, c: Seq<u8>, n: int)
    requires
        0 <= n < a.len(),
        sent_with(h, a[n], c, y),
        y != to && c.len() > 0,
        !twice_given(h, a, c),
        forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Opened ==> ev_peer(h[a[i]->Opened_at]) != to,
    ensures
        !road_let(h, a, to, c),
{
    reveal(road_let);
    if same_id(h, a, to, y) {
        let s = choose|s: Seq<Addr>| #[trigger] id_chain(h, a, s) && s[0] == to && s.last() == y;
        if s.len() == 1 {
            assert(s[0] == s.last());
        } else {
            assert(one_id(h, a, s[0], s[1]));
        }
    }
}

} // verus!
