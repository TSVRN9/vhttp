//! Why a connection has no connection ID for the address its client moved to (RFC 9000 §9.5; `master::no_id_for`; carryover mm-path-act): each ID
//! the client gave that is neither retired nor shared went to another path, and is that path's now. quic says it of the paths
//! (`cid_hist::ids_home`, `rfc_dcids::lemma_at_some`); `amps::amp_told` ties each path to its address. docs/areas/cl-paths.md.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::amps::{addrs_apart, amp_told, no_drop};
use crate::blind_rest::*;
#[cfg(verus_keep_ghost)]
use crate::credit::bare;
use crate::master::progress::*;
use crate::master::*;
use crate::one_road::{lemma_not_twice, lemma_rebound};
use crate::opened_from::{came, heard_from, is_from, lemma_addrs_came};
use crate::strip::*;
use crate::theorem::*;
use crate::went::*;
use crate::went_back::{lemma_mere_in, mere};
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::cid_hist::{cid_at, cid_rebound};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::trs_lawful;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{ids_spent, reaches, sends_empty};
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::*;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::rfc_cids::{gave, gives, told_prior};
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{frames_of, rx_of};
#[cfg(verus_keep_ghost)]
use quic::rfc_dcids::{given_once, has_given, lemma_at_some, lemma_empty_everywhere, lemma_given_active, lemma_left_shared, was_given};
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

// =====================================================================================================================
// From the connection
// =====================================================================================================================

/// The open connection `q` whose life did `a`, its paths at the addresses `m`.
#[verifier::opaque]
pub open spec fn id_facts(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>) -> bool {
    let v = q.h3s.conn;
    &&& amp_told(h, o, j, n, a, q, m)
    &&& trs_lawful(v) && conn_inv(v) && v.v_phase_spec() is Open
    &&& a.len() > 0 && a[0] is Opened && m.contains_pair(0, ev_peer(h[a[0]->Opened_at]))
    &&& v.hs.ids@.client_scid == first_scid(a)
    &&& bare(frames_in(h, a)) == frames_of(rx_of(v.rx_log))
}

proof fn lemma_prior_told(g: Seq<Fr>, s: u64)
    requires
        s < told_prior(bare(g)),
    ensures
        exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && s < retire_prior_to),
    decreases g.len(),
{
    let b = bare(g);
    if g.len() > 0 {
        let d = g.drop_last();
        assert(b.drop_last() =~= bare(d));
        assert(b.last() == g[g.len() - 1].f);
        if s < told_prior(bare(d)) {
            lemma_prior_told(d, s);
            let i = choose|i: int| 0 <= i < d.len() && ((#[trigger] d[i]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && s < retire_prior_to);
            assert(g[i] == d[i]);
        }
    }
}

/// An ID that is the server's by the acts is one of the connection's.
#[verifier::spinoff_prover]
proof fn lemma_own_given(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, c: Seq<u8>, x: Addr) -> (s: u64)
    requires
        own_id(h, a, c, x),
        v.hs.ids@.client_scid == first_scid(a),
        bare(frames_in(h, a)) == frames_of(rx_of(v.rx_log)),
    ensures
        has_given(v, s, c),
        given_once(v, c),
{
    let g = frames_in(h, a);
    let cs = v.hs.ids@.client_scid;
    lemma_not_twice(h, a, v, c);
    let s = choose|s: u64| #[trigger] is_num(h, a, s, c) && !we_retired(h, a, s);
    assert(is_seq(g, a, s, c));
    if s < told_prior(bare(g)) {
        lemma_prior_told(g, s);
    }
    assert(was_given(v, s, c)) by {
        if s == 0 && c == first_scid(a) {
            assert(gave(cs, bare(g), s, c, None));
        } else {
            let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && seq == s && cid == c);
            let t = g[i].f->NewConnectionId_reset_token;
            assert(gives(bare(g)[i], s, c, t));
            assert(gave(cs, bare(g), s, c, Some(t)));
        }
    }
    assert forall|d: Seq<u8>| #[trigger] was_given(v, s, d) implies d == c by {
        let t = choose|t: Option<Seq<u8>>| #[trigger] gave(cs, frames_of(rx_of(v.rx_log)), s, d, t);
        if !(s == 0 && d == first_scid(a)) {
            let i = choose|i: int| 0 <= i < bare(g).len() && t is Some && gives(#[trigger] bare(g)[i], s, d, t->0);
            assert(g[i].f == bare(g)[i]);
        }
        assert(is_seq(g, a, s, d));
    }
    s
}

/// A path that has an ID has an address the client came from.
#[verifier::spinoff_prover]
proof fn lemma_at_addr(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, r: PathId)
    requires
        id_facts(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.has(r),
    ensures
        m.contains_key(r) && addrs(h, a).contains(m[r]),
{
    reveal(id_facts);
    reveal(amp_told);
    reveal(heard_from);
    lemma_addrs_came(h, a);
    let ps = q.h3s.conn.paths.paths;
    assert(ps.wf()) by {
        reveal(trs_lawful);
    }
    ps.lemma_wf();
    assert(ps.ever(r));
    if r == 0 {
        assert(is_from(h, a[0], m[0]));
    }
}

/// The path that has the ID `c` now has none that went there before, but by sharing.
#[verifier::spinoff_prover]
proof fn lemma_moved_on(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, x: Addr, p: PathId, c: Seq<u8>, r: PathId)
    requires
        id_facts(h, o, j, n, a, q, m),
        m.contains_pair(p, x) && q.h3s.conn.paths.paths.has(p) && p != q.h3s.conn.paths.paths.active_spec(),
        !sends_empty(q.h3s.conn.paths.paths),
        own_id(h, a, c, x) && c.len() > 0,
        cid_at(q.h3s.conn.paths.paths, r, c),
        m.contains_key(r) && m[r] != x,
    ensures
        without_id(h, a, m[r]),
{
    let (v, y) = (q.h3s.conn, m[r]);
    let ps = v.paths.paths;
    reveal(id_facts);
    assert(ps.wf()) by {
        reveal(trs_lawful);
    }
    assert(outs_went(h, a, v, m) && addrs_apart(m)) by {
        reveal(amp_told);
    }
    assert forall|i: int, d: Seq<u8>| 0 <= i < a.len() && #[trigger] sent_with(h, a[i], d, y) implies !own_id(h, a, d, y) || shares_id(h, a, y) by {
        if own_id(h, a, d, y) {
            let s = lemma_own_given(h, a, v, d, y);
            if d.len() == 0 {
                assert(d =~= Seq::<u8>::empty());
                lemma_empty_everywhere(v, s, p);
            }
            assert(d != c) by {
                assert(own_id(h, a, c, x));
            }
            reveal(outs_went);
            let e = choose|e: int| #[trigger] went_at(h, a[i], v.out_log, m, e);
            assert(v.out_log[e].path == r);
            assert(v.out_log[e].packets[0].dcid == d);
            let w = lemma_left_shared(v, s, e, 0);
            assert(m.contains_key(w)) by {
                reveal(amp_told);
            }
            lemma_rebound(h, o, j, n, a, q, m, r, w);
            assert(m[w] != y);
            assert(one_id(h, a, y, m[w]));
        }
    }
}

/// Path `p`, at the address `x`, has no ID, and the connection holds none unused: by the acts it has none for `x`.
#[verifier::spinoff_prover]
pub proof fn lemma_no_id(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, x: Addr, p: PathId) -> (k: Map<Seq<u8>, Addr>)
    requires
        id_facts(h, o, j, n, a, q, m),
        m.contains_pair(p, x) && q.h3s.conn.paths.paths.has(p) && p != q.h3s.conn.paths.paths.active_spec(),
        !reaches(q.h3s.conn.paths.paths, p) && !q.h3s.conn.paths.paths.path(p).mtu_failed,
        ids_spent(q.h3s.conn.cids.peer_cids.entries()),
    ensures
        set_aside(h, a, x, k),
{
    hide(own_id);
    hide(without_id);
    let v = q.h3s.conn;
    let ps = v.paths.paths;
    let at = |c: Seq<u8>| choose|r: PathId| #[trigger] cid_at(ps, r, c);
    let e = v.cids.peer_cids.entries();
    let ids = e.map_values(|y: quic::cid::PeerEntry| y.1@);
    let k = Map::<Seq<u8>, Addr>::new(ids.to_set().filter(|c: Seq<u8>| own_id(h, a, c, x)), |c: Seq<u8>| m[at(c)]);
    assert(addrs_apart(m) && conn_inv(v) && v.v_phase_spec() is Open) by {
        reveal(id_facts);
        reveal(amp_told);
    }
    assert forall|c: Seq<u8>| #[trigger] own_id(h, a, c, x) implies ids.to_set().contains(c) && c.len() > 0 && cid_at(ps, at(c), c) && m.contains_key(at(c)) && m[at(c)] != x && addrs(h, a).contains(m[at(c)])
        && without_id(h, a, m[at(c)]) by {
        assert(v.hs.ids@.client_scid == first_scid(a) && bare(frames_in(h, a)) == frames_of(rx_of(v.rx_log))) by {
            reveal(id_facts);
        }
        let s = lemma_own_given(h, a, v, c, x);
        if c.len() == 0 {
            assert(c =~= Seq::<u8>::empty());
            lemma_empty_everywhere(v, s, p);
        }
        assert(quic::rfc_conn::conn_tied(v));
        let u = lemma_given_active(v, s, c);
        assert(ids[u] == c);
        let r0 = lemma_at_some(v, s, c);
        assert(cid_at(ps, r0, c));
        let r = at(c);
        assert(cid_at(ps, r, c));
        lemma_at_addr(h, o, j, n, a, q, m, r);
        assert(r != p);
        lemma_moved_on(h, o, j, n, a, q, m, x, p, c, r);
    }
    assert forall|c: Seq<u8>, d: Seq<u8>| k.contains_key(c) && k.contains_key(d) && #[trigger] k[c] == #[trigger] k[d] implies c == d by {
        assert(own_id(h, a, c, x) && own_id(h, a, d, x));
        assert(at(c) == at(d));
    }
    k
}

// =====================================================================================================================
// Of other acts that say the same
// =====================================================================================================================

/// `a` and `b` say the same of the packets that came and went.
#[verifier::opaque]
pub open spec fn same_talk(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& frames_in(h, a) == frames_in(h, b) && frames_out(h, a) == frames_out(h, b) && first_scid(a) == first_scid(b) && addrs(h, a) == addrs(h, b)
    &&& forall|i: int, d: Seq<u8>, y: Addr| 0 <= i < a.len() && #[trigger] sent_with(h, a[i], d, y) ==> went_to(h, b, d, y)
    &&& forall|i: int, d: Seq<u8>, y: Addr| 0 <= i < b.len() && #[trigger] sent_with(h, b[i], d, y) ==> went_to(h, a, d, y)
    &&& forall|y: Addr, z: Addr| #[trigger] one_id(h, a, y, z) ==> one_id(h, b, y, z)
}

pub open spec fn went_to(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, y: Addr) -> bool {
    exists|i: int| 0 <= i < a.len() && #[trigger] sent_with(h, a[i], d, y)
}

proof fn lemma_own_same(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: Seq<u8>, x: Addr)
    requires
        same_talk(h, a, b),
        own_id(h, b, c, x),
    ensures
        own_id(h, a, c, x),
{
    reveal(same_talk);
    let s = choose|s: u64| #[trigger] is_num(h, b, s, c) && !we_retired(h, b, s);
    assert forall|d: Seq<u8>| #[trigger] is_seq(frames_in(h, a), a, s, d) implies d == c by {
        assert(is_seq(frames_in(h, b), b, s, d));
    }
    assert(is_seq(frames_in(h, b), b, s, c));
    assert(is_num(h, a, s, c) && !we_retired(h, a, s));
    if twice_given(h, a, c) {
        let (u, v) = choose|u: u64, v: u64| u != v && #[trigger] is_seq(frames_in(h, a), a, u, c) && #[trigger] is_seq(frames_in(h, a), a, v, c);
        assert(is_seq(frames_in(h, b), b, u, c) && is_seq(frames_in(h, b), b, v, c));
    }
    assert forall|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) implies y == x || c.len() == 0 by {
        assert(went_to(h, b, c, y));
    }
}

/// The clause reads no more of them.
#[verifier::spinoff_prover]
pub proof fn lemma_aside_same(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr, k: Map<Seq<u8>, Addr>)
    requires
        same_talk(h, a, b),
        set_aside(h, a, x, k),
    ensures
        set_aside(h, b, x, k),
{
    hide(own_id);
    assert(addrs(h, a) == addrs(h, b)) by {
        reveal(same_talk);
    }
    assert forall|c: Seq<u8>| #[trigger] own_id(h, b, c, x) implies c.len() > 0 && k.contains_key(c) && k[c] != x && addrs(h, b).contains(k[c]) && without_id(h, b, k[c]) by {
        lemma_own_same(h, a, b, c, x);
        let y = k[c];
        assert(without_id(h, a, y));
        assert forall|n: int, d: Seq<u8>| 0 <= n < b.len() && #[trigger] sent_with(h, b[n], d, y) implies !own_id(h, b, d, y) || shares_id(h, b, y) by {
            if own_id(h, b, d, y) {
                lemma_own_same(h, a, b, d, y);
                reveal(same_talk);
                assert(went_to(h, a, d, y));
                let z = choose|z: Addr| z != y && #[trigger] one_id(h, a, y, z);
                assert(one_id(h, b, y, z));
            }
        }
    }
}

proof fn lemma_addrs_strip(h: Seq<Ev>, a: Seq<Act>)
    ensures
        addrs(h, a) == addrs(h, strip(a)),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_addrs_strip(h, b);
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(b));
        }
    }
}

proof fn lemma_one_strip(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, y: Addr, z: Addr)
    requires
        strip(a) == strip(b),
        one_id(h, a, y, z),
    ensures
        one_id(h, b, y, z),
{
    let (u, v) = choose|u: int, v: int| #![trigger a[u]->Opened_p, a[v]->Opened_p] 0 <= u < a.len() && 0 <= v < a.len() && a[u] is Opened && a[v] is Opened
        && ev_peer(h[a[u]->Opened_at]) == y && ev_peer(h[a[v]->Opened_at]) == z && a[u]->Opened_p.dcid == a[v]->Opened_p.dcid;
    let u2 = lemma_place(b, a, u);
    let v2 = lemma_place(b, a, v);
    assert(b[u2]->Opened_p.dcid == b[v2]->Opened_p.dcid);
}

/// With loss recovery's acts and without them.
#[verifier::spinoff_prover]
pub proof fn lemma_talk_strip(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
        a.len() > 0 && b.len() > 0,
    ensures
        same_talk(h, a, b),
{
    lemma_blind(h, a);
    lemma_blind(h, b);
    lemma_strip_len(a);
    lemma_strip_len(b);
    lemma_addrs_strip(h, a);
    lemma_addrs_strip(h, b);
    assert forall|i: int, d: Seq<u8>, y: Addr| 0 <= i < a.len() && #[trigger] sent_with(h, a[i], d, y) implies went_to(h, b, d, y) by {
        let n = lemma_place(b, a, i);
        assert(sent_with(h, b[n], d, y));
    }
    assert forall|i: int, d: Seq<u8>, y: Addr| 0 <= i < b.len() && #[trigger] sent_with(h, b[i], d, y) implies went_to(h, a, d, y) by {
        let n = lemma_place(a, b, i);
        assert(sent_with(h, a[n], d, y));
    }
    assert forall|y: Addr, z: Addr| #[trigger] one_id(h, a, y, z) implies one_id(h, b, y, z) by {
        lemma_one_strip(h, a, b, y, z);
    }
    reveal(same_talk);
}

proof fn lemma_mere_folds(h: Seq<Ev>, g: Seq<Act>, n: int)
    requires
        0 <= n <= g.len(),
        mere(g, n),
    ensures
        frames_out(h, g) == frames_out(h, g.take(n)),
        addrs(h, g) == addrs(h, g.take(n)),
    decreases g.len(),
{
    if n == g.len() {
        assert(g.take(n) =~= g);
    } else {
        let d = g.drop_last();
        assert(!(g[g.len() - 1] is Opened) && !(g[g.len() - 1] is Sent) && !(g[g.len() - 1] is Dropped));
        assert(d.take(n) =~= g.take(n));
        assert forall|i: int| n <= i < d.len() implies !((#[trigger] d[i]) is Opened) && !(d[i] is Lapsed) && !(d[i] is Dropped) && !(d[i] is Sent) by {
            assert(d[i] == g[i]);
        }
        lemma_mere_folds(h, d, n);
        assert(frames_out(h, d) + Seq::<Fr>::empty() =~= frames_out(h, d));
    }
}

/// Up to the last packet, and with the acts of the unit that came after it.
#[verifier::spinoff_prover]
pub proof fn lemma_talk_mere(h: Seq<Ev>, g: Seq<Act>, n: int)
    requires
        0 < n <= g.len(),
        mere(g, n),
    ensures
        same_talk(h, g, g.take(n)),
{
    let b = g.take(n);
    lemma_mere_in(h, g, n);
    lemma_mere_folds(h, g, n);
    assert forall|i: int, d: Seq<u8>, y: Addr| 0 <= i < g.len() && #[trigger] sent_with(h, g[i], d, y) implies went_to(h, b, d, y) by {
        assert(g[i] is Sent);
        assert(sent_with(h, b[i], d, y));
    }
    assert forall|i: int, d: Seq<u8>, y: Addr| 0 <= i < b.len() && #[trigger] sent_with(h, b[i], d, y) implies went_to(h, g, d, y) by {
        assert(sent_with(h, g[i], d, y));
    }
    assert forall|y: Addr, z: Addr| #[trigger] one_id(h, g, y, z) implies one_id(h, b, y, z) by {
        let (u, v) = choose|u: int, v: int| #![trigger g[u]->Opened_p, g[v]->Opened_p] 0 <= u < g.len() && 0 <= v < g.len() && g[u] is Opened && g[v] is Opened
            && ev_peer(h[g[u]->Opened_at]) == y && ev_peer(h[g[v]->Opened_at]) == z && g[u]->Opened_p.dcid == g[v]->Opened_p.dcid;
        assert(b[u] == g[u] && b[v] == g[v]);
        assert(b[u]->Opened_p.dcid == b[v]->Opened_p.dcid);
    }
    reveal(same_talk);
}

} // verus!
