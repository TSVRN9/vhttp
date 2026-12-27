//! RFC 9000 §9.5 over the history of sends: a peer CID went to two destination addresses only where the peer
//! had itself used one of our CIDs from both (its MAY: NAT rebinding). Stated over the log of datagrams sent and two
//! per-path histories (`SpecPath::dcids`, `SpecPath::peer_dcids`), which outlive the state they record. An evicted
//! path keeps both (`Paths::ever`, `Paths::path`) and its ID is never used again (`Paths::fresh_id`), so a `PathId`
//! names one remote address for the connection's life.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_view::SpecConn;
use crate::datagram::PathId;
use crate::path::Paths;

verus! {

/// Path `q` was given the peer CID `c` to send with, now or before.
pub open spec fn cid_held(ps: Paths, q: PathId, c: Seq<u8>) -> bool {
    ps.ever(q) && ps.path(q).dcids.contains(c)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Due to network changes outside
//# the control of its peer, an endpoint might receive packets from a new
//# source address with the same Destination Connection ID field value, in
//# which case it MAY continue to use the current connection ID with the
//# new remote address while still sending from the same local address.
/// The peer sent authentic packets to one CID of ours from both `p` and `q`.
pub open spec fn cid_rebound(ps: Paths, p: PathId, q: PathId) -> bool {
    exists|x: Seq<u8>| #[trigger] ps.path(p).peer_dcids.contains(x) && ps.path(q).peer_dcids.contains(x)
}

/// `ch` leads from `p` to `q` through paths that held `c`, the peer having used one CID of ours on each two neighbours.
pub open spec fn cid_chain(ps: Paths, c: Seq<u8>, ch: Seq<PathId>, p: PathId, q: PathId) -> bool {
    &&& ch.len() > 0
    &&& ch[0] == p
    &&& ch.last() == q
    &&& forall|k: int| 0 <= k < ch.len() ==> cid_held(ps, #[trigger] ch[k], c)
    &&& forall|k: int, m: int| 0 <= k && m == k + 1 && m < ch.len() ==> cid_rebound(ps, #[trigger] ch[k], #[trigger] ch[m])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
//# As a trivial example, this means the same connection ID
//# MUST NOT be issued more than once on the same connection.
/// The peer issued `c` under one sequence number (its duty; we keep only the active CIDs, so a repeat of a retired one
/// is not detected). Of `c` alone: a peer that repeats some other CID takes nothing from what is said of `c`.
pub open spec fn cid_once(rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>, c: Seq<u8>) -> bool {
    forall|s: u64, t: u64| #[trigger] rc.dom().contains(s) && #[trigger] rc.dom().contains(t) && rc[s].0 == c && rc[t].0 == c
        ==> s == t
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# An endpoint that selects a zero-length connection ID during the
//# handshake cannot issue a new connection ID.  A zero-length
//# Destination Connection ID field is used in all packets sent toward
//# such an endpoint over any network path.
/// §9.5 holds of `c`: the peer issued it once, and it is not the zero-length ID, which goes to every address of the peer that chose it.
pub open spec fn cid_tied(rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>, c: Seq<u8>) -> bool {
    c.len() > 0 && cid_once(rc, c)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
//# more than one destination address.
/// §9.5 over every pair of packets ever sent, in any space: two datagrams to different addresses carry one Destination
/// Connection ID, one the peer issued once and not the zero-length one (`cid_tied`), only if the peer's own reuse of a CID of ours leads from one address to
/// the other. More than one step
/// is the MAY applied again: the peer moves from A to B under one CID, then from B to C under another. A conjunct of
/// `conn_inv` (`ConnApi::lemma_wf`), so it holds after every call: the evidence for a reuse is there when it is sent.
#[verifier::opaque]
pub open spec fn cid_reuse_ok(v: SpecConn) -> bool {
    forall|i: int, a: int, j: int, b: int|
        0 <= i < v.out_log.len() && 0 <= a < v.out_log[i].packets.len() && 0 <= j < v.out_log.len() && 0 <= b
            < v.out_log[j].packets.len() && (#[trigger] v.out_log[i].packets[a]).dcid == (
        #[trigger] v.out_log[j].packets[b]).dcid && cid_tied(v.cids.peer_cids.received_cids(), v.out_log[i].packets[a].dcid)
            ==> v.out_log[i].path == v.out_log[j].path || exists|ch: Seq<PathId>| #[trigger]
            cid_chain(v.paths.paths, v.out_log[i].packets[a].dcid, ch, v.out_log[i].path, v.out_log[j].path)
}

/// `cid_reuse_ok` in use, and its non-vacuity: once a packet went to `p` under a CID, none went under it to another
/// address, unless the peer used one of our CIDs on `p` and on some other path.
pub proof fn lemma_cid_reuse_rejects(v: SpecConn, i: int, a: int, j: int, b: int)
    requires
        v.out_log[i].packets[a].dcid.len() > 0,
        cid_once(v.cids.peer_cids.received_cids(), v.out_log[i].packets[a].dcid),
        0 <= i < v.out_log.len(),
        0 <= a < v.out_log[i].packets.len(),
        0 <= j < v.out_log.len(),
        0 <= b < v.out_log[j].packets.len(),
        v.out_log[i].path != v.out_log[j].path,
        v.out_log[i].packets[a].dcid == v.out_log[j].packets[b].dcid,
        forall|r: PathId| r != v.out_log[i].path ==> !#[trigger] cid_rebound(v.paths.paths, v.out_log[i].path, r),
    ensures
        !cid_reuse_ok(v),
{
    reveal(cid_reuse_ok);
    if cid_reuse_ok(v) {
        let (p, q, c) = (v.out_log[i].path, v.out_log[j].path, v.out_log[i].packets[a].dcid);
        let ch = choose|ch: Seq<PathId>| #[trigger] cid_chain(v.paths.paths, c, ch, p, q);
        lemma_chain_leaves(v.paths.paths, c, ch, p, q);
    }
}

/// A chain between two paths has a step that leaves the first.
proof fn lemma_chain_leaves(ps: Paths, c: Seq<u8>, ch: Seq<PathId>, p: PathId, q: PathId)
    requires
        cid_chain(ps, c, ch, p, q),
        p != q,
    ensures
        exists|r: PathId| r != p && #[trigger] cid_rebound(ps, p, r),
    decreases ch.len(),
{
    assert(ch.len() >= 2);
    assert(cid_rebound(ps, ch[0], ch[1]));
    if ch[1] == p {
        let t = ch.skip(1);
        assert forall|k: int| 0 <= k < t.len() implies cid_held(ps, #[trigger] t[k], c) by {
            assert(t[k] == ch[k + 1]);
        }
        assert forall|k: int, m: int| 0 <= k && m == k + 1 && m < t.len() implies cid_rebound(ps, #[trigger] t[k], #[trigger] t[m]) by {
            assert(t[k] == ch[k + 1] && t[m] == ch[m + 1]);
        }
        lemma_chain_leaves(ps, c, t, p, q);
    }
}

// ---- The invariant behind it, over the state the connection holds.

/// Some step of the peer's reuse crosses the border of `s` between paths that held `c`.
pub open spec fn cid_crossing(ps: Paths, c: Seq<u8>, s: spec_fn(PathId) -> bool) -> bool {
    exists|u: PathId, w: PathId| #![trigger cid_held(ps, u, c), cid_held(ps, w, c)]
        cid_held(ps, u, c) && cid_held(ps, w, c) && s(u) && !s(w) && cid_rebound(ps, u, w)
}

/// `s` parts two paths that held `c`.
pub open spec fn cid_parted(ps: Paths, c: Seq<u8>, s: spec_fn(PathId) -> bool, p: PathId, q: PathId) -> bool {
    cid_held(ps, p, c) && cid_held(ps, q, c) && s(p) && !s(q)
}

/// The paths that ever held `c` are joined by the peer's reuse: no set of paths parts them without a crossing step.
#[verifier::opaque]
pub open spec fn cid_joined(ps: Paths, c: Seq<u8>) -> bool {
    forall|s: spec_fn(PathId) -> bool, p: PathId, q: PathId| #[trigger] cid_parted(ps, c, s, p, q) ==> cid_crossing(ps, c, s)
}

/// Joined paths have a chain between them: the paths a chain from `p` reaches are a set no step leaves.
pub proof fn lemma_joined_chain(ps: Paths, c: Seq<u8>, p: PathId, q: PathId)
    requires
        cid_joined(ps, c),
        cid_held(ps, p, c),
        cid_held(ps, q, c),
    ensures
        exists|ch: Seq<PathId>| #[trigger] cid_chain(ps, c, ch, p, q),
{
    reveal(cid_joined);
    let s = |r: PathId| exists|ch: Seq<PathId>| #[trigger] cid_chain(ps, c, ch, p, r);
    assert(cid_chain(ps, c, seq![p], p, p));
    assert(s(p));
    if !s(q) {
        assert(cid_parted(ps, c, s, p, q));
        let (u, w) = choose|u: PathId, w: PathId| #![trigger cid_held(ps, u, c), cid_held(ps, w, c)]
            cid_held(ps, u, c) && cid_held(ps, w, c) && s(u) && !s(w) && cid_rebound(ps, u, w);
        let ch = choose|ch: Seq<PathId>| #[trigger] cid_chain(ps, c, ch, p, u);
        let t = ch.push(w);
        assert forall|k: int| 0 <= k < t.len() implies cid_held(ps, #[trigger] t[k], c) by {
            if k < ch.len() {
                assert(t[k] == ch[k]);
            }
        }
        assert forall|k: int, m: int| 0 <= k && m == k + 1 && m < t.len() implies cid_rebound(ps, #[trigger] t[k], #[trigger] t[m]) by {
            assert(t[k] == ch[k]);
            if m < ch.len() {
                assert(t[m] == ch[m]);
            } else {
                assert(ch[k] == ch.last());
            }
        }
        assert(cid_chain(ps, c, t, p, w));
        assert(false);
    }
}

// ---- Where the client's IDs are, for a server that has run out of them.

/// Path `r` sends with `c` now.
pub open spec fn cid_at(ps: Paths, r: PathId, c: Seq<u8>) -> bool {
    ps.has(r) && ps.path(r).dcid == Some(c)
}

/// While the connection is open: the active path of several has an ID; each packet went under an ID its path was
/// given, or the zero-length one, and each path's own was given to it; the paths that were given one ID are joined by the client's reuse of ours; and an active ID marked used is some path's now. The last two of an ID the
/// client issued once, and not the zero-length one. So a path that lacks an ID while none is unused lacks it because each is another path's.
#[verifier::opaque]
pub open spec fn ids_home(v: SpecConn) -> bool {
    let (ps, e, rc) = (v.paths.paths, v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids());
    v.lc.lc.phase_spec() is Open ==> {
        &&& forall|q: PathId| #[trigger] ps.has(q) && q != ps.active_spec() ==> ps.path(ps.active_spec()).dcid is Some
        &&& forall|i: int, j: int|
            0 <= i < v.out_log.len() && 0 <= j < v.out_log[i].packets.len() && (#[trigger] v.out_log[i].packets[j]).dcid.len() > 0 ==> cid_held(
                ps,
                v.out_log[i].path,
                v.out_log[i].packets[j].dcid,
            )
        &&& forall|q: PathId, c: Seq<u8>| #[trigger] cid_at(ps, q, c) ==> cid_held(ps, q, c)
        &&& forall|c: Seq<u8>| cid_tied(rc, c) ==> #[trigger] cid_joined(ps, c)
        &&& forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).3 && cid_tied(rc, e[i].1@) ==> exists|r: PathId| #[trigger] cid_at(ps, r, e[i].1@)
        &&& forall|q: PathId, i: int| 0 <= i < e.len() && #[trigger] cid_held(ps, q, e[i].1@) && cid_tied(rc, e[i].1@) ==> exists|r: PathId| #[trigger] cid_at(ps, r, e[i].1@)
    }
}

} // verus!
