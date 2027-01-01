//! §9.5 over the history of sends: the invariant behind `api_spec::cid_hist::cid_reuse_ok`, and its upkeep.
//! `parts::wf_hist` ties each path's history of CIDs to the peer's CIDs; `wf_log_paths` ties the log to the histories.
use super::*;
use crate::api_spec::cid_hist::*;
use crate::cid::PeerEntry;
#[cfg(verus_keep_ghost)]
use crate::api_spec::home_ids::*;
#[cfg(verus_keep_ghost)]
use crate::path::proven;
#[cfg(verus_keep_ghost)]
use crate::cid::{cids_step, entries_recv, entry_from};

verus! {

pub(crate) type CidRec = Map<u64, (Seq<u8>, Option<[u8; 16]>)>;

/// `b` keeps `a`'s paths and what each held and heard, and may add to either.
pub(crate) open spec fn cid_hist_grew(a: Paths, b: Paths) -> bool {
    &&& forall|q: PathId, x: Seq<u8>| #[trigger] cid_held(a, q, x) ==> cid_held(b, q, x)
    &&& forall|q: PathId, x: Seq<u8>| a.ever(q) && #[trigger] a.path(q).peer_dcids.contains(x) ==> b.path(q).peer_dcids.contains(x)
}

/// Path `q` takes `c`: unheld by another path before, or held by one the peer's reuse joins to `q`.
pub(super) proof fn lemma_joined_add(a: Paths, b: Paths, q: PathId, c: Seq<u8>, x: Seq<u8>)
    requires
        cid_joined(a, x),
        cid_hist_grew(a, b),
        forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(b, r, y) ==> cid_held(a, r, y) || r == q && y == c,
        x == c ==> (forall|r: PathId| #[trigger] cid_held(a, r, c) ==> r == q) || exists|r: PathId| #[trigger] cid_held(a, r, c)
            && cid_rebound(b, r, q),
    ensures
        cid_joined(b, x),
{
    reveal(cid_joined);
    assert forall|s: spec_fn(PathId) -> bool, p: PathId, z: PathId| #[trigger] cid_parted(b, x, s, p, z) implies cid_crossing(b, x, s) by {
        if cid_held(a, p, x) && cid_held(a, z, x) {
            lemma_crossing_grew(a, b, x, s, p, z);
        } else {
            // One of the two is `q`, newly given `c`.
            let o = if p == q { z } else { p };
            assert(x == c && cid_held(a, o, c) && o != q);
            let r = choose|r: PathId| #[trigger] cid_held(a, r, c) && cid_rebound(b, r, q);
            assert(cid_held(b, r, c) && cid_held(b, q, c));
            if s(r) == s(q) {
                if s(r) {
                    lemma_crossing_grew(a, b, x, s, r, o);
                } else {
                    lemma_crossing_grew(a, b, x, s, o, r);
                }
            } else {
                assert(cid_rebound(b, q, r));
            }
        }
    }
}

proof fn lemma_crossing_grew(a: Paths, b: Paths, x: Seq<u8>, s: spec_fn(PathId) -> bool, p: PathId, z: PathId)
    requires
        cid_joined(a, x),
        cid_hist_grew(a, b),
        cid_held(a, p, x),
        cid_held(a, z, x),
        s(p),
        !s(z),
    ensures
        cid_crossing(b, x, s),
{
    reveal(cid_joined);
    assert(cid_parted(a, x, s, p, z));
    let (u, w) = choose|u: PathId, w: PathId| #![trigger cid_held(a, u, x), cid_held(a, w, x)]
        cid_held(a, u, x) && cid_held(a, w, x) && s(u) && !s(w) && cid_rebound(a, u, w);
    let y = choose|y: Seq<u8>| #[trigger] a.path(u).peer_dcids.contains(y) && a.path(w).peer_dcids.contains(y);
    assert(b.path(u).peer_dcids.contains(y) && b.path(w).peer_dcids.contains(y));
    assert(cid_held(b, u, x) && cid_held(b, w, x) && cid_rebound(b, u, w));
}

/// Every packet of `d` goes under a CID its path was given.
pub(crate) open spec fn dgram_held(ps: Paths, d: SpecOutDatagram) -> bool {
    forall|i: int| 0 <= i < d.packets.len() ==> cid_held(ps, d.path, (#[trigger] d.packets[i]).dcid)
}

/// No packet of `d` went under the ID its path holds alone and has sent nothing on, unless the path had that ID before (only a peer that gave it twice).
pub(crate) open spec fn dgram_spent(ps: Paths, d: SpecOutDatagram) -> bool {
    ps.path(d.path).lone ==> forall|i: int| 0 <= i < d.packets.len() && ps.path(d.path).dcid == Some((#[trigger] d.packets[i]).dcid)
        ==> ps.path(d.path).dcids.drop_last().contains(d.packets[i].dcid)
}

/// Some path sends with `c` now.
pub(crate) open spec fn cid_in_use(ps: Paths, c: Seq<u8>) -> bool {
    exists|r: PathId| #[trigger] ps.has(r) && ps.path(r).dcid == Some(c)
}

/// `c` may be given to `q`: a CID the peer gave us, and if the peer issued it once (§5.1) and it is not the zero-length one, one no other path held, or one
/// held by a path from which the peer's reuse leads to `q`.
pub(crate) open spec fn cid_grant_ok(ps: Paths, e: Seq<PeerEntry>, rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>, q: PathId, c: Seq<u8>) -> bool {
    ||| exists|r: PathId| #[trigger] cid_held(ps, r, c) && cid_rebound(ps, r, q)
    ||| crate::cid::peer_has_cid(e, c) && (cid_tied(rc, c) ==> forall|r: PathId| #[trigger] cid_held(ps, r, c) ==> r == q)
}


/// `c` was issued to us.
pub(crate) open spec fn cid_known(rc: CidRec, c: Seq<u8>) -> bool {
    exists|s: u64| #[trigger] rc.dom().contains(s) && rc[s].0 == c
}

/// While the connection may still send: a path's DCID is in its history, every CID in a history is the peer's, and one
/// still active that some path ever held is used and in use. So a CID no path sends with now either never was sent
/// with, or is retired and never given again.
pub(crate) open spec fn hist_open(ps: Paths, e: Seq<PeerEntry>, rc: CidRec) -> bool {
    &&& forall|q: PathId| #[trigger] ps.has(q) ==> (ps.path(q).dcid matches Some(c) ==> cid_held(ps, q, c))
    &&& forall|q: PathId, c: Seq<u8>| #[trigger] cid_held(ps, q, c) ==> cid_known(rc, c)
    &&& forall|q: PathId, i: int|
        0 <= i < e.len() && #[trigger] cid_held(ps, q, e[i].1@) && cid_tied(rc, e[i].1@) ==> e[i].3 && cid_in_use(ps, e[i].1@)
    // The zero-length ID too stays with a path: `home_ids` of it (`lemma_home_paths`).
    &&& forall|q: PathId, i: int|
        0 <= i < e.len() && #[trigger] cid_held(ps, q, e[i].1@) && cid_once(rc, e[i].1@) ==> cid_in_use(ps, e[i].1@)
    // A `lone` path's ID was never another path's, nor its own before.
    &&& forall|q: PathId| #[trigger] ps.has(q) && ps.path(q).lone ==> (ps.path(q).dcid matches Some(c) ==> (cid_tied(rc, c)
        ==> !ps.path(q).dcids.drop_last().contains(c)))
    // .. and a `lone` one's live ID, which several paths may share (§9.5), is still with every path that was given it: so if each of
    // its holders is `lone`, nothing went under it anywhere.
    &&& forall|q: PathId, r: PathId| #[trigger] ps.has(q) && ps.path(q).lone && (ps.path(q).dcid matches Some(c) && cid_tied(rc, c)
        && peer_has_cid(e, c) && #[trigger] cid_held(ps, r, ps.path(q).dcid->0)) ==> ps.has(r) && ps.path(r).dcid == ps.path(q).dcid
}

/// A live ID that `q` leaves is no other path's `lone` one.
pub(crate) open spec fn leaves_none_lone(ps: Paths, e: Seq<PeerEntry>, q: PathId) -> bool {
    ps.path(q).dcid matches Some(x) ==> x.len() > 0 && peer_has_cid(e, x) ==> forall|p: PathId|
        #[trigger] ps.has(p) && p != q && ps.path(p).dcid == Some(x) ==> !ps.path(p).lone
}

/// `cid_joined` of an ID whose holders and whose paths' peer CIDs are as they were.
pub(super) proof fn lemma_joined_same(a: Paths, b: Paths, x: Seq<u8>)
    requires
        cid_joined(a, x),
        forall|r: PathId| #[trigger] cid_held(b, r, x) <==> cid_held(a, r, x),
        forall|r: PathId| #[trigger] b.ever(r) == a.ever(r),
        forall|r: PathId| #[trigger] b.path(r).peer_dcids == a.path(r).peer_dcids,
    ensures
        cid_joined(b, x),
{
    reveal(cid_joined);
    assert forall|s: spec_fn(PathId) -> bool, p: PathId, z: PathId| #[trigger] cid_parted(b, x, s, p, z) implies cid_crossing(b, x, s) by {
        assert(cid_parted(a, x, s, p, z));
        let (u, w) = choose|u: PathId, w: PathId| #![trigger cid_held(a, u, x), cid_held(a, w, x)]
            cid_held(a, u, x) && cid_held(a, w, x) && s(u) && !s(w) && cid_rebound(a, u, w);
        assert(cid_held(b, u, x) && cid_held(b, w, x));
        assert(b.path(u).peer_dcids == a.path(u).peer_dcids && b.path(w).peer_dcids == a.path(w).peer_dcids);
        assert(cid_rebound(b, u, w));
    }
}

/// `b` is `a`, but that each path that sent with `c` sends with no ID.
pub(super) open spec fn all_left(a: Paths, b: Paths, c: Seq<u8>) -> bool {
    &&& forall|r: PathId| #[trigger] b.has(r) == a.has(r)
    &&& forall|r: PathId| #[trigger] a.has(r) && a.path(r).dcid == Some(c) ==> b.path(r).dcid is None && !b.path(r).lone
    &&& forall|r: PathId| !(a.has(r) && a.path(r).dcid == Some(c)) ==> #[trigger] b.path(r) == a.path(r)
}

/// `hist_open` once every path that sent with `c` gave it up: tied, no path has it in its history then.
pub(super) proof fn lemma_forgot_open(a: Paths, b: Paths, e: Seq<PeerEntry>, rc: CidRec, c: Seq<u8>)
    requires
        hist_open(a, e, rc),
        all_left(a, b, c),
        forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(b, r, y) ==> cid_held(a, r, y),
        forall|r: PathId, y: Seq<u8>| y != c && #[trigger] cid_held(a, r, y) ==> cid_held(b, r, y),
        cid_tied(rc, c) ==> forall|r: PathId| !#[trigger] cid_held(b, r, c),
        // untied: an ID given under two numbers, or empty, which `hist_open` says nothing of but by `cid_once`
        cid_once(rc, c) ==> cid_tied(rc, c),
    ensures
        hist_open(b, e, rc),
{
    assert forall|r: PathId| #[trigger] b.has(r) implies (b.path(r).dcid matches Some(y) ==> cid_held(b, r, y)) by {
        assert(a.has(r));
    }
    assert forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(b, r, y) implies cid_known(rc, y) by {
        assert(cid_held(a, r, y));
    }
    assert forall|r: PathId, i: int| 0 <= i < e.len() && #[trigger] cid_held(b, r, e[i].1@) && cid_tied(rc, e[i].1@) implies e[i].3 && cid_in_use(b, e[i].1@) by {
        let y = e[i].1@;
        assert(y != c);
        assert(cid_held(a, r, e[i].1@));
        let u = choose|u: PathId| #[trigger] a.has(u) && a.path(u).dcid == Some(y);
        assert(b.has(u));
    }
    assert forall|r: PathId, i: int| 0 <= i < e.len() && #[trigger] cid_held(b, r, e[i].1@) && cid_once(rc, e[i].1@) implies cid_in_use(b, e[i].1@) by {
        let y = e[i].1@;
        assert(y != c);
        assert(cid_held(a, r, e[i].1@));
        let u = choose|u: PathId| #[trigger] a.has(u) && a.path(u).dcid == Some(y);
        assert(b.has(u));
    }
    assert forall|p: PathId| #[trigger] b.has(p) && b.path(p).lone implies (b.path(p).dcid matches Some(y) ==> (cid_tied(rc, y)
        ==> !b.path(p).dcids.drop_last().contains(y))) by {
        assert(a.has(p));
    }
    assert forall|p: PathId, r: PathId| #[trigger] b.has(p) && b.path(p).lone && (b.path(p).dcid matches Some(y) && cid_tied(rc, y)
        && peer_has_cid(e, y) && #[trigger] cid_held(b, r, b.path(p).dcid->0)) implies b.has(r) && b.path(r).dcid == b.path(p).dcid by {
        assert(a.has(p));
        let y = b.path(p).dcid->0;
        assert(cid_held(a, r, y));
        assert(a.has(r) && a.path(r).dcid == Some(y));
    }
}

/// `home_ids` once every path that sent with `c` gave it up.
pub(super) proof fn lemma_forgot_home(a: Paths, b: Paths, e: Seq<PeerEntry>, rc: CidRec, h: PathId, c: Seq<u8>)
    requires
        hist_open(a, e, rc),
        home_ids(a, e, rc, h),
        a.has(h),
        all_left(a, b, c),
        forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(b, r, y) ==> cid_held(a, r, y),
        cid_tied(rc, c) ==> forall|r: PathId| !#[trigger] cid_held(b, r, c),
        cid_once(rc, c) ==> cid_tied(rc, c),
        by_handshake(b, h) == by_handshake(a, h),
        forall|r: PathId| #[trigger] a.has(r) && proven(a.path(r)) ==> proven(b.path(r)),
    ensures
        home_ids(b, e, rc, h),
{
    if by_handshake(b, h) {
        assert forall|i: int| 0 <= i < e.len() && #[trigger] cid_held(b, h, e[i].1@) && cid_once(rc, e[i].1@) implies with_proven(b, e[i].1@) by {
            let y = e[i].1@;
            assert(y != c);
            assert(cid_held(a, h, e[i].1@));
            assert(with_proven(a, y));
            let u = choose|u: PathId| #[trigger] a.has(u) && proven(a.path(u)) && a.path(u).dcid == Some(y);
            assert(b.has(u));
        }
    }
}

/// The histories survive the close: `wf_hist` only weakens (as `lemma_crx_ok_closed`).
pub(crate) broadcast proof fn lemma_hist_closed(ps: Paths, e: Seq<PeerEntry>, rc: CidRec, h: PathId, c: Seq<u8>)
    ensures
        parts::wf_hist(ps, e, rc, false, h, c) ==> #[trigger] parts::wf_hist(ps, e, rc, true, h, c),
{
    reveal(parts::wf_hist);
}

/// `used_held` as histories grow, or the connection closes.
pub(super) proof fn lemma_used_grew(a: Paths, b: Paths, e: Seq<PeerEntry>, cur: u64, c0: bool, c1: bool, spare: Option<Seq<u8>>)
    requires
        parts::used_held(a, e, cur, c0, spare),
        !c1 ==> !c0 && forall|q: PathId, x: Seq<u8>| #[trigger] cid_held(a, q, x) ==> cid_held(b, q, x),
    ensures
        parts::used_held(b, e, cur, c1, spare),
{
    reveal(parts::used_all);
    if !c1 {
        assert forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).3 && e[i].0 != cur && spare != Some(e[i].1@) implies crate::api_spec::p10a::given_once(b, e[i].1@) by {
            let q = choose|q: PathId| #[trigger] cid_held(a, q, e[i].1@);
            assert(cid_held(b, q, e[i].1@));
        }
    }
}

/// An ID may be left aside.
pub(super) proof fn lemma_used_spare(ps: Paths, e: Seq<PeerEntry>, cur: u64, closed: bool, x: Option<Seq<u8>>)
    requires
        parts::used_held(ps, e, cur, closed, None),
    ensures
        parts::used_held(ps, e, cur, closed, x),
{
    reveal(parts::used_all);
}

/// The ID left aside was given.
pub(super) proof fn lemma_used_given(ps: Paths, e: Seq<PeerEntry>, cur: u64, closed: bool, x: Option<Seq<u8>>)
    requires
        parts::used_held(ps, e, cur, closed, x),
        !closed ==> (x matches Some(c) ==> crate::api_spec::p10a::given_once(ps, c)),
    ensures
        parts::used_held(ps, e, cur, closed, None),
{
    reveal(parts::used_all);
}

/// The table moved: each ID it newly asks a path for was asked for before.
pub(super) proof fn lemma_used_step(ps: Paths, e0: Seq<PeerEntry>, cur0: u64, e1: Seq<PeerEntry>, cur1: u64, closed: bool, x: Option<Seq<u8>>)
    requires
        parts::used_held(ps, e0, cur0, closed, None),
        forall|j: int| 0 <= j < e1.len() && (#[trigger] e1[j]).3 && e1[j].0 != cur1 && x != Some(e1[j].1@) ==> exists|i: int|
            0 <= i < e0.len() && (#[trigger] e0[i]).1@ == e1[j].1@ && e0[i].3 && e0[i].0 != cur0,
    ensures
        parts::used_held(ps, e1, cur1, closed, x),
{
    reveal(parts::used_all);
    if !closed {
        assert forall|j: int| 0 <= j < e1.len() && (#[trigger] e1[j]).3 && e1[j].0 != cur1 && x != Some(e1[j].1@) implies crate::api_spec::p10a::given_once(ps, e1[j].1@) by {
            let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).1@ == e1[j].1@ && e0[i].3 && e0[i].0 != cur0;
        }
    }
}

/// `b` is `a`, perhaps with paths added that hold and heard nothing, and each old path with its DCIDs kept and its peer
/// CIDs kept or added to.
pub(crate) open spec fn hist_kept(a: Paths, b: Paths) -> bool {
    &&& forall|q: PathId| #[trigger] a.has(q) ==> b.has(q)
    &&& forall|q: PathId| #[trigger] a.ever(q) ==> b.ever(q)
    &&& forall|q: PathId| #[trigger] b.has(q) ==> a.has(q) || !a.ever(q)
    &&& forall|q: PathId| #[trigger] b.ever(q) ==> if a.ever(q) {
        &&& b.path(q).dcid == a.path(q).dcid
        &&& b.path(q).dcids == a.path(q).dcids
        &&& forall|x: Seq<u8>| #[trigger] a.path(q).peer_dcids.contains(x) ==> b.path(q).peer_dcids.contains(x)
        &&& b.path(q).lone ==> a.path(q).lone
    } else {
        b.path(q).dcid is None && b.path(q).dcids.len() == 0
    }
}

/// `b` keeps `a`'s proven paths so, and has a Handshake packet's validation of `h` only if `a` does, or `a` has no other path.
pub(crate) open spec fn proof_kept(a: Paths, b: Paths, h: PathId) -> bool {
    &&& forall|q: PathId| #[trigger] a.has(q) && proven(a.path(q)) ==> proven(b.path(q))
    &&& by_handshake(b, h) ==> by_handshake(a, h) || proven(b.path(h)) && forall|q: PathId| #[trigger] a.has(q) ==> q == h
}

/// No path changed, `proof_kept`.
pub(super) proof fn lemma_proof_same(a: Paths, b: Paths, h: PathId)
    requires
        forall|q: PathId| #[trigger] b.path(q) == a.path(q),
        b.ids() == a.ids(),
    ensures
        proof_kept(a, b, h),
{
    assert(b.has(h) == a.has(h) && b.path(h) == a.path(h));
}

/// No path changed but `lone`, `proof_kept`.
pub(super) proof fn lemma_proof_same_but_lone(a: Paths, b: Paths, h: PathId)
    requires
        forall|q: PathId| crate::path::lone_off(a.path(q), #[trigger] b.path(q)),
        b.ids() == a.ids(),
    ensures
        proof_kept(a, b, h),
{
    assert(crate::path::lone_off(a.path(h), b.path(h)));
    assert(b.has(h) == a.has(h));
    assert forall|q: PathId| #[trigger] a.has(q) && proven(a.path(q)) implies proven(b.path(q)) by {
        assert(crate::path::lone_off(a.path(q), b.path(q)));
    }
    assert(by_handshake(b, h) == by_handshake(a, h));
}

/// Path `id` went on with the events `u`: `proof_kept`, if the handshake's validation is not one, or `id` is all there is.
pub(super) proof fn lemma_proof_on(a: Paths, b: Paths, id: PathId, u: Seq<AmpEv>, h: PathId)
    requires
        kept(a, b, id),
        a.wf() && b.wf(),
        a.has(id),
        b.amp_trace(id) == a.amp_trace(id) + u,
        (forall|i: int| 0 <= i < u.len() ==> !(#[trigger] u[i] is Validated)) || id == h && forall|q: PathId| #[trigger] a.has(q) ==> q == h,
    ensures
        proof_kept(a, b, h),
{
    a.lemma_wf();
    b.lemma_wf();
    assert(b.has(id));
    assert(path_ok(a.path(id)) && path_ok(b.path(id)));
    let t = a.amp_trace(id);
    lemma_run_on(t, u);
    lemma_proven(b.path(id));
    reveal(crate::api_spec::path_run::path_ran);
}

/// One event, `e`.
pub(super) proof fn lemma_proof_event(a: Paths, b: Paths, id: PathId, e: AmpEv, h: PathId)
    requires
        kept(a, b, id),
        a.wf() && b.wf(),
        a.has(id),
        b.amp_trace(id) == a.amp_trace(id).push(e),
        e is Validated ==> id == h && forall|q: PathId| #[trigger] a.has(q) ==> q == h,
    ensures
        proof_kept(a, b, h),
{
    let u = seq![e];
    assert(a.amp_trace(id).push(e) =~= a.amp_trace(id) + u);
    lemma_proof_on(a, b, id, u, h);
}

/// An edit of one path's IDs keeps `proof_kept`.
pub(super) proof fn lemma_proof_on_dcid(a: Paths, b: Paths, id: PathId, h: PathId)
    requires
        kept(a, b, id),
        a.has(id),
        b.path(id).state == a.path(id).state,
        b.path(id).amp_trace == a.path(id).amp_trace,
        b.path(id).budget == a.path(id).budget,
        b.path(id).mtu_ok == a.path(id).mtu_ok,
        b.path(id).mtu_failed == a.path(id).mtu_failed,
    ensures
        proof_kept(a, b, h),
        by_handshake(b, h) == by_handshake(a, h),
{
    assert(b.has(h) == a.has(h));
    assert forall|q: PathId| #[trigger] a.has(q) && proven(a.path(q)) implies proven(b.path(q)) by {
        if q != id {
            assert(b.path(q) == a.path(q));
        }
    }
    assert(by_handshake(b, h) == by_handshake(a, h));
}

/// `home_ids` over a move of the paths that moves no DCID.
proof fn lemma_home_paths(a: Paths, b: Paths, e: Seq<PeerEntry>, rc: CidRec, h: PathId)
    requires
        hist_open(a, e, rc),
        home_ids(a, e, rc, h),
        hist_kept(a, b),
        proof_kept(a, b, h),
        a.has(h),
    ensures
        home_ids(b, e, rc, h),
{
    if by_handshake(b, h) {
        assert forall|i: int| 0 <= i < e.len() && #[trigger] cid_held(b, h, e[i].1@) && cid_once(rc, e[i].1@) implies with_proven(b, e[i].1@) by {
            let x = e[i].1@;
            assert(a.ever(h) && b.ever(h));
            assert(cid_held(a, h, x));
            let r = if by_handshake(a, h) {
                assert(with_proven(a, x));
                choose|r: PathId| #[trigger] a.has(r) && proven(a.path(r)) && a.path(r).dcid == Some(x)
            } else {
                assert(cid_in_use(a, x));
                choose|r: PathId| #[trigger] a.has(r) && a.path(r).dcid == Some(x)
            };
            assert(a.ever(r) && b.ever(r));
            assert(b.has(r));
        }
    }
}

/// The paths moved, no DCID did.
pub(super) proof fn lemma_hist_paths(a: Paths, b: Paths, e: Seq<PeerEntry>, rc: CidRec, closed: bool, h: PathId, c: Seq<u8>, cur: u64)
    requires
        parts::wf_hist(a, e, rc, closed, h, c),
        parts::used_held(a, e, cur, closed, None),
        hist_kept(a, b),
        !closed ==> proof_kept(a, b, h) && a.has(h),
    ensures
        parts::wf_hist(b, e, rc, closed, h, c),
        parts::used_held(b, e, cur, closed, None),
{
    reveal(parts::wf_hist);
    assert forall|q: PathId, x: Seq<u8>| #[trigger] cid_held(b, q, x) implies cid_held(a, q, x) by {
        assert(b.ever(q));
    }
    assert forall|q: PathId, x: Seq<u8>| #[trigger] cid_held(a, q, x) implies cid_held(b, q, x) by {
        assert(a.ever(q));
        assert(b.ever(q));
    }
    assert forall|q: PathId, x: Seq<u8>| a.ever(q) && #[trigger] a.path(q).peer_dcids.contains(x) implies b.path(q).peer_dcids.contains(x) by {
        assert(b.ever(q));
    }
    assert forall|x: Seq<u8>| cid_tied(rc, x) implies #[trigger] cid_joined(b, x) by {
        assert(cid_joined(a, x));
        reveal(cid_joined);
        assert forall|s: spec_fn(PathId) -> bool, p: PathId, z: PathId| #[trigger] cid_parted(b, x, s, p, z) implies cid_crossing(b, x, s) by {
            lemma_crossing_grew(a, b, x, s, p, z);
        }
    }
    assert forall|x: Seq<u8>| #[trigger] cid_in_use(a, x) implies cid_in_use(b, x) by {
        let r = choose|r: PathId| #[trigger] a.has(r) && a.path(r).dcid == Some(x);
        assert(b.has(r));
        assert(a.ever(r) && b.ever(r));
    }
    if !closed {
        assert(hist_open(a, e, rc));
        assert forall|q: PathId| #[trigger] b.has(q) implies (b.path(q).dcid matches Some(x) ==> cid_held(b, q, x)) by {
            assert(b.ever(q));
            if b.path(q).dcid is Some {
                assert(a.has(q));
                assert(cid_held(a, q, a.path(q).dcid->0));
            }
        }
        lemma_home_paths(a, b, e, rc, h);
    }
    lemma_used_grew(a, b, e, cur, closed, closed, None);
}

/// The peer's CIDs moved (`cids_step`), no path did.
pub(super) proof fn lemma_hist_cids(ps: Paths, e0: Seq<PeerEntry>, rc0: CidRec, e1: Seq<PeerEntry>, rc1: CidRec, closed: bool, h: PathId, c: Seq<u8>)
    requires
        parts::wf_hist(ps, e0, rc0, closed, h, c),
        cids_step(e0, rc0, e1, rc1),
        entries_recv(e1, rc1),
    ensures
        parts::wf_hist(ps, e1, rc1, closed, h, c),
{
    reveal(parts::wf_hist);
    reveal(cids_step);
    reveal(entries_recv);
    assert forall|x: Seq<u8>| #[trigger] cid_tied(rc1, x) implies cid_tied(rc0, x) by {
        assert forall|s: u64, t: u64| #[trigger] rc0.dom().contains(s) && #[trigger] rc0.dom().contains(t) && rc0[s].0 == x
            && rc0[t].0 == x implies s == t by {
            assert(rc1.dom().contains(s) && rc1.dom().contains(t));
        }
    }
    assert forall|x: Seq<u8>| cid_tied(rc1, x) implies #[trigger] cid_joined(ps, x) by {
        assert(cid_tied(rc0, x));
    }
    if !closed {
        assert forall|q: PathId, x: Seq<u8>| #[trigger] cid_held(ps, q, x) implies cid_known(rc1, x) by {
            assert(cid_known(rc0, x));
            let s = choose|s: u64| #[trigger] rc0.dom().contains(s) && rc0[s].0 == x;
            assert(rc1.dom().contains(s));
        }
        assert forall|q: PathId, j: int| 0 <= j < e1.len() && #[trigger] cid_held(ps, q, e1[j].1@) && cid_tied(rc1, e1[j].1@) implies e1[j].3
            && cid_in_use(ps, e1[j].1@) by {
            let x = e1[j].1@;
            assert(rc1.dom().contains(e1[j].0) && rc1[e1[j].0].0 == x);
            assert(cid_known(rc0, x));
            let s = choose|s: u64| #[trigger] rc0.dom().contains(s) && rc0[s].0 == x;
            assert(rc1.dom().contains(s) && rc1[s].0 == x);
            assert(s == e1[j].0);
            assert(entry_from(e0, e1[j]));
            let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).0 == e1[j].0 && e0[i].1@ == e1[j].1@
                && (e0[i].3 ==> e1[j].3);
            assert(cid_held(ps, q, e0[i].1@));
        }
        lemma_home_cids(ps, e0, rc0, e1, rc1, h);
    }
}

/// `home_ids` as the peer's CIDs move.
proof fn lemma_home_cids(ps: Paths, e0: Seq<PeerEntry>, rc0: CidRec, e1: Seq<PeerEntry>, rc1: CidRec, h: PathId)
    requires
        hist_open(ps, e0, rc0),
        home_ids(ps, e0, rc0, h),
        cids_step(e0, rc0, e1, rc1),
        entries_recv(e1, rc1),
        forall|x: Seq<u8>| #[trigger] cid_once(rc1, x) ==> cid_once(rc0, x),
    ensures
        home_ids(ps, e1, rc1, h),
{
    reveal(cids_step);
    reveal(entries_recv);
    if by_handshake(ps, h) {
        assert forall|j: int| 0 <= j < e1.len() && #[trigger] cid_held(ps, h, e1[j].1@) && cid_once(rc1, e1[j].1@) implies with_proven(ps, e1[j].1@) by {
            let x = e1[j].1@;
            assert(rc1.dom().contains(e1[j].0) && rc1[e1[j].0].0 == x);
            assert(cid_known(rc0, x));
            let s = choose|s: u64| #[trigger] rc0.dom().contains(s) && rc0[s].0 == x;
            assert(rc1.dom().contains(s) && rc1[s].0 == x);
            assert(s == e1[j].0);
            assert(entry_from(e0, e1[j]));
            let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).0 == e1[j].0 && e0[i].1@ == e1[j].1@
                && (e0[i].3 ==> e1[j].3);
            assert(cid_held(ps, h, e0[i].1@));
        }
    }
}

/// The log grew.
pub(super) proof fn lemma_went_push(e: Seq<PeerEntry>, log: Seq<SpecOutDatagram>, d: SpecOutDatagram, spin: bool)
    requires
        parts::wf_went(e, log, spin),
        forall|j: int|
            0 <= j < d.packets.len() && (#[trigger] d.packets[j]).kind is OneRtt ==> d.packets[j].spin == super::spin_for(spin, d.packets[j].dcid),
    ensures
        parts::wf_went(e, log.push(d), spin),
{
    reveal(parts::wf_went);
    super::lemma_spun_push(log, spin, d);
    assert forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).4 != 0 implies crate::cid_went::gone_under(log.push(d), e[i].1@) by {
        crate::cid_went::lemma_gone_more(log, d, e[i].1@);
    }
    assert forall|i: int, p: u64| 0 <= i < e.len() && #[trigger] crate::cid::sent_on(e[i].4, p) implies crate::cid_went::gone_on(log.push(d), e[i].1@, p) by {
        crate::cid_went::lemma_gone_on_more(log, d, e[i].1@, p);
    }
}

/// The IDs sent with after the peer's IDs moved.
pub(super) proof fn lemma_went_step(e0: Seq<PeerEntry>, rc0: CidRec, e1: Seq<PeerEntry>, rc1: CidRec, log: Seq<SpecOutDatagram>, spin: bool)
    requires
        parts::wf_went(e0, log, spin),
        cids_step(e0, rc0, e1, rc1),
    ensures
        parts::wf_went(e1, log, spin),
{
    reveal(parts::wf_went);
    reveal(cids_step);
    assert forall|j: int| 0 <= j < e1.len() && (#[trigger] e1[j]).4 != 0 implies crate::cid_went::gone_under(log, e1[j].1@) by {
        assert(entry_from(e0, e1[j]));
        let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).0 == e1[j].0 && e0[i].1@ == e1[j].1@ && (e0[i].3 ==> e1[j].3)
            && e1[j].4 == e0[i].4;
        assert(e0[i].4 != 0);
    }
    assert forall|j: int, p: u64| 0 <= j < e1.len() && #[trigger] crate::cid::sent_on(e1[j].4, p) implies crate::cid_went::gone_on(log, e1[j].1@, p) by {
        crate::cid_went::lemma_slot_bit(0, p, p);
        assert(e1[j].4 != 0);
        assert(entry_from(e0, e1[j]));
        let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).0 == e1[j].0 && e0[i].1@ == e1[j].1@ && (e0[i].3 ==> e1[j].3)
            && e1[j].4 == e0[i].4;
        assert(crate::cid::sent_on(e0[i].4, p));
    }
}

/// `use_next` marked one entry.
pub(super) proof fn lemma_step_marked(e0: Seq<PeerEntry>, e1: Seq<PeerEntry>, rc: CidRec, w: int)
    requires
        0 <= w < e0.len(),
        e1 == e0.update(w, (e0[w].0, e0[w].1, e0[w].2, true, e0[w].4)),
    ensures
        cids_step(e0, rc, e1, rc),
{
    reveal(cids_step);
    assert forall|j: int| 0 <= j < e1.len() implies entry_from(e0, #[trigger] e1[j]) by {
        assert(e0[j].0 == e1[j].0 && e0[j].1@ == e1[j].1@ && (e0[j].3 ==> e1[j].3) && e1[j].4 == e0[j].4);
    }
}

/// `q` may lose its DCID: no active CID's only holder, nor, if it is a proven path, the only proven one of an active CID.
pub(crate) open spec fn dcid_free(ps: Paths, e: Seq<PeerEntry>, q: PathId) -> bool {
    ps.path(q).dcid matches Some(x) ==> !peer_has_cid(e, x) || exists|r: PathId| r != q && #[trigger] ps.has(r) && ps.path(r).dcid == Some(x)
        && (proven(ps.path(q)) ==> proven(ps.path(r)))
}

/// `Paths::set_dcid` on `q`.
pub(super) proof fn lemma_hist_set(a: Paths, b: Paths, e: Seq<PeerEntry>, rc: CidRec, closed: bool, h: PathId, sc: Seq<u8>, q: PathId, d: Option<Seq<u8>>, cur: u64)
    requires
        parts::wf_hist(a, e, rc, closed, h, sc),
        parts::used_held(a, e, cur, closed, d),
        entries_recv(e, rc),
        a.has(q),
        kept(a, b, q),
        b.path(q) == crate::path::dcid_set(a.path(q), d, !closed),
        !closed ==> dcid_free(a, e, q) && leaves_none_lone(a, e, q),
        a.wf(),
        d matches Some(c) ==> closed || {
            &&& cid_grant_ok(a, e, rc, q, c)
            &&& forall|i: int| 0 <= i < e.len() && !(#[trigger] e[i]).3 ==> e[i].1@ != c
        },
    ensures
        parts::wf_hist(b, e, rc, closed, h, sc),
        parts::used_held(b, e, cur, closed, None),
        forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(a, r, y) ==> cid_held(b, r, y),
{
    reveal(parts::wf_hist);
    assert(by_handshake(a, q) ==> proven(a.path(q))) by {
        a.lemma_wf();
        lemma_proven(a.path(q));
    }
    let da = a.path(q).dcids;
    let db = b.path(q).dcids;
    assert forall|r: PathId| #[trigger] a.has(r) == b.has(r) by {}
    assert forall|r: PathId| #[trigger] a.ever(r) == b.ever(r) by {}
    if d is Some && !closed {
        assert(db == da.push(d->0));
        assert forall|y: Seq<u8>| #[trigger] db.contains(y) == (da.contains(y) || y == d->0) by {
            if da.contains(y) {
                let k = choose|k: int| 0 <= k < da.len() && da[k] == y;
                assert(db[k] == y);
            }
            assert(db[da.len() as int] == d->0);
        }
    }
    assert forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(b, r, y) implies cid_held(a, r, y) || (!closed && r == q && d == Some(y)) by {
        assert(a.ever(r));
    }
    assert forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(a, r, y) implies cid_held(b, r, y) by {
        assert(b.ever(r));
    }
    assert(cid_hist_grew(a, b));
    assert forall|x: Seq<u8>| cid_tied(rc, x) implies #[trigger] cid_joined(b, x) by {
        assert(cid_joined(a, x));
        if d is Some && !closed {
            let c = d->0;
            if exists|r: PathId| #[trigger] cid_held(a, r, c) && cid_rebound(a, r, q) {
                let r = choose|r: PathId| #[trigger] cid_held(a, r, c) && cid_rebound(a, r, q);
                let y = choose|y: Seq<u8>| #[trigger] a.path(r).peer_dcids.contains(y) && a.path(q).peer_dcids.contains(y);
                assert(b.path(r).peer_dcids.contains(y) && b.path(q).peer_dcids.contains(y));
                assert(cid_rebound(b, r, q));
            }
            lemma_joined_add(a, b, q, c, x);
        } else {
            reveal(cid_joined);
            assert forall|s: spec_fn(PathId) -> bool, p: PathId, z: PathId| #[trigger] cid_parted(b, x, s, p, z) implies cid_crossing(b, x, s) by {
                lemma_crossing_grew(a, b, x, s, p, z);
            }
        }
    }
    if !closed {
        lemma_hist_set_open(a, b, e, rc, q, d);
        lemma_home_set(a, b, e, rc, q, d, h);
    }
    lemma_used_grew(a, b, e, cur, closed, closed, d);
    if !closed && d is Some {
        assert(b.ever(q));
        assert(db[da.len() as int] == d->0);
        assert(cid_held(b, q, d->0));
    }
    lemma_used_given(b, e, cur, closed, d);
}

/// `home_ids` over `set_dcid`.
proof fn lemma_home_set(a: Paths, b: Paths, e: Seq<PeerEntry>, rc: CidRec, q: PathId, d: Option<Seq<u8>>, h: PathId)
    requires
        hist_open(a, e, rc),
        home_ids(a, e, rc, h),
        a.has(q),
        kept(a, b, q),
        b.path(q) == crate::path::dcid_set(a.path(q), d, true),
        forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(b, r, y) ==> cid_held(a, r, y) || (r == q && d == Some(y)),
        dcid_free(a, e, q),
        d matches Some(c) ==> cid_grant_ok(a, e, rc, q, c),
        // a proven path's ID given to one that is not leaves the proven one its holder
        d matches Some(c) ==> h == q ==> proven(a.path(q)) || !by_handshake(a, h),
    ensures
        home_ids(b, e, rc, h),
{
    if by_handshake(b, h) {
        assert(by_handshake(a, h));
        assert forall|i: int| 0 <= i < e.len() && #[trigger] cid_held(b, h, e[i].1@) && cid_once(rc, e[i].1@) implies with_proven(b, e[i].1@) by {
            let y = e[i].1@;
            if h == q && d == Some(y) {
                assert(b.has(q));
            } else {
                assert(cid_held(a, h, e[i].1@));
                assert(with_proven(a, y));
                let u = choose|u: PathId| #[trigger] a.has(u) && proven(a.path(u)) && a.path(u).dcid == Some(y);
                if u == q {
                    assert(peer_has_cid(e, y));
                    let w = choose|w: PathId| w != q && #[trigger] a.has(w) && a.path(w).dcid == Some(y) && (proven(a.path(q)) ==> proven(a.path(w)));
                    assert(b.has(w));
                } else {
                    assert(b.has(u));
                }
            }
        }
    }
}

/// `lemma_hist_set`'s part while the connection may send (split for the rlimit).
proof fn lemma_hist_set_open(a: Paths, b: Paths, e: Seq<PeerEntry>, rc: CidRec, q: PathId, d: Option<Seq<u8>>)
    requires
        hist_open(a, e, rc),
        entries_recv(e, rc),
        a.has(q),
        kept(a, b, q),
        b.path(q).dcid == d,
        d matches Some(c) ==> cid_held(b, q, c),
        forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(b, r, y) ==> cid_held(a, r, y) || (r == q && d == Some(y)),
        forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(a, r, y) ==> cid_held(b, r, y),
        dcid_free(a, e, q),
        d matches Some(c) ==> cid_grant_ok(a, e, rc, q, c) && forall|i: int| 0 <= i < e.len() && !(#[trigger] e[i]).3 ==> e[i].1@ != c,
        !b.path(q).lone,
        leaves_none_lone(a, e, q),
    ensures
        hist_open(b, e, rc),
{
    assert forall|p: PathId, r: PathId| #[trigger] b.has(p) && b.path(p).lone && (b.path(p).dcid matches Some(c) && cid_tied(rc, c)
        && peer_has_cid(e, c) && #[trigger] cid_held(b, r, b.path(p).dcid->0)) implies b.has(r) && b.path(r).dcid == b.path(p).dcid by {
        assert(a.has(p));
        assert(p != q);
        let c = b.path(p).dcid->0;
        if !cid_held(a, r, c) {
            assert(r == q && d == Some(c));
        } else {
            assert(a.has(r) && a.path(r).dcid == Some(c));
            if r == q && d != Some(c) {
                assert(c.len() > 0);
            }
        }
    }
    assert forall|r: PathId| #[trigger] b.has(r) implies (b.path(r).dcid matches Some(c) ==> cid_held(b, r, c)) by {
        assert(a.has(r));
        if r != q && b.path(r).dcid is Some {
            assert(cid_held(a, r, a.path(r).dcid->0));
        }
    }
    assert forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(b, r, y) implies cid_known(rc, y) by {
        if !cid_held(a, r, y) {
            if peer_has_cid(e, y) {
                reveal(entries_recv);
                let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).1@ == y;
                assert(rc.dom().contains(e[i].0));
            }
        }
    }
    assert forall|r: PathId, i: int| 0 <= i < e.len() && #[trigger] cid_held(b, r, e[i].1@) && cid_once(rc, e[i].1@) implies cid_in_use(b, e[i].1@) by {
        let y = e[i].1@;
        if d == Some(y) {
            assert(b.has(q));
        } else {
            assert(cid_held(a, r, e[i].1@));
            let u = choose|u: PathId| #[trigger] a.has(u) && a.path(u).dcid == Some(y);
            if u == q {
                assert(peer_has_cid(e, y));
                let w = choose|w: PathId| w != q && #[trigger] a.has(w) && a.path(w).dcid == Some(y);
                assert(b.has(w));
            } else {
                assert(b.has(u));
            }
        }
    }
    assert forall|r: PathId, i: int| 0 <= i < e.len() && #[trigger] cid_held(b, r, e[i].1@) && cid_tied(rc, e[i].1@) implies e[i].3 && cid_in_use(b, e[i].1@) by {
        if d != Some(e[i].1@) {
            assert(cid_held(a, r, e[i].1@));
        }
    }
}

/// The first path, given the client's Source Connection ID.
pub(super) proof fn lemma_hist_first(ps: Paths, e: Seq<PeerEntry>, rc: CidRec, h: PathId, c: Seq<u8>)
    requires
        forall|q: PathId| #[trigger] ps.ever(q) <==> q == h,
        ps.has(h),
        ps.path(h).dcid == Some(c),
        ps.path(h).dcids == seq![c],
        !hs_in(ps.amp_trace(h)),
        !ps.path(h).lone,
        rc.dom().contains(0u64) && rc[0u64].0 == c,
        forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).3,
    ensures
        parts::wf_hist(ps, e, rc, false, h, c),
{
    reveal(parts::wf_hist);
    assert(seq![c][0] == c);
    assert(ps.has(h));
    assert(cid_known(rc, c));
    assert forall|x: Seq<u8>| #[trigger] cid_joined(ps, x) by {
        reveal(cid_joined);
    }
    assert forall|q: PathId, x: Seq<u8>| #[trigger] cid_held(ps, q, x) implies x == c by {}
    assert forall|q: PathId| #[trigger] ps.has(q) implies !ps.path(q).lone && (ps.path(q).dcid matches Some(x) ==> cid_held(ps, q, x)) by {
        assert(ps.ever(q));
    }
}

/// An edit of path `id` that leaves it `lone` only with its DCID, or a send on it, keeps `dgram_spent`.
pub(super) proof fn lemma_spent_kept(a: Paths, b: Paths, id: PathId, d: SpecOutDatagram)
    requires
        dgram_spent(a, d),
        kept(a, b, id),
        b.path(id).lone ==> a.path(id).lone && b.path(id).dcid == a.path(id).dcid && b.path(id).dcids == a.path(id).dcids,
    ensures
        dgram_spent(b, d),
{
}

/// `d`'s path keeps the CIDs it was given when path `id` is edited.
pub(super) proof fn lemma_dgram_kept(a: Paths, b: Paths, id: PathId, d: SpecOutDatagram)
    requires
        dgram_held(a, d),
        kept(a, b, id),
        forall|c: Seq<u8>| #[trigger] a.path(id).dcids.contains(c) ==> b.path(id).dcids.contains(c),
    ensures
        dgram_held(b, d),
{
    assert forall|i: int| 0 <= i < d.packets.len() implies cid_held(b, d.path, (#[trigger] d.packets[i]).dcid) by {
        assert(cid_held(a, d.path, d.packets[i].dcid));
        assert(a.ever(d.path));
        assert(b.ever(d.path));
    }
}

/// Two paths whose last CID from the peer is the same one.
pub(super) proof fn lemma_rebound(ps: Paths, p: PathId, q: PathId)
    requires
        ps.wf(),
        ps.has(p),
        ps.has(q),
        ps.path(p).peer_used is Some,
        ps.path(p).peer_used == ps.path(q).peer_used,
    ensures
        cid_rebound(ps, p, q),
{
    ps.lemma_wf();
    assert(path_ok(ps.path(p)) && path_ok(ps.path(q)));
    let c = ps.path(p).peer_used->0;
    assert(ps.path(p).peer_dcids.contains(c) && ps.path(q).peer_dcids.contains(c));
}

impl Connection {
    pub(super) open(super) spec fn closed_spec(&self) -> bool {
        self.lc.phase_spec() is Closed
    }

    /// `o`'s histories, for `self`, whose paths moved without a DCID or history changing.
    pub(super) proof fn lemma_hist_same(&self, o: Connection)
        requires
            o.wf_hist(),
            hist_kept(o.paths, self.paths),
            !o.closed_spec() ==> proof_kept(o.paths, self.paths, o.hs_path) && o.paths.has(o.hs_path),
            self.peer_cids == o.peer_cids,
            self.closed_spec() == o.closed_spec(),
            self.hs_path == o.hs_path,
            self.ids == o.ids,
        ensures
            self.wf_hist(),
    {
        lemma_hist_paths(o.paths, self.paths, o.peer_cids.entries(), o.peer_cids.received_cids(), o.closed_spec(), o.hs_path, o.ids@.client_scid,
            o.peer_cids.current_spec());
    }

    /// One path edited, its DCID and histories kept.
    pub(super) proof fn lemma_hist_edit(&self, o: Connection, id: PathId)
        requires
            o.wf_hist(),
            kept(o.paths, self.paths, id),
            self.paths.path(id).dcid == o.paths.path(id).dcid,
            self.paths.path(id).dcids == o.paths.path(id).dcids,
            self.paths.path(id).peer_dcids == o.paths.path(id).peer_dcids,
            self.paths.path(id).lone ==> o.paths.path(id).lone,
            proof_kept(o.paths, self.paths, o.hs_path) && o.paths.has(o.hs_path),
            self.peer_cids == o.peer_cids,
            self.closed_spec() == o.closed_spec(),
            self.hs_path == o.hs_path,
            self.ids == o.ids,
        ensures
            self.wf_hist(),
    {
        assert(hist_kept(o.paths, self.paths));
        self.lemma_hist_same(o);
    }

    /// The active path holds the DCID of every packet of data or close (`space_dcid`), while the connection may send.
    pub(super) proof fn lemma_tx_held(&self)
        requires
            self.wf(),
            !self.closed_spec(),
        ensures
            cid_held(self.paths, self.paths.active_spec(), self.active_dcid_spec()),
            !self.complete ==> cid_held(self.paths, self.paths.active_spec(), self.ids@.client_scid),
            forall|q: PathId| #[trigger] self.paths.has(q) && self.paths.path(q).dcid is Some ==> cid_held(self.paths, q, self.paths.path(q).dcid->0),
    {
        reveal(parts::wf_hist);
        reveal(parts::wf_solo);
        reveal(parts::wf_dcids);
        assert(self.paths.wf()) by { reveal(parts::wf_parts); }
        self.paths.lemma_wf();
        assert(self.wf_hist() && self.wf_solo() && self.wf_dcids());
        assert(self.paths.has(self.paths.active_spec()));
        if !self.complete {
            let i = choose|i: int| 0 <= i < self.paths.ids().len() && self.paths.ids()[i] == self.paths.active_spec();
            assert(self.paths.ids()[i] == self.hs_path);
        }
    }

    /// Every packet built goes to the active path under its CID.
    pub(super) proof fn lemma_built_held(&self, o: Connection, d: SpecOutDatagram)
        requires
            o.wf(),
            !o.closed_spec(),
            self.paths == o.paths,
            d.path == o.paths.active_spec(),
            forall|i: int| 0 <= i < d.packets.len() ==> o.packet_built(#[trigger] d.packets[i]),
        ensures
            dgram_held(self.paths, d),
    {
        o.lemma_tx_held();
        assert forall|i: int| 0 <= i < d.packets.len() implies cid_held(self.paths, d.path, (#[trigger] d.packets[i]).dcid) by {
            assert(o.packet_built(d.packets[i]));
        }
    }

    /// Before the handshake completes there is one path.
    pub(super) proof fn lemma_solo(&self, path: PathId)
        requires
            self.wf(),
            !self.paths.has(path),
            path == self.hs_path || self.complete,
        ensures
            self.complete,
    {
        reveal(parts::wf_parts);
    }

    /// ... so before then the path of a datagram is the only one.
    pub(super) proof fn lemma_one_path(&self, path: PathId)
        requires
            self.wf(),
            !self.complete,
            self.paths.has(path),
        ensures
            forall|q: PathId| #[trigger] self.paths.has(q) ==> q == path,
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_solo);
        self.paths.lemma_wf();
        assert forall|q: PathId| #[trigger] self.paths.has(q) implies q == path by {
            assert(self.paths.ids().contains(q) && self.paths.ids().contains(path));
        }
    }

    /// `pn_inv` of the view, from `wf_pn`.
    pub(super) proof fn lemma_pn_inv(&self)
        requires
            self.wf(),
        ensures
            crate::api_spec::p4d_pipe::pn_inv(self.view_spec()),
    {
        reveal(crate::api_spec::p4d_pipe::pn_inv);
        reveal(parts::wf_parts);
        reveal(parts::wf_pn);
        let v = self.view_spec();
        super::bridge::lemma_bridge_sent();
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
        assert(self.wf_pn());
        assert forall|k: PacketKind| #[trigger] v.v_sent(k).next_pn_spec() <= pn_end(k) && pns_ok(
            log_pns(v.v_out_log(), k),
            v.v_sent(k).next_pn_spec(),
        ) by {
            reveal(Connection::sent);
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
    }

    /// Each path's DCID is one the client gave, and while the connection is open one in use (`crate::rfc_dcids`).
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_dcids_theirs(&self)
        requires
            self.wf(),
            !self.pend@.stranding,
        ensures
            crate::rfc_dcids::dcids_theirs(self.view_spec()),
    {
        reveal(crate::rfc_dcids::dcids_theirs);
        reveal(parts::wf_hist);
        reveal(parts::wf_dcids);
        let v = self.view_spec();
        let ps = self.paths;
        assert(self.wf_hist());
        assert(v.paths.paths == ps && v.cids.peer_cids == self.peer_cids && v.lc.lc.phase_spec() == self.lc.phase_spec());
        if !(self.lc.phase_spec() is Closed) {
            assert forall|q: PathId| #[trigger] ps.has(q) && ps.path(q).dcid is Some implies crate::rfc_dcids::on_record(v, ps.path(q).dcid->0) && (
            self.lc.phase_spec() is Open ==> crate::cid::peer_has_cid(self.peer_cids.entries(), ps.path(q).dcid->0)) by {
                let c = ps.path(q).dcid->0;
                assert(cid_held(ps, q, c));
                assert(cid_known(self.peer_cids.received_cids(), c));
                let s = choose|s: u64| #[trigger] self.peer_cids.received_cids().dom().contains(s) && self.peer_cids.received_cids()[s].0 == c;
                assert(v.cids.peer_cids.received_cids().dom().contains(s));
                if self.lc.phase_spec() is Open {
                    assert(self.wf_dcids());
                    let e = self.peer_cids.entries();
                    let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).1@ == c && e[i].3;
                    assert(e[i].1@ == c);
                }
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
    //# more than one destination address.
    /// `cid_reuse_ok` of the view: the theorem, from `wf`.
    pub(super) proof fn lemma_cid_reuse(&self)
        requires
            self.wf(),
        ensures
            cid_reuse_ok(self.view_spec()),
    {
        reveal(cid_reuse_ok);
        reveal(parts::wf_hist);
        reveal(parts::wf_log_paths);
        assert(self.wf_hist() && self.wf_log_paths());
        let log = self.out_log@;
        let ps = self.paths;
        let v = self.view_spec();
        assert(v.out_log == log && v.paths.paths == ps && v.cids.peer_cids == self.peer_cids);
        assert forall|i: int, a: int, j: int, b: int|
            0 <= i < log.len() && 0 <= a < log[i].packets.len() && 0 <= j < log.len() && 0 <= b < log[j].packets.len()
                && (#[trigger] log[i].packets[a]).dcid == (#[trigger] log[j].packets[b]).dcid
                && cid_tied(self.peer_cids.received_cids(), log[i].packets[a].dcid) implies log[i].path == log[j].path
            || exists|ch: Seq<PathId>| #[trigger] cid_chain(ps, log[i].packets[a].dcid, ch, log[i].path, log[j].path) by {
            let c = log[i].packets[a].dcid;
            assert(dgram_held(ps, log[i]) && dgram_held(ps, log[j]));
            assert(cid_held(ps, log[i].path, c) && cid_held(ps, log[j].path, c));
            assert(cid_joined(ps, c));
            lemma_joined_chain(ps, c, log[i].path, log[j].path);
        }
    }
}

} // verus!
