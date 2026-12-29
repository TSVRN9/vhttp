//! RFC 9000 §9.3.2, §9.5: the client's connection IDs that the handshake's path was given stay with paths that are proven, so that
//! the server has a path to go back to when the validation of a new address fails. An address that has proved nothing (an attacker
//! can copy a packet from anywhere) never keeps an ID that a proven path had (docs/rca/2026-12-28-validated-path-robbed.md).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::cid_hist::{cid_held, cid_once};
use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::path_run::{path_ran, val_run};
use crate::amp::AmpEv;
use crate::cid::PeerEntry;
use crate::datagram::PathId;
use crate::lifecycle::Phase;
#[cfg(verus_keep_ghost)]
use crate::path::{proven, usable};
use crate::path::{Paths, SpecPath};

verus! {

pub type CidRec = Map<u64, (Seq<u8>, Option<[u8; 16]>)>;

/// The history `t` holds the handshake's own validation (RFC 9000 §8.1).
pub open spec fn hs_in(t: Seq<AmpEv>) -> bool
    decreases t.len(),
{
    t.len() > 0 && (t.last() is Validated || hs_in(t.drop_last()))
}

/// A Handshake packet validated path `h`.
pub open spec fn by_handshake(ps: Paths, h: PathId) -> bool {
    ps.has(h) && hs_in(ps.amp_trace(h))
}

/// A proven path sends with `c` now.
pub open spec fn with_proven(ps: Paths, c: Seq<u8>) -> bool {
    exists|r: PathId| #[trigger] ps.has(r) && proven(ps.path(r)) && ps.path(r).dcid == Some(c)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// Each ID that the path `h` of the handshake was ever given, that the peer has not retired (`e`) and that it issued once (`rc`), is
/// a proven path's: `h`'s own still, or another's that the peer's reuse of our ID joined to it.
pub open spec fn home_ids(ps: Paths, e: Seq<PeerEntry>, rc: CidRec, h: PathId) -> bool {
    by_handshake(ps, h) ==> forall|i: int|
        0 <= i < e.len() && #[trigger] cid_held(ps, h, e[i].1@) && cid_once(rc, e[i].1@) ==> with_proven(ps, e[i].1@)
}

/// The peer has taken back every ID that path `h` was ever given (but one it issued twice).
pub open spec fn taken_back(ps: Paths, e: Seq<PeerEntry>, rc: CidRec, h: PathId) -> bool {
    forall|i: int| 0 <= i < e.len() && cid_once(rc, e[i].1@) ==> !#[trigger] cid_held(ps, h, e[i].1@)
}

/// `home_ids` of a connection that may still send.
#[verifier::opaque]
pub open spec fn home_ok(v: SpecConn) -> bool {
    !(v.lc.lc.phase_spec() is Closed) ==> home_ids(v.paths.paths, v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids(), v.hs.hs_path)
}

/// Refused: the handshake's path has lost an ID of the client's, still good, to a path that has proved nothing.
pub proof fn lemma_home_ids_rejects(ps: Paths, e: Seq<PeerEntry>, rc: CidRec, h: PathId, b: PathId, i: int)
    requires
        by_handshake(ps, h),
        0 <= i < e.len(),
        cid_held(ps, h, e[i].1@),
        cid_once(rc, e[i].1@),
        ps.path(b).dcid == Some(e[i].1@),
        !proven(ps.path(b)),
        forall|q: PathId| #[trigger] ps.has(q) && q != b ==> ps.path(q).dcid != Some(e[i].1@),
    ensures
        !home_ids(ps, e, rc, h),
{
}

pub proof fn lemma_hs_push(t: Seq<AmpEv>, x: AmpEv)
    ensures
        hs_in(t.push(x)) == (x is Validated || hs_in(t)),
{
    assert(t.push(x).drop_last() =~= t);
}

/// A path whose MTU is validated is validated, and never found too small; the handshake validates both.
pub proof fn lemma_proven(p: SpecPath)
    requires
        path_ran(p),
    ensures
        p.mtu_ok ==> proven(p) && usable(p),
        hs_in(p.amp_trace) ==> proven(p),
{
    reveal(path_ran);
    lemma_run_proven(p.amp_trace);
}

proof fn lemma_run_proven(t: Seq<AmpEv>)
    ensures
        val_run(t).mtu_ok ==> val_run(t).state is Validated && !val_run(t).mtu_failed,
        hs_in(t) ==> val_run(t).mtu_ok,
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_run_proven(t.drop_last());
    }
}

/// What a path has proved it keeps, whatever comes after (`u`).
pub proof fn lemma_run_on(t: Seq<AmpEv>, u: Seq<AmpEv>)
    ensures
        val_run(t).mtu_ok ==> val_run(t + u).mtu_ok,
        (forall|i: int| 0 <= i < u.len() ==> !(#[trigger] u[i] is Validated)) ==> hs_in(t + u) == hs_in(t),
    decreases u.len(),
{
    if u.len() == 0 {
        assert(t + u =~= t);
    } else {
        lemma_run_on(t, u.drop_last());
        assert((t + u).drop_last() =~= t + u.drop_last());
        assert((t + u).last() == u.last());
        if forall|i: int| 0 <= i < u.len() ==> !(#[trigger] u[i] is Validated) {
            assert(!(u[u.len() - 1] is Validated));
            assert forall|i: int| 0 <= i < u.drop_last().len() implies !(#[trigger] u.drop_last()[i] is Validated) by {
                assert(u.drop_last()[i] == u[i]);
            }
        }
    }
}

/// Where no usable path has an ID, the handshake's path has none, and all it was given were taken back.
pub proof fn lemma_none_left(ps: Paths, e: Seq<PeerEntry>, rc: CidRec, h: PathId)
    requires
        ps.wf(),
        home_ids(ps, e, rc, h),
        forall|q: PathId| #[trigger] ps.has(q) && usable(ps.path(q)) ==> ps.path(q).dcid is None,
    ensures
        by_handshake(ps, h) ==> taken_back(ps, e, rc, h),
{
    ps.lemma_wf();
    if by_handshake(ps, h) {
        assert forall|i: int| 0 <= i < e.len() && cid_once(rc, e[i].1@) implies !#[trigger] cid_held(ps, h, e[i].1@) by {
            if cid_held(ps, h, e[i].1@) {
                assert(with_proven(ps, e[i].1@));
                let r = choose|r: PathId| #[trigger] ps.has(r) && proven(ps.path(r)) && ps.path(r).dcid == Some(e[i].1@);
                lemma_proven(ps.path(r));
            }
        }
    }
}

} // verus!
