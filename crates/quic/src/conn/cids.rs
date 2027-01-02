//! The peer's connection IDs on the paths (RFC 9000 §9.5).

use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_paths::{none_heard_with, none_to_share};
#[cfg(verus_keep_ghost)]
use crate::api_spec::cid_hist::{cid_held, cid_joined, cid_once, cid_tied};
#[cfg(verus_keep_ghost)]
use crate::path::{kept_lone, lone_off};
#[cfg(verus_keep_ghost)]
use crate::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use crate::rec_frames::frame_of_desc;
#[cfg(verus_keep_ghost)]
use crate::ask::m_cid;
use crate::sent::RecFrame;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

// ---- Costs: one unit a table entry read, compared or moved (as cid.rs), and one a path a walk visits. The path table's
// lookups (at most `MAX_PATHS` entries each) are not counted here.

/// `repair_pairs` and `cur_taken`: one step a path.
pub open spec fn c_path_walk() -> nat {
    crate::path::MAX_PATHS as nat
}

/// `note_peer_used`: the walk for the best holder of the shared CID, the pairs repaired, and an unused CID.
pub open spec fn c_part() -> nat {
    2 * c_path_walk() + crate::cid::c_pc_walk()
}

/// `other_home`: every path, whether its CID is retired.
pub open spec fn c_home() -> nat {
    c_path_walk() * (1 + crate::cid::c_pc_walk())
}

/// `rewrite_active`: `current()`, the walk for another holder, an unused CID, another path to move to, the pairs repaired,
/// the walk for a holder that sent nothing under it, the walk for one the peer's reuse joins to the path and whether its CID stands.
pub open spec fn c_rw_active() -> nat {
    5 * crate::cid::c_pc_walk() + 6 * c_path_walk() + 4 * c_home()
}

/// `rewrite_path`: whether its CID is retired, and an unused CID.
pub open spec fn c_rw_path() -> nat {
    2 * crate::cid::c_pc_walk()
}

/// `home_first`: a path to go back to, `current()`, the walk for another holder, and an unused CID.
pub open spec fn c_home_first() -> nat {
    c_home() + 2 * crate::cid::c_pc_walk() + c_path_walk()
}

/// `assign_dcid` once `feed_home` has run: an unused CID, or else another path's to share.
pub open spec fn c_assign_bare() -> nat {
    2 * crate::cid::c_pc_walk() + 2 * c_path_walk()
}

/// `assign_dcid`: `feed_home`, then `assign_bare`.
pub open spec fn c_assign() -> nat {
    crate::cid::c_pc_walk() + c_assign_bare()
}

/// `rewrite_stale`: a path to go back to, the active path, then every path.
pub open spec fn c_rw_stale() -> nat {
    c_home_first() + 2 * crate::cid::c_pc_walk() + c_rw_active() + c_path_walk() * (1 + c_rw_path())
}

/// `assign_owed`: every path, a DCID each at most, and one for the path to revert to before them.
pub open spec fn c_owed() -> nat {
    c_path_walk() * (1 + c_assign_bare()) + crate::cid::c_pc_walk() + c_path_walk()
}

/// `issue_cids`: four attempts, each with its routing update.
pub open spec fn c_issue_cids() -> nat {
    4 * (1 + crate::cid::c_lc_issue())
}

/// `accept`: the two CRYPTO send contexts, the first CID's reset token, the recovery.
pub open spec fn c_accept() -> nat {
    2 + crate::stateless::TOKEN_WORK as nat + crate::api::cost::x_rec_new()
}

/// `on_handshake_complete` when it completes: the Initial and Handshake levels' discards and the CIDs issued.
pub open spec fn c_complete() -> nat {
    2 * c_disc() + c_issue_cids()
}

/// `on_cid_frame` on NEW_CONNECTION_ID: the CID recorded, then every path that held a retired CID or was owed one.
pub open spec fn c_new_cid() -> nat {
    crate::cid::c_pc_new() + 2 * crate::cid::c_pc_walk() + c_rw_stale() + c_owed()
}

/// `on_cid_frame` on RETIRE_CONNECTION_ID: the CID retired and the CIDs issued in its place.
pub open spec fn c_retire_cid() -> nat {
    crate::cid::c_lc_retire() + c_issue_cids()
}

/// `new_cid_frames`: a round per owed NEW_CONNECTION_ID, the last one finding none or no room: the entry's lookup, its
/// frame's step and its removal from the owed list.
pub open spec fn c_tx_new_cid() -> nat {
    (ISSUE_CAP_LIFETIME as nat + 1) * (crate::cid::c_lc_find() + 2)
}

/// `retire_cid_frames`: a round per owed RETIRE_CONNECTION_ID, the last one finding none or no room: the frame's step
/// and its move to the sent list.
pub open spec fn c_tx_retire_cid() -> nat {
    (2 * PEER_CID_CAP as nat + crate::cid_evict::EVICT_RETIRE_CAP as nat + 1) * 2
}

/// Step `i` of a walk of at most `m` steps at `k` units each stays within `m * k`.
pub proof fn lemma_walk_step(i: nat, m: nat, k: nat)
    requires
        i < m,
    ensures
        (i + 1) * k == i * k + k,
        i * k + k <= m * k,
{
    assert((i + 1) * k == i * k + k) by (nonlinear_arith);
    assert((i + 1) * k <= m * k) by (nonlinear_arith)
        requires
            i + 1 <= m,
    ;
}

/// A walk that ended after `i` steps of at most `m` at `k` units each.
pub proof fn lemma_walk_end(i: nat, m: nat, k: nat)
    requires
        i <= m,
    ensures
        i * k <= m * k,
{
    assert(i * k <= m * k) by (nonlinear_arith)
        requires
            i <= m,
    ;
}

/// The peer CID in use is no unused entry's (`rewrite_active`'s, split from it for the rlimit).
proof fn lemma_current_used(e: Seq<crate::cid::PeerEntry>, rpt: u64, s: u64, cur: Seq<u8>)
    requires
        crate::cid::peer_distinct(e),
        crate::cid::peer_shape(e, rpt),
        exists|w: int| 0 <= w < e.len() && (#[trigger] e[w]).0 == s && e[w].3 && cur == e[w].1@,
    ensures
        cur.len() <= MAX_CID_LEN,
        forall|i: int| 0 <= i < e.len() && !(#[trigger] e[i]).3 ==> e[i].1@ != cur,
{
    let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).0 == s && e[w].3 && cur == e[w].1@;
    assert forall|i: int| 0 <= i < e.len() && !(#[trigger] e[i]).3 implies e[i].1@ != cur by {
        if i < w {
            assert(e[i].1@ != e[w].1@);
        } else if w < i {
            assert(e[w].1@ != e[i].1@);
        }
    }
}

impl Connection {
    /// `wf` without `wf_dcids`.
    pub(super) open(super) spec fn wf_rest(&self) -> bool {
        &&& self.wf_parts()
        &&& self.wf_streams()
        &&& self.wf_ev()
        &&& self.wf_cidq()
        &&& self.wf_amp()
        &&& self.wf_pn()
        &&& self.wf_log_paths()
        &&& self.wf_epoch()
        &&& self.wf_written()
        &&& self.wf_pieces()
        &&& self.wf_hist()
        &&& self.wf_went()
        &&& self.wf_solo()
    }

    /// `wf_rest` with the ID `spare` marked used and perhaps not yet given to a path (`parts::used_held`).
    pub(super) open(super) spec fn wf_rest_but(&self, spare: Option<Seq<u8>>) -> bool {
        &&& self.wf_parts()
        &&& self.wf_streams()
        &&& self.wf_ev()
        &&& self.wf_cidq()
        &&& self.wf_amp()
        &&& self.wf_pn()
        &&& self.wf_log_paths()
        &&& self.wf_epoch()
        &&& self.wf_written()
        &&& self.wf_pieces()
        &&& self.wf_hist_but(spare)
        &&& self.wf_went()
        &&& self.wf_solo()
    }

    pub(super) proof fn lemma_rest_but(&self, spare: Option<Seq<u8>>)
        requires
            self.wf_rest(),
        ensures
            self.wf_rest_but(spare),
    {
        super::hist::lemma_used_spare(self.paths, self.peer_cids.entries(), self.peer_cids.current_spec(), self.closed_spec(), spare);
    }

    /// No path holds an unused peer CID, so `use_next()` gives a path a CID of its own. It holds
    /// while a path still holds a retired CID, when `wf_dcids` does not.
    pub(super) open(super) spec fn unused_unheld(&self) -> bool {
        forall|q: PathId, i: int|
            #[trigger] self.paths.has(q) && 0 <= i < self.peer_cids.entries().len()
                && !(#[trigger] self.peer_cids.entries()[i]).3 ==> self.paths.path(q).dcid != Some(
                self.peer_cids.entries()[i].1@,
            )
    }

    /// §9.5 for two paths. The zero-length ID goes to every address of a peer that chose it (RFC 9000 §5.1.1).
    pub(super) open(super) spec fn pair_ok(&self, q1: PathId, q2: PathId) -> bool {
        self.paths.path(q1).dcid is Some && self.paths.path(q1).dcid->0.len() > 0 && self.paths.path(q1).dcid
            == self.paths.path(q2).dcid ==> self.paths.path(q1).peer_used == self.paths.path(q2).peer_used
    }

    /// `wf_dcids` but for "every DCID is active".
    pub(super) open(super) spec fn dcids_weak(&self) -> bool {
        &&& self.paths.path(self.paths.active_spec()).dcid is Some
        &&& self.unused_unheld()
    }

    /// No path's `peer_used` changed.
    pub(super) open(super) spec fn peer_used_kept(&self, o: Connection) -> bool {
        forall|q: PathId|
            #![trigger self.paths.path(q)]
            self.paths.path(q).peer_used == o.paths.path(q).peer_used
    }

    /// `q` holds no retired CID.
    pub(super) open(super) spec fn not_stale(&self, q: PathId) -> bool {
        self.paths.path(q).dcid matches Some(c) ==> peer_has_cid(self.peer_cids.entries(), c)
    }

    pub(super) proof fn lemma_weak_of_wf(&self)
        requires
            self.wf(),
        ensures
            self.dcids_weak(),
            forall|q: PathId| #[trigger] self.paths.has(q) && (!(self.pend@.stranding || self.closed_spec()) || q != self.paths.active_spec()) ==> self.not_stale(q),
    {
        reveal(parts::wf_dcids);
        let e = self.peer_cids.entries();
        assert forall|q: PathId, i: int|
            #[trigger] self.paths.has(q) && 0 <= i < e.len() && !(#[trigger] e[i]).3 implies self.paths.path(q).dcid
            != Some(e[i].1@) by {
            self.lemma_unused_cid_unheld(i, q);
        }
        assert forall|q: PathId| #[trigger] self.paths.has(q) && (!(self.pend@.stranding || self.closed_spec()) || q != self.paths.active_spec()) implies self.not_stale(q) by {
            if let Some(c) = self.paths.path(q).dcid {
                let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).1@ == c && e[i].3;
                assert(e[i].1@ == c);
            }
        }
    }

    pub(super) proof fn lemma_wf_of_weak(&self)
        requires
            self.dcids_weak(),
            forall|q: PathId| #[trigger] self.paths.has(q) ==> self.not_stale(q),
        ensures
            self.wf_dcids(),
    {
        reveal(parts::wf_dcids);
        let e = self.peer_cids.entries();
        assert forall|q: PathId| #[trigger] self.paths.has(q) implies (self.paths.path(q).dcid matches Some(c)
            ==> used_cid(e, c)) by {
            if let Some(c) = self.paths.path(q).dcid {
                assert(self.not_stale(q));
                let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).1@ == c;
                assert(e[i].3);
            }
        }
    }

    /// One edit of path `q`'s DCID keeps `unused_unheld`, if the new DCID is not an unused CID.
    pub(super) proof fn lemma_unheld_edit(&self, o: Connection, q: PathId)
        requires
            o.unused_unheld(),
            kept(o.paths, self.paths, q),
            self.peer_cids == o.peer_cids,
            forall|i: int|
                0 <= i < self.peer_cids.entries().len() && !(#[trigger] self.peer_cids.entries()[i]).3
                    ==> self.paths.path(q).dcid != Some(self.peer_cids.entries()[i].1@),
        ensures
            self.unused_unheld(),
    {
        let e = self.peer_cids.entries();
        assert forall|r: PathId, i: int|
            #[trigger] self.paths.has(r) && 0 <= i < e.len() && !(#[trigger] e[i]).3 implies self.paths.path(r).dcid
            != Some(e[i].1@) by {
            if r != q {
                assert(o.paths.has(r));
            }
        }
    }

    /// `q`'s DCID may go: it is no active CID's only holder, or nothing is sent any more.
    pub(super) open(super) spec fn may_drop(&self, q: PathId) -> bool {
        self.closed_spec() || super::hist::dcid_free(self.paths, self.peer_cids.entries(), q)
            && super::hist::leaves_none_lone(self.paths, self.peer_cids.entries(), q)
    }

    /// `q` may take `c`: a used CID which only a path joined to `q` by the peer's reuse ever held.
    pub(super) open(super) spec fn may_take(&self, q: PathId, c: Seq<u8>) -> bool {
        self.closed_spec() || {
            &&& super::hist::cid_grant_ok(self.paths, self.peer_cids.entries(), self.peer_cids.received_cids(), q, c)
            &&& forall|i: int|
                0 <= i < self.peer_cids.entries().len() && !(#[trigger] self.peer_cids.entries()[i]).3
                    ==> self.peer_cids.entries()[i].1@ != c
        }
    }

    /// `q` may take the DCID of a path with the same last CID from the peer: the peer's own reuse (§9.5 MAY).
    pub(super) proof fn lemma_may_share(&self, q: PathId, r: PathId, c: Seq<u8>)
        requires
            self.wf_rest(),
            self.paths.has(q),
            self.paths.has(r),
            self.paths.path(r).dcid == Some(c),
            self.paths.path(q).peer_used is Some,
            self.paths.path(r).peer_used == self.paths.path(q).peer_used,
            forall|i: int|
                0 <= i < self.peer_cids.entries().len() && !(#[trigger] self.peer_cids.entries()[i]).3
                    ==> self.peer_cids.entries()[i].1@ != c,
        ensures
            self.may_take(q, c),
    {
        if !self.closed_spec() {
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            super::hist::lemma_rebound(self.paths, r, q);
            assert(crate::api_spec::cid_hist::cid_held(self.paths, r, c)) by {
                reveal(parts::wf_hist);
                assert(self.wf_hist());
            }
        }
    }

    /// `q` may take the CID of `r` if the peer ever used one of our CIDs on both, whatever it used on either since.
    pub(super) proof fn lemma_may_rebound(&self, q: PathId, r: PathId, c: Seq<u8>)
        requires
            self.wf_rest(),
            self.paths.has(q),
            self.paths.has(r),
            self.paths.path(r).dcid == Some(c),
            crate::api_spec::cid_hist::cid_rebound(self.paths, r, q),
            forall|i: int|
                0 <= i < self.peer_cids.entries().len() && !(#[trigger] self.peer_cids.entries()[i]).3
                    ==> self.peer_cids.entries()[i].1@ != c,
        ensures
            self.may_take(q, c),
    {
        if !self.closed_spec() {
            assert(crate::api_spec::cid_hist::cid_held(self.paths, r, c)) by {
                reveal(parts::wf_hist);
                assert(self.wf_hist());
            }
        }
    }

    /// `q` may take the empty CID of a client that chose one: it links nothing (§9.5).
    pub(super) proof fn lemma_may_empty(&self, q: PathId, c: Seq<u8>)
        requires
            c.len() == 0,
            peer_has_cid(self.peer_cids.entries(), c),
            forall|i: int|
                0 <= i < self.peer_cids.entries().len() && !(#[trigger] self.peer_cids.entries()[i]).3
                    ==> self.peer_cids.entries()[i].1@ != c,
        ensures
            self.may_take(q, c),
    {
    }

    /// `q` may take an active CID no path sends with: none ever did.
    pub(super) proof fn lemma_may_first(&self, q: PathId, c: Seq<u8>)
        requires
            self.wf_rest_but(Some(c)),
            peer_has_cid(self.peer_cids.entries(), c),
            !super::hist::cid_in_use(self.paths, c),
            forall|i: int|
                0 <= i < self.peer_cids.entries().len() && !(#[trigger] self.peer_cids.entries()[i]).3
                    ==> self.peer_cids.entries()[i].1@ != c,
        ensures
            self.may_take(q, c),
    {
        if !self.closed_spec() {
            reveal(parts::wf_hist);
            assert(self.wf_hist_but(Some(c)));
            let e = self.peer_cids.entries();
            let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).1@ == c;
            if crate::api_spec::cid_hist::cid_tied(self.peer_cids.received_cids(), c) {
                assert forall|r: PathId| !#[trigger] crate::api_spec::cid_hist::cid_held(self.paths, r, c) by {
                    if crate::api_spec::cid_hist::cid_held(self.paths, r, c) {
                        assert(crate::api_spec::cid_hist::cid_held(self.paths, r, e[i].1@));
                    }
                }
            }
        }
    }

    /// `q` was just given `c`, under which nothing went: it is `lone`. Fresh, or shared with a `lone` path.
    #[verifier::spinoff_prover]
    proof fn lemma_made_lone(&self, o: Connection, m: Connection, q: PathId, c: Seq<u8>)
        requires
            o.wf_rest_but(Some(c)),
            m.wf_rest(),
            o.paths.has(q),
            !o.closed_spec(),
            !m.closed_spec(),
            crate::api_spec::cid_hist::cid_tied(o.peer_cids.received_cids(), c) ==> !crate::api_spec::cid_hist::cid_held(o.paths, q, c)
                && forall|r: PathId| #[trigger] crate::api_spec::cid_hist::cid_held(o.paths, r, c) ==> o.paths.has(r) && o.paths.path(r).dcid == Some(c),
            peer_has_cid(o.peer_cids.entries(), c),
            m.peer_cids == o.peer_cids,
            m.out_log == o.out_log,
            kept(o.paths, m.paths, q),
            m.paths.path(q) == crate::path::dcid_set(o.paths.path(q), Some(c), true),
            *self == (Connection { paths: self.paths, ..m }),
            self.paths.wf(),
            kept(m.paths, self.paths, q),
            self.paths.last_validated_spec() == m.paths.last_validated_spec(),
            self.paths.hist_spec() == m.paths.hist_spec(),
            self.paths.path(q) == (SpecPath { lone: true, ..m.paths.path(q) }),
        ensures
            self.wf_rest(),
            Connection::lone_left(m, *self),
    {
        assert forall|r: PathId| #[trigger] self.paths.path(r) == (SpecPath { lone: self.paths.path(r).lone, ..m.paths.path(r) }) by {
            if r != q {
                assert(self.paths.path(r) == m.paths.path(r));
            }
        }
        self.lemma_lone_only(m);
        reveal(parts::wf_parts); reveal(parts::wf_streams); reveal(parts::wf_amp); reveal(parts::wf_log_paths); reveal(parts::wf_epoch);
        reveal(parts::wf_solo); reveal(parts::wf_went); reveal(parts::wf_pn); reveal(parts::wf_hist);
        let (a, b) = (m.paths, self.paths);
        let e = self.peer_cids.entries();
        let rc = self.peer_cids.received_cids();
        assert(a.path(q).dcids.drop_last() =~= o.paths.path(q).dcids);
        assert forall|r: PathId| #[trigger] a.has(r) == b.has(r) by {}
        assert forall|r: PathId| #[trigger] a.ever(r) == b.ever(r) by {}
        assert forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(b, r, y) == cid_held(a, r, y) by {
            assert(a.ever(r) == b.ever(r));
        }
        assert(o.wf_hist_but(Some(c)) && m.wf_hist());
        self.lemma_lone_log(o, m, q, c);
        assert(super::hist::hist_open(a, e, rc));
        assert(super::hist::hist_open(b, e, rc)) by {
            assert forall|r: PathId| #[trigger] b.has(r) implies (b.path(r).dcid matches Some(y) ==> cid_held(b, r, y)) by {
                assert(a.has(r));
                assert(a.path(r).dcid matches Some(y) ==> cid_held(a, r, y));
            }
            assert forall|r: PathId| #[trigger] b.has(r) && b.path(r).lone implies (b.path(r).dcid matches Some(y) ==> (cid_tied(rc, y)
                ==> !b.path(r).dcids.drop_last().contains(y))) by {
                assert(a.has(r));
                if r == q {
                    if cid_tied(rc, c) {
                        assert(!cid_held(o.paths, q, c));
                        assert(o.paths.has(q) && o.paths.ever(q));
                    }
                } else {
                    assert(b.path(r) == a.path(r));
                }
            }
            assert forall|p: PathId, r: PathId| #[trigger] b.has(p) && b.path(p).lone && (b.path(p).dcid matches Some(y) && cid_tied(rc, y)
                && peer_has_cid(e, y) && #[trigger] cid_held(b, r, b.path(p).dcid->0)) implies b.has(r) && b.path(r).dcid == b.path(p).dcid by {
                assert(a.has(p));
                let y = b.path(p).dcid->0;
                assert(cid_held(a, r, y));
                if p == q {
                    if r != q {
                        assert(a.ever(r));
                        assert(a.path(r) == o.paths.path(r));
                        assert(cid_held(o.paths, r, c));
                    }
                } else {
                    // `m` had it of `p`, `lone` there too
                    assert(a.path(p) == o.paths.path(p));
                    assert(a.path(p).lone && a.path(p).dcid == Some(y));
                    assert(a.has(r) && a.path(r).dcid == Some(y));
                }
            }
        }
        assert forall|x: Seq<u8>| cid_tied(rc, x) implies #[trigger] cid_joined(b, x) by {
            assert(cid_joined(a, x));
            super::hist::lemma_joined_same(a, b, x);
        }
        assert(crate::api_spec::home_ids::home_ids(b, e, rc, self.hs_path)) by {
            let h = self.hs_path;
            assert(crate::api_spec::home_ids::home_ids(a, e, rc, h));
            assert forall|r: PathId| #[trigger] b.path(r).dcid == a.path(r).dcid && b.path(r).dcids == a.path(r).dcids && crate::path::proven(b.path(r))
                == crate::path::proven(a.path(r)) by {
                if r != q {
                    assert(b.path(r) == a.path(r));
                }
            }
            assert(crate::api_spec::home_ids::by_handshake(b, h) == crate::api_spec::home_ids::by_handshake(a, h));
            if crate::api_spec::home_ids::by_handshake(b, h) {
                assert forall|i: int| 0 <= i < e.len() && #[trigger] cid_held(b, h, e[i].1@) && cid_once(rc, e[i].1@) implies crate::api_spec::home_ids::with_proven(
                    b, e[i].1@) by {
                    assert(cid_held(a, h, e[i].1@));
                    assert(crate::api_spec::home_ids::with_proven(a, e[i].1@));
                    let u = choose|u: PathId| #[trigger] a.has(u) && crate::path::proven(a.path(u)) && a.path(u).dcid == Some(e[i].1@);
                    assert(b.has(u) && b.path(u).dcid == a.path(u).dcid);
                }
            }
        }
        super::hist::lemma_used_grew(a, b, e, self.peer_cids.current_spec(), self.closed_spec(), self.closed_spec(), None);
        assert(self.wf_hist());
        assert forall|r: PathId| #[trigger] b.ever(r) implies amp_ok(b.amp_trace(r))
            && sent_entries(b.amp_trace(r)) == log_sends(self.out_log@, r)
            && crate::api_spec::p6::resp_ok(self.out_log@, b.path(r), r) by {
            assert(a.ever(r));
            crate::api_spec::p6::lemma_resp_edit(m.out_log@, a.path(r), b.path(r), r);
        }
    }

    /// `lemma_made_lone`'s log part.
    proof fn lemma_lone_log(&self, o: Connection, m: Connection, q: PathId, c: Seq<u8>)
        requires
            o.wf_log_paths(),
            m.wf_log_paths(),
            o.paths.has(q),
            m.out_log == o.out_log,
            self.out_log == m.out_log,
            kept(o.paths, m.paths, q),
            m.paths.path(q) == crate::path::dcid_set(o.paths.path(q), Some(c), true),
            kept(m.paths, self.paths, q),
            self.paths.path(q) == (SpecPath { lone: true, ..m.paths.path(q) }),
        ensures
            self.wf_log_paths(),
    {
        reveal(parts::wf_log_paths);
        assert(m.paths.path(q).dcids.drop_last() =~= o.paths.path(q).dcids);
        assert forall|i: int| 0 <= i < self.out_log@.len() implies #[trigger] self.paths.ever(self.out_log@[i].path) by {
            assert(m.paths.ever(self.out_log@[i].path));
        }
        assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_held(self.paths, #[trigger] self.out_log@[i]) by {
            super::hist::lemma_dgram_kept(m.paths, self.paths, q, self.out_log@[i]);
        }
        assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_spent(self.paths, #[trigger] self.out_log@[i]) by {
            let d = self.out_log@[i];
            assert(super::hist::dgram_spent(m.paths, d));
            assert(super::hist::dgram_held(o.paths, d));
            if d.path == q {
                assert forall|j: int| 0 <= j < d.packets.len() && self.paths.path(q).dcid == Some((#[trigger] d.packets[j]).dcid) implies self.paths.path(
                    q,
                ).dcids.drop_last().contains(d.packets[j].dcid) by {
                    assert(cid_held(o.paths, q, d.packets[j].dcid));
                }
            }
        }
    }

    /// A path other than `a` that sends with `cur`, if every other one that does is `lone`.
    fn lone_holder(&self, a: PathId, cur: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<PathId>)
        requires
            old(bud).n() >= c_path_walk(),
            self.paths.wf(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_path_walk(),
            r matches Some(q) ==> q != a && self.paths.has(q) && self.paths.path(q).dcid == Some(cur@) && forall|p: PathId|
                #[trigger] self.paths.has(p) && p != a && self.paths.path(p).dcid == Some(cur@) ==> self.paths.path(p).lone,
    {
        proof { self.paths.lemma_wf(); }
        let n = self.paths.len();
        let mut found: Option<PathId> = None;
        let mut i: usize = 0;
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.paths.wf(),
                n == self.paths.ids().len(),
                i <= n,
                found matches Some(q) ==> q != a && self.paths.has(q) && self.paths.path(q).dcid == Some(cur@),
                forall|k: int|
                    #![trigger self.paths.ids()[k]]
                    0 <= k < i && self.paths.ids()[k] != a && self.paths.path(self.paths.ids()[k]).dcid == Some(cur@)
                        ==> self.paths.path(self.paths.ids()[k]).lone,
                n <= c_path_walk(),
                old(bud).n() >= c_path_walk(),
                old(bud).n() - bud.n() == i,
            decreases n - i,
        {
            tick(Tracked(bud), 1);
            let p = self.path_at(i);
            if p != a && opt_eq(self.paths.dcid(p), Some(cur)) {
                if !self.paths.lone(p) {
                    return None;
                }
                found = Some(p);
            }
            i += 1;
        }
        proof {
            assert forall|p: PathId| #[trigger] self.paths.has(p) && p != a && self.paths.path(p).dcid == Some(cur@) implies self.paths.path(p).lone by {
                let k = choose|k: int| 0 <= k < self.paths.ids().len() && self.paths.ids()[k] == p;
                assert(self.paths.ids()[k] == p);
            }
        }
        found
    }

    /// `q`'s history has `c` last and only there, and no datagram went under it on `q`: it may be taken out of the history.
    spec fn never_under(&self, q: PathId, c: Seq<u8>) -> bool {
        let h = self.paths.path(q).dcids;
        &&& h.len() > 0 && h.last() == c && !h.drop_last().contains(c)
        &&& forall|i: int, j: int|
            0 <= i < self.out_log@.len() && self.out_log@[i].path == q && 0 <= j < self.out_log@[i].packets.len() ==> (
            #[trigger] self.out_log@[i].packets[j]).dcid != c
    }

    /// `n` is `o`'s paths, but that each that sent with `c` forgot it.
    spec fn forgot_all(o: Connection, n: Paths, c: Seq<u8>) -> bool {
        &&& n.wf()
        &&& n.ids() == o.paths.ids()
        &&& n.active_spec() == o.paths.active_spec()
        &&& n.retired_spec() == o.paths.retired_spec()
        &&& n.last_validated_spec() == o.paths.last_validated_spec()
        &&& n.hist_spec() == o.paths.hist_spec()
        &&& forall|r: PathId| #[trigger] n.has(r) == o.paths.has(r)
        &&& forall|r: PathId| #[trigger] n.ever(r) == o.paths.ever(r)
        &&& forall|r: PathId| #[trigger] o.paths.has(r) && o.paths.path(r).dcid == Some(c) ==> n.path(r) == crate::path::forgot_path(
            o.paths.path(r),
            o.never_under(r, c),
        )
        &&& forall|r: PathId| !(o.paths.has(r) && o.paths.path(r).dcid == Some(c)) ==> #[trigger] n.path(r) == o.paths.path(r)
    }

    /// The active path `a`, its ID retired, takes `cur` back from the paths that hold it, none of which sent anything under it.
    #[verifier::spinoff_prover]
    fn take_held_back(&mut self, a: PathId, cur: &[u8], Ghost(q): Ghost<PathId>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_path_walk(),
            !old(self).closed_spec(),
            cur@.len() > 0,
            old(self).wf_rest(),
            old(self).dcids_weak(),
            a == old(self).paths.active_spec(),
            !old(self).not_stale(a),
            q != a,
            old(self).paths.has(q),
            old(self).paths.path(q).dcid == Some(cur@),
            forall|p: PathId| #[trigger] old(self).paths.has(p) && p != a && old(self).paths.path(p).dcid == Some(cur@) ==> old(self).paths.path(p).lone,
            !(cur@ == old(self).ids@.client_scid && old(self).paths.path(old(self).hs_path).dcid == Some(cur@)),
            cur@.len() <= MAX_CID_LEN,
            peer_has_cid(old(self).peer_cids.entries(), cur@),
            forall|i: int|
                0 <= i < old(self).peer_cids.entries().len() && !(#[trigger] old(self).peer_cids.entries()[i]).3
                    ==> old(self).peer_cids.entries()[i].1@ != cur@,
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            old(bud).n() - final(bud).n() <= c_path_walk(),
            final(bud).asked() <= old(bud).asked() + m_cid(),
            final(self).lc == old(self).lc,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == a,
            final(self).not_stale(a),
            final(self).paths.ids() == old(self).paths.ids(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof { self.paths.lemma_wf(); }
        let ghost s0 = *self;
        let n = self.paths.len();
        let ghost ids = self.paths.ids();
        let mut i: usize = 0;
        proof {
            crate::api_spec::path_heard::lemma_tr_refl(s0.paths);
        }
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                old(bud).n() - bud.n() == i,
                old(bud).n() >= c_path_walk(),
                n <= c_path_walk(),
                n == ids.len(),
                i <= n,
                ids == s0.paths.ids(),
                s0 == *old(self),
                s0.paths.wf(),
                *self == (Connection { paths: self.paths, ..s0 }),
                self.paths.wf(),
                self.paths.ids() == ids,
                self.paths.active_spec() == s0.paths.active_spec(),
                self.paths.retired_spec() == s0.paths.retired_spec(),
                self.paths.last_validated_spec() == s0.paths.last_validated_spec(),
                self.paths.hist_spec() == s0.paths.hist_spec(),
                crate::api_spec::path_heard::tr_same(s0.paths, self.paths),
                forall|r: PathId| #[trigger] self.paths.has(r) == s0.paths.has(r),
                forall|r: PathId| #[trigger] self.paths.ever(r) == s0.paths.ever(r),
                forall|r: PathId| #[trigger] self.paths.path(r) == s0.paths.path(r) || s0.paths.has(r) && s0.paths.path(r).dcid == Some(cur@)
                    && self.paths.path(r) == crate::path::forgot_path(s0.paths.path(r), s0.never_under(r, cur@)),
                forall|k: int|
                    #![trigger ids[k]]
                    0 <= k < i && s0.paths.path(ids[k]).dcid == Some(cur@) ==> self.paths.path(ids[k]) == crate::path::forgot_path(
                        s0.paths.path(ids[k]),
                        s0.never_under(ids[k], cur@),
                    ),
            decreases n - i,
        {
            tick(Tracked(bud), 1);
            proof { self.paths.lemma_wf(); }
            let p = self.path_at(i);
            if opt_eq(self.paths.dcid(p), Some(cur)) {
                let ghost s1 = *self;
                proof {
                    assert(self.paths.has(p));
                    assert(self.paths.path(p) == s0.paths.path(p));
                }
                self.paths.forget_dcid(p, Ghost(s0.never_under(p, cur@)));
                proof {
                    self.paths.lemma_wf();
                    crate::api_spec::path_heard::lemma_tr_edit(s1.paths, self.paths, p);
                    crate::api_spec::path_heard::lemma_tr_trans(s0.paths, s1.paths, self.paths);
                    assert forall|r: PathId| #[trigger] self.paths.has(r) == s0.paths.has(r) by {
                        assert(s1.paths.has(r) == s0.paths.has(r));
                    }
                    assert forall|r: PathId| #[trigger] self.paths.ever(r) == s0.paths.ever(r) by {
                        assert(s1.paths.ever(r) == s0.paths.ever(r));
                    }
                    assert forall|r: PathId| #[trigger] self.paths.path(r) == s0.paths.path(r) || s0.paths.has(r) && s0.paths.path(r).dcid == Some(cur@)
                        && self.paths.path(r) == crate::path::forgot_path(s0.paths.path(r), s0.never_under(r, cur@)) by {
                        if r != p {
                            assert(self.paths.path(r) == s1.paths.path(r));
                        }
                    }
                    assert forall|k: int|
                        #![trigger ids[k]]
                        0 <= k < i + 1 && s0.paths.path(ids[k]).dcid == Some(cur@) implies self.paths.path(ids[k]) == crate::path::forgot_path(
                        s0.paths.path(ids[k]),
                        s0.never_under(ids[k], cur@),
                    ) by {
                        if ids[k] != p {
                            assert(self.paths.path(ids[k]) == s1.paths.path(ids[k]));
                        }
                    }
                }
            } else {
                proof {
                    assert forall|k: int|
                        #![trigger ids[k]]
                        0 <= k < i + 1 && s0.paths.path(ids[k]).dcid == Some(cur@) implies self.paths.path(ids[k]) == crate::path::forgot_path(
                        s0.paths.path(ids[k]),
                        s0.never_under(ids[k], cur@),
                    ) by {
                        if k == i {
                            assert(self.paths.path(p).dcid != Some(cur@));
                        }
                    }
                }
            }
            i += 1;
        }
        proof {
            assert forall|r: PathId| #[trigger] s0.paths.has(r) && s0.paths.path(r).dcid == Some(cur@) implies self.paths.path(r) == crate::path::forgot_path(
                s0.paths.path(r),
                s0.never_under(r, cur@),
            ) by {
                let k = choose|k: int| 0 <= k < ids.len() && ids[k] == r;
                assert(ids[k] == r);
            }
            assert(Connection::forgot_all(s0, self.paths, cur@));
            self.lemma_forgot(s0, a, q, cur@);
        }
        let ghost s2 = *self;
        proof { Budget::ask(bud, m_cid()); }
        self.hold_dcid(a, Some(cur));
        proof {
            crate::api_spec::path_heard::lemma_tr_trans(s0.paths, s2.paths, self.paths);
        }
    }

    /// `take_held_back`'s first half.
    #[verifier::spinoff_prover]
    proof fn lemma_forgot(&self, o: Connection, a: PathId, q: PathId, c: Seq<u8>)
        requires
            !o.closed_spec(),
            c.len() > 0,
            o.wf_rest(),
            o.dcids_weak(),
            a == o.paths.active_spec(),
            q != a,
            !o.not_stale(a),
            o.paths.has(q),
            o.paths.path(q).dcid == Some(c),
            forall|p: PathId| #[trigger] o.paths.has(p) && p != a && o.paths.path(p).dcid == Some(c) ==> o.paths.path(p).lone,
            !(c == o.ids@.client_scid && o.paths.path(o.hs_path).dcid == Some(c)),
            peer_has_cid(o.peer_cids.entries(), c),
            forall|i: int|
                0 <= i < o.peer_cids.entries().len() && !(#[trigger] o.peer_cids.entries()[i]).3 ==> o.peer_cids.entries()[i].1@ != c,
            *self == (Connection { paths: self.paths, ..o }),
            Connection::forgot_all(o, self.paths, c),
        ensures
            self.wf_rest_but(Some(c)),
            self.dcids_weak(),
            self.may_drop(a),
            self.may_take(a, c),
            forall|r: PathId| #[trigger] self.paths.has(r) && r != a ==> self.paths.path(r).dcid != Some(c),
            self.paths.has(a),
    {
        reveal(parts::wf_parts);
        o.paths.lemma_wf();
        self.paths.lemma_wf();
        let e = self.peer_cids.entries();
        let rc = self.peer_cids.received_cids();
        assert(o.paths.has(a));
        assert forall|r: PathId| #[trigger] o.paths.has(r) == self.paths.has(r) by {}
        assert(!peer_has_cid(e, o.paths.path(a).dcid->0));
        assert(self.paths.path(a) == o.paths.path(a));
        assert forall|r: PathId| #[trigger] self.paths.has(r) implies self.paths.path(r).dcid != Some(c) by {
            assert(o.paths.has(r));
        }
        assert(self.unused_unheld()) by {
            assert forall|r: PathId, i: int| #[trigger] self.paths.has(r) && 0 <= i < e.len() && !(#[trigger] e[i]).3 implies self.paths.path(r).dcid
                != Some(e[i].1@) by {
                assert(o.paths.has(r));
            }
        }
        self.lemma_forgot_hist(o, a, q, c);
        self.lemma_forgot_log(o, c);
        assert(self.wf_amp()) by {
            reveal(parts::wf_amp);
            assert forall|r: PathId| #[trigger] self.paths.ever(r) implies amp_ok(self.paths.amp_trace(r))
                && sent_entries(self.paths.amp_trace(r)) == log_sends(self.out_log@, r)
                && crate::api_spec::p6::resp_ok(self.out_log@, self.paths.path(r), r) by {
                assert(o.paths.ever(r));
                crate::api_spec::p6::lemma_resp_edit(o.out_log@, o.paths.path(r), self.paths.path(r), r);
            }
        }
        reveal(parts::wf_streams); reveal(parts::wf_epoch); reveal(parts::wf_solo); reveal(parts::wf_went); reveal(parts::wf_pn);
        Connection::lemma_epoch_kept(o, *self);
        assert(self.wf_solo());
    }

    proof fn lemma_forgot_log(&self, o: Connection, c: Seq<u8>)
        requires
            o.wf_log_paths(),
            self.out_log == o.out_log,
            Connection::forgot_all(o, self.paths, c),
        ensures
            self.wf_log_paths(),
    {
        reveal(parts::wf_log_paths);
        assert forall|i: int| 0 <= i < self.out_log@.len() implies #[trigger] self.paths.ever(self.out_log@[i].path) by {
            assert(o.paths.ever(self.out_log@[i].path));
        }
        assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_held(self.paths, #[trigger] self.out_log@[i]) by {
            let d = self.out_log@[i];
            assert(super::hist::dgram_held(o.paths, d));
            assert forall|j: int| 0 <= j < d.packets.len() implies cid_held(self.paths, d.path, (#[trigger] d.packets[j]).dcid) by {
                let y = d.packets[j].dcid;
                assert(cid_held(o.paths, d.path, y));
                assert(o.paths.ever(d.path) && self.paths.ever(d.path));
                let h = o.paths.path(d.path).dcids;
                if o.paths.has(d.path) && o.paths.path(d.path).dcid == Some(c) && o.never_under(d.path, c) {
                    assert(y != c);
                    let k = choose|k: int| 0 <= k < h.len() && h[k] == y;
                    assert(h.drop_last()[k] == y);
                }
            }
        }
        assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_spent(self.paths, #[trigger] self.out_log@[i]) by {
            let d = self.out_log@[i];
            assert(super::hist::dgram_spent(o.paths, d));
            if self.paths.path(d.path).lone {
                assert(self.paths.path(d.path) == o.paths.path(d.path));
            }
        }
    }

    #[verifier::spinoff_prover]
    proof fn lemma_forgot_hist(&self, o: Connection, a: PathId, q: PathId, c: Seq<u8>)
        requires
            o.wf_rest(),
            o.paths.has(q),
            q != a,
            o.paths.path(q).dcid == Some(c),
            forall|p: PathId| #[trigger] o.paths.has(p) && p != a && o.paths.path(p).dcid == Some(c) ==> o.paths.path(p).lone,
            o.paths.has(a),
            o.paths.path(a).dcid != Some(c),
            !(c == o.ids@.client_scid && o.paths.path(o.hs_path).dcid == Some(c)),
            peer_has_cid(o.peer_cids.entries(), c),
            forall|i: int|
                0 <= i < o.peer_cids.entries().len() && !(#[trigger] o.peer_cids.entries()[i]).3 ==> o.peer_cids.entries()[i].1@ != c,
            !o.closed_spec(),
            c.len() > 0,
            *self == (Connection { paths: self.paths, ..o }),
            Connection::forgot_all(o, self.paths, c),
        ensures
            self.wf_hist_but(Some(c)),
            crate::api_spec::cid_hist::cid_tied(self.peer_cids.received_cids(), c) ==> forall|r: PathId|
                !#[trigger] crate::api_spec::cid_hist::cid_held(self.paths, r, c),
    {
        reveal(parts::wf_hist); reveal(parts::wf_log_paths); reveal(parts::wf_parts);
        o.paths.lemma_wf();
        let (pa, pb) = (o.paths, self.paths);
        let e = self.peer_cids.entries();
        let rc = self.peer_cids.received_cids();
        assert(o.wf_hist() && o.wf_log_paths());
        assert(super::hist::hist_open(pa, e, rc));
        assert(cid_held(pa, q, c));
        assert(pa.path(q).lone);
        assert(super::hist::all_left(pa, pb, c)) by {
            assert forall|r: PathId| !(pa.has(r) && pa.path(r).dcid == Some(c)) implies #[trigger] pb.path(r) == pa.path(r) by {}
        }
        assert forall|r: PathId, y: Seq<u8>| #[trigger] cid_held(pb, r, y) implies cid_held(pa, r, y) by {
            assert(pa.ever(r) == pb.ever(r));
            let h = pa.path(r).dcids;
            if pa.has(r) && pa.path(r).dcid == Some(c) && o.never_under(r, c) {
                let k = choose|k: int| 0 <= k < h.drop_last().len() && h.drop_last()[k] == y;
                assert(h[k] == y);
            }
        }
        assert forall|r: PathId, y: Seq<u8>| y != c && #[trigger] cid_held(pa, r, y) implies cid_held(pb, r, y) by {
            assert(pa.ever(r) == pb.ever(r));
            let h = pa.path(r).dcids;
            if pa.has(r) && pa.path(r).dcid == Some(c) && o.never_under(r, c) {
                let k = choose|k: int| 0 <= k < h.len() && h[k] == y;
                assert(h.drop_last()[k] == y);
            }
        }
        // Tied: only paths that send with it now have it in their history, and nothing went under it on one of them.
        if cid_tied(rc, c) {
            assert forall|r: PathId| !#[trigger] cid_held(pb, r, c) by {
                if cid_held(pb, r, c) {
                    assert(cid_held(pa, r, c));
                    assert(cid_held(pa, r, pa.path(q).dcid->0));
                    assert(pa.has(r) && pa.path(r).dcid == Some(c));
                    assert(r != a);
                    assert(pa.path(r).lone);
                    self.lemma_never_under(o, r, c);
                    let h = pa.path(r).dcids;
                    assert(pb.path(r).dcids == h.drop_last());
                }
            }
        }
        assert(cid_held(pa, self.hs_path, self.ids@.client_scid));
        assert(cid_held(pb, self.hs_path, self.ids@.client_scid)) by {
            if self.ids@.client_scid == c && cid_tied(rc, c) {
                assert(cid_held(pa, self.hs_path, pa.path(q).dcid->0));
                assert(false);
            }
        }
        assert forall|x: Seq<u8>| cid_tied(rc, x) implies #[trigger] cid_joined(pb, x) by {
            assert(cid_joined(pa, x));
            if x == c {
                reveal(cid_joined);
            } else {
                assert forall|r: PathId| #[trigger] pb.path(r).peer_dcids == pa.path(r).peer_dcids by {}
                super::hist::lemma_joined_same(pa, pb, x);
            }
        }
        assert(cid_once(rc, c) ==> cid_tied(rc, c)) by {
            assert(c.len() > 0);
        }
        assert forall|r: PathId| #[trigger] pa.has(r) && crate::path::proven(pa.path(r)) implies crate::path::proven(pb.path(r)) by {}
        assert(pa.has(self.hs_path)) by { assert(pa.wf()); }
        assert(pb.path(self.hs_path).amp_trace == pa.path(self.hs_path).amp_trace && pb.path(self.hs_path).state == pa.path(self.hs_path).state);
        assert(crate::api_spec::home_ids::by_handshake(pb, self.hs_path) == crate::api_spec::home_ids::by_handshake(pa, self.hs_path));
        super::hist::lemma_forgot_open(pa, pb, e, rc, c);
        super::hist::lemma_forgot_home(pa, pb, e, rc, self.hs_path, c);
        assert(parts::used_held(pb, e, self.peer_cids.current_spec(), false, Some(c))) by {
            reveal(parts::used_all);
            let cur = self.peer_cids.current_spec();
            assert(parts::used_held(pa, e, cur, false, None));
            assert forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).3 && e[i].0 != cur && Some(c) != Some(e[i].1@) implies crate::api_spec::p10a::given_once(
                pb, e[i].1@) by {
                assert(crate::api_spec::p10a::given_once(pa, e[i].1@));
                let r = choose|r: PathId| #[trigger] cid_held(pa, r, e[i].1@);
                assert(cid_held(pb, r, e[i].1@));
            }
        }
    }

    /// A `lone` path that sends with a tied `c` has it last and only there in its history, and nothing went under it on that path.
    proof fn lemma_never_under(&self, o: Connection, r: PathId, c: Seq<u8>)
        requires
            o.wf_rest(),
            !o.closed_spec(),
            o.paths.has(r),
            o.paths.path(r).dcid == Some(c),
            o.paths.path(r).lone,
            crate::api_spec::cid_hist::cid_tied(o.peer_cids.received_cids(), c),
        ensures
            o.never_under(r, c),
    {
        reveal(parts::wf_hist); reveal(parts::wf_log_paths); reveal(parts::wf_parts);
        o.paths.lemma_wf();
        assert(o.wf_hist() && o.wf_log_paths());
        assert(super::hist::hist_open(o.paths, o.peer_cids.entries(), o.peer_cids.received_cids()));
        let h = o.paths.path(r).dcids;
        assert(cid_held(o.paths, r, c));
        assert(!h.drop_last().contains(c));
        let k = choose|k: int| 0 <= k < h.len() && h[k] == c;
        if k < h.len() - 1 {
            assert(h.drop_last()[k] == c);
        }
        assert forall|i: int, j: int| 0 <= i < o.out_log@.len() && o.out_log@[i].path == r && 0 <= j < o.out_log@[i].packets.len() implies (
        #[trigger] o.out_log@[i].packets[j]).dcid != c by {
            assert(super::hist::dgram_spent(o.paths, o.out_log@[i]));
        }
    }

    /// `q` takes the DCID of path `r`, on which the peer used the same ID of ours: its §9.5 MAY.
    #[verifier::spinoff_prover]
    fn share_dcid(&mut self, q: PathId, r: PathId)
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            old(self).paths.has(r),
            old(self).paths.path(r).dcid is Some,
            old(self).not_stale(r),
            old(self).paths.path(q).peer_used is Some,
            old(self).paths.path(r).peer_used == old(self).paths.path(q).peer_used,
            old(self).paths.path(q).dcid != old(self).paths.path(r).dcid,
            old(self).may_drop(q),
        ensures
            final(self).wf_rest(),
            final(self).dcids_weak(),
            Connection::n9_kept(*old(self), *final(self)),
            Connection::moved_dcid(*old(self), *final(self)),
            final(self).crypto_same(*old(self)),
            final(self).amp_grew(*old(self)),
            final(self).frames_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            kept_lone(old(self).paths, final(self).paths, q),
            final(self).paths.path(q).state == old(self).paths.path(q).state,
            usable(final(self).paths.path(q)) == usable(old(self).paths.path(q)),
            final(self).peer_used_kept(*old(self)),
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
            final(self).paths.path(q).dcid == old(self).paths.path(r).dcid,
    {
        let d = self.held_dcid(r);
        proof {
            self.lemma_may_share(q, r, d@);
        }
        self.join_dcid(q, r, d.as_slice());
    }

    /// `q` takes `cur`, which every other holder has under `q`'s ID of ours.
    #[verifier::spinoff_prover]
    fn use_current(&mut self, q: PathId, cur: &[u8])
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            old(self).paths.path(q).dcid != Some(cur@),
            old(self).may_drop(q),
            cur@.len() <= MAX_CID_LEN,
            peer_has_cid(old(self).peer_cids.entries(), cur@),
            forall|i: int|
                0 <= i < old(self).peer_cids.entries().len() && !(#[trigger] old(self).peer_cids.entries()[i]).3
                    ==> old(self).peer_cids.entries()[i].1@ != cur@,
            forall|p: PathId|
                #[trigger] old(self).paths.has(p) && p != q && old(self).paths.path(p).dcid == Some(cur@)
                    ==> old(self).paths.path(p).peer_used is Some && old(self).paths.path(p).peer_used == old(self).paths.path(q).peer_used,
        ensures
            final(self).wf_rest(),
            final(self).dcids_weak(),
            Connection::n9_kept(*old(self), *final(self)),
            Connection::moved_dcid(*old(self), *final(self)),
            final(self).crypto_same(*old(self)),
            final(self).amp_grew(*old(self)),
            final(self).frames_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            kept_lone(old(self).paths, final(self).paths, q),
            final(self).paths.path(q).state == old(self).paths.path(q).state,
            usable(final(self).paths.path(q)) == usable(old(self).paths.path(q)),
            final(self).peer_used_kept(*old(self)),
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
            final(self).paths.path(q).dcid == Some(cur@),
    {
        proof { reveal(Connection::moved_dcid); }
        proof { reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            self.lemma_cur_may(q, cur@);
        }
        if let Some(r) = self.a_holder(q, cur) {
            self.join_dcid(q, r, cur);
            return;
        }
        let ghost s0 = *self;
        self.leave_lone(q);
        let ghost s1 = *self;
        proof {
            assert(lone_off(s0.paths.path(q), s1.paths.path(q)));
            self.lemma_still_may_take(s0, q, cur@);
            self.lemma_rest_but(Some(cur@));
        }
        self.hold_dcid(q, Some(cur));
        proof {
            Connection::lemma_rx_quiet_trans(s0, s1, *self);
            assert forall|p: PathId| p != q implies lone_off(s0.paths.path(p), #[trigger] self.paths.path(p)) by {
                assert(lone_off(s0.paths.path(p), s1.paths.path(p)));
            }
        }
    }

    /// A path other than `q` that sends with `c`, a `lone` one if there is one.
    fn a_holder(&self, q: PathId, c: &[u8]) -> (r: Option<PathId>)
        requires
            self.paths.wf(),
        ensures
            r matches Some(p) ==> p != q && self.paths.has(p) && self.paths.path(p).dcid == Some(c@),
    {
        proof { self.paths.lemma_wf(); }
        let n = self.paths.len();
        let mut found: Option<PathId> = None;
        let mut i: usize = 0;
        while i < n
            invariant
                self.paths.wf(),
                n == self.paths.ids().len(),
                i <= n,
                found matches Some(p) ==> p != q && self.paths.has(p) && self.paths.path(p).dcid == Some(c@),
            decreases n - i,
        {
            let p = self.path_at(i);
            if p != q && opt_eq(self.paths.dcid(p), Some(c)) && (found.is_none() || self.paths.lone(p)) {
                found = Some(p);
            }
            i += 1;
        }
        found
    }

    /// `c` is about to be another path's too: its holder stops being `lone`.
    #[verifier::spinoff_prover]
    pub(super) fn unlone(&mut self, c: &[u8])
        requires
            old(self).wf_rest(),
        ensures
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            final(self).wf_rest(),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).paths.retired_spec() == old(self).paths.retired_spec(),
            final(self).paths.hist_spec() == old(self).paths.hist_spec(),
            forall|q: PathId| lone_off(old(self).paths.path(q), #[trigger] final(self).paths.path(q)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && final(self).paths.path(q).dcid == Some(c@) ==> !final(self).paths.path(q).lone,
            Connection::lone_left(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        self.paths.unlone(c);
        proof {
            self.lemma_unloned(s0);
            self.lemma_lone_only(s0);
        }
    }

    /// What a change of `lone` alone leaves as it was.
    pub(super) open(super) spec fn lone_left(o: Connection, c: Connection) -> bool {
        &&& Connection::n9_kept(o, c)
        &&& Connection::rx_quiet(o, c)
        &&& Connection::crx_kept(o, c)
        &&& Connection::rs_kept(o, c)
        &&& Connection::streams_cut(o, c)
        &&& c.amp_grew(o)
        &&& c.frames_kept(o)
        &&& c.clocks_kept(o)
        &&& c.peer_used_kept(o)
        &&& o.dcids_weak() ==> c.dcids_weak()
        &&& forall|q: PathId| #[trigger] c.not_stale(q) == o.not_stale(q)
        &&& o.stranded() ==> c.stranded()
    }

    proof fn lemma_lone_only(&self, o: Connection)
        requires
            o.wf_rest(),
            *self == (Connection { paths: self.paths, ..o }),
            self.paths.wf(),
            self.paths.ids() == o.paths.ids(),
            self.paths.active_spec() == o.paths.active_spec(),
            self.paths.retired_spec() == o.paths.retired_spec(),
            forall|q: PathId| #[trigger] self.paths.path(q) == (SpecPath { lone: self.paths.path(q).lone, ..o.paths.path(q) }),
        ensures
            Connection::lone_left(o, *self),
    {
        assert(crate::api_spec::path_heard::tr_same(o.paths, self.paths)) by {
            reveal(crate::api_spec::path_heard::tr_same);
            assert forall|q: PathId| #[trigger] self.paths.ever(q) == o.paths.ever(q) by {}
            assert forall|q: PathId| #[trigger] crate::api_spec::path_heard::tr(self.paths, q) == crate::api_spec::path_heard::tr(o.paths, q) by {
                assert(self.paths.path(q).amp_trace == o.paths.path(q).amp_trace);
            }
        }
        assert forall|q: PathId| #[trigger] self.paths.has(q) == o.paths.has(q) by {}
        assert forall|q: PathId| #[trigger] self.paths.state_spec(q) == o.paths.state_spec(q) by {}
        assert(self.paths.path(self.paths.active_spec()).dcid == o.paths.path(o.paths.active_spec()).dcid);
        assert forall|q: PathId| #[trigger] self.not_stale(q) == o.not_stale(q) by {
            assert(self.paths.path(q).dcid == o.paths.path(q).dcid);
        }
        if o.dcids_weak() {
            assert(self.unused_unheld()) by {
                let e = self.peer_cids.entries();
                assert forall|r: PathId, i: int| #[trigger] self.paths.has(r) && 0 <= i < e.len() && !(#[trigger] e[i]).3 implies self.paths.path(r).dcid
                    != Some(e[i].1@) by {
                    assert(o.paths.has(r));
                    assert(self.paths.path(r).dcid == o.paths.path(r).dcid);
                }
            }
        }
        assert(self.peer_used_kept(o));
        if o.stranded() {
            assert forall|r: PathId| #[trigger] self.paths.has(r) && r != self.paths.active_spec() implies !self.is_home(r) by {
                assert(o.paths.has(r));
                assert(!o.is_home(r));
                assert(self.paths.path(r) == (SpecPath { lone: self.paths.path(r).lone, ..o.paths.path(r) }));
            }
            let (x, y) = choose|x: PathId, y: PathId| #[trigger] o.paths.has(x) && #[trigger] o.paths.has(y) && x != y;
            assert(self.paths.has(x) && self.paths.has(y));
            if self.phase_spec() is Closed {
                let (e, rc) = (self.peer_cids.entries(), self.peer_cids.received_cids());
                assert forall|i: int| 0 <= i < e.len() && crate::api_spec::cid_hist::cid_once(rc, (#[trigger] e[i]).1@) implies exists|r: PathId| #[trigger] self.paths.has(r)
                    && self.paths.path(r).dcid == Some(e[i].1@) by {
                    let r = choose|r: PathId| #[trigger] o.paths.has(r) && o.paths.path(r).dcid == Some(e[i].1@);
                    assert(self.paths.has(r) && self.paths.path(r).dcid == o.paths.path(r).dcid);
                }
                assert forall|q: PathId| #[trigger] self.paths.has(q) && self.paths.path(q).dcid is Some implies o.paths.has(q)
                    && self.paths.path(q).dcid == o.paths.path(q).dcid && self.paths.path(q).dcids == o.paths.path(q).dcids by {
                    assert(self.paths.path(q) == (SpecPath { lone: self.paths.path(q).lone, ..o.paths.path(q) }));
                }
                crate::api_spec::p10a::lemma_records_kept(o.paths, self.paths);
            }
        }
    }

    proof fn lemma_unloned(&self, o: Connection)
        requires
            o.wf_rest(),
            *self == (Connection { paths: self.paths, ..o }),
            self.paths.wf(),
            self.paths.ids() == o.paths.ids(),
            self.paths.active_spec() == o.paths.active_spec(),
            self.paths.retired_spec() == o.paths.retired_spec(),
            self.paths.hist_spec() == o.paths.hist_spec(),
            forall|q: PathId| lone_off(o.paths.path(q), #[trigger] self.paths.path(q)),
        ensures
            self.wf_rest(),
    {
        reveal(parts::wf_parts); reveal(parts::wf_streams); reveal(parts::wf_amp); reveal(parts::wf_log_paths); reveal(parts::wf_epoch);
        reveal(parts::wf_solo); reveal(parts::wf_went); reveal(parts::wf_pn);
        assert forall|q: PathId| #[trigger] o.paths.has(q) == self.paths.has(q) by {}
        assert(super::hist::hist_kept(o.paths, self.paths)) by {
            assert forall|q: PathId| #[trigger] self.paths.ever(q) implies o.paths.ever(q) by {}
        }
        super::hist::lemma_proof_same_but_lone(o.paths, self.paths, o.hs_path);
        self.lemma_hist_same(o);
        assert forall|q: PathId| #[trigger] self.paths.ever(q) implies amp_ok(self.paths.amp_trace(q))
            && sent_entries(self.paths.amp_trace(q)) == log_sends(self.out_log@, q)
            && crate::api_spec::p6::resp_ok(self.out_log@, self.paths.path(q), q) by {
            assert(o.paths.ever(q));
            crate::api_spec::p6::lemma_resp_edit(o.out_log@, o.paths.path(q), self.paths.path(q), q);
        }
        assert forall|i: int| 0 <= i < self.out_log@.len() implies #[trigger] self.paths.ever(self.out_log@[i].path) by {
            assert(o.paths.ever(self.out_log@[i].path));
        }
        assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_held(self.paths, #[trigger] self.out_log@[i]) by {
            let d = self.out_log@[i];
            assert(super::hist::dgram_held(o.paths, d));
            assert forall|j: int| 0 <= j < d.packets.len() implies crate::api_spec::cid_hist::cid_held(self.paths, d.path, (#[trigger] d.packets[j]).dcid) by {
                assert(crate::api_spec::cid_hist::cid_held(o.paths, d.path, d.packets[j].dcid));
            }
        }
        assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_spent(self.paths, #[trigger] self.out_log@[i]) by {
            assert(super::hist::dgram_spent(o.paths, self.out_log@[i]));
        }
    }

    /// `Paths::set_dcid`, keeping everything but `wf_dcids`.
    #[verifier::spinoff_prover]
    pub(super) fn put_dcid(&mut self, q: PathId, d: Option<&[u8]>)
        requires
            old(self).wf_rest_but(opt_slice_view(d)),
            old(self).paths.has(q),
            d matches Some(c) ==> c@.len() <= MAX_CID_LEN,
            // §9.5: `q`'s DCID may go, and `d` may be given to it.
            old(self).may_drop(q),
            d matches Some(c) ==> old(self).may_take(q, c@),
        ensures
            final(self).paths.hist_spec() == old(self).paths.hist_spec(),
            Connection::n9_kept(*old(self), *final(self)),
            Connection::moved_dcid(*old(self), *final(self)),
            final(self).crypto_same(*old(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).frames_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            kept(old(self).paths, final(self).paths, q),
            final(self).paths.path(q) == crate::path::dcid_set(
                old(self).paths.path(q),
                opt_slice_view(d),
                !old(self).closed_spec(),
            ),
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); reveal(Connection::moved_dcid); }
        let ghost s0 = *self;
        self.paths.set_dcid(q, d, Ghost(!(self.lc.phase_spec() is Closed)));
        proof {
            self.peer_cids.lemma_wf();
            super::hist::lemma_hist_set(s0.paths, self.paths, s0.peer_cids.entries(), s0.peer_cids.received_cids(), s0.closed_spec(),
                s0.hs_path, s0.ids@.client_scid, q, opt_slice_view(d), s0.peer_cids.current_spec());
            assert forall|c: Seq<u8>| #[trigger] s0.paths.path(q).dcids.contains(c) implies self.paths.path(q).dcids.contains(c) by {
                assert(crate::api_spec::cid_hist::cid_held(s0.paths, q, c));
                assert(crate::api_spec::cid_hist::cid_held(self.paths, q, c));
            }
            self.lemma_path_edit(s0, q);
        }
    }

    /// §9.5: `q` takes `d`, which is no unused CID, and which any other path holds only if the peer's reuse
    /// of our CIDs joins the two (`may_take`; its MAY: the peer used the same CID from a new address).
    pub(super) fn hold_dcid(&mut self, q: PathId, d: Option<&[u8]>)
        requires
            old(self).wf_rest_but(opt_slice_view(d)),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            q == old(self).paths.active_spec() ==> d is Some,
            // §9.5: `q`'s DCID may go, and `d` may be given to it.
            old(self).may_drop(q),
            d matches Some(c) ==> old(self).may_take(q, c@),
            d matches Some(c) ==> {
                &&& c@.len() <= MAX_CID_LEN
                &&& forall|i: int|
                    0 <= i < old(self).peer_cids.entries().len() && !(
                    #[trigger] old(self).peer_cids.entries()[i]).3 ==> old(
                        self,
                    ).peer_cids.entries()[i].1@ != c@
            },
        ensures
            final(self).paths.hist_spec() == old(self).paths.hist_spec(),
            Connection::n9_kept(*old(self), *final(self)),
            Connection::moved_dcid(*old(self), *final(self)),
            final(self).crypto_same(*old(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            kept(old(self).paths, final(self).paths, q),
            final(self).paths.path(q) == crate::path::dcid_set(
                old(self).paths.path(q),
                opt_slice_view(d),
                !old(self).closed_spec(),
            ),
            final(self).peer_used_kept(*old(self)),
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(Connection::moved_dcid); }
        let ghost s0 = *self;
        self.put_dcid(q, d);
        proof {
            self.lemma_unheld_edit(s0, q);
        }
    }

    /// `self` is `o` with `use_next`'s mark on `c`: no path holds `c`, and CIDs stay active.
    pub(super) proof fn lemma_marked(&self, o: Connection, c: Seq<u8>)
        requires
            o.peer_cids.wf(),
            self.peer_cids.wf(),
            o.unused_unheld(),
            self.paths == o.paths,
            exists|i: int|
                0 <= i < o.peer_cids.entries().len() && !(#[trigger] o.peer_cids.entries()[i]).3 && c
                    == o.peer_cids.entries()[i].1@ && self.peer_cids.entries() == o.peer_cids.entries().update(
                    i,
                    (
                        o.peer_cids.entries()[i].0,
                        o.peer_cids.entries()[i].1,
                        o.peer_cids.entries()[i].2,
                        true,
                        o.peer_cids.entries()[i].4,
                    ),
                ),
        ensures
            self.unused_unheld(),
            c.len() <= MAX_CID_LEN,
            forall|r: PathId| #[trigger] o.paths.has(r) ==> o.paths.path(r).dcid != Some(c),
            forall|i: int|
                0 <= i < self.peer_cids.entries().len() && !(#[trigger] self.peer_cids.entries()[i]).3
                    ==> self.peer_cids.entries()[i].1@ != c,
            forall|x: Seq<u8>| #[trigger]
                peer_has_cid(self.peer_cids.entries(), x) == peer_has_cid(o.peer_cids.entries(), x),
    {
        let e0 = o.peer_cids.entries();
        let e1 = self.peer_cids.entries();
        let w = choose|w: int|
            0 <= w < e0.len() && !(#[trigger] e0[w]).3 && c == e0[w].1@ && e1 == e0.update(
                w,
                (e0[w].0, e0[w].1, e0[w].2, true, e0[w].4),
            );
        o.peer_cids.lemma_wf();
        assert(e0[w].1@.len() <= MAX_CID_LEN);
        assert forall|r: PathId| #[trigger] o.paths.has(r) implies o.paths.path(r).dcid != Some(c) by {
            assert(!e0[w].3);
        }
        assert forall|q: PathId, i: int|
            #[trigger] self.paths.has(q) && 0 <= i < e1.len() && !(#[trigger] e1[i]).3 implies self.paths.path(q).dcid
            != Some(e1[i].1@) by {
            assert(i != w);
            assert(e1[i] == e0[i]);
            assert(!e0[i].3);
        }
        assert forall|i: int| 0 <= i < e1.len() && !(#[trigger] e1[i]).3 implies e1[i].1@ != c by {
            assert(i != w);
            assert(e1[i] == e0[i]);
            if i < w {
                assert(e0[i].1@ != e0[w].1@);
            } else {
                assert(e0[w].1@ != e0[i].1@);
            }
        }
        assert forall|x: Seq<u8>| #[trigger] peer_has_cid(e1, x) == peer_has_cid(e0, x) by {
            if peer_has_cid(e1, x) {
                let i = choose|i: int| 0 <= i < e1.len() && (#[trigger] e1[i]).1@ == x;
                assert(e0[i].1@ == x);
            }
            if peer_has_cid(e0, x) {
                let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).1@ == x;
                assert(e1[i].1@ == x);
            }
        }
    }

    /// `use_next`'s mark keeps the histories.
    proof fn lemma_marked_hist(&self, o: Connection, c: Seq<u8>)
        requires
            o.wf_hist(),
            o.wf_went(),
            self.peer_cids.wf(),
            self.peer_cids.received_cids() == o.peer_cids.received_cids(),
            self.peer_cids.current_spec() == o.peer_cids.current_spec(),
            exists|i: int|
                0 <= i < o.peer_cids.entries().len() && !(#[trigger] o.peer_cids.entries()[i]).3 && c
                    == o.peer_cids.entries()[i].1@ && self.peer_cids.entries() == o.peer_cids.entries().update(
                    i,
                    (
                        o.peer_cids.entries()[i].0,
                        o.peer_cids.entries()[i].1,
                        o.peer_cids.entries()[i].2,
                        true,
                        o.peer_cids.entries()[i].4,
                    ),
                ),
            *self == (Connection { peer_cids: self.peer_cids, ..o }),
        ensures
            self.wf_hist_but(Some(c)),
            self.wf_went(),
            forall|s: u64| crate::cid_went::went(o.peer_cids.entries(), s) ==> #[trigger] crate::cid_went::went(self.peer_cids.entries(), s),
            forall|s: u64, p: u64| #![trigger crate::cid_went::went_on(self.peer_cids.entries(), s, p)] crate::cid_went::went_on(o.peer_cids.entries(), s, p) ==> crate::cid_went::went_on(self.peer_cids.entries(), s, p),
    {
        let e0 = o.peer_cids.entries();
        let e1 = self.peer_cids.entries();
        let w = choose|w: int|
            0 <= w < e0.len() && !(#[trigger] e0[w]).3 && c == e0[w].1@ && e1 == e0.update(
                w,
                (e0[w].0, e0[w].1, e0[w].2, true, e0[w].4),
            );
        let rc = o.peer_cids.received_cids();
        assert(self.wf_went()) by {
            reveal(parts::wf_went);
            assert forall|i: int| 0 <= i < e1.len() && (#[trigger] e1[i]).4 != 0 implies crate::cid_went::gone_under(o.out_log@, e1[i].1@) by {
                assert(e0[i].4 != 0);
            }
            assert forall|i: int, p: u64| 0 <= i < e1.len() && #[trigger] crate::cid::sent_on(e1[i].4, p) implies crate::cid_went::gone_on(o.out_log@, e1[i].1@, p) by {
                assert(crate::cid::sent_on(e0[i].4, p));
            }
        }
        self.peer_cids.lemma_wf();
        super::hist::lemma_step_marked(e0, e1, rc, w);
        crate::cid_went::lemma_went_one(e0, e1, w);
        super::hist::lemma_hist_cids(o.paths, e0, rc, e1, rc, o.closed_spec(), o.hs_path, o.ids@.client_scid);
        assert forall|j: int| 0 <= j < e1.len() && (#[trigger] e1[j]).3 && e1[j].0 != self.peer_cids.current_spec() && Some(c) != Some(e1[j].1@) implies exists|i: int|
            0 <= i < e0.len() && (#[trigger] e0[i]).1@ == e1[j].1@ && e0[i].3 && e0[i].0 != o.peer_cids.current_spec() by {
            assert(j != w);
            assert(e0[j] == e1[j]);
        }
        super::hist::lemma_used_step(o.paths, e0, o.peer_cids.current_spec(), e1, self.peer_cids.current_spec(), o.closed_spec(), Some(c));
    }

    /// `hold_dcid` of a CID that `q` just took unused: nothing went under it on `q`, so while open the path is `lone` (split from `fresh_dcid`
    /// for the rlimit).
    #[verifier::spinoff_prover]
    fn hold_fresh(&mut self, q: PathId, c: &[u8])
        requires
            old(self).wf_rest_but(Some(c@)),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            old(self).may_drop(q),
            old(self).may_take(q, c@),
            c@.len() <= MAX_CID_LEN,
            forall|i: int|
                0 <= i < old(self).peer_cids.entries().len() && !(#[trigger] old(self).peer_cids.entries()[i]).3
                    ==> old(self).peer_cids.entries()[i].1@ != c@,
            !old(self).closed_spec() ==> (crate::api_spec::cid_hist::cid_tied(old(self).peer_cids.received_cids(), c@)
                ==> !crate::api_spec::cid_hist::cid_held(old(self).paths, q, c@) && forall|r: PathId| #[trigger] crate::api_spec::cid_hist::cid_held(
                old(self).paths, r, c@) ==> old(self).paths.has(r) && old(self).paths.path(r).dcid == Some(c@)),
            peer_has_cid(old(self).peer_cids.entries(), c@),
        ensures
            final(self).paths.hist_spec() == old(self).paths.hist_spec(),
            Connection::n9_kept(*old(self), *final(self)),
            Connection::moved_dcid(*old(self), *final(self)),
            final(self).crypto_same(*old(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            kept(old(self).paths, final(self).paths, q),
            final(self).paths.path(q) == (SpecPath {
                lone: final(self).paths.path(q).lone,
                ..crate::path::dcid_set(old(self).paths.path(q), Some(c@), !old(self).closed_spec())
            }),
            final(self).peer_used_kept(*old(self)),
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(Connection::moved_dcid); }
        let ghost s1 = *self;
        self.hold_dcid(q, Some(c));
        if !self.is_closed() {
            let ghost s2 = *self;
            proof {
                reveal(parts::wf_parts);
                self.paths.lemma_wf();
                assert(s2.paths.has(q));
            }
            self.paths.set_lone(q, true);
            proof {
                self.lemma_made_lone(s1, s2, q, c@);
                Connection::lemma_rx_quiet_trans(s1, s2, *self);
            }
        }
    }

    /// `q` takes an unused CID, its own; false, with nothing changed, if there is none.
    #[verifier::spinoff_prover]
    pub(super) fn fresh_dcid(&mut self, q: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            old(bud).n() >= crate::cid::c_pc_walk(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            old(self).may_drop(q),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            Connection::ids_kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk(),
            final(self).paths.hist_spec() == old(self).paths.hist_spec(),
            Connection::n9_kept(*old(self), *final(self)),
            Connection::moved_dcid(*old(self), *final(self)),
            final(self).crypto_same(*old(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            kept(old(self).paths, final(self).paths, q),
            forall|x: Seq<u8>| #[trigger]
                peer_has_cid(final(self).peer_cids.entries(), x) == peer_has_cid(
                    old(self).peer_cids.entries(),
                    x,
                ),
            final(self).peer_used_kept(*old(self)),
            r ==> final(self).not_stale(q) && final(self).paths.path(q).dcid is Some,
            r ==> !crate::api_spec::p10a::all_used(old(self).peer_cids.entries()),
            final(self).paths.path(q).state == old(self).paths.path(q).state,
            final(self).paths.path(q).mtu_failed == old(self).paths.path(q).mtu_failed,
            final(self).paths.path(q).mtu_ok == old(self).paths.path(q).mtu_ok,
            final(self).paths.path(q).challenge == old(self).paths.path(q).challenge,
            final(self).paths.path(q).past == old(self).paths.path(q).past,
            final(self).paths.path(q).owed == old(self).paths.path(q).owed,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            !r ==> final(self).paths == old(self).paths && final(self).peer_cids == old(self).peer_cids,
            !r ==> final(bud).asked() <= old(bud).asked(),
            !r ==> forall|i: int|
                0 <= i < old(self).peer_cids.entries().len() ==> (
                #[trigger] old(self).peer_cids.entries()[i]).3,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(Connection::moved_dcid); }
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        match self.peer_cids.use_next(Tracked(bud)) {
            None => false,
            Some(c) => {
                proof {
                    self.lemma_marked(s0, c@);
                    self.lemma_marked_hist(s0, c@);
                    assert(!super::hist::cid_in_use(self.paths, c@));
                    self.lemma_may_first(q, c@);
                    // never held: a live ID that a path held is a used one
                    if !self.closed_spec() && crate::api_spec::cid_hist::cid_tied(s0.peer_cids.received_cids(), c@) {
                        reveal(parts::wf_hist);
                        assert(s0.wf_hist());
                        let e = s0.peer_cids.entries();
                        let w = choose|w: int| 0 <= w < e.len() && !(#[trigger] e[w]).3 && c@ == e[w].1@;
                        assert forall|r: PathId| !#[trigger] crate::api_spec::cid_hist::cid_held(self.paths, r, c@) by {
                            if crate::api_spec::cid_hist::cid_held(self.paths, r, c@) {
                                assert(crate::api_spec::cid_hist::cid_held(s0.paths, r, e[w].1@));
                            }
                        }
                    }
                }
                proof { Budget::ask(bud, m_cid()); }
                self.hold_fresh(q, c.as_slice());
                true
            },
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
    //# more than one destination address.
    /// Gives `q`, if it has none, the active path's DCID if that is empty (the client chose no CID: there is nothing else to
    /// send to, and nothing to link, §9.5) or if the peer used one CID on both (§9.5 MAY, NAT rebinding), else an unused CID,
    /// else the DCID of any other path on which the peer used the CID it used on `q` (the same MAY).
    /// With none of these it stays None: nothing is sent to `q`.
    /// The path to revert to has an unused ID before `q` has one (`feed_home`).
    #[verifier::spinoff_prover]
    pub(super) fn assign_dcid(&mut self, q: PathId, _rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= c_assign(),
            old(self).wf(),
            !old(self).pend@.stranding,
            old(self).paths.has(q),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 4 * m_cid(),
            old(bud).n() - final(bud).n() <= c_assign(),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).peer_used_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            // RFC 9000 §9: a client with a zero-length CID can be answered at any address.
            old(self).peer_cids.zero_len_spec() ==> final(self).paths.path(q).dcid is Some,
            // RFC 9000 §9.5: `q` stays without only if no path has a DCID that the peer's reuse lets `q` share, and no ID is unused.
            final(self).paths.path(q).dcid is None ==> none_to_share(final(self).paths, q) && none_heard_with(final(self).paths, q)
                && crate::api_spec::p10a::all_used(final(self).peer_cids.entries()),
            // ... and, while anything may be sent, each was given to some path.
            final(self).paths.path(q).dcid is None && !(final(self).lc.phase_spec() is Closed)
                ==> crate::api_spec::p10a::all_given(final(self).paths, final(self).peer_cids.entries()),
            final(self).paths.path(q).dcid is None && !(final(self).lc.phase_spec() is Closed)
                ==> crate::api_spec::p10a::all_held(final(self).paths, final(self).peer_cids.entries(), final(self).peer_cids.received_cids()),
    {
        let ghost s0 = *self;
        self.feed_home(Tracked(bud));
        let ghost s1 = *self;
        self.assign_bare(q, Tracked(bud));
        proof {
            Connection::lemma_rx_quiet_trans(s0, s1, *self);
            crate::api_spec::path_heard::lemma_tr_trans(s0.paths, s1.paths, self.paths);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
    //# To protect the connection from failing due to such a spurious
    //# migration, an endpoint MUST revert to using the last validated peer
    //# address when validation of a new peer address fails.
    /// While the active path is not usable, the path to revert to, if it has no ID, takes an unused one, if there is one.
    #[verifier::spinoff_prover]
    fn feed_home(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= crate::cid::c_pc_walk(),
            old(self).wf(),
            !old(self).pend@.stranding,
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk(),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).peer_used_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).peer_cids.zero_len_spec() == old(self).peer_cids.zero_len_spec(),
    {
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
            self.lemma_weak_of_wf();
            self.lemma_grew_same(*self);
            crate::api_spec::path_heard::lemma_tr_refl(self.paths);
        }
        if self.rank(self.paths.active()) > 0 {
            return;
        }
        if let Some(v) = self.paths.last_validated() {
            if self.paths.dcid(v).is_none() {
                let ghost s0 = *self;
                self.fresh_dcid(v, Tracked(bud));
                proof {
                    assert forall|r: PathId| #[trigger] self.paths.has(r) implies self.not_stale(r) by {
                        assert(s0.paths.has(r));
                        assert(s0.not_stale(r));
                    }
                    self.lemma_wf_of_weak();
                }
            }
        }
    }

    /// `q` takes the DCID of `r`, a path the peer used one CID of ours on with it: the peer linked the two itself, which the same CID from
    /// us does not do again (RFC 9000 §9.5). `assign_bare`'s last way, and `leave_active`'s (apart for the rlimit).
    #[verifier::spinoff_prover]
    fn take_rebound(&mut self, q: PathId, r: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            old(self).paths.has(r),
            old(self).may_drop(q),
            old(self).paths.path(r).dcid is Some,
            old(self).not_stale(r),
            old(self).paths.path(q).dcid != old(self).paths.path(r).dcid,
            crate::api_spec::cid_hist::cid_rebound(old(self).paths, r, q),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            final(bud).n() == old(bud).n(),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).peer_used_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
            final(self).peer_cids == old(self).peer_cids,
            final(self).paths.path(q).dcid == old(self).paths.path(r).dcid,
            final(self).paths.path(q).dcid is Some,
            forall|p: PathId| p != q ==> #[trigger] final(self).paths.path(p).dcid == old(self).paths.path(p).dcid,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            Connection::streams_cut(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            kept_lone(old(self).paths, final(self).paths, q),
            usable(final(self).paths.path(q)) == usable(old(self).paths.path(q)),
    {
        proof { reveal(parts::wf_parts); }
        proof { Budget::ask(bud, m_cid()); }
        let d = self.held_dcid(r);
        proof { self.lemma_may_rebound(q, r, d@); }
        proof { Budget::ask(bud, m_cid()); }
        self.join_dcid(q, r, d.as_slice());
    }

    /// `q` takes `c`, which `r` sends with. An `r` that nothing went under it on leaves `q` `lone` too: a share sends nothing. The ID
    /// that `q` leaves stops being `lone` (split for the rlimit).
    #[verifier::spinoff_prover]
    fn join_dcid(&mut self, q: PathId, r: PathId, c: &[u8])
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            old(self).paths.has(r),
            old(self).paths.path(r).dcid == Some(c@),
            c@.len() <= MAX_CID_LEN,
            peer_has_cid(old(self).peer_cids.entries(), c@),
            forall|i: int|
                0 <= i < old(self).peer_cids.entries().len() && !(#[trigger] old(self).peer_cids.entries()[i]).3
                    ==> old(self).peer_cids.entries()[i].1@ != c@,
            old(self).may_take(q, c@),
            // `q`'s own ID may go once it is no `lone` path's.
            old(self).paths.path(q).dcid != Some(c@),
            old(self).closed_spec() || super::hist::dcid_free(old(self).paths, old(self).peer_cids.entries(), q),
        ensures
            final(self).wf_rest(),
            final(self).dcids_weak(),
            Connection::n9_kept(*old(self), *final(self)),
            Connection::moved_dcid(*old(self), *final(self)),
            final(self).crypto_same(*old(self)),
            final(self).amp_grew(*old(self)),
            final(self).frames_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            kept_lone(old(self).paths, final(self).paths, q),
            final(self).paths.path(q).state == old(self).paths.path(q).state,
            usable(final(self).paths.path(q)) == usable(old(self).paths.path(q)),
            final(self).peer_used_kept(*old(self)),
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
            final(self).paths.path(q).dcid == Some(c@),
    {
        let ghost s0 = *self;
        let fresh = self.ready_join(q, r, c);
        let ghost s1 = *self;
        proof {
            assert(lone_off(s0.paths.path(q), s1.paths.path(q)));
            assert(lone_off(s0.paths.path(r), s1.paths.path(r)));
        }
        self.hold_marked(q, r, c, fresh);
        proof {
            reveal(Connection::moved_dcid);
            Connection::lemma_rx_quiet_trans(s0, s1, *self);
            assert forall|p: PathId| p != q implies lone_off(s0.paths.path(p), #[trigger] self.paths.path(p)) by {
                assert(lone_off(s0.paths.path(p), s1.paths.path(p)));
                assert(lone_off(s1.paths.path(p), self.paths.path(p)));
            }
        }
    }

    /// `join_dcid` from there: `q` takes the ID, `lone` if `r` is (apart for the rlimit).
    #[verifier::spinoff_prover]
    fn hold_marked(&mut self, q: PathId, r: PathId, c: &[u8], fresh: bool)
        requires
            old(self).wf_rest(),
            old(self).wf_rest_but(Some(c@)),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            old(self).paths.has(r),
            old(self).paths.path(r).dcid == Some(c@),
            old(self).paths.path(q).dcid != Some(c@),
            fresh == old(self).paths.path(r).lone,
            c@.len() <= MAX_CID_LEN,
            peer_has_cid(old(self).peer_cids.entries(), c@),
            forall|i: int|
                0 <= i < old(self).peer_cids.entries().len() && !(#[trigger] old(self).peer_cids.entries()[i]).3
                    ==> old(self).peer_cids.entries()[i].1@ != c@,
            old(self).may_drop(q),
            old(self).may_take(q, c@),
        ensures
            final(self).wf_rest(),
            final(self).dcids_weak(),
            Connection::n9_kept(*old(self), *final(self)),
            Connection::moved_dcid(*old(self), *final(self)),
            final(self).crypto_same(*old(self)),
            final(self).amp_grew(*old(self)),
            final(self).frames_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            kept_lone(old(self).paths, final(self).paths, q),
            final(self).paths.path(q).state == old(self).paths.path(q).state,
            usable(final(self).paths.path(q)) == usable(old(self).paths.path(q)),
            final(self).peer_used_kept(*old(self)),
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
            final(self).paths.path(q).dcid == Some(c@),
    {
        let ghost s1 = *self;
        self.hold_dcid(q, Some(c));
        let ghost s2 = *self;
        if fresh && !self.is_closed() {
            self.mark_shared(q, r, Ghost(c@), Ghost(s1));
            proof {
                reveal(Connection::moved_dcid);
                Connection::lemma_rx_quiet_trans(s1, s2, *self);
                assert forall|p: PathId| p != q implies lone_off(s1.paths.path(p), #[trigger] self.paths.path(p)) by {
                    assert(self.paths.path(p) == s2.paths.path(p));
                }
            }
        }
    }

    /// What `hold_dcid` asks, before `q` takes `r`'s ID (apart for the rlimit); and whether `r` is `lone` then.
    #[verifier::spinoff_prover]
    fn ready_join(&mut self, q: PathId, r: PathId, c: &[u8]) -> (fresh: bool)
        requires
            old(self).wf_rest(),
            old(self).paths.has(q),
            old(self).paths.has(r),
            old(self).may_take(q, c@),
            old(self).closed_spec() || super::hist::dcid_free(old(self).paths, old(self).peer_cids.entries(), q),
        ensures
            final(self).wf_rest(),
            final(self).wf_rest_but(Some(c@)),
            final(self).may_drop(q),
            final(self).may_take(q, c@),
            Connection::lone_left(*old(self), *final(self)),
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).paths.retired_spec() == old(self).paths.retired_spec(),
            forall|p: PathId| lone_off(old(self).paths.path(p), #[trigger] final(self).paths.path(p)),
            fresh == final(self).paths.path(r).lone,
    {
        let ghost s0 = *self;
        self.free_dcid(q);
        proof {
            self.lemma_still_may_take(s0, q, c@);
            self.lemma_rest_but(Some(c@));
            assert(self.paths.wf() && self.paths.has(r)) by { reveal(parts::wf_parts); }
        }
        self.paths.lone(r)
    }

    /// `join_dcid` of a `lone` path's ID (apart for the rlimit): `o` is the state before `q` took it.
    #[verifier::spinoff_prover]
    fn mark_shared(&mut self, q: PathId, r: PathId, Ghost(c): Ghost<Seq<u8>>, Ghost(o): Ghost<Connection>)
        requires
            o.wf_rest(),
            old(self).wf_rest(),
            o.paths.has(q),
            o.paths.has(r),
            !o.closed_spec(),
            !old(self).closed_spec(),
            o.paths.path(r).dcid == Some(c),
            o.paths.path(r).lone,
            o.paths.path(q).dcid != Some(c),
            peer_has_cid(o.peer_cids.entries(), c),
            old(self).peer_cids == o.peer_cids,
            old(self).out_log == o.out_log,
            kept(o.paths, old(self).paths, q),
            old(self).paths.path(q) == crate::path::dcid_set(o.paths.path(q), Some(c), true),
        ensures
            final(self).wf_rest(),
            Connection::lone_left(*old(self), *final(self)),
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            kept(old(self).paths, final(self).paths, q),
            final(self).paths.path(q) == (SpecPath { lone: true, ..old(self).paths.path(q) }),
    {
        let ghost m = *self;
        proof {
            reveal(parts::wf_parts);
            self.paths.lemma_wf();
            assert(m.paths.has(q));
        }
        self.paths.set_lone(q, true);
        proof {
            self.lemma_shared_lone(o, m, q, r, c);
        }
    }

    /// `q` took `c` from `r`, which was `lone`: so may `q` be (`o` before, `m` with the ID).
    #[verifier::spinoff_prover]
    proof fn lemma_shared_lone(&self, o: Connection, m: Connection, q: PathId, r: PathId, c: Seq<u8>)
        requires
            o.wf_rest(),
            m.wf_rest(),
            o.paths.has(q),
            o.paths.has(r),
            !o.closed_spec(),
            !m.closed_spec(),
            o.paths.path(r).dcid == Some(c),
            o.paths.path(r).lone,
            o.paths.path(q).dcid != Some(c),
            peer_has_cid(o.peer_cids.entries(), c),
            m.peer_cids == o.peer_cids,
            m.out_log == o.out_log,
            kept(o.paths, m.paths, q),
            m.paths.path(q) == crate::path::dcid_set(o.paths.path(q), Some(c), true),
            *self == (Connection { paths: self.paths, ..m }),
            self.paths.wf(),
            kept(m.paths, self.paths, q),
            self.paths.last_validated_spec() == m.paths.last_validated_spec(),
            self.paths.hist_spec() == m.paths.hist_spec(),
            self.paths.path(q) == (SpecPath { lone: true, ..m.paths.path(q) }),
        ensures
            self.wf_rest(),
            Connection::lone_left(m, *self),
    {
        let rc = o.peer_cids.received_cids();
        o.lemma_rest_but(Some(c));
        if crate::api_spec::cid_hist::cid_tied(rc, c) {
            reveal(parts::wf_hist); reveal(parts::wf_parts);
            o.paths.lemma_wf();
            assert(o.wf_hist());
            assert(super::hist::hist_open(o.paths, o.peer_cids.entries(), rc));
            assert forall|p: PathId| #[trigger] crate::api_spec::cid_hist::cid_held(o.paths, p, c) implies o.paths.has(p)
                && o.paths.path(p).dcid == Some(c) by {
                assert(o.paths.has(r) && crate::api_spec::cid_hist::cid_held(o.paths, p, o.paths.path(r).dcid->0));
            }
            assert(!crate::api_spec::cid_hist::cid_held(o.paths, q, c));
        }
        self.lemma_made_lone(o, m, q, c);
    }

    /// `q` is about to leave the ID it holds: no other path that has it is `lone` any more, for `q` may have sent under it.
    fn leave_lone(&mut self, q: PathId)
        requires
            old(self).wf_rest(),
            old(self).paths.has(q),
        ensures
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            final(self).wf_rest(),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).paths.retired_spec() == old(self).paths.retired_spec(),
            final(self).paths.last_validated_spec() == old(self).paths.last_validated_spec(),
            final(self).paths.hist_spec() == old(self).paths.hist_spec(),
            forall|p: PathId| lone_off(old(self).paths.path(p), #[trigger] final(self).paths.path(p)),
            old(self).paths.path(q).dcid matches Some(x) ==> forall|p: PathId|
                #[trigger] final(self).paths.has(p) && final(self).paths.path(p).dcid == Some(x) ==> !final(self).paths.path(p).lone,
            Connection::lone_left(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        match self.paths.dcid(q) {
            Some(d) => {
                let x = slice_to_vec(d);
                self.unlone(x.as_slice());
            },
            None => {
                proof { self.lemma_lone_only(*self); }
            },
        }
    }

    /// `may_take` reads no `lone`.
    proof fn lemma_still_may_take(&self, o: Connection, q: PathId, c: Seq<u8>)
        requires
            o.wf_rest(),
            o.may_take(q, c),
            self.wf_rest(),
            Connection::lone_left(o, *self),
            *self == (Connection { paths: self.paths, ..o }),
            self.paths.ids() == o.paths.ids(),
            self.paths.retired_spec() == o.paths.retired_spec(),
            forall|p: PathId| lone_off(o.paths.path(p), #[trigger] self.paths.path(p)),
        ensures
            self.may_take(q, c),
    {
        if !self.closed_spec() {
            let (a, b) = (o.paths, self.paths);
            assert forall|r: PathId, y: Seq<u8>| #[trigger] crate::api_spec::cid_hist::cid_held(b, r, y)
                == crate::api_spec::cid_hist::cid_held(a, r, y) by {
                assert(a.ever(r) == b.ever(r));
                assert(lone_off(a.path(r), b.path(r)));
            }
            assert forall|r: PathId| #[trigger] b.path(r).peer_dcids == a.path(r).peer_dcids by {
                assert(lone_off(a.path(r), b.path(r)));
            }
            let (e, rc) = (o.peer_cids.entries(), o.peer_cids.received_cids());
            assert(super::hist::cid_grant_ok(a, e, rc, q, c));
            if exists|r: PathId| #[trigger] crate::api_spec::cid_hist::cid_held(a, r, c) && crate::api_spec::cid_hist::cid_rebound(a, r, q) {
                let r = choose|r: PathId| #[trigger] crate::api_spec::cid_hist::cid_held(a, r, c) && crate::api_spec::cid_hist::cid_rebound(a, r, q);
                let x = choose|x: Seq<u8>| #[trigger] a.path(r).peer_dcids.contains(x) && a.path(q).peer_dcids.contains(x);
                assert(b.path(r).peer_dcids.contains(x) && b.path(q).peer_dcids.contains(x));
                assert(crate::api_spec::cid_hist::cid_held(b, r, c) && crate::api_spec::cid_hist::cid_rebound(b, r, q));
            }
            assert(super::hist::cid_grant_ok(b, e, rc, q, c));
        }
    }

    /// `q` takes the current ID, if no path holds it under another of ours: `fix_current` may have marked it used with no path to
    /// take it (docs/rca/2026-12-31-the-current-id-that-no-path-took.md). False, with nothing changed, if one does.
    #[verifier::spinoff_prover]
    fn current_dcid(&mut self, q: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            old(bud).n() >= crate::cid::c_pc_walk() + c_path_walk(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            old(self).paths.path(q).dcid is None,
            q != old(self).paths.active_spec(),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk() + c_path_walk(),
            !r ==> final(bud).asked() <= old(bud).asked(),
            !r ==> *final(self) == *old(self),
            // With every ID used and none taken here, each was given to some path: the current one is the one `fix_current` can
            // leave with none, and a path holds it.
            !r && !old(self).closed_spec() && crate::api_spec::p10a::all_used(old(self).peer_cids.entries())
                ==> crate::api_spec::p10a::all_given(old(self).paths, old(self).peer_cids.entries()),
            r ==> final(self).not_stale(q) && final(self).paths.path(q).dcid is Some,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            kept_lone(old(self).paths, final(self).paths, q),
            final(self).peer_cids == old(self).peer_cids,
            final(self).peer_used_kept(*old(self)),
            final(self).lc == old(self).lc,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            self.peer_cids.lemma_wf();
        }
        let cur = self.peer_cids.current(Tracked(bud));
        if self.cur_taken(q, cur, Tracked(bud)) {
            proof {
                if !self.closed_spec() && crate::api_spec::p10a::all_used(self.peer_cids.entries()) {
                    let p = choose|p: PathId| #[trigger] self.paths.has(p) && self.paths.path(p).dcid == Some(cur@);
                    self.lemma_all_given(p);
                }
            }
            return false;
        }
        let cur = byteq::room::copy_in(cur, Tracked(byteq::budget::Budget::room(bud, m_cid())));
        proof {
            lemma_current_used(self.peer_cids.entries(), self.peer_cids.largest_rpt_spec(), self.peer_cids.current_spec(), cur@);
            Budget::ask(bud, m_cid());
        }
        self.use_current(q, cur.as_slice());
        true
    }

    /// Every ID used, and the current one held by `p`: each was given to some path (`parts::used_held`).
    proof fn lemma_all_given(&self, p: PathId)
        requires
            self.wf_hist(),
            !self.closed_spec(),
            crate::api_spec::p10a::all_used(self.peer_cids.entries()),
            self.paths.has(p),
            exists|w: int| 0 <= w < self.peer_cids.entries().len() && (#[trigger] self.peer_cids.entries()[w]).0 == self.peer_cids.current_spec()
                && self.paths.path(p).dcid == Some(self.peer_cids.entries()[w].1@),
            crate::cid::peer_sorted(self.peer_cids.entries()),
        ensures
            crate::api_spec::p10a::all_given(self.paths, self.peer_cids.entries()),
    {
        reveal(parts::wf_hist);
        reveal(parts::used_all);
        let (e, cur) = (self.peer_cids.entries(), self.peer_cids.current_spec());
        let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).0 == cur && self.paths.path(p).dcid == Some(e[w].1@);
        assert(crate::api_spec::cid_hist::cid_held(self.paths, p, e[w].1@));
        assert forall|i: int| 0 <= i < e.len() implies crate::api_spec::p10a::given_once(self.paths, (#[trigger] e[i]).1@) by {
            assert(e[i].3);
            if e[i].0 == cur {
                if i < w {
                    assert(e[i].0 < e[w].0);
                } else if w < i {
                    assert(e[w].0 < e[i].0);
                }
                assert(i == w);
            }
        }
    }

    /// An ID given to a path and issued once is still some path's: none is let go by its only holder (`hist_open`).
    proof fn lemma_all_held(&self)
        requires
            self.wf_hist(),
            !self.closed_spec(),
            crate::api_spec::p10a::all_given(self.paths, self.peer_cids.entries()),
        ensures
            crate::api_spec::p10a::all_held(self.paths, self.peer_cids.entries(), self.peer_cids.received_cids()),
    {
        reveal(parts::wf_hist);
        let (e, rc) = (self.peer_cids.entries(), self.peer_cids.received_cids());
        assert forall|i: int| 0 <= i < e.len() && crate::api_spec::cid_hist::cid_once(rc, (#[trigger] e[i]).1@) implies exists|r: PathId| #[trigger] self.paths.has(r)
            && self.paths.path(r).dcid == Some(e[i].1@) by {
            assert(crate::api_spec::p10a::given_once(self.paths, e[i].1@));
            let q = choose|q: PathId| #[trigger] crate::api_spec::cid_hist::cid_held(self.paths, q, e[i].1@);
            assert(crate::api_spec::cid_hist::cid_held(self.paths, q, e[i].1@));
            assert(super::hist::cid_in_use(self.paths, e[i].1@));
        }
    }

    /// At any time while the connection may send, not only where a path was just left without: an ID given to some path and not
    /// retired is still held by one (`parts::used_held`, `hist_open`). `fix_current`'s current one may be held by none.
    pub proof fn lemma_view_held(&self)
        requires
            self.wf(),
            self.phase_spec() !is Closed,
        ensures
            crate::api_spec::p10a::held_but_current(self.view_spec().paths.paths, self.view_spec().cids.peer_cids.entries(),
                self.view_spec().cids.peer_cids.current_spec(), self.view_spec().cids.peer_cids.received_cids()),
    {
        reveal(parts::wf_hist);
        reveal(parts::used_all);
        let (e, rc, cur) = (self.peer_cids.entries(), self.peer_cids.received_cids(), self.peer_cids.current_spec());
        assert forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).3 && e[i].0 != cur && crate::api_spec::cid_hist::cid_once(rc, e[i].1@)
            implies exists|r: PathId| #[trigger] self.paths.has(r) && self.paths.path(r).dcid == Some(e[i].1@) by {
            assert(crate::api_spec::p10a::given_once(self.paths, e[i].1@));
            let q = choose|q: PathId| #[trigger] crate::api_spec::cid_hist::cid_held(self.paths, q, e[i].1@);
            assert(crate::api_spec::cid_hist::cid_held(self.paths, q, e[i].1@));
            assert(super::hist::cid_in_use(self.paths, e[i].1@));
        }
    }

    /// The connection's record of the IDs its paths were given (`parts::wf_log_paths`, `wf_hist`).
    pub proof fn lemma_view_logged(&self)
        requires
            self.wf(),
        ensures
            crate::api_spec::p10a::ids_logged(self.view_spec().paths.paths, self.view_spec().cids.peer_cids.received_cids(),
                self.view_spec().v_phase_spec() is Closed, self.view_spec().out_log),
    {
        reveal(parts::wf_log_paths);
        reveal(parts::wf_hist);
        reveal(crate::api_spec::p10a::ids_logged);
        super::bridge::lemma_bridge_phase_spec();
        let v = self.view_spec();
        assert(v.paths.paths == self.paths && v.cids.peer_cids == self.peer_cids && v.out_log == self.out_log@);
        assert((v.v_phase_spec() is Closed) == self.closed_spec());
        assert(!self.closed_spec() ==> super::hist::hist_open(self.paths, self.peer_cids.entries(), self.peer_cids.received_cids()));
        assert forall|p: PathId| !(v.v_phase_spec() is Closed) && #[trigger] self.paths.has(p) && self.paths.path(p).dcid is Some
            implies crate::api_spec::cid_hist::cid_held(self.paths, p, self.paths.path(p).dcid->0) by {
            assert(super::hist::hist_open(self.paths, self.peer_cids.entries(), self.peer_cids.received_cids()));
        }
        assert forall|c: Seq<u8>| crate::api_spec::cid_hist::cid_tied(self.peer_cids.received_cids(), c)
            implies #[trigger] crate::api_spec::cid_hist::cid_joined(self.paths, c) by {}
        assert forall|k: int, i: int| 0 <= k < self.out_log@.len() && 0 <= i < self.out_log@[k].packets.len()
            && self.out_log@[k].packets[i].dcid.len() > 0 implies crate::api_spec::cid_hist::cid_held(
            self.paths,
            self.out_log@[k].path,
            (#[trigger] self.out_log@[k].packets[i]).dcid,
        ) by {
            assert(super::hist::dgram_held(self.paths, self.out_log@[k]));
        }
    }

    /// `q`, with no ID left for it, takes that of a path the peer's reuse lets it share (§9.5 MAY), if there is one.
    #[verifier::spinoff_prover]
    fn rebound_dcid(&mut self, q: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_path_walk(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            old(self).paths.path(q).dcid is None,
            q != old(self).paths.active_spec(),
            forall|p: PathId| #[trigger] old(self).paths.has(p) ==> old(self).not_stale(p),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= c_path_walk(),
            final(self).paths.path(q).dcid is None ==> *final(self) == *old(self) && none_to_share(final(self).paths, q)
                && none_heard_with(final(self).paths, q),
            final(self).paths.path(q).dcid is Some ==> final(self).not_stale(q),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            kept_lone(old(self).paths, final(self).paths, q),
            final(self).peer_cids == old(self).peer_cids,
            final(self).peer_used_kept(*old(self)),
            final(self).lc == old(self).lc,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            self.lemma_grew_same(*self);
            crate::api_spec::path_heard::lemma_tr_refl(self.paths);
        }
        let ghost s0 = *self;
        match self.rebound_holder(q, Tracked(bud)) {
            Some(r) => {
                self.take_rebound(q, r, Tracked(bud));
                proof {
                    assert(s0.not_stale(r));
                }
            },
            None => {},
        }
    }

    /// `q`, which shares no ID of the active path's, takes an unused one, else the current one if no path has it, else that of a path
    /// the peer's reuse joins to it, else none.
    #[verifier::spinoff_prover]
    fn other_dcid(&mut self, q: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_assign_bare(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            old(self).paths.path(q).dcid is None,
            q != old(self).paths.active_spec(),
            forall|p: PathId| #[trigger] old(self).paths.has(p) ==> old(self).not_stale(p),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= c_assign_bare(),
            final(self).paths.path(q).dcid is None ==> none_to_share(final(self).paths, q) && none_heard_with(final(self).paths, q)
                && crate::api_spec::p10a::all_used(final(self).peer_cids.entries()),
            final(self).paths.path(q).dcid is None && !(final(self).lc.phase_spec() is Closed)
                ==> crate::api_spec::p10a::all_given(final(self).paths, final(self).peer_cids.entries()),
            final(self).paths.path(q).dcid is None && !(final(self).lc.phase_spec() is Closed)
                ==> crate::api_spec::p10a::all_held(final(self).paths, final(self).peer_cids.entries(), final(self).peer_cids.received_cids()),
            final(self).paths.path(q).dcid is Some ==> final(self).not_stale(q),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            kept_lone(old(self).paths, final(self).paths, q),
            forall|x: Seq<u8>| #[trigger]
                peer_has_cid(final(self).peer_cids.entries(), x) == peer_has_cid(
                    old(self).peer_cids.entries(),
                    x,
                ),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            old(self).peer_cids.zero_len_spec() == final(self).peer_cids.zero_len_spec(),
            final(self).peer_used_kept(*old(self)),
            final(self).lc == old(self).lc,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        if !self.fresh_dcid(q, Tracked(bud)) && !self.current_dcid(q, Tracked(bud)) {
            self.rebound_dcid(q, Tracked(bud));
        }
        proof {
            if self.paths.path(q).dcid is None && !self.closed_spec() {
                self.lemma_all_held();
            }
        }
    }

    /// `assign_dcid` once `feed_home` has run.
    #[verifier::spinoff_prover]
    fn assign_bare(&mut self, q: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= c_assign_bare(),
            old(self).wf(),
            !old(self).pend@.stranding,
            old(self).paths.has(q),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= c_assign_bare(),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).peer_used_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            // RFC 9000 §9: a client with a zero-length CID can be answered at any address.
            old(self).peer_cids.zero_len_spec() ==> final(self).paths.path(q).dcid is Some,
            // RFC 9000 §9.5: `q` stays without only if no path has a DCID that the peer's reuse lets `q` share, and no ID is unused.
            final(self).paths.path(q).dcid is None ==> none_to_share(final(self).paths, q) && none_heard_with(final(self).paths, q)
                && crate::api_spec::p10a::all_used(final(self).peer_cids.entries()),
            // ... and, while anything may be sent, each was given to some path.
            final(self).paths.path(q).dcid is None && !(final(self).lc.phase_spec() is Closed)
                ==> crate::api_spec::p10a::all_given(final(self).paths, final(self).peer_cids.entries()),
            final(self).paths.path(q).dcid is None && !(final(self).lc.phase_spec() is Closed)
                ==> crate::api_spec::p10a::all_held(final(self).paths, final(self).peer_cids.entries(), final(self).peer_cids.received_cids()),
    {
        proof { reveal(parts::wf_parts); }
        if self.paths.dcid(q).is_some() {
            return;
        }
        let ghost s0 = *self;
        proof {
            s0.lemma_weak_of_wf();
            s0.paths.lemma_wf();
        }
        let a = self.paths.active();
        let empty = match self.paths.dcid(a) {
            Some(c) => c.len() == 0,
            None => false,
        };
        proof {
            if self.peer_cids.zero_len_spec() {
                reveal(parts::wf_dcids);
                self.peer_cids.lemma_wf();
                assert(self.paths.path(a).dcid is Some);
                assert(used_cid(self.peer_cids.entries(), self.paths.path(a).dcid->0));
                assert(empty);
            }
        }
        if empty {
            proof { Budget::ask(bud, m_cid()); }
            let d = self.held_dcid(a);
            proof {
                reveal(parts::wf_dcids);
                self.lemma_may_empty(q, d@);
            }
            proof { Budget::ask(bud, m_cid()); }
            proof { self.lemma_rest_but(Some(d@)); }
            self.hold_dcid(q, Some(d.as_slice()));
            proof {
                assert(s0.not_stale(a));
            }
        } else if self.paths.peer_used(q).is_some() && opt_eq(self.paths.peer_used(q), self.paths.peer_used(a)) {
            proof { Budget::ask(bud, 2 * m_cid()); }
            self.share_dcid(q, a);
            proof {
                assert(s0.not_stale(a));
            }
        } else {
            self.other_dcid(q, Tracked(bud));
        }
        proof {
            assert forall|r: PathId| #[trigger] self.paths.has(r) implies self.not_stale(r) by {
                assert(s0.paths.has(r));
                assert(s0.not_stale(r));
            }
            self.lemma_wf_of_weak();
        }
    }

    /// A CID just arrived: a path with none that owes a PATH_RESPONSE or PATH_CHALLENGE takes one
    /// now. Its full response queue would otherwise drop the peer's retransmitted probes at the
    /// gate, so no later packet on it could reach `after_one_rtt`.
    pub(super) fn assign_owed(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= c_owed(),
            old(self).wf(),
            !old(self).pend@.stranding,
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 640 + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= c_owed(),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        self.feed_home(Tracked(bud));
        proof { reveal(parts::wf_parts); }
        proof { self.paths.lemma_wf(); }
        let n = self.paths.len();
        let mut i: usize = 0;
        while i < n
            invariant
                bud.asked() <= old(bud).asked() + 40 * i + 2 * m_cid(),
                crate::path::stays_home(old(self).paths, self.paths),
                self.lc == old(self).lc,
                !(old(self).phase_spec() is Closed),
                Connection::n9_kept(*old(self), *self),
                self.streams == old(self).streams,
                self.events == old(self).events,
                Connection::rs_kept(*old(self), *self),
                self.amp_grew(*old(self)),
                self.wf(),
                !self.pend@.stranding,
                self.frames_kept(*old(self)),
                n == self.paths.ids().len(),
                i <= n,
                Connection::rx_quiet(*old(self), *self),
                Connection::crx_kept(*old(self), *self),
                n <= c_path_walk(),
                old(bud).n() >= c_owed(),
                old(bud).n() - bud.n() <= i * (1 + c_assign_bare()) + crate::cid::c_pc_walk(),
            decreases n - i,
        {
            proof { lemma_walk_step(i as nat, c_path_walk(), 1 + c_assign_bare()); }
            tick(Tracked(bud), 1);
            proof { reveal(parts::wf_parts); }
            let q = self.path_at(i);
            if self.paths.dcid(q).is_none() && (self.paths.has_response(q) || self.paths.challenge_owed(q)) {
                let ghost sq = *self;
                self.assign_bare(q, Tracked(bud));
                proof { Connection::lemma_rx_quiet_trans(*old(self), sq, *self); }
            }
            i += 1;
        }
        proof { lemma_walk_end(i as nat, c_path_walk(), 1 + c_assign_bare()); }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //# Due to network changes outside
    //# the control of its peer, an endpoint might receive packets from a new
    //# source address with the same Destination Connection ID field value, in
    //# which case it MAY continue to use the current connection ID with the
    //# new remote address while still sending from the same local address.
    /// A path other than `q` that has a DCID and on which the peer used one of our CIDs that it used on `q`: the one that used it last on
    /// both, if there is one, else one that did at any time (`heard`).
    pub(super) fn rebound_holder(&self, q: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<PathId>)
        requires
            old(bud).n() >= c_path_walk(),
            self.paths.wf(),
            self.paths.has(q),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_path_walk(),
            r matches Some(p) ==> p != q && self.paths.has(p) && self.paths.path(p).dcid is Some
                && crate::api_spec::cid_hist::cid_rebound(self.paths, p, q),
            r is None ==> none_to_share(self.paths, q) && none_heard_with(self.paths, q),
    {
        proof { self.paths.lemma_wf(); }
        let n = self.paths.len();
        let mut i: usize = 0;
        let mut once: Option<PathId> = None;
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.paths.wf(),
                self.paths.has(q),
                n == self.paths.ids().len(),
                i <= n,
                once matches Some(p) ==> p != q && self.paths.has(p) && self.paths.path(p).dcid is Some
                    && crate::api_spec::cid_hist::cid_rebound(self.paths, p, q),
                forall|k: int|
                    #![trigger self.paths.ids()[k]]
                    0 <= k < i && self.paths.ids()[k] != q && self.paths.path(q).peer_used is Some && self.paths.path(self.paths.ids()[k]).peer_used
                        == self.paths.path(q).peer_used ==> self.paths.path(self.paths.ids()[k]).dcid is None,
                once is None ==> forall|k: int|
                    #![trigger self.paths.ids()[k]]
                    0 <= k < i && self.paths.ids()[k] != q && self.paths.path(q).heard & self.paths.path(self.paths.ids()[k]).heard != 0
                        ==> self.paths.path(self.paths.ids()[k]).dcid is None,
                n <= c_path_walk(),
                old(bud).n() >= c_path_walk(),
                old(bud).n() - bud.n() == i,
            decreases n - i,
        {
            tick(Tracked(bud), 1);
            let p = self.path_at(i);
            if p != q && self.paths.dcid(p).is_some() {
                if self.paths.peer_used(q).is_some() && opt_eq(self.paths.peer_used(p), self.paths.peer_used(q)) {
                    proof { super::hist::lemma_rebound(self.paths, p, q); }
                    return Some(p);
                }
                if once.is_none() && self.paths.heard_both(q, p) {
                    proof {
                        let (a, b) = (self.paths.path(p).heard, self.paths.path(q).heard);
                        assert(a & b == b & a) by (bit_vector);
                        self.paths.lemma_heard_rebound(p, q);
                    }
                    once = Some(p);
                }
            }
            i += 1;
        }
        proof {
            assert forall|p: PathId| #[trigger] self.paths.has(p) && p != q && self.paths.path(q).peer_used is Some
                && self.paths.path(p).peer_used == self.paths.path(q).peer_used implies self.paths.path(p).dcid is None by {
                let k = choose|k: int| 0 <= k < self.paths.ids().len() && self.paths.ids()[k] == p;
                assert(self.paths.ids()[k] == p);
            }
            if once is None {
                assert forall|p: PathId| #[trigger] self.paths.has(p) && p != q && self.paths.path(q).heard & self.paths.path(p).heard != 0
                    implies self.paths.path(p).dcid is None by {
                    let k = choose|k: int| 0 <= k < self.paths.ids().len() && self.paths.ids()[k] == p;
                    assert(self.paths.ids()[k] == p);
                }
            }
        }
        once
    }

    /// A copy of the DCID of path `a`, to hand to another path: no unused CID, and
    /// §9.5's pair rule makes every holder agree with `a`.
    pub(super) fn held_dcid(&self, a: PathId) -> (d: Vec<u8>)
        requires
            self.wf_rest(),
            self.dcids_weak(),
            self.paths.has(a),
            self.paths.path(a).dcid is Some,
        ensures
            self.paths.path(a).dcid == Some(d@),
            d@.len() <= MAX_CID_LEN,
            forall|i: int|
                0 <= i < self.peer_cids.entries().len() && !(#[trigger] self.peer_cids.entries()[i]).3
                    ==> self.peer_cids.entries()[i].1@ != d@,
    {
        proof { reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
        }
        let d = match self.paths.dcid(a) {
            Some(x) => slice_to_vec(x),
            None => Vec::new(),
        };
        proof {
            assert(path_ok(self.paths.path(a)));
        }
        d
    }

    /// How much path `p` has proved: that it is the peer's and carries 1200 bytes (2), the first alone (1), or nothing it can be
    /// used on (0).
    pub(super) open(super) spec fn rank_of(p: crate::path::SpecPath) -> int {
        if crate::path::proven(p) {
            2
        } else if usable(p) {
            1
        } else {
            0
        }
    }

    fn rank(&self, q: PathId) -> (r: u8)
        requires
            self.paths.wf(),
            self.paths.has(q),
        ensures
            r == Connection::rank_of(self.paths.path(q)),
    {
        if !matches!(self.paths.state(q), PathState::Validated) {
            0
        } else if self.paths.mtu_ok(q) {
            2
        } else if self.paths.mtu_failed(q) {
            0
        } else {
            1
        }
    }

    /// No proven path is in conflict with `path`, if that is not proven itself; or nothing is sent any more.
    pub(super) open(super) spec fn may_yield(&self, path: PathId) -> bool {
        self.closed_spec() || crate::path::proven(self.paths.path(path)) || forall|q: PathId| #[trigger]
            self.paths.has(q) && crate::path::proven(self.paths.path(q)) ==> self.pair_ok(q, path)
    }

    pub(super) open(super) spec fn same_proof(p: crate::path::SpecPath, q: crate::path::SpecPath) -> bool {
        p.state == q.state && p.mtu_ok == q.mtu_ok && p.mtu_failed == q.mtu_failed
    }

    /// Each path is as it was, or was in conflict with `path` and lost its ID; `path` keeps its own.
    pub(super) open(super) spec fn yielded(o: Connection, c: Connection, path: PathId) -> bool {
        &&& lone_off(o.paths.path(path), c.paths.path(path))
        &&& forall|q: PathId| lone_off(o.paths.path(q), #[trigger] c.paths.path(q)) || !o.pair_ok(q, path) && c.paths.path(q).dcid is None
            && Connection::same_proof(o.paths.path(q), c.paths.path(q))
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
    //# To protect the connection from failing due to such a spurious
    //# migration, an endpoint MUST revert to using the last validated peer
    //# address when validation of a new peer address fails.
    /// What the split of a pair may do (docs/rca/2026-12-28-validated-path-robbed.md): a usable path that no longer has an ID left it to
    /// a path that has proved as much; and the connection is on another path only if no ID is unused, on a usable one.
    pub(super) open(super) spec fn none_robbed(o: Connection, c: Connection) -> bool {
        &&& forall|q: PathId| #[trigger] o.paths.has(q) && usable(o.paths.path(q)) && o.paths.path(q).dcid is Some ==> c.paths.path(q).dcid is Some
            || exists|r: PathId| #[trigger] c.paths.has(r) && c.paths.path(r).dcid == o.paths.path(q).dcid
                && Connection::rank_of(c.paths.path(r)) >= Connection::rank_of(o.paths.path(q))
        &&& c.paths.active_spec() != o.paths.active_spec() ==> usable(c.paths.path(c.paths.active_spec()))
            && crate::api_spec::p10a::all_used(c.peer_cids.entries())
    }

    /// Refused: the split the server made before, that cleared the usable `q` for the active `b`, not validated.
    pub(super) proof fn lemma_none_robbed_rejects(o: Connection, c: Connection, q: PathId, b: PathId)
        requires
            o.paths.has(q),
            usable(o.paths.path(q)),
            o.paths.path(q).dcid is Some,
            c.paths.path(q).dcid is None,
            !(c.paths.path(b).state is Validated),
            forall|r: PathId| #[trigger] c.paths.has(r) && r != b ==> c.paths.path(r).dcid != o.paths.path(q).dcid,
        ensures
            !Connection::none_robbed(o, c),
    {
    }

    /// The pairs with `path` were the only ones that could break §9.5, and none does.
    proof fn lemma_no_rival(&self, path: PathId)
        requires
            self.paths.path(self.paths.active_spec()).dcid is Some,
            self.unused_unheld(),
            forall|q: PathId| #[trigger] self.paths.has(q) ==> self.pair_ok(q, path),
        ensures
            self.dcids_weak(),
    {
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
    //# more than one destination address.
    /// Only pairs with `path`, the active one, can break §9.5; each is split by clearing the other member,
    /// which `assign_dcid` re-assigns later. At most `MAX_PATHS` steps. A proven path gives way to a proven one only.
    #[verifier::spinoff_prover]
    pub(super) fn repair_pairs(&mut self, path: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_path_walk(),
            old(self).wf_rest(),
            old(self).paths.path(old(self).paths.active_spec()).dcid is Some,
            old(self).unused_unheld(),
            old(self).paths.has(path),
            path == old(self).paths.active_spec(),
            old(self).may_yield(path),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_path_walk(),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).lc == old(self).lc,
            final(self).peer_cids == old(self).peer_cids,
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).peer_used_kept(*old(self)),
            Connection::no_new_home(*old(self), *final(self)),
            Connection::yielded(*old(self), *final(self), path),
            forall|q: PathId| #[trigger]
                old(self).not_stale(q) && old(self).paths.has(q) ==> final(self).not_stale(q),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof { self.paths.lemma_wf(); }
        let n = self.paths.len();
        let ghost ids = self.paths.ids();
        let mut i: usize = 0;
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.lc == old(self).lc,
                Connection::n9_kept(*old(self), *self),
                self.streams == old(self).streams,
                self.events == old(self).events,
                Connection::rs_kept(*old(self), *self),
                self.amp_grew(*old(self)),
                n == ids.len(),
                i <= n,
                self.wf_rest(),
                self.paths.ids() == ids,
                self.paths.has(path),
                self.frames_kept(*old(self)),
                self.lc == old(self).lc,
                self.peer_cids == old(self).peer_cids,
                self.paths.active_spec() == old(self).paths.active_spec(),
                self.peer_used_kept(*old(self)),
                Connection::no_new_home(*old(self), *self),
                self.paths.path(self.paths.active_spec()).dcid is Some,
                self.unused_unheld(),
                path == self.paths.active_spec(),
                self.may_yield(path),
                Connection::yielded(*old(self), *self, path),
                forall|k: int| 0 <= k < i ==> self.pair_ok(#[trigger] ids[k], path),
                forall|q: PathId| #[trigger]
                    old(self).not_stale(q) && old(self).paths.has(q) ==> self.not_stale(q),
                Connection::rx_quiet(*old(self), *self),
                Connection::crx_kept(*old(self), *self),
                n <= c_path_walk(),
                old(bud).n() >= c_path_walk(),
                old(bud).n() - bud.n() == i,
            decreases n - i,
        {
            tick(Tracked(bud), 1);
            proof { reveal(parts::wf_parts); }
            let q = self.path_at(i);
            if self.pair_conflict(q, path) {
                let ghost sq = *self;
                proof { Budget::ask(bud, 0); }
                self.split_pair(q, path, Ghost(i as int));
                proof { Connection::lemma_rx_quiet_trans(*old(self), sq, *self); }
            }
            i += 1;
        }
        proof {
            assert forall|q: PathId| #[trigger] self.paths.has(q) implies self.pair_ok(q, path) by {
                let k = choose|k: int| 0 <= k < ids.len() && ids[k] == q;
                assert(self.pair_ok(ids[k], path));
            }
            self.lemma_no_rival(path);
        }
    }

    /// One step of `repair_pairs`: the conflict between `q` and the active `path` goes, by clearing `q`.
    pub(super) fn split_pair(&mut self, q: PathId, path: PathId, Ghost(i): Ghost<int>)
        requires
            old(self).wf_rest(),
            old(self).paths.has(q),
            old(self).paths.has(path),
            old(self).paths.path(old(self).paths.active_spec()).dcid is Some,
            old(self).unused_unheld(),
            !old(self).pair_ok(q, path),
            path == old(self).paths.active_spec(),
            old(self).may_yield(path),
            old(self).paths.ids()[i] == q,
            0 <= i < old(self).paths.ids().len(),
        ensures
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).frames_kept(*old(self)),
            final(self).lc == old(self).lc,
            final(self).peer_cids == old(self).peer_cids,
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).peer_used_kept(*old(self)),
            Connection::no_new_home(*old(self), *final(self)),
            final(self).paths.path(final(self).paths.active_spec()).dcid is Some,
            final(self).unused_unheld(),
            final(self).pair_ok(q, path),
            final(self).may_yield(path),
            Connection::yielded(*old(self), *final(self), path),
            forall|r: PathId| #[trigger]
                old(self).pair_ok(r, path) ==> final(self).pair_ok(r, path),
            forall|r: PathId| #[trigger]
                old(self).not_stale(r) ==> final(self).not_stale(r),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        self.drop_dcid(q);
    }

    /// Before `q` leaves its ID, which another path keeps or nobody may want: its `lone` holders stop being so.
    #[verifier::spinoff_prover]
    fn free_dcid(&mut self, q: PathId)
        requires
            old(self).wf_rest(),
            old(self).paths.has(q),
            old(self).closed_spec() || super::hist::dcid_free(old(self).paths, old(self).peer_cids.entries(), q),
        ensures
            final(self).wf_rest(),
            final(self).may_drop(q),
            Connection::lone_left(*old(self), *final(self)),
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).paths.retired_spec() == old(self).paths.retired_spec(),
            forall|p: PathId| lone_off(old(self).paths.path(p), #[trigger] final(self).paths.path(p)),
    {
        let ghost s0 = *self;
        self.leave_lone(q);
        proof {
            assert(lone_off(s0.paths.path(q), self.paths.path(q)));
            assert(self.closed_spec() || super::hist::dcid_free(self.paths, self.peer_cids.entries(), q)) by {
                if !self.closed_spec() && self.paths.path(q).dcid is Some && peer_has_cid(self.peer_cids.entries(), self.paths.path(q).dcid->0) {
                    let x = self.paths.path(q).dcid->0;
                    let r = choose|r: PathId| r != q && #[trigger] s0.paths.has(r) && s0.paths.path(r).dcid == Some(x)
                        && (crate::path::proven(s0.paths.path(q)) ==> crate::path::proven(s0.paths.path(r)));
                    assert(lone_off(s0.paths.path(r), self.paths.path(r)));
                    assert(self.paths.has(r));
                }
            }
        }
    }

    /// `q` drops the ID it shares with other paths, none having sent under it (`Paths::lone_center`): as if `q` never had it,
    /// so the others stay `lone` and the ID can still be taken back (docs/rca/2026-12-31-a-parted-id-nothing-went-under.md).
    #[verifier::spinoff_prover]
    fn unshare_dcid(&mut self, q: PathId, Ghost(r): Ghost<PathId>)
        requires
            !old(self).closed_spec(),
            old(self).wf_rest(),
            old(self).unused_unheld(),
            old(self).paths.has(q),
            old(self).may_part(q, r),
        ensures
            final(self).lc == old(self).lc,
            final(self).peer_cids == old(self).peer_cids,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).unused_unheld(),
            final(self).frames_kept(*old(self)),
            final(self).peer_used_kept(*old(self)),
            final(self).clocks_kept(*old(self)),
            kept(old(self).paths, final(self).paths, q),
            final(self).paths.path(q).dcid is None && Connection::same_proof(old(self).paths.path(q), final(self).paths.path(q)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof { self.paths.lemma_wf(); self.peer_cids.lemma_wf(); }
        let ghost s0 = *self;
        let ghost c = self.paths.path(q).dcid->0;
        proof {
            if crate::api_spec::cid_hist::cid_tied(s0.peer_cids.received_cids(), c) {
                s0.lemma_never_under(s0, q, c);
            }
        }
        self.paths.forget_dcid(q, Ghost(s0.never_under(q, c)));
        proof {
            self.paths.lemma_wf();
            crate::api_spec::path_heard::lemma_tr_edit(s0.paths, self.paths, q);
            self.lemma_unshared(s0, q, r, c);
        }
    }

    /// `q` and every other holder of its live ID are `lone`, `r` among them was heard with what each of them was, and `q` may
    /// lose it (`unshare_dcid`).
    pub(super) open(super) spec fn may_part(&self, q: PathId, r: PathId) -> bool {
        let c = self.paths.path(q).dcid->0;
        &&& self.paths.path(q).lone && self.paths.path(q).dcid is Some && c.len() > 0 && peer_has_cid(self.peer_cids.entries(), c)
        &&& r != q && self.paths.has(r) && self.paths.path(r).dcid == Some(c)
        &&& forall|o: PathId| #[trigger] self.paths.has(o) && o != q && self.paths.path(o).dcid == Some(c) ==> self.paths.path(o).lone
            && (o == r || crate::api_spec::cid_hist::cid_rebound(self.paths, o, r))
        &&& crate::path::proven(self.paths.path(q)) ==> crate::path::proven(self.paths.path(r))
        &&& !(c == self.ids@.client_scid && q == self.hs_path)
    }

    #[verifier::spinoff_prover]
    proof fn lemma_unshared(&self, o: Connection, q: PathId, r: PathId, c: Seq<u8>)
        requires
            !o.closed_spec(),
            o.wf_rest(),
            o.unused_unheld(),
            o.paths.has(q),
            o.may_part(q, r),
            c == o.paths.path(q).dcid->0,
            *self == (Connection { paths: self.paths, ..o }),
            self.paths.wf(),
            kept(o.paths, self.paths, q),
            self.paths.path(q) == crate::path::forgot_path(o.paths.path(q), o.never_under(q, c)),
            crate::api_spec::cid_hist::cid_tied(o.peer_cids.received_cids(), c) ==> o.never_under(q, c),
        ensures
            self.wf_rest(),
            self.unused_unheld(),
    {
        reveal(parts::wf_parts);
        o.paths.lemma_wf();
        let e = self.peer_cids.entries();
        assert forall|p: PathId| #[trigger] o.paths.has(p) == self.paths.has(p) by {}
        assert(self.unused_unheld()) by {
            assert forall|p: PathId, i: int| #[trigger] self.paths.has(p) && 0 <= i < e.len() && !(#[trigger] e[i]).3 implies self.paths.path(p).dcid
                != Some(e[i].1@) by {
                assert(o.paths.has(p));
            }
        }
        self.lemma_unshared_hist(o, q, r, c);
        self.lemma_unshared_log(o, q, c);
        assert(self.wf_amp()) by {
            reveal(parts::wf_amp);
            assert forall|p: PathId| #[trigger] self.paths.ever(p) implies amp_ok(self.paths.amp_trace(p))
                && sent_entries(self.paths.amp_trace(p)) == log_sends(self.out_log@, p)
                && crate::api_spec::p6::resp_ok(self.out_log@, self.paths.path(p), p) by {
                assert(o.paths.ever(p));
                if p == q {
                    crate::api_spec::p6::lemma_resp_edit(o.out_log@, o.paths.path(p), self.paths.path(p), p);
                }
            }
        }
        reveal(parts::wf_streams); reveal(parts::wf_epoch); reveal(parts::wf_solo); reveal(parts::wf_went); reveal(parts::wf_pn);
        assert forall|p: PathId| #[trigger] o.paths.state_spec(p) is Validated implies self.paths.state_spec(p) is Validated by {
            if p != q {
                assert(self.paths.path(p) == o.paths.path(p));
            }
        }
        Connection::lemma_epoch_kept(o, *self);
        assert(self.wf_solo());
    }

    proof fn lemma_unshared_log(&self, o: Connection, q: PathId, c: Seq<u8>)
        requires
            o.wf_log_paths(),
            o.paths.has(q),
            self.out_log == o.out_log,
            kept(o.paths, self.paths, q),
            self.paths.path(q) == crate::path::forgot_path(o.paths.path(q), o.never_under(q, c)),
        ensures
            self.wf_log_paths(),
    {
        reveal(parts::wf_log_paths);
        assert forall|i: int| 0 <= i < self.out_log@.len() implies #[trigger] self.paths.ever(self.out_log@[i].path) by {
            assert(o.paths.ever(self.out_log@[i].path));
        }
        assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_held(self.paths, #[trigger] self.out_log@[i]) by {
            let d = self.out_log@[i];
            assert(super::hist::dgram_held(o.paths, d));
            assert forall|j: int| 0 <= j < d.packets.len() implies cid_held(self.paths, d.path, (#[trigger] d.packets[j]).dcid) by {
                let y = d.packets[j].dcid;
                assert(cid_held(o.paths, d.path, y));
                assert(o.paths.ever(d.path) && self.paths.ever(d.path));
                let h = o.paths.path(d.path).dcids;
                if d.path == q && o.never_under(q, c) {
                    assert(y != c);
                    let k = choose|k: int| 0 <= k < h.len() && h[k] == y;
                    assert(h.drop_last()[k] == y);
                }
            }
        }
        assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_spent(self.paths, #[trigger] self.out_log@[i]) by {
            let d = self.out_log@[i];
            assert(super::hist::dgram_spent(o.paths, d));
            if self.paths.path(d.path).lone {
                assert(d.path != q);
                assert(self.paths.path(d.path) == o.paths.path(d.path));
            }
        }
    }

    #[verifier::spinoff_prover]
    proof fn lemma_unshared_hist(&self, o: Connection, q: PathId, r: PathId, c: Seq<u8>)
        requires
            !o.closed_spec(),
            o.wf_rest(),
            o.paths.has(q),
            o.may_part(q, r),
            c == o.paths.path(q).dcid->0,
            *self == (Connection { paths: self.paths, ..o }),
            self.paths.wf(),
            kept(o.paths, self.paths, q),
            self.paths.path(q) == crate::path::forgot_path(o.paths.path(q), o.never_under(q, c)),
            crate::api_spec::cid_hist::cid_tied(o.peer_cids.received_cids(), c) ==> o.never_under(q, c),
        ensures
            self.wf_hist(),
    {
        reveal(parts::wf_hist); reveal(parts::wf_parts);
        o.paths.lemma_wf();
        let (pa, pb) = (o.paths, self.paths);
        let e = self.peer_cids.entries();
        let rc = self.peer_cids.received_cids();
        assert(o.wf_hist());
        assert(super::hist::hist_open(pa, e, rc));
        assert(cid_held(pa, q, c));
        assert(pb.has(r) && pb.path(r) == pa.path(r));
        assert forall|p: PathId| #[trigger] pa.has(p) == pb.has(p) && pa.ever(p) == pb.ever(p) by {}
        assert forall|p: PathId| p != q implies #[trigger] pb.path(p) == pa.path(p) by {}
        assert forall|p: PathId, y: Seq<u8>| #[trigger] cid_held(pb, p, y) implies cid_held(pa, p, y) by {
            assert(pa.ever(p) == pb.ever(p));
            let h = pa.path(p).dcids;
            if p == q && o.never_under(q, c) {
                let k = choose|k: int| 0 <= k < h.drop_last().len() && h.drop_last()[k] == y;
                assert(h[k] == y);
            }
        }
        assert forall|p: PathId, y: Seq<u8>| !(p == q && y == c) && #[trigger] cid_held(pa, p, y) implies cid_held(pb, p, y) by {
            assert(pa.ever(p) == pb.ever(p));
            let h = pa.path(p).dcids;
            if p == q && o.never_under(q, c) {
                let k = choose|k: int| 0 <= k < h.len() && h[k] == y;
                assert(h.drop_last()[k] == y);
            }
        }
        // Tied: the other holders alone have `c` in their histories now.
        if cid_tied(rc, c) {
            assert(!cid_held(pb, q, c));
            assert forall|p: PathId| #[trigger] cid_held(pb, p, c) implies pa.has(p) && pa.path(p).dcid == Some(c) && p != q by {
                assert(cid_held(pa, p, c));
                assert(cid_held(pa, p, pa.path(q).dcid->0));
            }
        }
        assert forall|x: Seq<u8>| cid_tied(rc, x) implies #[trigger] cid_joined(pb, x) by {
            assert(cid_joined(pa, x));
            if x == c {
                reveal(cid_joined);
                assert forall|s: spec_fn(PathId) -> bool, u: PathId, w: PathId| #[trigger] crate::api_spec::cid_hist::cid_parted(pb, c, s, u, w) implies crate::api_spec::cid_hist::cid_crossing(pb, c, s) by {
                    // Each was heard with what `r` was, so `r` and whichever end is across `s` from it are a step of the reuse.
                    assert(cid_held(pb, r, c)) by { assert(cid_held(pa, r, c)); }
                    let z = if s(r) { w } else { u };
                    assert(cid_held(pa, z, c));
                    assert(z != r);
                    assert(cid_held(pa, z, pa.path(q).dcid->0));
                    assert(pa.has(z) && pa.path(z).dcid == Some(c) && z != q);
                    assert(crate::api_spec::cid_hist::cid_rebound(pa, z, r));
                    let y = choose|y: Seq<u8>| #[trigger] pa.path(z).peer_dcids.contains(y) && pa.path(r).peer_dcids.contains(y);
                    assert(pb.path(z).peer_dcids == pa.path(z).peer_dcids && pb.path(r).peer_dcids == pa.path(r).peer_dcids);
                    assert(pb.path(z).peer_dcids.contains(y) && pb.path(r).peer_dcids.contains(y));
                    if s(r) {
                        assert(crate::api_spec::cid_hist::cid_rebound(pb, r, w));
                    } else {
                        assert(crate::api_spec::cid_hist::cid_rebound(pb, u, r));
                    }
                }
            } else {
                assert forall|p: PathId| #[trigger] pb.path(p).peer_dcids == pa.path(p).peer_dcids by {}
                assert forall|p: PathId| #[trigger] cid_held(pb, p, x) <==> cid_held(pa, p, x) by {}
                super::hist::lemma_joined_same(pa, pb, x);
            }
        }
        assert(cid_held(pb, self.hs_path, self.ids@.client_scid)) by {
            assert(cid_held(pa, self.hs_path, self.ids@.client_scid));
        }
        assert(super::hist::hist_open(pb, e, rc)) by {
            assert forall|p: PathId| #[trigger] pb.has(p) implies (pb.path(p).dcid matches Some(y) ==> cid_held(pb, p, y)) by {
                assert(pa.has(p));
                if p != q {
                    assert(pb.path(p) == pa.path(p));
                }
            }
            assert forall|p: PathId, i: int| 0 <= i < e.len() && #[trigger] cid_held(pb, p, e[i].1@) && (cid_tied(rc, e[i].1@) || cid_once(rc, e[i].1@)) implies super::hist::cid_in_use(pb, e[i].1@)
                && (cid_tied(rc, e[i].1@) ==> e[i].3) by {
                let y = e[i].1@;
                assert(cid_held(pa, p, y));
                assert(super::hist::cid_in_use(pa, y));
                let u = choose|u: PathId| #[trigger] pa.has(u) && pa.path(u).dcid == Some(y);
                if u == q {
                    assert(pb.has(r) && pb.path(r).dcid == Some(y));
                } else {
                    assert(pb.has(u) && pb.path(u).dcid == Some(y));
                }
            }
            assert forall|p: PathId| #[trigger] pb.has(p) && pb.path(p).lone implies (pb.path(p).dcid matches Some(y) ==> (cid_tied(rc, y)
                ==> !pb.path(p).dcids.drop_last().contains(y))) by {
                assert(p != q && pa.has(p) && pb.path(p) == pa.path(p));
            }
            assert forall|p: PathId, u: PathId| #[trigger] pb.has(p) && pb.path(p).lone && (pb.path(p).dcid matches Some(y) && cid_tied(rc, y)
                && peer_has_cid(e, y) && #[trigger] cid_held(pb, u, pb.path(p).dcid->0)) implies pb.has(u) && pb.path(u).dcid == pb.path(p).dcid by {
                assert(p != q && pa.has(p) && pb.path(p) == pa.path(p));
                let y = pb.path(p).dcid->0;
                assert(cid_held(pa, u, y));
                assert(pa.has(u) && pa.path(u).dcid == Some(y));
                if u == q {
                    assert(y == c);
                    assert(!cid_held(pb, q, c));
                }
            }
        }
        assert forall|p: PathId| #[trigger] pa.has(p) && crate::path::proven(pa.path(p)) implies crate::path::proven(pb.path(p)) by {
            if p != q {
                assert(pb.path(p) == pa.path(p));
            }
        }
        assert(pa.has(self.hs_path)) by { assert(pa.wf()); }
        assert(pb.path(self.hs_path).amp_trace == pa.path(self.hs_path).amp_trace && pb.path(self.hs_path).state == pa.path(self.hs_path).state);
        assert(crate::api_spec::home_ids::by_handshake(pb, self.hs_path) == crate::api_spec::home_ids::by_handshake(pa, self.hs_path));
        assert(crate::api_spec::home_ids::home_ids(pb, e, rc, self.hs_path)) by {
            assert(crate::api_spec::home_ids::home_ids(pa, e, rc, self.hs_path));
            if crate::api_spec::home_ids::by_handshake(pb, self.hs_path) {
                assert forall|i: int| 0 <= i < e.len() && #[trigger] cid_held(pb, self.hs_path, e[i].1@) && cid_once(rc, e[i].1@) implies crate::api_spec::home_ids::with_proven(pb, e[i].1@) by {
                    let y = e[i].1@;
                    assert(cid_held(pa, self.hs_path, y));
                    assert(crate::api_spec::home_ids::with_proven(pa, y));
                    let u = choose|u: PathId| #[trigger] pa.has(u) && crate::path::proven(pa.path(u)) && pa.path(u).dcid == Some(y);
                    if u == q {
                        assert(pb.has(r) && crate::path::proven(pb.path(r)) && pb.path(r).dcid == Some(y));
                    } else {
                        assert(pb.has(u) && pb.path(u) == pa.path(u));
                    }
                }
            }
        }
        assert(parts::used_held(pb, e, self.peer_cids.current_spec(), false, None)) by {
            reveal(parts::used_all);
            let cur = self.peer_cids.current_spec();
            assert(parts::used_held(pa, e, cur, false, None));
            assert forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).3 && e[i].0 != cur && None::<Seq<u8>> != Some(e[i].1@) implies crate::api_spec::p10a::given_once(
                pb, e[i].1@) by {
                assert(crate::api_spec::p10a::given_once(pa, e[i].1@));
                let u = choose|u: PathId| #[trigger] cid_held(pa, u, e[i].1@);
                if u == q && e[i].1@ == c {
                    assert(cid_held(pa, r, c));
                    assert(cid_held(pb, r, c));
                } else {
                    assert(cid_held(pb, u, e[i].1@));
                }
            }
        }
    }

    /// `q` drops its ID, which stays with another path. Where none of its holders sent under it (`Paths::lone_center`),
    /// the others stay `lone` (`unshare_dcid`).
    #[verifier::spinoff_prover]
    fn drop_dcid(&mut self, q: PathId)
        requires
            old(self).wf_rest(),
            old(self).paths.has(q),
            old(self).unused_unheld(),
            old(self).closed_spec() || super::hist::dcid_free(old(self).paths, old(self).peer_cids.entries(), q),
        ensures
            final(self).lc == old(self).lc,
            final(self).peer_cids == old(self).peer_cids,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).unused_unheld(),
            final(self).frames_kept(*old(self)),
            final(self).peer_used_kept(*old(self)),
            final(self).clocks_kept(*old(self)),
            kept_lone(old(self).paths, final(self).paths, q),
            kept(old(self).paths, final(self).paths, q) || kept_lone(old(self).paths, final(self).paths, q),
            final(self).paths.path(q).dcid is None && Connection::same_proof(old(self).paths.path(q), final(self).paths.path(q)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof { self.paths.lemma_wf(); self.peer_cids.lemma_wf(); }
        if !self.is_closed() && self.live_dcid(q) && !(self.hs_path == q && opt_eq(self.paths.dcid(q), Some(self.ids.client_scid()))) {
            if let Some(r) = self.paths.lone_center(q) {
                proof {
                    let w = choose|w: PathId| w != q && #[trigger] self.paths.has(w) && self.paths.path(w).dcid == self.paths.path(q).dcid
                        && (crate::path::proven(self.paths.path(q)) ==> crate::path::proven(self.paths.path(w)));
                    assert(self.may_part(q, r));
                }
                self.unshare_dcid(q, Ghost(r));
                return;
            }
        }
        self.drop_shared(q);
    }

    /// `q`'s ID is one the peer has not retired.
    fn live_dcid(&self, q: PathId) -> (r: bool)
        requires
            self.paths.wf(),
            self.peer_cids.wf(),
            self.paths.has(q),
        ensures
            r ==> self.paths.path(q).dcid is Some && peer_has_cid(self.peer_cids.entries(), self.paths.path(q).dcid->0),
    {
        match self.paths.dcid(q) {
            Some(c) => self.peer_cids.holds(c),
            None => false,
        }
    }

    /// `q` drops its ID, which stays with another path: the holders are no longer `lone`, for `q` may have sent under it.
    #[verifier::spinoff_prover]
    fn drop_shared(&mut self, q: PathId)
        requires
            old(self).wf_rest(),
            old(self).paths.has(q),
            old(self).unused_unheld(),
            old(self).closed_spec() || super::hist::dcid_free(old(self).paths, old(self).peer_cids.entries(), q),
        ensures
            final(self).lc == old(self).lc,
            final(self).peer_cids == old(self).peer_cids,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).unused_unheld(),
            final(self).frames_kept(*old(self)),
            final(self).peer_used_kept(*old(self)),
            final(self).clocks_kept(*old(self)),
            kept_lone(old(self).paths, final(self).paths, q),
            final(self).paths.path(q) == crate::path::dcid_set(old(self).paths.path(q), None, !old(self).closed_spec()),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof { self.paths.lemma_wf(); self.peer_cids.lemma_wf(); }
        let ghost s0 = *self;
        self.free_dcid(q);
        let ghost s1 = *self;
        proof { self.lemma_rest_but(None); }
        self.put_dcid(q, None);
        proof {
            assert(self.paths.path(q).dcid is None);
            self.lemma_unheld_edit(s1, q);
            Connection::lemma_rx_quiet_trans(s0, s1, *self);
            assert forall|p: PathId| p != q implies lone_off(s0.paths.path(p), #[trigger] self.paths.path(p)) by {
                assert(self.paths.path(p) == s1.paths.path(p));
                assert(lone_off(s0.paths.path(p), s1.paths.path(p)));
            }
        }
    }

    /// Of the paths in conflict with `path`, one that has proved the most.
    fn best_rival(&self, path: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<PathId>)
        requires
            old(bud).n() >= c_path_walk(),
            self.paths.wf(),
            self.paths.has(path),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_path_walk(),
            r is None ==> forall|q: PathId| #[trigger] self.paths.has(q) ==> self.pair_ok(q, path),
            r matches Some(g) ==> self.paths.has(g) && !self.pair_ok(g, path) && forall|q: PathId| #[trigger]
                self.paths.has(q) && !self.pair_ok(q, path) ==> Connection::rank_of(self.paths.path(q)) <= Connection::rank_of(self.paths.path(g)),
    {
        proof { self.paths.lemma_wf(); }
        let n = self.paths.len();
        let ghost ids = self.paths.ids();
        let mut r: Option<PathId> = None;
        let mut i: usize = 0;
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.paths.wf(),
                self.paths.has(path),
                ids == self.paths.ids(),
                n == ids.len(),
                i <= n,
                r is None ==> forall|k: int| 0 <= k < i ==> self.pair_ok(#[trigger] ids[k], path),
                r matches Some(g) ==> self.paths.has(g) && !self.pair_ok(g, path) && forall|k: int| 0 <= k < i && !self.pair_ok(
                    #[trigger] ids[k],
                    path,
                ) ==> Connection::rank_of(self.paths.path(ids[k])) <= Connection::rank_of(self.paths.path(g)),
                n <= c_path_walk(),
                old(bud).n() >= c_path_walk(),
                old(bud).n() - bud.n() == i,
            decreases n - i,
        {
            tick(Tracked(bud), 1);
            let q = self.path_at(i);
            if self.pair_conflict(q, path) {
                let more = match r {
                    Some(g) => self.rank(q) > self.rank(g),
                    None => true,
                };
                if more {
                    r = Some(q);
                }
            }
            i += 1;
        }
        proof {
            assert forall|q: PathId| #[trigger] self.paths.has(q) implies exists|k: int| 0 <= k < n && #[trigger] ids[k] == q by {
                let k = choose|k: int| 0 <= k < ids.len() && ids[k] == q;
                assert(ids[k] == q);
            }
        }
        r
    }

    /// The pairs of `path` that the peer's new CID on it broke (RFC 9000 §9.5): of the paths in conflict the one that has proved the
    /// most keeps the ID, the active one of two that proved as much; every other is left without. The active path takes an unused ID
    /// then; with none, the connection goes to the path that kept it, which is usable (§9.3.2: it reverts to it, and is not closed).
    #[verifier::spinoff_prover]
    fn part_paths(&mut self, path: PathId, newest: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_part(),
            old(self).wf_rest(),
            old(self).paths.path(old(self).paths.active_spec()).dcid is Some,
            old(self).unused_unheld(),
            old(self).paths.has(path),
            forall|q: PathId| #[trigger] old(self).paths.has(q) ==> old(self).not_stale(q),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= c_part(),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).peer_used_kept(*old(self)),
            Connection::none_robbed(*old(self), *final(self)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) ==> final(self).not_stale(q),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
            (forall|q: PathId| #[trigger] old(self).paths.has(q) ==> q == path) ==> final(self).paths.active_spec() == old(self).paths.active_spec(),
    {
        proof {
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
        }
        let ghost s0 = *self;
        let g = match self.best_rival(path, Tracked(bud)) {
            None => {
                proof {
                    self.lemma_no_rival(path);
                    self.lemma_grew_same(s0);
                    crate::api_spec::path_heard::lemma_tr_refl(s0.paths);
                }
                return;
            },
            Some(g) => g,
        };
        self.part_from(path, g, newest, Tracked(bud));
    }

    /// `part_paths` where `g` is `path`'s best rival (split for the rlimit).
    #[verifier::spinoff_prover]
    fn part_from(&mut self, path: PathId, g: PathId, newest: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_path_walk() + crate::cid::c_pc_walk(),
            old(self).wf_rest(),
            old(self).paths.path(old(self).paths.active_spec()).dcid is Some,
            old(self).unused_unheld(),
            old(self).paths.has(path),
            forall|q: PathId| #[trigger] old(self).paths.has(q) ==> old(self).not_stale(q),
            old(self).paths.has(g) && !old(self).pair_ok(g, path),
            forall|q: PathId| #[trigger] old(self).paths.has(q) && !old(self).pair_ok(q, path)
                ==> Connection::rank_of(old(self).paths.path(q)) <= Connection::rank_of(old(self).paths.path(g)),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= c_path_walk() + crate::cid::c_pc_walk(),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).peer_used_kept(*old(self)),
            Connection::none_robbed(*old(self), *final(self)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) ==> final(self).not_stale(q),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        self.part_run(path, g, newest, Tracked(bud));
        proof { Connection::lemma_parting_open(*old(self), *self); }
    }

    /// `part_from`, what the split leaves alone said as one (`parting`, for the rlimit).
    #[verifier::spinoff_prover]
    fn part_run(&mut self, path: PathId, g: PathId, newest: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_path_walk() + crate::cid::c_pc_walk(),
            old(self).wf_rest(),
            old(self).paths.path(old(self).paths.active_spec()).dcid is Some,
            old(self).unused_unheld(),
            old(self).paths.has(path),
            forall|q: PathId| #[trigger] old(self).paths.has(q) ==> old(self).not_stale(q),
            old(self).paths.has(g) && !old(self).pair_ok(g, path),
            forall|q: PathId| #[trigger] old(self).paths.has(q) && !old(self).pair_ok(q, path)
                ==> Connection::rank_of(old(self).paths.path(q)) <= Connection::rank_of(old(self).paths.path(g)),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= c_path_walk() + crate::cid::c_pc_walk(),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            Connection::none_robbed(*old(self), *final(self)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) ==> final(self).not_stale(q),
            Connection::parting(*old(self), *final(self)),
    {
        hide(Connection::rank_of);
        proof { assert(self.paths.wf()) by { reveal(parts::wf_parts); } self.paths.lemma_wf(); }
        let ghost s0 = *self;
        let a = self.paths.active();
        let (rp, rg) = (self.rank(path), self.rank(g));
        // The one that keeps the ID is the active path while the others lose it.
        // Of equals, the active one, else the one the client's newest packet came on.
        let wins = rp > rg || rp == rg && (path == a || newest && !(self.pair_conflict(a, path) && self.rank(a) == rp));
        let ghost w = if wins { path } else { g };
        self.leave_to(path, g, wins, Tracked(bud));
        let ghost s2 = *self;
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            s0.paths.lemma_wf();
            assert(self.paths.has(a)) by { assert(s0.paths.has(a)); }
            crate::api_spec::home_ids::lemma_proven(s0.paths.path(w));
        }
        if self.paths.active() != a {
            self.take_back(a, Tracked(bud));
            proof { Connection::lemma_parting_trans(s0, s2, *self); }
        }
        proof {
            Connection::lemma_parting_open(s0, *self);
            if self.paths.active_spec() != a {
                // The active path lost its ID, so it had proved less than `w`, or as much as `g`, which is not `w` then.
                assert(s2.paths.path(a) != s0.paths.path(a));
                if wins {
                    assert(!s0.pair_ok(a, path));
                } else {
                    assert(a == path);
                }
            }
            Connection::lemma_parted(s0, s2, *self, path, w, wins);
            Connection::lemma_parted_home(s0, s2, *self, path, wins);
        }
    }

    /// The connection goes to `a`, which takes an unused ID if it has none; with none left it stays where it is.
    #[verifier::spinoff_prover]
    fn take_back(&mut self, a: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= crate::cid::c_pc_walk(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(a),
            forall|q: PathId| #[trigger] old(self).paths.has(q) ==> old(self).not_stale(q),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk(),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            forall|q: PathId| #[trigger] final(self).paths.has(q) == old(self).paths.has(q),
            forall|q: PathId| #[trigger] final(self).paths.has(q) ==> final(self).not_stale(q),
            forall|q: PathId| #[trigger] final(self).paths.path(q) == old(self).paths.path(q) || final(self).paths.path(q).dcid is Some && q == a
                && old(self).paths.path(q).dcid is None,
            final(self).paths.active_spec() == a || *final(self) == *old(self) && old(self).paths.path(a).dcid is None
                && crate::api_spec::p10a::all_used(old(self).peer_cids.entries()),
            Connection::parting(*old(self), *final(self)),
            forall|q: PathId| #[trigger] Connection::same_proof(old(self).paths.path(q), final(self).paths.path(q)),
    {
        proof {
            reveal(Connection::parting);
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            self.lemma_grew_same(*self);
            crate::api_spec::path_heard::lemma_tr_refl(self.paths);
        }
        let ghost s0 = *self;
        if self.paths.dcid(a).is_none() {
            if !self.fresh_dcid(a, Tracked(bud)) {
                proof { reveal(Connection::moved_dcid); }
                return;
            }
        }
        let ghost s1 = *self;
        self.go_home(a);
        proof {
            Connection::lemma_rx_quiet_any_trans(s0, s1, *self);
            assert forall|q: PathId| #[trigger] self.paths.has(q) == s0.paths.has(q) by {}
            assert forall|q: PathId| #[trigger] self.paths.path(q) == s0.paths.path(q) || self.paths.path(q).dcid is Some && q == a
                && s0.paths.path(q).dcid is None by {
                assert(self.paths.path(q) == s1.paths.path(q));
            }
            assert forall|q: PathId| #[trigger] self.paths.has(q) implies self.not_stale(q) by {
                assert(s0.paths.has(q));
                assert(s0.not_stale(q));
                assert(self.paths.path(q) == s1.paths.path(q));
            }
        }
    }

    /// The split, and the way back, moved no proof of a path: an active path that stays was as usable as before.
    proof fn lemma_parted_home(o: Connection, m: Connection, c: Connection, path: PathId, wins: bool)
        requires
            o.paths.has(o.paths.active_spec()),
            wins ==> Connection::yielded(o, m, path),
            !wins ==> forall|q: PathId| q != path ==> lone_off(o.paths.path(q), #[trigger] m.paths.path(q)),
            !wins ==> Connection::same_proof(o.paths.path(path), m.paths.path(path)),
            forall|q: PathId| #[trigger] c.paths.has(q) == o.paths.has(q),
            forall|q: PathId| #[trigger] Connection::same_proof(m.paths.path(q), c.paths.path(q)),
            c.paths.active_spec() != o.paths.active_spec() ==> crate::path::usable(c.paths.path(c.paths.active_spec())),
        ensures
            crate::path::stays_home(o.paths, c.paths),
    {
        let a = o.paths.active_spec();
        assert(Connection::same_proof(m.paths.path(a), c.paths.path(a)));
        assert(Connection::same_proof(o.paths.path(a), m.paths.path(a)));
    }

    /// `part_paths` robbed no path: the split left `m`, `w` with the ID, and the active path of `o` then took one or did not.
    proof fn lemma_parted(o: Connection, m: Connection, c: Connection, path: PathId, w: PathId, wins: bool)
        requires
            o.paths.has(w),
            wins ==> w == path && Connection::yielded(o, m, path),
            !wins ==> w != path && o.paths.path(w).dcid == o.paths.path(path).dcid
                && (forall|q: PathId| q != path ==> lone_off(o.paths.path(q), #[trigger] m.paths.path(q))),
            !wins ==> Connection::rank_of(o.paths.path(path)) <= Connection::rank_of(o.paths.path(w)),
            forall|q: PathId| #[trigger] o.paths.has(q) && !o.pair_ok(q, path) ==> Connection::rank_of(o.paths.path(q)) <= Connection::rank_of(
                o.paths.path(w),
            ),
            forall|q: PathId| #[trigger] c.paths.has(q) == o.paths.has(q),
            forall|q: PathId| #[trigger] c.paths.path(q) == m.paths.path(q) || c.paths.path(q).dcid is Some && q == o.paths.active_spec()
                && m.paths.path(q).dcid is None,
            m.paths.path(w).dcid is Some,
            c.paths.active_spec() != o.paths.active_spec() ==> c.paths.active_spec() == w && Connection::rank_of(o.paths.path(w)) > 0
                && crate::api_spec::p10a::all_used(c.peer_cids.entries()),
            o.paths.path(w).mtu_ok ==> !o.paths.path(w).mtu_failed,
        ensures
            Connection::none_robbed(o, c),
    {
        assert(lone_off(o.paths.path(w), m.paths.path(w)));
        assert(c.paths.path(w) == m.paths.path(w));
        assert(c.paths.has(w));
        assert forall|q: PathId| #[trigger] o.paths.has(q) && o.paths.path(q).dcid is Some && c.paths.path(q).dcid is None
            implies c.paths.path(w).dcid == o.paths.path(q).dcid && Connection::rank_of(c.paths.path(w)) >= Connection::rank_of(o.paths.path(q)) by {
            assert(c.paths.path(q) == m.paths.path(q));
            if wins {
                assert(!lone_off(o.paths.path(q), m.paths.path(q)));
                assert(!o.pair_ok(q, path));
            } else {
                assert(q == path);
            }
        }
    }

    /// What the split of a pair leaves alone. Transitive.
    #[verifier::opaque]
    spec fn parting(o: Connection, c: Connection) -> bool {
        &&& c.lc == o.lc
        &&& Connection::n9_kept(o, c)
        &&& c.amp_grew(o)
        &&& c.frames_kept(o)
        &&& c.peer_used_kept(o)
        &&& Connection::rs_kept(o, c)
        &&& c.streams == o.streams
        &&& c.events == o.events
        &&& Connection::rx_quiet_any(o, c)
        &&& Connection::crx_kept(o, c)
    }

    proof fn lemma_parting_open(o: Connection, c: Connection)
        requires
            Connection::parting(o, c),
        ensures
            c.lc == o.lc,
            Connection::n9_kept(o, c),
            c.amp_grew(o),
            c.frames_kept(o),
            c.peer_used_kept(o),
            Connection::rs_kept(o, c),
            c.streams == o.streams,
            c.events == o.events,
            Connection::rx_quiet_any(o, c),
            Connection::crx_kept(o, c),
    {
        reveal(Connection::parting);
    }

    proof fn lemma_parting_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::parting(a, b),
            Connection::parting(b, c),
        ensures
            Connection::parting(a, c),
    {
        reveal(Connection::parting);
        c.lemma_grew_trans(b, a);
        Connection::lemma_rx_quiet_any_trans(a, b, c);
    }

    /// `part_paths`' split: `path` keeps the ID if it `wins`, else its best rival `g`; that one is the active path if the active one
    /// may have lost its own.
    #[verifier::spinoff_prover]
    fn leave_to(&mut self, path: PathId, g: PathId, wins: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_path_walk(),
            old(self).wf_rest(),
            old(self).paths.path(old(self).paths.active_spec()).dcid is Some,
            old(self).unused_unheld(),
            old(self).paths.has(path),
            old(self).paths.has(g),
            !old(self).pair_ok(g, path),
            forall|q: PathId| #[trigger] old(self).paths.has(q) && !old(self).pair_ok(q, path)
                ==> Connection::rank_of(old(self).paths.path(q)) <= Connection::rank_of(old(self).paths.path(g)),
            wins ==> Connection::rank_of(old(self).paths.path(path)) >= Connection::rank_of(old(self).paths.path(g)),
            !wins ==> Connection::rank_of(old(self).paths.path(path)) <= Connection::rank_of(old(self).paths.path(g)),
            forall|q: PathId| #[trigger] old(self).paths.has(q) ==> old(self).not_stale(q),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_path_walk(),
            final(self).peer_cids == old(self).peer_cids,
            final(self).wf_rest(),
            final(self).dcids_weak(),
            forall|q: PathId| #[trigger] final(self).paths.has(q) == old(self).paths.has(q),
            forall|q: PathId| #[trigger] final(self).paths.has(q) ==> final(self).not_stale(q),
            final(self).paths.active_spec() == if wins {
                path
            } else if old(self).paths.active_spec() == path {
                g
            } else {
                old(self).paths.active_spec()
            },
            wins ==> Connection::yielded(*old(self), *final(self), path),
            !wins ==> forall|q: PathId| q != path ==> lone_off(old(self).paths.path(q), #[trigger] final(self).paths.path(q)),
            !wins ==> final(self).paths.path(path).dcid is None && Connection::same_proof(old(self).paths.path(path), final(self).paths.path(path)),
            Connection::parting(*old(self), *final(self)),
    {
        if wins {
            self.keep_id(path, Tracked(bud));
        } else {
            // It only clears an ID.
            proof { Budget::ask(bud, 0); }
            self.yield_id(path, g);
        }
        proof { reveal(Connection::parting); }
    }

    /// `leave_to` where `path` keeps the ID.
    #[verifier::spinoff_prover]
    fn keep_id(&mut self, path: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_path_walk(),
            old(self).wf_rest(),
            old(self).unused_unheld(),
            old(self).paths.has(path),
            old(self).paths.path(path).dcid is Some,
            forall|q: PathId| #[trigger] old(self).paths.has(q) && !old(self).pair_ok(q, path)
                ==> Connection::rank_of(old(self).paths.path(q)) <= Connection::rank_of(old(self).paths.path(path)),
            forall|q: PathId| #[trigger] old(self).paths.has(q) ==> old(self).not_stale(q),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_path_walk(),
            final(self).lc == old(self).lc,
            final(self).peer_cids == old(self).peer_cids,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).peer_used_kept(*old(self)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) == old(self).paths.has(q),
            forall|q: PathId| #[trigger] final(self).paths.has(q) ==> final(self).not_stale(q),
            final(self).paths.active_spec() == path,
            Connection::yielded(*old(self), *final(self), path),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        let ghost s0 = *self;
        self.go_home(path);
        let ghost s1 = *self;
        proof {
            assert(self.may_yield(path)) by {
                assert forall|q: PathId| !crate::path::proven(self.paths.path(path)) && #[trigger] self.paths.has(q)
                    && crate::path::proven(self.paths.path(q)) implies self.pair_ok(q, path) by {
                    assert(s0.paths.has(q));
                    assert(self.paths.path(q) == s0.paths.path(q) && self.paths.path(path) == s0.paths.path(path));
                }
            }
        }
        self.repair_pairs(path, Tracked(bud));
        proof {
            Connection::lemma_rx_quiet_any_trans(s0, s1, *self);
            self.lemma_yielded_from(s0, s1, path);
        }
    }

    /// `yielded` from the state before the active path moved.
    proof fn lemma_yielded_from(&self, s0: Connection, s1: Connection, path: PathId)
        requires
            forall|q: PathId| #[trigger] s1.paths.path(q) == s0.paths.path(q),
            s1.paths.ids() == s0.paths.ids(),
            self.paths.ids() == s1.paths.ids(),
            self.peer_cids == s0.peer_cids,
            Connection::yielded(s1, *self, path),
            forall|q: PathId| #[trigger] s0.paths.has(q) ==> s0.not_stale(q),
        ensures
            Connection::yielded(s0, *self, path),
            forall|q: PathId| #[trigger] self.paths.has(q) == s0.paths.has(q),
            forall|q: PathId| #[trigger] self.paths.has(q) ==> self.not_stale(q),
    {
        assert(s1.paths.path(path) == s0.paths.path(path));
        assert forall|q: PathId| lone_off(s0.paths.path(q), #[trigger] self.paths.path(q)) || !s0.pair_ok(q, path) && self.paths.path(q).dcid is None
            && Connection::same_proof(s0.paths.path(q), self.paths.path(q)) by {
            assert(s1.paths.path(q) == s0.paths.path(q));
        }
        assert forall|q: PathId| #[trigger] self.paths.has(q) implies self.not_stale(q) by {
            assert(s0.paths.has(q));
            assert(s0.not_stale(q));
            assert(lone_off(s0.paths.path(q), self.paths.path(q)) || self.paths.path(q).dcid is None);
        }
    }

    /// `leave_to` where `path` loses the ID to `g`.
    #[verifier::spinoff_prover]
    fn yield_id(&mut self, path: PathId, g: PathId)
        requires
            old(self).wf_rest(),
            old(self).paths.path(old(self).paths.active_spec()).dcid is Some,
            old(self).unused_unheld(),
            old(self).paths.has(path),
            old(self).paths.has(g),
            !old(self).pair_ok(g, path),
            Connection::rank_of(old(self).paths.path(path)) <= Connection::rank_of(old(self).paths.path(g)),
            forall|q: PathId| #[trigger] old(self).paths.has(q) ==> old(self).not_stale(q),
        ensures
            final(self).lc == old(self).lc,
            final(self).peer_cids == old(self).peer_cids,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).peer_used_kept(*old(self)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) == old(self).paths.has(q),
            forall|q: PathId| #[trigger] final(self).paths.has(q) ==> final(self).not_stale(q),
            final(self).paths.active_spec() == if old(self).paths.active_spec() == path {
                g
            } else {
                old(self).paths.active_spec()
            },
            forall|q: PathId| q != path ==> lone_off(old(self).paths.path(q), #[trigger] final(self).paths.path(q)),
            final(self).paths.path(path).dcid is None && Connection::same_proof(old(self).paths.path(path), final(self).paths.path(path)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { assert(self.paths.wf()) by { reveal(parts::wf_parts); } }
        let ghost s0 = *self;
        if path == self.paths.active() {
            self.go_home(g);
        } else {
            proof {
                self.lemma_grew_same(s0);
                crate::api_spec::path_heard::lemma_tr_refl(s0.paths);
            }
        }
        let ghost s1 = *self;
        proof {
            assert(s1.paths.path(g) == s0.paths.path(g) && s1.paths.path(path) == s0.paths.path(path));
            assert(s1.paths.has(g));
        }
        self.drop_dcid(path);
        proof {
            assert forall|q: PathId| q != path implies lone_off(s0.paths.path(q), #[trigger] self.paths.path(q)) by {
                assert(lone_off(s1.paths.path(q), self.paths.path(q)));
                assert(s1.paths.path(q) == s0.paths.path(q));
            }
            self.lemma_no_rival(path);
            Connection::lemma_rx_quiet_any_trans(s0, s1, *self);
            assert forall|q: PathId| #[trigger] self.paths.has(q) implies self.not_stale(q) by {
                assert(s0.paths.has(q));
                assert(s0.not_stale(q));
                if q != path {
                    assert(lone_off(s0.paths.path(q), self.paths.path(q)));
                }
            }
        }
    }

    /// Entry `i` of the path table.
    pub(super) fn path_at(&self, i: usize) -> (q: PathId)
        requires
            self.paths.wf(),
            i < self.paths.ids().len(),
        ensures
            q == self.paths.ids()[i as int],
            self.paths.has(q),
    {
        let q = self.paths.id_at(i);
        proof {
            assert(self.paths.ids()[i as int] == q);
        }
        q
    }

    /// `q1` and `q2` share a DCID, not the zero-length one, though the peer used different CIDs on them.
    pub(super) fn pair_conflict(&self, q1: PathId, q2: PathId) -> (r: bool)
        requires
            self.paths.wf(),
            self.paths.has(q1),
            self.paths.has(q2),
        ensures
            r == !self.pair_ok(q1, q2),
    {
        // An empty connection ID links nothing (§9.5): every path of such a client sends it.
        let linkable = match self.paths.dcid(q1) {
            Some(c) => c.len() > 0,
            None => false,
        };
        linkable && opt_eq(self.paths.dcid(q1), self.paths.dcid(q2)) && !opt_eq(
            self.paths.peer_used(q1),
            self.paths.peer_used(q2),
        )
    }

    /// Whether `q` holds a retired CID.
    pub(super) fn is_stale(&self, q: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            old(bud).n() >= crate::cid::c_pc_walk(),
            self.paths.wf(),
            self.peer_cids.wf(),
            self.paths.has(q),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk(),
            r == !self.not_stale(q),
    {
        match self.paths.dcid(q) {
            Some(c) => !self.peer_cids.is_active(c, Tracked(bud)),
            None => false,
        }
    }

    /// The path `path` noted the ID `d` (`set_peer_used`): what `part_paths` asks (split from `note_peer_used` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_peer_set(&self, s0: Connection, path: PathId, d: Seq<u8>)
        requires
            !s0.closed_spec(),
            s0.wf(),
            !s0.pend@.stranding,
            s0.paths.has(path),
            *self == (Connection { paths: self.paths, ..s0 }),
            self.paths.wf(),
            kept(s0.paths, self.paths, path),
            self.paths.path(path) == (SpecPath {
                peer_used: Some(d),
                peer_dcids: s0.paths.path(path).peer_dcids.push(d),
                amp_trace: s0.paths.path(path).amp_trace.push(AmpEv::Used(d)),
                heard: self.paths.path(path).heard,
                ..s0.paths.path(path)
            }),
        ensures
            self.wf_rest(),
            self.unused_unheld(),
            self.paths.has(path),
            self.paths.path(self.paths.active_spec()).dcid is Some,
            forall|q: PathId| #[trigger] self.paths.has(q) ==> self.not_stale(q),
            forall|q: PathId| #[trigger] s0.paths.has(q) ==> self.paths.has(q),
            forall|q: PathId| #[trigger] self.paths.has(q) ==> s0.paths.has(q),
            self.paths.active_spec() == s0.paths.active_spec(),
            self.amp_grew(s0),
    {
        reveal(parts::wf_parts);
        s0.lemma_weak_of_wf();
        assert forall|q: PathId| #[trigger] s0.paths.has(q) implies self.paths.has(q)
            && (q != path ==> self.paths.amp_trace(q) == s0.paths.amp_trace(q)) by {
            if q != path {
                assert(self.paths.path(q) == s0.paths.path(q));
            }
        }
        assert(self.paths.amp_trace(path).drop_last() =~= s0.paths.amp_trace(path));
        self.lemma_path_edit(s0, path);
        assert(super::hist::hist_kept(s0.paths, self.paths)) by {
            assert forall|x: Seq<u8>| #[trigger] s0.paths.path(path).peer_dcids.contains(x) implies self.paths.path(path).peer_dcids.contains(x) by {
                let k = choose|k: int| 0 <= k < s0.paths.path(path).peer_dcids.len() && s0.paths.path(path).peer_dcids[k] == x;
                assert(self.paths.path(path).peer_dcids[k] == x);
            }
        }
        self.lemma_hist_same(s0);
        self.lemma_unheld_edit(s0, path);
        assert forall|q: PathId| #[trigger] s0.paths.has(q) implies self.not_stale(q) by {
            assert(s0.not_stale(q));
        }
    }

    /// §9.5: the peer used `path`'s DCID `dcid` on this packet: records it, and splits any pair it
    /// breaks (the peer rotating CIDs on one member of a NAT-rebinding pair) by what each path has proved (`part_paths`).
    /// `newest`: no 1-RTT packet of a higher number has come.
    #[verifier::spinoff_prover]
    pub(super) fn note_peer_used(&mut self, path: PathId, dcid: &[u8], newest: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= c_part(),
            old(self).wf(),
            !old(self).pend@.stranding,
            old(self).paths.has(path),
            dcid@.len() <= MAX_CID_LEN,
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 3 * m_cid(),
            old(bud).n() - final(bud).n() <= c_part(),
            // C8: no close here (docs/design/rfcq-verus.md).
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            // With no other path the connection does not move.
            (forall|q: PathId| #[trigger] old(self).paths.has(q) ==> q == path) ==> final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).paths.path(path).peer_used == Some(dcid@),
            Connection::none_robbed(*old(self), *final(self)),
            final(self).chal_used == old(self).chal_used,
            Connection::probes_kept(*old(self), *final(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_calm(*old(self), *final(self)),
            crate::api_spec::path_heard::used_on(old(self).paths, final(self).paths, path, dcid@),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        proof {
            s0.lemma_weak_of_wf();
        }
        proof { Budget::ask(bud, m_cid()); }
        self.paths.set_peer_used(path, dcid);
        proof {
            self.lemma_peer_set(s0, path, dcid@);
        }
        let ghost s1 = *self;
        self.part_paths(path, newest, Tracked(bud));
        proof {
            crate::api_spec::path_heard::lemma_used_then(s0.paths, s1.paths, self.paths, path, dcid@);
            assert(s0.paths.wf() && self.paths.wf()) by { reveal(parts::wf_parts); }
            // The one new event is `Used`, no answer: no path is newly without its second validation.
            reveal(crate::api_spec::path_heard::used_on);
            assert forall|q: PathId| crate::api_spec::path_heard::tr_grew(crate::api_spec::path_heard::tr(s0.paths, q), #[trigger] crate::api_spec::path_heard::tr(self.paths, q)) by {}
            crate::api_spec::path_heard::lemma_unanswered_lacks(s0.paths, self.paths);
            self.lemma_grew_trans(s1, s0);
            self.lemma_wf_of_weak();
            assert forall|q: PathId| #[trigger] s0.paths.has(q) implies s1.paths.has(q) && Connection::same_proof(s0.paths.path(q), s1.paths.path(q))
                && s1.paths.path(q).dcid == s0.paths.path(q).dcid by {
                if q != path {
                    assert(s1.paths.path(q) == s0.paths.path(q));
                }
            }
            Connection::lemma_robbed_past(s0, s1, *self);
        }
    }

    /// `none_robbed` past a step that kept every path's proof and ID (split from `note_peer_used` for the rlimit).
    proof fn lemma_robbed_past(a: Connection, b: Connection, c: Connection)
        requires
            forall|q: PathId| #[trigger] a.paths.has(q) ==> b.paths.has(q) && Connection::same_proof(a.paths.path(q), b.paths.path(q))
                && b.paths.path(q).dcid == a.paths.path(q).dcid,
            b.paths.active_spec() == a.paths.active_spec(),
            Connection::none_robbed(b, c),
        ensures
            Connection::none_robbed(a, c),
    {
    }

    /// Some path other than `a` holds `cur` under another peer CID than `a` does.
    pub(super) fn cur_taken(&self, a: PathId, cur: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            old(bud).n() >= c_path_walk(),
            self.paths.wf(),
            self.paths.has(a),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_path_walk(),
            !r ==> forall|q: PathId|
                #[trigger] self.paths.has(q) && q != a && self.paths.path(q).dcid == Some(cur@)
                    ==> self.paths.path(q).peer_used is Some && self.paths.path(q).peer_used == self.paths.path(a).peer_used,
            r ==> self.two_paths(),
            r ==> exists|q: PathId| #[trigger] self.paths.has(q) && self.paths.path(q).dcid == Some(cur@),
    {
        proof { self.paths.lemma_wf(); }
        let n = self.paths.len();
        let mut i: usize = 0;
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.paths.wf(),
                self.paths.has(a),
                n == self.paths.ids().len(),
                i <= n,
                forall|k: int|
                    #![trigger self.paths.ids()[k]]
                    0 <= k < i && self.paths.ids()[k] != a && self.paths.path(self.paths.ids()[k]).dcid
                        == Some(cur@) ==> self.paths.path(self.paths.ids()[k]).peer_used is Some
                        && self.paths.path(self.paths.ids()[k]).peer_used == self.paths.path(a).peer_used,
                n <= c_path_walk(),
                old(bud).n() >= c_path_walk(),
                old(bud).n() - bud.n() == i,
            decreases n - i,
        {
            tick(Tracked(bud), 1);
            let q = self.path_at(i);
            if q != a && opt_eq(self.paths.dcid(q), Some(cur)) && !(self.paths.peer_used(q).is_some() && opt_eq(
                self.paths.peer_used(q),
                self.paths.peer_used(a),
            )) {
                assert(self.paths.has(q) && self.paths.has(a) && q != a);
                return true;
            }
            i += 1;
        }
        proof {
            assert forall|q: PathId|
                #[trigger] self.paths.has(q) && q != a && self.paths.path(q).dcid == Some(cur@) implies self.paths.path(q).peer_used is Some
                && self.paths.path(q).peer_used == self.paths.path(a).peer_used by {
                let k = choose|k: int| 0 <= k < self.paths.ids().len() && self.paths.ids()[k] == q;
                assert(self.paths.ids()[k] == q);
            }
        }
        false
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10
    //# An endpoint MAY discard connection state if it does not have a
    //# validated path on which it can send packets; see Section 8.2.
    /// No path the connection may send on has a connection ID left for it: none is unused, and every usable path but the
    /// active one holds a retired one or none (the active one's is retired: `rewrite_active`'s requires).
    pub(super) open(super) spec fn stranded(&self) -> bool {
        &&& self.stranded_open()
        // Closed, it holds every ID still on record that was issued once.
        &&& self.phase_spec() is Closed ==> crate::api_spec::p10a::all_held(self.paths, self.peer_cids.entries(), self.peer_cids.received_cids())
        // .. and every path has its ID in its record.
        &&& self.phase_spec() is Closed ==> crate::api_spec::p10a::all_recorded(self.paths)
    }

    /// `stranded`, of the paths and IDs alone: what stands before the close.
    pub(super) open(super) spec fn stranded_open(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.peer_cids.entries().len() ==> (#[trigger] self.peer_cids.entries()[i]).3
        &&& forall|q: PathId| #[trigger] self.paths.has(q) && q != self.paths.active_spec() ==> !self.is_home(q)
        &&& self.two_paths()
    }

    /// Every ID on record that was issued once, but `cur`, is some path's.
    pub(super) open(super) spec fn held_but_cid(&self, cur: Seq<u8>) -> bool {
        let e = self.peer_cids.entries();
        forall|i: int| 0 <= i < e.len() && crate::api_spec::cid_hist::cid_once(self.peer_cids.received_cids(), (#[trigger] e[i]).1@) && e[i].1@ != cur
            ==> exists|r: PathId| #[trigger] self.paths.has(r) && self.paths.path(r).dcid == Some(e[i].1@)
    }

    /// Stranded while it may send: each ID was given to a path, and so is held by one, but for the current one.
    proof fn lemma_held_but_cid(&self, cur: Seq<u8>)
        requires
            self.wf_hist(),
            !self.closed_spec(),
            self.stranded_open(),
            forall|i: int| 0 <= i < self.peer_cids.entries().len() && (#[trigger] self.peer_cids.entries()[i]).0 == self.peer_cids.current_spec()
                ==> self.peer_cids.entries()[i].1@ == cur,
        ensures
            self.held_but_cid(cur),
    {
        reveal(parts::wf_hist);
        reveal(parts::used_all);
        let (e, rc) = (self.peer_cids.entries(), self.peer_cids.received_cids());
        assert forall|i: int| 0 <= i < e.len() && crate::api_spec::cid_hist::cid_once(rc, (#[trigger] e[i]).1@) && e[i].1@ != cur implies exists|r: PathId| #[trigger] self.paths.has(r)
            && self.paths.path(r).dcid == Some(e[i].1@) by {
            assert(e[i].3 && e[i].0 != self.peer_cids.current_spec());
            assert(crate::api_spec::p10a::given_once(self.paths, e[i].1@));
            let q = choose|q: PathId| #[trigger] crate::api_spec::cid_hist::cid_held(self.paths, q, e[i].1@);
            assert(crate::api_spec::cid_hist::cid_held(self.paths, q, e[i].1@));
            assert(super::hist::cid_in_use(self.paths, e[i].1@));
        }
    }

    /// The connection has two paths at least. Only then is its ID taken by another (`cur_taken`), so only then is it stranded: with one
    /// path the ID that a NEW_CONNECTION_ID leaves it, one at or past the floor, is its own to send with.
    pub(super) open(super) spec fn two_paths(&self) -> bool {
        exists|p: PathId, q: PathId| #[trigger] self.paths.has(p) && #[trigger] self.paths.has(q) && p != q
    }

    /// No path but the active one came to be a path that may be sent on.
    pub(super) open(super) spec fn no_new_home(o: Connection, c: Connection) -> bool {
        &&& c.peer_cids == o.peer_cids
        &&& c.paths.active_spec() == o.paths.active_spec()
        &&& forall|q: PathId| #[trigger] c.paths.has(q) && q != c.paths.active_spec() ==> o.paths.has(q) && (c.is_home(q) ==> o.is_home(q))
    }

    /// Space `k` can number no packet more: its numbers are used up (RFC 9000 §12.3), or four bytes no longer tell the
    /// next one from those the peer has not acknowledged (§17.1).
    pub(super) open(super) spec fn pn_spent(&self, k: PacketKind) -> bool {
        let s = self.sent(k);
        s.next_pn_spec() >= pn_end(k) || !crate::pn::pn_len_ok(s.next_pn_spec(), s.largest_acked_spec(), 4)
    }

    /// `no_pn_left`, opaque: a live space can number no packet more, so the connection can send no word of its end.
    #[verifier::opaque]
    pub open(super) spec fn pn_out(&self) -> bool {
        exists|k: PacketKind| #[trigger] self.tx_live(k) && self.pn_spent(k)
    }

    /// A Closed connection stays Closed, and what is left to free of it never grows (`conn_ended_less`).
    pub(super) open(super) spec fn ended_less(o: Connection, c: Connection) -> bool {
        &&& Connection::shut_on(o, c)
        &&& o.phase_spec() is Closed ==> {
            &&& c.phase_spec() is Closed
            &&& c.rx_measure() <= o.rx_measure()
            &&& c.crypto_backlog() <= o.crypto_backlog()
            &&& c.rec_w() <= o.rec_w()
            &&& o.closed_retired() ==> c.closed_retired()
            // Closed teardown: 1-RTT records moved to the teardown do not come back.
            &&& !o.rec_left_spec() ==> !c.rec_left_spec()
        }
    }

    /// A connection Closed by what it received is `stranded`. It composes: a Closed connection keeps its paths and the
    /// peer's connection IDs.
    pub(super) open(super) spec fn rx_ended(o: Connection, c: Connection) -> bool {
        &&& Connection::tail_ended(o, c)
        &&& c.phase_spec() is Draining ==> o.phase_spec() is Draining || o.phase_spec() is Open
    }

    /// `conn_tail_ended` of the connection.
    pub(super) open(super) spec fn tail_ended(o: Connection, c: Connection) -> bool {
        &&& c.phase_spec() is Closed && (o.phase_spec() is Closed ==> o.stranded()) ==> c.stranded()
        &&& c.phase_spec() is Closed ==> o.phase_spec() is Closed || o.phase_spec() is Open
        &&& c.phase_spec() is Open || c.phase_spec() is Closing ==> c.closes() == o.closes()
        &&& Connection::ended_less(o, c)
    }

    /// `conn_owed_kept` of the connection.
    pub open spec fn owed_kept(&self, o: Connection) -> bool {
        &&& crate::lifecycle::phase_le(o.phase_spec(), self.phase_spec())
        &&& o.phase_spec() is Closing && self.phase_spec() is Closing && self.owes_close() ==> o.owes_close()
    }

    /// A connection Closed by a poll for a datagram is out of packet numbers (`pn_out`), and was open: a closing one keeps its period. It
    /// composes within the poll.
    pub(super) open(super) spec fn tx_ground(o: Connection, c: Connection) -> bool {
        &&& c.phase_spec() is Closed && (o.phase_spec() is Closed ==> o.pn_out()) ==> c.pn_out()
        &&& c.phase_spec() is Closed && !(o.phase_spec() is Closed) ==> o.phase_spec() is Open
    }

    /// `tx_ground`, and a connection Closed before the poll has no more left to free after it.
    pub(super) open(super) spec fn tx_ended(o: Connection, c: Connection) -> bool {
        &&& Connection::tx_ground(o, c)
        &&& Connection::ended_less(o, c)
    }

    pub(super) proof fn lemma_spent_ground(&self, k: PacketKind)
        requires
            self.tx_live(k),
            self.pn_spent(k),
        ensures
            self.pn_out(),
    {
        reveal(Connection::pn_out);
        assert(self.tx_live(k) && self.pn_spent(k));
    }

    /// What `closed_retired` reads is as it was, or emptier.
    pub(super) open(super) spec fn retired_same(o: Connection, c: Connection) -> bool {
        &&& c.streams == o.streams || c.streams is None
        &&& forall|k: PacketKind| #[trigger] c.crypto_held(k) <= o.crypto_held(k)
        // a well-formed connection's discarded spaces hold no send ranges
        &&& c.wf() || c.ctx_i.ranges_held() <= o.ctx_i.ranges_held() && c.ctx_h.ranges_held() <= o.ctx_h.ranges_held()
        &&& c.live_i ==> o.live_i
        &&& c.live_h ==> o.live_h
        &&& c.recv_1.range_count() <= o.recv_1.range_count()
        &&& c.events@.len() <= o.events@.len()
    }

    /// An op that keeps what `closed_retired` reads, or drops the streams, keeps a retired connection retired.
    pub(super) proof fn lemma_retired_same(o: Connection, c: Connection)
        ensures
            Connection::retired_same(o, c) && o.closed_retired() ==> c.closed_retired(),
    {
        if Connection::retired_same(o, c) && o.closed_retired() {
            assert(forall|k: PacketKind| #[trigger] c.crypto_held(k) <= o.crypto_held(k));
            if c.wf() {
                reveal(super::parts::wf_parts);
                super::helpers::lemma_ctx_both(c);
            }
        }
    }

    /// An op that keeps the phase, and what the grounds read, ends nothing.
    pub(super) proof fn lemma_ended_same(o: Connection, c: Connection)
        requires
            c.phase_spec() == o.phase_spec(),
            c.paths == o.paths,
            c.peer_cids == o.peer_cids,
            Connection::pns_kept(c, o),
            c.live_i == o.live_i,
            c.live_h == o.live_h,
            c.complete == o.complete,
            o.tx_open() ==> c.tx_open(),
        ensures
            Connection::ended_less(o, c) && (c.phase_spec() is Open || c.phase_spec() is Closing ==> c.closes() == o.closes()) && (c.phase_spec() is Draining ==> o.phase_spec() is Draining || o.phase_spec() is Open) ==> Connection::rx_ended(o, c),
            Connection::ended_less(o, c) ==> Connection::tx_ended(o, c),
            Connection::tx_ground(o, c),
    {
        reveal(Connection::pn_out);
        assert(forall|k: PacketKind| #[trigger] c.live(k) == o.live(k));
        Connection::lemma_pns_sent(c, o);
        assert(forall|q: PathId| #[trigger] c.is_home(q) == o.is_home(q));
        if o.pn_out() {
            let k = choose|k: PacketKind| #[trigger] o.tx_live(k) && o.pn_spent(k);
            assert(c.live(k) == o.live(k));
            assert(c.tx_live(k) && c.pn_spent(k));
        }
    }

    /// Path `q` may be sent on: usable, with a connection ID the peer has not retired.
    pub(super) open(super) spec fn is_home(&self, q: PathId) -> bool {
        usable(self.paths.path(q)) && self.paths.path(q).dcid is Some && self.not_stale(q)
    }

    /// A path other than `a` that may be sent on, if there is one.
    pub(super) fn other_home(&self, a: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<PathId>)
        requires
            old(bud).n() >= c_home(),
            self.paths.wf(),
            self.peer_cids.wf(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_home(),
            r matches Some(v) ==> self.paths.has(v) && v != a && self.is_home(v),
            r is None ==> forall|q: PathId| #[trigger] self.paths.has(q) && q != a ==> !self.is_home(q),
    {
        proof { self.paths.lemma_wf(); }
        let n = self.paths.len();
        let mut i: usize = 0;
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.paths.wf(),
                self.peer_cids.wf(),
                n == self.paths.ids().len(),
                i <= n,
                forall|k: int| 0 <= k < i && #[trigger] self.paths.ids()[k] != a ==> !self.is_home(self.paths.ids()[k]),
                n <= c_path_walk(),
                old(bud).n() >= c_home(),
                old(bud).n() - bud.n() <= i * (1 + crate::cid::c_pc_walk()),
            decreases n - i,
        {
            proof { lemma_walk_step(i as nat, c_path_walk(), 1 + crate::cid::c_pc_walk()); }
            tick(Tracked(bud), 1);
            let q = self.path_at(i);
            if q != a && matches!(self.paths.state(q), PathState::Validated) && !self.paths.mtu_failed(q)
                && self.paths.dcid(q).is_some() && !self.is_stale(q, Tracked(bud)) {
                return Some(q);
            }
            i += 1;
        }
        proof {
            lemma_walk_end(i as nat, c_path_walk(), 1 + crate::cid::c_pc_walk());
            assert forall|q: PathId| #[trigger] self.paths.has(q) && q != a implies !self.is_home(q) by {
                let k = choose|k: int| 0 <= k < self.paths.ids().len() && self.paths.ids()[k] == q;
                assert(self.paths.ids()[k] == q);
            }
        }
        None
    }

    /// The DCID rules between paths read no active path (`rewrite_active`'s move, split from it for the rlimit).
    proof fn lemma_active_pairs(&self, o: Connection)
        requires
            self.paths.ids() == o.paths.ids(),
            forall|q: PathId| #[trigger] self.paths.has(q) == o.paths.has(q),
            forall|q: PathId| #[trigger] self.paths.path(q) == o.paths.path(q),
            self.peer_cids == o.peer_cids,
        ensures
            o.unused_unheld() ==> self.unused_unheld(),
    {
    }

    /// `strand_active`'s IDs: the current one `cur` is some path's, and nothing of the paths changed.
    proof fn lemma_strand_held(s2: Connection, c: Connection, cur: Seq<u8>)
        requires
            s2.wf_rest(),
            !s2.closed_spec(),
            s2.stranded_open(),
            forall|i: int| 0 <= i < s2.peer_cids.entries().len() && (#[trigger] s2.peer_cids.entries()[i]).0 == s2.peer_cids.current_spec()
                ==> s2.peer_cids.entries()[i].1@ == cur,
            exists|q: PathId| #[trigger] s2.paths.has(q) && s2.paths.path(q).dcid == Some(cur),
            c.peer_cids == s2.peer_cids,
            c.paths == s2.paths,
        ensures
            crate::api_spec::p10a::all_held(c.paths, c.peer_cids.entries(), c.peer_cids.received_cids()),
            crate::api_spec::p10a::all_recorded(c.paths),
    {
        reveal(parts::wf_parts);
        s2.lemma_held_but_cid(cur);
        assert(crate::api_spec::p10a::all_recorded(c.paths)) by {
            reveal(parts::wf_hist);
            reveal(crate::api_spec::p10a::all_recorded);
        }
        let (e, rc) = (c.peer_cids.entries(), c.peer_cids.received_cids());
        assert forall|i: int| 0 <= i < e.len() && crate::api_spec::cid_hist::cid_once(rc, (#[trigger] e[i]).1@) implies exists|r: PathId| #[trigger] c.paths.has(r)
            && c.paths.path(r).dcid == Some(e[i].1@) by {
            if e[i].1@ == cur {
                let r = choose|q: PathId| #[trigger] s2.paths.has(q) && s2.paths.path(q).dcid == Some(cur);
                assert(c.paths.has(r) && c.paths.path(r).dcid == Some(e[i].1@));
            } else {
                let r = choose|r: PathId| #[trigger] s2.paths.has(r) && s2.paths.path(r).dcid == Some(e[i].1@);
                assert(c.paths.has(r) && c.paths.path(r).dcid == Some(e[i].1@));
            }
        }
    }

    /// `rewrite_active`'s last case: no DCID and no home are left, so the connection closes silently. No ID changes paths: `a` keeps
    /// the retired one, with which nothing more is sent, and the current one stays with the path that has it
    /// (docs/rca/2027-01-01-a-close-gave-an-id-nothing-went-under.md).
    #[verifier::spinoff_prover]
    fn strand_active(&mut self, a: PathId, cur: &[u8])
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
            a == old(self).paths.active_spec(),
            !old(self).not_stale(a),
            old(self).stranded_open(),
            peer_has_cid(old(self).peer_cids.entries(), cur@),
            forall|i: int| 0 <= i < old(self).peer_cids.entries().len() && (#[trigger] old(self).peer_cids.entries()[i]).0 == old(self).peer_cids.current_spec()
                ==> old(self).peer_cids.entries()[i].1@ == cur@,
            exists|q: PathId| #[trigger] old(self).paths.has(q) && old(self).paths.path(q).dcid == Some(cur@),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            // C8: a close here is silent (`close_silently`), so it sends no code.
            final(self).phase_spec() is Closed,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            final(self).peer_cids == old(self).peer_cids,
            Connection::crx_kept(*old(self), *final(self)),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths == old(self).paths,
            final(self).stranded_open(),
            !old(self).closed_spec() ==> final(self).stranded(),
            old(self).closed_spec() ==> final(self).lc == old(self).lc,
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
        }
        let ghost s2 = *self;
        self.lc.close_silently();
        let ghost cs = *self;
        self.bury_streams();
        proof {
            Connection::lemma_streams_conn(cs, *self);
            if !s2.closed_spec() {
                Connection::lemma_strand_held(s2, *self, cur@);
            }
        }
    }

    /// The connection moves to `v`, a path with a connection ID.
    #[verifier::spinoff_prover]
    fn go_home(&mut self, v: PathId)
        requires
            old(self).wf_rest(),
            old(self).paths.has(v),
            old(self).paths.path(v).dcid is Some,
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            old(self).dcids_weak() ==> final(self).dcids_weak(),
            old(self).unused_unheld() ==> final(self).unused_unheld(),
            forall|q: PathId| #[trigger] final(self).paths.path(q) == old(self).paths.path(q),
            forall|q: PathId| #[trigger] final(self).paths.has(q) == old(self).paths.has(q),
            final(self).paths.hist_spec() == old(self).paths.hist_spec(),
            final(self).peer_cids == old(self).peer_cids,
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == v,
            old(self).not_stale(v) ==> final(self).not_stale(v),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).lc == old(self).lc,
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
        }
        let ghost s1 = *self;
        self.paths.set_active(v);
        proof {
            self.lemma_active_set_rest(s1, v);
            self.lemma_active_pairs(s1);
            crate::api_spec::path_heard::lemma_tr_table(s1.paths, self.paths);
        }
    }

    /// The active path may take `current()`'s CID when every other path that holds it has the active path's peer CID (§9.5).
    proof fn lemma_cur_may(&self, a: PathId, cur: Seq<u8>)
        requires
            self.wf_rest(),
            self.paths.has(a),
            self.paths.path(a).dcid != Some(cur),
            peer_has_cid(self.peer_cids.entries(), cur),
            forall|i: int|
                0 <= i < self.peer_cids.entries().len() && !(#[trigger] self.peer_cids.entries()[i]).3
                    ==> self.peer_cids.entries()[i].1@ != cur,
            forall|q: PathId|
                #[trigger] self.paths.has(q) && q != a && self.paths.path(q).dcid == Some(cur)
                    ==> self.paths.path(q).peer_used is Some && self.paths.path(q).peer_used == self.paths.path(a).peer_used,
        ensures
            self.may_take(a, cur),
    {
        if super::hist::cid_in_use(self.paths, cur) {
            let r = choose|r: PathId| #[trigger] self.paths.has(r) && self.paths.path(r).dcid == Some(cur);
            assert(r != a);
            self.lemma_may_share(a, r, cur);
        } else {
            self.lemma_rest_but(Some(cur));
            self.lemma_may_first(a, cur);
        }
    }

    /// `rewrite_active`'s first way: the active path takes `current()` (split for the rlimit).
    #[verifier::spinoff_prover]
    fn take_current(&mut self, a: PathId, cur: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= m_cid(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(a),
            a == old(self).paths.active_spec(),
            old(self).may_drop(a),
            old(self).paths.path(a).dcid != Some(cur@),
            forall|p: PathId|
                #[trigger] old(self).paths.has(p) && p != a && old(self).paths.path(p).dcid == Some(cur@)
                    ==> old(self).paths.path(p).peer_used is Some && old(self).paths.path(p).peer_used == old(self).paths.path(a).peer_used,
            cur@.len() <= MAX_CID_LEN,
            peer_has_cid(old(self).peer_cids.entries(), cur@),
            forall|i: int|
                0 <= i < old(self).peer_cids.entries().len() && !(#[trigger] old(self).peer_cids.entries()[i]).3
                    ==> old(self).peer_cids.entries()[i].1@ != cur@,
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + m_cid(),
            old(bud).n() - final(bud).n() <= m_cid(),
            final(self).lc == old(self).lc,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == a,
            final(self).not_stale(a),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).peer_cids == old(self).peer_cids,
            kept_lone(old(self).paths, final(self).paths, a),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof { Budget::ask(bud, m_cid()); }
        let ghost s1 = *self;
        self.unlone(cur);
        let ghost s2 = *self;
        proof {
            assert(lone_off(s1.paths.path(a), self.paths.path(a)));
            assert forall|p: PathId| #[trigger] self.paths.has(p) && p != a && self.paths.path(p).dcid == Some(cur@) implies self.paths.path(p).peer_used is Some
                && self.paths.path(p).peer_used == self.paths.path(a).peer_used by {
                assert(s1.paths.has(p));
                assert(lone_off(s1.paths.path(p), self.paths.path(p)));
            }
            self.lemma_cur_may(a, cur@);
        }
        proof { self.lemma_rest_but(Some(cur@)); }
        self.hold_dcid(a, Some(cur));
        proof {
            Connection::lemma_rx_quiet_trans(s1, s2, *self);
            assert forall|p: PathId| p != a implies lone_off(s1.paths.path(p), #[trigger] self.paths.path(p)) by {
                assert(lone_off(s1.paths.path(p), s2.paths.path(p)));
            }
            assert(peer_has_cid(self.peer_cids.entries(), cur@));
        }
    }

    /// The active path holds a retired CID: it takes `current()`, unless another path holds that
    /// under another peer CID; then it takes an unused CID. With none left, neither §5.1.2 nor §9.5
    /// can be met by sending on it (only the peer's exact-repeat NEW_CONNECTION_ID with a raised Retire
    /// Prior To reaches this): the connection moves to another path it may send on (`other_home`), and
    /// where there is none it leaves `a` as it is: a frame of the packet still to come may give an ID, so
    /// `rewrite_ids` marks it and the packet's end decides (`settle_stranding`). Returns the active path.
    #[verifier::spinoff_prover]
    pub(super) fn rewrite_active(&mut self, a: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: PathId)
        requires
            old(bud).n() >= c_rw_active(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            a == old(self).paths.active_spec(),
            !old(self).not_stale(a),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 4 * m_cid(),
            old(bud).n() - final(bud).n() <= c_rw_active(),
            // C8: a close here is silent (`close_silently`), so it sends no code.
            final(self).phase_spec() is Closing ==> final(self).lc == old(self).lc,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == r,
            !final(self).not_stale(r) ==> r == a && final(self).stranded_open(),
            final(self).paths.ids() == old(self).paths.ids(),
            // It moves only to a path it may send on, and never closes.
            r != a ==> final(self).not_stale(r) && usable(old(self).paths.path(r)) && final(self).is_home(r),
            final(self).lc == old(self).lc,
            (exists|i: int|
                0 <= i < old(self).peer_cids.entries().len() && !(
                #[trigger] old(self).peer_cids.entries()[i]).3) ==> kept_lone(
                old(self).paths,
                final(self).paths,
                a,
            ),
            !kept_lone(old(self).paths, final(self).paths, a) ==> final(self).phase_spec() is Closed || r != a || old(self).stranded_open(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        // `fresh_dcid`'s `peer_used_kept` is never read here; unopened, its quantifier stays out.
        hide(Connection::peer_used_kept);
        hide(kept_lone);
        hide(crate::path::stays_home);  // each branch's callee states it whole (rlimit)
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            self.peer_cids.lemma_wf();
        }
        let cur = self.peer_cids.current(Tracked(bud));
        proof { self.peer_cids.lemma_current_only(cur@); }
        let cur = byteq::room::copy_in(cur, Tracked(byteq::budget::Budget::room(bud, m_cid())));
        let taken = self.cur_taken(a, cur.as_slice(), Tracked(bud));
        if taken && self.fresh_dcid(a, Tracked(bud)) {
            proof { crate::path::lemma_kept_lone(old(self).paths, self.paths, a); }
            return a;
        }
        // Nothing moved yet.
        proof { assert(self.paths == old(self).paths); assert(self.peer_cids == old(self).peer_cids); }
        let ghost s0 = *self;
        proof {
            lemma_current_used(self.peer_cids.entries(), self.peer_cids.largest_rpt_spec(), self.peer_cids.current_spec(), cur@);
        }
        if !taken {
            self.take_current(a, cur.as_slice(), Tracked(bud));
            return a;
        }
        let r = self.leave_active(a, cur.as_slice(), Tracked(bud));
        proof {
            if s0.stranded_open() {
                assert(old(self).stranded_open()) by { reveal(Connection::stranded_open); }
            }
        }
        r
    }

    /// `rewrite_active` with no ID left for `a`, which keeps none of the peer's it may send with: home, or closed silently (apart for
    /// the rlimit).
    #[verifier::spinoff_prover]
    fn leave_active(&mut self, a: PathId, cur: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: PathId)
        requires
            old(bud).n() >= 4 * c_home() + 4 * c_path_walk() + 3 * crate::cid::c_pc_walk(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            a == old(self).paths.active_spec(),
            !old(self).not_stale(a),
            cur@.len() <= MAX_CID_LEN,
            peer_has_cid(old(self).peer_cids.entries(), cur@),
            forall|i: int| 0 <= i < old(self).peer_cids.entries().len() ==> (#[trigger] old(self).peer_cids.entries()[i]).3,
            old(self).two_paths(),
            forall|i: int| 0 <= i < old(self).peer_cids.entries().len() && (#[trigger] old(self).peer_cids.entries()[i]).0 == old(self).peer_cids.current_spec()
                ==> old(self).peer_cids.entries()[i].1@ == cur@,
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= 4 * c_home() + 4 * c_path_walk() + 3 * crate::cid::c_pc_walk(),
            // C8: a close here is silent (`close_silently`), so it sends no code.
            final(self).phase_spec() is Closing ==> final(self).lc == old(self).lc,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == r,
            !final(self).not_stale(r) ==> r == a && final(self).stranded_open(),
            final(self).paths.ids() == old(self).paths.ids(),
            // It moves only to a path it may send on, and never closes.
            r != a ==> final(self).not_stale(r) && usable(old(self).paths.path(r)) && final(self).is_home(r),
            final(self).lc == old(self).lc,
            (exists|i: int|
                0 <= i < old(self).peer_cids.entries().len() && !(
                #[trigger] old(self).peer_cids.entries()[i]).3) ==> kept_lone(
                old(self).paths,
                final(self).paths,
                a,
            ),
            !kept_lone(old(self).paths, final(self).paths, a) ==> final(self).phase_spec() is Closed || r != a || old(self).stranded_open(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        hide(kept_lone);
        proof { reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            self.peer_cids.lemma_wf();
        }
        if let Some(v) = self.other_home(a, Tracked(bud)) {
            self.go_home(v);
            return v;
        }
        proof {
            assert(self.stranded_open()) by {
                reveal(Connection::stranded_open);
                assert forall|r: PathId| #[trigger] self.paths.has(r) && r != self.paths.active_spec() implies !self.is_home(r) by {}
            }
        }
        // RFC 9000 §9.5: the ID of a path that the peer's reuse of ours joins to `a` is `a`'s to send with too.
        if !self.is_closed() {
            if let Some(q) = self.rebound_holder(a, Tracked(bud)) {
                if !self.is_stale(q, Tracked(bud)) {
                    self.take_rebound(a, q, Tracked(bud));
                    return a;
                }
            }
        }
        self.give_up(a, cur, Tracked(bud))
    }

    /// The IDs of ours that some path was heard with that holds a DCID it may still send with, a bit each (`SpecPath::heard`).
    #[verifier::spinoff_prover]
    fn live_heard(&self, Tracked(bud): Tracked<&mut Budget>) -> (m: u32)
        requires
            old(bud).n() >= c_home(),
            self.paths.wf(),
            self.peer_cids.wf(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_home(),
            forall|q: PathId| #[trigger] self.paths.has(q) && self.paths.path(q).dcid is Some && self.not_stale(q) ==> self.paths.path(q).heard & m
                == self.paths.path(q).heard,
            // .. and no bit but of those.
            forall|x: u32| #[trigger] (x & m) != 0 ==> exists|q: PathId|
                #[trigger] self.paths.has(q) && self.paths.path(q).dcid is Some && self.not_stale(q) && x & self.paths.path(q).heard != 0,
    {
        proof { self.paths.lemma_wf(); }
        let n = self.paths.len();
        let mut i: usize = 0;
        let mut m: u32 = 0;
        proof {
            assert forall|x: u32| #[trigger] (x & m) == 0 by {
                assert(x & 0u32 == 0) by (bit_vector);
            }
        }
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.paths.wf(),
                self.peer_cids.wf(),
                n == self.paths.ids().len(),
                i <= n,
                forall|k: int|
                    #![trigger self.paths.ids()[k]]
                    0 <= k < i && self.paths.path(self.paths.ids()[k]).dcid is Some && self.not_stale(self.paths.ids()[k])
                        ==> self.paths.path(self.paths.ids()[k]).heard & m == self.paths.path(self.paths.ids()[k]).heard,
                forall|x: u32| #[trigger] (x & m) != 0 ==> exists|q: PathId|
                    #[trigger] self.paths.has(q) && self.paths.path(q).dcid is Some && self.not_stale(q) && x & self.paths.path(q).heard != 0,
                n <= c_path_walk(),
                old(bud).n() >= c_home(),
                old(bud).n() - bud.n() <= i * (1 + crate::cid::c_pc_walk()),
            decreases n - i,
        {
            proof { lemma_walk_step(i as nat, c_path_walk(), 1 + crate::cid::c_pc_walk()); }
            tick(Tracked(bud), 1);
            let q = self.path_at(i);
            if self.paths.dcid(q).is_some() && !self.is_stale(q, Tracked(bud)) {
                let h = self.paths.heard_of(q);
                proof {
                    assert forall|x: u32| #[trigger] (x & m) == x implies x & (m | h) == x by {
                        assert(x & (m | h) == x) by (bit_vector)
                            requires
                                x & m == x,
                        ;
                    }
                    assert(h & (m | h) == h) by (bit_vector);
                    assert forall|x: u32| #[trigger] (x & (m | h)) != 0 implies exists|r: PathId|
                        #[trigger] self.paths.has(r) && self.paths.path(r).dcid is Some && self.not_stale(r) && x & self.paths.path(r).heard != 0 by {
                        assert(x & m != 0 || x & h != 0) by (bit_vector)
                            requires
                                x & (m | h) != 0,
                        ;
                        if x & m == 0 {
                            assert(self.paths.has(q));
                        }
                    }
                }
                m = m | h;
            }
            i += 1;
        }
        proof {
            lemma_walk_end(i as nat, c_path_walk(), 1 + crate::cid::c_pc_walk());
            assert forall|q: PathId| #[trigger] self.paths.has(q) && self.paths.path(q).dcid is Some && self.not_stale(q) implies self.paths.path(q).heard & m
                == self.paths.path(q).heard by {
                let k = choose|k: int| 0 <= k < self.paths.ids().len() && self.paths.ids()[k] == q;
                assert(self.paths.ids()[k] == q);
            }
        }
        m
    }

    /// The path the connection could move to if it were given a DCID: the active `a`, else another validated one, that heard an ID of ours in `m`.
    #[verifier::spinoff_prover]
    fn linked_one(&self, a: PathId, m: u32, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<PathId>)
        requires
            old(bud).n() >= c_path_walk(),
            self.paths.wf(),
            self.paths.has(a),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_path_walk(),
            r matches Some(v) ==> self.paths.has(v) && (v == a || usable(self.paths.path(v))) && self.paths.path(v).heard & m != 0,
            r is None ==> self.paths.path(a).heard & m == 0 && forall|v: PathId| #[trigger] self.paths.has(v) && usable(self.paths.path(v))
                ==> self.paths.path(v).heard & m == 0,
    {
        proof { self.paths.lemma_wf(); }
        if self.paths.heard_of(a) & m != 0 {
            return Some(a);
        }
        let n = self.paths.len();
        let mut i: usize = 0;
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.paths.wf(),
                n == self.paths.ids().len(),
                i <= n,
                forall|k: int|
                    #![trigger self.paths.ids()[k]]
                    0 <= k < i && usable(self.paths.path(self.paths.ids()[k])) ==> self.paths.path(self.paths.ids()[k]).heard & m == 0,
                n <= c_path_walk(),
                old(bud).n() >= c_path_walk(),
                old(bud).n() - bud.n() == i,
            decreases n - i,
        {
            tick(Tracked(bud), 1);
            let v = self.path_at(i);
            if matches!(self.paths.state(v), PathState::Validated) && !self.paths.mtu_failed(v) && self.paths.heard_of(v) & m != 0 {
                return Some(v);
            }
            i += 1;
        }
        proof {
            assert forall|v: PathId| #[trigger] self.paths.has(v) && usable(self.paths.path(v)) implies self.paths.path(v).heard & m == 0 by {
                let k = choose|k: int| 0 <= k < self.paths.ids().len() && self.paths.ids()[k] == v;
                assert(self.paths.ids()[k] == v);
            }
        }
        None
    }

    /// A path other than `v` that holds a DCID it may still send with and was heard with an ID of ours that `v` was heard with.
    #[verifier::spinoff_prover]
    fn linked_holder(&self, v: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<PathId>)
        requires
            old(bud).n() >= c_home(),
            self.paths.wf(),
            self.peer_cids.wf(),
            self.paths.has(v),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_home(),
            r matches Some(q) ==> q != v && self.paths.has(q) && self.paths.path(q).dcid is Some && self.not_stale(q)
                && crate::api_spec::cid_hist::cid_rebound(self.paths, q, v),
            r is None ==> forall|q: PathId|
                #[trigger] self.paths.has(q) && q != v && self.paths.path(q).dcid is Some && self.not_stale(q) ==> self.paths.path(v).heard
                    & self.paths.path(q).heard == 0,
    {
        proof { self.paths.lemma_wf(); }
        let n = self.paths.len();
        let mut i: usize = 0;
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.paths.wf(),
                self.peer_cids.wf(),
                self.paths.has(v),
                n == self.paths.ids().len(),
                i <= n,
                forall|k: int|
                    #![trigger self.paths.ids()[k]]
                    0 <= k < i && self.paths.ids()[k] != v && self.paths.path(self.paths.ids()[k]).dcid is Some && self.not_stale(self.paths.ids()[k])
                        ==> self.paths.path(v).heard & self.paths.path(self.paths.ids()[k]).heard == 0,
                n <= c_path_walk(),
                old(bud).n() >= c_home(),
                old(bud).n() - bud.n() <= i * (1 + crate::cid::c_pc_walk()),
            decreases n - i,
        {
            proof { lemma_walk_step(i as nat, c_path_walk(), 1 + crate::cid::c_pc_walk()); }
            tick(Tracked(bud), 1);
            let q = self.path_at(i);
            if q != v && self.paths.dcid(q).is_some() && self.paths.heard_both(v, q) && !self.is_stale(q, Tracked(bud)) {
                proof {
                    let (x, y) = (self.paths.path(q).heard, self.paths.path(v).heard);
                    assert(x & y == y & x) by (bit_vector);
                    self.paths.lemma_heard_rebound(q, v);
                }
                return Some(q);
            }
            i += 1;
        }
        proof {
            lemma_walk_end(i as nat, c_path_walk(), 1 + crate::cid::c_pc_walk());
            assert forall|q: PathId| #[trigger] self.paths.has(q) && q != v && self.paths.path(q).dcid is Some && self.not_stale(q) implies self.paths.path(v).heard
                & self.paths.path(q).heard == 0 by {
                let k = choose|k: int| 0 <= k < self.paths.ids().len() && self.paths.ids()[k] == q;
                assert(self.paths.ids()[k] == q);
            }
        }
        None
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10
    //# An endpoint MAY discard connection state if it does not have a
    //# validated path on which it can send packets; see Section 8.2.
    /// Before the connection closes with no DCID left: the active path `a`, else another validated one, takes the DCID of a path that the
    /// peer's reuse of ours joins to it (RFC 9000 §9.5), and the connection goes on there. None only if no such pair is.
    #[verifier::spinoff_prover]
    fn join_home(&mut self, a: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<PathId>)
        requires
            old(bud).n() >= 3 * c_home() + c_path_walk() + 2 * crate::cid::c_pc_walk(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            !old(self).closed_spec(),
            a == old(self).paths.active_spec(),
            !old(self).not_stale(a),
            old(self).stranded_open(),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= 3 * c_home() + c_path_walk() + 2 * crate::cid::c_pc_walk(),
            r is None ==> *final(self) == *old(self) && final(bud).asked() <= old(bud).asked(),
            // With no pair left: no validated path, nor the active one, heard an ID of ours that a DCID still good was heard with.
            r is None ==> forall|v: PathId, q: PathId|
                #[trigger] old(self).paths.has(v) && #[trigger] old(self).paths.has(q) && q != v && (v == a || usable(old(self).paths.path(v)))
                    && old(self).paths.path(q).dcid is Some && old(self).not_stale(q) ==> old(self).paths.path(v).heard & old(self).paths.path(q).heard == 0,
            final(self).lc == old(self).lc,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.ids() == old(self).paths.ids(),
            r matches Some(v) ==> final(self).paths.active_spec() == v && final(self).not_stale(v) && final(self).paths.path(v).dcid is Some && (v != a
                ==> usable(old(self).paths.path(v)) && usable(final(self).paths.path(v))),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            self.peer_cids.lemma_wf();
        }
        let ghost s0 = *self;
        let m = self.live_heard(Tracked(bud));
        let v = match self.linked_one(a, m, Tracked(bud)) {
            Some(v) => v,
            None => {
                proof {
                    assert forall|v: PathId, q: PathId|
                        #[trigger] s0.paths.has(v) && #[trigger] s0.paths.has(q) && q != v && (v == a || usable(s0.paths.path(v))) && s0.paths.path(q).dcid is Some
                            && s0.not_stale(q) implies s0.paths.path(v).heard & s0.paths.path(q).heard == 0 by {
                        let (h, g) = (s0.paths.path(v).heard, s0.paths.path(q).heard);
                        assert(g & m == g);
                        assert(h & g == 0) by (bit_vector)
                            requires
                                h & m == 0,
                                g & m == g,
                        ;
                    }
                }
                return None;
            },
        };
        let q = match self.linked_holder(v, Tracked(bud)) {
            Some(q) => q,
            // `m` is the union over the holders, so one of them was heard with what `v` was: not reached.
            None => {
                proof {
                    let h = s0.paths.path(v).heard;
                    assert(h & m != 0);
                    let q = choose|q: PathId| #[trigger] s0.paths.has(q) && s0.paths.path(q).dcid is Some && s0.not_stale(q) && h & s0.paths.path(q).heard != 0;
                    assert(q != v);
                }
                assert(false);
                return None;
            },
        };
        self.take_rebound(v, q, Tracked(bud));
        proof {
            assert(s0.not_stale(q));
        }
        if v != a {
            let ghost s1 = *self;
            self.go_home(v);
            proof { Connection::lemma_rx_quiet_any_trans(s0, s1, *self); }
        }
        Some(v)
    }

    /// `rewrite_active` with no DCID of its own and no home left: the active path `a` takes `cur` back from a path that nothing was sent to under
    /// it, else `a` is left as it is (split for the rlimit).
    #[verifier::spinoff_prover]
    fn give_up(&mut self, a: PathId, cur: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: PathId)
        requires
            old(bud).n() >= 3 * c_home() + 3 * c_path_walk() + 2 * crate::cid::c_pc_walk(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            a == old(self).paths.active_spec(),
            !old(self).not_stale(a),
            old(self).stranded_open(),
            cur@.len() <= MAX_CID_LEN,
            peer_has_cid(old(self).peer_cids.entries(), cur@),
            forall|i: int|
                0 <= i < old(self).peer_cids.entries().len() && !(#[trigger] old(self).peer_cids.entries()[i]).3
                    ==> old(self).peer_cids.entries()[i].1@ != cur@,
            forall|i: int| 0 <= i < old(self).peer_cids.entries().len() && (#[trigger] old(self).peer_cids.entries()[i]).0 == old(self).peer_cids.current_spec()
                ==> old(self).peer_cids.entries()[i].1@ == cur@,
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= 3 * c_home() + 3 * c_path_walk() + 2 * crate::cid::c_pc_walk(),
            final(self).lc == old(self).lc,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == r,
            !final(self).not_stale(r) ==> r == a && final(self).stranded_open(),
            // It moves only to a path it may send on (given the DCID it shares with a linked one).
            r != a ==> final(self).not_stale(r) && usable(old(self).paths.path(r)) && final(self).is_home(r),
            final(self).paths.ids() == old(self).paths.ids(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
        }
        // An ID held by paths that nothing was sent to under it is not given up for (RFC 9000 §9.5 binds it to no address).
        if let Some(q) = self.lone_holder(a, cur, Tracked(bud)) {
            // The handshake's path keeps the client's first ID in its history.
            proof {
                self.paths.lemma_wf();
                assert(self.paths.has(self.hs_path)) by { reveal(parts::wf_parts); }
            }
            let kept_first = opt_eq(self.paths.dcid(self.hs_path), Some(cur)) && crate::cid::eq_bytes(cur, self.ids.client_scid());
            if !self.is_closed() && cur.len() > 0 && !kept_first {
                self.take_held_back(a, cur, Ghost(q), Tracked(bud));
                return a;
            }
        }
        // RFC 9000 §9.5: a path the peer's reuse joins to a DCID may send with it.
        if !self.is_closed() {
            proof { assert(self.stranded_open()); }
            if let Some(v) = self.join_home(a, Tracked(bud)) {
                return v;
            }
        }
        a
    }

    /// A path other than the active `a`: if it holds a retired CID it takes `a`'s when the peer
    /// used one CID on both, else an unused CID, else none.
    #[verifier::spinoff_prover]
    pub(super) fn rewrite_path(&mut self, q: PathId, a: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_rw_path(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            a == old(self).paths.active_spec(),
            old(self).not_stale(a) || old(self).closed_spec(),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= c_rw_path(),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            kept_lone(old(self).paths, final(self).paths, q),
            final(self).not_stale(q) || final(self).closed_spec() && q == a,
            crate::api_spec::p10a::all_used(old(self).peer_cids.entries()) ==> final(self).peer_cids == old(self).peer_cids,
            old(self).phase_spec() is Closed && old(self).stranded() ==> final(self).stranded(),
            forall|x: Seq<u8>| #[trigger]
                peer_has_cid(final(self).peer_cids.entries(), x) == peer_has_cid(
                    old(self).peer_cids.entries(),
                    x,
                ),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s_in = *self;
        if !self.is_stale(q, Tracked(bud)) {
            return;
        }
        proof {
            self.paths.lemma_wf();
        }
        // Closed, the active path may keep a retired ID (`strand_active`).
        if q == a {
            proof { crate::path::lemma_kept_lone(s_in.paths, self.paths, q); }
            return;
        }
        if self.is_closed() {
            // Nothing is sent any more: the retired CID just goes.
            let ghost s0 = *self;
            proof { Budget::ask(bud, 0); }
            self.hold_dcid(q, None);
            proof {
                if s0.stranded() {
                    assert forall|r: PathId| #[trigger] self.paths.has(r) && r != self.paths.active_spec() implies !self.is_home(r) by {
                        assert(s0.paths.has(r));
                        assert(!s0.is_home(r));
                    }
                    if self.phase_spec() is Closed {
                        crate::api_spec::p10a::lemma_records_kept(s0.paths, self.paths);
                    }
                }
            }
        } else if self.paths.peer_used(q).is_some() && opt_eq(self.paths.peer_used(q), self.paths.peer_used(a)) {
            proof { Budget::ask(bud, 2 * m_cid()); }
            self.share_dcid(q, a);
        } else if !self.fresh_dcid(q, Tracked(bud)) {
            proof { Budget::ask(bud, 0); }
            self.hold_dcid(q, None);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
    //# more than one destination address.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
    //# To protect the connection from failing due to such a spurious
    //# migration, an endpoint MUST revert to using the last validated peer
    //# address when validation of a new peer address fails.
    /// While the connection is on a path that is not usable and the peer has retired the ID of every usable one, the last validated takes
    /// the peer's current ID or an unused one before any other path does, so there is one to go back to (docs/rca/2026-12-28-validated-path-robbed.md).
    #[verifier::spinoff_prover]
    fn home_first(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_home_first(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 4 * m_cid(),
            old(bud).n() - final(bud).n() <= c_home_first(),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            lone_off(old(self).paths.path(old(self).paths.active_spec()), final(self).paths.path(old(self).paths.active_spec())),
            final(self).not_stale(old(self).paths.active_spec()) == old(self).not_stale(old(self).paths.active_spec()),
            final(self).home_left() || crate::api_spec::p10a::all_used(final(self).peer_cids.entries()),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof {
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
            self.paths.lemma_fallback();
            self.lemma_grew_same(*self);
            crate::api_spec::path_heard::lemma_tr_refl(self.paths);
        }
        let a = self.paths.active();
        if self.rank(a) > 0 {
            proof { crate::api_spec::home_ids::lemma_proven(self.paths.path(a)); }
            return;
        }
        if self.other_home(a, Tracked(bud)).is_some() {
            return;
        }
        if let Some(v) = self.paths.last_validated() {
            let ghost s0 = *self;
            proof {
                assert(self.paths.hist_spec().contains(v));
                assert(self.paths.has(v) && v != a && !self.is_home(v));
            }
            proof { self.peer_cids.lemma_wf(); }
            let cur = self.peer_cids.current(Tracked(bud));
            let cur = byteq::room::copy_in(cur, Tracked(byteq::budget::Budget::room(bud, m_cid())));
            if !self.cur_taken(v, cur.as_slice(), Tracked(bud)) {
                proof {
                    self.peer_cids.lemma_wf();
                    lemma_current_used(self.peer_cids.entries(), self.peer_cids.largest_rpt_spec(), self.peer_cids.current_spec(), cur@);
                    Budget::ask(bud, m_cid());
                }
                self.use_current(v, cur.as_slice());
                proof { assert(self.is_home(v)); }
            } else if self.fresh_dcid(v, Tracked(bud)) {
                proof { assert(self.is_home(v)); }
            }
        }
    }

    /// The connection is on a usable path, or has one with a good connection ID to go back to, or has none at all.
    pub(super) open(super) spec fn home_left(&self) -> bool {
        &&& (exists|q: PathId| #[trigger] self.paths.has(q) && usable(self.paths.path(q))) ==> usable(self.paths.path(self.paths.active_spec()))
            || exists|q: PathId| #[trigger] self.paths.has(q) && self.is_home(q)
    }

    /// `rewrite_stale`'s beginning (split for the rlimit): a path to go back to, then the active path. Returns the active path.
    #[verifier::spinoff_prover]
    fn rewrite_first(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (r: PathId)
        requires
            old(bud).n() >= c_home_first() + crate::cid::c_pc_walk() + c_rw_active(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 8 * m_cid(),
            old(bud).n() - final(bud).n() <= c_home_first() + crate::cid::c_pc_walk() + c_rw_active(),
            final(self).phase_spec() is Closing ==> final(self).lc == old(self).lc,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == r,
            !final(self).not_stale(r) ==> final(self).stranded_open(),
            old(self).not_stale(old(self).paths.active_spec()) ==> final(self).not_stale(r),
            final(self).paths.ids() == old(self).paths.ids(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        self.home_first(Tracked(bud));
        let ghost h1 = *self;
        proof {
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
        }
        let a = self.paths.active();
        if !self.is_stale(a, Tracked(bud)) {
            return a;
        }
        let b = self.rewrite_active(a, Tracked(bud));
        proof {
            Connection::lemma_rx_quiet_any_trans(*old(self), h1, *self);
        }
        b
    }

    /// After `on_new_cid`: every path holding a retired CID (§5.1.2 "MUST stop using") gets another,
    /// the active path first, but for one to go back to if it is not usable (`home_first`). Runs after every `Ok`: a used non-current CID can be retired while
    /// `current()` stays put.
    pub(super) fn rewrite_stale(&mut self, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>) -> (marked: bool)
        requires
            old(bud).n() >= c_rw_stale(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 8 * m_cid() + 640,
            old(bud).n() - final(bud).n() <= c_rw_stale(),
            // It never closes: with no ID left to send with it marks, and the packet's end decides (`settle_stranding`).
            final(self).lc == old(self).lc,
            // §17.4: the drawn bit is kept; a new CID changes the bit sent with it alone (`spin_for`).
            final(self).spin == old(self).spin,
            Connection::n9_kept(Connection { spin: final(self).spin, ..*old(self) }, *final(self)),
            Connection::n9_from(*old(self), *final(self), rand@),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_marked(*old(self)),
            marked == final(self).pend@.stranding,
            old(self).not_stale(old(self).paths.active_spec()) ==> !marked,
            marked ==> !final(self).not_stale(final(self).paths.active_spec())
                && crate::api_spec::p10a::all_used(final(self).peer_cids.entries()) && final(self).two_paths(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        self.rewrite_ids(Tracked(bud))
    }

    /// `rewrite_stale`'s two steps (split from it for the rlimit): the active path first, then the others.
    #[verifier::spinoff_prover]
    fn rewrite_ids(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (marked: bool)
        requires
            old(bud).n() >= c_rw_stale(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 8 * m_cid() + 640,
            old(bud).n() - final(bud).n() <= c_rw_stale(),
            final(self).lc == old(self).lc,
            final(self).spin == old(self).spin,
            Connection::n9_kept(*old(self), *final(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_marked(*old(self)),
            marked == final(self).pend@.stranding,
            old(self).not_stale(old(self).paths.active_spec()) ==> !marked,
            marked ==> !final(self).not_stale(final(self).paths.active_spec())
                && crate::api_spec::p10a::all_used(final(self).peer_cids.entries()) && final(self).two_paths(),
            Connection::streams_cut(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        hide(Connection::rx_quiet);
        hide(Connection::rx_quiet_any);
        proof {
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
        }
        let a = self.rewrite_first(Tracked(bud));
        proof {
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
        }
        let ghost s1 = *self;
        // Stale still: there was no ID for `a` and nowhere to go (`rewrite_first`).
        let marked = self.is_stale(a, Tracked(bud));
        self.set_stranding(marked);
        let ghost s2 = *self;
        if marked {
            self.drop_walk(a, Tracked(bud));
            proof {
                self.lemma_wf_of_marked();
                assert(self.paths.wf() && s1.paths.wf()) by { reveal(parts::wf_parts); }
                assert(s1.stranded_open());
                let (p, q) = choose|p: PathId, q: PathId| #[trigger] s1.paths.has(p) && #[trigger] s1.paths.has(q) && p != q;
                self.paths.lemma_wf();
                s1.paths.lemma_wf();
                assert(self.paths.has(p) && self.paths.has(q));
            }
        } else {
            self.rewrite_walk(a, Tracked(bud));
            proof {
                self.lemma_all_fresh(self.paths.ids());
            }
        }
        proof {
            Connection::lemma_marked_kept(*old(self), s1, s2, *self);
            Connection::lemma_rx_quiet_then(*old(self), s2, *self);
        }
        marked
    }

    /// At a packet's end, with the active path's ID retired by a frame of it and none given since: another path to go back to, else the
    /// connection closes silently (RFC 9000 §10). A close that a later frame of the packet asked for is then not sent either: there is
    /// no ID to send it with (§5.1.2).
    #[verifier::spinoff_prover]
    pub(super) fn settle_stranding(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_owed(),
            old(self).wf(),
            old(self).two_paths(),
            !old(self).not_stale(old(self).paths.active_spec()),
            !(old(self).phase_spec() is Closed),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(self).hs_path == old(self).hs_path,
            final(self).chal_used == old(self).chal_used,
            final(self).local_tp == old(self).local_tp,
            final(bud).asked() <= old(bud).asked() + 2 * m_cid() + 640,
            old(bud).n() - final(bud).n() <= c_owed(),
            final(self).lc == old(self).lc || final(self).phase_spec() is Closed && final(self).close_spec() is None && final(self).stranded(),
            crate::api_spec::p10a::all_used(old(self).peer_cids.entries()) ==> final(self).peer_cids == old(self).peer_cids,
            final(self).spin == old(self).spin,
            Connection::n9_kept(*old(self), *final(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_marked(*old(self)),
            !final(self).pend@.stranding,
            Connection::streams_settled(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        hide(Connection::stranded);
        proof {
            // Fresh, home, closed or not, and the walk after: within `c_owed`.
            assert(2 * crate::cid::c_pc_walk() + c_home() + c_path_walk() + c_path_walk() + c_path_walk() * (1 + c_rw_path()) <= c_owed()) by (compute);
            self.lemma_weak_of_wf();
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
            self.peer_cids.lemma_wf();
        }
        self.set_stranding(false);
        let ghost s1 = *self;
        self.settle_active(Tracked(bud));
        let ghost s2 = *self;
        let b = self.paths.active();
        proof {
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
        }
        self.rewrite_walk(b, Tracked(bud));
        proof {
            crate::path::lemma_stays_trans(s1.paths, s2.paths, self.paths);
            self.lemma_all_fresh(self.paths.ids());
            Connection::lemma_rx_quiet_then(s1, s2, *self);
        }
    }

    /// `settle_stranding`'s move: an unused ID under the active path, another path, or the silent end (split for the rlimit).
    #[verifier::spinoff_prover]
    fn settle_active(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= 2 * crate::cid::c_pc_walk() + c_home() + c_path_walk() + c_path_walk(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).two_paths(),
            !old(self).not_stale(old(self).paths.active_spec()),
            !(old(self).phase_spec() is Closed),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(self).hs_path == old(self).hs_path,
            final(self).chal_used == old(self).chal_used,
            final(self).local_tp == old(self).local_tp,
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= 2 * crate::cid::c_pc_walk() + c_home() + c_path_walk() + c_path_walk(),
            final(self).lc == old(self).lc || final(self).phase_spec() is Closed && final(self).close_spec() is None && final(self).stranded(),
            crate::api_spec::p10a::all_used(old(self).peer_cids.entries()) ==> final(self).peer_cids == old(self).peer_cids,
            final(self).spin == old(self).spin,
            Connection::n9_kept(*old(self), *final(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).not_stale(final(self).paths.active_spec()) || final(self).closed_spec(),
            Connection::streams_settled(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        hide(Connection::stranded);
        proof {
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
        }
        let ghost s1 = *self;
        let a = self.paths.active();
        let got = self.fresh_dcid(a, Tracked(bud));
        let ghost f = *self;
        proof {
            Connection::lemma_rx_quiet_then(s1, s1, f);
        }
        if !got {
            self.settle_without(a, Tracked(bud));
            proof {
                Connection::lemma_rx_quiet_any_trans(s1, f, *self);
            }
        }
    }

    /// `settle_active` with no unused ID for `a`: the current one if no other path holds it, else home, else the close (apart for
    /// the rlimit).
    #[verifier::spinoff_prover]
    fn settle_without(&mut self, a: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= crate::cid::c_pc_walk() + c_home() + c_path_walk() + c_path_walk(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).two_paths(),
            a == old(self).paths.active_spec(),
            !old(self).not_stale(a),
            !(old(self).phase_spec() is Closed),
            crate::api_spec::p10a::all_used(old(self).peer_cids.entries()),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(self).hs_path == old(self).hs_path,
            final(self).chal_used == old(self).chal_used,
            final(self).local_tp == old(self).local_tp,
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk() + c_home() + c_path_walk() + c_path_walk(),
            final(self).lc == old(self).lc || final(self).phase_spec() is Closed && final(self).close_spec() is None && final(self).stranded(),
            final(self).peer_cids == old(self).peer_cids,
            final(self).spin == old(self).spin,
            Connection::n9_kept(*old(self), *final(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).not_stale(final(self).paths.active_spec()) || final(self).closed_spec(),
            Connection::streams_settled(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        hide(Connection::stranded);
        proof {
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
            self.peer_cids.lemma_wf();
        }
        let ghost s1 = *self;
        let cur = self.peer_cids.current(Tracked(bud));
        // The current one is the only entry of its sequence number.
        proof {
            let (e, now) = (self.peer_cids.entries(), self.peer_cids.current_spec());
            assert(crate::cid::peer_sorted(e));
            let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).0 == now && e[w].3 && cur@ == e[w].1@;
            assert forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == now implies e[i].1@ == cur@ by {
                if i < w {
                    assert(e[i].0 < e[w].0);
                } else if w < i {
                    assert(e[w].0 < e[i].0);
                }
            }
            self.peer_cids.lemma_current_only(cur@);
            lemma_current_used(e, self.peer_cids.largest_rpt_spec(), now, cur@);
        }
        let cur = byteq::room::copy_in(cur, Tracked(byteq::budget::Budget::room(bud, m_cid())));
        let taken = self.cur_taken(a, cur.as_slice(), Tracked(bud));
        if !taken {
            self.take_current(a, cur.as_slice(), Tracked(bud));
        } else if let Some(v) = self.other_home(a, Tracked(bud)) {
            self.go_home(v);
        } else {
            self.strand_here(a, cur.as_slice());
        }
    }

    #[verifier::spinoff_prover]
    fn strand_here(&mut self, a: PathId, cur: &[u8])
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
            a == old(self).paths.active_spec(),
            !old(self).not_stale(a),
            old(self).two_paths(),
            !(old(self).phase_spec() is Closed),
            crate::api_spec::p10a::all_used(old(self).peer_cids.entries()),
            forall|q: PathId| #[trigger] old(self).paths.has(q) && q != a ==> !old(self).is_home(q),
            peer_has_cid(old(self).peer_cids.entries(), cur@),
            forall|i: int| 0 <= i < old(self).peer_cids.entries().len() && (#[trigger] old(self).peer_cids.entries()[i]).0 == old(self).peer_cids.current_spec()
                ==> old(self).peer_cids.entries()[i].1@ == cur@,
            exists|q: PathId| #[trigger] old(self).paths.has(q) && old(self).paths.path(q).dcid == Some(cur@),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(self).stranded(),
            final(self).hs_path == old(self).hs_path,
            final(self).chal_used == old(self).chal_used,
            final(self).local_tp == old(self).local_tp,
            final(self).phase_spec() is Closed,
            final(self).close_spec() is None,
            final(self).peer_cids == old(self).peer_cids,
            final(self).spin == old(self).spin,
            Connection::n9_kept(*old(self), *final(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == a,
            final(self).paths.ids() == old(self).paths.ids(),
            Connection::streams_settled(*old(self), *final(self)),
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        hide(Connection::stranded);
        proof { reveal(parts::wf_parts); }
        proof {
            assert(self.stranded_open());
        }
        self.strand_active(a, cur);
        // A close that a later frame asked for is not sent.
        let ghost s4 = *self;
        proof {
            assert(self.lc.wf()) by { reveal(parts::wf_parts); }
        }
        self.lc.close_unsaid();
        proof {
            self.lemma_unsaid(s4);
        }
    }

    /// `streams_cut`, but that a close not sent may be dropped (`close_unsaid`).
    pub(super) open(super) spec fn streams_settled(o: Connection, c: Connection) -> bool {
        &&& c.events == o.events
        &&& c.streams == o.streams || c.streams is None
        &&& o.streams is Some && c.streams is None ==> !(c.phase_spec() is Open)
        &&& c.phase_spec() is Open ==> o.phase_spec() is Open
        &&& c.local_cids.sent_spec() == o.local_cids.sent_spec()
    }

    /// Of a closed connection, dropping the close it did not send changes nothing else it keeps.
    proof fn lemma_unsaid(&self, o: Connection)
        requires
            o.wf_rest(),
            o.dcids_weak(),
            o.phase_spec() is Closed,
            o.stranded(),
            self.lc.wf(),
            self.lc.may_spec() == o.lc.may_spec(),
            self.lc.owed_spec() == o.lc.owed_spec(),
            self.lc.closes_spec() == o.lc.closes_spec(),
            self.phase_spec() is Closed,
            self.close_spec() is None,
            *self == (Connection { lc: self.lc, ..o }),
        ensures
            self.wf_rest(),
            self.dcids_weak(),
            self.stranded(),
            self.frames_kept(o),
            Connection::rx_quiet(o, *self),
            Connection::crx_kept(o, *self),
            Connection::n9_kept(o, *self),
            Connection::rs_kept(o, *self),
            Connection::streams_settled(o, *self),
            self.amp_grew(o),
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_streams);
        reveal(Connection::rx_quiet);
    }

    /// A mark left on a path that has an ID again is taken off.
    pub(super) fn clear_mark(&mut self)
        requires
            old(self).wf(),
            old(self).not_stale(old(self).paths.active_spec()),
        ensures
            *final(self) == (Connection { pend: Ghost(PendPieces { stranding: false, ..old(self).pend@ }), ..*old(self) }),
            final(self).wf(),
    {
        proof {
            self.lemma_weak_of_wf();
        }
        self.set_stranding(false);
        proof {
            self.lemma_wf_of_weak();
        }
    }

    /// Sets the mark of a pending stranding (`PendPieces::stranding`); nothing else changes.
    fn set_stranding(&mut self, marked: bool)
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
        ensures
            *final(self) == (Connection { pend: Ghost(PendPieces { stranding: marked, ..old(self).pend@ }), ..*old(self) }),
            final(self).wf_rest(),
            final(self).dcids_weak(),
    {
        let ghost s0 = *self;
        self.pend = Ghost(PendPieces { stranding: marked, ..self.pend@ });
        proof {
            Connection::lemma_stranding_rest(s0, *self);
        }
    }

    /// `wf_rest` and `dcids_weak` read nothing of the mark.
    proof fn lemma_stranding_rest(o: Connection, c: Connection)
        requires
            o.wf_rest(),
            o.dcids_weak(),
            c == (Connection { pend: c.pend, ..o }),
            c.pend@ == (PendPieces { stranding: c.pend@.stranding, ..o.pend@ }),
        ensures
            c.wf_rest(),
            c.dcids_weak(),
    {
        reveal(parts::wf_pieces);
        reveal(crate::conn::pieces::pieces_ok);
        reveal(crate::conn::pieces::padd);
        assert(o.wf_pieces());
    }

    /// The marked step between two steps: `frames_marked` and the rest hold from `o` to `c` (split for the rlimit).
    proof fn lemma_marked_kept(o: Connection, s1: Connection, s2: Connection, c: Connection)
        requires
            o == s1 || Connection::rx_quiet_any(o, s1),
            o == s1 || Connection::rs_kept(o, s1),
            Connection::rs_kept(s2, c),
            s1.frames_kept(o),
            s2 == (Connection { pend: s2.pend, ..s1 }),
            s2.pend@ == (PendPieces { stranding: s2.pend@.stranding, ..s1.pend@ }),
            c.frames_kept(s2),
        ensures
            c.frames_marked(o),
            c.pend@ == s2.pend@,
            o == s2 || Connection::rx_quiet_any(o, s2),
            Connection::rs_kept(o, c),
    {
        if o != s1 {
            reveal(Connection::rx_quiet_any);
        }
    }

    /// `drop_walk`'s end: the active path alone holds a retired ID, and the mark says so.
    proof fn lemma_wf_of_marked(&self)
        requires
            self.wf_rest(),
            self.dcids_weak(),
            self.pend@.stranding || self.closed_spec(),
            !self.not_stale(self.paths.active_spec()),
            forall|q: PathId| #[trigger] self.paths.has(q) && q != self.paths.active_spec() ==> self.not_stale(q),
        ensures
            self.wf(),
    {
        reveal(parts::wf_dcids);
        let e = self.peer_cids.entries();
        assert(self.wf_dcids()) by {
            assert forall|q: PathId| #[trigger] self.paths.has(q) implies (self.paths.path(q).dcid matches Some(c) ==> used_cid(e, c)
                || q == self.paths.active_spec() && !peer_has_cid(e, c)) by {
                if let Some(c) = self.paths.path(q).dcid {
                    if q != self.paths.active_spec() {
                        assert(self.not_stale(q));
                        let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).1@ == c;
                        assert(e[i].3);
                    }
                }
            }
        }
    }

    /// With the active path `a` holding a retired ID, every other path that holds one drops it; a later frame gives the IDs again.
    #[verifier::spinoff_prover]
    fn drop_walk(&mut self, a: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_path_walk() * (1 + c_rw_path()),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.ids().len() <= c_path_walk(),
            a == old(self).paths.active_spec(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_path_walk() * (1 + c_rw_path()),
            final(self).lc == old(self).lc,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            final(self).peer_cids == old(self).peer_cids,
            Connection::n9_kept(*old(self), *final(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).paths.active_spec() == a,
            final(self).paths.path(a) == old(self).paths.path(a),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            Connection::streams_cut(*old(self), *final(self)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && q != a ==> final(self).not_stale(q),
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        let ghost b1 = bud.n();
        let n = self.paths.len();
        let ghost ids = self.paths.ids();
        let mut i: usize = 0;
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
            self.lemma_grew_same(*self);
            crate::api_spec::path_heard::lemma_tr_refl(self.paths);
        }
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.lc == old(self).lc,
                self.close_spec() == old(self).close_spec() && self.closes() == old(self).closes(),
                self.peer_cids == old(self).peer_cids,
                Connection::n9_kept(*old(self), *self),
                Connection::rs_kept(*old(self), *self),
                self.amp_grew(*old(self)),
                n == ids.len(),
                i <= n,
                self.paths.ids() == ids,
                self.wf_rest(),
                self.dcids_weak(),
                self.frames_kept(*old(self)),
                Connection::streams_cut(*old(self), *self),
                a == self.paths.active_spec(),
                self.paths.path(a) == old(self).paths.path(a),
                forall|k: int| 0 <= k < i && ids[k] != a ==> self.not_stale(#[trigger] ids[k]),
                Connection::rx_quiet(*old(self), *self),
                Connection::crx_kept(*old(self), *self),
                n <= c_path_walk(),
                b1 >= c_path_walk() * (1 + c_rw_path()),
                b1 - bud.n() <= i * (1 + c_rw_path()),
            decreases n - i,
        {
            proof { lemma_walk_step(i as nat, c_path_walk(), 1 + c_rw_path()); }
            tick(Tracked(bud), 1);
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            let q = self.path_at(i);
            let ghost s1 = *self;
            if q != a && self.is_stale(q, Tracked(bud)) {
                proof { self.lemma_rest_but(None); }
                proof { Budget::ask(bud, 0); }
                self.hold_dcid(q, None);
                proof {
                    Connection::lemma_rx_quiet_trans(*old(self), s1, *self);
                    self.lemma_grew_trans(s1, *old(self));
                }
            }
            proof {
                assert forall|k: int| 0 <= k < i + 1 && ids[k] != a implies self.not_stale(#[trigger] ids[k]) by {
                    if ids[k] != q {
                        assert(self.paths.path(ids[k]) == s1.paths.path(ids[k]));
                        assert(s1.not_stale(ids[k]));
                    }
                }
            }
            i += 1;
        }
        proof {
            lemma_walk_end(i as nat, c_path_walk(), 1 + c_rw_path());
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            assert forall|q: PathId| #[trigger] self.paths.has(q) && q != a implies self.not_stale(q) by {
                self.paths.lemma_wf();
                let k = choose|k: int| 0 <= k < ids.len() && ids[k] == q;
                assert(self.not_stale(ids[k]));
            }
        }
    }

    /// `rewrite_stale`'s walk over the paths (split from it for the rlimit): `a`, the active one, has a fresh CID.
    #[verifier::spinoff_prover]
    fn rewrite_walk(&mut self, a: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_path_walk() * (1 + c_rw_path()),
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.ids().len() <= c_path_walk(),
            a == old(self).paths.active_spec(),
            old(self).not_stale(a) || old(self).closed_spec(),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 640,
            old(bud).n() - final(bud).n() <= c_path_walk() * (1 + c_rw_path()),
            final(self).lc == old(self).lc,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            old(self).phase_spec() is Closed && old(self).stranded() ==> final(self).stranded(),
            Connection::n9_kept(*old(self), *final(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).paths.active_spec() == a,
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            Connection::streams_cut(*old(self), *final(self)),
            forall|k: int| 0 <= k < final(self).paths.ids().len() ==> final(self).not_stale(#[trigger] final(self).paths.ids()[k])
                || final(self).closed_spec() && final(self).paths.ids()[k] == a,
            crate::api_spec::p10a::all_used(old(self).peer_cids.entries()) ==> final(self).peer_cids == old(self).peer_cids,
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        let ghost b1 = bud.n();
        let n = self.paths.len();
        let ghost ids = self.paths.ids();
        let mut i: usize = 0;
        while i < n
            invariant
                bud.asked() <= old(bud).asked() + 40 * i,
                self.phase_spec() is Closing ==> self.lc == old(self).lc,
                self.close_spec() == old(self).close_spec() && self.closes() == old(self).closes(),
                old(self).phase_spec() is Closed && old(self).stranded() ==> self.stranded(),
                crate::path::stays_home(old(self).paths, self.paths),
                self.lc == old(self).lc,
                Connection::n9_kept(*old(self), *self),
                Connection::rs_kept(*old(self), *self),
                self.amp_grew(*old(self)),
                n == ids.len(),
                i <= n,
                self.paths.ids() == ids,
                self.wf_rest(),
                self.dcids_weak(),
                self.frames_kept(*old(self)),
                Connection::streams_cut(*old(self), *self),
                a == self.paths.active_spec(),
                self.not_stale(a) || self.closed_spec(),
                forall|k: int| 0 <= k < i ==> self.not_stale(#[trigger] ids[k]) || self.closed_spec() && ids[k] == a,
                Connection::rx_quiet(*old(self), *self),
                crate::api_spec::p10a::all_used(old(self).peer_cids.entries()) ==> self.peer_cids == old(self).peer_cids,
                Connection::crx_kept(*old(self), *self),
                n <= c_path_walk(),
                b1 >= c_path_walk() * (1 + c_rw_path()),
                b1 - bud.n() <= i * (1 + c_rw_path()),
            decreases n - i,
        {
            proof { lemma_walk_step(i as nat, c_path_walk(), 1 + c_rw_path()); }
            tick(Tracked(bud), 1);
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            let q = self.path_at(i);
            let ghost s1 = *self;
            self.rewrite_path(q, a, Tracked(bud));
            proof {
                Connection::lemma_rx_quiet_trans(*old(self), s1, *self);
                Connection::lemma_fresh_step(s1, *self, ids, i as int, q, a);
            }
            i += 1;
        }
        proof { lemma_walk_end(i as nat, c_path_walk(), 1 + c_rw_path()); }
    }

    /// `rewrite_stale`'s walk: path `ids[i]`, `q`, got a fresh CID, and the others kept theirs.
    proof fn lemma_fresh_step(s1: Connection, c: Connection, ids: Seq<PathId>, i: int, q: PathId, a: PathId)
        requires
            0 <= i < ids.len(),
            ids[i] == q,
            kept_lone(s1.paths, c.paths, q),
            c.not_stale(q) || c.closed_spec() && q == a,
            s1.not_stale(a) || s1.closed_spec(),
            c.lc == s1.lc,
            forall|x: Seq<u8>| #[trigger] peer_has_cid(c.peer_cids.entries(), x) == peer_has_cid(s1.peer_cids.entries(), x),
            forall|k: int| 0 <= k < i ==> s1.not_stale(#[trigger] ids[k]) || s1.closed_spec() && ids[k] == a,
        ensures
            forall|k: int| 0 <= k < i + 1 ==> c.not_stale(#[trigger] ids[k]) || c.closed_spec() && ids[k] == a,
            c.not_stale(a) || c.closed_spec(),
    {
        assert forall|k: int| 0 <= k < i + 1 implies c.not_stale(#[trigger] ids[k]) || c.closed_spec() && ids[k] == a by {
            if k < i && ids[k] != q && !(c.closed_spec() && ids[k] == a) {
                assert(s1.not_stale(ids[k]));
                assert(lone_off(s1.paths.path(ids[k]), c.paths.path(ids[k])));
            }
        }
        if a != q && !c.closed_spec() {
            assert(s1.not_stale(a));
            assert(lone_off(s1.paths.path(a), c.paths.path(a)));
        }
    }

    /// No path of `ids`, all there are, holds a retired CID.
    proof fn lemma_all_fresh(&self, ids: Seq<PathId>)
        requires
            self.paths.ids() == ids,
            self.dcids_weak(),
            forall|k: int| 0 <= k < ids.len() ==> self.not_stale(#[trigger] ids[k]) || self.closed_spec() && ids[k] == self.paths.active_spec(),
        ensures
            self.wf_dcids(),
    {
        if !self.not_stale(self.paths.active_spec()) {
            assert forall|q: PathId| #[trigger] self.paths.has(q) && q != self.paths.active_spec() implies self.not_stale(q) by {
                let k = choose|k: int| 0 <= k < ids.len() && ids[k] == q;
                assert(self.not_stale(ids[k]) || self.closed_spec() && ids[k] == self.paths.active_spec());
            }
            reveal(parts::wf_dcids);
            let e = self.peer_cids.entries();
            assert forall|q: PathId| #[trigger] self.paths.has(q) implies (self.paths.path(q).dcid matches Some(c) ==> used_cid(e, c)
                || q == self.paths.active_spec() && !peer_has_cid(e, c)) by {
                if let Some(c) = self.paths.path(q).dcid {
                    if q != self.paths.active_spec() {
                        assert(self.not_stale(q));
                        let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).1@ == c;
                        assert(e[i].3);
                    }
                }
            }
            return;
        }
        assert forall|q: PathId| #[trigger] self.paths.has(q) implies self.not_stale(q) by {
            let k = choose|k: int| 0 <= k < ids.len() && ids[k] == q;
            assert(self.not_stale(ids[k]));
        }
        self.lemma_wf_of_weak();
    }

    /// PATH_CHALLENGE with `data`, arriving on `path`: a response is owed there (RFC 9000 §8.2.2).
    pub(super) fn on_path_challenge(&mut self, path: PathId, data: [u8; 8])
        requires
            old(self).wf(),
            old(self).paths.has(path),
            old(self).slack(path),
        ensures
            final(self).peer_cids == old(self).peer_cids,
            crate::path::stays_home(old(self).paths, final(self).paths),
            // C8: no close here (docs/design/rfcq-verus.md).
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_hush(*old(self), *final(self)),
            Connection::challenged(old(self).paths, final(self).paths, path, data),
            // §8.2.2, §19.17: the response is owed on the path the frame came on, with its data, once.
            challenge_taken(old(self).paths.path(path), final(self).paths.path(path), data@),
            kept(old(self).paths, final(self).paths, path),
            // T4: the verdict (none), and what moved (frame_stop.rs).
            old(self).phase_spec() is Open ==> forall|k: PacketKind, d: Seq<u8>| #[trigger] Connection::frame_judged(
                *old(self), *final(self), k, d, SpecFrame::PathChallenge(data@), Ok(())),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        self.paths.on_challenge(path, data);
        proof {
            let e = AmpEv::Challenged(data);
            assert(s0.paths.amp_trace(path).push(e).drop_last() =~= s0.paths.amp_trace(path));
            self.lemma_path_edit(s0, path);
            super::hist::lemma_proof_event(s0.paths, self.paths, path, e, s0.hs_path);
            self.lemma_dcids_same(s0, path);
            assert(s0.paths.path(path).challenges_rcvd.push(data) == self.paths.path(path).challenges_rcvd);
            assert(challenge_taken(s0.paths.path(path), self.paths.path(path), data@));
            reveal(Connection::frame_judged); reveal(super::frame_stop::given_by);
            reveal(frame_stop);
            reveal(frame_moves);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
    //# This requirement MUST NOT be enforced by the endpoint that initiates
    //# path validation, as that would enable an attack on migration; see
    //# Section 9.3.3.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
    //# To ensure that the path MTU is large enough, the endpoint
    //# MUST perform a second path validation by sending a PATH_CHALLENGE
    //# frame in a datagram of at least 1200 bytes.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
    //# However, the endpoint MUST initiate
    //# another path validation with an expanded datagram to verify that the
    //# path supports the required MTU.
    /// PATH_RESPONSE: §9.4's congestion reset only for a newly validated address (not an MTU probe's
    /// answer, nor §9.3.3's recheck of the old path), then an MTU probe if the path needs one.
    #[verifier::spinoff_prover]
    pub(super) fn on_path_response(&mut self, data: [u8; 8], now: u64, rand: &[u8; RAND_LEN]) -> (r: Option<PathId>)
        requires
            old(self).wf(),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            // §9.4: a path is validated only by an answer that its own history records.
            forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api_spec::path_heard::answered_since(old(self).paths, final(self).paths, q, data),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            paths_idle(old(self).paths, final(self).paths),
            // §8.2.2, §8.2.3: the path validated is one whose challenge had this data, whatever path the frame came on.
            response_data(old(self).paths, final(self).paths, data),
            final(self).lc == old(self).lc,
            Connection::n9_from(*old(self), *final(self), rand@),
            // QC6CUT6-R7: `r` is the path this response newly validated, if any (§9.4's trigger).
            forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q) <==> r == Some(q),
            final(self).rs == old(self).rs,
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).peer_cids == old(self).peer_cids,
            // §9.3.3: a probe never takes the two slices `ask_moved` needs.
            old(self).chal_used <= 2 ==> final(self).chal_used <= 2,
            old(self).chal_used <= final(self).chal_used,
            Connection::probes_kept(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_fixed(*old(self), *final(self)),
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Response(data), now, rand@),
            Connection::crx_kept(*old(self), *final(self)),
    {
        let ghost s0 = *self;
        let (v, res) = self.on_path_response_v(data);
        if let Some(q) = v {
            // A probe takes one of the datagram's 4 challenge slices only while `chal_used < 2`, so the last two stay for
            // `ask_moved`'s §9.3.3 challenges (new path, then the old one, which has no retry).
            let ghost s1 = *self;
            proof {
                assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            }
            if self.chal_used < 2 && self.paths.needs_mtu_probe(q) {
                self.challenge_path(q, now, rand);
                proof { Connection::lemma_n9_trans(s0, s1, *self, rand@); }
            } else {
                proof { crate::api_spec::path_heard::lemma_step_same(s1.paths, self.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@); }
            }
            proof {
                crate::api_spec::path_heard::lemma_step_trans(s0.paths, s1.paths, self.paths, crate::api_spec::path_heard::PathWhy::Response(data), crate::api_spec::path_heard::PathWhy::Packet, crate::api_spec::path_heard::PathWhy::Response(data), now, rand@);
                assert forall|p: PathId| #[trigger] Connection::newly_validated(s0, *self, p) <==> res == Some(p) by {
                    assert(Connection::newly_validated(s0, s1, p) <==> res == Some(p));
                    if p == q {
                        assert(s1.paths.state_spec(q) is Validated);
                    }
                }
                assert forall|p: PathId| #[trigger] Connection::newly_validated(s0, *self, p) implies crate::api_spec::path_heard::answered_since(s0.paths, self.paths, p, data) by {
                    assert(res == Some(p));
                    assert(Connection::newly_validated(s0, s1, p));
                    crate::api_spec::path_heard::lemma_answered_step(s0.paths, s1.paths, self.paths, p, data, crate::api_spec::path_heard::PathWhy::Packet, now, rand@);
                }
                assert forall|p: PathId| #[trigger] self.paths.has(p) implies crate::conn::path_idle(crate::conn::known_path(s0.paths, p), self.paths.path(p)) by {
                    assert(s1.paths.has(p) && s0.paths.has(p));
                    assert(crate::conn::path_idle(crate::conn::known_path(s0.paths, p), s1.paths.path(p)));
                }
                assert(Connection::probes_kept(s0, *self)) by {
                    assert(self.paths.wf()) by { reveal(parts::wf_parts); }
                    reveal(crate::api_spec::path_heard::paths_step);
                    assert forall|p: PathId| #[trigger] crate::api_spec::conn_paths::path_unprobed(self.paths, p)
                        && !crate::api_spec::conn_paths::path_unprobed(s0.paths, p) implies self.chal_used >= 2 by {
                        if p != q {
                            assert(self.paths.path(p) == s1.paths.path(p));
                            assert(s1.paths.path(p) == s0.paths.path(p));
                            assert(self.paths.ever(p) == s0.paths.ever(p));
                        } else if self.chal_used < 2 {
                            assert(self.paths.path(q).challenge is Some) by { self.paths.lemma_owed_asked(q); }
                        }
                    }
                }
            }
        }
        res
    }

    /// `on_path_response`'s validation (split from it for the rlimit): `r.0` is the path the response answered, `r.1`
    /// that path if it was not validated before (QC6CUT6-R7).
    #[verifier::spinoff_prover]
    fn on_path_response_v(&mut self, data: [u8; 8]) -> (r: (Option<PathId>, Option<PathId>))
        requires
            old(self).wf(),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            // §9.4: a path is validated only by an answer that its own history records.
            forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api_spec::path_heard::answered_since(old(self).paths, final(self).paths, q, data),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            paths_idle(old(self).paths, final(self).paths),
            // §8.2.2, §8.2.3: the path validated is one whose challenge had this data, whatever path the frame came on.
            response_data(old(self).paths, final(self).paths, data),
            final(self).lc == old(self).lc,
            Connection::n9_kept(*old(self), *final(self)),
            forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q) <==> r.1 == Some(q),
            r.1 is Some ==> r.0 == r.1,
            r.0 is None ==> *final(self) == *old(self),
            r.0 matches Some(q) ==> final(self).paths.has(q) && final(self).paths.state_spec(q) is Validated,
            final(self).paths.ids() == old(self).paths.ids(),
            r.0 matches Some(q) ==> forall|p: PathId| p != q ==> #[trigger] final(self).paths.path(p) == old(self).paths.path(p),
            final(self).chal_used == old(self).chal_used,
            final(self).rs == old(self).rs,
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).peer_cids == old(self).peer_cids,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_fixed(*old(self), *final(self)),
            forall|now: u64, rand: Seq<u8>| #[trigger] crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Response(data), now, rand),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let was = self.validated_paths();
        let ghost s0 = *self;
        let mut res: Option<PathId> = None;
        if let Some(q) = self.paths.on_response(data) {
            proof {
                self.lemma_path_event(s0, q, AmpEv::Answered(data));
                let t = crate::api_spec::path_heard::tr(s0.paths, q);
                assert(crate::api_spec::path_heard::tr(self.paths, q) =~= t.push(AmpEv::Answered(data)));
                assert(crate::api_spec::path_heard::tr(self.paths, q)[t.len() as int] == AmpEv::Answered(data));
                assert(crate::api_spec::path_heard::answered_since(s0.paths, self.paths, q, data));
                // no other path had sent the data: they are as they were
                assert(!crate::path::sent_elsewhere(self.paths, q, data)) by {
                    s0.paths.lemma_wf();
                    self.paths.lemma_wf();
                    if crate::path::sent_elsewhere(self.paths, q, data) {
                        let r = choose|r: PathId| r != q && #[trigger] self.paths.has(r) && crate::path::recent(self.paths.path(r), data);
                        assert(s0.paths.has(r) && self.paths.path(r) == s0.paths.path(r));
                        assert(crate::path::sent_elsewhere(s0.paths, q, data));
                    }
                }
                assert forall|now: u64, rand: Seq<u8>| #[trigger] crate::api_spec::path_heard::paths_step(s0.paths, self.paths, crate::api_spec::path_heard::PathWhy::Response(data), now, rand) by {
                    crate::api_spec::path_heard::lemma_step_one(s0.paths, self.paths, q, AmpEv::Answered(data), crate::api_spec::path_heard::PathWhy::Response(data), now, rand);
                }
            }
            if let Some(i) = self.paths.index(q) {
                if !was[i] {
                    res = Some(q);
                    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
                    //# On confirming a peer's ownership of its new address, an endpoint MUST
                    //# immediately reset the congestion controller and round-trip time
                    //# estimator for the new path to initial values (see Appendices A.3 and
                    //# B.3 of [QUIC-RECOVERY]) unless the only change in the peer's address
                    //# is its port number.
                    // `rs`'s slot in `on_path_response_rec_b` (QC6CUT6-R7).
                    proof {
                        assert(s0.paths.ids()[i as int] == q);
                        assert(s0.paths.has(q));
                    }
                }
            }
            proof {
                s0.paths.lemma_wf();
                self.paths.lemma_wf();
                assert(s0.paths.index_spec(q) is Some);
                assert(crate::path::takes(s0.paths.path(q), data) && self.paths.state_spec(q) is Validated);
                // none is left waiting on it
                assert forall|p: PathId| #[trigger] self.paths.has(p) && crate::path::answers(self.paths.path(p), data) implies false by {
                    if p != q {
                        assert(self.paths.path(p) == s0.paths.path(p));
                        assert(s0.paths.has(p));
                        assert(crate::path::path_ok(s0.paths.path(p)));
                        crate::path::lemma_answers_recent(s0.paths.path(p), data);
                        assert(crate::path::sent_elsewhere(s0.paths, q, data));
                    }
                }
                assert forall|p: PathId| #[trigger] s0.paths.has(p) && crate::path::sole_taker(s0.paths, p, data) implies self.paths.state_spec(p) is Validated by {
                    crate::path::lemma_sole_one(s0.paths, p, q, data);
                }
                assert forall|p: PathId| #[trigger] Connection::newly_validated(s0, *self, p) <==> res == Some(p) by {
                    if p != q {
                        assert(self.paths.path(p) == s0.paths.path(p));
                    } else {
                        assert(self.paths.state_spec(q) is Validated);
                    }
                }
            }
            return (Some(q), res);
        }
        proof {
            s0.paths.lemma_wf();
            assert forall|p: PathId| #[trigger] self.paths.has(p) && crate::path::answers(self.paths.path(p), data) implies crate::path::sent_elsewhere(s0.paths,
                p, data) by {
                assert(crate::path::path_ok(s0.paths.path(p)));
                crate::path::lemma_answers_recent(s0.paths.path(p), data);
                assert(!crate::path::sole_taker(s0.paths, p, data));
            }
            assert forall|now: u64, rand: Seq<u8>| #[trigger] crate::api_spec::path_heard::paths_step(s0.paths, self.paths, crate::api_spec::path_heard::PathWhy::Response(data), now, rand) by {
                crate::api_spec::path_heard::lemma_step_same(s0.paths, self.paths, crate::api_spec::path_heard::PathWhy::Response(data), now, rand);
            }
        }
        (None, None)
    }

    /// Path `q` validated between `o` and `c` (RFC 9000 §9.4's trigger: "on confirming a peer's ownership of its new
    /// address").
    pub(super) open(super) spec fn newly_validated(o: Connection, c: Connection, q: PathId) -> bool {
        &&& o.paths.has(q)
        &&& !(o.paths.state_spec(q) is Validated)
        &&& c.paths.state_spec(q) is Validated
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
    //# On confirming a peer's ownership of its new address, an endpoint MUST
    //# immediately reset the congestion controller and round-trip time
    //# estimator for the new path to initial values (see Appendices A.3 and
    //# B.3 of [QUIC-RECOVERY]) unless the only change in the peer's address
    //# is its port number.
    /// QC6-CUT6 O4 (QC6CUT6-R7): PATH_RESPONSE on the budgeted chain: `on_path_response`, then the newly validated
    /// path's slot on `rs` reset (`RecSpaces::on_path_validated_b`), beside the pre-cutover recovery's. `wf_epoch` gives
    /// the slot's first epoch, so the reset's epoch + 1 does not wrap.
    pub(super) fn on_path_response_rec_b(&mut self, data: [u8; 8], now: u64, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            // A connection that has ended processes no frame.
            old(self).phase_spec() is Open,
            old(bud).n() >= crate::api::cost::x_rec(0),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            // §9.4: a path is validated only by an answer that its own history records.
            forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api_spec::path_heard::answered_since(old(self).paths, final(self).paths, q, data),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(bud).asked() <= old(bud).asked(),
            paths_idle(old(self).paths, final(self).paths),
            // §8.2.2, §8.2.3: the path validated is one whose challenge had this data, whatever path the frame came on.
            response_data(old(self).paths, final(self).paths, data),
            // C8: no close here (docs/design/rfcq-verus.md).
            final(self).lc == old(self).lc,
            Connection::n9_from(*old(self), *final(self), rand@),
            old(self).chal_used <= 2 ==> final(self).chal_used <= 2,
            old(self).chal_used <= final(self).chal_used,
            Connection::probes_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).peer_cids == old(self).peer_cids,
            // §9.4: the path the response validated has its controller and RTT estimator reset; else `rs` is as it was.
            forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api::recovery::rec_step_validated(old(self).rs_view()->0, final(self).rs_view()->0, path_slot(q))
                    && crate::api_spec::ld_heard::did_one(old(self).ld_run(), final(self).ld_run(), crate::api_spec::ld_run::LdAct::Reset { q: path_slot(q) }),
            (forall|q: PathId| !#[trigger] Connection::newly_validated(*old(self), *final(self), q)) ==> final(self).rs
                == old(self).rs,
            // At most one path validated (QC6-LIFT: one event per frame).
            forall|q1: PathId, q2: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q1)
                && #[trigger] Connection::newly_validated(*old(self), *final(self), q2) ==> q1 == q2,
            // T4: no packet number is sent (frame_stop.rs).
            forall|k: PacketKind| #[trigger] final(self).rs.store(k).next_pn_spec() == old(self).rs.store(k).next_pn_spec(),
            old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_fixed(*old(self), *final(self)),
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Response(data), now, rand@),
            Connection::crx_kept(*old(self), *final(self)),
            // Row mm-rec-paths: the frame's step of the paths and of recovery together (api_spec/ld_resp.rs).
            crate::api_spec::ld_resp::resp_step(old(self).ld_run(), final(self).ld_run(), old(self).paths, final(self).paths, data@),
    {
        let ghost s0 = *self;
        let v = self.on_path_response(data, now, rand);
        let ghost s1 = *self;
        if let Some(q) = v {
            proof {
                assert(Connection::newly_validated(s0, s1, q));
                reveal(parts::wf_pn);
                reveal(parts::wf_epoch);
                assert(s0.wf_pn() && s0.wf_epoch());
                assert(s0.paths.ids().contains(q));
                crate::api_spec::evict::lemma_slots(s0.paths.ids());
                assert(s0.rs.view().cc.contains_key(path_slot(q)));
                assert(s0.paths.has(q));
                assert(s0.rs.view().cc[path_slot(q)].epoch <= epoch_cap(q, false));
            }
            proof {
                assert(self.rs.wf()) by { reveal(parts::wf_pn); assert(s1.wf_pn()); }
            }
            self.rs.on_path_validated_b(slot_of(q), Tracked(bud));
            proof {
                Connection::lemma_n9_trans(s0, s1, *self, rand@);
                self.rs.lemma_did_one(s1.rs, crate::api_spec::ld_run::LdAct::Reset { q: path_slot(q) });
                lemma_crypt_did(self.ctx_i, self.ctx_h, s1.rs.ld(), self.rs.ld(), crate::api_spec::ld_run::LdAct::Reset { q: path_slot(q) });
                Connection::lemma_validated_conn(s1, *self, q);
                assert(self.rs.wf() && s1.rs.wf()) by { reveal(parts::wf_pn); assert(s1.wf_pn()); }
                crate::recovery::spaces::RecSpaces::lemma_burst_stores(s1.rs, self.rs);
                assert(Connection::rs_kept(s1, *self));
                Connection::lemma_rs_kept_trans(s0, s1, *self);
                assert forall|p: PathId| #[trigger] Connection::newly_validated(s0, *self, p)
                    implies crate::api::recovery::rec_step_validated(s0.rs_view()->0, self.rs_view()->0, path_slot(p))
                    && crate::api_spec::ld_heard::did_one(s0.ld_run(), self.ld_run(), crate::api_spec::ld_run::LdAct::Reset { q: path_slot(p) }) by {
                    assert(Connection::newly_validated(s0, s1, p));
                }
                assert(Connection::newly_validated(s0, *self, q));
                assert forall|q1: PathId, q2: PathId| #[trigger] Connection::newly_validated(s0, *self, q1)
                    && #[trigger] Connection::newly_validated(s0, *self, q2) implies q1 == q2 by {
                    assert(Connection::newly_validated(s0, s1, q1));
                    assert(Connection::newly_validated(s0, s1, q2));
                }
            }
        } else {
            proof {
                assert forall|p: PathId| !#[trigger] Connection::newly_validated(s0, *self, p) by {
                    assert(!Connection::newly_validated(s0, s1, p));
                }
            }
        }
        proof {
            assert(s0.paths.wf() && self.paths.wf()) by {
                reveal(parts::wf_parts);
            }
            assert forall|q: PathId| #[trigger] crate::api_spec::ld_resp::newly(s0.paths, self.paths, q) implies
                s0.ld_run().now_state().v.cc.contains_key(path_slot(q)) && s0.ld_run().now_state().v.cc[path_slot(q)].epoch < u32::MAX by {
                Connection::lemma_slot_epoch(s0, q);
            }
            assert forall|q: PathId| #[trigger] crate::api_spec::ld_resp::newly(s0.paths, self.paths, q) == Connection::newly_validated(s0, *self, q) by {}
            assert(response_taken(s0.paths, self.paths, data@));
            assert((forall|q: PathId| !#[trigger] crate::api_spec::ld_resp::newly(s0.paths, self.paths, q)) ==> self.ld_run() == s0.ld_run()) by {
                if forall|q: PathId| !#[trigger] crate::api_spec::ld_resp::newly(s0.paths, self.paths, q) {
                    assert forall|q: PathId| !#[trigger] Connection::newly_validated(s0, *self, q) by {
                        assert(!crate::api_spec::ld_resp::newly(s0.paths, self.paths, q));
                    }
                    assert(self.rs == s0.rs);
                }
            }
            crate::api_spec::ld_resp::lemma_resp_built(s0.ld_run(), self.ld_run(), s0.paths, self.paths, data@, now, rand@);
        }
    }

    /// A path not yet validated has a recovery slot whose epoch can still grow (`wf_epoch`), and the history's state is the
    /// recovery's.
    #[verifier::spinoff_prover]
    proof fn lemma_slot_epoch(o: Connection, q: PathId)
        requires
            o.wf(),
            o.paths.has(q),
            !(o.paths.state_spec(q) is Validated),
        ensures
            o.ld_run().now_state().v.cc.contains_key(path_slot(q)),
            o.ld_run().now_state().v.cc[path_slot(q)].epoch < u32::MAX,
    {
        reveal(parts::wf_pn);
        reveal(parts::wf_epoch);
        assert(o.wf_pn() && o.wf_epoch());
        assert(o.paths.ids().contains(q));
        crate::api_spec::evict::lemma_slots(o.paths.ids());
        assert(o.rs.view().cc.contains_key(path_slot(q)));
        assert(o.rs.view().cc[path_slot(q)].epoch <= epoch_cap(q, false));
        o.rs.lemma_wf();
        o.rs.lemma_ld_state();
    }

    /// Which paths are Validated, by entry (at most `MAX_PATHS`).
    pub(super) fn validated_paths(&self) -> (r: Vec<bool>)
        requires
            self.wf(),
        ensures
            r@.len() == self.paths.ids().len(),
            forall|k: int|
                0 <= k < r@.len() ==> r@[k] == (self.paths.state_spec(self.paths.ids()[k]) is Validated),
    {
        proof { reveal(parts::wf_parts); }
        let n = self.paths.len();
        let mut r: Vec<bool> = Vec::new();
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                n == self.paths.ids().len(),
                i <= n,
                r@.len() == i,
                forall|k: int|
                    0 <= k < i ==> r@[k] == (self.paths.state_spec(self.paths.ids()[k]) is Validated),
            decreases n - i,
        {
            proof { reveal(parts::wf_parts); }
            let q = self.path_at(i);
            r.push(matches!(self.paths.state(q), PathState::Validated));
            i += 1;
        }
        r
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
    //# The endpoint MUST use unpredictable data in every PATH_CHALLENGE
    //# frame so that it can associate the peer's response with the
    //# corresponding PATH_CHALLENGE.
    /// The next unused challenge slice of `rand`: never reused within a call, since `on_response`
    /// ignores the arrival path (§8.2.2) and distinct data is what ties a response to its path
    /// (§8.2.1). None once all four are used.
    #[verifier::spinoff_prover]
    pub(super) fn next_challenge(&mut self, rand: &[u8; RAND_LEN]) -> (r: Option<[u8; 8]>)
        requires
            old(self).wf(),
        ensures
            *final(self) == (Connection { chal_used: final(self).chal_used, ..*old(self) }),
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).rs == old(self).rs,
            r is None <==> old(self).chal_used == 4,
            r is None ==> final(self).chal_used == old(self).chal_used,
            r matches Some(c) ==> {
                &&& final(self).chal_used == old(self).chal_used + 1
                &&& c@ == rand@.subrange(
                    96 + 8 * old(self).chal_used as int,
                    104 + 8 * old(self).chal_used as int,
                )
            },
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        if self.chal_used == 4 {
            return None;
        }
        let at = 96 + 8 * self.chal_used;
        let mut c = [0u8; 8];
        c.copy_from_slice(slice_subrange(rand.as_slice(), at, at + 8));
        self.chal_used = self.chal_used + 1;
        Some(c)
    }

    /// A validation started on a path with no challenge out replaces none (`timer_free`).
    proof fn lemma_challenged_free(a: crate::path::Paths, b: crate::path::Paths, q: PathId, e: AmpEv)
        requires
            a.wf(),
            a.has(q),
            a.path(q).challenge is None,
            b.ever(q),
            b.amp_trace(q) == a.amp_trace(q).push(e),
            forall|r: PathId| r != q ==> #[trigger] crate::api_spec::path_heard::tr(b, r) == crate::api_spec::path_heard::tr(a, r),
        ensures
            crate::api_spec::path_heard::timer_free(a, b),
    {
        a.lemma_wf();
        assert(a.ever(q));
        assert(crate::path::path_ok(a.path(q)));
        assert(crate::api_spec::path_run::val_run(a.amp_trace(q)).challenge is None) by {
            reveal(crate::api_spec::path_run::path_ran);
        }
        assert forall|r: PathId| crate::api_spec::path_met::started_free(crate::api_spec::path_heard::tr(a, r), #[trigger] crate::api_spec::path_heard::tr(b, r)) by {
            if r == q {
                let (t, t2) = (crate::api_spec::path_heard::tr(a, q), crate::api_spec::path_heard::tr(b, q));
                assert forall|n: int| t.len() <= n < t2.len() && (#[trigger] t2[n]) is Started implies crate::api_spec::path_run::val_run(t2.take(n)).owed
                    || crate::api_spec::path_run::val_run(t2.take(n)).challenge is None by {
                    assert(t2.take(n) =~= t);
                }
            }
        }
    }

    /// A challenge owed on `q` changes nothing that a path answers for.
    proof fn lemma_asked_same(a: crate::path::Paths, b: crate::path::Paths, q: PathId)
        requires
            a.has(q),
            b.has(q),
            b.path(q).owed,
            b.path(q).sent == a.path(q).sent,
            b.path(q).state is Validated == (a.path(q).state is Validated),
            forall|d: [u8; 8]| #[trigger] crate::path::takes(b.path(q), d) ==> crate::path::takes(a.path(q), d),
            forall|r: PathId| r != q ==> #[trigger] b.path(r) == a.path(r),
            forall|r: PathId| r != q ==> #[trigger] b.has(r) == a.has(r),
        ensures
            crate::api_spec::path_heard::chals_held(a, b),
    {
        assert forall|r: PathId| crate::conn::chal_same(#[trigger] crate::conn::known_path(a, r), crate::conn::known_path(b, r)) by {
            if r == q {
                let (x, y) = (a.path(q), b.path(q));
                assert(y.owed && y.sent == x.sent && y.state is Validated == x.state is Validated);
            } else {
                assert(b.path(r) == a.path(r));
                assert(b.has(r) == a.has(r));
            }
        }
    }

    /// Starts a challenge on `q` from the next slice of `rand`, if one is left.
    #[verifier::spinoff_prover]
    pub(super) fn challenge_path(&mut self, q: PathId, now: u64, rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
            old(self).paths.has(q),
            old(self).paths.may_ask(q),
            // a challenge that went and whose time runs is not replaced (RFC 9000 §8.2.3)
            crate::path::timed(old(self).paths.path(q)) ==> crate::path::expired(old(self).paths.path(q), now),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            Connection::n9_from(*old(self), *final(self), rand@),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).paths.ids() == old(self).paths.ids(),
            forall|r: PathId| #[trigger] final(self).paths.fresh_id(r) == old(self).paths.fresh_id(r),
            final(self).rs == old(self).rs,
            final(self).lc == old(self).lc,
            final(self).now == old(self).now,
            final(self).peer_tp == old(self).peer_tp,
            final(self).issued_g == old(self).issued_g,
            final(self).paths.path(q).mtu_failed == old(self).paths.path(q).mtu_failed,
            final(self).paths.path(q).dcid == old(self).paths.path(q).dcid,
            final(self).paths.path(q).heard == old(self).paths.path(q).heard,
            crate::api_spec::conn_paths::paths_stand(final(self).paths, old(self).paths),
            final(self).peer_used_kept(*old(self)),
            forall|r: PathId| r != q ==> #[trigger] final(self).paths.path(r) == old(self).paths.path(r),
            final(self).paths.path(q).state == if old(self).chal_used < 4 && old(self).paths.path(q).state is Unvalidated {
                PathState::Validating
            } else {
                old(self).paths.path(q).state
            },
            old(self).chal_used < 4 ==> final(self).paths.path(q).owed,
            final(self).chal_used <= old(self).chal_used + 1,
            old(self).chal_used <= final(self).chal_used,
            Connection::probes_kept(*old(self), *final(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).peer_cids == old(self).peer_cids,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_calm(*old(self), *final(self)),
            // RFC 9000 §8.2.1: at most validations started, each with fresh random data.
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@),
            // §8.2.1: the challenge drawn here is owed, not sent
            crate::api_spec::path_heard::chals_held(old(self).paths, final(self).paths),
            Connection::crx_kept(*old(self), *final(self)),
            *final(self) == (Connection { paths: final(self).paths, chal_used: final(self).chal_used, ..*old(self) }),
            crate::path::kept(old(self).paths, final(self).paths, q),
            final(self).paths.hist_spec() == old(self).paths.hist_spec(),
            // over no challenge out: no timed one is replaced (§8.2.4)
            old(self).paths.path(q).challenge is None ==> crate::api_spec::path_heard::timer_free(old(self).paths, final(self).paths),
    {
        proof { reveal(parts::wf_parts); }
        let ghost o = *self;
        if let Some(c) = self.next_challenge(rand) {
            let ghost s0 = *self;
            self.paths.start_challenge(q, c, now, Ghost(o.chal_used as int));
            proof {
                lemma_chals_push(o.paths, self.paths, rand@, o.chal_used as int, q);
                let e = AmpEv::Started { data: c, now };
                assert(s0.paths.amp_trace(q).push(e).drop_last() =~= s0.paths.amp_trace(q));
                assert(crate::api_spec::conn_paths::homes_stand(self.paths, o.paths)) by {
                    reveal(crate::api_spec::conn_paths::homes_stand);
                    crate::api_spec::home_ids::lemma_hs_push(s0.paths.amp_trace(q), e);
                }
                self.lemma_path_edit(s0, q);
                super::hist::lemma_proof_event(s0.paths, self.paths, q, e, s0.hs_path);
                self.lemma_dcids_same(s0, q);
                let i = old(self).chal_used as int;
                assert(c@ == rand@.subrange(96 + 8 * i, 104 + 8 * i));
                crate::api_spec::path_heard::lemma_step_one(s0.paths, self.paths, q, AmpEv::Started { data: c, now }, crate::api_spec::path_heard::PathWhy::Packet, now, rand@);
                assert(o.paths.wf()) by { reveal(parts::wf_parts); }
                assert forall|d: [u8; 8]| #[trigger] crate::path::takes(self.paths.path(q), d) implies crate::path::takes(o.paths.path(q), d) by {
                    assert(crate::path::past_has(self.paths.path(q).past, d));
                }
                Connection::lemma_asked_same(o.paths, self.paths, q);
                assert(self.paths.wf()) by { reveal(parts::wf_parts); }
                Connection::lemma_probes_step(o, *self, crate::api_spec::path_heard::PathWhy::Packet, now, rand@);
                if o.paths.path(q).challenge is None {
                    Connection::lemma_challenged_free(o.paths, self.paths, q, AmpEv::Started { data: c, now });
                }
            }
        } else {
            proof {
                assert(crate::api_spec::conn_paths::homes_stand(self.paths, o.paths)) by { reveal(crate::api_spec::conn_paths::homes_stand); }
                crate::api_spec::path_heard::lemma_step_same(old(self).paths, self.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@);
                assert(o.paths.wf()) by { reveal(parts::wf_parts); }
                assert(self.paths == o.paths);
                Connection::lemma_probes_same(o, *self);
                crate::api_spec::path_heard::lemma_free_same(o.paths, self.paths);
            }
        }
    }

    /// A 1-RTT packet was processed: assigns `path` a DCID and migrates to it (§9).
    #[verifier::spinoff_prover]
    pub(super) fn after_one_rtt(
        &mut self,
        path: PathId,
        non_probing: bool,
        pn: u64,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= c_assign(),
            old(self).wf(),
            !old(self).pend@.stranding,
            old(self).paths.has(path),
        ensures
            // RFC 9000 §9.3: no move but to a usable path, or to that of a packet that did more than probe.
            final(self).paths.active_spec() != old(self).paths.active_spec() || crate::path::usable(old(self).paths.path(old(self).paths.active_spec()))
                ==> crate::path::usable(final(self).paths.path(final(self).paths.active_spec())) || final(self).paths.active_spec() == path && non_probing,
            final(bud).asked() <= old(bud).asked() + 4 * m_cid(),
            old(bud).n() - final(bud).n() <= c_assign(),
            // C8: no close here (docs/design/rfcq-verus.md).
            final(self).lc == old(self).lc,
            Connection::n9_from(*old(self), *final(self), rand@),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).peer_used_kept(*old(self)),
            final(self).paths.active_spec() != old(self).paths.active_spec() ==> non_probing
                && old(self).recv_1.largest_spec() == Some(pn) && final(self).paths.active_spec()
                == path,
            // RFC 9000 §9.3: it went where the newest non-probing packet came from, or could not.
            non_probing && old(self).recv_1.largest_spec() == Some(pn) ==> crate::api_spec::conn_paths::went_there(final(self).paths, path)
                || !crate::api_spec::conn_paths::reaches(final(self).paths, path),
            // A path left without a DCID is left so for want of one (`path_followed`).
            !(old(self).lc.phase_spec() is Closed) && path != final(self).paths.active_spec() && final(self).paths.path(path).dcid is None
                ==> crate::api_spec::p10a::all_held(final(self).paths, final(self).peer_cids.entries(), final(self).peer_cids.received_cids()),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // §9.3: at most two slices go to MTU probes; the two left are `ask_moved`'s.
            old(self).chal_used <= 2 ==> final(self).chal_used <= 2,
            old(self).chal_used <= final(self).chal_used,
            Connection::probes_kept(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_calm(*old(self), *final(self)),
            // RFC 9000 §8.2.1: at most validations started, each with fresh random data.
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@),
            Connection::crx_kept(*old(self), *final(self)),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            // §8.2.1: the active path in use, validated at a smaller size, is being probed at 1200 bytes.
            path == old(self).paths.active_spec() && old(self).paths.mtu_due(path) && old(self).chal_used < 2
                ==> final(self).paths.path(path).owed,
            // RFC 9000 §9: a client with a zero-length CID can be answered at any address.
            old(self).peer_cids.zero_len_spec() ==> final(self).paths.path(path).dcid is Some,
            // RFC 9000 §9.5: nor does an address stay without a DCID that the peer's reuse lets it share.
            path != old(self).paths.active_spec() && final(self).paths.path(path).dcid is None ==> none_to_share(
                final(self).paths,
                path,
            ) && none_heard_with(final(self).paths, path) && crate::api_spec::p10a::all_used(final(self).peer_cids.entries()),
    {
        if path == self.paths.active() {
            // `on_path_response` starts the second validation unless this datagram's draws for it were spent
            // (`chal_used`): then it starts here, with the next packet on the path. So does the next probe of a path
            // that failed one, at most one a 3·PTO (`reprobe_failed` does the same off the active path).
            proof { reveal(parts::wf_parts); reveal(parts::wf_dcids); }
            // Another path may have been validated since the client was last heard here.
            if non_probing && self.recv_1.largest() == Some(pn) && self.paths.dcid(path).is_some() {
                self.go_active(path);
            }
            let ghost s1 = *self;
            if self.chal_used < 2 && self.paths.needs_mtu_probe(path) {
                self.challenge_path(path, now, rand);
            } else {
                proof {
                    crate::api_spec::path_heard::lemma_step_same(s1.paths, self.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@);
                }
            }
            proof {
                Connection::lemma_n9_trans(*old(self), s1, *self, rand@);
                crate::api_spec::path_heard::lemma_step_same(old(self).paths, s1.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@);
                crate::api_spec::path_heard::lemma_step_trans(old(self).paths, s1.paths, self.paths, crate::api_spec::path_heard::PathWhy::Packet, crate::api_spec::path_heard::PathWhy::Packet, crate::api_spec::path_heard::PathWhy::Packet, now, rand@);
                assert(old(self).paths.wf() && self.paths.wf()) by { reveal(parts::wf_parts); }
                Connection::lemma_probes_step(*old(self), *self, crate::api_spec::path_heard::PathWhy::Packet, now, rand@);
            }
            return;
        }
        self.assign_dcid(path, rand, Tracked(bud));
        let ghost s1 = *self;
        proof { crate::api_spec::path_heard::lemma_step_same(old(self).paths, s1.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@); crate::api_spec::path_heard::lemma_step_same(s1.paths, s1.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@); }
        if non_probing {
            if let Some(l) = self.recv_1.largest() {
                if l == pn {
                    self.migrate(path, now, rand);
                    proof { Connection::lemma_n9_trans(*old(self), s1, *self, rand@); }
                }
            }
        }
        proof {
            crate::api_spec::path_heard::lemma_step_trans(old(self).paths, s1.paths, self.paths, crate::api_spec::path_heard::PathWhy::Packet, crate::api_spec::path_heard::PathWhy::Packet, crate::api_spec::path_heard::PathWhy::Packet, now, rand@);
            assert(old(self).paths.wf() && self.paths.wf()) by { reveal(parts::wf_parts); }
            Connection::lemma_probes_step(*old(self), *self, crate::api_spec::path_heard::PathWhy::Packet, now, rand@);
        }
    }

    /// `migrate` to a failed-MTU path: it stays inactive, and is probed again when due (split
    /// from `migrate` for the rlimit).
    pub(super) fn reprobe_failed(&mut self, path: PathId, now: u64, rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
            old(self).paths.has(path),
            old(self).paths.path(path).dcid is Some,
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(self).paths.path(path).dcid is Some,
            final(self).lc == old(self).lc,
            Connection::n9_from(*old(self), *final(self), rand@),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.path(path).dcid == old(self).paths.path(path).dcid,
            final(self).peer_used_kept(*old(self)),
            // What a path could not share before, it cannot after (no DCID and no `peer_used` changes).
            forall|q: PathId| #[trigger] none_to_share(old(self).paths, q) ==> none_to_share(final(self).paths, q),
            forall|q: PathId| #[trigger] none_heard_with(old(self).paths, q) ==> none_heard_with(final(self).paths, q),
            final(self).peer_cids == old(self).peer_cids,
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).paths.path(path).mtu_failed == old(self).paths.path(path).mtu_failed,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // §9.3: at most two slices go to MTU probes; the two left are `ask_moved`'s.
            old(self).chal_used <= final(self).chal_used,
            old(self).chal_used <= 2 ==> final(self).chal_used <= 2,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_calm(*old(self), *final(self)),
            // RFC 9000 §8.2.1: at most validations started, each with fresh random data.
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@),
            Connection::crx_kept(*old(self), *final(self)),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
    {
        // The peer is sending from here: probe again, at most one a 3·PTO (§14.2 allows it).
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        // Two of the turn's four challenge slices stay for `ask_moved`.
        if self.chal_used < 2 && self.paths.needs_mtu_probe(path) {
            self.challenge_path(path, now, rand);
        } else {
            proof { crate::api_spec::path_heard::lemma_step_same(old(self).paths, self.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@); }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9
    //# If the peer
    //# violates this requirement, the endpoint MUST either drop the incoming
    //# packets on that path without generating a Stateless Reset or proceed
    //# with path validation and allow the peer to migrate.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9
    //= type=exception
    //= reason=Vacuous: to initiate it is to send from a new local address (§9.2), and no connection does (`shell::master::stays_home`).
    //# An endpoint MUST NOT initiate
    //# connection migration before the handshake is confirmed, as defined in
    //# Section 4.1.2 of [QUIC-TLS].
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9
    //= type=exception
    //= reason=client-only
    //# If a client receives
    //# packets from an unknown server address, the client MUST discard these
    //# packets.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
    //# If the recipient permits the migration, it MUST send subsequent
    //# packets to the new peer address and MUST initiate path validation
    //# (Section 8.2) to verify the peer's ownership of the address if
    //# validation is not already underway.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
    //# An endpoint MAY send data to an unvalidated peer address, but it MUST
    //# protect against potential attacks as described in Sections 9.3.1 and
    //# 9.3.2.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //= type=exception
    //= reason=Vacuous: every datagram of a connection leaves from the one local address it began at (`shell::master::stays_home`).
    //# An endpoint MUST NOT reuse a connection ID when sending from more
    //# than one local address -- for example, when initiating connection
    //# migration as described in Section 9.2 or when probing a new network
    //# path as described in Section 9.1.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
    //# more than one destination address.
    /// The peer moved to `path`. Changes no DCID and no `peer_used`, so §9.5 at the new address
    /// follows from `wf_dcids`' pair conjunct.
    pub(super) fn migrate(&mut self, path: PathId, now: u64, rand: &[u8; RAND_LEN])
        requires
            !(old(self).phase_spec() is Closed),
            old(self).wf(),
            !old(self).pend@.stranding,
            old(self).paths.has(path),
        ensures
            final(self).paths.active_spec() != old(self).paths.active_spec() || crate::path::usable(old(self).paths.path(old(self).paths.active_spec()))
                ==> crate::path::usable(final(self).paths.path(final(self).paths.active_spec())) || final(self).paths.active_spec() == path,
            final(self).lc == old(self).lc,
            Connection::n9_from(*old(self), *final(self), rand@),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.path(path).dcid == old(self).paths.path(path).dcid,
            final(self).peer_used_kept(*old(self)),
            // What a path could not share before, it cannot after (no DCID and no `peer_used` changes).
            forall|q: PathId| #[trigger] none_to_share(old(self).paths, q) ==> none_to_share(final(self).paths, q),
            forall|q: PathId| #[trigger] none_heard_with(old(self).paths, q) ==> none_heard_with(final(self).paths, q),
            final(self).peer_cids == old(self).peer_cids,
            final(self).paths.active_spec() == if old(self).paths.path(path).dcid is Some && !old(
                self,
            ).paths.path(path).mtu_failed {
                path
            } else {
                old(self).paths.active_spec()
            },
            final(self).paths.active_spec() == path || final(self).paths.path(path).dcid is None || final(self).paths.path(path).mtu_failed,
            old(self).paths.path(path).dcid is None ==> final(self).paths == old(self).paths,
            old(self).paths.path(path).dcid is Some ==> final(self).paths.path(path).dcid is Some,
            crate::api_spec::conn_paths::went_there(final(self).paths, path) || !crate::api_spec::conn_paths::reaches(final(self).paths, path),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // §9.3: at most two slices go to MTU probes; the two left are `ask_moved`'s.
            old(self).chal_used <= final(self).chal_used,
            old(self).chal_used <= 2 ==> final(self).chal_used <= 2,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_calm(*old(self), *final(self)),
            // RFC 9000 §8.2.1: at most validations started, each with fresh random data.
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@),
            Connection::crx_kept(*old(self), *final(self)),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
    {
        // §9.5: no fresh CID for a second destination.
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        if self.paths.dcid(path).is_none() {
            proof { crate::api_spec::path_heard::lemma_step_same(old(self).paths, self.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@); }
            return;
        }
        // §14.2: never make a failed-MTU path active (3d final review I2).
        if self.paths.mtu_failed(path) {
            self.reprobe_failed(path, now, rand);
            return;
        }
        let ghost s0 = *self;
        self.go_active(path);
        proof {
            crate::api_spec::path_heard::lemma_step_same(s0.paths, self.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@);
        }
    }

    /// The client was heard on `path`: it is active and, if usable, the newest of the validation history; nothing else changed.
    fn go_active(&mut self, path: PathId)
        requires
            !(old(self).phase_spec() is Closed),
            old(self).wf(),
            !old(self).pend@.stranding,
            old(self).paths.has(path),
            old(self).paths.path(path).dcid is Some,
        ensures
            final(self).wf(),
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            final(self).paths.active_spec() == path,
            forall|q: PathId| #[trigger] final(self).paths.has(q) == old(self).paths.has(q),
            forall|q: PathId| #[trigger] final(self).paths.path(q) == old(self).paths.path(q),
            crate::api_spec::conn_paths::went_there(final(self).paths, path),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).frames_kept(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        let ghost s0 = *self;
        self.paths.follow(path);
        proof {
            self.lemma_active_set(s0, path);
            self.lemma_grew_same(s0);
            assert forall|q: PathId| #[trigger] self.paths.state_spec(q) == s0.paths.state_spec(q) by {
                assert(self.paths.path(q) == s0.paths.path(q));
            }
            crate::api_spec::path_heard::lemma_tr_table(s0.paths, self.paths);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9
    //# An endpoint MUST
    //# perform path validation (Section 8.2) if it detects any change to a
    //# peer's address, unless it has previously validated that address.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
    //# If the recipient permits the migration, it MUST send subsequent
    //# packets to the new peer address and MUST initiate path validation
    //# (Section 8.2) to verify the peer's ownership of the address if
    //# validation is not already underway.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.3
    //# In response to an apparent migration, endpoints MUST validate the
    //# previously active path using a PATH_CHALLENGE frame.
    //
    /// The datagram moved the connection from `before` to the path now active: both are challenged, once the packets are
    /// done, so that no order of them leaves either out (docs/rca/2026-12-23-left-path-unasked.md). The new path unless a
    /// validation of it is underway or done, its 1200 bytes and all; the old one unless a challenge to it is drawn and not sent yet, or was sent and
    /// its time is not over: its answer is still taken (docs/rca/2026-12-26-earlier-challenge-forgotten.md).
    pub(super) fn ask_moved(&mut self, before: PathId, now: u64, rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
            old(self).chal_used <= 2,
            old(self).paths.has(before),
            old(self).paths.active_spec() != before,
            now == old(self).now,
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(self).asked(before),
            // §8.2.3: the challenge out to the path left is not replaced while its time runs, so its answer is still taken.
            old(self).paths.path(before).challenge is Some && !crate::path::expired(old(self).paths.path(before), now)
                ==> final(self).paths.path(before) == old(self).paths.path(before),
            crate::api_spec::conn_paths::paths_stand(final(self).paths, old(self).paths),
            Connection::n9_from(*old(self), *final(self), rand@),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).paths.ids() == old(self).paths.ids(),
            forall|r: PathId| #[trigger] final(self).paths.fresh_id(r) == old(self).paths.fresh_id(r),
            final(self).rs == old(self).rs,
            final(self).lc == old(self).lc,
            final(self).issued_g == old(self).issued_g,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).peer_cids == old(self).peer_cids,
            Connection::crx_kept(*old(self), *final(self)),
            Connection::rx_calm(*old(self), *final(self)),
            // RFC 9000 §8.2.1: validations started, each with fresh random data.
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand@),
            old(self).chal_used <= final(self).chal_used,
            Connection::probes_kept(*old(self), *final(self)),
    {
        hide(crate::api_spec::conn_paths::paths_stand);
        let ghost s0 = *self;
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
        }
        let path = self.paths.active();
        // §9, §9.3: not if validation is already underway (preflight M9).
        // §8.2.1: and a path come back to that was validated in a short datagram alone gets its second validation here: the packets that moved
        // the connection there came while it was not active (docs/rca/2026-12-28-probe-owed-on-a-path-come-back-to.md).
        let fresh = matches!(self.paths.state(path), PathState::Unvalidated) || self.paths.needs_mtu_probe(path);
        proof { self.paths.lemma_two_paths(path, before); }
        self.ask_if(fresh, path, now, rand);
        let ghost s1 = *self;
        proof {
            assert(s1.paths.has(before));
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
        }
        proof {
            Connection::lemma_asks_open(s0, s1, now, rand@);
            assert(s1.paths.path(before) == s0.paths.path(before));
        }
        let waits = self.paths.challenge_waits(before, self.now);
        proof {
            assert(s1.paths.has(path));
            self.paths.lemma_two_paths(path, before);
        }
        self.ask_if(!waits, before, now, rand);
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
            assert(self.paths.has(before));
            assert(crate::path::path_ok(self.paths.path(before)));
            Connection::lemma_asks_trans(s0, s1, *self, now, rand@);
            Connection::lemma_asks_open(s0, *self, now, rand@);
        }
    }

    /// What asking a path leaves alone, and what it draws (`challenge_path`'s relations). Transitive.
    #[verifier::opaque]
    pub(super) closed spec fn asks(o: Connection, c: Connection, now: u64, rand: Seq<u8>) -> bool {
        &&& crate::api_spec::conn_paths::paths_stand(c.paths, o.paths)
        &&& Connection::n9_from(o, c, rand)
        &&& c.amp_grew(o)
        &&& c.frames_kept(o)
        &&& c.paths.active_spec() == o.paths.active_spec()
        &&& c.paths.ids() == o.paths.ids()
        &&& forall|r: PathId| #[trigger] c.paths.fresh_id(r) == o.paths.fresh_id(r)
        &&& c.rs == o.rs
        &&& c.lc == o.lc
        &&& c.now == o.now
        &&& c.peer_tp == o.peer_tp
        &&& c.issued_g == o.issued_g
        &&& Connection::rs_kept(o, c)
        &&& c.streams == o.streams
        &&& c.events == o.events
        &&& c.peer_cids == o.peer_cids
        &&& Connection::crx_kept(o, c)
        &&& Connection::rx_calm(o, c)
        &&& crate::api_spec::path_heard::paths_step(o.paths, c.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand)
    }

    /// `asks`, opened.
    proof fn lemma_asks_open(o: Connection, c: Connection, now: u64, rand: Seq<u8>)
        requires
            Connection::asks(o, c, now, rand),
        ensures
            crate::api_spec::conn_paths::paths_stand(c.paths, o.paths),
            Connection::n9_from(o, c, rand),
            c.amp_grew(o),
            c.frames_kept(o),
            c.paths.active_spec() == o.paths.active_spec(),
            c.paths.ids() == o.paths.ids(),
            forall|r: PathId| #[trigger] c.paths.fresh_id(r) == o.paths.fresh_id(r),
            c.rs == o.rs,
            c.lc == o.lc,
            c.now == o.now,
            c.peer_tp == o.peer_tp,
            c.issued_g == o.issued_g,
            Connection::rs_kept(o, c),
            c.streams == o.streams,
            c.events == o.events,
            c.peer_cids == o.peer_cids,
            Connection::crx_kept(o, c),
            Connection::rx_calm(o, c),
            crate::api_spec::path_heard::paths_step(o.paths, c.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand),
    {
        reveal(Connection::asks);
    }

    proof fn lemma_asks_trans(a: Connection, b: Connection, c: Connection, now: u64, rand: Seq<u8>)
        requires
            Connection::asks(a, b, now, rand),
            Connection::asks(b, c, now, rand),
        ensures
            Connection::asks(a, c, now, rand),
    {
        hide(crate::api_spec::conn_paths::paths_stand);
        reveal(Connection::asks);
        crate::api_spec::conn_paths::lemma_stand(b.paths, c.paths, a.paths);
        Connection::lemma_n9_trans(a, b, c, rand);
        Connection::lemma_calm_trans(a, b, c);
        c.lemma_grew_trans(b, a);
        crate::api_spec::path_heard::lemma_step_trans(a.paths, b.paths, c.paths, crate::api_spec::path_heard::PathWhy::Packet, crate::api_spec::path_heard::PathWhy::Packet, crate::api_spec::path_heard::PathWhy::Packet, now, rand);
    }

    /// Asks path `q` (`challenge_path`) if `go`.
    fn ask_if(&mut self, go: bool, q: PathId, now: u64, rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
            old(self).paths.has(q),
            old(self).chal_used <= 3,
            go ==> old(self).paths.may_ask(q),
            go && crate::path::timed(old(self).paths.path(q)) ==> crate::path::expired(old(self).paths.path(q), now),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            Connection::asks(*old(self), *final(self), now, rand@),
            final(self).wf(),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).chal_used <= old(self).chal_used + 1,
            forall|r: PathId| r != q ==> #[trigger] final(self).paths.path(r) == old(self).paths.path(r),
            !go ==> *final(self) == *old(self),
            old(self).chal_used <= final(self).chal_used,
            Connection::probes_kept(*old(self), *final(self)),
            go ==> final(self).paths.path(q).owed && !(final(self).paths.path(q).state is Unvalidated),
    {
        if go {
            self.challenge_path(q, now, rand);
        } else {
            proof { self.lemma_calm_same(now, rand@); }
        }
        proof { reveal(Connection::asks); }
    }

    /// `challenge_path`'s relations where nothing is asked.
    pub(super) proof fn lemma_calm_same(&self, now: u64, rand: Seq<u8>)
        ensures
            crate::api_spec::conn_paths::paths_stand(self.paths, self.paths),
            Connection::rx_calm(*self, *self),
            Connection::n9_from(*self, *self, rand),
            self.amp_grew(*self),
            self.frames_kept(*self),
            Connection::rs_kept(*self, *self),
            crate::api_spec::path_heard::paths_step(self.paths, self.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand),
    {
        self.lemma_grew_same(*self);
        assert(crate::api_spec::conn_paths::homes_stand(self.paths, self.paths)) by { reveal(crate::api_spec::conn_paths::homes_stand); }
        crate::api_spec::path_heard::lemma_step_same(self.paths, self.paths, crate::api_spec::path_heard::PathWhy::Packet, now, rand);
    }

    /// RFC 9000 §9.3, §9.3.3 after a move from `before`: a challenge to it is owed or out, and the active path's validation
    /// is underway or done.
    pub(super) open(super) spec fn asked(&self, before: PathId) -> bool {
        crate::api_spec::conn_paths::paths_asked(self.paths, before, self.now)
    }

    /// A datagram's step from `o` that moved the connection, left open, left both paths asked.
    pub(super) open(super) spec fn moved_asked(o: Connection, c: Connection) -> bool {
        o.phase_spec() is Open && c.phase_spec() is Open && c.paths.active_spec() != o.paths.active_spec() ==> c.asked(o.paths.active_spec())
    }

    /// `self` is `o` with path `path`, which holds a DCID, made active.
    pub(super) proof fn lemma_active_set(&self, o: Connection, path: PathId)
        requires
            o.wf(),
            !o.pend@.stranding,
            !o.closed_spec(),
            self.pend == o.pend,
            o.paths.path(path).dcid is Some,
            self.paths.wf(),
            self.paths.active_spec() == path,
            self.paths.ids() == o.paths.ids(),
            self.paths.retired_spec() == o.paths.retired_spec(),
            forall|q: PathId| #[trigger] self.paths.path(q) == o.paths.path(q),
            self.out_log@ == o.out_log@,
            self.peer_cids == o.peer_cids,
            self.closed_spec() == o.closed_spec(),
            self.hs_path == o.hs_path,
            self.ids == o.ids,
            self.wf_parts(),
            self.wf_streams(),
            self.wf_pn(),
        ensures
            self.wf_amp(),
            self.wf_log_paths(),
            self.wf_dcids(),
            self.wf_hist(),
            self.rs == o.rs && self.recv_h == o.recv_h ==> self.wf_epoch(),
    {
        reveal(parts::wf_dcids);
        self.lemma_active_set_rest(o, path);
        assert forall|q: PathId| #[trigger] self.paths.has(q) implies (self.paths.path(q).dcid matches Some(c)
            ==> used_cid(self.peer_cids.entries(), c)) by {
            assert(o.paths.has(q));
        }
    }

    /// `lemma_active_set` while a path may still hold a retired CID (`wf_rest`).
    pub(super) proof fn lemma_active_set_rest(&self, o: Connection, path: PathId)
        requires
            o.wf_rest(),
            o.paths.path(path).dcid is Some,
            self.paths.wf(),
            self.paths.active_spec() == path,
            self.paths.ids() == o.paths.ids(),
            self.paths.retired_spec() == o.paths.retired_spec(),
            forall|q: PathId| #[trigger] self.paths.path(q) == o.paths.path(q),
            self.out_log@ == o.out_log@,
            self.peer_cids == o.peer_cids,
            self.closed_spec() == o.closed_spec(),
            self.hs_path == o.hs_path,
            self.ids == o.ids,
            self.wf_parts(),
            self.wf_streams(),
            self.wf_pn(),
        ensures
            self.wf_amp(),
            self.wf_log_paths(),
            self.wf_hist(),
            self.rs == o.rs && self.recv_h == o.recv_h ==> self.wf_epoch(),
    {
        reveal(parts::wf_amp); reveal(parts::wf_log_paths);
        assert(super::hist::hist_kept(o.paths, self.paths));
        super::hist::lemma_proof_same(o.paths, self.paths, o.hs_path);
        assert(o.paths.has(o.hs_path)) by { reveal(parts::wf_parts); }
        self.lemma_hist_same(o);
        assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_held(self.paths, #[trigger] self.out_log@[i]) by {
            assert(super::hist::dgram_held(o.paths, self.out_log@[i]));
            assert forall|j: int| 0 <= j < self.out_log@[i].packets.len() implies crate::api_spec::cid_hist::cid_held(self.paths,
                self.out_log@[i].path, (#[trigger] self.out_log@[i].packets[j]).dcid) by {
                assert(crate::api_spec::cid_hist::cid_held(o.paths, self.out_log@[i].path, self.out_log@[i].packets[j].dcid));
            }
        }
        if self.rs == o.rs && self.recv_h == o.recv_h {
            Connection::lemma_epoch_kept(o, *self);
        }
        assert forall|q: PathId| #[trigger] self.paths.ever(q) implies amp_ok(self.paths.amp_trace(q))
            && sent_entries(self.paths.amp_trace(q)) == log_sends(self.out_log@, q)
            && crate::api_spec::p6::resp_ok(self.out_log@, self.paths.path(q), q) by {
            assert(o.paths.ever(q));
        }
        assert forall|i: int| 0 <= i < self.out_log@.len() implies #[trigger] self.paths.ever(self.out_log@[i].path) by {
            assert(o.paths.ever(self.out_log@[i].path));
        }
    }

    /// A frame handler that touched no stream, no event and no CID update, and `local_cids` at most in its pending
    /// frames: `wf_ev` and `wf_cidq` kept (stated once, for the rlimit).
    proof fn lemma_parts_kept(o: Connection, c: Connection)
        requires
            o.wf_ev(),
            o.wf_cidq(),
            c.streams == o.streams,
            c.dead == o.dead,
            c.events == o.events,
            c.peer_tp == o.peer_tp,
            c.cid_updates == o.cid_updates,
            c.tokens_registered == o.tokens_registered,
            c.live_i == o.live_i,
            c.recv_h == o.recv_h,
            c.ids == o.ids,
            Connection::n9_marks(o, c),
            Connection::ids_left(o, c),
            c.local_cids.next_seq_spec() == o.local_cids.next_seq_spec(),
            c.local_cids.active_spec() == o.local_cids.active_spec(),
        ensures
            c.wf_ev(),
            c.wf_cidq(),
    {
        reveal(parts::wf_cidq);
    }

}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {

    /// A non-stream, non-CRYPTO frame's ack (`on_acked_other_b`, `on_acked_other_rec_b`): `hs_done`, `peer_cids` (its
    /// entries kept) and `pend` moved, every other field kept: `wf` (split for the rlimit, as `lemma_acked_stream_wf`).
    proof fn lemma_acked_other_wf(o: Connection, c: Connection, k: PacketKind, f: SpecFrame)
        requires
            o.wf(),
            !is_stream_layer_frame(f),
            !(f is Crypto),
            piece_of(f) matches Some(key) ==> pend_of(o.pend@, k).count(key) > 0,
            c == (Connection { hs_done: c.hs_done, peer_cids: c.peer_cids, pend: c.pend, ..o }),
            o.tx_open() ==> c.tx_open(),
            c.pend@ == pend_with(o.pend@, k, pend_of(o.pend@, k).sub(ms_of(piece_of(f)))),
            c.peer_cids.wf(),
            c.peer_cids.entries() == o.peer_cids.entries(),
            c.peer_cids.current_spec() == o.peer_cids.current_spec(),
            Connection::ids_left(o, c),
        ensures
            c.wf(),
            c.rx_measure() <= o.rx_measure(),
    {
        reveal(parts::wf_parts); reveal(parts::wf_dcids);
        Connection::lemma_report_conn(o, c, k, f, c.pend@);
        Connection::lemma_parts_kept(o, c);
        assert(c.wf_pn()) by {
            reveal(parts::wf_pn);
            assert(o.wf_pn());
        }
        Connection::lemma_rx_measure_le(o, c);
    }

    /// A non-stream, non-CRYPTO frame's loss (`lost_other_b`, `lost_other_rec_b`): `hs_done`, `peer_cids` (its entries
    /// kept), `local_cids` (its CIDs kept) and `pend` moved, every other field kept: `wf` (split for the rlimit, as
    /// `lemma_acked_other_wf`).
    proof fn lemma_lost_other_wf(o: Connection, c: Connection, k: PacketKind, f: SpecFrame)
        requires
            o.wf(),
            !is_stream_layer_frame(f),
            !(f is Crypto),
            piece_of(f) matches Some(key) ==> pend_of(o.pend@, k).count(key) > 0,
            c == (Connection { hs_done: c.hs_done, peer_cids: c.peer_cids, local_cids: c.local_cids, pend: c.pend, ..o }),
            o.tx_open() ==> c.tx_open(),
            c.pend@ == pend_with(o.pend@, k, pend_of(o.pend@, k).sub(ms_of(piece_of(f)))),
            c.peer_cids.wf(),
            c.peer_cids.entries() == o.peer_cids.entries(),
            c.peer_cids.current_spec() == o.peer_cids.current_spec(),
            Connection::ids_left(o, c),
            c.local_cids.wf(),
            c.local_cids.active_spec() == o.local_cids.active_spec(),
            c.local_cids.ever_spec() == o.local_cids.ever_spec(),
            c.local_cids.reset_key_spec() == o.local_cids.reset_key_spec(),
            c.local_cids.next_seq_spec() == o.local_cids.next_seq_spec(),
            c.local_cids.max_sent_spec() == o.local_cids.max_sent_spec(),
        ensures
            c.wf(),
            c.rx_measure() <= o.rx_measure(),
    {
        reveal(parts::wf_parts); reveal(parts::wf_dcids);
        crate::api_spec::ids_held::lemma_allowed_less(o.local_cids, c.local_cids, c.peer_tp);
        Connection::lemma_report_conn(o, c, k, f, c.pend@);
        Connection::lemma_parts_kept(o, c);
        assert(c.wf_pn()) by {
            reveal(parts::wf_pn);
            assert(o.wf_pn());
        }
        Connection::lemma_rx_measure_le(o, c);
    }

}

/// One sending-part worker call of a well-formed part is at most `c_ack_part()` (heights at most 126).
proof fn lemma_part_op_le(p: SendStream)
    requires
        p.wf(),
    ensures
        c_ss1() * (p.ht() + 1) + c_ss2() * crate::ranges::MAX_FLUSH <= c_ack_part(),
{
    p.lemma_ht_le();
    assert(c_ss1() * (p.ht() + 1) <= c_ss1() * 127) by (nonlinear_arith)
        requires
            p.ht() <= 126,
    ;
}

/// `SendStream::on_data_acked_b` within `c_ack_part()` (its height bound applied apart, for the rlimit).
fn part_acked_b(p: &mut SendStream, off: u64, len: u64, fin: bool, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(p).wf(),
        // A live space's CRYPTO data is never reset.
        !(old(p).state() is ResetSent),
        !is_reset(old(p).state()) && len > 0 ==> old(p).in_flight(off, len),
        old(bud).n() >= c_ack_part(),
    ensures
        final(bud).asked() <= old(bud).asked() + 3 * byteq::avl::node_bytes::<u64>(),
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
        forall|o: nat| #[trigger] final(p).ackd(o) ==> old(p).ackd(o) || off <= o < off + len,
        final(p).wf(),
        final(p).cap_spec() == old(p).cap_spec(),
        final(p).buffered_spec() <= old(p).buffered_spec(),
        final(p).held_spec() <= old(p).held_spec(),
        send_step_ok(old(p).state(), final(p).state()),
        final(p).all_written() == old(p).all_written(),
        final(p).fin_written_spec() == old(p).fin_written_spec(),
        final(p).sent_end_spec() == old(p).sent_end_spec(),
        final(p).max_spec() == old(p).max_spec(),
        final(p).reset_spec() == old(p).reset_spec(),
        final(p).pending_reset_spec() == old(p).pending_reset_spec(),
        final(p).acked_base_spec() >= old(p).acked_base_spec(),
        old(p).state() is DataSent ==> (final(p).state() is DataRecvd <==> (
            final(p).acked_base_spec() == final(p).all_written().len()
            && final(p).fin_acked_spec())),
        !(old(p).state() is DataSent) ==> final(p).state() == old(p).state(),
        (no_data(old(p).state()) || old(p).state() is Ready)
            ==> *final(p) == *old(p),
        final(p).flush_point() == old(p).flush_point(),
        len > 0 && (old(p).state() is Send || old(p).state() is DataSent) && old(p).in_flight(off, len)
            ==> final(p).flight_spec() == old(p).flight_spec().remove((off, (off + len) as u64)),
        len > 0 && !old(p).in_flight(off, len) ==> final(p).flight_spec() == old(p).flight_spec()
            && final(p).ranges_held() == old(p).ranges_held() && final(p).state() == old(p).state()
            && final(p).acked_base_spec() == old(p).acked_base_spec(),
        len == 0 ==> final(p).flight_spec() == old(p).flight_spec(),
        final(p).ranges_held() <= old(p).ranges_held(),
        old(bud).n() - final(bud).n() <= c_ack_part(),
{
    proof {
        lemma_part_op_le(*p);
    }
    p.on_data_acked_b(off, len, fin, Tracked(bud));
}


/// `SendStream::on_data_lost_b` within `c_ack_part()` (its height bound applied apart, as `part_acked_b`).
fn part_lost_b(p: &mut SendStream, off: u64, len: u64, fin: bool, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(p).wf(),
        // A live space's CRYPTO data is never reset.
        !(old(p).state() is ResetSent),
        !is_reset(old(p).state()) && len > 0 ==> old(p).in_flight(off, len),
        old(bud).n() >= c_ack_part(),
    ensures
        final(bud).asked() <= old(bud).asked() + 2 * byteq::avl::node_bytes::<u64>(),
        final(p).cap_spec() == old(p).cap_spec(),
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
        forall|o: nat| #[trigger] final(p).ackd(o) ==> old(p).ackd(o),
        final(p).wf(),
        final(p).buffered_spec() <= old(p).buffered_spec(),
        final(p).held_spec() <= old(p).held_spec(),
        final(p).state() == old(p).state(),
        final(p).all_written() == old(p).all_written(),
        final(p).fin_written_spec() == old(p).fin_written_spec(),
        final(p).sent_end_spec() == old(p).sent_end_spec(),
        final(p).max_spec() == old(p).max_spec(),
        final(p).reset_spec() == old(p).reset_spec(),
        final(p).pending_reset_spec() == old(p).pending_reset_spec(),
        final(p).acked_base_spec() == old(p).acked_base_spec(),
        (no_data(old(p).state()) || old(p).state() is Ready)
            ==> *final(p) == *old(p),
        final(p).flush_point() == old(p).flush_point(),
        len > 0 && (old(p).state() is Send || old(p).state() is DataSent) && old(p).in_flight(off, len)
            ==> final(p).flight_spec() == old(p).flight_spec().remove((off, (off + len) as u64)),
        len > 0 && !old(p).in_flight(off, len) ==> final(p).flight_spec() == old(p).flight_spec()
            && final(p).ranges_held() == old(p).ranges_held() && final(p).state() == old(p).state()
            && final(p).acked_base_spec() == old(p).acked_base_spec(),
        len == 0 ==> final(p).flight_spec() == old(p).flight_spec(),
        final(p).ranges_held() <= old(p).ranges_held(),
        old(bud).n() - final(bud).n() <= c_ack_part(),
{
    proof {
        lemma_part_op_le(*p);
    }
    p.on_data_lost_b(off, len, fin, Tracked(bud));
}



// ---- QC6-CUT: the handlers on a record's descriptor (`RecFrame`), what the pump reports: twins of the `_b` handlers above.
impl Connection {
    /// What reporting one record descriptor writes: the streams, the CRYPTO send contexts, the HANDSHAKE_DONE state,
    /// the connection-ID tables and `pend`; every other field is as it was (the frame `backlog_step` keeps), and the
    /// 1-RTT level that may send stays open.
    #[verifier::opaque]
    pub(super) open(super) spec fn rec_kept(o: Connection, c: Connection) -> bool {
        &&& Connection::ids_left(o, c)
        &&& done_kept(o.hs_done, c.hs_done)
        &&& c.local_cids.reset_key_spec() == o.local_cids.reset_key_spec()
        &&& c.local_cids.ever_spec() == o.local_cids.ever_spec()
        // An acknowledged or lost RETIRE_CONNECTION_ID touches the retirements alone.
        &&& c.peer_cids.entries() == o.peer_cids.entries()
        &&& c == (Connection {
            streams: c.streams,
            ctx_i: c.ctx_i,
            ctx_h: c.ctx_h,
            hs_done: c.hs_done,
            peer_cids: c.peer_cids,
            local_cids: c.local_cids,
            pend: c.pend,
            ..o
        })
        &&& o.tx_open() ==> c.tx_open()
        &&& c.written_same(o)
    }

    /// `ids_lost_one` from the two queues' own handlers.
    proof fn lemma_lost_ids(p: PeerCids, l: LocalCids, f: RecFrame, p2: PeerCids, l2: LocalCids)
        requires
            p.wf(),
            p2.acked() == p.acked(),
            l2.active_spec() == l.active_spec(),
            f matches RecFrame::RetireConnectionId(s) ==> if p.retire_unacked_spec().contains(s) {
                &&& crate::cid::owed_again(p.retire_pending_spec(), p2.retire_pending_spec(), s)
                &&& exists|i: int|
                    0 <= i < p.retire_unacked_spec().len() && #[trigger] p.retire_unacked_spec()[i] == s && p2.retire_unacked_spec()
                        == p.retire_unacked_spec().remove(i)
            } else {
                p2.retire_pending_spec() == p.retire_pending_spec() && p2.retire_unacked_spec() == p.retire_unacked_spec()
            },
            !(f is RetireConnectionId) ==> p2 == p,
            f matches RecFrame::NewConnectionId { seq } ==> l2.pending_spec() == if seq != 0 && local_has_seq(l.active_spec(), seq)
                && !l.pending_spec().contains(seq) {
                l.pending_spec().push(seq)
            } else {
                l.pending_spec()
            },
            !(f is NewConnectionId) ==> l2 == l,
        ensures
            super::ids_lost_one(p, l, f, p2, l2),
    {
        reveal(super::ids_lost_one);
        if let RecFrame::RetireConnectionId(s) = f {
            p.lemma_unacked_less(p2, s);
            let (a, u) = (p.retire_pending_spec(), p.retire_unacked_spec());
            if u.contains(s) {
                crate::cid::lemma_owed_again(a, p2.retire_pending_spec(), s);
                let i = choose|i: int| 0 <= i < u.len() && #[trigger] u[i] == s && p2.retire_unacked_spec() == u.remove(i);
                let w = u.remove(i);
                assert forall|x: u64| #[trigger] u.contains(x) implies p2.retire_queued(x) by {
                    let n = choose|n: int| 0 <= n < u.len() && u[n] == x;
                    if n < i {
                        assert(w[n] == x);
                    } else if n > i {
                        assert(w[n - 1] == x);
                    }
                }
            }
        }
        if let RecFrame::NewConnectionId { seq } = f {
            let a = l.pending_spec();
            let b = a.push(seq);
            assert(b[a.len() as int] == seq);
            assert forall|x: u64| #[trigger] a.contains(x) implies b.contains(x) by {
                let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
                assert(b[i] == x);
            }
        }
    }

    /// `rec_kept` leaves `rs` as it was.
    pub(super) proof fn lemma_rec_kept_rs(o: Connection, c: Connection)
        requires
            Connection::rec_kept(o, c),
        ensures
            c.rs == o.rs,
            done_kept(o.hs_done, c.hs_done),
            Connection::rs_kept(o, c),
    {
        reveal(Connection::rec_kept);
    }

    /// `rec_kept` composes.
    pub(super) proof fn lemma_rec_kept_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::rec_kept(a, b),
            Connection::rec_kept(b, c),
        ensures
            Connection::rec_kept(a, c),
    {
        reveal(Connection::rec_kept);
    }

    /// Frame `d` reported to the streams, if there are any.
    proof fn lemma_told_one(o: Connection, lost: bool, d: RecFrame, c: Connection)
        requires
            o.streams is None ==> c.streams is None,
            super::streams_tidy(o.streams, c.streams),
            (o.streams, c.streams) matches (Some(a), Some(b)) ==> b.marks_spec() == if lost { a.marks_spec().lost(d) } else { a.marks_spec().acked(d) },
        ensures
            super::told_to(o.streams, lost, seq![d], 1, c.streams),
    {
        if let (Some(a), Some(b)) = (o.streams, c.streams) {
            super::lemma_told_to_one(a, lost, d, b);
        } else {
            reveal(super::told_to);
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_acked_stream_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            is_stream_layer_frame(frame_of_desc(*d)),
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part() + c_gc(),
        ensures
            final(bud).asked() <= old(bud).asked() + crate::streams::frame_ask(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            super::told_to(old(self).streams, false, seq![*d], 1, final(self).streams),
            final(self).events == old(self).events,
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d))))),
            final(self).hs_done == (if frame_of_desc(*d) is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(frame_of_desc(*d) is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            frame_of_desc(*d) is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            frame_of_desc(*d) is RetireConnectionId ==> final(self).peer_cids.evict_pending_spec() == old(
                self,
            ).peer_cids.evict_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).n_live() <= old(self).n_live(),
            old(bud).n() - final(bud).n() <= c_ack_part() + (old(self).n_live() - final(self).n_live()) * c_gc(),
    {
        proof { reveal(Connection::rec_kept); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let _ = k;  // the space, read by the proof only
        proof {
            Connection::lemma_report_held(*old(self), k, frame_of_desc(*d));
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d)))));
        if let Some(s) = &mut self.streams {
            proof {
                lemma_ack_cost_le(*s, frame_of_desc(*d));
            }
            s.on_desc_acked_b(d, Tracked(bud));
        }
        proof {
            Connection::lemma_report_conn(*old(self), *self, k, frame_of_desc(*d), np);
            Connection::lemma_ev_quiet(*old(self), *self);
            Connection::lemma_quiet_tidy(*old(self), *self);
            Connection::lemma_told_one(*old(self), false, *d, *self);
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
    }

    pub(super) fn on_acked_frame_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            piece_heard(old(self).rs.ld(), sp(k) as int, *d),
            old(bud).n() >= c_ack_part() + c_gc(),
        ensures
            super::ids_acked_one(old(self).peer_cids, *d, final(self).peer_cids),
            final(bud).asked() <= old(bud).asked() + crate::streams::frame_ask(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            super::told_to(old(self).streams, false, seq![*d], 1, final(self).streams),
            final(self).events == old(self).events,
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d))))),
            final(self).hs_done == (if frame_of_desc(*d) is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(frame_of_desc(*d) is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            frame_of_desc(*d) is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            frame_of_desc(*d) is RetireConnectionId ==> final(self).peer_cids.evict_pending_spec() == old(
                self,
            ).peer_cids.evict_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).n_live() <= old(self).n_live(),
            old(bud).n() - final(bud).n() <= c_ack_part() + (old(self).n_live() - final(self).n_live()) * c_gc(),
    {
        proof { reveal(super::ids_acked_one); crate::rec_frames::lemma_fd_tags(*d); }
        match d {
            RecFrame::ResetStream { .. }
            | RecFrame::StopSending { .. }
            | RecFrame::Stream { .. }
            | RecFrame::MaxData(_)
            | RecFrame::MaxStreamData { .. }
            | RecFrame::MaxStreams { .. }
            | RecFrame::DataBlocked(_)
            | RecFrame::StreamDataBlocked { .. }
            | RecFrame::StreamsBlocked { .. } => {
                self.on_acked_stream_rec_b(k, d, Tracked(bud));
            },
            _ => {
                self.on_acked_other_rec_b(k, d, Tracked(bud));
                proof { super::lemma_told_to_other(self.streams, false, *d); }
            },
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_acked_other_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !is_stream_layer_frame(frame_of_desc(*d)),
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            piece_heard(old(self).rs.ld(), sp(k) as int, *d),
            old(bud).n() >= c_ack_part(),
        ensures
            super::ids_acked_one(old(self).peer_cids, *d, final(self).peer_cids),
            final(bud).asked() <= old(bud).asked() + 3 * byteq::avl::node_bytes::<u64>(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d))))),
            final(self).hs_done == (if frame_of_desc(*d) is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(frame_of_desc(*d) is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            frame_of_desc(*d) is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            frame_of_desc(*d) is RetireConnectionId ==> final(self).peer_cids.evict_pending_spec() == old(
                self,
            ).peer_cids.evict_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).streams == old(self).streams,
            // The CRYPTO context's set update (`on_data_acked_b`), one sending-part worker call (L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
        proof { reveal(super::ids_acked_one); }
        proof { reveal(Connection::rec_kept); }
        proof { crate::rec_frames::lemma_fd_tags(*d); }
        if let RecFrame::Crypto { .. } = d {
            return self.acked_crypto_rec_b(k, d, Tracked(bud));
        }
        if let RecFrame::RetireConnectionId(_) = d {
            return self.acked_retire_rec_b(k, d, Tracked(bud));
        }
        proof {
            Connection::lemma_report_held(*old(self), k, frame_of_desc(*d));
        }
        proof {
            assert(old(self).peer_cids.wf()) by { reveal(parts::wf_parts); }
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d)))));
        if let RecFrame::HandshakeDone = d {
            self.hs_done = HsDone::Acked;
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_acked_other_wf(*old(self), *self, k, frame_of_desc(*d));
        }
    }

    /// `on_acked_other_rec_b` on a RETIRE_CONNECTION_ID frame (split from it for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn acked_retire_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !is_stream_layer_frame(frame_of_desc(*d)),
            frame_of_desc(*d) is RetireConnectionId,
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part(),
        ensures
            super::ids_acked_one(old(self).peer_cids, *d, final(self).peer_cids),
            final(bud).asked() <= old(bud).asked(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d))))),
            final(self).hs_done == (if frame_of_desc(*d) is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(frame_of_desc(*d) is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            frame_of_desc(*d) is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            frame_of_desc(*d) is RetireConnectionId ==> final(self).peer_cids.evict_pending_spec() == old(
                self,
            ).peer_cids.evict_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).streams == old(self).streams,
            // The retire list's scan and shift (`PeerCids::retire_acked`).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
        proof { reveal(super::ids_acked_one); }
        proof { reveal(Connection::rec_kept); }
        proof { crate::rec_frames::lemma_fd_tags(*d); }
        proof { crate::streams::lemma_map_costs(); }
        proof {
            Connection::lemma_report_held(*old(self), k, frame_of_desc(*d));
        }
        proof {
            assert(old(self).peer_cids.wf()) by { reveal(parts::wf_parts); }
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d)))));
        if let RecFrame::RetireConnectionId(s) = d {
            self.peer_cids.retire_acked(*s, Tracked(bud));
            proof {
                old(self).peer_cids.lemma_unacked_less(self.peer_cids, *s);
            }
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_acked_other_wf(*old(self), *self, k, frame_of_desc(*d));
        }
    }

    /// `on_acked_other_rec_b` on a CRYPTO frame (split from it for the rlimit: no `wf_dcids` reveal here).
    #[verifier::spinoff_prover]
    pub(super) fn acked_crypto_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !is_stream_layer_frame(frame_of_desc(*d)),
            frame_of_desc(*d) is Crypto,
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            piece_heard(old(self).rs.ld(), sp(k) as int, *d),
            old(bud).n() >= c_ack_part(),
        ensures
            final(bud).asked() <= old(bud).asked() + 3 * byteq::avl::node_bytes::<u64>(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d))))),
            final(self).hs_done == (if frame_of_desc(*d) is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(frame_of_desc(*d) is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            frame_of_desc(*d) is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            frame_of_desc(*d) is RetireConnectionId ==> final(self).peer_cids.evict_pending_spec() == old(
                self,
            ).peer_cids.evict_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).streams == old(self).streams,
            // The CRYPTO context's set update (`on_data_acked_b`), one sending-part worker call (L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
        hide(Connection::rx_measure);
        proof { reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, frame_of_desc(*d));
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d)))));
        match d {
            RecFrame::Crypto { off: offset, len } => match k {
                PacketKind::Initial => {
                    let ghost c = self.ctx_i;
                    proof {
                        lemma_ctx_both(*old(self));
                        lemma_ctx_done(c, self.live_i);
                        c.lemma_wf();
                    }
                    part_acked_b(&mut self.ctx_i, *offset, *len as u64, false, Tracked(bud));
                    proof {
                        // A discarded space's context is terminal: the ACK leaves it as it was.
                        if !self.live_i {
                            assert(self.ctx_i == c);
                        }
                        lemma_ctx_done(self.ctx_i, self.live_i);
                        lemma_ctx_both(*self);
                    }
                },
                PacketKind::Handshake => {
                    let ghost c = self.ctx_h;
                    proof {
                        lemma_ctx_both(*old(self));
                        lemma_ctx_done(c, self.live_h);
                        c.lemma_wf();
                    }
                    part_acked_b(&mut self.ctx_h, *offset, *len as u64, false, Tracked(bud));
                    proof {
                        if !self.live_h {
                            assert(self.ctx_h == c);
                        }
                        lemma_ctx_done(self.ctx_h, self.live_h);
                        lemma_ctx_both(*self);
                    }
                },
                PacketKind::OneRtt => {},
            },
            _ => {},
        }
        proof {
            Connection::lemma_report_conn(*old(self), *self, k, frame_of_desc(*d), np);
        }
        proof {
            if let RecFrame::Crypto { off, len } = *d {
                if crypt(old(self).ctx_i, old(self).ctx_h, self.rs.ld()) {
                    reveal(piece_heard);
                    lemma_crypt_took(
                        old(self).ctx_i,
                        old(self).ctx_h,
                        self.rs.ld(),
                        self.ctx_i,
                        self.ctx_h,
                        sp(k) as int,
                        off as nat,
                        (off + len) as nat,
                    );
                }
            }
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
        proof {
            assert(Connection::rec_kept(*old(self), *self)) by { reveal(Connection::rec_kept); }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_lost_frame_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part(),
        ensures
            super::ids_lost_one(old(self).peer_cids, old(self).local_cids, *d, final(self).peer_cids, final(self).local_cids),
            final(bud).asked() <= old(bud).asked() + crate::streams::frame_ask(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            super::told_to(old(self).streams, true, seq![*d], 1, final(self).streams),
            final(self).events == old(self).events,
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d))))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if frame_of_desc(*d) is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(frame_of_desc(*d) is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            frame_of_desc(*d) matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> crate::cid::owed_again(old(self).peer_cids.retire_pending_spec(), final(self).peer_cids.retire_pending_spec(), s),
            // RFC 9000 §13.3, for one retired with an evicted path.
            frame_of_desc(*d) matches SpecFrame::RetireConnectionId(s) ==> !old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) && old(self).peer_cids.evict_unacked_spec().contains(s) ==> final(self).peer_cids.evict_pending_spec() == old(
                self,
            ).peer_cids.evict_pending_spec().push(s),
            !(frame_of_desc(*d) is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            frame_of_desc(*d) matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            // A CID list's scan, shift and push (`LocalCids::on_frame_lost`, `PeerCids::retire_lost`).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
        proof { reveal(super::ids_lost_one); crate::rec_frames::lemma_fd_tags(*d); }
        match d {
            RecFrame::ResetStream { .. }
            | RecFrame::StopSending { .. }
            | RecFrame::Stream { .. }
            | RecFrame::MaxData(_)
            | RecFrame::MaxStreamData { .. }
            | RecFrame::MaxStreams { .. }
            | RecFrame::DataBlocked(_)
            | RecFrame::StreamDataBlocked { .. }
            | RecFrame::StreamsBlocked { .. } => self.lost_stream_rec_b(k, d, Tracked(bud)),
            RecFrame::Crypto { .. } => {
                self.lost_crypto_rec_b(k, d, Tracked(bud));
                proof { super::lemma_told_to_other(self.streams, true, *d); }
            },
            _ => {
                self.lost_other_rec_b(k, d, Tracked(bud));
                proof { super::lemma_told_to_other(self.streams, true, *d); }
            },
        }
    }

    /// `on_lost_frame_rec_b` on a stream-layer frame (split for the rlimit, as `on_acked_stream_rec_b`).
    #[verifier::spinoff_prover]
    pub(super) fn lost_stream_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            is_stream_layer_frame(frame_of_desc(*d)),
            old(bud).n() >= c_ack_part(),
        ensures
            final(bud).asked() <= old(bud).asked() + crate::streams::frame_ask(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            super::told_to(old(self).streams, true, seq![*d], 1, final(self).streams),
            final(self).events == old(self).events,
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d))))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if frame_of_desc(*d) is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(frame_of_desc(*d) is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            frame_of_desc(*d) matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> crate::cid::owed_again(old(self).peer_cids.retire_pending_spec(), final(self).peer_cids.retire_pending_spec(), s),
            // RFC 9000 §13.3, for one retired with an evicted path.
            frame_of_desc(*d) matches SpecFrame::RetireConnectionId(s) ==> !old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) && old(self).peer_cids.evict_unacked_spec().contains(s) ==> final(self).peer_cids.evict_pending_spec() == old(
                self,
            ).peer_cids.evict_pending_spec().push(s),
            !(frame_of_desc(*d) is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            frame_of_desc(*d) matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            // A CID list's scan, shift and push (`LocalCids::on_frame_lost`, `PeerCids::retire_lost`).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
        proof { reveal(Connection::rec_kept); }
        proof { reveal(parts::wf_pieces); reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, frame_of_desc(*d));
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d)))));
        if let Some(s) = &mut self.streams {
            proof {
                lemma_ack_cost_le(*s, frame_of_desc(*d));
            }
            s.on_desc_lost_b(d, Tracked(bud));
        }
        proof {
            Connection::lemma_report_conn(*old(self), *self, k, frame_of_desc(*d), np);
            Connection::lemma_ev_quiet(*old(self), *self);
            Connection::lemma_quiet_tidy(*old(self), *self);
            Connection::lemma_told_one(*old(self), true, *d, *self);
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
    }

    /// `on_lost_frame_rec_b` on a connection-level frame but CRYPTO (split for the rlimit, as `on_acked_other_rec_b`).
    #[verifier::spinoff_prover]
    pub(super) fn lost_other_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            !is_stream_layer_frame(frame_of_desc(*d)) && !(frame_of_desc(*d) is Crypto),
            old(bud).n() >= c_ack_part(),
        ensures
            super::ids_lost_one(old(self).peer_cids, old(self).local_cids, *d, final(self).peer_cids, final(self).local_cids),
            final(bud).asked() <= old(bud).asked(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d))))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if frame_of_desc(*d) is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(frame_of_desc(*d) is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            frame_of_desc(*d) matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> crate::cid::owed_again(old(self).peer_cids.retire_pending_spec(), final(self).peer_cids.retire_pending_spec(), s),
            // RFC 9000 §13.3, for one retired with an evicted path.
            frame_of_desc(*d) matches SpecFrame::RetireConnectionId(s) ==> !old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) && old(self).peer_cids.evict_unacked_spec().contains(s) ==> final(self).peer_cids.evict_pending_spec() == old(
                self,
            ).peer_cids.evict_pending_spec().push(s),
            !(frame_of_desc(*d) is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            frame_of_desc(*d) matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            // A CID list's scan, shift and push (`LocalCids::on_frame_lost`, `PeerCids::retire_lost`).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
        proof { crate::rec_frames::lemma_fd_tags(*d); reveal(parts::wf_parts); crate::streams::lemma_map_costs(); }
        proof {
            Connection::lemma_report_held(*old(self), k, frame_of_desc(*d));
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d)))));
        match d {
            RecFrame::HandshakeDone => {
                if !matches!(self.hs_done, HsDone::Acked) {
                    self.hs_done = HsDone::Pending;
                }
            },
            RecFrame::NewConnectionId { seq } => self.local_cids.on_frame_lost(*seq, Tracked(bud)),
            RecFrame::RetireConnectionId(s) => self.peer_cids.retire_lost(*s, Tracked(bud)),
            _ => {},
        }
        self.pend = Ghost(np);
        proof {
            // One lost is owed again, behind those owed.
            assert(super::rets_kept(old(self).peer_cids, self.peer_cids)) by {
                let (a, b) = (old(self).peer_cids.retire_pending_spec(), self.peer_cids.retire_pending_spec());
                if let SpecFrame::RetireConnectionId(x) = frame_of_desc(*d) {
                    if old(self).peer_cids.retire_unacked_spec().contains(x) {
                        crate::cid::lemma_owed_again(a, b, x);
                    }
                }
            }
            assert(super::ids_lost_one(old(self).peer_cids, old(self).local_cids, *d, self.peer_cids, self.local_cids)) by {
                Connection::lemma_lost_ids(old(self).peer_cids, old(self).local_cids, *d, self.peer_cids, self.local_cids);
            }
            Connection::lemma_lost_other_wf(*old(self), *self, k, frame_of_desc(*d));
            assert(Connection::rec_kept(*old(self), *self)) by {
                reveal(Connection::rec_kept);
            }
        }
    }

    /// `on_lost_frame_rec_b` on a CRYPTO frame (split as `lost_crypto`).
    #[verifier::spinoff_prover]
    pub(super) fn lost_crypto_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            frame_of_desc(*d) is Crypto,
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part(),
        ensures
            final(bud).asked() <= old(bud).asked() + 3 * byteq::avl::node_bytes::<u64>(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d))))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if frame_of_desc(*d) is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(frame_of_desc(*d) is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            frame_of_desc(*d) matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> crate::cid::owed_again(old(self).peer_cids.retire_pending_spec(), final(self).peer_cids.retire_pending_spec(), s),
            // RFC 9000 §13.3, for one retired with an evicted path.
            frame_of_desc(*d) matches SpecFrame::RetireConnectionId(s) ==> !old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) && old(self).peer_cids.evict_unacked_spec().contains(s) ==> final(self).peer_cids.evict_pending_spec() == old(
                self,
            ).peer_cids.evict_pending_spec().push(s),
            !(frame_of_desc(*d) is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            frame_of_desc(*d) matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            // A CID list's scan, shift and push (`LocalCids::on_frame_lost`, `PeerCids::retire_lost`).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
        // QC6CUT6-R7: `wf_epoch` kept by argument equality, opened only at the end.
        hide(Connection::wf_epoch);
        proof { reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, frame_of_desc(*d));
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d)))));
        if let RecFrame::Crypto { off: offset, len } = d {
            match k {
                PacketKind::Initial => {
                    let ghost c = self.ctx_i;
                    proof {
                        lemma_ctx_both(*old(self));
                        lemma_ctx_done(c, self.live_i);
                        c.lemma_wf();
                    }
                    part_lost_b(&mut self.ctx_i, *offset, *len as u64, false, Tracked(bud));
                    proof {
                        // A discarded space's context is terminal: the loss leaves it as it was.
                        if !self.live_i {
                            assert(self.ctx_i == c);
                        }
                        lemma_ctx_done(self.ctx_i, self.live_i);
                        lemma_ctx_both(*self);
                    }
                },
                PacketKind::Handshake => {
                    let ghost c = self.ctx_h;
                    proof {
                        lemma_ctx_both(*old(self));
                        lemma_ctx_done(c, self.live_h);
                        c.lemma_wf();
                    }
                    part_lost_b(&mut self.ctx_h, *offset, *len as u64, false, Tracked(bud));
                    proof {
                        if !self.live_h {
                            assert(self.ctx_h == c);
                        }
                        lemma_ctx_done(self.ctx_h, self.live_h);
                        lemma_ctx_both(*self);
                    }
                },
                PacketKind::OneRtt => {},
            }
        }
        proof {
            Connection::lemma_report_conn(*old(self), *self, k, frame_of_desc(*d), np);
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
            lemma_grew_refl(self.rs.ld());
            lemma_crypt_step(old(self).ctx_i, old(self).ctx_h, self.rs.ld(), self.ctx_i, self.ctx_h, self.rs.ld());
            assert(self.wf_epoch()) by {
                reveal(Connection::wf_epoch);
                assert(self.rs == old(self).rs && self.paths == old(self).paths);
            }
            assert(Connection::rec_kept(*old(self), *self)) by {
                reveal(Connection::rec_kept);
            }
        }
        proof {
            assert(Connection::rec_kept(*old(self), *self)) by { reveal(Connection::rec_kept); }
        }
    }
}

} // verus!
