//! The peer's connection IDs on the paths (RFC 9000 §9.5).

use super::*;
#[cfg(verus_keep_ghost)]
use crate::rec_frames::frame_of_desc;
use crate::sent::RecFrame;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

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
        &&& self.wf_pieces()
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

    /// §9.5 for two paths.
    pub(super) open(super) spec fn pair_ok(&self, q1: PathId, q2: PathId) -> bool {
        self.paths.path(q1).dcid is Some && self.paths.path(q1).dcid == self.paths.path(q2).dcid
            ==> self.paths.path(q1).peer_used == self.paths.path(q2).peer_used
    }

    pub(super) open(super) spec fn pairs_except(&self, x: PathId) -> bool {
        forall|q1: PathId, q2: PathId|
            #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) && q1 != x && q2 != x
                ==> self.pair_ok(q1, q2)
    }

    /// `wf_dcids` but for "every DCID is active".
    pub(super) open(super) spec fn dcids_weak(&self) -> bool {
        &&& self.paths.path(self.paths.active_spec()).dcid is Some
        &&& self.unused_unheld()
        &&& forall|q1: PathId, q2: PathId|
            #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) ==> self.pair_ok(q1, q2)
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
            forall|q: PathId| #[trigger] self.paths.has(q) ==> self.not_stale(q),
    {
        reveal(parts::wf_dcids);
        let e = self.peer_cids.entries();
        assert forall|q: PathId, i: int|
            #[trigger] self.paths.has(q) && 0 <= i < e.len() && !(#[trigger] e[i]).3 implies self.paths.path(q).dcid
            != Some(e[i].1@) by {
            self.lemma_unused_cid_unheld(i, q);
        }
        assert forall|q1: PathId, q2: PathId| #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) implies self.pair_ok(q1, q2) by {}
        assert forall|q: PathId| #[trigger] self.paths.has(q) implies self.not_stale(q) by {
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
        assert forall|q1: PathId, q2: PathId|
            #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) && q1 != q2
                && self.paths.path(q1).dcid is Some && self.paths.path(q1).dcid == self.paths.path(
                q2,
            ).dcid implies self.paths.path(q1).peer_used == self.paths.path(q2).peer_used by {
            assert(self.pair_ok(q1, q2));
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

    /// `Paths::set_dcid`, keeping everything but `wf_dcids`.
    #[verifier::spinoff_prover]
    pub(super) fn put_dcid(&mut self, q: PathId, d: Option<&[u8]>)
        requires
            old(self).wf_rest(),
            old(self).paths.has(q),
            d matches Some(c) ==> c@.len() <= MAX_CID_LEN,
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            Connection::moved_dcid(*old(self), *final(self)),
            final(self).crypto_same(*old(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).frames_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            kept(old(self).paths, final(self).paths, q),
            final(self).paths.path(q) == (SpecPath {
                dcid: opt_slice_view(d),
                ..old(self).paths.path(q)
            }),
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); reveal(Connection::moved_dcid); }
        let ghost s0 = *self;
        self.paths.set_dcid(q, d);
        proof {
            self.lemma_path_edit(s0, q);
        }
    }

    /// §9.5: `q` takes `d`, which is no unused CID, and which any other path holds only if the peer
    /// used one CID on both (its MAY: the peer used the same CID from a new address).
    #[verifier::spinoff_prover]
    pub(super) fn hold_dcid(&mut self, q: PathId, d: Option<&[u8]>)
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            q == old(self).paths.active_spec() ==> d is Some,
            d matches Some(c) ==> {
                &&& c@.len() <= MAX_CID_LEN
                &&& forall|i: int|
                    0 <= i < old(self).peer_cids.entries().len() && !(
                    #[trigger] old(self).peer_cids.entries()[i]).3 ==> old(
                        self,
                    ).peer_cids.entries()[i].1@ != c@
                &&& forall|r: PathId|
                    #[trigger] old(self).paths.has(r) && r != q && old(self).paths.path(r).dcid == Some(
                        c@,
                    ) ==> old(self).paths.path(r).peer_used == old(self).paths.path(q).peer_used
            },
        ensures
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
                dcid: opt_slice_view(d),
                ..old(self).paths.path(q)
            }),
            final(self).peer_used_kept(*old(self)),
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(Connection::moved_dcid); }
        let ghost s0 = *self;
        self.put_dcid(q, d);
        proof {
            self.lemma_unheld_edit(s0, q);
            assert forall|q1: PathId, q2: PathId| #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) implies self.pair_ok(q1, q2) by {
                assert(s0.paths.has(q1));
                assert(s0.paths.has(q2));
                assert(s0.pair_ok(q1, q2));
            }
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
                (e0[w].0, e0[w].1, e0[w].2, true),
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

    /// `q` takes an unused CID, its own; false, with nothing changed, if there is none.
    #[verifier::spinoff_prover]
    pub(super) fn fresh_dcid(&mut self, q: PathId) -> (r: bool)
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
        ensures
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
            final(self).paths.path(q).state == old(self).paths.path(q).state,
            final(self).paths.path(q).mtu_failed == old(self).paths.path(q).mtu_failed,
            final(self).paths.path(q).challenge == old(self).paths.path(q).challenge,
            final(self).paths.path(q).owed == old(self).paths.path(q).owed,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            !r ==> final(self).paths == old(self).paths && final(self).peer_cids == old(self).peer_cids,
            !r ==> forall|i: int|
                0 <= i < old(self).peer_cids.entries().len() ==> (
                #[trigger] old(self).peer_cids.entries()[i]).3,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(Connection::moved_dcid); }
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        match self.peer_cids.use_next() {
            None => false,
            Some(c) => {
                proof {
                    self.lemma_marked(s0, c@);
                }
                self.hold_dcid(q, Some(c.as_slice()));
                true
            },
        }
    }

    // The spin bit is one value per connection (quinn's practice), redrawn only when the active path's DCID changes
    // (`rewrite_all`), never for a new path's CID: §17.4's RECOMMENDED random value per CID, with no flip on the
    // active path from another path's assignment.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
    //# more than one destination address.
    /// Gives `q`, if it has none, the active path's DCID if the peer used one CID on both (§9.5
    /// MAY, NAT rebinding), else an unused CID. With neither it stays None: nothing is sent to `q`.
    #[verifier::spinoff_prover]
    pub(super) fn assign_dcid(&mut self, q: PathId, _rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
            old(self).paths.has(q),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).peer_used_kept(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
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
        if opt_eq(self.paths.peer_used(q), self.paths.peer_used(a)) {
            let d = self.active_dcid(a);
            self.hold_dcid(q, Some(d.as_slice()));
            proof {
                assert(s0.not_stale(a));
            }
        } else {
            self.fresh_dcid(q);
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
    #[verifier::spinoff_prover]
    pub(super) fn assign_owed(&mut self, rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let n = self.paths.len();
        let mut i: usize = 0;
        while i < n
            invariant
                Connection::n9_kept(*old(self), *self),
                self.streams == old(self).streams,
                self.events == old(self).events,
                self.budgeted() == old(self).budgeted(),
                Connection::rs_kept(*old(self), *self),
                self.amp_grew(*old(self)),
                self.wf(),
                self.frames_kept(*old(self)),
                n == self.paths.ids().len(),
                i <= n,
                Connection::rx_quiet(*old(self), *self),
            decreases n - i,
        {
            proof { reveal(parts::wf_parts); }
            let q = self.path_at(i);
            if self.paths.dcid(q).is_none() && (self.paths.has_response(q) || self.paths.challenge_owed(q)) {
                let ghost sq = *self;
                self.assign_dcid(q, rand);
                proof { Connection::lemma_rx_quiet_trans(*old(self), sq, *self); }
            }
            i += 1;
        }
    }

    /// A copy of the DCID of the active path `a`, to hand to another path: no unused CID, and
    /// §9.5's pair rule makes every holder agree with `a`.
    #[verifier::spinoff_prover]
    pub(super) fn active_dcid(&self, a: PathId) -> (d: Vec<u8>)
        requires
            self.wf_rest(),
            self.dcids_weak(),
            a == self.paths.active_spec(),
        ensures
            self.paths.path(a).dcid == Some(d@),
            d@.len() <= MAX_CID_LEN,
            forall|i: int|
                0 <= i < self.peer_cids.entries().len() && !(#[trigger] self.peer_cids.entries()[i]).3
                    ==> self.peer_cids.entries()[i].1@ != d@,
            forall|r: PathId|
                #[trigger] self.paths.has(r) && self.paths.path(r).dcid == Some(d@)
                    ==> self.paths.path(r).peer_used == self.paths.path(a).peer_used,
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
            assert forall|r: PathId| #[trigger]
                self.paths.has(r) && self.paths.path(r).dcid == Some(d@) implies self.paths.path(r).peer_used
                == self.paths.path(a).peer_used by {
                assert(self.pair_ok(r, a));
            }
        }
        d
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
    //# more than one destination address.
    /// Only pairs with `path` can break §9.5; each is split by clearing its non-active member,
    /// which `assign_dcid` re-assigns later. At most `MAX_PATHS` steps.
    #[verifier::spinoff_prover]
    pub(super) fn repair_pairs(&mut self, path: PathId)
        requires
            old(self).wf_rest(),
            old(self).paths.path(old(self).paths.active_spec()).dcid is Some,
            old(self).unused_unheld(),
            old(self).pairs_except(path),
            old(self).paths.has(path),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).peer_used_kept(*old(self)),
            path == old(self).paths.active_spec() ==> final(self).paths.path(path).dcid == old(
                self,
            ).paths.path(path).dcid,
            forall|q: PathId| #[trigger]
                old(self).not_stale(q) && old(self).paths.has(q) ==> final(self).not_stale(q),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let n = self.paths.len();
        let ghost ids = self.paths.ids();
        let mut i: usize = 0;
        while i < n
            invariant
                Connection::n9_kept(*old(self), *self),
                self.streams == old(self).streams,
                self.events == old(self).events,
                self.budgeted() == old(self).budgeted(),
                Connection::rs_kept(*old(self), *self),
                self.amp_grew(*old(self)),
                n == ids.len(),
                i <= n,
                self.wf_rest(),
                self.paths.ids() == ids,
                self.paths.has(path),
                self.frames_kept(*old(self)),
                self.peer_cids == old(self).peer_cids,
                self.paths.active_spec() == old(self).paths.active_spec(),
                self.peer_used_kept(*old(self)),
                self.paths.path(self.paths.active_spec()).dcid is Some,
                self.unused_unheld(),
                self.pairs_except(path),
                path == self.paths.active_spec() ==> self.paths.path(path).dcid == old(
                    self,
                ).paths.path(path).dcid,
                forall|k: int| 0 <= k < i ==> self.pair_ok(#[trigger] ids[k], path),
                forall|q: PathId| #[trigger]
                    old(self).not_stale(q) && old(self).paths.has(q) ==> self.not_stale(q),
                Connection::rx_quiet(*old(self), *self),
            decreases n - i,
        {
            proof { reveal(parts::wf_parts); }
            let q = self.path_at(i);
            if self.pair_conflict(q, path) {
                let ghost sq = *self;
                self.split_pair(q, path, Ghost(i as int));
                proof { Connection::lemma_rx_quiet_trans(*old(self), sq, *self); }
            }
            i += 1;
        }
        proof {
            assert forall|q1: PathId, q2: PathId| #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) implies self.pair_ok(q1, q2) by {
                if q1 == path && q2 != path {
                    let k = choose|k: int| 0 <= k < ids.len() && ids[k] == q2;
                    assert(self.pair_ok(ids[k], path));
                } else if q2 == path && q1 != path {
                    let k = choose|k: int| 0 <= k < ids.len() && ids[k] == q1;
                    assert(self.pair_ok(ids[k], path));
                }
            }
        }
    }

    /// One step of `repair_pairs`: the conflict between `q` and `path` goes, by clearing the
    /// non-active member.
    #[verifier::spinoff_prover]
    pub(super) fn split_pair(&mut self, q: PathId, path: PathId, Ghost(i): Ghost<int>)
        requires
            old(self).wf_rest(),
            old(self).paths.has(q),
            old(self).paths.has(path),
            old(self).paths.path(old(self).paths.active_spec()).dcid is Some,
            old(self).unused_unheld(),
            old(self).pairs_except(path),
            !old(self).pair_ok(q, path),
            old(self).paths.ids()[i] == q,
            0 <= i < old(self).paths.ids().len(),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).frames_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).peer_used_kept(*old(self)),
            final(self).paths.path(final(self).paths.active_spec()).dcid is Some,
            final(self).unused_unheld(),
            final(self).pairs_except(path),
            final(self).pair_ok(q, path),
            path == old(self).paths.active_spec() ==> final(self).paths.path(path).dcid == old(
                self,
            ).paths.path(path).dcid,
            forall|r: PathId| #[trigger]
                old(self).pair_ok(r, path) ==> final(self).pair_ok(r, path),
            forall|r: PathId| #[trigger]
                old(self).not_stale(r) ==> final(self).not_stale(r),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        let ghost s0 = *self;
        let x = if path == self.paths.active() {
            q
        } else {
            path
        };
        self.put_dcid(x, None);
        proof {
            self.lemma_unheld_edit(s0, x);
            assert forall|q1: PathId, q2: PathId|
                #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) && q1 != path && q2 != path implies self.pair_ok(q1, q2) by {
                assert(s0.paths.has(q1));
                assert(s0.paths.has(q2));
                assert(s0.pair_ok(q1, q2));
            }
        }
    }

    /// Entry `i` of the path table.
    pub(super) fn path_at(&self, i: usize) -> (q: PathId)
        requires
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

    /// `q1` and `q2` share a DCID though the peer used different CIDs on them.
    #[verifier::spinoff_prover]
    pub(super) fn pair_conflict(&self, q1: PathId, q2: PathId) -> (r: bool)
        requires
            self.paths.wf(),
            self.paths.has(q1),
            self.paths.has(q2),
        ensures
            r == !self.pair_ok(q1, q2),
    {
        self.paths.dcid(q1).is_some() && opt_eq(self.paths.dcid(q1), self.paths.dcid(q2)) && !opt_eq(
            self.paths.peer_used(q1),
            self.paths.peer_used(q2),
        )
    }

    /// Whether `q` holds a retired CID.
    #[verifier::spinoff_prover]
    pub(super) fn is_stale(&self, q: PathId) -> (r: bool)
        requires
            self.paths.wf(),
            self.peer_cids.wf(),
            self.paths.has(q),
        ensures
            r == !self.not_stale(q),
    {
        match self.paths.dcid(q) {
            Some(c) => !self.peer_cids.is_active(c),
            None => false,
        }
    }

    /// §9.5: the peer used `path`'s DCID `dcid` on this packet: records it, and splits any pair it
    /// breaks (the peer rotating CIDs on one member of a NAT-rebinding pair).
    #[verifier::spinoff_prover]
    pub(super) fn note_peer_used(&mut self, path: PathId, dcid: &[u8])
        requires
            old(self).wf(),
            old(self).paths.has(path),
            dcid@.len() <= MAX_CID_LEN,
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.path(path).peer_used == Some(dcid@),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        proof {
            s0.lemma_weak_of_wf();
        }
        self.paths.set_peer_used(path, dcid);
        proof {
            assert forall|q: PathId| #[trigger] s0.paths.has(q) implies self.paths.has(q)
                && self.paths.amp_trace(q) == s0.paths.amp_trace(q) by {
                if q != path {
                    assert(self.paths.path(q) == s0.paths.path(q));
                }
            }
            self.lemma_grew_same(s0);
            self.lemma_path_edit(s0, path);
            self.lemma_unheld_edit(s0, path);
            assert forall|q1: PathId, q2: PathId|
                #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) && q1 != path && q2 != path implies self.pair_ok(q1, q2) by {
                assert(s0.paths.has(q1));
                assert(s0.paths.has(q2));
                assert(s0.pair_ok(q1, q2));
            }
            assert forall|q: PathId| #[trigger] s0.paths.has(q) implies self.not_stale(q) by {
                assert(s0.not_stale(q));
            }
        }
        let ghost s1 = *self;
        self.repair_pairs(path);
        proof {
            self.lemma_grew_trans(s1, s0);
            assert forall|q: PathId| #[trigger] self.paths.has(q) implies self.not_stale(q) by {
                assert(s0.paths.has(q));
                assert(s0.not_stale(q));
            }
            self.lemma_wf_of_weak();
        }
    }

    /// Some path other than `a` holds `cur` under another peer CID than `a` does.
    #[verifier::spinoff_prover]
    pub(super) fn cur_taken(&self, a: PathId, cur: &[u8]) -> (r: bool)
        requires
            self.paths.wf(),
            self.paths.has(a),
        ensures
            !r ==> forall|q: PathId|
                #[trigger] self.paths.has(q) && q != a && self.paths.path(q).dcid == Some(cur@)
                    ==> self.paths.path(q).peer_used == self.paths.path(a).peer_used,
    {
        let n = self.paths.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.paths.wf(),
                self.paths.has(a),
                n == self.paths.ids().len(),
                i <= n,
                forall|k: int|
                    #![trigger self.paths.ids()[k]]
                    0 <= k < i && self.paths.ids()[k] != a && self.paths.path(self.paths.ids()[k]).dcid
                        == Some(cur@) ==> self.paths.path(self.paths.ids()[k]).peer_used
                        == self.paths.path(a).peer_used,
            decreases n - i,
        {
            let q = self.path_at(i);
            if q != a && opt_eq(self.paths.dcid(q), Some(cur)) && !opt_eq(
                self.paths.peer_used(q),
                self.paths.peer_used(a),
            ) {
                return true;
            }
            i += 1;
        }
        proof {
            assert forall|q: PathId|
                #[trigger] self.paths.has(q) && q != a && self.paths.path(q).dcid == Some(cur@) implies self.paths.path(q).peer_used
                == self.paths.path(a).peer_used by {
                let k = choose|k: int| 0 <= k < self.paths.ids().len() && self.paths.ids()[k] == q;
                assert(self.paths.ids()[k] == q);
            }
        }
        false
    }

    /// The active path holds a retired CID: it takes `current()`, unless another path holds that
    /// under another peer CID; then it takes an unused CID. With none left, neither §5.1.2 nor §9.5
    /// can be met by sending, so the connection closes silently (only the peer's exact-repeat
    /// NEW_CONNECTION_ID with a raised Retire Prior To reaches this). The paths are still put in a
    /// `wf` state, and being Closed nothing is sent on them.
    #[verifier::spinoff_prover]
    pub(super) fn rewrite_active(&mut self, a: PathId)
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
            a == old(self).paths.active_spec(),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == a,
            final(self).not_stale(a),
            (exists|i: int|
                0 <= i < old(self).peer_cids.entries().len() && !(
                #[trigger] old(self).peer_cids.entries()[i]).3) ==> kept(
                old(self).paths,
                final(self).paths,
                a,
            ),
            !kept(old(self).paths, final(self).paths, a) ==> final(self).phase_spec() is Closed,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            self.peer_cids.lemma_wf();
        }
        let cur = slice_to_vec(self.peer_cids.current());
        let taken = self.cur_taken(a, cur.as_slice());
        if taken && self.fresh_dcid(a) {
            return;
        }
        let ghost s0 = *self;
        proof {
            let e = self.peer_cids.entries();
            let w = choose|w: int|
                0 <= w < e.len() && (#[trigger] e[w]).0 == self.peer_cids.current_spec() && e[w].3
                    && cur@ == e[w].1@;
            assert(cur@.len() <= MAX_CID_LEN);
            assert forall|i: int| 0 <= i < e.len() && !(#[trigger] e[i]).3 implies e[i].1@ != cur@ by {
                if i < w {
                    assert(e[i].1@ != e[w].1@);
                } else if w < i {
                    assert(e[w].1@ != e[i].1@);
                }
            }
        }
        if !taken {
            self.hold_dcid(a, Some(cur.as_slice()));
            proof {
                assert(peer_has_cid(self.peer_cids.entries(), cur@));
            }
            return;
        }
        self.put_dcid(a, Some(cur.as_slice()));
        proof {
            self.lemma_unheld_edit(s0, a);
            assert forall|q1: PathId, q2: PathId|
                #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) && q1 != a && q2 != a implies self.pair_ok(q1, q2) by {
                assert(s0.paths.has(q1));
                assert(s0.paths.has(q2));
                assert(s0.pair_ok(q1, q2));
            }
        }
        self.repair_pairs(a);
        self.lc.close_silently();
        let ghost cs = *self;
        self.bury_streams();
        proof {
            Connection::lemma_streams_conn(cs, *self);
        }
        proof {
            assert(peer_has_cid(self.peer_cids.entries(), cur@));
        }
    }

    /// A path other than the active `a`: if it holds a retired CID it takes `a`'s when the peer
    /// used one CID on both, else an unused CID, else none.
    #[verifier::spinoff_prover]
    pub(super) fn rewrite_path(&mut self, q: PathId, a: PathId)
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
            old(self).paths.has(q),
            a == old(self).paths.active_spec(),
            old(self).not_stale(a),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf_rest(),
            final(self).dcids_weak(),
            final(self).frames_kept(*old(self)),
            kept(old(self).paths, final(self).paths, q),
            final(self).not_stale(q),
            forall|x: Seq<u8>| #[trigger]
                peer_has_cid(final(self).peer_cids.entries(), x) == peer_has_cid(
                    old(self).peer_cids.entries(),
                    x,
                ),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        if !self.is_stale(q) {
            return;
        }
        proof {
            self.paths.lemma_wf();
        }
        if opt_eq(self.paths.peer_used(q), self.paths.peer_used(a)) {
            let d = self.active_dcid(a);
            self.hold_dcid(q, Some(d.as_slice()));
        } else if !self.fresh_dcid(q) {
            self.hold_dcid(q, None);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
    //# more than one destination address.
    /// After `on_new_cid`: every path holding a retired CID (§5.1.2 "MUST stop using") gets another,
    /// the active path first. Runs after every `Ok`: a used non-current CID can be retired while
    /// `current()` stays put.
    #[verifier::spinoff_prover]
    pub(super) fn rewrite_stale(&mut self, rand: &[u8; RAND_LEN])
        requires
            old(self).wf_rest(),
            old(self).dcids_weak(),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
        }
        let a = self.paths.active();
        let moved = self.is_stale(a);
        if moved {
            self.rewrite_active(a);
        }
        let n = self.paths.len();
        let ghost ids = self.paths.ids();
        let mut i: usize = 0;
        while i < n
            invariant
                Connection::n9_kept(*old(self), *self),
                self.budgeted() == old(self).budgeted(),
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
                self.not_stale(a),
                forall|k: int| 0 <= k < i ==> self.not_stale(#[trigger] ids[k]),
                Connection::rx_quiet(*old(self), *self),
            decreases n - i,
        {
            proof { reveal(parts::wf_parts); }
            let q = self.path_at(i);
            let ghost s1 = *self;
            self.rewrite_path(q, a);
            proof {
                Connection::lemma_rx_quiet_trans(*old(self), s1, *self);
                assert forall|k: int| 0 <= k < i + 1 implies self.not_stale(#[trigger] ids[k]) by {
                    if k < i && ids[k] != q {
                        assert(s1.not_stale(ids[k]));
                    }
                }
                if a != q {
                    assert(s1.not_stale(a));
                }
            }
            i += 1;
        }
        // E4: a new CID on the active path redraws the spin bit.
        if moved {
            self.spin = rand[128] & 1 == 1;
        }
        proof {
            assert forall|q: PathId| #[trigger] self.paths.has(q) implies self.not_stale(q) by {
                let k = choose|k: int| 0 <= k < ids.len() && ids[k] == q;
                assert(self.not_stale(ids[k]));
            }
            self.lemma_wf_of_weak();
        }
    }

    /// PATH_CHALLENGE or PATH_RESPONSE, arriving on `path`.
    #[verifier::spinoff_prover]
    pub(super) fn on_path_frame(
        &mut self,
        path: PathId,
        f: &Frame,
        now: u64,
        rand: &[u8; RAND_LEN],
    ) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            old(self).paths.has(path),
            frame_wf(f@),
            f@ is PathChallenge || f@ is PathResponse,
            // QC6CUT6-R7: on the budgeted chain a PATH_RESPONSE goes through `on_path_response_rec_b`, which resets
            // `rs` (RFC 9000 §9.4); this arm resets only the pre-cutover recovery.
            f@ is PathResponse ==> !old(self).budgeted(),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            r matches Err(c) ==> c <= VARINT_MAX,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            f@ is PathChallenge ==> Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        match f {
            Frame::PathChallenge(d) => {
                let ghost s0 = *self;
                self.paths.on_challenge(path, *d);
                proof {
                    self.lemma_path_edit(s0, path);
                    self.lemma_dcids_same(s0, path);
                }
            },
            Frame::PathResponse(d) => {
                self.on_path_response(*d, now, rand);
            },
            _ => {},
        }
        Ok(())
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
            Connection::n9_kept(*old(self), *final(self)),
            // QC6CUT6-R7: `r` is the path this response newly validated, if any (§9.4's trigger).
            forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q) <==> r == Some(q),
            final(self).rs == old(self).rs,
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).recovery != old(self).recovery ==> exists|q: PathId|
                #[trigger] old(self).paths.has(q) && answers(old(self).paths.path(q), data) && !(old(
                    self,
                ).paths.state_spec(q) is Validated),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // §9.3.3: a probe never takes the two slices `migrate` needs.
            old(self).chal_used <= 2 ==> final(self).chal_used <= 2,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_fixed(*old(self), *final(self)),
    {
        let ghost s0 = *self;
        let (v, res) = self.on_path_response_v(data);
        if let Some(q) = v {
            // A probe takes one of the datagram's 4 challenge slices only while `chal_used < 2`, so the last two stay for
            // `migrate`'s §9.3.3 challenges (new path, then the old one, which has no retry).
            let ghost s1 = *self;
            proof {
                assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            }
            if self.chal_used < 2 && self.paths.needs_mtu_probe(q) {
                self.challenge_path(q, now, rand);
            }
            proof {
                assert forall|p: PathId| #[trigger] Connection::newly_validated(s0, *self, p) <==> res == Some(p) by {
                    assert(Connection::newly_validated(s0, s1, p) <==> res == Some(p));
                    if p == q {
                        assert(s1.paths.state_spec(q) is Validated);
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
            Connection::n9_kept(*old(self), *final(self)),
            forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q) <==> r.1 == Some(q),
            r.1 is Some ==> r.0 == r.1,
            r.0 is None ==> *final(self) == *old(self),
            r.0 matches Some(q) ==> final(self).paths.has(q) && final(self).paths.state_spec(q) is Validated,
            final(self).chal_used == old(self).chal_used,
            final(self).rs == old(self).rs,
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).recovery != old(self).recovery ==> exists|q: PathId|
                #[trigger] old(self).paths.has(q) && answers(old(self).paths.path(q), data) && !(old(
                    self,
                ).paths.state_spec(q) is Validated),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_fixed(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let was = self.validated_paths();
        let ghost s0 = *self;
        let mut res: Option<PathId> = None;
        if let Some(q) = self.paths.on_response(data) {
            proof {
                self.lemma_path_event(s0, q, AmpEv::Validated);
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
                    // The pre-cutover recovery here; `rs`'s slot in `on_path_response_rec_b` (QC6CUT6-R7).
                    self.recovery.on_path_validated();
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
    #[verifier::spinoff_prover]
    pub(super) fn on_path_response_rec_b(&mut self, data: [u8; 8], now: u64, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).budgeted(),
            old(bud).n() >= crate::api::cost::x_rec(0),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // §9.4: the path the response validated has its controller and RTT estimator reset; else `rs` is as it was.
            forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api::recovery::rec_step_validated(old(self).rs_view()->0, final(self).rs_view()->0, q),
            (forall|q: PathId| !#[trigger] Connection::newly_validated(*old(self), *final(self), q)) ==> final(self).rs
                == old(self).rs,
            // At most one path validated (QC6-LIFT: one event per frame).
            forall|q1: PathId, q2: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q1)
                && #[trigger] Connection::newly_validated(*old(self), *final(self), q2) ==> q1 == q2,
            old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_fixed(*old(self), *final(self)),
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
                assert(s0.rs->0.view().cc.contains_key(q));
                assert(s0.rs->0.view().cc[q].epoch == 0);
            }
            let mut tmp: Option<RecSpaces> = None;
            core::mem::swap(&mut self.rs, &mut tmp);
            if let Some(mut r) = tmp {
                proof {
                    assert(r == s1.rs->0);
                    assert(r.wf()) by { reveal(parts::wf_pn); assert(s1.wf_pn()); }
                }
                r.on_path_validated_b(q, Tracked(bud));
                self.rs = Some(r);
            }
            proof {
                Connection::lemma_validated_conn(s1, *self, q);
                assert(Connection::rs_kept(s1, *self));
                Connection::lemma_rs_kept_trans(s0, s1, *self);
                assert forall|p: PathId| #[trigger] Connection::newly_validated(s0, *self, p)
                    implies crate::api::recovery::rec_step_validated(s0.rs_view()->0, self.rs_view()->0, p) by {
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
    }

    /// Which paths are Validated, by entry (at most `MAX_PATHS`).
    #[verifier::spinoff_prover]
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
            Connection::n9_kept(*old(self), *final(self)),
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).recovery == old(self).recovery,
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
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

    /// Starts a challenge on `q` from the next slice of `rand`, if one is left.
    #[verifier::spinoff_prover]
    pub(super) fn challenge_path(&mut self, q: PathId, now: u64, rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
            old(self).paths.has(q),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).recovery == old(self).recovery,
            final(self).rs == old(self).rs,
            final(self).lc == old(self).lc,
            final(self).paths.path(q).mtu_failed == old(self).paths.path(q).mtu_failed,
            final(self).peer_used_kept(*old(self)),
            forall|r: PathId| r != q ==> #[trigger] final(self).paths.path(r) == old(self).paths.path(r),
            final(self).paths.path(q).state == if old(self).chal_used < 4 && old(self).paths.path(q).state is Unvalidated {
                PathState::Validating
            } else {
                old(self).paths.path(q).state
            },
            old(self).chal_used < 4 ==> final(self).paths.path(q).owed,
            final(self).chal_used <= old(self).chal_used + 1,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        if let Some(c) = self.next_challenge(rand) {
            let ghost s0 = *self;
            self.paths.start_challenge(q, c, now);
            proof {
                self.lemma_path_edit(s0, q);
                self.lemma_dcids_same(s0, q);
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
    )
        requires
            old(self).wf(),
            old(self).paths.has(path),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).peer_used_kept(*old(self)),
            final(self).paths.active_spec() != old(self).paths.active_spec() ==> non_probing
                && old(self).recv_1.largest_spec() == Some(pn) && final(self).paths.active_spec()
                == path,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        if path == self.paths.active() {
            return;
        }
        self.assign_dcid(path, rand);
        if non_probing {
            if let Some(l) = self.recv_1.largest() {
                if l == pn {
                    self.migrate(path, now, rand);
                }
            }
        }
    }

    /// `migrate` to a failed-MTU path: it stays inactive, and is probed again when due (split
    /// from `migrate` for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn reprobe_failed(&mut self, path: PathId, now: u64, rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
            old(self).paths.has(path),
            old(self).paths.path(path).dcid is Some,
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.path(path).dcid is Some ==> forall|q: PathId|
                #[trigger] final(self).paths.has(q) && q != path && final(self).paths.path(q).dcid
                    == final(self).paths.path(path).dcid ==> final(self).paths.path(q).peer_used
                    == final(self).paths.path(path).peer_used,
            final(self).peer_used_kept(*old(self)),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        // The peer is sending from here: probe again, at most one a 3·PTO (§14.2 allows it).
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        if self.paths.needs_mtu_probe(path) {
            self.challenge_path(path, now, rand);
        }
        proof {
            assert forall|q: PathId|
                #[trigger] self.paths.has(q) && q != path && self.paths.path(q).dcid
                    == self.paths.path(path).dcid && self.paths.path(path).dcid is Some implies self.paths.path(q).peer_used
                == self.paths.path(path).peer_used by {
                assert(self.paths.has(path));
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9
    //# If the peer
    //# violates this requirement, the endpoint MUST either drop the incoming
    //# packets on that path without generating a Stateless Reset or proceed
    //# with path validation and allow the peer to migrate.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9
    //# An endpoint MUST
    //# perform path validation (Section 8.2) if it detects any change to a
    //# peer's address, unless it has previously validated that address.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9
    //= type=exception
    //= reason=We never initiate migration and never send from another local address.
    //# An endpoint MUST NOT initiate
    //# connection migration before the handshake is confirmed, as defined in
    //# Section 4.1.2 of [QUIC-TLS].
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9
    //= type=exception
    //= reason=We never initiate migration and never send from another local address.
    //# If the peer sent the disable_active_migration transport parameter, an
    //# endpoint also MUST NOT send packets (including probing packets; see
    //# Section 9.1) from a different local address to the address the peer
    //# used during the handshake, unless the endpoint has acted on a
    //# preferred_address transport parameter from the peer.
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
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.3
    //# In response to an apparent migration, endpoints MUST validate the
    //# previously active path using a PATH_CHALLENGE frame.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //= type=exception
    //= reason=We never initiate migration and never send from another local address.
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
    #[verifier::spinoff_prover]
    pub(super) fn migrate(&mut self, path: PathId, now: u64, rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
            old(self).paths.has(path),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.path(path).dcid is Some ==> forall|q: PathId|
                #[trigger] final(self).paths.has(q) && q != path && final(self).paths.path(q).dcid
                    == final(self).paths.path(path).dcid ==> final(self).paths.path(q).peer_used
                    == final(self).paths.path(path).peer_used,
            final(self).peer_used_kept(*old(self)),
            final(self).paths.active_spec() == if old(self).paths.path(path).dcid is Some && !old(
                self,
            ).paths.path(path).mtu_failed {
                path
            } else {
                old(self).paths.active_spec()
            },
            old(self).paths.path(path).dcid is Some && !old(self).paths.path(path).mtu_failed ==> {
                &&& old(self).paths.path(path).state is Unvalidated && old(self).chal_used < 4
                    ==> final(self).paths.path(path).owed
                &&& old(self).paths.path(old(self).paths.active_spec()).state is Validated && old(
                    self,
                ).chal_used < 3 ==> final(self).paths.path(old(self).paths.active_spec()).owed
            },
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        // §9.5: no fresh CID for a second destination.
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        if self.paths.dcid(path).is_none() {
            return;
        }
        // §14.2: never make a failed-MTU path active (3d final review I2).
        if self.paths.mtu_failed(path) {
            self.reprobe_failed(path, now, rand);
            return;
        }
        self.migrate_to(path, now, rand);
    }

    /// `migrate` to a path that holds a DCID and has not failed its MTU check: made active, with the challenges §9.3
    /// asks for (split from `migrate` for the rlimit).
    #[verifier::spinoff_prover]
    fn migrate_to(&mut self, path: PathId, now: u64, rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
            old(self).paths.has(path),
            old(self).paths.path(path).dcid is Some,
            !old(self).paths.path(path).mtu_failed,
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.path(path).dcid is Some ==> forall|q: PathId|
                #[trigger] final(self).paths.has(q) && q != path && final(self).paths.path(q).dcid
                    == final(self).paths.path(path).dcid ==> final(self).paths.path(q).peer_used
                    == final(self).paths.path(path).peer_used,
            final(self).peer_used_kept(*old(self)),
            final(self).paths.active_spec() == path,
            old(self).paths.path(path).state is Unvalidated && old(self).chal_used < 4 ==> final(self).paths.path(path).owed,
            old(self).paths.path(old(self).paths.active_spec()).state is Validated && old(self).chal_used < 3
                ==> final(self).paths.path(old(self).paths.active_spec()).owed,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        // `rx_quiet` passes through as an atom (rlimit): `lemma_rx_quiet_trans` composes it.
        hide(Connection::rx_quiet);
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        let old_path = self.paths.active();
        let ghost s0 = *self;
        self.paths.set_active(path);
        proof {
            self.lemma_active_set(s0, path);
            self.lemma_grew_same(s0);
            assert(Connection::rx_quiet(s0, *self)) by {
                reveal(Connection::rx_quiet);
                assert forall|q: PathId| #[trigger] self.paths.state_spec(q) == s0.paths.state_spec(q) by {
                    assert(self.paths.path(q) == s0.paths.path(q));
                }
            }
        }
        let ghost s1 = *self;
        // §9, §9.3: not if validation is already underway (preflight M9).
        if matches!(self.paths.state(path), PathState::Unvalidated) {
            self.challenge_path(path, now, rand);
        } else {
            proof { assert(Connection::rx_quiet(s1, *self)) by { reveal(Connection::rx_quiet); } }
        }
        proof {
            Connection::lemma_rx_quiet_trans(s0, s1, *self);
            self.lemma_grew_trans(s1, s0);
            s0.paths.lemma_wf();
            assert(self.paths.has(old_path)) by {
                assert(s0.paths.has(old_path));
            }
        }
        let ghost s2 = *self;
        if matches!(self.paths.state(old_path), PathState::Validated) {
            self.challenge_path(old_path, now, rand);
        } else {
            proof { assert(Connection::rx_quiet(s2, *self)) by { reveal(Connection::rx_quiet); } }
        }
        proof {
            Connection::lemma_rx_quiet_trans(s0, s2, *self);
            self.lemma_grew_trans(s2, s0);
            assert(self.paths.has(path));
            assert forall|q: PathId|
                #[trigger] self.paths.has(q) && q != path && self.paths.path(q).dcid
                    == self.paths.path(path).dcid && self.paths.path(path).dcid is Some implies self.paths.path(q).peer_used
                == self.paths.path(path).peer_used by {
                assert(self.paths.has(path));
            }
        }
    }

    /// `self` is `o` with path `path`, which holds a DCID, made active.
    pub(super) proof fn lemma_active_set(&self, o: Connection, path: PathId)
        requires
            o.wf(),
            o.paths.path(path).dcid is Some,
            self.paths.wf(),
            self.paths.active_spec() == path,
            self.paths.ids() == o.paths.ids(),
            forall|q: PathId| #[trigger] self.paths.path(q) == o.paths.path(q),
            self.out_log@ == o.out_log@,
            self.peer_cids == o.peer_cids,
            self.wf_parts(),
            self.wf_streams(),
            self.wf_pn(),
        ensures
            self.wf_amp(),
            self.wf_log_paths(),
            self.wf_dcids(),
            self.rs == o.rs ==> self.wf_epoch(),
    {
        reveal(parts::wf_amp); reveal(parts::wf_log_paths); reveal(parts::wf_dcids);
        if self.rs == o.rs {
            Connection::lemma_epoch_kept(o, *self);
        }
        assert forall|q: PathId| #[trigger] self.paths.has(q) implies amp_ok(self.paths.amp_trace(q))
            && sent_entries(self.paths.amp_trace(q)) == log_sends(self.out_log@, q) by {
            assert(o.paths.has(q));
        }
        assert forall|i: int| 0 <= i < self.out_log@.len() implies #[trigger] self.paths.index_spec(
            self.out_log@[i].path,
        ) is Some by {
            assert(o.paths.index_spec(self.out_log@[i].path) is Some);
        }
        assert forall|q: PathId| #[trigger] self.paths.has(q) implies (self.paths.path(q).dcid matches Some(c)
            ==> used_cid(self.peer_cids.entries(), c)) by {
            assert(o.paths.has(q));
        }
        assert forall|q1: PathId, q2: PathId|
            #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) && q1 != q2
                && self.paths.path(q1).dcid is Some && self.paths.path(q1).dcid == self.paths.path(
                q2,
            ).dcid implies self.paths.path(q1).peer_used == self.paths.path(q2).peer_used by {
            assert(o.paths.has(q1));
            assert(o.paths.has(q2));
        }
    }

    /// `on_acked_frame` for a stream-layer frame (split from it for the rlimit): to the streams, which may remove
    /// the frame's stream; returns that removal's cost (`Streams::on_frame_acked`).
    #[verifier::spinoff_prover]
    pub(super) fn on_acked_stream(&mut self, k: PacketKind, f: &Frame) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            is_stream_layer_frame(f@),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).hs_done == (if f@ is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).n_live() <= old(self).n_live(),
            r@ <= (old(self).n_live() - final(self).n_live()) * c_gc(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
    {
        proof { reveal(parts::wf_streams); }
        let _ = k;  // the space, read by the proof only
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost mut work: nat = 0;
        self.pend = Ghost(pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))));
        if let Some(s) = &mut self.streams {
            let Ghost(c) = s.on_frame_acked(f);
            proof {
                work = work + c;
                Connection::lemma_acked_stream_wf(*old(self), *self, k, f, Ghost(c));
            }
        } else {
            proof {
                Connection::lemma_acked_stream_wf(*old(self), *self, k, f, Ghost(work));
            }
        }
        Ghost(work)
    }

    /// `on_acked_stream`'s `wf` and `rx_measure` (split from it for the rlimit): the streams stepped by
    /// `on_frame_acked`, `pend` without the frame's piece, every other field kept.
    #[verifier::spinoff_prover]
    proof fn lemma_acked_stream_wf(o: Connection, c: Connection, k: PacketKind, f: &Frame, r: Ghost<nat>)
        requires
            o.wf(),
            is_stream_layer_frame(f@),
            piece_of(f@) matches Some(key) ==> pend_of(o.pend@, k).count(key) > 0,
            c == (Connection { streams: c.streams, pend: c.pend, ..o }),
            c.pend@ == pend_with(o.pend@, k, pend_of(o.pend@, k).sub(ms_of(piece_of(f@)))),
            o.streams is None ==> c.streams is None,
            o.streams matches Some(a) ==> (c.streams matches Some(b) && inits_kept(a, b)
                && Streams::on_frame_acked_ensures(a, b, f, r) && peer_quiet(a, b) && b.measure() <= a.measure()),
        ensures
            c.wf(),
            c.rx_measure() <= o.rx_measure(),
    {
        reveal(parts::wf_streams); reveal(parts::wf_parts);
        Connection::lemma_report_conn(o, c, k, f@, c.pend@);
        Connection::lemma_ev_quiet(o, c);
        Connection::lemma_rx_measure_le(o, c);
    }

    /// §13.3: frame `f` of an acknowledged record of space `k`. Returns the cost of the stream removals it makes
    /// (`Streams::on_frame_acked`), charged per entry removed (9b2 Task 10d item 5).
    #[verifier::spinoff_prover]
    pub(super) fn on_acked_frame(&mut self, k: PacketKind, f: &Frame) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).hs_done == (if f@ is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).n_live() <= old(self).n_live(),
            r@ <= (old(self).n_live() - final(self).n_live()) * c_gc(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
    {
        let ghost mut work: nat = 0;
        match f {
            Frame::ResetStream { .. }
            | Frame::StopSending { .. }
            | Frame::Stream { .. }
            | Frame::MaxData(_)
            | Frame::MaxStreamData { .. }
            | Frame::MaxStreams { .. }
            | Frame::DataBlocked(_)
            | Frame::StreamDataBlocked { .. }
            | Frame::StreamsBlocked { .. } => {
                let Ghost(c) = self.on_acked_stream(k, f);
                proof {
                    work = work + c;
                }
            },
            _ => self.on_acked_other(k, f),
        }
        Ghost(work)
    }

    /// `on_acked_frame` for a frame not of the stream layer (split from it for the rlimit): the streams untouched.
    #[verifier::spinoff_prover]
    pub(super) fn on_acked_other(&mut self, k: PacketKind, f: &Frame)
        requires
            old(self).wf(),
            !is_stream_layer_frame(f@),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).hs_done == (if f@ is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).streams == old(self).streams,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).events == old(self).events,
    {
        proof { reveal(parts::wf_parts); }
        if let Frame::Crypto { .. } = f {
            return self.acked_crypto(k, f);
        }
        if let Frame::RetireConnectionId(_) = f {
            return self.acked_retire(k, f);
        }
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        match f {
            Frame::ResetStream { .. }
            | Frame::StopSending { .. }
            | Frame::Stream { .. }
            | Frame::MaxData(_)
            | Frame::MaxStreamData { .. }
            | Frame::MaxStreams { .. }
            | Frame::DataBlocked(_)
            | Frame::StreamDataBlocked { .. }
            | Frame::StreamsBlocked { .. } => {},
            Frame::HandshakeDone => self.hs_done = HsDone::Acked,
            _ => {},
        }
        proof {
            Connection::lemma_report_conn(*old(self), *self, k, f@, np);
        }
        self.pend = Ghost(np);
        proof {
            assert(self.rs == old(self).rs);
        }
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
    }

    /// `on_acked_other` on a RETIRE_CONNECTION_ID frame (split from it for the rlimit: the `wf_dcids` reveal lives here).
    #[verifier::spinoff_prover]
    pub(super) fn acked_retire(&mut self, k: PacketKind, f: &Frame)
        requires
            old(self).wf(),
            !is_stream_layer_frame(f@),
            f@ is RetireConnectionId,
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).hs_done == (if f@ is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).streams == old(self).streams,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).events == old(self).events,
    {
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        if let Frame::RetireConnectionId(s) = f {
            self.peer_cids.retire_acked(*s);
        }
        proof {
            Connection::lemma_report_conn(*old(self), *self, k, f@, np);
        }
        self.pend = Ghost(np);
        proof {
            assert(self.rs == old(self).rs);
        }
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
    }

    /// `on_acked_other` on a CRYPTO frame (split from it for the rlimit, as `acked_crypto_b`: no `wf_dcids` reveal here).
    #[verifier::spinoff_prover]
    pub(super) fn acked_crypto(&mut self, k: PacketKind, f: &Frame)
        requires
            old(self).wf(),
            !is_stream_layer_frame(f@),
            f@ is Crypto,
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).hs_done == (if f@ is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).streams == old(self).streams,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).events == old(self).events,
    {
        proof { reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        match f {
            Frame::ResetStream { .. }
            | Frame::StopSending { .. }
            | Frame::Stream { .. }
            | Frame::MaxData(_)
            | Frame::MaxStreamData { .. }
            | Frame::MaxStreams { .. }
            | Frame::DataBlocked(_)
            | Frame::StreamDataBlocked { .. }
            | Frame::StreamsBlocked { .. } => {},
            Frame::Crypto { offset, data } => match k {
                PacketKind::Initial => {
                    let ghost c = self.ctx_i;
                    proof {
                        lemma_ctx_both(*old(self));
                        lemma_ctx_done(c, self.live_i);
                    }
                    self.ctx_i.on_data_acked(*offset, data.len() as u64, false);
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
                    }
                    self.ctx_h.on_data_acked(*offset, data.len() as u64, false);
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
            Connection::lemma_report_conn(*old(self), *self, k, f@, np);
        }
        self.pend = Ghost(np);
        proof {
            assert(self.rs == old(self).rs);
        }
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
    //# The content of a RESET_STREAM frame MUST NOT change when it is
    //# sent again.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
    //# The HANDSHAKE_DONE frame MUST be retransmitted until it is
    //# acknowledged.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
    //# A receiver MUST accept packets containing an
    //# outdated frame, such as a MAX_DATA frame carrying a smaller maximum
    //# data value than one found in an older packet.
    /// §13.3: frame `f` of a lost record of space `k`. Outdated frames are accepted: 3c's credit
    /// `on_max` ignores decreases.
    #[verifier::spinoff_prover]
    pub(super) fn on_lost_frame(&mut self, k: PacketKind, f: &Frame)
        requires
            old(self).wf(),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
        ensures
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if f@ is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
            !(f@ is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            f@ matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).budgeted() == old(self).budgeted(),
    {
        match f {
            Frame::ResetStream { .. }
            | Frame::StopSending { .. }
            | Frame::Stream { .. }
            | Frame::MaxData(_)
            | Frame::MaxStreamData { .. }
            | Frame::MaxStreams { .. }
            | Frame::DataBlocked(_)
            | Frame::StreamDataBlocked { .. }
            | Frame::StreamsBlocked { .. } => self.lost_stream(k, f),
            _ => self.lost_other(k, f),
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn lost_stream(&mut self, k: PacketKind, f: &Frame)
        requires
            old(self).wf(),
            is_stream_layer_frame(f@),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
        ensures
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if f@ is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
            !(f@ is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            f@ matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(parts::wf_pieces); reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        if let Some(s) = &mut self.streams {
            s.on_frame_lost(f);
        }
        proof {
            Connection::lemma_report_conn(*old(self), *self, k, f@, np);
            Connection::lemma_ev_quiet(*old(self), *self);
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn lost_other(&mut self, k: PacketKind, f: &Frame)
        requires
            old(self).wf(),
            !is_stream_layer_frame(f@),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
        ensures
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if f@ is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
            !(f@ is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            f@ matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).budgeted() == old(self).budgeted(),
    {
        // QC6CUT6-R7: `wf_epoch` kept by argument equality, opened only at the end.
        hide(Connection::wf_epoch);
        proof { reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        match f {
            Frame::ResetStream { .. }
            | Frame::StopSending { .. }
            | Frame::Stream { .. }
            | Frame::MaxData(_)
            | Frame::MaxStreamData { .. }
            | Frame::MaxStreams { .. }
            | Frame::DataBlocked(_)
            | Frame::StreamDataBlocked { .. }
            | Frame::StreamsBlocked { .. } => {
            },
            Frame::Crypto { .. } => {
                self.lost_crypto(k, f);
                return;
            },
            Frame::HandshakeDone => {
                if !matches!(self.hs_done, HsDone::Acked) {
                    self.hs_done = HsDone::Pending;
                }
            },
            Frame::NewConnectionId { seq, .. } => self.local_cids.on_frame_lost(*seq),
            Frame::RetireConnectionId(s) => {
                let ghost c = *self;
                self.peer_cids.retire_lost(*s);
                // Split for the rlimit (QC-6a1): `wf_dcids` opened only where `peer_cids` moves.
                proof {
                    assert(self.wf_dcids()) by {
                        reveal(parts::wf_dcids);
                        assert(c.wf_dcids());
                    }
                }
            },
            _ => {},
        }
        proof {
            Connection::lemma_report_conn(*old(self), *self, k, f@, np);
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_parts_kept(*old(self), *self);
            assert(self.ctx_i == old(self).ctx_i && self.ctx_h == old(self).ctx_h && self.dead == old(self).dead);
            Connection::lemma_rx_measure_le(*old(self), *self);
            assert(self.wf_epoch()) by {
                reveal(Connection::wf_epoch);
                assert(self.rs == old(self).rs && self.paths == old(self).paths);
            }
        }
    }

    /// A frame handler that touched no stream, no event and no CID update, and `local_cids` at most in its pending
    /// frames: `wf_ev` and `wf_cidq` kept (stated once, for the rlimit).
    proof fn lemma_parts_kept(o: Connection, c: Connection)
        requires
            o.wf_ev(),
            o.wf_cidq(),
            c.streams == o.streams,
            c.events == o.events,
            c.peer_tp == o.peer_tp,
            c.cid_updates == o.cid_updates,
            c.tokens_registered == o.tokens_registered,
            c.live_i == o.live_i,
            c.ids == o.ids,
            Connection::n9_kept(o, c),
            c.local_cids.next_seq_spec() == o.local_cids.next_seq_spec(),
            c.local_cids.active_spec() == o.local_cids.active_spec(),
        ensures
            c.wf_ev(),
            c.wf_cidq(),
    {
        reveal(parts::wf_cidq);
    }

    /// `on_lost_frame` on a CRYPTO frame (split from it for the rlimit: no `wf_streams`/`wf_dcids` reveal here).
    #[verifier::spinoff_prover]
    pub(super) fn lost_crypto(&mut self, k: PacketKind, f: &Frame)
        requires
            old(self).wf(),
            f@ is Crypto,
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
        ensures
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if f@ is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
            !(f@ is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            f@ matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(parts::wf_pieces); reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        if let Frame::Crypto { offset, data } = f {
            match k {
                PacketKind::Initial => {
                    let ghost c = self.ctx_i;
                    proof {
                        lemma_ctx_both(*old(self));
                        lemma_ctx_done(c, self.live_i);
                    }
                    self.ctx_i.on_data_lost(*offset, data.len() as u64, false);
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
                    }
                    self.ctx_h.on_data_lost(*offset, data.len() as u64, false);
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
            Connection::lemma_report_conn(*old(self), *self, k, f@, np);
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    #[verifier::spinoff_prover]
    pub(super) fn on_acked_stream_b(&mut self, k: PacketKind, f: &Frame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            is_stream_layer_frame(f@),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part() + c_gc(),
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).hs_done == (if f@ is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).n_live() <= old(self).n_live(),
            old(bud).n() - final(bud).n() <= c_ack_part() + (old(self).n_live() - final(self).n_live()) * c_gc(),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let _ = k;  // the space, read by the proof only
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        if let Some(s) = &mut self.streams {
            proof {
                lemma_ack_cost_le(*s, f@);
            }
            s.on_frame_acked_b(f, Tracked(bud));
        }
        proof {
            Connection::lemma_report_conn(*old(self), *self, k, f@, np);
            Connection::lemma_ev_quiet(*old(self), *self);
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_acked_frame_b(&mut self, k: PacketKind, f: &Frame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part() + c_gc(),
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).hs_done == (if f@ is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).n_live() <= old(self).n_live(),
            old(bud).n() - final(bud).n() <= c_ack_part() + (old(self).n_live() - final(self).n_live()) * c_gc(),
    {
        match f {
            Frame::ResetStream { .. }
            | Frame::StopSending { .. }
            | Frame::Stream { .. }
            | Frame::MaxData(_)
            | Frame::MaxStreamData { .. }
            | Frame::MaxStreams { .. }
            | Frame::DataBlocked(_)
            | Frame::StreamDataBlocked { .. }
            | Frame::StreamsBlocked { .. } => {
                self.on_acked_stream_b(k, f, Tracked(bud));
            },
            _ => self.on_acked_other_b(k, f, Tracked(bud)),
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_acked_other_b(&mut self, k: PacketKind, f: &Frame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !is_stream_layer_frame(f@),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part(),
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).hs_done == (if f@ is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).streams == old(self).streams,
            // The CRYPTO context's set update (`on_data_acked_b`), one sending-part worker call (L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
        if let Frame::Crypto { .. } = f {
            return self.acked_crypto_b(k, f, Tracked(bud));
        }
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        proof {
            assert(old(self).peer_cids.wf()) by { reveal(parts::wf_parts); }
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        match f {
            Frame::ResetStream { .. }
            | Frame::StopSending { .. }
            | Frame::Stream { .. }
            | Frame::MaxData(_)
            | Frame::MaxStreamData { .. }
            | Frame::MaxStreams { .. }
            | Frame::DataBlocked(_)
            | Frame::StreamDataBlocked { .. }
            | Frame::StreamsBlocked { .. } => {},
            Frame::HandshakeDone => self.hs_done = HsDone::Acked,
            Frame::RetireConnectionId(s) => self.peer_cids.retire_acked(*s),
            _ => {},
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_acked_other_wf(*old(self), *self, k, f@);
        }
    }

    /// A non-stream, non-CRYPTO frame's ack (`on_acked_other_b`, `on_acked_other_rec_b`): `hs_done`, `peer_cids` (its
    /// entries kept) and `pend` moved, every other field kept: `wf` (split for the rlimit, as `lemma_acked_stream_wf`).
    #[verifier::spinoff_prover]
    proof fn lemma_acked_other_wf(o: Connection, c: Connection, k: PacketKind, f: SpecFrame)
        requires
            o.wf(),
            !is_stream_layer_frame(f),
            !(f is Crypto),
            piece_of(f) matches Some(key) ==> pend_of(o.pend@, k).count(key) > 0,
            c == (Connection { hs_done: c.hs_done, peer_cids: c.peer_cids, pend: c.pend, ..o }),
            c.pend@ == pend_with(o.pend@, k, pend_of(o.pend@, k).sub(ms_of(piece_of(f)))),
            c.peer_cids.wf(),
            c.peer_cids.entries() == o.peer_cids.entries(),
        ensures
            c.wf(),
            c.rx_measure() <= o.rx_measure(),
    {
        reveal(parts::wf_parts); reveal(parts::wf_dcids);
        Connection::lemma_report_conn(o, c, k, f, c.pend@);
        Connection::lemma_parts_kept(o, c);
        Connection::lemma_rx_measure_le(o, c);
    }

    /// A non-stream, non-CRYPTO frame's loss (`lost_other_b`, `lost_other_rec_b`): `hs_done`, `peer_cids` (its entries
    /// kept), `local_cids` (its CIDs kept) and `pend` moved, every other field kept: `wf` (split for the rlimit, as
    /// `lemma_acked_other_wf`).
    #[verifier::spinoff_prover]
    proof fn lemma_lost_other_wf(o: Connection, c: Connection, k: PacketKind, f: SpecFrame)
        requires
            o.wf(),
            !is_stream_layer_frame(f),
            !(f is Crypto),
            piece_of(f) matches Some(key) ==> pend_of(o.pend@, k).count(key) > 0,
            c == (Connection { hs_done: c.hs_done, peer_cids: c.peer_cids, local_cids: c.local_cids, pend: c.pend, ..o }),
            c.pend@ == pend_with(o.pend@, k, pend_of(o.pend@, k).sub(ms_of(piece_of(f)))),
            c.peer_cids.wf(),
            c.peer_cids.entries() == o.peer_cids.entries(),
            c.local_cids.wf(),
            c.local_cids.active_spec() == o.local_cids.active_spec(),
            c.local_cids.ever_spec() == o.local_cids.ever_spec(),
            c.local_cids.next_seq_spec() == o.local_cids.next_seq_spec(),
            c.local_cids.max_sent_spec() == o.local_cids.max_sent_spec(),
        ensures
            c.wf(),
            c.rx_measure() <= o.rx_measure(),
    {
        reveal(parts::wf_parts); reveal(parts::wf_dcids);
        Connection::lemma_report_conn(o, c, k, f, c.pend@);
        Connection::lemma_parts_kept(o, c);
        Connection::lemma_rx_measure_le(o, c);
    }

    /// `on_acked_other_b` on a CRYPTO frame (split from it for the rlimit: no `wf_dcids` reveal here).
    #[verifier::spinoff_prover]
    pub(super) fn acked_crypto_b(&mut self, k: PacketKind, f: &Frame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !is_stream_layer_frame(f@),
            f@ is Crypto,
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part(),
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).hs_done == (if f@ is HandshakeDone {
                HsDone::Acked
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ is RetireConnectionId ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec(),
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).streams == old(self).streams,
            // The CRYPTO context's set update (`on_data_acked_b`), one sending-part worker call (L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        match f {
            Frame::Crypto { offset, data } => match k {
                PacketKind::Initial => {
                    let ghost c = self.ctx_i;
                    proof {
                        lemma_ctx_both(*old(self));
                        lemma_ctx_done(c, self.live_i);
                    }
                    part_acked_b(&mut self.ctx_i, *offset, data.len() as u64, false, Tracked(bud));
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
                    }
                    part_acked_b(&mut self.ctx_h, *offset, data.len() as u64, false, Tracked(bud));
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
            Connection::lemma_report_conn(*old(self), *self, k, f@, np);
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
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
        !is_reset(old(p).state()) && len > 0 ==> old(p).in_flight(off, len),
        old(bud).n() >= c_ack_part(),
    ensures
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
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


// ---- The budget forms (FD-7 lanes pipeline/quictls, L-PQ): twins of the loss chain above, for `fire_pto_b`.
impl Connection {
    #[verifier::spinoff_prover]
    pub(super) fn on_lost_frame_b(&mut self, k: PacketKind, f: &Frame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part(),
        ensures
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if f@ is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
            !(f@ is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            f@ matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            // The frame's sending-part update, one worker call (as `on_acked_other_b`'s, L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        match f {
            Frame::ResetStream { .. }
            | Frame::StopSending { .. }
            | Frame::Stream { .. }
            | Frame::MaxData(_)
            | Frame::MaxStreamData { .. }
            | Frame::MaxStreams { .. }
            | Frame::DataBlocked(_)
            | Frame::StreamDataBlocked { .. }
            | Frame::StreamsBlocked { .. } => self.lost_stream_b(k, f, Tracked(bud)),
            Frame::Crypto { .. } => self.lost_crypto_b(k, f, Tracked(bud)),
            _ => self.lost_other_b(k, f, Tracked(bud)),
        }
    }

    /// `on_lost_frame_b` on a stream-layer frame (split for the rlimit, as `on_acked_stream_b`).
    #[verifier::spinoff_prover]
    pub(super) fn lost_stream_b(&mut self, k: PacketKind, f: &Frame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            is_stream_layer_frame(f@),
            old(bud).n() >= c_ack_part(),
        ensures
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if f@ is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
            !(f@ is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            f@ matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            // The frame's sending-part update, one worker call (as `on_acked_other_b`'s, L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_pieces); reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        if let Some(s) = &mut self.streams {
            proof {
                lemma_ack_cost_le(*s, f@);
            }
            s.on_frame_lost_b(f, Tracked(bud));
        }
        proof {
            Connection::lemma_report_conn(*old(self), *self, k, f@, np);
            Connection::lemma_ev_quiet(*old(self), *self);
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
    }

    /// `on_lost_frame_b` on a connection-level frame but CRYPTO (split for the rlimit, as `on_acked_other_b`).
    #[verifier::spinoff_prover]
    pub(super) fn lost_other_b(&mut self, k: PacketKind, f: &Frame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            !is_stream_layer_frame(f@) && !(f@ is Crypto),
            old(bud).n() >= c_ack_part(),
        ensures
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if f@ is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
            !(f@ is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            f@ matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            // The frame's sending-part update, one worker call (as `on_acked_other_b`'s, L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        match f {
            Frame::HandshakeDone => {
                if !matches!(self.hs_done, HsDone::Acked) {
                    self.hs_done = HsDone::Pending;
                }
            },
            Frame::NewConnectionId { seq, .. } => self.local_cids.on_frame_lost(*seq),
            Frame::RetireConnectionId(s) => self.peer_cids.retire_lost(*s),
            _ => {},
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_lost_other_wf(*old(self), *self, k, f@);
        }
    }

    /// `on_lost_frame_b` on a CRYPTO frame (split as `lost_crypto`).
    #[verifier::spinoff_prover]
    pub(super) fn lost_crypto_b(&mut self, k: PacketKind, f: &Frame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            f@ is Crypto,
            piece_of(f@) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part(),
        ensures
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@)))),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).hs_done == (if f@ is HandshakeDone && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            !(f@ is RetireConnectionId) ==> final(self).peer_cids == old(self).peer_cids,
            f@ matches SpecFrame::RetireConnectionId(s) ==> old(self).peer_cids.retire_unacked_spec().contains(
                s,
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
            !(f@ is NewConnectionId) ==> final(self).local_cids == old(self).local_cids,
            f@ matches SpecFrame::NewConnectionId { seq, .. } ==> final(self).local_cids.pending_spec()
                == if seq != 0 && local_has_seq(old(self).local_cids.active_spec(), seq) && !old(
                self,
            ).local_cids.pending_spec().contains(seq) {
                old(self).local_cids.pending_spec().push(seq)
            } else {
                old(self).local_cids.pending_spec()
            },
            old(self).routing_kept(*final(self), k, f@),
            final(self).rx_measure() <= old(self).rx_measure(),
            // The frame's sending-part update, one worker call (as `on_acked_other_b`'s, L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_pieces); reveal(parts::wf_parts); }
        proof {
            Connection::lemma_report_held(*old(self), k, f@);
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(f@))));
        if let Frame::Crypto { offset, data } = f {
            match k {
                PacketKind::Initial => {
                    let ghost c = self.ctx_i;
                    proof {
                        lemma_ctx_both(*old(self));
                        lemma_ctx_done(c, self.live_i);
                    }
                    part_lost_b(&mut self.ctx_i, *offset, data.len() as u64, false, Tracked(bud));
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
                    }
                    part_lost_b(&mut self.ctx_h, *offset, data.len() as u64, false, Tracked(bud));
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
            Connection::lemma_report_conn(*old(self), *self, k, f@, np);
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
    }
}

/// `SendStream::on_data_lost_b` within `c_ack_part()` (its height bound applied apart, as `part_acked_b`).
fn part_lost_b(p: &mut SendStream, off: u64, len: u64, fin: bool, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(p).wf(),
        !is_reset(old(p).state()) && len > 0 ==> old(p).in_flight(off, len),
        old(bud).n() >= c_ack_part(),
    ensures
        final(p).cap_spec() == old(p).cap_spec(),
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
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
    /// the connection-ID tables and `pend`; every other field is as it was (the frame `backlog_step` keeps).
    #[verifier::opaque]
    pub(super) open(super) spec fn rec_kept(o: Connection, c: Connection) -> bool {
        c == (Connection {
            streams: c.streams,
            ctx_i: c.ctx_i,
            ctx_h: c.ctx_h,
            hs_done: c.hs_done,
            peer_cids: c.peer_cids,
            local_cids: c.local_cids,
            pend: c.pend,
            ..o
        })
    }

    /// `rec_kept` leaves `rs` as it was.
    pub(super) proof fn lemma_rec_kept_rs(o: Connection, c: Connection)
        requires
            Connection::rec_kept(o, c),
        ensures
            c.rs == o.rs,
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

    #[verifier::spinoff_prover]
    pub(super) fn on_acked_stream_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            is_stream_layer_frame(frame_of_desc(*d)),
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part() + c_gc(),
        ensures
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).budgeted() == old(self).budgeted(),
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
        }
        self.pend = Ghost(np);
        proof {
            Connection::lemma_rx_measure_le(*old(self), *self);
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_acked_frame_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part() + c_gc(),
        ensures
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).budgeted() == old(self).budgeted(),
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
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).n_live() <= old(self).n_live(),
            old(bud).n() - final(bud).n() <= c_ack_part() + (old(self).n_live() - final(self).n_live()) * c_gc(),
    {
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
            _ => self.on_acked_other_rec_b(k, d, Tracked(bud)),
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_acked_other_rec_b(&mut self, k: PacketKind, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !is_stream_layer_frame(frame_of_desc(*d)),
            piece_of(frame_of_desc(*d)) matches Some(key) ==> pend_of(old(self).pend@, k).count(key) > 0,
            old(bud).n() >= c_ack_part(),
        ensures
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).budgeted() == old(self).budgeted(),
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
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).streams == old(self).streams,
            // The CRYPTO context's set update (`on_data_acked_b`), one sending-part worker call (L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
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
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).budgeted() == old(self).budgeted(),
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
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).streams == old(self).streams,
            // The CRYPTO context's set update (`on_data_acked_b`), one sending-part worker call (L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
        proof { reveal(Connection::rec_kept); }
        proof { crate::rec_frames::lemma_fd_tags(*d); }
        proof {
            Connection::lemma_report_held(*old(self), k, frame_of_desc(*d));
        }
        proof {
            assert(old(self).peer_cids.wf()) by { reveal(parts::wf_parts); }
        }
        let ghost np = pend_with(old(self).pend@, k, pend_of(old(self).pend@, k).sub(ms_of(piece_of(frame_of_desc(*d)))));
        if let RecFrame::RetireConnectionId(s) = d {
            self.peer_cids.retire_acked(*s);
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
            old(bud).n() >= c_ack_part(),
        ensures
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).budgeted() == old(self).budgeted(),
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
            final(self).local_cids == old(self).local_cids,
            old(self).routing_kept(*final(self), k, frame_of_desc(*d)),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).streams == old(self).streams,
            // The CRYPTO context's set update (`on_data_acked_b`), one sending-part worker call (L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
    {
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
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).budgeted() == old(self).budgeted(),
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
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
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
            // The frame's sending-part update, one worker call (as `on_acked_other_rec_b`'s, L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
            final(self).budgeted() == old(self).budgeted(),
    {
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
            RecFrame::Crypto { .. } => self.lost_crypto_rec_b(k, d, Tracked(bud)),
            _ => self.lost_other_rec_b(k, d, Tracked(bud)),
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
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).budgeted() == old(self).budgeted(),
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
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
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
            // The frame's sending-part update, one worker call (as `on_acked_other_rec_b`'s, L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
            final(self).budgeted() == old(self).budgeted(),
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
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).budgeted() == old(self).budgeted(),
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
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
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
            // The frame's sending-part update, one worker call (as `on_acked_other_rec_b`'s, L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { crate::rec_frames::lemma_fd_tags(*d); reveal(parts::wf_parts); }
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
            RecFrame::NewConnectionId { seq } => self.local_cids.on_frame_lost(*seq),
            RecFrame::RetireConnectionId(s) => self.peer_cids.retire_lost(*s),
            _ => {},
        }
        self.pend = Ghost(np);
        proof {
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
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).events == old(self).events,
            final(self).budgeted() == old(self).budgeted(),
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
            ) ==> final(self).peer_cids.retire_pending_spec() == old(
                self,
            ).peer_cids.retire_pending_spec().push(s),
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
            // The frame's sending-part update, one worker call (as `on_acked_other_rec_b`'s, L-QS-1).
            old(bud).n() - final(bud).n() <= c_ack_part(),
            final(self).budgeted() == old(self).budgeted(),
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
