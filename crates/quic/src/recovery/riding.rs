//! RFC 9000 §13.3: a piece of a CRYPTO or STREAM frame that the recovery counts (`RecSpaces::pieces`) is in the record of a packet: one in
//! flight, or one detected acknowledged or lost whose report waits (`rides`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::spaces::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::*;
use crate::api_spec::ld_run::*;
use crate::payload::PacketKind;
use crate::sent::RecFrame;
use crate::sent_store::*;
use crate::streams::PieceKey;
use vstd::multiset::Multiset;

verus! {

/// Record `r` has a frame with piece `p`.
pub open spec fn piece_in(r: SpecRecord, p: PieceKey) -> bool {
    exists|i: int| 0 <= i < r.frames.len() && desc_piece(#[trigger] r.frames[i]) == Some(p)
}

/// A packet of space `i` in flight carried piece `p`, or one whose report waits.
#[verifier::opaque]
pub open spec fn rides(s: LdState, i: int, p: PieceKey) -> bool {
    ||| exists|x: int| 0 <= x < s.fl[i].len() && piece_in(#[trigger] s.fl[i][x], p)
    ||| exists|b: int, j: int|
        0 <= b < s.v.backlog.len() && s.v.backlog[b].space == i && s.v.backlog[b].next <= j < s.v.backlog[b].records.len()
            && piece_in(#[trigger] s.v.backlog[b].records[j], p)
}

proof fn lemma_desc_has(ds: Seq<RecFrame>, p: PieceKey) -> (i: int)
    requires
        desc_pieces(ds).count(p) > 0,
    ensures
        0 <= i < ds.len(),
        desc_piece(ds[i]) == Some(p),
    decreases ds.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(desc_pieces);
    if ds.len() == 0 {
        0
    } else if desc_ms(ds.last()).count(p) > 0 {
        ds.len() - 1
    } else {
        let i = lemma_desc_has(ds.drop_last(), p);
        assert(ds.drop_last()[i] == ds[i]);
        i
    }
}

proof fn lemma_recs_has(rs: Seq<SpecRecord>, p: PieceKey) -> (x: int)
    requires
        recs_pieces(rs).count(p) > 0,
    ensures
        0 <= x < rs.len(),
        piece_in(rs[x], p),
    decreases rs.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(recs_pieces);
    if rs.len() == 0 {
        0
    } else if desc_pieces(rs.last().frames).count(p) > 0 {
        let i = lemma_desc_has(rs.last().frames, p);
        rs.len() - 1
    } else {
        let x = lemma_recs_has(rs.drop_last(), p);
        assert(rs.drop_last()[x] == rs[x]);
        x
    }
}

proof fn lemma_backlog_has(s: Seq<SpecRecBatch>, gens: Seq<u32>, i: nat, p: PieceKey) -> (r: (int, int))
    requires
        bl_pieces_s(s, gens, i).count(p) > 0,
        forall|b: int| 0 <= b < s.len() ==> (#[trigger] s[b]).next <= s[b].records.len(),
    ensures
        0 <= r.0 < s.len(),
        s[r.0].space == i,
        s[r.0].next <= r.1 < s[r.0].records.len(),
        piece_in(s[r.0].records[r.1], p),
    decreases s.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(bl_pieces_s);
    if s.len() == 0 {
        (0, 0)
    } else if bl_live(s.last(), gens, i) && recs_pieces(left_of(s.last())).count(p) > 0 {
        let n = s.last();
        assert(n == s[s.len() - 1]);
        let x = lemma_recs_has(left_of(n), p);
        assert(left_of(n)[x] == n.records[n.next + x]);
        (s.len() - 1, n.next + x)
    } else {
        let t = s.drop_last();
        assert forall|b: int| 0 <= b < t.len() implies (#[trigger] t[b]).next <= t[b].records.len() by {
            assert(t[b] == s[b]);
        }
        let r = lemma_backlog_has(t, gens, i, p);
        assert(t[r.0] == s[r.0]);
        r
    }
}

impl RecSpaces {
    pub proof fn lemma_rides(&self, k: PacketKind, p: PieceKey)
        requires
            self.wf(),
            self.pieces(k).count(p) > 0,
        ensures
            rides(self.ld().now_state(), sp(k), p),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        self.lemma_fl(k);
        self.lemma_wf();
        self.lemma_ld_state();
        self.lemma_pieces_def(k);
        let v = self.view();
        reveal(rides);
        if recs_pieces(recs_view(self.store(k).ents())).count(p) > 0 {
            let x = lemma_recs_has(recs_view(self.store(k).ents()), p);
            assert(piece_in(self.ld().now_state().fl[sp(k)][x], p));
        } else {
            let (b, j) = lemma_backlog_has(v.backlog, v.space_gen, sp(k) as nat, p);
            assert(piece_in(self.ld().now_state().v.backlog[b].records[j], p));
        }
    }
}

} // verus!
