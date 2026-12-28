//! T7: the memory `Recovery` holds (its FIFO and every held record's node and frame buffer) and its bound under `wf`.
#![allow(unused_imports)]
use vstd::prelude::*;
use crate::recovery::lost::*;
use crate::recovery::path_state::{PathCc, PathRtt};
use crate::recovery::pc::*;
use crate::recovery::slots::*;
use crate::api::cost::*;
use crate::api::recovery::*;
use crate::api::recovery_inv::*;
use crate::api_spec::conn_api::*;
use crate::datagram::{PathId, MAX_DATAGRAM};
use crate::path::MAX_PATHS;
use crate::payload::PacketKind;
use crate::sent::{RecFrame, SentRecord};
#[cfg(verus_keep_ghost)]
use crate::recovery::{sat_add, sat_shl};
use byteq::avl::{Node, Tree};
#[cfg(verus_keep_ghost)]
use byteq::avl::{c_pop, seq, wf as avl_wf};
use byteq::budget::{tick, Budget};
use byteq::capvec::{CapVec, Slot, SlotType};
use super::*;

verus! {

/// T7: a record's bytes: its node and its exact frame buffer.
pub open spec fn rec_bytes(p: SentRecord) -> nat {
    node_bytes() + frame_bytes() * p.frames.cap()
}

/// The most a record takes (`rec_ok`: at most `MAX_REC_FRAMES` descriptors).
pub open spec fn rec_bytes_max() -> nat {
    node_bytes() + frame_bytes() * 16
}

pub open spec fn entries_mem(s: Seq<(u64, SentRecord)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        rec_bytes(s[0].1) + entries_mem(s.skip(1))
    }
}

pub proof fn lemma_entries_mem(s: Seq<(u64, SentRecord)>)
    requires
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).1.rec_ok(),
    ensures
        entries_mem(s) <= rec_bytes_max() * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|j: int| 0 <= j < s.skip(1).len() implies (#[trigger] s.skip(1)[j]).1.rec_ok() by {
            assert(s.skip(1)[j] == s[j + 1]);
        }
        lemma_entries_mem(s.skip(1));
        assert(s[0].1.rec_ok());
        assert(rec_bytes(s[0].1) <= rec_bytes_max());
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(rec_bytes_max() as int, 1, (s.len() - 1) as int);
    }
}

pub open spec fn bseq_mem(rs: Seq<Batch>) -> nat
    decreases rs.len(),
{
    if rs.len() == 0 {
        0
    } else {
        entries_mem(seq(rs[0].tree)) + bseq_mem(rs.skip(1))
    }
}

pub open spec fn bviews(rs: Seq<Batch>) -> Seq<SpecRecBatch> {
    Seq::new(rs.len(), |j: int| bview(rs[j]))
}

pub proof fn lemma_bseq_mem(rs: Seq<Batch>)
    requires
        forall|j: int| 0 <= j < rs.len() ==> #[trigger] bwf(rs[j]),
    ensures
        bseq_mem(rs) <= rec_bytes_max() * backlog_left(bviews(rs)),
    decreases rs.len(),
{
    if rs.len() > 0 {
        assert forall|j: int| 0 <= j < rs.skip(1).len() implies #[trigger] bwf(rs.skip(1)[j]) by {
            assert(rs.skip(1)[j] == rs[j + 1]);
        }
        lemma_bseq_mem(rs.skip(1));
        assert(bviews(rs.skip(1)) =~= bviews(rs).skip(1));
        assert(bwf(rs[0]));
        lemma_entries_mem(seq(rs[0].tree));
        assert(bviews(rs)[0] == bview(rs[0]));
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(
            rec_bytes_max() as int,
            seq(rs[0].tree).len() as int,
            backlog_left(bviews(rs.skip(1))) as int,
        );
    }
}

impl Recovery {
    /// T7: the FIFO's slots, every held record's node and frame buffer (the batches' and the teardown's).
    pub closed spec fn mem_r(&self) -> nat {
        (FIFO_CAP as nat) * fifo_slot_bytes() + bseq_mem(Seq::new(self.len as nat, |j: int| self.at(j))) + entries_mem(
            seq(self.td0),
        ) + entries_mem(seq(self.td1)) + entries_mem(seq(self.td2))
    }

    /// T7, finer (`RecSpaces::lemma_heap`): the FIFO and `rec_bytes_max` per record the batches and the teardown
    /// hold (`rec_measure`).
    pub proof fn lemma_mem_r_fine(&self)
        requires
            self.wf_r(),
        ensures
            self.mem_r() <= (FIFO_CAP as nat) * fifo_slot_bytes() + rec_bytes_max() * rec_measure(self.v()),
    {
        let rs = Seq::new(self.len as nat, |j: int| self.at(j));
        assert forall|j: int| 0 <= j < rs.len() implies #[trigger] bwf(rs[j]) by {
            assert(bwf(self.at(j)));
        }
        lemma_bseq_mem(rs);
        assert(bviews(rs) =~= self.backlog_v());
        lemma_entries_mem(seq(self.td0));
        lemma_entries_mem(seq(self.td1));
        lemma_entries_mem(seq(self.td2));
        self.lemma_wf_r();
        let h = backlog_left(self.backlog_v());
        let a0 = seq(self.td0).len();
        let a1 = seq(self.td1).len();
        let a2 = seq(self.td2).len();
        assert(rec_measure(self.v()) == h + a0 + a1 + a2);
        assert(rec_bytes_max() * h + rec_bytes_max() * a0 + rec_bytes_max() * a1 + rec_bytes_max() * a2 == rec_bytes_max() * (h + a0 + a1 + a2))
            by (nonlinear_arith);
    }

    /// `wf` gives `rec_inv` and the memory bound: at most `3 · N` held records (`lemma_held_bound`) of at most
    /// `rec_bytes_max()` each, plus the FIFO.
    pub proof fn lemma_wf_r(&self)
        requires
            self.wf_r(),
        ensures
            rec_inv(self.v()),
            rec_acct(self.v()),
            self.mem_r() <= rec_mem_cap(),
    {
        let rs = Seq::new(self.len as nat, |j: int| self.at(j));
        assert forall|j: int| 0 <= j < rs.len() implies #[trigger] bwf(rs[j]) by {
            assert(bwf(self.at(j)));
        }
        lemma_bseq_mem(rs);
        assert(bviews(rs) =~= self.backlog_v());
        lemma_entries_mem(seq(self.td0));
        lemma_entries_mem(seq(self.td1));
        lemma_entries_mem(seq(self.td2));
        lemma_held_bound(self.v());
        crate::api::cost::lemma_rec_mem_value();
        let h = backlog_left(self.backlog_v());
        let t = seq(self.td0).len() + seq(self.td1).len() + seq(self.td2).len();
        assert(rec_bytes_max() == 616);
        let a0 = seq(self.td0).len();
        let a1 = seq(self.td1).len();
        let a2 = seq(self.td2).len();
        assert(rec_measure(self.v()) == h + a0 + a1 + a2);
        assert(bseq_mem(rs) <= 616 * h);
        assert(entries_mem(seq(self.td0)) <= 616 * a0);
        assert(entries_mem(seq(self.td1)) <= 616 * a1);
        assert(entries_mem(seq(self.td2)) <= 616 * a2);
        assert(616 * h + 616 * a0 + 616 * a1 + 616 * a2 <= 616 * (3 * 1024)) by (nonlinear_arith)
            requires
                h + a0 + a1 + a2 <= 3 * 1024,
        ;
        assert(self.mem_r() == 1024 * 152 + bseq_mem(rs) + entries_mem(seq(self.td0)) + entries_mem(seq(self.td1))
            + entries_mem(seq(self.td2)));
        assert(rec_mem_cap() == 2048000);
        assert(616 * (3 * 1024) + 1024 * 152 == 2048000);
        assert((FIFO_CAP as nat) * fifo_slot_bytes() == 1024 * 152);
    }

}

} // verus!
