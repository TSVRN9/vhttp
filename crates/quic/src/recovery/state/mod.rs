//! `Recovery` (wt-6 D1, D7, D9, D11, D13, D18; plan Task 4): the per-path slots, the per-space PTO, loss-time, probe
//! and accounting state, the backlog of detected batches (a FIFO ring of fixed capacity `N` = `MAX_RECORDS` made once in `new`, §6.6),
//! and the teardown of discarded stores. Its view is `SpecRecovery`; its `wf` is `rec_inv` and `rec_acct` of the view
//! plus the representation's own clauses, so every operation's view step is a `RecoveryApi` relation and
//! `api::recovery_inv` carries the invariants across it.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::lost::*;
use super::path_state::{PathCc, PathRtt};
use super::pc::*;
use super::slots::*;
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
#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
use byteq::capvec::{CapVec, Slot, SlotType};

mod backlog;
mod helpers;
mod mem;
mod ops;
mod pump;

pub use helpers::*;
pub use mem::*;

verus! {

/// T7: the bytes `mem_len` counts per record node, per frame descriptor and per FIFO slot. rustc checks each against
/// the real layout at compile time (the `const` asserts after this block), so the counts are the allocations' sizes.
pub open spec fn node_bytes() -> nat {
    104
}

pub open spec fn frame_bytes() -> nat {
    32
}

pub open spec fn fifo_slot_bytes() -> nat {
    152
}

/// The FIFO's capacity: every batch holds a record, so at most `N` = `MAX_RECORDS` (`rec_inv`).
pub const FIFO_CAP: usize = 1024;

/// One detected batch (D18): its records not yet processed, in packet-number order, with their views.
pub struct Batch {
    pub tree: Tree<SentRecord>,
    pub space: u8,
    pub gen: u32,
    pub lost: bool,
    /// `lot_floor` when the batch was made.
    pub floor: u64,
    /// The peer's max_ack_delay when the batch was made, if it is a lost one.
    pub mad: Ghost<u64>,
    /// Each slot's persistent congestion duration (`base_dur`) as of when the batch was made (RFC 9002 B.8).
    pub bases: [u64; MAX_PATHS],
    pub est: Ghost<Map<PathId, SpecPathRtt>>,
    pub recs: Ghost<Seq<SpecRecord>>,
    pub next: Ghost<nat>,
}

impl SlotType for Batch {

}

pub open spec fn bview(b: Batch) -> SpecRecBatch {
    SpecRecBatch { lost: b.lost, space: b.space as nat, gen: b.gen, records: b.recs@, next: b.next@, floor: b.floor, est: b.est@, mad: b.mad@ }
}

/// A store or batch tree: a search tree of at most `N` exact records.
pub open spec fn tree_ok(t: Tree<SentRecord>) -> bool {
    &&& avl_wf(t)
    &&& seq(t).len() <= MAX_RECORDS
    &&& forall|j: int| 0 <= j < seq(t).len() ==> (#[trigger] seq(t)[j]).1.rec_ok()
}

/// The tree holds exactly the batch's unprocessed records.
pub open spec fn bwf(b: Batch) -> bool {
    &&& tree_ok(b.tree)
    &&& b.next@ < b.recs@.len()
    &&& seq(b.tree).len() + b.next@ == b.recs@.len()
    &&& forall|j: int| 0 <= j < seq(b.tree).len() ==> rec_matches(#[trigger] seq(b.tree)[j].1, b.recs@[b.next@ + j])
}

/// The fold's key: only the epoch and the first sample time decide a candidate (`pc_eligible`).
pub open spec fn cc_key(e: u32) -> SpecPathCc {
    cc_init(e)
}

pub open spec fn rtt_key(f: Option<u64>) -> SpecPathRtt {
    SpecPathRtt { first_sample_time: f, ..rtt_init() }
}

pub open spec fn slot_fold(s: PathSlot, pre: Seq<SpecRecord>, floor: u64) -> SpecRun {
    pc_fold(pre, s.id, cc_key(s.cc@.epoch), rtt_key(pc_since(s.rtt@.first_sample_time, floor)))
}

/// The bases of the batch `b` are those of the first `n` slots, by its estimates, which are of no other path.
#[verifier::opaque]
pub open spec fn est_ok(b: Batch, s: Seq<PathSlot>, n: nat) -> bool {
    &&& forall|m: int| 0 <= m < MAX_PATHS ==> #[trigger] b.bases@[m] == if m < n { base_dur(est_base(b.est@, s[m].id), b.mad@) } else { u64::MAX }
    &&& forall|q: PathId| #[trigger] b.est@.contains_key(q) ==> smap(s, n, f_rtt()).contains_key(q)
}

/// The slots' paths stay.
pub proof fn lemma_est_kept(b: Batch, s: Seq<PathSlot>, z: Seq<PathSlot>, n: nat)
    requires
        est_ok(b, s, n),
        distinct(s, n),
        n <= MAX_PATHS,
        s.len() == MAX_PATHS && z.len() == MAX_PATHS,
        forall|m: int| 0 <= m < n ==> (#[trigger] z[m]).id == s[m].id,
    ensures
        est_ok(b, z, n),
{
    reveal(est_ok);
    assert(distinct(z, n)) by {
        assert forall|a: int, c: int| 0 <= a < c < n implies (#[trigger] z[a]).id != (#[trigger] z[c]).id by {
            assert(z[a].id == s[a].id && z[c].id == s[c].id);
        }
    }
    assert forall|q: PathId| #[trigger] b.est@.contains_key(q) implies smap(z, n, f_rtt()).contains_key(q) by {
        lemma_smap_total(s, n, f_rtt(), q);
        lemma_smap_total(z, n, f_rtt(), q);
        let m = choose|m: int| 0 <= m < n && (#[trigger] s[m]).id == q;
        assert(z[m].id == q);
    }
}

pub open spec fn blank_ok(b: Batch) -> bool {
    b.tree is None
}

pub struct Recovery {
    slots: [PathSlot; MAX_PATHS],
    n: usize,
    pto_count: u32,
    loss_time: [Option<u64>; 3],
    /// RFC 9002 A.3 `time_of_last_ack_eliciting_packet`, per space.
    last_sent: [u64; 3],
    probes_owed: [u8; 3],
    probe_first: Option<PacketKind>,
    burst_sent: u64,
    ack_only_last: [Option<(u64, u64, u64)>; 3],
    mark_next: [bool; 3],
    /// When an ACK last newly acknowledged a packet of the space (`pc_floor`).
    acked_at: [u64; 3],
    /// The latest send time of a packet of the space detected acknowledged (`sent_floor`).
    acked_sent: [u64; 3],
    space_count: [u64; 3],
    space_gen: [u32; 3],
    records_total: u64,
    /// D9: per space, its lost batches in the backlog (`lost_pending` in O(1)).
    lost_n: [u64; 3],
    fifo: CapVec<Batch>,
    head: usize,
    len: usize,
    /// The discarded stores (D11; the 1-RTT one at Closed, N8), freed a node per `pump_step`.
    td0: Tree<SentRecord>,
    td1: Tree<SentRecord>,
    td2: Tree<SentRecord>,
}

impl Recovery {
    /// The ring's `j`-th batch.
    pub closed spec fn at(&self, j: int) -> Batch {
        self.fifo@[(self.head + j) % (FIFO_CAP as int)]
    }

    pub closed spec fn backlog_v(&self) -> Seq<SpecRecBatch> {
        Seq::new(self.len as nat, |j: int| bview(self.at(j)))
    }

    pub closed spec fn v(&self) -> SpecRecovery {
        SpecRecovery {
            rtt: smap(self.slots@, self.n as nat, f_rtt()),
            cc: smap(self.slots@, self.n as nat, f_cc()),
            pto_count: self.pto_count,
            loss_time: self.loss_time@,
            last_sent: self.last_sent@,
            probes_owed: self.probes_owed@.map_values(|x: u8| x as nat),
            probe_first: self.probe_first,
            burst_sent: self.burst_sent,
            ack_only_last: self.ack_only_last@,
            mark_next: self.mark_next@,
            acked_at: self.acked_at@,
            acked_sent: self.acked_sent@,
            space_bytes: Seq::new(3, |k: int| smap(self.slots@, self.n as nat, f_sb(k))),
            space_count: self.space_count@.map_values(|x: u64| x as nat),
            space_gen: self.space_gen@,
            records_total: self.records_total as nat,
            backlog: self.backlog_v(),
            teardown: seq(self.td0).len() + seq(self.td1).len() + seq(self.td2).len(),
        }
    }

    /// The front batch's processed records: the persistent-congestion folds' input.
    pub closed spec fn prefix(&self) -> Seq<SpecRecord> {
        if self.len > 0 {
            self.at(0).recs@.take(self.at(0).next@ as int)
        } else {
            Seq::empty()
        }
    }

    /// The front batch's `floor`.
    pub closed spec fn front_floor(&self) -> u64 {
        if self.len > 0 {
            self.at(0).floor
        } else {
            0
        }
    }

    pub closed spec fn parts_ok(&self) -> bool {
        &&& 1 <= self.n <= MAX_PATHS
        &&& distinct(self.slots@, self.n as nat)
        &&& self.fifo.wf()
        &&& self.fifo@.len() == FIFO_CAP
        &&& self.fifo.cap() == FIFO_CAP
        &&& self.head < FIFO_CAP
        &&& self.len <= FIFO_CAP
        &&& forall|j: int| 0 <= j < self.len ==> #[trigger] bwf(self.at(j))
        &&& forall|j: int| 1 <= j < self.len ==> (#[trigger] self.at(j)).next@ == 0
        &&& forall|j: int|
            0 <= j < FIFO_CAP && (j - self.head + FIFO_CAP) % (FIFO_CAP as int) >= self.len ==> #[trigger] blank_ok(self.fifo@[j])
        &&& tree_ok(self.td0)
        &&& tree_ok(self.td1)
        &&& tree_ok(self.td2)
        &&& self.space_gen[0] == 0 ==> self.td0 is None
        &&& self.space_gen[1] == 0 ==> self.td1 is None
        &&& self.space_gen[2] == 0 ==> self.td2 is None
        &&& forall|i: int| 0 <= i < self.n ==> (#[trigger] self.slots@[i]).run@ == slot_fold(self.slots@[i], self.prefix(), self.front_floor())
        &&& forall|j: int| 0 <= j < self.len ==> est_ok(#[trigger] self.at(j), self.slots@, self.n as nat)
        &&& forall|i: int| 0 <= i < 3 ==> #[trigger] self.lost_n[i] == lost_cnt(self.backlog_v(), i as nat)
    }

    pub closed spec fn wf_r(&self) -> bool {
        &&& rec_inv(self.v())
        &&& rec_acct(self.v())
        &&& self.parts_ok()
    }

    /// The slot of path `q`.
    pub(in crate::recovery::state) fn find(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (i: usize)
        requires
            self.wf_r(),
            self.v().cc.contains_key(q),
            old(b).n() >= MAX_PATHS,
        ensures
            i < self.n,
            self.slots@[i as int].id == q,
            old(b).n() - final(b).n() <= MAX_PATHS,
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_smap_dom(self.slots@, self.n as nat, f_cc(), q);
        }
        find_slot(&self.slots, self.n, q, Tracked(b))
    }

    pub(in crate::recovery::state) fn blank() -> (r: Batch)
        ensures
            blank_ok(r),
    {
        Batch { tree: None, space: 0, gen: 0, lost: false, floor: 0, mad: Ghost(0), bases: [u64::MAX; MAX_PATHS], est: Ghost(Map::empty()), recs: Ghost(Seq::empty()), next: Ghost(0) }
    }

    pub(in crate::recovery::state) proof fn lemma_view_init(&self, first: PathId)
        requires
            self.n == 1,
            self.slots@[0].id == first,
            self.slots@[0].rtt@ == rtt_init(),
            self.slots@[0].cc@ == cc_init(0),
            self.slots@[0].touched@ == seq![false, false, false],
            self.pto_count == 0,
            self.loss_time@ == seq![None::<u64>, None, None],
            self.last_sent@ == seq![0u64, 0, 0],
            self.probes_owed@ == seq![0u8, 0, 0],
            self.probe_first is None,
            self.burst_sent == 0,
            self.ack_only_last@ == seq![None::<(u64, u64, u64)>, None, None],
            self.mark_next@ == seq![false, false, false],
            self.acked_at@ == seq![0u64, 0, 0],
            self.acked_sent@ == seq![0u64, 0, 0],
            self.space_count@ == seq![0u64, 0, 0],
            self.space_gen@ == seq![0u32, 0, 0],
            self.records_total == 0,
            self.len == 0,
            self.td0 is None,
            self.td1 is None,
            self.td2 is None,
        ensures
            self.v() == rec_init(first),
    {
        reveal_with_fuel(smap, 2);
        let v = self.v();
        let r = rec_init(first);
        assert(v.rtt =~= r.rtt);
        assert(v.cc =~= r.cc);
        assert(v.loss_time =~= r.loss_time);
        assert(v.last_sent =~= r.last_sent);
        assert(v.probes_owed =~= r.probes_owed);
        assert(v.ack_only_last =~= r.ack_only_last);
        assert(v.mark_next =~= r.mark_next);
        assert(v.acked_at =~= r.acked_at);
        assert(v.acked_sent =~= r.acked_sent);
        assert forall|k: int| 0 <= k < 3 implies #[trigger] smap(self.slots@, 1, f_sb(k)) == Map::<PathId, u64>::empty() by {
            assert(!self.slots@[0].touched[k]);
            assert(smap(self.slots@, 1, f_sb(k)) =~= Map::<PathId, u64>::empty());
        }
        assert(v.space_bytes =~= r.space_bytes);
        assert(v.space_count =~= r.space_count);
        assert(v.space_gen =~= r.space_gen);
        assert(v.backlog =~= r.backlog);
        assert(seq::<SentRecord>(None) =~= Seq::empty());
    }

    pub fn new(first: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: Recovery)
        requires
            old(b).n() >= x_rec_new(),
        ensures
            r.wf_r(),
            r.v() == rec_init(first),
            old(b).n() - final(b).n() <= x_rec_new(),
            final(b).asked() <= old(b).asked() + rec_new_ask(),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        let s0 = PathSlot {
            id: first,
            rtt: PathRtt::new(),
            cc: PathCc::new(0),
            run: PcRun::new(),
            bytes: [0, 0, 0],
            touched: [false, false, false],
        };
        // Written out: Verus knows each element of a literal; `[s0; MAX_PATHS]` it has by an axiom on `Copy` types that it does not find here.
        let slots = [s0, s0, s0, s0, s0, s0, s0, s0, s0, s0, s0, s0, s0, s0, s0, s0];
        // `CapVec::new` writes every slot (R8).
        tick(Tracked(b), (FIFO_CAP + 1) as u64);
        let mut fifo: CapVec<Batch> = CapVec::new(FIFO_CAP);
        proof {
            Budget::ask(b, FIFO_CAP as nat * slot_bytes::<Batch>());
        }
        let mut i: usize = 0;
        while i < FIFO_CAP
            invariant
                i <= FIFO_CAP,
                fifo.wf(),
                fifo@.len() == i,
                fifo.cap() == FIFO_CAP,
                forall|j: int| 0 <= j < i ==> #[trigger] blank_ok(fifo@[j]),
                old(b).n() >= 0x1000,
                old(b).n() - b.n() == FIFO_CAP + 2 + i,
                b.asked() <= old(b).asked() + rec_new_ask(),
            decreases FIFO_CAP - i,
        {
            tick(Tracked(b), 1);
            fifo.push(Self::blank());
            i = i + 1;
        }
        let r = Recovery {
            slots,
            n: 1,
            pto_count: 0,
            loss_time: [None, None, None],
            last_sent: [0, 0, 0],
            probes_owed: [0, 0, 0],
            probe_first: None,
            burst_sent: 0,
            ack_only_last: [None, None, None],
            mark_next: [false, false, false],
            acked_at: [0, 0, 0],
            acked_sent: [0, 0, 0],
            space_count: [0, 0, 0],
            space_gen: [0, 0, 0],
            records_total: 0,
            lost_n: [0, 0, 0],
            fifo,
            head: 0,
            len: 0,
            td0: None,
            td1: None,
            td2: None,
        };
        proof {
            assert(r.loss_time@ =~= seq![None::<u64>, None, None]);
            assert(r.last_sent@ =~= seq![0u64, 0, 0]);
            assert(r.probes_owed@ =~= seq![0u8, 0, 0]);
            assert(r.ack_only_last@ =~= seq![None::<(u64, u64, u64)>, None, None]);
            assert(r.mark_next@ =~= seq![false, false, false]);
            assert(r.acked_at@ =~= seq![0u64, 0, 0]);
            assert(r.acked_sent@ =~= seq![0u64, 0, 0]);
            assert(r.space_count@ =~= seq![0u64, 0, 0]);
            assert(r.space_gen@ =~= seq![0u32, 0, 0]);
            assert(r.slots@[0].touched@ =~= seq![false, false, false]);
            r.lemma_view_init(first);
            lemma_init_acct(first);
            assert(r.prefix() =~= Seq::<SpecRecord>::empty());
            assert(r.backlog_v() =~= Seq::<SpecRecBatch>::empty());
            assert(seq::<SentRecord>(None) =~= Seq::empty());
            assert forall|j: int|
                0 <= j < FIFO_CAP && (j - r.head + FIFO_CAP) % (FIFO_CAP as int) >= r.len implies #[trigger] blank_ok(r.fifo@[j]) by {}
        }
        r
    }

    /// The slots in use: at most `MAX_PATHS`, their ids apart.
    pub(in crate::recovery::state) proof fn lemma_wf_slots(&self)
        requires
            self.parts_ok(),
        ensures
            distinct(self.slots@, self.n as nat),
            self.n <= MAX_PATHS,
            self.n <= self.slots@.len(),
    {
    }

    /// A path of the view has a slot.
    pub(in crate::recovery::state) proof fn lemma_key(&self, q: PathId)
        requires
            self.parts_ok(),
            self.v().cc.contains_key(q),
        ensures
            exists|i: int| 0 <= i < self.n && (#[trigger] self.slots@[i]).id == q,
    {
        lemma_smap_dom(self.slots@, self.n as nat, f_cc(), q);
    }

    /// Slot `i`'s view entries.
    pub(in crate::recovery::state) proof fn lemma_slot(&self, i: int)
        requires
            self.parts_ok(),
            0 <= i < self.n,
        ensures
            self.v().cc.contains_key(self.slots@[i].id),
            self.v().rtt.contains_key(self.slots@[i].id),
            self.v().cc[self.slots@[i].id] == self.slots@[i].cc@,
            self.v().rtt[self.slots@[i].id] == self.slots@[i].rtt@,
    {
        lemma_smap_get(self.slots@, self.n as nat, f_cc(), i);
        lemma_smap_get(self.slots@, self.n as nat, f_rtt(), i);
    }

    /// `lost_pending` from the per-space counts.
    pub(in crate::recovery::state) proof fn lemma_lost(&self)
        requires
            self.wf_r(),
        ensures
            lost_pending(self.v()) == (self.lost_n[0] + self.lost_n[1] + self.lost_n[2] > 0),
    {
        lemma_lost_pending(self.v());
    }

    pub fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf_r(),
            old(b).n() >= x_rec(0),
        ensures
            r == rec_has_backlog(self.v()),
            old(b).n() - final(b).n() <= x_rec(0),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
            lemma_tree_len(self.td0);
            lemma_tree_len(self.td1);
            lemma_tree_len(self.td2);
        }
        tick(Tracked(b), 1);
        self.len > 0 || self.td0.is_some() || self.td1.is_some() || self.td2.is_some()
    }

    /// Every place of the table of packets sent is taken (docs/areas/cl-echofull.md).
    pub fn table_full_core(&self) -> (r: bool)
        ensures
            r == (self.v().records_total >= MAX_RECORDS),
    {
        self.records_total >= MAX_RECORDS
    }

    /// How many batches the backlog holds, on no budget.
    pub fn batches_core(&self) -> (r: usize)
        requires
            self.wf_r(),
        ensures
            r == self.v().backlog.len(),
    {
        self.len
    }

    /// `has_backlog` on no budget, for the connection's budget-free getter (CONN-IF; ruling QC6A2-R2's pattern: the
    /// pre-cutover chain's callers charge nothing).
    pub fn has_backlog_core(&self) -> (r: bool)
        requires
            self.wf_r(),
        ensures
            r == rec_has_backlog(self.v()),
    {
        proof {
            lemma_tree_len(self.td0);
            lemma_tree_len(self.td1);
            lemma_tree_len(self.td2);
        }
        self.len > 0 || self.td0.is_some() || self.td1.is_some() || self.td2.is_some()
    }

    /// §7.8: whether path `q`'s window is underutilized.
    pub fn under_used_b(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf_r(),
            self.v().cc.contains_key(q),
            old(b).n() >= x_rec(0),
        ensures
            r == under_used(self.v(), q),
            old(b).n() - final(b).n() <= MAX_PATHS + 1,
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        let i = self.find(q, Tracked(b));
        proof {
            self.lemma_slot(i as int);
        }
        let c = self.slots[i].cc.cwnd();
        let bif = self.slots[i].cc.bif();
        c >= bif && c - bif >= MAX_DATAGRAM as u64 && self.burst_sent <= BURST - MAX_DATAGRAM as u64
    }

    pub fn window_room(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf_r(),
            self.v().cc.contains_key(q),
            old(b).n() >= x_rec(0),
        ensures
            r == send_room_spec(self.v(), q),
            old(b).n() - final(b).n() <= x_rec(0),
            final(b).asked() <= old(b).asked(),
    {
        let room = self.cc_room(q, Tracked(b));
        if self.records_total >= N_DATA {
            0
        } else {
            room
        }
    }

    /// The bytes a path datagram may take on `q`: congestion control's room (`cc_room_spec`), and none without a record to take. The records
    /// kept for probes do not hold it back.
    pub fn cc_room(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf_r(),
            self.v().cc.contains_key(q),
            old(b).n() >= x_rec(0),
        ensures
            r == if self.v().records_total >= MAX_RECORDS { 0 } else { cc_room_spec(self.v(), q) },
            old(b).n() - final(b).n() <= x_rec(0),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
            self.lemma_lost();
        }
        tick(Tracked(b), 1);
        let i = self.find(q, Tracked(b));
        proof {
            self.lemma_slot(i as int);
        }
        if self.records_total >= MAX_RECORDS {
            return 0;
        }
        let c = self.slots[i].cc.cwnd();
        let bif = self.slots[i].cc.bif();
        let lp = self.lost_n[0] > 0 || self.lost_n[1] > 0 || self.lost_n[2] > 0;
        let w = if !lp && c >= bif {
            c - bif
        } else {
            0
        };
        let u = if BURST >= self.burst_sent {
            BURST - self.burst_sent
        } else {
            0
        };
        if w <= u {
            w
        } else {
            u
        }
    }

    pub fn probe_ok(&self, budget: u64, min_len: u64, validated: bool, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf_r(),
            old(b).n() >= x_rec(0),
        ensures
            r == probe_ok_spec(self.v(), budget, min_len, validated),
            old(b).n() - final(b).n() <= x_rec(0),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        self.records_total < MAX_RECORDS && (validated || budget >= min_len)
    }

    pub fn loss_delay(&self, active: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf_r(),
            self.v().rtt.contains_key(active),
            old(b).n() >= x_rec(0),
        ensures
            r == loss_delay_spec(self.v().rtt[active]),
            r >= K_GRANULARITY_US,
            old(b).n() - final(b).n() <= x_rec(0),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        let i = self.find(active, Tracked(b));
        proof {
            self.lemma_slot(i as int);
        }
        self.slots[i].rtt.loss_delay()
    }

    /// The 1-RTT PTO of path `active`, without the probes' backoff (RFC 9002 §6.2.1).
    pub fn base_core(&self, active: PathId, mad: u64) -> (r: u64)
        requires
            self.wf_r(),
            self.v().rtt.contains_key(active),
        ensures
            r == rtt_base(self.v().rtt[active], mad, PacketKind::OneRtt),
    {
        proof {
            lemma_smap_dom(self.slots@, self.n as nat, f_cc(), active);
            lemma_smap_dom(self.slots@, self.n as nat, f_rtt(), active);
        }
        let i = find_slot_core(&self.slots, self.n, active);
        proof {
            self.lemma_slot(i as int);
        }
        self.slots[i].rtt.base(mad, PacketKind::OneRtt)
    }

    /// What space `k`'s loss detection timer reads (RFC 9002 A.8), on no budget, for the connection's budget-free
    /// `next_timeout` (CONN-IF; ruling QC6A2-R2's pattern): its loss time, its last in-flight send, whether its probe is
    /// owed, and its PTO period on `active`. O(`MAX_PATHS` + `MAX_PTO_SHIFT`).
    pub fn timer_core(&self, k: PacketKind, active: PathId, mad: u64) -> (r: (Option<u64>, u64, bool, u64))
        requires
            self.wf_r(),
            self.v().rtt.contains_key(active),
        ensures
            r.0 == self.v().loss_time[sp(k)],
            r.1 == self.v().last_sent[sp(k)],
            r.2 == (self.v().probes_owed[sp(k)] > 0),
            r.3 == pto_period_spec(self.v(), active, k, mad),
    {
        proof {
            lemma_smap_dom(self.slots@, self.n as nat, f_cc(), active);
            lemma_smap_dom(self.slots@, self.n as nat, f_rtt(), active);
        }
        let i = find_slot_core(&self.slots, self.n, active);
        proof {
            self.lemma_slot(i as int);
        }
        let base = self.slots[i].rtt.base(mad, k);
        let mut d = base;
        let mut j: u32 = 0;
        while j < self.pto_count
            invariant
                self.wf_r(),
                j <= self.pto_count <= MAX_PTO_SHIFT,
                d == sat_shl(base, j as nat),
            decreases self.pto_count - j,
        {
            d = d.saturating_add(d);
            j = j + 1;
        }
        let x = Self::idx(k);
        (self.loss_time[x], self.last_sent[x], self.probes_owed[x] > 0, d)
    }

    /// Space `k`'s loss time, on no budget.
    pub fn loss_time_core(&self, k: PacketKind) -> (r: Option<u64>)
        requires
            self.wf_r(),
        ensures
            r == self.v().loss_time[sp(k)],
    {
        self.loss_time[Self::idx(k)]
    }

    /// Path `q`'s slot epoch (RFC 9000 §9.4: the controller reset count a record is stamped with), on no budget.
    /// O(`MAX_PATHS`).
    pub fn epoch_core(&self, q: PathId) -> (r: u32)
        requires
            self.wf_r(),
            self.v().cc.contains_key(q),
        ensures
            r == self.v().cc[q].epoch,
    {
        proof {
            lemma_smap_dom(self.slots@, self.n as nat, f_cc(), q);
            lemma_smap_dom(self.slots@, self.n as nat, f_rtt(), q);
        }
        let i = find_slot_core(&self.slots, self.n, q);
        proof {
            self.lemma_slot(i as int);
        }
        self.slots[i].cc.epoch()
    }

    /// QC6CUT5-R4: whether any space owes a probe, and whether fewer than three records can be taken (a datagram's
    /// packets at most), on no budget: four field reads.
    pub fn room_state_core(&self) -> (r: (bool, bool))
        requires
            self.wf_r(),
        ensures
            r.0 == (self.v().probes_owed[0] > 0 || self.v().probes_owed[1] > 0 || self.v().probes_owed[2] > 0),
            r.1 == (self.v().records_total + 3 > MAX_RECORDS),
    {
        (self.probes_owed[0] > 0 || self.probes_owed[1] > 0 || self.probes_owed[2] > 0, self.records_total > MAX_RECORDS - 3)
    }

    /// Whether space `k` counts at least five records, on no budget: one field read.
    pub fn has_five_core(&self, k: PacketKind) -> (r: bool)
        requires
            self.wf_r(),
        ensures
            r == (self.v().space_count[sp(k)] >= 5),
    {
        self.space_count[Self::idx(k)] >= 5
    }

    /// Whether space `k` owes a probe (D7), and whether a record can be taken once `n` more are (`N_DATA` for data, the
    /// rest kept for probes, D9), on no budget: two field reads.
    pub fn probe_state_core(&self, k: PacketKind, n: u64, top: bool) -> (r: (bool, bool))
        requires
            self.wf_r(),
            n <= 3,
        ensures
            r.0 == (self.v().probes_owed[sp(k)] > 0),
            r.1 == (self.v().records_total + n < if r.0 || top { MAX_RECORDS } else { N_DATA }),
    {
        let owed = self.probes_owed[Self::idx(k)] > 0;
        (owed, self.records_total < (if owed || top { MAX_RECORDS } else { N_DATA }) - n)
    }

    pub fn pto_period(&self, k: PacketKind, active: PathId, mad: u64, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf_r(),
            self.v().rtt.contains_key(active),
            old(b).n() >= x_rec(0),
        ensures
            r == pto_period_spec(self.v(), active, k, mad),
            r >= K_GRANULARITY_US,
            old(b).n() - final(b).n() <= x_rec(0),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        let i = self.find(active, Tracked(b));
        proof {
            self.lemma_slot(i as int);
        }
        let base = self.slots[i].rtt.base(mad, k);
        let mut d = base;
        let mut j: u32 = 0;
        while j < self.pto_count
            invariant
                b.asked() <= old(b).asked(),
                self.wf_r(),
                j <= self.pto_count <= MAX_PTO_SHIFT,
                d == sat_shl(base, j as nat),
                d >= K_GRANULARITY_US,
                old(b).n() >= 0x100,
                old(b).n() - b.n() <= 1 + MAX_PATHS + j,
            decreases self.pto_count - j,
        {
            tick(Tracked(b), 1);
            d = d.saturating_add(d);
            j = j + 1;
        }
        d
    }

    /// Slot `i` replaced by `x` (same id): the maps change at that id only.
    pub(in crate::recovery::state) proof fn lemma_set_slot(old: &Recovery, new: &Recovery, i: int, x: PathSlot)
        requires
            old.parts_ok(),
            0 <= i < old.n,
            x.id == old.slots@[i].id,
            new.slots@ == old.slots@.update(i, x),
            new.n == old.n,
        ensures
            distinct(new.slots@, new.n as nat),
            smap(new.slots@, new.n as nat, f_cc()) == smap(old.slots@, old.n as nat, f_cc()).insert(x.id, x.cc@),
            smap(new.slots@, new.n as nat, f_rtt()) == smap(old.slots@, old.n as nat, f_rtt()).insert(x.id, x.rtt@),
            x.rtt@ == old.slots@[i].rtt@ ==> smap(new.slots@, new.n as nat, f_rtt()) == smap(
                old.slots@,
                old.n as nat,
                f_rtt(),
            ),
            forall|k: int|
                0 <= k < 3 ==> #[trigger] smap(new.slots@, new.n as nat, f_sb(k)) == if x.touched[k] {
                    smap(old.slots@, old.n as nat, f_sb(k)).insert(x.id, x.bytes[k])
                } else {
                    smap(old.slots@, old.n as nat, f_sb(k)).remove(x.id)
                },
            forall|k: int|
                0 <= k < 3 && x.touched[k] == old.slots@[i].touched[k] && x.bytes[k] == old.slots@[i].bytes[k] ==> #[trigger] smap(
                    new.slots@,
                    new.n as nat,
                    f_sb(k),
                ) == smap(old.slots@, old.n as nat, f_sb(k)),
    {
        let n = old.n as nat;
        lemma_smap_update(old.slots@, n, f_cc(), i, x);
        lemma_smap_update(old.slots@, n, f_rtt(), i, x);
        assert(distinct(new.slots@, n)) by {
            assert forall|a: int, c: int| 0 <= a < c < n implies (#[trigger] new.slots@[a]).id != (
            #[trigger] new.slots@[c]).id by {
                assert(new.slots@[a].id == old.slots@[a].id && new.slots@[c].id == old.slots@[c].id);
            }
        }
        if x.rtt@ == old.slots@[i].rtt@ {
            lemma_smap_get(old.slots@, n, f_rtt(), i);
            assert(smap(old.slots@, n, f_rtt()).insert(x.id, x.rtt@) =~= smap(old.slots@, n, f_rtt()));
        }
        assert forall|k: int| 0 <= k < 3 implies #[trigger] smap(new.slots@, n, f_sb(k)) == if x.touched[k] {
            smap(old.slots@, n, f_sb(k)).insert(x.id, x.bytes[k])
        } else {
            smap(old.slots@, n, f_sb(k)).remove(x.id)
        } by {
            lemma_smap_update(old.slots@, n, f_sb(k), i, x);
        }
        {
            assert forall|k: int|
                0 <= k < 3 && x.touched[k] == old.slots@[i].touched[k] && x.bytes[k] == old.slots@[i].bytes[k] implies #[trigger] smap(
                new.slots@,
                n,
                f_sb(k),
            ) == smap(old.slots@, n, f_sb(k)) by {
                lemma_smap_update(old.slots@, n, f_sb(k), i, x);
                lemma_smap_get(old.slots@, n, f_sb(k), i);
                if x.touched[k] {
                    assert(smap(old.slots@, n, f_sb(k)).insert(x.id, x.bytes[k]) =~= smap(old.slots@, n, f_sb(k)));
                } else {
                    assert(smap(old.slots@, n, f_sb(k)).remove(x.id) =~= smap(old.slots@, n, f_sb(k)));
                }
            }
        }
    }

    /// The view's map and sequence fields read only the slots, the ring and the teardown.
    pub(in crate::recovery::state) proof fn lemma_v_frame(old: &Recovery, new: &Recovery)
        requires
            new.slots == old.slots,
            new.n == old.n,
            new.fifo == old.fifo,
            new.head == old.head,
            new.len == old.len,
            new.td0 == old.td0,
            new.td1 == old.td1,
            new.td2 == old.td2,
        ensures
            new.v().rtt == old.v().rtt,
            new.v().cc == old.v().cc,
            new.v().space_bytes == old.v().space_bytes,
            new.v().backlog == old.v().backlog,
            new.v().teardown == old.v().teardown,
            new.prefix() == old.prefix(),
            new.front_floor() == old.front_floor(),
    {
        assert(new.v().space_bytes =~= old.v().space_bytes);
        assert(new.backlog_v() =~= old.backlog_v());
    }

    /// `parts_ok` reads only the slots, the ring, the teardown, the generations and the lost counts.
    pub(in crate::recovery::state) proof fn lemma_parts_frame(old: &Recovery, new: &Recovery)
        requires
            old.parts_ok(),
            new.slots == old.slots,
            new.n == old.n,
            new.fifo == old.fifo,
            new.head == old.head,
            new.len == old.len,
            new.td0 == old.td0,
            new.td1 == old.td1,
            new.td2 == old.td2,
            new.space_gen == old.space_gen,
            new.lost_n == old.lost_n,
        ensures
            new.parts_ok(),
    {
        Self::lemma_v_frame(old, new);
        assert forall|j: int| 0 <= j < new.len implies #[trigger] bwf(new.at(j)) by {
            assert(new.at(j) == old.at(j));
        }
        assert forall|j: int| 1 <= j < new.len implies (#[trigger] new.at(j)).next@ == 0 by {
            assert(new.at(j) == old.at(j));
        }
        assert forall|j: int| 0 <= j < new.len implies est_ok(#[trigger] new.at(j), new.slots@, new.n as nat) by {
            assert(new.at(j) == old.at(j));
        }
        assert(new.backlog_v() =~= old.backlog_v());
    }

    /// `parts_ok` after slot `i` is replaced by `x` (same id) whose fold still matches the prefix.
    pub(in crate::recovery::state) proof fn lemma_parts_slot(old: &Recovery, new: &Recovery, i: int, x: PathSlot)
        requires
            old.parts_ok(),
            0 <= i < old.n,
            x.id == old.slots@[i].id,
            new.slots@ == old.slots@.update(i, x),
            new.n == old.n,
            new.fifo == old.fifo,
            new.head == old.head,
            new.len == old.len,
            new.td0 == old.td0,
            new.td1 == old.td1,
            new.td2 == old.td2,
            new.space_gen == old.space_gen,
            new.lost_n == old.lost_n,
            x.run@ == slot_fold(x, old.prefix(), old.front_floor()),
        ensures
            new.parts_ok(),
    {
        Self::lemma_set_slot(old, new, i, x);
        assert forall|j: int| 0 <= j < new.len implies #[trigger] bwf(new.at(j)) by {
            assert(new.at(j) == old.at(j));
        }
        assert forall|j: int| 1 <= j < new.len implies (#[trigger] new.at(j)).next@ == 0 by {
            assert(new.at(j) == old.at(j));
        }
        assert forall|j: int| 0 <= j < new.len implies est_ok(#[trigger] new.at(j), new.slots@, new.n as nat) by {
            assert(new.at(j) == old.at(j));
            lemma_est_kept(old.at(j), old.slots@, new.slots@, old.n as nat);
        }
        assert(new.backlog_v() =~= old.backlog_v());
        assert(new.prefix() == old.prefix());
        assert(new.front_floor() == old.front_floor());
        assert forall|j: int| 0 <= j < new.n implies (#[trigger] new.slots@[j]).run@ == slot_fold(
            new.slots@[j],
            new.prefix(),
            new.front_floor(),
        ) by {
            if j != i {
                assert(new.slots@[j] == old.slots@[j]);
            }
        }
    }

    /// `f == Some(k)` (`PacketKind` has no `PartialEq`).
    pub(in crate::recovery::state) fn first_is(f: Option<PacketKind>, k: PacketKind) -> (r: bool)
        ensures
            r == (f == Some(k)),
    {
        match f {
            Some(p) => Self::idx(p) == Self::idx(k),
            None => false,
        }
    }

    pub(in crate::recovery::state) fn idx(k: PacketKind) -> (i: usize)
        ensures
            i == sp(k),
            i < 3,
    {
        match k {
            PacketKind::Initial => 0,
            PacketKind::Handshake => 1,
            PacketKind::OneRtt => 2,
        }
    }

}

} // verus!
// The sizes `node_bytes`, `frame_bytes` and `fifo_slot_bytes` state (T7), checked by rustc.
const _: () = assert!(core::mem::size_of::<Node<SentRecord>>() == 104);
const _: () = assert!(core::mem::size_of::<RecFrame>() == 32);
const _: () = assert!(core::mem::size_of::<Slot<Batch>>() == 152);
