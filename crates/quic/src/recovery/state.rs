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
use byteq::capvec::{CapVec, Slot, SlotType};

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
    24
}

/// The FIFO's capacity: every batch holds a record, so at most `N` = `MAX_RECORDS` (`rec_inv`).
pub const FIFO_CAP: usize = 1024;

/// One detected batch (D18): its records not yet processed, in packet-number order, with their views.
pub struct Batch {
    pub tree: Tree<SentRecord>,
    pub space: usize,
    pub gen: u32,
    pub lost: bool,
    pub recs: Ghost<Seq<SpecRecord>>,
    pub next: Ghost<nat>,
}

impl SlotType for Batch {

}

pub open spec fn bview(b: Batch) -> SpecRecBatch {
    SpecRecBatch { lost: b.lost, space: b.space as nat, gen: b.gen, records: b.recs@, next: b.next@ }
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

pub open spec fn slot_fold(s: PathSlot, pre: Seq<SpecRecord>) -> SpecRun {
    pc_fold(pre, s.id, cc_key(s.cc@.epoch), rtt_key(s.rtt@.first_sample_time))
}

pub open spec fn blank_ok(b: Batch) -> bool {
    b.tree is None
}

/// A tree is non-empty exactly when it holds an entry.
pub proof fn lemma_tree_len<V>(t: Tree<V>)
    ensures
        (t is Some) == (seq(t).len() > 0),
{
    if t is Some {
        byteq::avl::lemma_seq_node(t);
    }
}

/// The slot of path `q` among the first `n`.
fn find_slot(slots: &[PathSlot; 4], n: usize, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (i: usize)
    requires
        n <= MAX_PATHS,
        exists|j: int| 0 <= j < n && (#[trigger] slots@[j]).id == q,
        old(b).n() >= 5,
    ensures
        i < n,
        slots@[i as int].id == q,
        old(b).n() - final(b).n() <= 5,
{
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n <= MAX_PATHS,
            forall|j: int| 0 <= j < i ==> (#[trigger] slots@[j]).id != q,
            exists|j: int| 0 <= j < n && (#[trigger] slots@[j]).id == q,
            old(b).n() - b.n() <= i,
            old(b).n() >= 5,
        decreases n - i,
    {
        tick(Tracked(b), 1);
        if slots[i].id == q {
            return i;
        }
        i = i + 1;
    }
    proof {
        let j = choose|j: int| 0 <= j < n && (#[trigger] slots@[j]).id == q;
        assert(slots@[j].id != q);
    }
    vstd::pervasive::unreached()
}

/// A tree of at most `N` entries is at most 21 high (wt-6 D14: `2^(h/2) <= N + 1 < 2^11`).
pub proof fn lemma_height21<V>(t: Tree<V>)
    requires
        avl_wf(t),
        seq(t).len() <= MAX_RECORDS,
    ensures
        byteq::avl::ht(t) <= 21,
{
    byteq::avl::lemma_height(t);
    vstd::arithmetic::power2::lemma2_to64();
    if byteq::avl::ht(t) / 2 >= 11 {
        if byteq::avl::ht(t) / 2 > 11 {
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(11, byteq::avl::ht(t) / 2);
        }
    }
}

/// The slots' views but the folds are unchanged (so are every map of the view).
pub open spec fn same_proj(a: PathSlot, c: PathSlot) -> bool {
    &&& a.id == c.id
    &&& a.cc@ == c.cc@
    &&& a.rtt@ == c.rtt@
    &&& a.bytes@ == c.bytes@
    &&& a.touched@ == c.touched@
}

/// Equal projections give equal maps.
pub proof fn lemma_maps_same(a: Seq<PathSlot>, c: Seq<PathSlot>, n: nat)
    requires
        n <= a.len(),
        n <= c.len(),
        forall|m: int| 0 <= m < n ==> same_proj(#[trigger] a[m], c[m]),
    ensures
        smap(a, n, f_cc()) == smap(c, n, f_cc()),
        smap(a, n, f_rtt()) == smap(c, n, f_rtt()),
        forall|k: int| 0 <= k < 3 ==> #[trigger] smap(a, n, f_sb(k)) == smap(c, n, f_sb(k)),
{
    lemma_smap_congr(a, c, n, f_cc(), f_cc());
    lemma_smap_congr(a, c, n, f_rtt(), f_rtt());
    assert forall|k: int| 0 <= k < 3 implies #[trigger] smap(a, n, f_sb(k)) == smap(c, n, f_sb(k)) by {
        assert forall|m: int| 0 <= m < n implies (#[trigger] a[m]).id == c[m].id && f_sb(k)(a[m]) == f_sb(k)(c[m]) by {
            assert(same_proj(a[m], c[m]));
        }
        lemma_smap_congr(a, c, n, f_sb(k), f_sb(k));
    }
}

/// D8: every slot's persistent-congestion fold takes record `r`.
fn fold_all(
    slots: &mut [PathSlot; 4],
    n: usize,
    time: u64,
    acked_before: bool,
    path: u64,
    ack_eliciting: bool,
    path_datagram: bool,
    epoch: u32,
    Ghost(r): Ghost<SpecRecord>,
    Tracked(b): Tracked<&mut Budget>,
)
    requires
        n <= MAX_PATHS,
        r.time == time,
        r.acked_before == acked_before,
        r.path == path,
        r.ack_eliciting == ack_eliciting,
        r.path_datagram == path_datagram,
        r.epoch == epoch,
        old(b).n() >= 4,
    ensures
        forall|m: int| 0 <= m < 4 ==> same_proj(#[trigger] final(slots)@[m], old(slots)@[m]),
        forall|m: int|
            0 <= m < n ==> (#[trigger] final(slots)@[m]).run@ == run_step(
                old(slots)@[m].run@,
                r,
                pc_eligible(
                    r,
                    old(slots)@[m].id,
                    cc_key(old(slots)@[m].cc@.epoch),
                    rtt_key(old(slots)@[m].rtt@.first_sample_time),
                ),
            ),
        old(b).n() - final(b).n() <= 4,
{
    let mut m: usize = 0;
    while m < n
        invariant
            m <= n <= MAX_PATHS,
            r.time == time,
            r.acked_before == acked_before,
            r.path == path,
            r.ack_eliciting == ack_eliciting,
            r.path_datagram == path_datagram,
            r.epoch == epoch,
            forall|a: int| 0 <= a < 4 ==> same_proj(#[trigger] slots@[a], old(slots)@[a]),
            forall|a: int|
                0 <= a < m ==> (#[trigger] slots@[a]).run@ == run_step(
                    old(slots)@[a].run@,
                    r,
                    pc_eligible(
                        r,
                        old(slots)@[a].id,
                        cc_key(old(slots)@[a].cc@.epoch),
                        rtt_key(old(slots)@[a].rtt@.first_sample_time),
                    ),
                ),
            forall|a: int| m <= a < 4 ==> #[trigger] slots@[a] == old(slots)@[a],
            old(b).n() >= 4,
            old(b).n() - b.n() <= m,
        decreases n - m,
    {
        tick(Tracked(b), 1);
        let mut x = slots[m];
        let el = x.id == path && ack_eliciting && !path_datagram && epoch == x.cc.epoch() && match x.rtt.first_sample_time() {
            Some(f) => time > f,
            None => false,
        };
        x.run.step(time, acked_before, el, Ghost(r));
        slots[m] = x;
        m = m + 1;
    }
}

/// §7.6.2's response on every slot whose fold found persistent congestion over the batch.
fn pc_all(slots: &mut [PathSlot; 4], n: usize, mad: u64, Tracked(b): Tracked<&mut Budget>)
    requires
        n <= MAX_PATHS,
        old(b).n() >= 4,
    ensures
        forall|m: int| 0 <= m < 4 ==> {
            let o = old(slots)@[m];
            let x = #[trigger] final(slots)@[m];
            let hit = m < n && o.run@.best > pc_duration(o.rtt@, mad);
            &&& x.id == o.id
            &&& x.run == o.run
            &&& x.bytes@ == o.bytes@
            &&& x.touched@ == o.touched@
            &&& x.cc@ == if hit {
                SpecPathCc { cwnd: MIN_CWND, recovery_start: None, ca_acked: 0, ..o.cc@ }
            } else {
                o.cc@
            }
            &&& x.rtt@ == if hit {
                SpecPathRtt { min: o.rtt@.latest, ..o.rtt@ }
            } else {
                o.rtt@
            }
        },
        old(b).n() - final(b).n() <= 4,
{
    let mut m: usize = 0;
    while m < n
        invariant
            m <= n <= MAX_PATHS,
            forall|a: int| 0 <= a < 4 ==> {
                let o = old(slots)@[a];
                let x = #[trigger] slots@[a];
                let hit = a < m && o.run@.best > pc_duration(o.rtt@, mad);
                &&& x.id == o.id
                &&& x.run == o.run
                &&& x.bytes@ == o.bytes@
                &&& x.touched@ == o.touched@
                &&& x.cc@ == if hit {
                    SpecPathCc { cwnd: MIN_CWND, recovery_start: None, ca_acked: 0, ..o.cc@ }
                } else {
                    o.cc@
                }
                &&& x.rtt@ == if hit {
                    SpecPathRtt { min: o.rtt@.latest, ..o.rtt@ }
                } else {
                    o.rtt@
                }
            },
            old(b).n() >= 4,
            old(b).n() - b.n() <= m,
        decreases n - m,
    {
        tick(Tracked(b), 1);
        let mut x = slots[m];
        if x.run.best() > x.rtt.pc_dur(mad) {
            x.cc.persistent();
            x.rtt.min_to_latest();
        }
        slots[m] = x;
        m = m + 1;
    }
}

/// A new batch starts every fold afresh.
fn reset_runs(slots: &mut [PathSlot; 4], n: usize, Tracked(b): Tracked<&mut Budget>)
    requires
        n <= MAX_PATHS,
        old(b).n() >= 4,
    ensures
        forall|m: int| 0 <= m < 4 ==> same_proj(#[trigger] final(slots)@[m], old(slots)@[m]),
        forall|m: int| 0 <= m < n ==> (#[trigger] final(slots)@[m]).run@ == run_empty(),
        old(b).n() - final(b).n() <= 4,
{
    let mut m: usize = 0;
    while m < n
        invariant
            m <= n <= MAX_PATHS,
            forall|a: int| 0 <= a < 4 ==> same_proj(#[trigger] slots@[a], old(slots)@[a]),
            forall|a: int| 0 <= a < m ==> (#[trigger] slots@[a]).run@ == run_empty(),
            old(b).n() >= 4,
            old(b).n() - b.n() <= m,
        decreases n - m,
    {
        tick(Tracked(b), 1);
        let mut x = slots[m];
        x.run = PcRun::new();
        slots[m] = x;
        m = m + 1;
    }
}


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

pub struct Recovery {
    slots: [PathSlot; 4],
    n: usize,
    pto_count: u32,
    loss_time: [Option<u64>; 3],
    probes_owed: [u8; 3],
    probe_first: Option<PacketKind>,
    burst_sent: u64,
    ack_only_last: [Option<(u64, u64, u64)>; 3],
    mark_next: [bool; 3],
    space_count: [u64; 3],
    space_gen: [u32; 3],
    records_total: u64,
    /// D9: per space, its live lost batches in the backlog (`lost_pending` in O(1)).
    lost_n: [u64; 3],
    fifo: CapVec<Batch>,
    head: usize,
    len: usize,
    /// The discarded Initial and Handshake stores (D11), freed a node per `pump_step`.
    td0: Tree<SentRecord>,
    td1: Tree<SentRecord>,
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
            probes_owed: self.probes_owed@.map_values(|x: u8| x as nat),
            probe_first: self.probe_first,
            burst_sent: self.burst_sent,
            ack_only_last: self.ack_only_last@,
            mark_next: self.mark_next@,
            space_bytes: Seq::new(3, |k: int| smap(self.slots@, self.n as nat, f_sb(k))),
            space_count: self.space_count@.map_values(|x: u64| x as nat),
            space_gen: self.space_gen@,
            records_total: self.records_total as nat,
            backlog: self.backlog_v(),
            teardown: seq(self.td0).len() + seq(self.td1).len(),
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
        &&& self.space_gen[0] == 0 ==> self.td0 is None
        &&& self.space_gen[1] == 0 ==> self.td1 is None
        &&& forall|i: int| 0 <= i < self.n ==> (#[trigger] self.slots@[i]).run@ == slot_fold(self.slots@[i], self.prefix())
        &&& forall|i: int| 0 <= i < 3 ==> #[trigger] self.lost_n[i] == lost_cnt(self.backlog_v(), self.space_gen@, i as nat)
    }

    pub closed spec fn wf_r(&self) -> bool {
        &&& rec_inv(self.v())
        &&& rec_acct(self.v())
        &&& self.parts_ok()
    }

    /// The slot of path `q`.
    fn find(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (i: usize)
        requires
            self.wf_r(),
            self.v().cc.contains_key(q),
            old(b).n() >= 5,
        ensures
            i < self.n,
            self.slots@[i as int].id == q,
            old(b).n() - final(b).n() <= 5,
    {
        proof {
            lemma_smap_dom(self.slots@, self.n as nat, f_cc(), q);
        }
        find_slot(&self.slots, self.n, q, Tracked(b))
    }

    fn blank() -> (r: Batch)
        ensures
            blank_ok(r),
    {
        Batch { tree: None, space: 0, gen: 0, lost: false, recs: Ghost(Seq::empty()), next: Ghost(0) }
    }

    proof fn lemma_view_init(&self, first: PathId)
        requires
            self.n == 1,
            self.slots@[0].id == first,
            self.slots@[0].rtt@ == rtt_init(),
            self.slots@[0].cc@ == cc_init(0),
            self.slots@[0].touched@ == seq![false, false, false],
            self.pto_count == 0,
            self.loss_time@ == seq![None::<u64>, None, None],
            self.probes_owed@ == seq![0u8, 0, 0],
            self.probe_first is None,
            self.burst_sent == 0,
            self.ack_only_last@ == seq![None::<(u64, u64, u64)>, None, None],
            self.mark_next@ == seq![false, false, false],
            self.space_count@ == seq![0u64, 0, 0],
            self.space_gen@ == seq![0u32, 0, 0],
            self.records_total == 0,
            self.len == 0,
            self.td0 is None,
            self.td1 is None,
        ensures
            self.v() == rec_init(first),
    {
        reveal_with_fuel(smap, 2);
        let v = self.v();
        let r = rec_init(first);
        assert(v.rtt =~= r.rtt);
        assert(v.cc =~= r.cc);
        assert(v.loss_time =~= r.loss_time);
        assert(v.probes_owed =~= r.probes_owed);
        assert(v.ack_only_last =~= r.ack_only_last);
        assert(v.mark_next =~= r.mark_next);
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
            old(b).n() >= x_rec(0),
        ensures
            r.wf_r(),
            r.v() == rec_init(first),
            old(b).n() - final(b).n() <= x_rec(0),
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
        let slots = [s0, s0, s0, s0];
        // `CapVec::new` writes every slot (R8).
        tick(Tracked(b), (FIFO_CAP + 1) as u64);
        let mut fifo: CapVec<Batch> = CapVec::new(FIFO_CAP);
        let mut i: usize = 0;
        while i < FIFO_CAP
            invariant
                i <= FIFO_CAP,
                fifo.wf(),
                fifo@.len() == i,
                fifo.cap() == FIFO_CAP,
                forall|j: int| 0 <= j < i ==> #[trigger] blank_ok(fifo@[j]),
                old(b).n() >= 0x1_0000,
                old(b).n() - b.n() == FIFO_CAP + 2 + i,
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
            probes_owed: [0, 0, 0],
            probe_first: None,
            burst_sent: 0,
            ack_only_last: [None, None, None],
            mark_next: [false, false, false],
            space_count: [0, 0, 0],
            space_gen: [0, 0, 0],
            records_total: 0,
            lost_n: [0, 0, 0],
            fifo,
            head: 0,
            len: 0,
            td0: None,
            td1: None,
        };
        proof {
            assert(r.loss_time@ =~= seq![None::<u64>, None, None]);
            assert(r.probes_owed@ =~= seq![0u8, 0, 0]);
            assert(r.ack_only_last@ =~= seq![None::<(u64, u64, u64)>, None, None]);
            assert(r.mark_next@ =~= seq![false, false, false]);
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

    /// Slot `i`'s view entries.
    proof fn lemma_slot(&self, i: int)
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
    proof fn lemma_lost(&self)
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
    {
        proof {
            lemma_rec_cost_values();
            lemma_tree_len(self.td0);
            lemma_tree_len(self.td1);
        }
        tick(Tracked(b), 1);
        self.len > 0 || self.td0.is_some() || self.td1.is_some()
    }

    pub fn send_room(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf_r(),
            self.v().cc.contains_key(q),
            old(b).n() >= x_rec(0),
        ensures
            r == send_room_spec(self.v(), q),
            old(b).n() - final(b).n() <= x_rec(0),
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
        if self.records_total >= N_DATA {
            return 0;
        }
        let c = self.slots[i].cc.cwnd();
        let bif = self.slots[i].cc.bif();
        let lp = self.lost_n[0] > 0 || self.lost_n[1] > 0 || self.lost_n[2] > 0;
        let gate = if lp {
            let h = if c / 2 >= MIN_CWND {
                c / 2
            } else {
                MIN_CWND
            };
            if c <= h {
                c
            } else {
                h
            }
        } else {
            c
        };
        let w = if gate >= bif {
            gate - bif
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

    pub fn pto_period(&self, k: PacketKind, active: PathId, mad: u64, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf_r(),
            self.v().rtt.contains_key(active),
            old(b).n() >= x_rec(0),
        ensures
            r == pto_period_spec(self.v(), active, k, mad),
            r >= K_GRANULARITY_US,
            old(b).n() - final(b).n() <= x_rec(0),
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
                self.wf_r(),
                j <= self.pto_count <= MAX_PTO_SHIFT,
                d == sat_shl(base, j as nat),
                old(b).n() >= 0x1_0000,
                old(b).n() - b.n() <= 6 + j,
            decreases self.pto_count - j,
        {
            tick(Tracked(b), 1);
            d = d.saturating_add(d);
            j = j + 1;
        }
        proof {
            crate::recovery::lemma_shl_grows(base, 0, self.pto_count as nat);
        }
        d
    }

    /// Slot `i` replaced by `x` (same id): the maps change at that id only.
    proof fn lemma_set_slot(old: &Recovery, new: &Recovery, i: int, x: PathSlot)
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
    proof fn lemma_v_frame(old: &Recovery, new: &Recovery)
        requires
            new.slots == old.slots,
            new.n == old.n,
            new.fifo == old.fifo,
            new.head == old.head,
            new.len == old.len,
            new.td0 == old.td0,
            new.td1 == old.td1,
        ensures
            new.v().rtt == old.v().rtt,
            new.v().cc == old.v().cc,
            new.v().space_bytes == old.v().space_bytes,
            new.v().backlog == old.v().backlog,
            new.v().teardown == old.v().teardown,
            new.prefix() == old.prefix(),
    {
        assert(new.v().space_bytes =~= old.v().space_bytes);
        assert(new.backlog_v() =~= old.backlog_v());
    }

    /// `parts_ok` reads only the slots, the ring, the teardown, the generations and the lost counts.
    proof fn lemma_parts_frame(old: &Recovery, new: &Recovery)
        requires
            old.parts_ok(),
            new.slots == old.slots,
            new.n == old.n,
            new.fifo == old.fifo,
            new.head == old.head,
            new.len == old.len,
            new.td0 == old.td0,
            new.td1 == old.td1,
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
        assert(new.backlog_v() =~= old.backlog_v());
    }

    /// `parts_ok` after slot `i` is replaced by `x` (same id) whose fold still matches the prefix.
    proof fn lemma_parts_slot(old: &Recovery, new: &Recovery, i: int, x: PathSlot)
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
            new.space_gen == old.space_gen,
            new.lost_n == old.lost_n,
            x.run@ == slot_fold(x, old.prefix()),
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
        assert(new.backlog_v() =~= old.backlog_v());
        assert(new.prefix() == old.prefix());
        assert forall|j: int| 0 <= j < new.n implies (#[trigger] new.slots@[j]).run@ == slot_fold(
            new.slots@[j],
            new.prefix(),
        ) by {
            if j != i {
                assert(new.slots@[j] == old.slots@[j]);
            }
        }
    }

    /// `f == Some(k)` (`PacketKind` has no `PartialEq`).
    fn first_is(f: Option<PacketKind>, k: PacketKind) -> (r: bool)
        ensures
            r == (f == Some(k)),
    {
        match f {
            Some(p) => Self::idx(p) == Self::idx(k),
            None => false,
        }
    }

    fn idx(k: PacketKind) -> (i: usize)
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

    pub fn on_ack_newly(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_newly(old(self).v(), final(self).v()),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        self.pto_count = 0;
        proof {
            Self::lemma_v_frame(old(self), self);
            Self::lemma_parts_frame(old(self), self);
            lemma_pres_small(old(self).v(), self.v(), PacketKind::Initial, 0, None, false, seq![false, false, false]);
        }
    }

    pub fn ack_only_clear(&mut self, k: PacketKind, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_ack_only_clear(old(self).v(), final(self).v(), k),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        let i = Self::idx(k);
        self.ack_only_last[i] = None;
        proof {
            Self::lemma_v_frame(old(self), self);
            Self::lemma_parts_frame(old(self), self);
            assert(self.v().ack_only_last =~= old(self).v().ack_only_last.update(sp(k), None));
            lemma_pres_small(old(self).v(), self.v(), k, 0, None, false, seq![false, false, false]);
        }
    }

    pub fn set_loss_time(&mut self, k: PacketKind, t: Option<u64>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_loss_time(old(self).v(), final(self).v(), k, t),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        let i = Self::idx(k);
        self.loss_time[i] = t;
        proof {
            Self::lemma_v_frame(old(self), self);
            Self::lemma_parts_frame(old(self), self);
            assert(self.v().loss_time =~= old(self).v().loss_time.update(sp(k), t));
            lemma_pres_small(old(self).v(), self.v(), k, 0, t, false, seq![false, false, false]);
        }
    }

    pub fn drop_probe(&mut self, k: PacketKind, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_drop_probe(old(self).v(), final(self).v(), k),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        let i = Self::idx(k);
        self.probes_owed[i] = 0;
        if Self::first_is(self.probe_first, k) {
            self.probe_first = None;
        }
        proof {
            Self::lemma_v_frame(old(self), self);
            Self::lemma_parts_frame(old(self), self);
            assert(self.v().probes_owed =~= old(self).v().probes_owed.update(sp(k), 0));
            lemma_pres_small(old(self).v(), self.v(), k, 0, None, false, seq![false, false, false]);
        }
    }

    pub fn burst_reset(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_burst_reset(old(self).v(), final(self).v()),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        self.burst_sent = 0;
        proof {
            Self::lemma_v_frame(old(self), self);
            Self::lemma_parts_frame(old(self), self);
            lemma_pres_small(old(self).v(), self.v(), PacketKind::Initial, 0, None, false, seq![false, false, false]);
        }
    }

    pub fn on_pto_fired(&mut self, k: PacketKind, others: [bool; 3], Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_pto_fired(old(self).v(), final(self).v(), k, others@),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        if self.pto_count < MAX_PTO_SHIFT {
            self.pto_count = self.pto_count + 1;
        }
        let i = Self::idx(k);
        if i == 0 || others[0] {
            self.probes_owed[0] = 1;
        }
        if i == 1 || others[1] {
            self.probes_owed[1] = 1;
        }
        if i == 2 || others[2] {
            self.probes_owed[2] = 1;
        }
        self.probe_first = Some(k);
        proof {
            Self::lemma_v_frame(old(self), self);
            Self::lemma_parts_frame(old(self), self);
            let o = old(self).v();
            assert(self.v().probes_owed =~= Seq::new(
                3,
                |j: int|
                    if j == sp(k) || others@[j] {
                        1nat
                    } else {
                        o.probes_owed[j]
                    },
            ));
            lemma_pres_small(o, self.v(), k, 0, None, false, others@);
        }
    }

    pub fn set_app_limited(&mut self, q: PathId, limited: bool, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            old(self).v().cc.contains_key(q),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_app_limited(old(self).v(), final(self).v(), q, limited),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        let i = self.find(q, Tracked(b));
        let mut x = self.slots[i];
        x.cc.set_app_limited(limited);
        self.slots[i] = x;
        proof {
            let o = old(self).v();
            old(self).lemma_slot(i as int);
            Self::lemma_set_slot(old(self), self, i as int, x);
            assert(self.v().space_bytes =~= o.space_bytes) by {
                assert(x.touched@ =~= old(self).slots@[i as int].touched@);
                assert(x.bytes@ =~= old(self).slots@[i as int].bytes@);
            }
            assert(self.backlog_v() =~= old(self).backlog_v());
            assert(self.prefix() == old(self).prefix());
            assert(self.v() == (SpecRecovery { cc: o.cc.insert(q, SpecPathCc { app_limited: limited, ..o.cc[q] }), ..o }));
            lemma_pres_small(o, self.v(), PacketKind::Initial, q, None, limited, seq![false, false, false]);
            Self::lemma_parts_slot(old(self), self, i as int, x);
        }
    }

    /// `sb` from slot `i`'s bytes.
    proof fn lemma_sb_slot(&self, i: int, k: int)
        requires
            self.parts_ok(),
            0 <= i < self.n,
            0 <= k < 3,
        ensures
            sb(self.v(), k, self.slots@[i].id) == if self.slots@[i].touched[k] {
                self.slots@[i].bytes[k]
            } else {
                0
            },
    {
        lemma_smap_get(self.slots@, self.n as nat, f_sb(k), i);
    }

    pub fn on_path_validated(&mut self, q: PathId, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            old(self).v().cc.contains_key(q),
            old(self).v().cc[q].epoch < u32::MAX,
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_validated(old(self).v(), final(self).v(), q),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        let i = self.find(q, Tracked(b));
        proof {
            old(self).lemma_slot(i as int);
        }
        let mut x = self.slots[i];
        x.cc.reset_validated();
        x.rtt = PathRtt::new();
        x.run = PcRun::new();
        self.slots[i] = x;
        proof {
            let o = old(self).v();
            Self::lemma_set_slot(old(self), self, i as int, x);
            assert(self.v().space_bytes =~= o.space_bytes) by {
                assert(x.touched@ =~= old(self).slots@[i as int].touched@);
                assert(x.bytes@ =~= old(self).slots@[i as int].bytes@);
            }
            assert(self.backlog_v() =~= old(self).backlog_v());
            assert(rec_step_validated(o, self.v(), q));
            lemma_pres_validated(o, self.v(), q);
            let pre = old(self).prefix();
            lemma_fold_none(pre, x.id, cc_key(x.cc@.epoch), rtt_key(x.rtt@.first_sample_time));
            Self::lemma_parts_slot(old(self), self, i as int, x);
        }
    }

    pub fn on_ack_sample(
        &mut self,
        k: PacketKind,
        q: PathId,
        latest: u64,
        ack_delay: u64,
        mad: u64,
        now: u64,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf_r(),
            old(self).v().rtt.contains_key(q),
            !old(self).v().rtt[q].has_sample ==> sent_by(old(self).v().backlog, q, now),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_sample(old(self).v(), final(self).v(), k, q, latest, ack_delay, mad, now),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
            assert(old(self).v().cc.dom() == old(self).v().rtt.dom());
        }
        tick(Tracked(b), 1);
        let i = self.find(q, Tracked(b));
        proof {
            old(self).lemma_slot(i as int);
        }
        let d = match k {
            PacketKind::Initial => 0,
            PacketKind::Handshake => ack_delay,
            PacketKind::OneRtt => if ack_delay <= mad {
                ack_delay
            } else {
                mad
            },
        };
        let mut x = self.slots[i];
        let first = !x.rtt.has_sample();
        x.rtt.update(latest, d, now);
        if first {
            x.run = PcRun::new();
        }
        self.slots[i] = x;
        proof {
            let o = old(self).v();
            Self::lemma_set_slot(old(self), self, i as int, x);
            assert(self.v().space_bytes =~= o.space_bytes) by {
                assert(x.touched@ =~= old(self).slots@[i as int].touched@);
                assert(x.bytes@ =~= old(self).slots@[i as int].bytes@);
            }
            assert(self.backlog_v() =~= old(self).backlog_v());
            assert(self.v().cc == o.cc) by {
                assert(o.cc.insert(q, x.cc@) =~= o.cc);
            }
            assert(rec_step_sample(o, self.v(), k, q, latest, ack_delay, mad, now));
            lemma_pres_sample(o, self.v(), k, q, latest, rtt_ack_delay(k, ack_delay, mad), mad, now);
            let pre = old(self).prefix();
            if first {
                // R4: every record of the front batch on `q` was sent by `now`, so none follows the first sample.
                assert forall|j: int| 0 <= j < pre.len() implies !pc_eligible(
                    #[trigger] pre[j],
                    x.id,
                    cc_key(x.cc@.epoch),
                    rtt_key(x.rtt@.first_sample_time),
                ) by {
                    assert(old(self).len > 0);
                    assert(o.backlog[0] == bview(old(self).at(0)));
                    assert(pre[j] == o.backlog[0].records[j]);
                }
                lemma_fold_none(pre, x.id, cc_key(x.cc@.epoch), rtt_key(x.rtt@.first_sample_time));
            }
            Self::lemma_parts_slot(old(self), self, i as int, x);
        }
    }

    pub fn add_path(&mut self, q: PathId, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            !old(self).v().cc.contains_key(q),
            old(self).v().cc.dom().len() < MAX_PATHS,
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_add_path(old(self).v(), final(self).v(), q),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
            lemma_smap_total(self.slots@, self.n as nat, f_cc(), q);
        }
        tick(Tracked(b), 1);
        let x = PathSlot {
            id: q,
            rtt: PathRtt::new(),
            cc: PathCc::new(0),
            run: PcRun::new(),
            bytes: [0, 0, 0],
            touched: [false, false, false],
        };
        let n = self.n;
        self.slots[n] = x;
        self.n = n + 1;
        proof {
            let o = old(self).v();
            let s0 = old(self).slots@;
            let nn = n as nat;
            assert(self.slots@ == s0.update(n as int, x));
            lemma_smap_push(s0, nn, f_cc(), x);
            lemma_smap_push(s0, nn, f_rtt(), x);
            assert forall|a: int, c: int| 0 <= a < c < self.n implies (#[trigger] self.slots@[a]).id != (
            #[trigger] self.slots@[c]).id by {
                if c == n {
                    assert(s0[a].id != q);
                }
            }
            assert forall|k: int| 0 <= k < 3 implies #[trigger] smap(self.slots@, self.n as nat, f_sb(k)) == smap(
                s0,
                nn,
                f_sb(k),
            ) by {
                lemma_smap_push(s0, nn, f_sb(k), x);
                lemma_smap_dom(s0, nn, f_sb(k), q);
                assert(smap(s0, nn, f_sb(k)).remove(q) =~= smap(s0, nn, f_sb(k)));
            }
            assert(self.v().space_bytes =~= o.space_bytes);
            assert(self.backlog_v() =~= old(self).backlog_v());
            assert(rec_step_add_path(o, self.v(), q));
            lemma_pres_add_path(o, self.v(), q);
            let pre = old(self).prefix();
            assert(self.prefix() == pre);
            assert forall|j: int| 0 <= j < pre.len() implies !pc_eligible(
                #[trigger] pre[j],
                q,
                cc_key(0),
                rtt_key(None),
            ) by {}
            lemma_fold_none(pre, q, cc_key(0), rtt_key(None));
            assert forall|j: int| 0 <= j < self.len implies #[trigger] bwf(self.at(j)) by {
                assert(self.at(j) == old(self).at(j));
            }
            assert forall|j: int| 1 <= j < self.len implies (#[trigger] self.at(j)).next@ == 0 by {
                assert(self.at(j) == old(self).at(j));
            }
            assert forall|j: int| 0 <= j < self.n implies (#[trigger] self.slots@[j]).run@ == slot_fold(
                self.slots@[j],
                self.prefix(),
            ) by {
                if j < n {
                    assert(self.slots@[j] == s0[j]);
                }
            }
        }
    }

    pub fn on_sent(
        &mut self,
        k: PacketKind,
        pn: u64,
        time: u64,
        q: PathId,
        size: u64,
        in_flight: bool,
        probe: bool,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf_r(),
            old(self).v().cc.contains_key(q),
            size <= MAX_DATAGRAM,
            in_flight ==> old(self).v().records_total < MAX_RECORDS,
            in_flight && !probe ==> size <= send_room_spec(old(self).v(), q),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_sent(old(self).v(), final(self).v(), k, pn, time, q, size, in_flight, probe),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        let i = Self::idx(k);
        if !in_flight {
            self.ack_only_last[i] = Some((pn, time, q));
            proof {
                Self::lemma_v_frame(old(self), self);
                Self::lemma_parts_frame(old(self), self);
                assert(self.v().ack_only_last =~= old(self).v().ack_only_last.update(sp(k), Some((pn, time, q))));
                lemma_pres_sent(old(self).v(), self.v(), k, pn, time, q, size, in_flight, probe);
            }
            return;
        }
        let j = self.find(q, Tracked(b));
        proof {
            old(self).lemma_slot(j as int);
            old(self).lemma_sb_slot(j as int, i as int);
            let o = old(self).v();
            assert(o.cc[q].bytes_in_flight == sb(o, 0, q) + sb(o, 1, q) + sb(o, 2, q));
            assert(o.space_count[i as int] <= o.records_total);
        }
        let mut x = self.slots[j];
        let base = if x.touched[i] {
            x.bytes[i]
        } else {
            0
        };
        x.cc.add_bytes(size);
        x.bytes[i] = base + size;
        x.touched[i] = true;
        self.slots[j] = x;
        self.space_count[i] = self.space_count[i] + 1;
        self.records_total = self.records_total + 1;
        self.mark_next[i] = false;
        if probe {
            self.probes_owed[i] = 0;
            if Self::first_is(self.probe_first, k) {
                self.probe_first = None;
            }
        } else {
            self.burst_sent = self.burst_sent.saturating_add(size);
        }
        proof {
            let o = old(self).v();
            let v = self.v();
            Self::lemma_set_slot(old(self), self, j as int, x);
            assert forall|kk: int| 0 <= kk < 3 && kk != i implies #[trigger] smap(self.slots@, self.n as nat, f_sb(kk))
                == smap(old(self).slots@, old(self).n as nat, f_sb(kk)) by {
                assert(x.touched[kk] == old(self).slots@[j as int].touched[kk]);
                assert(x.bytes[kk] == old(self).slots@[j as int].bytes[kk]);
            }
            assert(v.space_bytes =~= o.space_bytes.update(i as int, o.space_bytes[i as int].insert(q, (sb(o, i as int, q) + size) as u64)));
            assert(v.space_count =~= o.space_count.update(i as int, o.space_count[i as int] + 1));
            assert(v.mark_next =~= o.mark_next.update(i as int, false));
            if probe {
                assert(v.probes_owed =~= o.probes_owed.update(i as int, 0));
            } else {
                assert(v.probes_owed =~= o.probes_owed);
            }
            assert(self.backlog_v() =~= old(self).backlog_v());
            assert(rec_step_sent(o, v, k, pn, time, q, size, in_flight, probe));
            lemma_pres_sent(o, v, k, pn, time, q, size, in_flight, probe);
            Self::lemma_parts_slot(old(self), self, j as int, x);
        }
    }

    /// Ring positions: the `j`-th from `h` wraps once at most.
    proof fn lemma_ring_ix(h: int, j: int)
        requires
            0 <= h < FIFO_CAP,
            0 <= j < FIFO_CAP,
        ensures
            (h + j) % (FIFO_CAP as int) == if h + j < FIFO_CAP {
                h + j
            } else {
                h + j - FIFO_CAP
            },
    {
    }

    /// The ring with batch `x` written at its end.
    proof fn lemma_ring_push(old: &Recovery, new: &Recovery, x: Batch)
        requires
            old.parts_ok(),
            old.len < FIFO_CAP,
            new.head == old.head,
            new.len == old.len + 1,
            new.fifo@ == old.fifo@.update((old.head + old.len) % (FIFO_CAP as int), x),
        ensures
            forall|j: int| 0 <= j < old.len ==> #[trigger] new.at(j) == old.at(j),
            new.at(old.len as int) == x,
            new.backlog_v() == old.backlog_v().push(bview(x)),
            forall|j: int|
                0 <= j < FIFO_CAP && (j - new.head + FIFO_CAP) % (FIFO_CAP as int) >= new.len ==> #[trigger] new.fifo@[j] == old.fifo@[j]
                    && (j - old.head + FIFO_CAP) % (FIFO_CAP as int) >= old.len,
    {
        let h = old.head as int;
        let l = old.len as int;
        Self::lemma_ring_ix(h, l);
        assert forall|j: int| 0 <= j < old.len implies #[trigger] new.at(j) == old.at(j) by {
            Self::lemma_ring_ix(h, j);
        }
        assert(new.backlog_v() =~= old.backlog_v().push(bview(x)));
        assert forall|j: int| 0 <= j < FIFO_CAP && (j - new.head + FIFO_CAP) % (FIFO_CAP as int) >= new.len implies #[trigger] new.fifo@[j]
            == old.fifo@[j] && (j - old.head + FIFO_CAP) % (FIFO_CAP as int) >= old.len by {
            Self::lemma_ring_ix(0, if j - h + FIFO_CAP < FIFO_CAP { j - h + FIFO_CAP } else { j - h });
        }
    }

    pub fn push_batch(
        &mut self,
        k: PacketKind,
        lost: bool,
        tree: Tree<SentRecord>,
        recs: Ghost<Seq<SpecRecord>>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf_r(),
            old(self).v().backlog.len() < MAX_RECORDS,
            0 < recs@.len(),
            recs@.len() == seq(tree).len(),
            forall|i: int| 0 <= i < recs@.len() ==> rec_matches(#[trigger] seq(tree)[i].1, recs@[i]),
            forall|i: int|
                0 <= i < recs@.len() ==> old(self).v().cc.contains_key(#[trigger] recs@[i].path) && recs@[i].size
                    <= MAX_DATAGRAM,
            avl_wf(tree),
            forall|i: int| 0 <= i < seq(tree).len() ==> (#[trigger] seq(tree)[i]).1.rec_ok(),
            forall|i: int|
                0 <= i < recs@.len() ==> (#[trigger] recs@[i]).epoch <= old(self).v().cc[recs@[i].path].epoch,
            bl_count(old(self).v(), k) + recs@.len() <= old(self).v().space_count[sp(k)],
            forall|q: PathId|
                bl_bytes(old(self).v(), k, q) + bytes_on(recs@, q) <= #[trigger] sb(old(self).v(), sp(k), q),
            forall|q: PathId|
                #[trigger] sb(old(self).v(), sp(k), q) - bl_bytes(old(self).v(), k, q) - bytes_on(recs@, q)
                    <= MAX_DATAGRAM * (old(self).v().space_count[sp(k)] - bl_count(old(self).v(), k)
                    - recs@.len()),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_push(old(self).v(), final(self).v(), k, lost, recs@),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
            let o = old(self).v();
            assert(o.space_count[sp(k)] <= o.records_total);
            assert(bwf(Batch { tree, space: sp(k) as usize, gen: o.space_gen[sp(k)], lost, recs, next: Ghost(0) })) by {
                assert forall|j: int| 0 <= j < seq(tree).len() implies rec_matches(#[trigger] seq(tree)[j].1, recs@[0 + j]) by {}
            }
        }
        tick(Tracked(b), 1);
        let i = Self::idx(k);
        let x = Batch { tree, space: i, gen: self.space_gen[i], lost, recs, next: Ghost(0) };
        let p = (self.head + self.len) % FIFO_CAP;
        let _blank = self.fifo.replace(p, x);
        self.len = self.len + 1;
        if lost {
            proof {
                lemma_lost_le(old(self).backlog_v(), old(self).space_gen@, i as nat);
            }
            self.lost_n[i] = self.lost_n[i] + 1;
        }
        proof {
            Self::lemma_push_done(old(self), self, x, k, lost, recs@);
        }
    }

    /// `push_batch`'s state: the ring grew by `x` and the lost count of its space by `lost`.
    #[verifier::spinoff_prover]
    proof fn lemma_push_done(old: &Recovery, new: &Recovery, x: Batch, k: PacketKind, lost: bool, recs: Seq<SpecRecord>)
        requires
            old.wf_r(),
            old.v().backlog.len() < MAX_RECORDS,
            0 < recs.len(),
            forall|i: int|
                0 <= i < recs.len() ==> old.v().cc.contains_key(#[trigger] recs[i].path) && recs[i].size
                    <= MAX_DATAGRAM,
            forall|i: int| 0 <= i < recs.len() ==> (#[trigger] recs[i]).epoch <= old.v().cc[recs[i].path].epoch,
            bl_count(old.v(), k) + recs.len() <= old.v().space_count[sp(k)],
            forall|q: PathId| bl_bytes(old.v(), k, q) + bytes_on(recs, q) <= #[trigger] sb(old.v(), sp(k), q),
            forall|q: PathId|
                #[trigger] sb(old.v(), sp(k), q) - bl_bytes(old.v(), k, q) - bytes_on(recs, q) <= MAX_DATAGRAM * (
                old.v().space_count[sp(k)] - bl_count(old.v(), k) - recs.len()),
            bwf(x),
            x.space == sp(k),
            x.gen == old.space_gen[sp(k)],
            x.lost == lost,
            x.recs@ == recs,
            x.next@ == 0,
            new.fifo.wf(),
            new.fifo.cap() == old.fifo.cap(),
            new.fifo@ == old.fifo@.update((old.head + old.len) % (FIFO_CAP as int), x),
            new.head == old.head,
            new.len == old.len + 1,
            new.lost_n@ == if lost {
                old.lost_n@.update(sp(k), (old.lost_n[sp(k)] + 1) as u64)
            } else {
                old.lost_n@
            },
            new.slots == old.slots,
            new.n == old.n,
            new.pto_count == old.pto_count,
            new.loss_time == old.loss_time,
            new.probes_owed == old.probes_owed,
            new.probe_first == old.probe_first,
            new.burst_sent == old.burst_sent,
            new.ack_only_last == old.ack_only_last,
            new.mark_next == old.mark_next,
            new.space_count == old.space_count,
            new.space_gen == old.space_gen,
            new.records_total == old.records_total,
            new.td0 == old.td0,
            new.td1 == old.td1,
        ensures
            new.wf_r(),
            rec_step_push(old.v(), new.v(), k, lost, recs),
    {
        let o = old.v();
        let sx = SpecRecBatch { lost, space: sp(k) as nat, gen: o.space_gen[sp(k)], records: recs, next: 0 };
        assert(bview(x) == sx);
        Self::lemma_ring_push(old, new, x);
        Self::lemma_v_frame_ring(old, new);
        let v = new.v();
        assert(v.backlog == o.backlog.push(sx));
        assert(v == (SpecRecovery { backlog: o.backlog.push(sx), ..o }));
        lemma_pres_push(o, v, k, lost, recs);
        assert forall|j: int| 0 <= j < new.len implies #[trigger] bwf(new.at(j)) by {
            if j < old.len {
                assert(new.at(j) == old.at(j));
            }
        }
        assert forall|j: int| 1 <= j < new.len implies (#[trigger] new.at(j)).next@ == 0 by {
            if j < old.len {
                assert(new.at(j) == old.at(j));
            }
        }
        assert forall|j: int| 0 <= j < FIFO_CAP && (j - new.head + FIFO_CAP) % (FIFO_CAP as int) >= new.len implies #[trigger] blank_ok(
            new.fifo@[j],
        ) by {}
        assert forall|j: int| 0 <= j < 3 implies #[trigger] new.lost_n[j] == lost_cnt(
            new.backlog_v(),
            new.space_gen@,
            j as nat,
        ) by {
            lemma_lost_push(old.backlog_v(), sx, old.space_gen@, j as nat);
            vstd::array::lemma_array_index(new.lost_n, j);
            vstd::array::lemma_array_index(old.lost_n, j);
            assert(old.lost_n[j] == lost_cnt(old.backlog_v(), old.space_gen@, j as nat));
            lemma_lost_le(old.backlog_v(), old.space_gen@, j as nat);
            assert(new.backlog_v() == old.backlog_v().push(sx));
            if lost && j == sp(k) {
                assert(new.lost_n@[j] == old.lost_n@[j] + 1);
            } else {
                assert(new.lost_n@[j] == old.lost_n@[j]);
            }
        }
        if old.len > 0 {
            assert(new.at(0) == old.at(0));
        } else {
            assert(new.at(0) == x);
            assert(recs.take(0) =~= Seq::<SpecRecord>::empty());
        }
        assert(new.prefix() == old.prefix());
        assert forall|j: int| 0 <= j < new.n implies (#[trigger] new.slots@[j]).run@ == slot_fold(
            new.slots@[j],
            new.prefix(),
        ) by {}
    }

    /// The view fields that read the slots and teardown, when only the ring moved.
    proof fn lemma_v_frame_ring(old: &Recovery, new: &Recovery)
        requires
            new.slots == old.slots,
            new.n == old.n,
            new.td0 == old.td0,
            new.td1 == old.td1,
        ensures
            new.v().rtt == old.v().rtt,
            new.v().cc == old.v().cc,
            new.v().space_bytes == old.v().space_bytes,
            new.v().teardown == old.v().teardown,
    {
        assert(new.v().space_bytes =~= old.v().space_bytes);
    }

    pub open spec fn sbv(s: PathSlot, i: int) -> u64 {
        if s.touched[i] {
            s.bytes[i]
        } else {
            0
        }
    }

    /// Slot `x` is `o` with space `i`'s bytes removed from its path's flight (D11).
    pub open spec fn disc_slot(x: PathSlot, o: PathSlot, i: int) -> bool {
        &&& x.id == o.id
        &&& x.rtt == o.rtt
        &&& x.run == o.run
        &&& x.cc@ == (SpecPathCc { bytes_in_flight: sub0(o.cc@.bytes_in_flight, Self::sbv(o, i)), ..o.cc@ })
        &&& x.touched@ == o.touched@.update(i, false)
        &&& x.bytes@ == o.bytes@.update(i, 0)
    }

    pub fn on_discard(&mut self, k: PacketKind, store: Tree<SentRecord>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            !(k is OneRtt),
            old(self).v().space_gen[sp(k)] < u32::MAX,
            old(self).v().space_gen[sp(k)] == 0,
            avl_wf(store),
            forall|i: int| 0 <= i < seq(store).len() ==> (#[trigger] seq(store)[i]).1.rec_ok(),
            seq(store).len() + bl_count(old(self).v(), k) <= old(self).v().space_count[sp(k)],
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_discard(old(self).v(), final(self).v(), k, seq(store).len()),
            old(b).n() - final(b).n() <= x_rec(0),
    {
        proof {
            lemma_rec_cost_values();
            let o = old(self).v();
            assert(o.space_count[sp(k)] <= o.records_total);
        }
        tick(Tracked(b), 1);
        let i = Self::idx(k);
        let mut j: usize = 0;
        while j < self.n
            invariant
                self.n == old(self).n,
                self.n <= MAX_PATHS,
                i < 3,
                j <= self.n,
                forall|m: int| 0 <= m < j ==> Self::disc_slot(#[trigger] self.slots@[m], old(self).slots@[m], i as int),
                forall|m: int| j <= m < 4 ==> #[trigger] self.slots@[m] == old(self).slots@[m],
                self.pto_count == old(self).pto_count,
                self.loss_time == old(self).loss_time,
                self.probes_owed == old(self).probes_owed,
                self.probe_first == old(self).probe_first,
                self.burst_sent == old(self).burst_sent,
                self.ack_only_last == old(self).ack_only_last,
                self.mark_next == old(self).mark_next,
                self.space_count == old(self).space_count,
                self.space_gen == old(self).space_gen,
                self.records_total == old(self).records_total,
                self.lost_n == old(self).lost_n,
                self.fifo == old(self).fifo,
                self.head == old(self).head,
                self.len == old(self).len,
                self.td0 == old(self).td0,
                self.td1 == old(self).td1,
                old(b).n() >= 0x1_0000,
                old(b).n() - b.n() <= 1 + j,
            decreases self.n - j,
        {
            tick(Tracked(b), 1);
            let mut x = self.slots[j];
            let v = if x.touched[i] {
                x.bytes[i]
            } else {
                0
            };
            x.cc.sub_bytes(v);
            x.bytes[i] = 0;
            x.touched[i] = false;
            proof {
                assert(x.touched@ =~= self.slots@[j as int].touched@.update(i as int, false));
                assert(x.bytes@ =~= self.slots@[j as int].bytes@.update(i as int, 0));
            }
            self.slots[j] = x;
            j = j + 1;
        }
        self.records_total = self.records_total - self.space_count[i];
        self.space_count[i] = 0;
        self.space_gen[i] = self.space_gen[i] + 1;
        self.lost_n[i] = 0;
        self.loss_time[i] = None;
        self.probes_owed[i] = 0;
        if Self::first_is(self.probe_first, k) {
            self.probe_first = None;
        }
        self.ack_only_last[i] = None;
        self.mark_next[i] = false;
        self.pto_count = 0;
        let ghost nodes = seq(store).len();
        if i == 0 {
            self.td0 = store;
        } else {
            self.td1 = store;
        }
        proof {
            Self::lemma_discard_done(old(self), self, k, nodes);
        }
    }

    #[verifier::spinoff_prover]
    proof fn lemma_discard_done(old: &Recovery, new: &Recovery, k: PacketKind, nodes: nat)
        requires
            old.wf_r(),
            !(k is OneRtt),
            old.v().space_gen[sp(k)] == 0,
            nodes + bl_count(old.v(), k) <= old.v().space_count[sp(k)],
            new.n == old.n,
            forall|m: int| 0 <= m < old.n ==> Self::disc_slot(#[trigger] new.slots@[m], old.slots@[m], sp(k)),
            new.pto_count == 0,
            new.loss_time@ == old.loss_time@.update(sp(k), None),
            new.probes_owed@ == old.probes_owed@.update(sp(k), 0),
            new.probe_first == if old.probe_first == Some(k) {
                None
            } else {
                old.probe_first
            },
            new.burst_sent == old.burst_sent,
            new.ack_only_last@ == old.ack_only_last@.update(sp(k), None),
            new.mark_next@ == old.mark_next@.update(sp(k), false),
            new.space_count@ == old.space_count@.update(sp(k), 0),
            new.space_gen@ == old.space_gen@.update(sp(k), (old.space_gen[sp(k)] + 1) as u32),
            new.records_total == old.records_total - old.space_count[sp(k)],
            new.lost_n@ == old.lost_n@.update(sp(k), 0),
            new.fifo == old.fifo,
            new.head == old.head,
            new.len == old.len,
            sp(k) == 0 ==> new.td1 == old.td1 && tree_ok(new.td0) && seq(new.td0).len() == nodes,
            sp(k) == 1 ==> new.td0 == old.td0 && tree_ok(new.td1) && seq(new.td1).len() == nodes,
        ensures
            new.wf_r(),
            rec_step_discard(old.v(), new.v(), k, nodes),
    {
        let o = old.v();
        let v = new.v();
        let i = sp(k);
        let n = old.n as nat;
        assert(old.td0 is None || i != 0);
        assert(old.td1 is None || i != 1);
        assert(seq::<SentRecord>(None) =~= Seq::empty());
        // The slots' maps.
        assert(distinct(new.slots@, n)) by {
            assert forall|a: int, c: int| 0 <= a < c < n implies (#[trigger] new.slots@[a]).id != (
            #[trigger] new.slots@[c]).id by {
                assert(Self::disc_slot(new.slots@[a], old.slots@[a], i));
                assert(Self::disc_slot(new.slots@[c], old.slots@[c], i));
            }
        }
        lemma_smap_congr(new.slots@, old.slots@, n, f_rtt(), f_rtt());
        let ccm = Map::new(
            o.cc.dom(),
            |q: PathId| SpecPathCc { bytes_in_flight: sub0(o.cc[q].bytes_in_flight, sb(o, i, q)), ..o.cc[q] },
        );
        assert forall|q: PathId| #[trigger] v.cc.contains_key(q) == ccm.contains_key(q) && (v.cc.contains_key(q)
            ==> v.cc[q] == ccm[q]) by {
            lemma_smap_total(new.slots@, n, f_cc(), q);
            lemma_smap_total(old.slots@, n, f_cc(), q);
            if exists|m: int| 0 <= m < n && (#[trigger] old.slots@[m]).id == q {
                let m = choose|m: int| 0 <= m < n && (#[trigger] old.slots@[m]).id == q;
                assert(Self::disc_slot(new.slots@[m], old.slots@[m], i));
                lemma_smap_get(new.slots@, n, f_cc(), m);
                lemma_smap_get(old.slots@, n, f_cc(), m);
                old.lemma_sb_slot(m, i);
            }
            if exists|m: int| 0 <= m < n && (#[trigger] new.slots@[m]).id == q {
                let m = choose|m: int| 0 <= m < n && (#[trigger] new.slots@[m]).id == q;
                assert(Self::disc_slot(new.slots@[m], old.slots@[m], i));
            }
        }
        assert(v.cc =~= ccm);
        assert forall|kk: int| 0 <= kk < 3 implies #[trigger] v.space_bytes[kk] == if kk == i {
            Map::<PathId, u64>::empty()
        } else {
            o.space_bytes[kk]
        } by {
            if kk == i {
                assert forall|q: PathId| !(#[trigger] smap(new.slots@, n, f_sb(kk)).contains_key(q)) by {
                    lemma_smap_dom(new.slots@, n, f_sb(kk), q);
                    if smap(new.slots@, n, f_sb(kk)).contains_key(q) {
                        let m = choose|m: int| 0 <= m < n && (#[trigger] new.slots@[m]).id == q && f_sb(kk)(new.slots@[m]) is Some;
                        assert(Self::disc_slot(new.slots@[m], old.slots@[m], i));
                        assert(!new.slots@[m].touched@[i]);
                    }
                }
                assert(smap(new.slots@, n, f_sb(kk)) =~= Map::<PathId, u64>::empty());
            } else {
                assert forall|m: int| 0 <= m < n implies (#[trigger] new.slots@[m]).id == old.slots@[m].id && f_sb(kk)(
                    new.slots@[m],
                ) == f_sb(kk)(old.slots@[m]) by {
                    assert(Self::disc_slot(new.slots@[m], old.slots@[m], i));
                    assert(new.slots@[m].touched@[kk] == old.slots@[m].touched@[kk]);
                    assert(new.slots@[m].bytes@[kk] == old.slots@[m].bytes@[kk]);
                }
                lemma_smap_congr(new.slots@, old.slots@, n, f_sb(kk), f_sb(kk));
            }
        }
        assert(v.space_bytes =~= o.space_bytes.update(i, Map::empty()));
        assert(v.loss_time =~= o.loss_time.update(i, None));
        assert(v.probes_owed =~= o.probes_owed.update(i, 0));
        assert(v.ack_only_last =~= o.ack_only_last.update(i, None));
        assert(v.mark_next =~= o.mark_next.update(i, false));
        assert(v.space_count =~= o.space_count.update(i, 0));
        assert(new.backlog_v() =~= old.backlog_v());
        assert(v.teardown == o.teardown + nodes);
        assert(rec_step_discard(o, v, k, nodes));
        lemma_pres_discard(o, v, k, nodes);
        // `parts_ok`
        assert forall|j: int| 0 <= j < new.len implies #[trigger] bwf(new.at(j)) by {
            assert(new.at(j) == old.at(j));
        }
        assert forall|j: int| 1 <= j < new.len implies (#[trigger] new.at(j)).next@ == 0 by {
            assert(new.at(j) == old.at(j));
        }
        assert forall|j: int| 0 <= j < 3 implies #[trigger] new.lost_n[j] == lost_cnt(
            new.backlog_v(),
            new.space_gen@,
            j as nat,
        ) by {
            assert forall|jj: int| 0 <= jj < o.backlog.len() implies (#[trigger] o.backlog[jj]).space < o.space_gen.len()
                && o.backlog[jj].gen <= o.space_gen[o.backlog[jj].space as int] by {
                let bb = o.backlog[jj];
            }
            lemma_lost_discard(old.backlog_v(), old.space_gen@, i, j as nat);
            vstd::array::lemma_array_index(new.lost_n, j);
            vstd::array::lemma_array_index(old.lost_n, j);
        }
        assert(new.prefix() == old.prefix());
        assert forall|j: int| 0 <= j < new.n implies (#[trigger] new.slots@[j]).run@ == slot_fold(
            new.slots@[j],
            new.prefix(),
        ) by {
            assert(Self::disc_slot(new.slots@[j], old.slots@[j], i));
        }
    }

    /// D11, D18: one node of a discarded store freed.
    fn pump_td(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            old(self).td0 is Some || old(self).td1 is Some,
            old(b).n() >= c_pop() * 22 + 1,
        ensures
            final(self).wf_r(),
            final(self).v() == (SpecRecovery { teardown: (old(self).v().teardown - 1) as nat, ..old(self).v() }),
            old(b).n() - final(b).n() <= c_pop() * 22 + 1,
    {
        tick(Tracked(b), 1);
        let first = self.td0.is_some();
        let t = if first {
            self.td0.take()
        } else {
            self.td1.take()
        };
        proof {
            lemma_height21(t);
        }
        let (t2, _k, _rec) = byteq::avl::pop_min_b(t, Tracked(b));
        proof {
            assert(seq(t2).len() + 1 == seq(t).len()) by {
                assert(seq(t).len() == (seq![(_k, _rec)] + seq(t2)).len());
            }
            assert forall|j: int| 0 <= j < seq(t2).len() implies (#[trigger] seq(t2)[j]).1.rec_ok() by {
                assert(seq(t2)[j] == seq(t)[j + 1]);
            }
        }
        if first {
            self.td0 = t2;
        } else {
            self.td1 = t2;
        }
        proof {
            let o = old(self).v();
            assert(self.v().space_bytes =~= o.space_bytes);
            assert(self.backlog_v() =~= old(self).backlog_v());
            assert(self.v() == (SpecRecovery { teardown: (o.teardown - 1) as nat, ..o }));
            lemma_tree_len(old(self).td0);
            lemma_tree_len(old(self).td1);
            assert(o.teardown > 0);
            lemma_pres_pump(o, self.v(), 0, 0);
            assert forall|j: int| 0 <= j < self.len implies #[trigger] bwf(self.at(j)) by {
                assert(self.at(j) == old(self).at(j));
            }
            assert forall|j: int| 1 <= j < self.len implies (#[trigger] self.at(j)).next@ == 0 by {
                assert(self.at(j) == old(self).at(j));
            }
            assert(self.prefix() == old(self).prefix());
            assert(old(self).space_gen[0] == 0 ==> old(self).td0 is None);
        }
    }

    /// The ring with its front batch rewritten in place.
    proof fn lemma_ring_front(old: &Recovery, new: &Recovery, x: Batch)
        requires
            old.parts_ok(),
            old.len > 0,
            new.head == old.head,
            new.len == old.len,
            new.fifo@ == old.fifo@.update(old.head as int, x),
        ensures
            new.at(0) == x,
            forall|j: int| 1 <= j < old.len ==> #[trigger] new.at(j) == old.at(j),
            new.backlog_v() == old.backlog_v().update(0, bview(x)),
            forall|j: int|
                0 <= j < FIFO_CAP && (j - new.head + FIFO_CAP) % (FIFO_CAP as int) >= new.len ==> #[trigger] new.fifo@[j] == old.fifo@[j],
    {
        let h = old.head as int;
        Self::lemma_ring_ix(h, 0);
        assert forall|j: int| 1 <= j < old.len implies #[trigger] new.at(j) == old.at(j) by {
            Self::lemma_ring_ix(h, j);
        }
        assert(new.backlog_v() =~= old.backlog_v().update(0, bview(x)));
        assert forall|j: int| 0 <= j < FIFO_CAP && (j - new.head + FIFO_CAP) % (FIFO_CAP as int) >= new.len implies #[trigger] new.fifo@[j]
            == old.fifo@[j] by {
            Self::lemma_ring_ix(0, if j - h + FIFO_CAP < FIFO_CAP { j - h + FIFO_CAP } else { j - h });
        }
    }

    /// The ring with its front batch retired: a blank in its slot, the head one on.
    proof fn lemma_ring_pop(old: &Recovery, new: &Recovery, x: Batch)
        requires
            old.parts_ok(),
            old.len > 0,
            blank_ok(x),
            new.head == (old.head + 1) % (FIFO_CAP as int),
            new.len == old.len - 1,
            new.fifo@ == old.fifo@.update(old.head as int, x),
        ensures
            forall|j: int| 0 <= j < new.len ==> #[trigger] new.at(j) == old.at(j + 1),
            new.backlog_v() == old.backlog_v().skip(1),
            forall|j: int|
                0 <= j < FIFO_CAP && (j - new.head + FIFO_CAP) % (FIFO_CAP as int) >= new.len ==> #[trigger] blank_ok(new.fifo@[j]),
    {
        let h = old.head as int;
        Self::lemma_ring_ix(h, 1);
        assert forall|j: int| 0 <= j < new.len implies #[trigger] new.at(j) == old.at(j + 1) by {
            Self::lemma_ring_ix(h, j + 1);
            Self::lemma_ring_ix(new.head as int, j);
        }
        assert(new.backlog_v() =~= old.backlog_v().skip(1));
        assert forall|j: int| 0 <= j < FIFO_CAP && (j - new.head + FIFO_CAP) % (FIFO_CAP as int) >= new.len implies #[trigger] blank_ok(
            new.fifo@[j],
        ) by {
            if j != h {
                Self::lemma_ring_ix(0, if j - h + FIFO_CAP < FIFO_CAP { j - h + FIFO_CAP } else { j - h });
                Self::lemma_ring_ix(0, if j - new.head + FIFO_CAP < FIFO_CAP { j - new.head + FIFO_CAP } else { j - new.head });
                assert(blank_ok(old.fifo@[j]));
            }
        }
    }

    /// Slot `m`'s fold over the batch decides `pc_declared` on its path.
    proof fn lemma_pc_hit(s2: Seq<PathSlot>, n: nat, d: SpecRecovery, recs: Seq<SpecRecord>, mad: u64, m: int)
        requires
            n <= s2.len(),
            0 <= m < n,
            distinct(s2, n),
            d.cc == smap(s2, n, f_cc()),
            d.rtt == smap(s2, n, f_rtt()),
            s2[m].run@ == pc_fold(recs, s2[m].id, cc_key(s2[m].cc@.epoch), rtt_key(s2[m].rtt@.first_sample_time)),
        ensures
            ({
                let q = s2[m].id;
                (s2[m].run@.best > pc_duration(s2[m].rtt@, mad)) == pc_declared(
                    recs,
                    q,
                    d.cc[q],
                    d.rtt[q],
                    pc_duration(d.rtt[q], mad),
                )
            }),
    {
        let q = s2[m].id;
        lemma_smap_get(s2, n, f_cc(), m);
        lemma_smap_get(s2, n, f_rtt(), m);
        lemma_fold_congr(recs, q, cc_key(s2[m].cc@.epoch), rtt_key(s2[m].rtt@.first_sample_time), d.cc[q], d.rtt[q]);
        lemma_fold_declared(recs, q, d.cc[q], d.rtt[q], pc_duration(d.rtt[q], mad));
    }

    /// `pc_all`'s step from `s2` to `s3`.
    pub open spec fn pc_slots(s2: Seq<PathSlot>, s3: Seq<PathSlot>, n: nat, mad: u64) -> bool {
        forall|m: int| 0 <= m < 4 ==> {
            let o = s2[m];
            let x = #[trigger] s3[m];
            let hit = m < n && o.run@.best > pc_duration(o.rtt@, mad);
            &&& x.id == o.id
            &&& x.run == o.run
            &&& x.bytes@ == o.bytes@
            &&& x.touched@ == o.touched@
            &&& x.cc@ == if hit {
                SpecPathCc { cwnd: MIN_CWND, recovery_start: None, ca_acked: 0, ..o.cc@ }
            } else {
                o.cc@
            }
            &&& x.rtt@ == if hit {
                SpecPathRtt { min: o.rtt@.latest, ..o.rtt@ }
            } else {
                o.rtt@
            }
        }
    }

    /// Every slot's fold covers the whole batch.
    pub open spec fn pc_runs(s2: Seq<PathSlot>, n: nat, recs: Seq<SpecRecord>) -> bool {
        forall|m: int|
            0 <= m < n ==> (#[trigger] s2[m]).run@ == pc_fold(
                recs,
                s2[m].id,
                cc_key(s2[m].cc@.epoch),
                rtt_key(s2[m].rtt@.first_sample_time),
            )
    }

    /// The `cc` map after §7.6.2's response, at key `q`.
    proof fn lemma_pc_cc_at(s2: Seq<PathSlot>, s3: Seq<PathSlot>, n: nat, d: SpecRecovery, recs: Seq<SpecRecord>, mad: u64, q: u64)
        requires
            n <= MAX_PATHS,
            s2.len() == 4,
            s3.len() == 4,
            distinct(s2, n),
            distinct(s3, n),
            d.cc == smap(s2, n, f_cc()),
            d.rtt == smap(s2, n, f_rtt()),
            Self::pc_runs(s2, n, recs),
            Self::pc_slots(s2, s3, n, mad),
        ensures
            smap(s3, n, f_cc()).contains_key(q) == pc_apply(d, recs, mad).cc.contains_key(q),
            smap(s3, n, f_cc()).contains_key(q) ==> smap(s3, n, f_cc())[q] == pc_apply(d, recs, mad).cc[q],
    {
        lemma_smap_total(s3, n, f_cc(), q);
        lemma_smap_total(s2, n, f_cc(), q);
        if exists|m: int| 0 <= m < n && (#[trigger] s2[m]).id == q {
            let m = choose|m: int| 0 <= m < n && (#[trigger] s2[m]).id == q;
            lemma_smap_get(s3, n, f_cc(), m);
            lemma_smap_get(s2, n, f_cc(), m);
            Self::lemma_pc_hit(s2, n, d, recs, mad, m);
        }
        if exists|m: int| 0 <= m < n && (#[trigger] s3[m]).id == q {
            let m = choose|m: int| 0 <= m < n && (#[trigger] s3[m]).id == q;
            assert(s2[m].id == q);
        }
    }

    /// The `rtt` map after §7.6.2's response, at key `q`.
    proof fn lemma_pc_rtt_at(s2: Seq<PathSlot>, s3: Seq<PathSlot>, n: nat, d: SpecRecovery, recs: Seq<SpecRecord>, mad: u64, q: u64)
        requires
            n <= MAX_PATHS,
            s2.len() == 4,
            s3.len() == 4,
            distinct(s2, n),
            distinct(s3, n),
            d.cc == smap(s2, n, f_cc()),
            d.rtt == smap(s2, n, f_rtt()),
            Self::pc_runs(s2, n, recs),
            Self::pc_slots(s2, s3, n, mad),
        ensures
            smap(s3, n, f_rtt()).contains_key(q) == pc_apply(d, recs, mad).rtt.contains_key(q),
            smap(s3, n, f_rtt()).contains_key(q) ==> smap(s3, n, f_rtt())[q] == pc_apply(d, recs, mad).rtt[q],
    {
        lemma_smap_total(s3, n, f_rtt(), q);
        lemma_smap_total(s2, n, f_rtt(), q);
        lemma_smap_total(s2, n, f_cc(), q);
        if exists|m: int| 0 <= m < n && (#[trigger] s2[m]).id == q {
            let m = choose|m: int| 0 <= m < n && (#[trigger] s2[m]).id == q;
            lemma_smap_get(s3, n, f_rtt(), m);
            lemma_smap_get(s2, n, f_rtt(), m);
            lemma_smap_get(s2, n, f_cc(), m);
            Self::lemma_pc_hit(s2, n, d, recs, mad, m);
        }
        if exists|m: int| 0 <= m < n && (#[trigger] s3[m]).id == q {
            let m = choose|m: int| 0 <= m < n && (#[trigger] s3[m]).id == q;
            assert(s2[m].id == q);
        }
    }

    /// The maps after §7.6.2's response are `pc_apply`'s: each slot's fold over the batch decides `pc_declared`.
    proof fn lemma_pc_maps(s2: Seq<PathSlot>, s3: Seq<PathSlot>, n: nat, d: SpecRecovery, recs: Seq<SpecRecord>, mad: u64)
        requires
            n <= MAX_PATHS,
            s2.len() == 4,
            s3.len() == 4,
            distinct(s2, n),
            d.cc == smap(s2, n, f_cc()),
            d.rtt == smap(s2, n, f_rtt()),
            Self::pc_runs(s2, n, recs),
            Self::pc_slots(s2, s3, n, mad),
        ensures
            smap(s3, n, f_cc()) == pc_apply(d, recs, mad).cc,
            smap(s3, n, f_rtt()) == pc_apply(d, recs, mad).rtt,
            forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s3, n, f_sb(k)) == smap(s2, n, f_sb(k)),
    {
        let p = pc_apply(d, recs, mad);
        assert(distinct(s3, n)) by {
            assert forall|a: int, c: int| 0 <= a < c < n implies (#[trigger] s3[a]).id != (#[trigger] s3[c]).id by {
                assert(s3[a].id == s2[a].id && s3[c].id == s2[c].id);
            }
        }
        assert forall|q: u64| #[trigger] smap(s3, n, f_cc()).contains_key(q) == p.cc.contains_key(q) && (smap(
            s3,
            n,
            f_cc(),
        ).contains_key(q) ==> smap(s3, n, f_cc())[q] == p.cc[q]) by {
            Self::lemma_pc_cc_at(s2, s3, n, d, recs, mad, q);
        }
        assert(smap(s3, n, f_cc()) =~= p.cc);
        assert forall|q: u64| #[trigger] smap(s3, n, f_rtt()).contains_key(q) == p.rtt.contains_key(q) && (smap(
            s3,
            n,
            f_rtt(),
        ).contains_key(q) ==> smap(s3, n, f_rtt())[q] == p.rtt[q]) by {
            Self::lemma_pc_rtt_at(s2, s3, n, d, recs, mad, q);
        }
        assert(smap(s3, n, f_rtt()) =~= p.rtt);
        assert forall|k: int| 0 <= k < 3 implies #[trigger] smap(s3, n, f_sb(k)) == smap(s2, n, f_sb(k)) by {
            assert forall|m: int| 0 <= m < n implies (#[trigger] s3[m]).id == s2[m].id && f_sb(k)(s3[m]) == f_sb(k)(
                s2[m],
            ) by {}
            lemma_smap_congr(s3, s2, n, f_sb(k), f_sb(k));
        }
    }

    /// The common state of the two endings of `pump_front`: everything but the slots and ring is `mid`'s.
    pub closed spec fn front_common(old: &Recovery, new: &Recovery, mid: SpecRecovery) -> bool {
        &&& new.n == old.n
        &&& new.pto_count == old.pto_count
        &&& new.loss_time == old.loss_time
        &&& new.probes_owed == old.probes_owed
        &&& new.probe_first == old.probe_first
        &&& new.burst_sent == old.burst_sent
        &&& new.ack_only_last == old.ack_only_last
        &&& new.mark_next == old.mark_next
        &&& new.space_gen == old.space_gen
        &&& new.space_count@.map_values(|x: u64| x as nat) == mid.space_count
        &&& new.records_total as nat == mid.records_total
        &&& new.td0 is None
        &&& new.td1 is None
        &&& new.fifo.wf()
        &&& new.fifo.cap() == FIFO_CAP
    }

    /// The front batch kept, one record further on.
    #[verifier::spinoff_prover]
    proof fn lemma_front_kept(
        old: &Recovery,
        new: &Recovery,
        mad: u64,
        now: u64,
        live: bool,
        bv: SpecRecBatch,
        r: SpecRecord,
        s2: Seq<PathSlot>,
        fb2: Batch,
    )
        requires
            old.wf_r(),
            old.td0 is None,
            old.td1 is None,
            old.len > 0,
            bv == bview(old.at(0)),
            r == bv.records[bv.next as int],
            live == (bv.gen == old.space_gen[bv.space as int]),
            Self::front_common(old, new, if live { pump_account(old.v(), bv, r, now) } else { old.v() }),
            new.slots@ == s2,
            new.head == old.head,
            new.len == old.len,
            new.lost_n == old.lost_n,
            new.fifo@ == old.fifo@.update(old.head as int, fb2),
            bwf(fb2),
            bview(fb2) == (SpecRecBatch { next: bv.next + 1, ..bv }),
            distinct(s2, old.n as nat),
            ({
                let mid = if live { pump_account(old.v(), bv, r, now) } else { old.v() };
                &&& smap(s2, old.n as nat, f_cc()) == mid.cc
                &&& smap(s2, old.n as nat, f_rtt()) == mid.rtt
                &&& forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s2, old.n as nat, f_sb(k)) == mid.space_bytes[k]
            }),
            forall|m: int| 0 <= m < old.n ==> (#[trigger] s2[m]).run@ == slot_fold(s2[m], bv.records.take(bv.next + 1int)),
        ensures
            new.wf_r(),
            rec_step_pump(old.v(), new.v(), mad, now),
    {
        let o = old.v();
        let mid = if live { pump_account(o, bv, r, now) } else { o };
        let b2 = SpecRecBatch { next: bv.next + 1, ..bv };
        Self::lemma_ring_front(old, new, fb2);
        assert(o.backlog[0] == bv);
        assert(seq::<SentRecord>(None) =~= Seq::empty());
        let v = new.v();
        assert(v.space_bytes =~= mid.space_bytes);
        assert(v.probes_owed =~= mid.probes_owed);
        assert(v == (SpecRecovery { backlog: o.backlog.update(0, b2), ..mid }));
        assert(bv.next + 1 < bv.records.len());
        assert(rec_step_pump(o, v, mad, now));
        lemma_pres_pump(o, v, mad, now);
        assert forall|j: int| 0 <= j < new.len implies #[trigger] bwf(new.at(j)) by {
            if j > 0 {
                assert(new.at(j) == old.at(j));
            }
        }
        assert forall|j: int| 1 <= j < new.len implies (#[trigger] new.at(j)).next@ == 0 by {
            assert(new.at(j) == old.at(j));
        }
        assert forall|j: int| 0 <= j < FIFO_CAP && (j - new.head + FIFO_CAP) % (FIFO_CAP as int) >= new.len implies #[trigger] blank_ok(
            new.fifo@[j],
        ) by {
            assert(new.fifo@[j] == old.fifo@[j]);
        }
        assert forall|j: int| 0 <= j < 3 implies #[trigger] new.lost_n[j] == lost_cnt(
            new.backlog_v(),
            new.space_gen@,
            j as nat,
        ) by {
            lemma_lost_front(old.backlog_v(), b2, old.space_gen@, j as nat);
            vstd::array::lemma_array_index(new.lost_n, j);
            vstd::array::lemma_array_index(old.lost_n, j);
            assert(old.lost_n[j] == lost_cnt(old.backlog_v(), old.space_gen@, j as nat));
        }
        assert(new.prefix() == bv.records.take(bv.next + 1int));
    }

    /// The front batch retired: the ring moves on, every fold restarts, and a lost batch of a live space applies
    /// §7.6.2 (`s3`: the slots after `pc_all`, or `s2` when it did not run).
    #[verifier::spinoff_prover]
    proof fn lemma_front_retired(
        old: &Recovery,
        new: &Recovery,
        mad: u64,
        now: u64,
        live: bool,
        bv: SpecRecBatch,
        r: SpecRecord,
        s2: Seq<PathSlot>,
        s3: Seq<PathSlot>,
    )
        requires
            old.wf_r(),
            old.td0 is None,
            old.td1 is None,
            old.len > 0,
            bv == bview(old.at(0)),
            r == bv.records[bv.next as int],
            bv.next + 1 == bv.records.len(),
            live == (bv.gen == old.space_gen[bv.space as int]),
            Self::front_common(old, new, if live { pump_account(old.v(), bv, r, now) } else { old.v() }),
            new.head == (old.head + 1) % (FIFO_CAP as int),
            new.len == old.len - 1,
            new.lost_n@ == if live && bv.lost {
                old.lost_n@.update(bv.space as int, (old.lost_n[bv.space as int] - 1) as u64)
            } else {
                old.lost_n@
            },
            new.fifo@[old.head as int] == old.fifo@[old.head as int] || true,
            blank_ok(new.fifo@[old.head as int]),
            forall|j: int| 0 <= j < FIFO_CAP && j != old.head ==> #[trigger] new.fifo@[j] == old.fifo@[j],
            new.fifo@.len() == FIFO_CAP,
            distinct(s2, old.n as nat),
            s2.len() == 4,
            s3.len() == 4,
            ({
                let mid = if live { pump_account(old.v(), bv, r, now) } else { old.v() };
                &&& smap(s2, old.n as nat, f_cc()) == mid.cc
                &&& smap(s2, old.n as nat, f_rtt()) == mid.rtt
                &&& forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s2, old.n as nat, f_sb(k)) == mid.space_bytes[k]
            }),
            forall|m: int| 0 <= m < old.n ==> (#[trigger] s2[m]).run@ == slot_fold(s2[m], bv.records),
            !(live && bv.lost) ==> s3 == s2,
            (live && bv.lost) ==> forall|m: int| 0 <= m < 4 ==> {
                let o = s2[m];
                let x = #[trigger] s3[m];
                let hit = m < old.n && o.run@.best > pc_duration(o.rtt@, mad);
                &&& x.id == o.id
                &&& x.run == o.run
                &&& x.bytes@ == o.bytes@
                &&& x.touched@ == o.touched@
                &&& x.cc@ == if hit {
                    SpecPathCc { cwnd: MIN_CWND, recovery_start: None, ca_acked: 0, ..o.cc@ }
                } else {
                    o.cc@
                }
                &&& x.rtt@ == if hit {
                    SpecPathRtt { min: o.rtt@.latest, ..o.rtt@ }
                } else {
                    o.rtt@
                }
            },
            forall|m: int| 0 <= m < 4 ==> same_proj(#[trigger] new.slots@[m], s3[m]),
            forall|m: int| 0 <= m < old.n ==> (#[trigger] new.slots@[m]).run@ == run_empty(),
        ensures
            new.wf_r(),
            rec_step_pump(old.v(), new.v(), mad, now),
    {
        let o = old.v();
        let mid = if live { pump_account(o, bv, r, now) } else { o };
        let n = old.n as nat;
        let done = SpecRecovery { backlog: o.backlog.skip(1), ..mid };
        let x = new.fifo@[old.head as int];
        assert(new.fifo@ =~= old.fifo@.update(old.head as int, x));
        Self::lemma_ring_pop(old, new, x);
        assert(o.backlog[0] == bv);
        assert(seq::<SentRecord>(None) =~= Seq::empty());
        lemma_maps_same(new.slots@, s3, n);
        if live && bv.lost {
            assert(bv.records.take(bv.next + 1int) =~= bv.records);
            Self::lemma_pc_maps(s2, s3, n, done, bv.records, mad);
        }
        let v = new.v();
        let want = if live && bv.lost { pc_apply(done, bv.records, mad) } else { done };
        assert(v.space_bytes =~= want.space_bytes);
        assert(v.probes_owed =~= want.probes_owed);
        assert(v.cc == want.cc);
        assert(v.rtt == want.rtt);
        assert(v == want);
        assert(rec_step_pump(o, v, mad, now));
        lemma_pres_pump(o, v, mad, now);
        // `parts_ok`
        assert(distinct(new.slots@, n)) by {
            assert forall|a: int, c: int| 0 <= a < c < n implies (#[trigger] new.slots@[a]).id != (
            #[trigger] new.slots@[c]).id by {
                assert(same_proj(new.slots@[a], s3[a]) && same_proj(new.slots@[c], s3[c]));
                if live && bv.lost {
                    assert(s3[a].id == s2[a].id && s3[c].id == s2[c].id);
                }
            }
        }
        assert forall|j: int| 0 <= j < new.len implies #[trigger] bwf(new.at(j)) by {
            assert(new.at(j) == old.at(j + 1));
        }
        assert forall|j: int| 1 <= j < new.len implies (#[trigger] new.at(j)).next@ == 0 by {
            assert(new.at(j) == old.at(j + 1));
        }
        assert forall|j: int| 0 <= j < 3 implies #[trigger] new.lost_n[j] == lost_cnt(
            new.backlog_v(),
            new.space_gen@,
            j as nat,
        ) by {
            lemma_lost_front(old.backlog_v(), bv, old.space_gen@, j as nat);
            vstd::array::lemma_array_index(new.lost_n, j);
            vstd::array::lemma_array_index(old.lost_n, j);
            assert(old.lost_n[j] == lost_cnt(old.backlog_v(), old.space_gen@, j as nat));
        }
        if new.len > 0 {
            assert(new.at(0) == old.at(1));
            assert(new.at(0).recs@.take(0) =~= Seq::<SpecRecord>::empty());
        }
        assert(new.prefix() =~= Seq::<SpecRecord>::empty());
    }

    /// D18: the front batch's next record processed (accounted when its space is live), the batch advanced or retired,
    /// and a retired lost batch of a live space answered by §7.6.2.
    #[verifier::spinoff_prover]
    fn pump_front(&mut self, mad: u64, now: u64, Tracked(b): Tracked<&mut Budget>) -> (res: Option<(bool, SentRecord)>)
        requires
            old(self).wf_r(),
            old(self).td0 is None,
            old(self).td1 is None,
            old(self).len > 0,
            old(b).n() >= c_pop() * 22 + 20,
        ensures
            final(self).wf_r(),
            rec_step_pump(old(self).v(), final(self).v(), mad, now),
            match (res, pump_report(old(self).v())) {
                (None, None) => true,
                (Some((l, p)), Some((l2, rec))) => l == l2 && rec_matches(p, rec) && p.rec_ok(),
                _ => false,
            },
            old(b).n() - final(b).n() <= c_pop() * 22 + 20,
    {
        let ghost o = old(self).v();
        let h = self.head;
        proof {
            Self::lemma_front_at(old(self));
        }
        let fb = self.fifo.replace(h, Self::blank());
        let Batch { tree, space: i, gen, lost, recs, next } = fb;
        let ghost bv = bview(fb);
        let ghost r = recs@[next@ as int];
        proof {
            lemma_height21(tree);
        }
        let (t2, _key, rec) = byteq::avl::pop_min_b(tree, Tracked(b));
        proof {
            Self::lemma_popped(fb, t2, _key, rec);
        }
        let live = gen == self.space_gen[i];
        if live {
            proof {
                lemma_front_live(o);
            }
            self.account(i, &rec, lost, now, Ghost(o), Ghost(bv), Ghost(r), Tracked(b));
        }
        let ghost s1 = self.slots@;
        fold_all(
            &mut self.slots,
            self.n,
            rec.time,
            rec.acked_before,
            rec.path,
            rec.ack_eliciting,
            rec.path_datagram,
            rec.epoch,
            Ghost(r),
            Tracked(b),
        );
        let ghost s2 = self.slots@;
        proof {
            Self::lemma_after_fold(old(self), s1, s2, bv, r, now, live);
        }
        if t2.is_none() {
            proof {
                lemma_tree_len(t2);
            }
            self.head = (h + 1) % FIFO_CAP;
            self.len = self.len - 1;
            if live && lost {
                proof {
                    lemma_lost_front(old(self).backlog_v(), bv, old(self).space_gen@, i as nat);
                }
                self.lost_n[i] = self.lost_n[i] - 1;
                pc_all(&mut self.slots, self.n, mad, Tracked(b));
            }
            let ghost s3 = self.slots@;
            reset_runs(&mut self.slots, self.n, Tracked(b));
            proof {
                assert(bv.records.take(bv.next + 1int) =~= bv.records);
                Self::lemma_front_retired(old(self), self, mad, now, live, bv, r, s2, s3);
            }
        } else {
            let fb2 = Batch { tree: t2, space: i, gen, lost, recs, next: Ghost(next@ + 1) };
            proof {
                Self::lemma_fb2(fb, fb2, _key, rec);
            }
            self.fifo.set(h, fb2);
            proof {
                assert(self.fifo@ =~= old(self).fifo@.update(h as int, fb2));
                Self::lemma_front_kept(old(self), self, mad, now, live, bv, r, s2, fb2);
            }
        }
        if live {
            Some((lost, rec))
        } else {
            None
        }
    }

    pub fn pump_step(&mut self, mad: u64, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(bool, SentRecord)>)
        requires
            old(self).wf_r(),
            old(b).n() >= x_rec(2),
        ensures
            final(self).wf_r(),
            rec_step_pump(old(self).v(), final(self).v(), mad, now),
            match (r, pump_report(old(self).v())) {
                (None, None) => true,
                (Some((l, p)), Some((l2, rec))) => l == l2 && rec_matches(p, rec) && p.rec_ok(),
                _ => false,
            },
            rec_has_backlog(old(self).v()) ==> rec_measure(final(self).v()) < rec_measure(old(self).v()),
            old(b).n() - final(b).n() <= x_rec(2),
    {
        proof {
            lemma_rec_cost_values();
            lemma_tree_len(self.td0);
            lemma_tree_len(self.td1);
            assert(c_pop() == 6);
        }
        tick(Tracked(b), 1);
        let r = if self.td0.is_some() || self.td1.is_some() {
            self.pump_td(Tracked(b));
            None
        } else if self.len == 0 {
            proof {
                assert(old(self).v().backlog =~= Seq::<SpecRecBatch>::empty());
            }
            None
        } else {
            self.pump_front(mad, now, Tracked(b))
        };
        proof {
            lemma_pres_pump(old(self).v(), self.v(), mad, now);
        }
        r
    }

    /// T7: the FIFO's slots, every held record's node and frame buffer (the batches' and the teardown's).
    pub closed spec fn mem_r(&self) -> nat {
        (FIFO_CAP as nat) * fifo_slot_bytes() + bseq_mem(Seq::new(self.len as nat, |j: int| self.at(j))) + entries_mem(
            seq(self.td0),
        ) + entries_mem(seq(self.td1))
    }

    /// `wf` gives `rec_inv` and the memory bound: at most `3 · N` held records (`lemma_held_bound`) of at most
    /// `rec_bytes_max()` each, plus the FIFO.
    pub proof fn lemma_wf_r(&self)
        requires
            self.wf_r(),
        ensures
            rec_inv(self.v()),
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
        lemma_held_bound(self.v());
        crate::api::cost::lemma_rec_mem_value();
        let h = backlog_left(self.backlog_v());
        let t = seq(self.td0).len() + seq(self.td1).len();
        assert(rec_bytes_max() == 616);
        let a0 = seq(self.td0).len();
        let a1 = seq(self.td1).len();
        assert(rec_measure(self.v()) == h + a0 + a1);
        assert(bseq_mem(rs) <= 616 * h);
        assert(entries_mem(seq(self.td0)) <= 616 * a0);
        assert(entries_mem(seq(self.td1)) <= 616 * a1);
        assert(616 * h + 616 * a0 + 616 * a1 <= 616 * (3 * 1024)) by (nonlinear_arith)
            requires
                h + a0 + a1 <= 3 * 1024,
        ;
        assert(self.mem_r() == 1024 * 24 + bseq_mem(rs) + entries_mem(seq(self.td0)) + entries_mem(seq(self.td1)));
        assert(rec_mem_cap() == 1916928);
        assert(616 * (3 * 1024) + 1024 * 24 == 1916928);
        assert((FIFO_CAP as nat) * fifo_slot_bytes() == 1024 * 24);
    }

    /// The front batch, as `pump_front` takes it out.
    proof fn lemma_front_at(old: &Recovery)
        requires
            old.wf_r(),
            old.len > 0,
        ensures
            old.at(0) == old.fifo@[old.head as int],
            old.v().backlog[0] == bview(old.at(0)),
            bwf(old.at(0)),
            old.v().cc.contains_key(old.at(0).recs@[old.at(0).next@ as int].path),
            old.at(0).recs@[old.at(0).next@ as int].size <= MAX_DATAGRAM,
            old.at(0).space < 3,
            old.prefix() == old.at(0).recs@.take(old.at(0).next@ as int),
            old.at(0).recs@.len() <= MAX_RECORDS,
    {
        Self::lemma_ring_ix(old.head as int, 0);
        let v = old.v();
        assert(v.backlog[0] == bview(old.at(0)));
        assert(bwf(old.at(0)));
        let bb = v.backlog[0];
        assert(v.cc.contains_key(bb.records[bb.next as int].path));
    }

    /// The popped entry is the batch's next record.
    proof fn lemma_popped(fb: Batch, t2: Tree<SentRecord>, key: u64, rec: SentRecord)
        requires
            bwf(fb),
            seq(fb.tree) == seq![(key, rec)] + seq(t2),
        ensures
            rec_matches(rec, fb.recs@[fb.next@ as int]),
            rec.rec_ok(),
            seq(t2).len() + fb.next@ + 1 == fb.recs@.len(),
    {
        assert(seq(fb.tree)[0] == (key, rec));
        assert(rec_matches(seq(fb.tree)[0].1, fb.recs@[fb.next@ + 0int]));
    }

    /// D8, D11: record `r` of the front batch `bv` (of a live space) accounted on its path's slot and its space's
    /// counters: the slot maps become `pump_account`'s.
    fn account(
        &mut self,
        i: usize,
        rec: &SentRecord,
        lost: bool,
        now: u64,
        Ghost(v): Ghost<SpecRecovery>,
        Ghost(bv): Ghost<SpecRecBatch>,
        Ghost(r): Ghost<SpecRecord>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).n <= MAX_PATHS,
            distinct(old(self).slots@, old(self).n as nat),
            i < 3,
            bv.space == i,
            bv.lost == lost,
            rec_matches(*rec, r),
            v.cc == smap(old(self).slots@, old(self).n as nat, f_cc()),
            v.rtt == smap(old(self).slots@, old(self).n as nat, f_rtt()),
            v.space_bytes == Seq::new(3, |k: int| smap(old(self).slots@, old(self).n as nat, f_sb(k))),
            v.space_count == old(self).space_count@.map_values(|x: u64| x as nat),
            v.records_total == old(self).records_total as nat,
            v.cc.contains_key(r.path),
            v.space_count[i as int] >= 1,
            v.records_total >= 1,
            old(b).n() >= 5,
        ensures
            ({
                let w = pump_account(v, bv, r, now);
                &&& smap(final(self).slots@, final(self).n as nat, f_cc()) == w.cc
                &&& smap(final(self).slots@, final(self).n as nat, f_rtt()) == w.rtt
                &&& forall|k: int|
                    0 <= k < 3 ==> #[trigger] smap(final(self).slots@, final(self).n as nat, f_sb(k)) == w.space_bytes[k]
                &&& final(self).space_count@.map_values(|x: u64| x as nat) == w.space_count
                &&& final(self).records_total as nat == w.records_total
            }),
            distinct(final(self).slots@, final(self).n as nat),
            forall|m: int|
                0 <= m < 4 ==> {
                    let x = #[trigger] final(self).slots@[m];
                    let o = old(self).slots@[m];
                    &&& x.id == o.id
                    &&& x.run == o.run
                    &&& x.rtt == o.rtt
                    &&& x.cc@.epoch == o.cc@.epoch
                },
            final(self).n == old(self).n,
            final(self).pto_count == old(self).pto_count,
            final(self).loss_time == old(self).loss_time,
            final(self).probes_owed == old(self).probes_owed,
            final(self).probe_first == old(self).probe_first,
            final(self).burst_sent == old(self).burst_sent,
            final(self).ack_only_last == old(self).ack_only_last,
            final(self).mark_next == old(self).mark_next,
            final(self).space_gen == old(self).space_gen,
            final(self).lost_n == old(self).lost_n,
            final(self).fifo == old(self).fifo,
            final(self).head == old(self).head,
            final(self).len == old(self).len,
            final(self).td0 == old(self).td0,
            final(self).td1 == old(self).td1,
            old(b).n() - final(b).n() <= 5,
    {
        let ghost os0 = self.slots@;
        let ghost n = self.n as nat;
        proof {
            lemma_smap_dom(os0, n, f_cc(), r.path);
        }
        let j = find_slot(&self.slots, self.n, rec.path, Tracked(b));
        proof {
            lemma_smap_get(os0, n, f_cc(), j as int);
            lemma_smap_get(os0, n, f_sb(i as int), j as int);
            assert(v.space_bytes[i as int] == smap(os0, n, f_sb(i as int)));
        }
        let mut x = self.slots[j];
        if lost {
            x.cc.on_lost(rec.size, rec.time, rec.epoch, rec.path_datagram, now, Ghost(r));
        } else {
            x.cc.on_acked(rec.size, rec.time, rec.epoch, Ghost(r));
        }
        let base = if x.touched[i] {
            x.bytes[i]
        } else {
            0
        };
        x.bytes[i] = if base >= rec.size {
            base - rec.size
        } else {
            0
        };
        x.touched[i] = true;
        self.slots[j] = x;
        self.space_count[i] = self.space_count[i] - 1;
        self.records_total = self.records_total - 1;
        proof {
            let w = pump_account(v, bv, r, now);
            let os = os0[j as int];
            assert(self.slots@ == os0.update(j as int, x));
            lemma_smap_update(os0, n, f_cc(), j as int, x);
            lemma_smap_update(os0, n, f_rtt(), j as int, x);
            assert(smap(self.slots@, n, f_cc()) =~= w.cc);
            lemma_smap_get(os0, n, f_rtt(), j as int);
            assert(smap(os0, n, f_rtt()).insert(x.id, x.rtt@) =~= smap(os0, n, f_rtt()));
            assert forall|k: int| 0 <= k < 3 implies #[trigger] smap(self.slots@, n, f_sb(k)) == w.space_bytes[k] by {
                lemma_smap_update(os0, n, f_sb(k), j as int, x);
                lemma_smap_get(os0, n, f_sb(k), j as int);
                assert(v.space_bytes[k] == smap(os0, n, f_sb(k)));
                if k != i {
                    assert(x.touched[k] == os.touched[k] && x.bytes[k] == os.bytes[k]);
                    if os.touched[k] {
                        assert(smap(os0, n, f_sb(k)).insert(x.id, x.bytes[k]) =~= smap(os0, n, f_sb(k)));
                    } else {
                        assert(smap(os0, n, f_sb(k)).remove(x.id) =~= smap(os0, n, f_sb(k)));
                    }
                } else {
                    assert(smap(self.slots@, n, f_sb(k)) =~= v.space_bytes[k].insert(r.path, sub0(sb(v, k, r.path), r.size)));
                }
            }
            assert(self.space_count@.map_values(|x: u64| x as nat) =~= w.space_count);
            assert(distinct(self.slots@, n)) by {
                assert forall|a: int, c: int| 0 <= a < c < n implies (#[trigger] self.slots@[a]).id != (
                #[trigger] self.slots@[c]).id by {
                    assert(self.slots@[a].id == os0[a].id && self.slots@[c].id == os0[c].id);
                }
            }
        }
    }

    /// After the account and the folds' step: the maps are `mid`'s, and every fold has taken the record.
    proof fn lemma_after_fold(
        old: &Recovery,
        s1: Seq<PathSlot>,
        s2: Seq<PathSlot>,
        bv: SpecRecBatch,
        r: SpecRecord,
        now: u64,
        live: bool,
    )
        requires
            old.wf_r(),
            old.len > 0,
            bv == bview(old.at(0)),
            r == bv.records[bv.next as int],
            live == (bv.gen == old.space_gen[bv.space as int]),
            !live ==> s1 == old.slots@,
            live ==> ({
                let w = pump_account(old.v(), bv, r, now);
                &&& smap(s1, old.n as nat, f_cc()) == w.cc
                &&& smap(s1, old.n as nat, f_rtt()) == w.rtt
                &&& forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s1, old.n as nat, f_sb(k)) == w.space_bytes[k]
                &&& distinct(s1, old.n as nat)
            }),
            s1.len() == 4,
            forall|m: int|
                0 <= m < 4 ==> {
                    let x = #[trigger] s1[m];
                    let o = old.slots@[m];
                    &&& x.id == o.id
                    &&& x.run == o.run
                    &&& x.rtt == o.rtt
                    &&& x.cc@.epoch == o.cc@.epoch
                },
            forall|m: int| 0 <= m < 4 ==> same_proj(#[trigger] s2[m], s1[m]),
            forall|m: int|
                0 <= m < old.n ==> (#[trigger] s2[m]).run@ == run_step(
                    s1[m].run@,
                    r,
                    pc_eligible(r, s1[m].id, cc_key(s1[m].cc@.epoch), rtt_key(s1[m].rtt@.first_sample_time)),
                ),
            s2.len() == 4,
        ensures
            ({
                let mid = if live { pump_account(old.v(), bv, r, now) } else { old.v() };
                &&& smap(s2, old.n as nat, f_cc()) == mid.cc
                &&& smap(s2, old.n as nat, f_rtt()) == mid.rtt
                &&& forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s2, old.n as nat, f_sb(k)) == mid.space_bytes[k]
            }),
            distinct(s2, old.n as nat),
            forall|m: int| 0 <= m < old.n ==> (#[trigger] s2[m]).run@ == slot_fold(s2[m], bv.records.take(bv.next + 1int)),
    {
        let n = old.n as nat;
        lemma_maps_same(s2, s1, n);
        if !live {
            assert(old.v().space_bytes =~= Seq::new(3, |k: int| smap(s1, n, f_sb(k))));
        }
        assert(distinct(s2, n)) by {
            assert forall|a: int, c: int| 0 <= a < c < n implies (#[trigger] s2[a]).id != (#[trigger] s2[c]).id by {
                assert(same_proj(s2[a], s1[a]) && same_proj(s2[c], s1[c]));
                assert(old.slots@[a].id != old.slots@[c].id);
            }
        }
        Self::lemma_front_at(old);
        let pre = bv.records.take(bv.next as int);
        assert(old.prefix() == pre);
        assert(bv.records.take(bv.next + 1int) =~= pre.push(r));
        assert forall|m: int| 0 <= m < n implies (#[trigger] s2[m]).run@ == slot_fold(s2[m], bv.records.take(bv.next + 1int)) by {
            assert(same_proj(s2[m], s1[m]));
            lemma_fold_push(pre, r, s2[m].id, cc_key(s2[m].cc@.epoch), rtt_key(s2[m].rtt@.first_sample_time));
            assert(old.slots@[m].run@ == slot_fold(old.slots@[m], pre));
        }
    }

    /// The front batch one record on is still well formed.
    proof fn lemma_fb2(fb: Batch, fb2: Batch, key: u64, rec: SentRecord)
        requires
            bwf(fb),
            fb2.tree is Some,
            seq(fb.tree) == seq![(key, rec)] + seq(fb2.tree),
            avl_wf(fb2.tree),
            fb2.space == fb.space,
            fb2.gen == fb.gen,
            fb2.lost == fb.lost,
            fb2.recs == fb.recs,
            fb2.next@ == fb.next@ + 1,
        ensures
            bwf(fb2),
            bview(fb2) == (SpecRecBatch { next: bview(fb).next + 1, ..bview(fb) }),
    {
        let t2 = fb2.tree;
        lemma_tree_len(t2);
        assert forall|j: int| 0 <= j < seq(t2).len() implies (#[trigger] seq(t2)[j]).1.rec_ok() && rec_matches(
            seq(t2)[j].1,
            fb.recs@[fb.next@ + 1 + j],
        ) by {
            assert(seq(t2)[j] == seq(fb.tree)[j + 1]);
            assert(rec_matches(seq(fb.tree)[j + 1].1, fb.recs@[fb.next@ + (j + 1)]));
        }
    }
}

} // verus!
// The sizes `node_bytes`, `frame_bytes` and `fifo_slot_bytes` state (T7), checked by rustc.
const _: () = assert!(core::mem::size_of::<Node<SentRecord>>() == 104);
const _: () = assert!(core::mem::size_of::<RecFrame>() == 32);
const _: () = assert!(core::mem::size_of::<Slot<Batch>>() == 24);
