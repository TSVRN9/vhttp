//! `Recovery`'s slot and tree helpers: the slot search, the folds' step, §7.6.2's response, the fold reset, the AVL height bound.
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
/// `find_slot` on no budget, for the timer getter (`Recovery::timer_core`): at most `MAX_PATHS` steps.
pub(in crate::recovery::state) fn find_slot_core(slots: &[PathSlot; MAX_PATHS], n: usize, q: PathId) -> (i: usize)
    requires
        n <= MAX_PATHS,
        exists|j: int| 0 <= j < n && (#[trigger] slots@[j]).id == q,
    ensures
        i < n,
        slots@[i as int].id == q,
{
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n <= MAX_PATHS,
            forall|j: int| 0 <= j < i ==> (#[trigger] slots@[j]).id != q,
            exists|j: int| 0 <= j < n && (#[trigger] slots@[j]).id == q,
        decreases n - i,
    {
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

pub(in crate::recovery::state) fn find_slot(slots: &[PathSlot; MAX_PATHS], n: usize, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (i: usize)
    requires
        n <= MAX_PATHS,
        exists|j: int| 0 <= j < n && (#[trigger] slots@[j]).id == q,
        old(b).n() >= MAX_PATHS,
    ensures
        i < n,
        slots@[i as int].id == q,
        old(b).n() - final(b).n() <= MAX_PATHS,
        final(b).asked() <= old(b).asked(),
{
    let mut i: usize = 0;
    while i < n
        invariant
            b.asked() <= old(b).asked(),
            i <= n <= MAX_PATHS,
            forall|j: int| 0 <= j < i ==> (#[trigger] slots@[j]).id != q,
            exists|j: int| 0 <= j < n && (#[trigger] slots@[j]).id == q,
            old(b).n() - b.n() <= i,
            old(b).n() >= MAX_PATHS,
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

/// D8: every slot's persistent-congestion fold takes record `r`. Returns each fold's longest gap as far as the takes before
/// this one judged it (`pc_before`; 0 past the slots): the gap before the record, but for the first path in the 1-RTT space
/// (`one_rtt`), which is judged at the batch's `last` record alone: nothing before it then, and everything with this record at
/// any take before.
pub(in crate::recovery::state) fn fold_all(
    slots: &mut [PathSlot; MAX_PATHS],
    n: usize,
    time: u64,
    acked_before: bool,
    path: u64,
    ack_eliciting: bool,
    path_datagram: bool,
    epoch: u32,
    floor: u64,
    one_rtt: bool,
    last: bool,
    Ghost(r): Ghost<SpecRecord>,
    Tracked(b): Tracked<&mut Budget>,
) -> (prev: [u64; MAX_PATHS])
    requires
        n <= MAX_PATHS,
        r.time == time,
        r.acked_before == acked_before,
        r.path == path,
        r.ack_eliciting == ack_eliciting,
        r.path_datagram == path_datagram,
        r.epoch == epoch,
        old(b).n() >= MAX_PATHS,
    ensures
        forall|m: int| 0 <= m < MAX_PATHS ==> same_proj(#[trigger] final(slots)@[m], old(slots)@[m]),
        forall|m: int|
            0 <= m < n ==> (#[trigger] final(slots)@[m]).run@ == run_step(
                old(slots)@[m].run@,
                r,
                pc_eligible(
                    r,
                    old(slots)@[m].id,
                    cc_key(old(slots)@[m].cc@.epoch),
                    rtt_key(pc_since(old(slots)@[m].rtt@.first_sample_time, floor)),
                ),
            ),
        forall|m: int| 0 <= m < MAX_PATHS ==> #[trigger] prev@[m] == if m >= n {
            0
        } else if one_rtt && old(slots)@[m].id == 0 {
            if last { 0 } else { final(slots)@[m].run@.best }
        } else {
            old(slots)@[m].run@.best
        },
        old(b).n() - final(b).n() <= MAX_PATHS,
        final(b).asked() <= old(b).asked(),
{
    let mut prev = [0u64; MAX_PATHS];
    let mut m: usize = 0;
    while m < n
        invariant
            forall|a: int| 0 <= a < MAX_PATHS ==> #[trigger] prev@[a] == if a >= m {
                0
            } else if one_rtt && old(slots)@[a].id == 0 {
                if last { 0 } else { slots@[a].run@.best }
            } else {
                old(slots)@[a].run@.best
            },
            b.asked() <= old(b).asked(),
            m <= n <= MAX_PATHS,
            r.time == time,
            r.acked_before == acked_before,
            r.path == path,
            r.ack_eliciting == ack_eliciting,
            r.path_datagram == path_datagram,
            r.epoch == epoch,
            forall|a: int| 0 <= a < MAX_PATHS ==> same_proj(#[trigger] slots@[a], old(slots)@[a]),
            forall|a: int|
                0 <= a < m ==> (#[trigger] slots@[a]).run@ == run_step(
                    old(slots)@[a].run@,
                    r,
                    pc_eligible(
                        r,
                        old(slots)@[a].id,
                        cc_key(old(slots)@[a].cc@.epoch),
                        rtt_key(pc_since(old(slots)@[a].rtt@.first_sample_time, floor)),
                    ),
                ),
            forall|a: int| m <= a < MAX_PATHS ==> #[trigger] slots@[a] == old(slots)@[a],
            old(b).n() >= MAX_PATHS,
            old(b).n() - b.n() <= m,
        decreases n - m,
    {
        tick(Tracked(b), 1);
        let mut x = slots[m];
        let el = x.id == path && ack_eliciting && !path_datagram && epoch == x.cc.epoch() && match x.rtt.first_sample_time() {
            Some(f) => time > f && time > floor,
            None => false,
        };
        proof { Budget::ask(b, 0); }
        let waits = one_rtt && x.id == 0;
        if !waits {
            prev[m] = x.run.best();
        }
        x.run.step(time, acked_before, el, Ghost(r));
        if waits && !last {
            prev[m] = x.run.best();
        }
        slots[m] = x;
        m = m + 1;
    }
    prev
}

/// Each slot's persistent congestion duration now, by the peer's max_ack_delay `mad`.
pub(in crate::recovery::state) fn bases_of(slots: &[PathSlot; MAX_PATHS], n: usize, mad: u64, Tracked(b): Tracked<&mut Budget>) -> (r: [u64; MAX_PATHS])
    requires
        n <= MAX_PATHS,
        old(b).n() >= MAX_PATHS,
    ensures
        forall|m: int| 0 <= m < MAX_PATHS ==> #[trigger] r@[m] == if m < n { base_dur(rtt_base(slots@[m].rtt@, 0, PacketKind::OneRtt), mad) } else { u64::MAX },
        old(b).n() - final(b).n() <= MAX_PATHS,
        final(b).asked() <= old(b).asked(),
{
    let mut r = [u64::MAX; MAX_PATHS];
    let mut m: usize = 0;
    while m < n
        invariant
            b.asked() <= old(b).asked(),
            m <= n <= MAX_PATHS,
            forall|a: int| 0 <= a < MAX_PATHS ==> #[trigger] r@[a] == if a < m { base_dur(rtt_base(slots@[a].rtt@, 0, PacketKind::OneRtt), mad) } else { u64::MAX },
            old(b).n() >= MAX_PATHS,
            old(b).n() - b.n() <= m,
        decreases n - m,
    {
        tick(Tracked(b), 1);
        r[m] = dur_of(slots[m].rtt.base(0, PacketKind::OneRtt), mad);
        m = m + 1;
    }
    r
}

/// `base_dur`.
pub(in crate::recovery::state) fn dur_of(base: u64, mad: u64) -> (r: u64)
    ensures
        r == base_dur(base, mad),
{
    let b = base.saturating_add(mad);
    b.saturating_add(b).saturating_add(b)
}

/// §7.6.2's response on every slot whose fold first found persistent congestion with the last record taken, by the batch's `bases`;
/// `prev` are the folds' longest gaps before it, or 0 where nothing was judged before.
pub(in crate::recovery::state) fn pc_all(slots: &mut [PathSlot; MAX_PATHS], n: usize, bases: &[u64; MAX_PATHS], prev: &[u64; MAX_PATHS], Tracked(b): Tracked<&mut Budget>)
    requires
        n <= MAX_PATHS,
        old(b).n() >= MAX_PATHS,
    ensures
        forall|m: int| 0 <= m < MAX_PATHS ==> {
            let o = old(slots)@[m];
            let x = #[trigger] final(slots)@[m];
            let hit = m < n && o.run@.best > bases@[m] && !(prev@[m] > bases@[m]);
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
        old(b).n() - final(b).n() <= MAX_PATHS,
        final(b).asked() <= old(b).asked(),
{
    let mut m: usize = 0;
    while m < n
        invariant
            b.asked() <= old(b).asked(),
            m <= n <= MAX_PATHS,
            forall|a: int| 0 <= a < MAX_PATHS ==> {
                let o = old(slots)@[a];
                let x = #[trigger] slots@[a];
                let hit = a < m && o.run@.best > bases@[a] && !(prev@[a] > bases@[a]);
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
            old(b).n() >= MAX_PATHS,
            old(b).n() - b.n() <= m,
        decreases n - m,
    {
        tick(Tracked(b), 1);
        let mut x = slots[m];
        if x.run.best() > bases[m] && !(prev[m] > bases[m]) {
            x.cc.persistent();
            x.rtt.min_to_latest();
        }
        slots[m] = x;
        m = m + 1;
    }
}

/// A new batch starts every fold afresh.
pub(in crate::recovery::state) fn reset_runs(slots: &mut [PathSlot; MAX_PATHS], n: usize, Tracked(b): Tracked<&mut Budget>)
    requires
        n <= MAX_PATHS,
        old(b).n() >= MAX_PATHS,
    ensures
        forall|m: int| 0 <= m < MAX_PATHS ==> same_proj(#[trigger] final(slots)@[m], old(slots)@[m]),
        forall|m: int| 0 <= m < n ==> (#[trigger] final(slots)@[m]).run@ == run_empty(),
        old(b).n() - final(b).n() <= MAX_PATHS,
        final(b).asked() <= old(b).asked(),
{
    let mut m: usize = 0;
    while m < n
        invariant
            b.asked() <= old(b).asked(),
            m <= n <= MAX_PATHS,
            forall|a: int| 0 <= a < MAX_PATHS ==> same_proj(#[trigger] slots@[a], old(slots)@[a]),
            forall|a: int| 0 <= a < m ==> (#[trigger] slots@[a]).run@ == run_empty(),
            old(b).n() >= MAX_PATHS,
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


} // verus!
