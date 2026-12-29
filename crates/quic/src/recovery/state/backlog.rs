//! `Recovery`'s backlog entries: a detected batch pushed on the ring (D6, D18) and a space discarded (D11).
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

impl Recovery {
    /// Ring positions: the `j`-th from `h` wraps once at most.
    pub(in crate::recovery::state) proof fn lemma_ring_ix(h: int, j: int)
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
    pub(in crate::recovery::state) proof fn lemma_ring_push(old: &Recovery, new: &Recovery, x: Batch)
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
        mad: u64,
        recs: Ghost<Seq<SpecRecord>>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf_r(),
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
            rec_step_push(old(self).v(), final(self).v(), k, lost, recs@, mad),
            old(b).n() - final(b).n() <= x_rec(0),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
            let o = old(self).v();
            assert(o.space_count[sp(k)] <= o.records_total);
            lemma_push_room(o, k, recs@.len());
            assert(bwf(Batch { tree, space: sp(k) as u8, gen: o.space_gen[sp(k)], lost, floor: 0, bases: arbitrary(), est: Ghost(o.rtt), recs, next: Ghost(0), mad: Ghost(mad) })) by {
                assert forall|j: int| 0 <= j < seq(tree).len() implies rec_matches(#[trigger] seq(tree)[j].1, recs@[0 + j]) by {}
            }
        }
        tick(Tracked(b), 1);
        let i = Self::idx(k);
        proof {
            lemma_height21(tree);
            assert(seq(tree)[0] == seq(tree)[0]);
            assert(rec_matches(seq(tree)[0].1, recs@[0]));
        }
        proof {
            crate::sent_store::lemma_cost_h(byteq::avl::c_first(), byteq::avl::ht(tree));
        }
        let sent0 = match byteq::avl::first_b(&tree, Tracked(b)) {
            Some((_, x)) => x.time,
            None => 0,
        };
        let sent1 = if lost {
            0
        } else {
            proof {
                Self::lemma_newest(tree);
            }
            match byteq::avl::get_le_b(&tree, u64::MAX, Tracked(b)) {
                Some((_, x)) => x.time,
                None => 0,
            }
        };
        proof {
            if !lost {
                assert(rec_matches(seq(tree)[recs@.len() - 1].1, recs@.last()));
                assert(sent1 == recs@.last().time);
            }
        }
        let (a, c) = match k {
            PacketKind::Initial => (self.acked_at[1], self.acked_at[2]),
            PacketKind::Handshake => (self.acked_at[0], self.acked_at[2]),
            PacketKind::OneRtt => (self.acked_at[0], self.acked_at[1]),
        };
        let before = if sent0 > 0 { sent0 - 1 } else { 0 };
        let known = if a > c { a } else { c };
        let floor = if known > before { known } else { before };
        let bases = bases_of(&self.slots, self.n, mad, Tracked(b));
        let x = Batch { tree, space: i as u8, gen: self.space_gen[i], lost, floor, bases, est: Ghost(old(self).v().rtt), recs, next: Ghost(0), mad: Ghost(mad) };
        proof {
            Self::lemma_est_push(old(self), x);
        }
        let p = (self.head + self.len) % FIFO_CAP;
        let _blank = self.fifo.replace(p, x);
        self.len = self.len + 1;
        if !lost && sent1 > self.acked_sent[i] {
            self.acked_sent[i] = sent1;
        }
        if lost {
            proof {
                lemma_lost_le(old(self).backlog_v(), i as nat);
            }
            self.lost_n[i] = self.lost_n[i] + 1;
        }
        proof {
            if !lost {
                assert(self.acked_sent@ =~= old(self).acked_sent@.update(sp(k), max64(old(self).acked_sent@[sp(k)], recs@.last().time)));
            }
            Self::lemma_push_done(old(self), self, x, k, lost, recs@);
        }
    }

    /// The entry `get_le` finds below the largest number is the tree's last.
    proof fn lemma_newest(t: Tree<SentRecord>)
        requires
            avl_wf(t),
        ensures
            forall|j: int, key: u64, x: SentRecord| #[trigger] byteq::avl::last_le(seq(t), u64::MAX, j, key, x) ==> j == seq(t).len() - 1
                && x == seq(t).last().1,
    {
        assert forall|j: int, key: u64, x: SentRecord| #[trigger] byteq::avl::last_le(seq(t), u64::MAX, j, key, x) implies j == seq(t).len() - 1
            && x == seq(t).last().1 by {
            if j < seq(t).len() - 1 {
                assert(seq(t)[j + 1].0 > u64::MAX);
            }
        }
    }

    /// A batch made now has the slots' bases.
    proof fn lemma_est_push(old: &Recovery, x: Batch)
        requires
            old.parts_ok(),
            x.est@ == old.v().rtt,
            forall|m: int| 0 <= m < MAX_PATHS ==> #[trigger] x.bases@[m] == if m < old.n { base_dur(rtt_base(old.slots@[m].rtt@, 0, PacketKind::OneRtt), x.mad@) } else { u64::MAX },
        ensures
            est_ok(x, old.slots@, old.n as nat),
    {
        reveal(est_ok);
        assert forall|m: int| 0 <= m < MAX_PATHS implies #[trigger] x.bases@[m] == if m < old.n { base_dur(est_base(x.est@, old.slots@[m].id), x.mad@) } else { u64::MAX } by {
            if m < old.n {
                old.lemma_slot(m);
            }
        }
    }

    /// `push_batch`'s state: the ring grew by `x` and the lost count of its space by `lost`.
    #[verifier::spinoff_prover]
    pub(in crate::recovery::state) proof fn lemma_push_done(old: &Recovery, new: &Recovery, x: Batch, k: PacketKind, lost: bool, recs: Seq<SpecRecord>)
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
            x.floor == lot_floor(old.v(), k, recs),
            x.lost == lost,
            x.est@ == old.v().rtt,
            est_ok(x, old.slots@, old.n as nat),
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
            new.last_sent == old.last_sent,
            new.probes_owed == old.probes_owed,
            new.probe_first == old.probe_first,
            new.burst_sent == old.burst_sent,
            new.ack_only_last == old.ack_only_last,
            new.mark_next == old.mark_next,
            new.acked_at == old.acked_at,
            new.acked_sent@ == if lost {
                old.acked_sent@
            } else {
                old.acked_sent@.update(sp(k), max64(old.acked_sent@[sp(k)], recs.last().time))
            },
            new.space_count == old.space_count,
            new.space_gen == old.space_gen,
            new.records_total == old.records_total,
            new.td0 == old.td0,
            new.td1 == old.td1,
            new.td2 == old.td2,
        ensures
            new.wf_r(),
            rec_step_push(old.v(), new.v(), k, lost, recs, x.mad@),
    {
        let o = old.v();
        let sx = SpecRecBatch { lost, space: sp(k) as nat, gen: o.space_gen[sp(k)], records: recs, next: 0, floor: lot_floor(o, k, recs), est: o.rtt, mad: x.mad@ };
        assert(bview(x) == sx);
        Self::lemma_ring_push(old, new, x);
        Self::lemma_v_frame_ring(old, new);
        let v = new.v();
        assert(v.backlog == o.backlog.push(sx));
        assert(v == (SpecRecovery { backlog: o.backlog.push(sx), acked_sent: v.acked_sent, ..o }));
        lemma_pres_push(o, v, k, lost, recs, x.mad@);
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
            j as nat,
        ) by {
            lemma_lost_push(old.backlog_v(), sx, j as nat);
            vstd::array::lemma_array_index(new.lost_n, j);
            vstd::array::lemma_array_index(old.lost_n, j);
            assert(old.lost_n[j] == lost_cnt(old.backlog_v(), j as nat));
            lemma_lost_le(old.backlog_v(), j as nat);
            assert(new.backlog_v() == old.backlog_v().push(sx));
            if lost && j == sp(k) {
                assert(new.lost_n@[j] == old.lost_n@[j] + 1);
            } else {
                assert(new.lost_n@[j] == old.lost_n@[j]);
            }
        }
        assert forall|j: int| 0 <= j < new.len implies est_ok(#[trigger] new.at(j), new.slots@, new.n as nat) by {
            if j < old.len {
                assert(new.at(j) == old.at(j));
            }
        }
        if old.len > 0 {
            assert(new.at(0) == old.at(0));
        } else {
            assert(new.at(0) == x);
            assert(recs.take(0) =~= Seq::<SpecRecord>::empty());
        }
        assert(new.prefix() == old.prefix());
        assert(new.front_floor() == old.front_floor() || new.prefix().len() == 0);
        assert forall|j: int| 0 <= j < new.n implies (#[trigger] new.slots@[j]).run@ == slot_fold(
            new.slots@[j],
            new.prefix(),
            new.front_floor(),
        ) by {}
    }

    /// The view fields that read the slots and teardown, when only the ring moved.
    pub(in crate::recovery::state) proof fn lemma_v_frame_ring(old: &Recovery, new: &Recovery)
        requires
            new.slots == old.slots,
            new.n == old.n,
            new.td0 == old.td0,
            new.td1 == old.td1,
            new.td2 == old.td2,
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

    /// The records space `k` holds.
    pub fn space_count_of(&self, k: PacketKind) -> (r: u64)
        requires
            self.wf_r(),
        ensures
            r as nat == self.v().space_count[sp(k)],
    {
        self.space_count[Self::idx(k)]
    }

    /// Whether space `k` was never discarded.
    pub fn space_live(&self, k: PacketKind) -> (r: bool)
        requires
            self.wf_r(),
        ensures
            r == (self.v().space_gen[sp(k)] == 0),
    {
        self.space_gen[Self::idx(k)] == 0
    }

    pub fn on_discard(&mut self, k: PacketKind, store: Tree<SentRecord>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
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
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
        }
        // The call and its slot pass over at most `MAX_PATHS` slots, charged up front.
        tick(Tracked(b), (1 + MAX_PATHS) as u64);
        self.discard_core(k, store);
    }

    /// `on_discard`'s work, on no budget: its caller charges it (`on_discard`), or is the pre-cutover chain, which
    /// charges nothing (QC-6a2, ruling QC6A2-R2; QC-6b deletes that caller).
    pub fn discard_core(&mut self, k: PacketKind, store: Tree<SentRecord>)
        requires
            old(self).wf_r(),
            old(self).v().space_gen[sp(k)] < u32::MAX,
            old(self).v().space_gen[sp(k)] == 0,
            avl_wf(store),
            forall|i: int| 0 <= i < seq(store).len() ==> (#[trigger] seq(store)[i]).1.rec_ok(),
            seq(store).len() + bl_count(old(self).v(), k) <= old(self).v().space_count[sp(k)],
        ensures
            final(self).wf_r(),
            rec_step_discard(old(self).v(), final(self).v(), k, seq(store).len()),
    {
        proof {
            let o = old(self).v();
            assert(o.space_count[sp(k)] <= o.records_total);
        }
        let i = Self::idx(k);
        let mut j: usize = 0;
        while j < self.n
            invariant
                self.n == old(self).n,
                self.n <= MAX_PATHS,
                i < 3,
                j <= self.n,
                forall|m: int| 0 <= m < j ==> Self::disc_slot(#[trigger] self.slots@[m], old(self).slots@[m], i as int),
                forall|m: int| j <= m < MAX_PATHS ==> #[trigger] self.slots@[m] == old(self).slots@[m],
                self.pto_count == old(self).pto_count,
                self.loss_time == old(self).loss_time,
                self.probes_owed == old(self).probes_owed,
                self.probe_first == old(self).probe_first,
                self.burst_sent == old(self).burst_sent,
                self.ack_only_last == old(self).ack_only_last,
                self.mark_next == old(self).mark_next,
                self.acked_at == old(self).acked_at,
                self.acked_sent == old(self).acked_sent,
                self.space_count == old(self).space_count,
                self.space_gen == old(self).space_gen,
                self.records_total == old(self).records_total,
                self.lost_n == old(self).lost_n,
                self.fifo == old(self).fifo,
                self.head == old(self).head,
                self.len == old(self).len,
                self.td0 == old(self).td0,
                self.td1 == old(self).td1,
                self.td2 == old(self).td2,
            decreases self.n - j,
        {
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
        // R7: `records_total` keeps the space's records until `pump_step` frees them.
        self.space_count[i] = 0;
        self.space_gen[i] = self.space_gen[i] + 1;
        self.loss_time[i] = None;
        self.last_sent[i] = 0;
        self.probes_owed[i] = 0;
        if Self::first_is(self.probe_first, k) {
            self.probe_first = None;
        }
        self.ack_only_last[i] = None;
        self.mark_next[i] = false;
        self.pto_count = 0;
        self.burst_sent = 0;
        let ghost nodes = seq(store).len();
        if i == 0 {
            self.td0 = store;
        } else if i == 1 {
            self.td1 = store;
        } else {
            self.td2 = store;
        }
        proof {
            Self::lemma_discard_done(old(self), self, k, nodes);
        }
    }

    /// `lemma_discard_done`'s maps: slot by slot, space `k`'s bytes leave each path's count and its own map.
    #[verifier::spinoff_prover]
    proof fn lemma_discard_maps(old: &Recovery, new: &Recovery, k: PacketKind)
        requires
            old.wf_r(),
            new.n == old.n,
            forall|m: int| 0 <= m < old.n ==> Self::disc_slot(#[trigger] new.slots@[m], old.slots@[m], sp(k)),
        ensures
            distinct(new.slots@, old.n as nat),
            smap(new.slots@, old.n as nat, f_rtt()) == smap(old.slots@, old.n as nat, f_rtt()),
            new.v().cc == Map::new(
                old.v().cc.dom(),
                |q: PathId| SpecPathCc {
                    bytes_in_flight: sub0(old.v().cc[q].bytes_in_flight, sb(old.v(), sp(k), q)),
                    ..old.v().cc[q]
                },
            ),
            new.v().space_bytes == old.v().space_bytes.update(sp(k), Map::empty()),
    {
        let o = old.v();
        let v = new.v();
        let i = sp(k);
        let n = old.n as nat;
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
    }

    #[verifier::spinoff_prover]
    pub(in crate::recovery::state) proof fn lemma_discard_done(old: &Recovery, new: &Recovery, k: PacketKind, nodes: nat)
        requires
            old.wf_r(),
            old.v().space_gen[sp(k)] == 0,
            nodes + bl_count(old.v(), k) <= old.v().space_count[sp(k)],
            new.n == old.n,
            forall|m: int| 0 <= m < old.n ==> Self::disc_slot(#[trigger] new.slots@[m], old.slots@[m], sp(k)),
            new.pto_count == 0,
            new.loss_time@ == old.loss_time@.update(sp(k), None),
            new.last_sent@ == old.last_sent@.update(sp(k), 0),
            new.probes_owed@ == old.probes_owed@.update(sp(k), 0),
            new.probe_first == if old.probe_first == Some(k) {
                None
            } else {
                old.probe_first
            },
            new.burst_sent == 0,
            new.ack_only_last@ == old.ack_only_last@.update(sp(k), None),
            new.mark_next@ == old.mark_next@.update(sp(k), false),
            new.acked_sent == old.acked_sent,
            new.acked_at == old.acked_at,
            new.space_count@ == old.space_count@.update(sp(k), 0),
            new.space_gen@ == old.space_gen@.update(sp(k), (old.space_gen[sp(k)] + 1) as u32),
            new.records_total == old.records_total,
            new.lost_n@ == old.lost_n@,
            new.fifo == old.fifo,
            new.head == old.head,
            new.len == old.len,
            sp(k) == 0 ==> new.td1 == old.td1 && new.td2 == old.td2 && tree_ok(new.td0) && seq(new.td0).len() == nodes,
            sp(k) == 1 ==> new.td0 == old.td0 && new.td2 == old.td2 && tree_ok(new.td1) && seq(new.td1).len() == nodes,
            sp(k) == 2 ==> new.td0 == old.td0 && new.td1 == old.td1 && tree_ok(new.td2) && seq(new.td2).len() == nodes,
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
        assert(old.td2 is None || i != 2);
        assert(seq::<SentRecord>(None) =~= Seq::empty());
        Self::lemma_discard_maps(old, new, k);
        assert(v.loss_time =~= o.loss_time.update(i, None));
        assert(v.last_sent =~= o.last_sent.update(i, 0));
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
        assert forall|j: int| 0 <= j < 3 implies #[trigger] new.lost_n[j] == lost_cnt(new.backlog_v(), j as nat) by {
            vstd::array::lemma_array_index(new.lost_n, j);
            vstd::array::lemma_array_index(old.lost_n, j);
            assert(old.lost_n[j] == lost_cnt(old.backlog_v(), j as nat));
        }
        assert forall|j: int| 0 <= j < new.len implies est_ok(#[trigger] new.at(j), new.slots@, new.n as nat) by {
            assert(new.at(j) == old.at(j));
            assert forall|m: int| 0 <= m < old.n implies (#[trigger] new.slots@[m]).id == old.slots@[m].id by {
                assert(Self::disc_slot(new.slots@[m], old.slots@[m], i));
            }
            lemma_est_kept(old.at(j), old.slots@, new.slots@, n);
        }
        assert(new.prefix() == old.prefix());
        assert(new.front_floor() == old.front_floor() || new.prefix().len() == 0);
        assert forall|j: int| 0 <= j < new.n implies (#[trigger] new.slots@[j]).run@ == slot_fold(
            new.slots@[j],
            new.prefix(),
            new.front_floor(),
        ) by {
            assert(Self::disc_slot(new.slots@[j], old.slots@[j], i));
        }
    }

}

} // verus!
