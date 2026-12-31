//! `pump_step` (D18): a teardown node freed, or the front batch's next record accounted (D8, D11), every persistent-congestion fold stepped, and a retired lost batch answered by §7.6.2.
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
    /// D11, D18: one node of a discarded store freed.
    pub(in crate::recovery::state) fn pump_td(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            old(self).td0 is Some || old(self).td1 is Some || old(self).td2 is Some,
            old(b).n() >= c_pop() * 22 + 1,
        ensures
            final(self).wf_r(),
            final(self).v() == (SpecRecovery { teardown: (old(self).v().teardown - 1) as nat, ..pump_skip(old(self).v()) }),
            old(b).n() - final(b).n() <= c_pop() * 22 + 1,
            final(b).asked() <= old(b).asked(),
    {
        tick(Tracked(b), 1);
        let which: u8 = if self.td0.is_some() {
            0
        } else if self.td1.is_some() {
            1
        } else {
            2
        };
        let t = if which == 0 {
            self.td0.take()
        } else if which == 1 {
            self.td1.take()
        } else {
            self.td2.take()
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
        if which == 0 {
            self.td0 = t2;
        } else if which == 1 {
            self.td1 = t2;
        } else {
            self.td2 = t2;
        }
        proof {
            lemma_tree_len(old(self).td0);
            lemma_tree_len(old(self).td1);
            lemma_tree_len(old(self).td2);
            old(self).lemma_wf_r();
            assert(old(self).v().teardown > 0);
        }
        // R7: the node leaves `records_total`.
        self.records_total = self.records_total - 1;
        proof {
            let o = old(self).v();
            assert(self.v().space_bytes =~= o.space_bytes);
            assert(self.backlog_v() =~= old(self).backlog_v());
            assert(self.v() == (SpecRecovery { teardown: (o.teardown - 1) as nat, ..pump_skip(o) }));
            assert(o.teardown > 0);
            lemma_pres_pump(o, self.v(), 0, 0);
            assert forall|j: int| 0 <= j < self.len implies #[trigger] bwf(self.at(j)) by {
                assert(self.at(j) == old(self).at(j));
            }
            assert forall|j: int| 1 <= j < self.len implies (#[trigger] self.at(j)).next@ == 0 by {
                assert(self.at(j) == old(self).at(j));
            }
            assert forall|j: int| 0 <= j < self.len implies est_ok(#[trigger] self.at(j), self.slots@, self.n as nat) by {
                assert(self.at(j) == old(self).at(j));
            }
            assert(self.prefix() == old(self).prefix());
            assert(old(self).space_gen[0] == 0 ==> old(self).td0 is None);
        }
    }

    /// The ring with its front batch rewritten in place.
    pub(in crate::recovery::state) proof fn lemma_ring_front(old: &Recovery, new: &Recovery, x: Batch)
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
    pub(in crate::recovery::state) proof fn lemma_ring_pop(old: &Recovery, new: &Recovery, x: Batch)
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

    /// Slot `m`'s fold over the records taken decides `pc_declared` on its path, and `prev` what it decided before the last.
    pub(in crate::recovery::state) proof fn lemma_pc_hit(s2: Seq<PathSlot>, n: nat, d: SpecRecovery, before: Seq<SpecRecord>, recs: Seq<SpecRecord>, floor: u64, est: Map<PathId, SpecPathRtt>, mad: u64, m: int, prev: u64)
        requires
            n <= s2.len(),
            0 <= m < n,
            distinct(s2, n),
            d.cc == smap(s2, n, f_cc()),
            d.rtt == smap(s2, n, f_rtt()),
            s2[m].run@ == pc_fold(recs, s2[m].id, cc_key(s2[m].cc@.epoch), rtt_key(pc_since(s2[m].rtt@.first_sample_time, floor))),
            (prev > est_dur(est, s2[m].id, mad)) == (pc_fold(before, s2[m].id, cc_key(s2[m].cc@.epoch), rtt_key(pc_since(s2[m].rtt@.first_sample_time, floor))).best
                > est_dur(est, s2[m].id, mad)),
        ensures
            ({
                let q = s2[m].id;
                (s2[m].run@.best > est_dur(est, q, mad) && !(prev > est_dur(est, q, mad))) == pc_hit(
                    before,
                    recs,
                    q,
                    d.cc[q],
                    pc_rtt(d.rtt[q], floor),
                    est_dur(est, q, mad),
                )
            }),
    {
        let q = s2[m].id;
        lemma_smap_get(s2, n, f_cc(), m);
        lemma_smap_get(s2, n, f_rtt(), m);
        lemma_fold_congr(recs, q, cc_key(s2[m].cc@.epoch), rtt_key(pc_since(s2[m].rtt@.first_sample_time, floor)), d.cc[q], pc_rtt(d.rtt[q], floor));
        lemma_fold_declared(recs, q, d.cc[q], pc_rtt(d.rtt[q], floor), est_dur(est, q, mad));
        lemma_fold_congr(before, q, cc_key(s2[m].cc@.epoch), rtt_key(pc_since(s2[m].rtt@.first_sample_time, floor)), d.cc[q], pc_rtt(d.rtt[q], floor));
        lemma_fold_declared(before, q, d.cc[q], pc_rtt(d.rtt[q], floor), est_dur(est, q, mad));
    }

    /// `pc_all`'s step from `s2` to `s3`.
    pub open spec fn pc_slots(s2: Seq<PathSlot>, s3: Seq<PathSlot>, n: nat, bs: Seq<u64>, prev: Seq<u64>) -> bool {
        forall|m: int| 0 <= m < MAX_PATHS ==> {
            let o = s2[m];
            let x = #[trigger] s3[m];
            let hit = m < n && o.run@.best > bs[m] && !(prev[m] > bs[m]);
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

    /// `bs` are the bases of the slots' paths by the estimates `est`.
    pub open spec fn bases_by(s2: Seq<PathSlot>, n: nat, est: Map<PathId, SpecPathRtt>, bs: Seq<u64>, mad: u64) -> bool {
        forall|m: int| 0 <= m < n ==> #[trigger] bs[m] == base_dur(est_base(est, s2[m].id), mad)
    }

    /// `prev` decides what the folds over `before` did.
    pub open spec fn prev_by(s2: Seq<PathSlot>, n: nat, before: Seq<SpecRecord>, floor: u64, bs: Seq<u64>, prev: Seq<u64>) -> bool {
        forall|m: int|
            0 <= m < n ==> (#[trigger] prev[m] > bs[m]) == (pc_fold(
                before,
                s2[m].id,
                cc_key(s2[m].cc@.epoch),
                rtt_key(pc_since(s2[m].rtt@.first_sample_time, floor)),
            ).best > bs[m])
    }

    /// Every slot's fold covers the records `recs`.
    pub open spec fn pc_runs(s2: Seq<PathSlot>, n: nat, recs: Seq<SpecRecord>, floor: u64) -> bool {
        forall|m: int|
            0 <= m < n ==> (#[trigger] s2[m]).run@ == pc_fold(
                recs,
                s2[m].id,
                cc_key(s2[m].cc@.epoch),
                rtt_key(pc_since(s2[m].rtt@.first_sample_time, floor)),
            )
    }

    /// The `cc` map after §7.6.2's response, at key `q`.
    pub(in crate::recovery::state) proof fn lemma_pc_cc_at(s2: Seq<PathSlot>, s3: Seq<PathSlot>, n: nat, d: SpecRecovery, before: Seq<SpecRecord>, recs: Seq<SpecRecord>, floor: u64, est: Map<PathId, SpecPathRtt>, bs: Seq<u64>, mad: u64, q: u64, prev: Seq<u64>)
        requires
            n <= MAX_PATHS,
            s2.len() == MAX_PATHS,
            s3.len() == MAX_PATHS,
            distinct(s2, n),
            distinct(s3, n),
            d.cc == smap(s2, n, f_cc()),
            d.rtt == smap(s2, n, f_rtt()),
            Self::pc_runs(s2, n, recs, floor),
            Self::pc_slots(s2, s3, n, bs, prev),
            Self::prev_by(s2, n, before, floor, bs, prev),
            Self::bases_by(s2, n, est, bs, mad),
        ensures
            smap(s3, n, f_cc()).contains_key(q) == pc_apply(d, before, recs, floor, est, mad).cc.contains_key(q),
            smap(s3, n, f_cc()).contains_key(q) ==> smap(s3, n, f_cc())[q] == pc_apply(d, before, recs, floor, est, mad).cc[q],
    {
        lemma_smap_total(s3, n, f_cc(), q);
        lemma_smap_total(s2, n, f_cc(), q);
        if exists|m: int| 0 <= m < n && (#[trigger] s2[m]).id == q {
            let m = choose|m: int| 0 <= m < n && (#[trigger] s2[m]).id == q;
            lemma_smap_get(s3, n, f_cc(), m);
            lemma_smap_get(s2, n, f_cc(), m);
            Self::lemma_pc_hit(s2, n, d, before, recs, floor, est, mad, m, prev[m]);
            assert(bs[m] == base_dur(est_base(est, s2[m].id), mad));
        }
        if exists|m: int| 0 <= m < n && (#[trigger] s3[m]).id == q {
            let m = choose|m: int| 0 <= m < n && (#[trigger] s3[m]).id == q;
            assert(s2[m].id == q);
        }
    }

    /// The `rtt` map after §7.6.2's response, at key `q`.
    pub(in crate::recovery::state) proof fn lemma_pc_rtt_at(s2: Seq<PathSlot>, s3: Seq<PathSlot>, n: nat, d: SpecRecovery, before: Seq<SpecRecord>, recs: Seq<SpecRecord>, floor: u64, est: Map<PathId, SpecPathRtt>, bs: Seq<u64>, mad: u64, q: u64, prev: Seq<u64>)
        requires
            n <= MAX_PATHS,
            s2.len() == MAX_PATHS,
            s3.len() == MAX_PATHS,
            distinct(s2, n),
            distinct(s3, n),
            d.cc == smap(s2, n, f_cc()),
            d.rtt == smap(s2, n, f_rtt()),
            Self::pc_runs(s2, n, recs, floor),
            Self::pc_slots(s2, s3, n, bs, prev),
            Self::prev_by(s2, n, before, floor, bs, prev),
            Self::bases_by(s2, n, est, bs, mad),
        ensures
            smap(s3, n, f_rtt()).contains_key(q) == pc_apply(d, before, recs, floor, est, mad).rtt.contains_key(q),
            smap(s3, n, f_rtt()).contains_key(q) ==> smap(s3, n, f_rtt())[q] == pc_apply(d, before, recs, floor, est, mad).rtt[q],
    {
        lemma_smap_total(s3, n, f_rtt(), q);
        lemma_smap_total(s2, n, f_rtt(), q);
        lemma_smap_total(s2, n, f_cc(), q);
        if exists|m: int| 0 <= m < n && (#[trigger] s2[m]).id == q {
            let m = choose|m: int| 0 <= m < n && (#[trigger] s2[m]).id == q;
            lemma_smap_get(s3, n, f_rtt(), m);
            lemma_smap_get(s2, n, f_rtt(), m);
            lemma_smap_get(s2, n, f_cc(), m);
            Self::lemma_pc_hit(s2, n, d, before, recs, floor, est, mad, m, prev[m]);
            assert(bs[m] == base_dur(est_base(est, s2[m].id), mad));
        }
        if exists|m: int| 0 <= m < n && (#[trigger] s3[m]).id == q {
            let m = choose|m: int| 0 <= m < n && (#[trigger] s3[m]).id == q;
            assert(s2[m].id == q);
        }
    }

    /// The maps after §7.6.2's response are `pc_apply`'s: each slot's fold over the batch decides `pc_declared`.
    pub(in crate::recovery::state) proof fn lemma_pc_maps(s2: Seq<PathSlot>, s3: Seq<PathSlot>, n: nat, d: SpecRecovery, before: Seq<SpecRecord>, recs: Seq<SpecRecord>, floor: u64, est: Map<PathId, SpecPathRtt>, bs: Seq<u64>, mad: u64, prev: Seq<u64>)
        requires
            n <= MAX_PATHS,
            s2.len() == MAX_PATHS,
            s3.len() == MAX_PATHS,
            distinct(s2, n),
            d.cc == smap(s2, n, f_cc()),
            d.rtt == smap(s2, n, f_rtt()),
            Self::pc_runs(s2, n, recs, floor),
            Self::pc_slots(s2, s3, n, bs, prev),
            Self::prev_by(s2, n, before, floor, bs, prev),
            Self::bases_by(s2, n, est, bs, mad),
        ensures
            smap(s3, n, f_cc()) == pc_apply(d, before, recs, floor, est, mad).cc,
            smap(s3, n, f_rtt()) == pc_apply(d, before, recs, floor, est, mad).rtt,
            forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s3, n, f_sb(k)) == smap(s2, n, f_sb(k)),
    {
        let p = pc_apply(d, before, recs, floor, est, mad);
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
            Self::lemma_pc_cc_at(s2, s3, n, d, before, recs, floor, est, bs, mad, q, prev);
        }
        assert(smap(s3, n, f_cc()) =~= p.cc);
        assert forall|q: u64| #[trigger] smap(s3, n, f_rtt()).contains_key(q) == p.rtt.contains_key(q) && (smap(
            s3,
            n,
            f_rtt(),
        ).contains_key(q) ==> smap(s3, n, f_rtt())[q] == p.rtt[q]) by {
            Self::lemma_pc_rtt_at(s2, s3, n, d, before, recs, floor, est, bs, mad, q, prev);
        }
        assert(smap(s3, n, f_rtt()) =~= p.rtt);
        assert forall|k: int| 0 <= k < 3 implies #[trigger] smap(s3, n, f_sb(k)) == smap(s2, n, f_sb(k)) by {
            assert forall|m: int| 0 <= m < n implies (#[trigger] s3[m]).id == s2[m].id && f_sb(k)(s3[m]) == f_sb(k)(
                s2[m],
            ) by {}
            lemma_smap_congr(s3, s2, n, f_sb(k), f_sb(k));
        }
    }

    /// The take judges persistent congestion (`rec_step_pump`).
    pub open spec fn judges(o: SpecRecovery, bv: SpecRecBatch) -> bool {
        bv.lost && pc_takes(bv) && pc_due(o, bv)
    }

    /// The slots `s3` after the take's judgment hold what `rec_step_pump` says of `done`.
    #[verifier::spinoff_prover]
    pub(in crate::recovery::state) proof fn lemma_pc_take(
        old: &Recovery,
        bv: SpecRecBatch,
        mid: SpecRecovery,
        done: SpecRecovery,
        s2: Seq<PathSlot>,
        s3: Seq<PathSlot>,
        prev: Seq<u64>,
    )
        requires
            old.wf_r(),
            old.len > 0,
            bv == bview(old.at(0)),
            done == (SpecRecovery { backlog: done.backlog, ..mid }),
            mid.acked_sent == old.v().acked_sent,
            distinct(s2, old.n as nat),
            s2.len() == MAX_PATHS,
            s3.len() == MAX_PATHS,
            smap(s2, old.n as nat, f_cc()) == mid.cc,
            smap(s2, old.n as nat, f_rtt()) == mid.rtt,
            forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s2, old.n as nat, f_sb(k)) == mid.space_bytes[k],
            forall|m: int| 0 <= m < old.n ==> (#[trigger] s2[m]).id == old.slots@[m].id,
            forall|m: int| 0 <= m < old.n ==> (#[trigger] s2[m]).run@ == slot_fold(s2[m], pc_upto(bv), bv.floor),
            !Self::judges(old.v(), bv) ==> s3 == s2,
            Self::judges(old.v(), bv) ==> Self::pc_slots(s2, s3, old.n as nat, old.at(0).bases@, prev) && Self::prev_by(
                s2,
                old.n as nat,
                pc_before(bv),
                bv.floor,
                old.at(0).bases@,
                prev,
            ),
        ensures
            distinct(s3, old.n as nat),
            forall|m: int| 0 <= m < MAX_PATHS ==> {
                let o = s2[m];
                let x = #[trigger] s3[m];
                &&& x.id == o.id
                &&& x.run == o.run
                &&& x.cc@.epoch == o.cc@.epoch
                &&& x.rtt@.first_sample_time == o.rtt@.first_sample_time
            },
            ({
                let want = if Self::judges(old.v(), bv) {
                    pc_apply(done, pc_before(bv), pc_upto(bv), bv.floor, bv.est, bv.mad)
                } else {
                    done
                };
                &&& smap(s3, old.n as nat, f_cc()) == want.cc
                &&& smap(s3, old.n as nat, f_rtt()) == want.rtt
                &&& forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s3, old.n as nat, f_sb(k)) == want.space_bytes[k]
                &&& want == (SpecRecovery { cc: want.cc, rtt: want.rtt, ..done })
            }),
    {
        let n = old.n as nat;
        if Self::judges(old.v(), bv) {
            assert(Self::bases_by(s2, n, bv.est, old.at(0).bases@, bv.mad)) by {
                reveal(est_ok);
                assert(est_ok(old.at(0), old.slots@, n));
            }
            Self::lemma_pc_maps(s2, s3, n, done, pc_before(bv), pc_upto(bv), bv.floor, bv.est, old.at(0).bases@, bv.mad, prev);
        }
        assert forall|a: int, c: int| 0 <= a < c < n implies (#[trigger] s3[a]).id != (#[trigger] s3[c]).id by {
            assert(s3[a].id == s2[a].id && s3[c].id == s2[c].id);
        }
    }

    /// The common state of the two endings of `pump_front`: everything but the slots and ring is `mid`'s.
    pub closed spec fn front_common(old: &Recovery, new: &Recovery, mid: SpecRecovery) -> bool {
        &&& new.n == old.n
        &&& new.pto_count == old.pto_count
        &&& new.loss_time == old.loss_time
        &&& new.last_sent == old.last_sent
        &&& new.probes_owed == old.probes_owed
        &&& new.probe_first == old.probe_first
        &&& new.burst_sent == old.burst_sent
        &&& new.ack_only_last == old.ack_only_last
        &&& new.mark_next == old.mark_next
        &&& new.acked_at == old.acked_at
        &&& new.acked_sent == old.acked_sent
        &&& new.space_gen == old.space_gen
        &&& new.space_count@.map_values(|x: u64| x as nat) == mid.space_count
        &&& new.records_total as nat == mid.records_total
        &&& new.td0 is None
        &&& new.td1 is None
        &&& new.td2 is None
        &&& new.fifo.wf()
        &&& new.fifo.cap() == FIFO_CAP
    }

    /// The front batch kept, one record further on.
    #[verifier::spinoff_prover]
    pub(in crate::recovery::state) proof fn lemma_front_kept(
        old: &Recovery,
        new: &Recovery,
        mad: u64,
        now: u64,
        live: bool,
        bv: SpecRecBatch,
        r: SpecRecord,
        s2: Seq<PathSlot>,
        s3: Seq<PathSlot>,
        prev: Seq<u64>,
        fb2: Batch,
    )
        requires
            old.wf_r(),
            old.td0 is None,
            old.td1 is None,
            old.td2 is None,
            old.len > 0,
            bv == bview(old.at(0)),
            r == bv.records[bv.next as int],
            live == (bv.gen == old.space_gen[bv.space as int]),
            Self::front_common(old, new, pump_mid(old.v(), bv, r, now)),
            new.slots@ == s3,
            s2.len() == MAX_PATHS,
            s3.len() == MAX_PATHS,
            !Self::judges(old.v(), bv) ==> s3 == s2,
            Self::judges(old.v(), bv) ==> Self::pc_slots(s2, s3, old.n as nat, old.at(0).bases@, prev) && Self::prev_by(
                s2,
                old.n as nat,
                pc_before(bv),
                bv.floor,
                old.at(0).bases@,
                prev,
            ),
            new.head == old.head,
            new.len == old.len,
            new.lost_n == old.lost_n,
            new.fifo@ == old.fifo@.update(old.head as int, fb2),
            bwf(fb2),
            bview(fb2) == (SpecRecBatch { next: bv.next + 1, ..bv }),
            fb2.bases == old.at(0).bases,
            distinct(s2, old.n as nat),
            ({
                let mid = pump_mid(old.v(), bv, r, now);
                &&& smap(s2, old.n as nat, f_cc()) == mid.cc
                &&& smap(s2, old.n as nat, f_rtt()) == mid.rtt
                &&& forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s2, old.n as nat, f_sb(k)) == mid.space_bytes[k]
            }),
            forall|m: int| 0 <= m < old.n ==> (#[trigger] s2[m]).id == old.slots@[m].id,
            forall|m: int| 0 <= m < old.n ==> (#[trigger] s2[m]).run@ == slot_fold(s2[m], bv.records.take(bv.next + 1int), bv.floor),
        ensures
            new.wf_r(),
            rec_step_pump(old.v(), new.v(), mad, now),
    {
        let o = old.v();
        let mid = pump_mid(o, bv, r, now);
        let b2 = SpecRecBatch { next: bv.next + 1, ..bv };
        Self::lemma_ring_front(old, new, fb2);
        assert(o.backlog[0] == bv);
        assert(seq::<SentRecord>(None) =~= Seq::empty());
        let done = SpecRecovery { backlog: o.backlog.update(0, b2), ..mid };
        Self::lemma_pc_take(old, bv, mid, done, s2, s3, prev);
        let v = new.v();
        let want = if Self::judges(o, bv) { pc_apply(done, pc_before(bv), pc_upto(bv), bv.floor, bv.est, bv.mad) } else { done };
        assert(v.space_bytes =~= want.space_bytes);
        assert(v.probes_owed =~= want.probes_owed);
        assert(v == want);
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
            j as nat,
        ) by {
            lemma_lost_front(old.backlog_v(), b2, j as nat);
            vstd::array::lemma_array_index(new.lost_n, j);
            vstd::array::lemma_array_index(old.lost_n, j);
            assert(old.lost_n[j] == lost_cnt(old.backlog_v(), j as nat));
        }
        assert forall|j: int| 0 <= j < new.len implies est_ok(#[trigger] new.at(j), new.slots@, new.n as nat) by {
            assert(new.at(j).bases == old.at(j).bases && new.at(j).est@ == old.at(j).est@);
            assert(est_ok(new.at(j), old.slots@, old.n as nat)) by {
                reveal(est_ok);
                assert(est_ok(old.at(j), old.slots@, old.n as nat));
            }
            assert forall|m: int| 0 <= m < old.n implies (#[trigger] s3[m]).id == old.slots@[m].id by {
                assert(s3[m].id == s2[m].id);
            }
            lemma_est_kept(new.at(j), old.slots@, s3, old.n as nat);
        }
        assert(new.prefix() == bv.records.take(bv.next + 1int));
        assert forall|m: int| 0 <= m < old.n implies (#[trigger] new.slots@[m]).run@ == slot_fold(new.slots@[m], new.prefix(), new.front_floor()) by {
            assert(s3[m].id == s2[m].id);
        }
    }

    /// The front batch retired: the ring moves on, every fold restarts, and a lost batch of a live space applies
    /// §7.6.2 (`s3`: the slots after `pc_all`, or `s2` when it did not run).
    #[verifier::spinoff_prover]
    pub(in crate::recovery::state) proof fn lemma_front_retired(
        old: &Recovery,
        new: &Recovery,
        mad: u64,
        now: u64,
        live: bool,
        bv: SpecRecBatch,
        r: SpecRecord,
        s2: Seq<PathSlot>,
        s3: Seq<PathSlot>,
        prev: Seq<u64>,
    )
        requires
            old.wf_r(),
            old.td0 is None,
            old.td1 is None,
            old.td2 is None,
            old.len > 0,
            bv == bview(old.at(0)),
            r == bv.records[bv.next as int],
            bv.next + 1 == bv.records.len(),
            live == (bv.gen == old.space_gen[bv.space as int]),
            Self::front_common(old, new, pump_mid(old.v(), bv, r, now)),
            new.head == (old.head + 1) % (FIFO_CAP as int),
            new.len == old.len - 1,
            new.lost_n@ == if bv.lost {
                old.lost_n@.update(bv.space as int, (old.lost_n[bv.space as int] - 1) as u64)
            } else {
                old.lost_n@
            },
            new.fifo@[old.head as int] == old.fifo@[old.head as int] || true,
            blank_ok(new.fifo@[old.head as int]),
            forall|j: int| 0 <= j < FIFO_CAP && j != old.head ==> #[trigger] new.fifo@[j] == old.fifo@[j],
            new.fifo@.len() == FIFO_CAP,
            distinct(s2, old.n as nat),
            s2.len() == MAX_PATHS,
            s3.len() == MAX_PATHS,
            ({
                let mid = pump_mid(old.v(), bv, r, now);
                &&& smap(s2, old.n as nat, f_cc()) == mid.cc
                &&& smap(s2, old.n as nat, f_rtt()) == mid.rtt
                &&& forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s2, old.n as nat, f_sb(k)) == mid.space_bytes[k]
            }),
            forall|m: int| 0 <= m < old.n ==> (#[trigger] s2[m]).id == old.slots@[m].id,
            forall|m: int| 0 <= m < old.n ==> (#[trigger] s2[m]).run@ == slot_fold(s2[m], pc_upto(bv), bv.floor),
            !Self::judges(old.v(), bv) ==> s3 == s2,
            Self::judges(old.v(), bv) ==> Self::pc_slots(s2, s3, old.n as nat, old.at(0).bases@, prev) && Self::prev_by(
                s2,
                old.n as nat,
                pc_before(bv),
                bv.floor,
                old.at(0).bases@,
                prev,
            ),
            forall|m: int| 0 <= m < MAX_PATHS ==> same_proj(#[trigger] new.slots@[m], s3[m]),
            forall|m: int| 0 <= m < old.n ==> (#[trigger] new.slots@[m]).run@ == run_empty(),
        ensures
            new.wf_r(),
            rec_step_pump(old.v(), new.v(), mad, now),
    {
        let o = old.v();
        let mid = pump_mid(o, bv, r, now);
        let n = old.n as nat;
        let done = SpecRecovery { backlog: o.backlog.skip(1), ..mid };
        let x = new.fifo@[old.head as int];
        assert(new.fifo@ =~= old.fifo@.update(old.head as int, x));
        Self::lemma_ring_pop(old, new, x);
        assert(o.backlog[0] == bv);
        assert(seq::<SentRecord>(None) =~= Seq::empty());
        Self::lemma_pc_take(old, bv, mid, done, s2, s3, prev);
        lemma_maps_same(new.slots@, s3, n);
        let v = new.v();
        let want = if Self::judges(o, bv) { pc_apply(done, pc_before(bv), pc_upto(bv), bv.floor, bv.est, bv.mad) } else { done };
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
                assert(s3[a].id == s2[a].id && s3[c].id == s2[c].id);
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
            j as nat,
        ) by {
            lemma_lost_front(old.backlog_v(), bv, j as nat);
            vstd::array::lemma_array_index(new.lost_n, j);
            vstd::array::lemma_array_index(old.lost_n, j);
            assert(old.lost_n[j] == lost_cnt(old.backlog_v(), j as nat));
        }
        if new.len > 0 {
            assert(new.at(0) == old.at(1));
            assert(new.at(0).recs@.take(0) =~= Seq::<SpecRecord>::empty());
        }
        assert forall|j: int| 0 <= j < new.len implies est_ok(#[trigger] new.at(j), new.slots@, new.n as nat) by {
            assert(new.at(j) == old.at(j + 1));
            assert forall|m: int| 0 <= m < n implies (#[trigger] new.slots@[m]).id == old.slots@[m].id by {
                assert(same_proj(new.slots@[m], s3[m]));
                assert(s3[m].id == s2[m].id);
            }
            lemma_est_kept(old.at(j + 1), old.slots@, new.slots@, n);
        }
        assert(new.prefix() =~= Seq::<SpecRecord>::empty());
    }

    /// D18: the front batch's next record processed (accounted when its space is live), the batch advanced or retired,
    /// and a retired lost batch of a live space answered by §7.6.2.
    #[verifier::spinoff_prover]
    pub(in crate::recovery::state) fn pump_front(&mut self, mad: u64, now: u64, Tracked(b): Tracked<&mut Budget>) -> (res: Option<(bool, usize, SentRecord)>)
        requires
            old(self).wf_r(),
            old(self).td0 is None,
            old(self).td1 is None,
            old(self).td2 is None,
            old(self).len > 0,
            old(b).n() >= c_pop() * 22 + 4 * MAX_PATHS,
        ensures
            final(self).wf_r(),
            rec_step_pump(old(self).v(), final(self).v(), mad, now),
            match (res, pump_report(old(self).v())) {
                (None, None) => true,
                (Some((l, i, p)), Some((l2, rec))) => l == l2 && rec_matches(p, rec) && p.rec_ok()
                    && i as nat == old(self).v().backlog[0].space,
                _ => false,
            },
            old(b).n() - final(b).n() <= c_pop() * 22 + 4 * MAX_PATHS,
            final(b).asked() <= old(b).asked(),
    {
        let ghost o = old(self).v();
        let h = self.head;
        proof {
            Self::lemma_front_at(old(self));
        }
        let fb = self.fifo.replace(h, Self::blank());
        let Batch { tree, space, gen, lost, floor, mad: held, bases, est, recs, next } = fb;
        let i = space as usize;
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
        proof {
            if live {
                lemma_front_live(o);
            } else {
                lemma_front_stale(o);
            }
        }
        self.take_record(i, &rec, lost, live, now, Ghost(o), Ghost(bv), Ghost(r), Tracked(b));
        let ghost s1 = self.slots@;
        let mut prev = fold_all(
            &mut self.slots,
            self.n,
            rec.time,
            rec.acked_before,
            rec.path,
            rec.ack_eliciting,
            rec.path_datagram,
            rec.epoch,
            floor,
            Ghost(r),
            Tracked(b),
        );
        let ghost s2 = self.slots@;
        proof {
            Self::lemma_after_fold(old(self), s1, s2, bv, r, now, live);
        }
        judge_take(&mut self.slots, self.n, &bases, &mut prev, &self.acked_sent, i, lost, t2.is_none(), live, floor, Ghost(o), Ghost(bv), Tracked(b));
        let ghost s3 = self.slots@;
        proof {
            Self::lemma_prev_by(old(self), s1, s2, bv, prev@);
            assert(old(self).at(0).bases@ == bases@);
        }
        if t2.is_none() {
            proof {
                lemma_tree_len(t2);
            }
            self.head = (h + 1) % FIFO_CAP;
            self.len = self.len - 1;
            if lost {
                proof {
                    lemma_lost_front(old(self).backlog_v(), bv, i as nat);
                }
                self.lost_n[i] = self.lost_n[i] - 1;
            }
            reset_runs(&mut self.slots, self.n, Tracked(b));
            proof {
                Self::lemma_front_retired(old(self), self, mad, now, live, bv, r, s2, s3, prev@);
            }
        } else {
            let fb2 = Batch { tree: t2, space, gen, lost, floor, mad: held, bases, est, recs, next: Ghost(next@ + 1) };
            proof {
                Self::lemma_fb2(fb, fb2, _key, rec);
            }
            self.fifo.set(h, fb2);
            proof {
                assert(self.fifo@ =~= old(self).fifo@.update(h as int, fb2));
                Self::lemma_front_kept(old(self), self, mad, now, live, bv, r, s2, s3, prev@, fb2);
            }
        }
        if live {
            Some((lost, i, rec))
        } else {
            None
        }
    }

    /// `pump_step`, and the space the record was sent in (the connection's handlers act in it).
    pub fn pump_step_sp(&mut self, mad: u64, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(bool, usize, SentRecord)>)
        requires
            old(self).wf_r(),
            old(b).n() >= x_rec(2),
        ensures
            final(self).wf_r(),
            rec_step_pump(old(self).v(), final(self).v(), mad, now),
            match (r, pump_report(old(self).v())) {
                (None, None) => true,
                (Some((l, i, p)), Some((l2, rec))) => l == l2 && rec_matches(p, rec) && p.rec_ok()
                    && i as nat == old(self).v().backlog[0].space,
                _ => false,
            },
            rec_has_backlog(old(self).v()) ==> rec_measure(final(self).v()) < rec_measure(old(self).v()),
            old(b).n() - final(b).n() <= x_rec(2),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
            lemma_tree_len(self.td0);
            lemma_tree_len(self.td1);
            lemma_tree_len(self.td2);
            assert(c_pop() == 6);
        }
        tick(Tracked(b), 1);
        let r = if self.td0.is_some() || self.td1.is_some() || self.td2.is_some() {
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
            final(b).asked() <= old(b).asked(),
    {
        match self.pump_step_sp(mad, now, Tracked(b)) {
            Some((l, _, p)) => Some((l, p)),
            None => None,
        }
    }

    /// The front batch, as `pump_front` takes it out.
    pub(in crate::recovery::state) proof fn lemma_front_at(old: &Recovery)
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
    pub(in crate::recovery::state) proof fn lemma_popped(fb: Batch, t2: Tree<SentRecord>, key: u64, rec: SentRecord)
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

    /// D8, D11: record `r` of the front batch `bv` processed (`pump_mid`): accounted, its loss answered, or skipped.
    pub(in crate::recovery::state) fn take_record(
        &mut self,
        i: usize,
        rec: &SentRecord,
        lost: bool,
        live: bool,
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
            live == (bv.gen == v.space_gen[i as int]),
            rec_matches(*rec, r),
            v.cc == smap(old(self).slots@, old(self).n as nat, f_cc()),
            v.rtt == smap(old(self).slots@, old(self).n as nat, f_rtt()),
            v.space_bytes == Seq::new(3, |k: int| smap(old(self).slots@, old(self).n as nat, f_sb(k))),
            v.space_count == old(self).space_count@.map_values(|x: u64| x as nat),
            v.records_total == old(self).records_total as nat,
            v.cc.contains_key(r.path),
            live ==> v.space_count[i as int] >= 1,
            v.records_total >= 1,
            old(b).n() >= MAX_PATHS,
        ensures
            ({
                let w = pump_mid(v, bv, r, now);
                &&& smap(final(self).slots@, final(self).n as nat, f_cc()) == w.cc
                &&& smap(final(self).slots@, final(self).n as nat, f_rtt()) == w.rtt
                &&& forall|k: int|
                    0 <= k < 3 ==> #[trigger] smap(final(self).slots@, final(self).n as nat, f_sb(k)) == w.space_bytes[k]
                &&& final(self).space_count@.map_values(|x: u64| x as nat) == w.space_count
                &&& final(self).records_total as nat == w.records_total
            }),
            !live && !lost ==> final(self).slots@ == old(self).slots@,
            distinct(final(self).slots@, final(self).n as nat),
            forall|m: int|
                0 <= m < MAX_PATHS ==> {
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
            final(self).last_sent == old(self).last_sent,
            final(self).probes_owed == old(self).probes_owed,
            final(self).probe_first == old(self).probe_first,
            final(self).burst_sent == old(self).burst_sent,
            final(self).ack_only_last == old(self).ack_only_last,
            final(self).mark_next == old(self).mark_next,
            final(self).acked_at == old(self).acked_at,
            final(self).acked_sent == old(self).acked_sent,
            final(self).space_gen == old(self).space_gen,
            final(self).lost_n == old(self).lost_n,
            final(self).fifo == old(self).fifo,
            final(self).head == old(self).head,
            final(self).len == old(self).len,
            final(self).td0 == old(self).td0,
            final(self).td1 == old(self).td1,
            final(self).td2 == old(self).td2,
            old(b).n() - final(b).n() <= MAX_PATHS,
            final(b).asked() <= old(b).asked(),
    {
        if live {
            self.account(i, rec, lost, now, Ghost(v), Ghost(bv), Ghost(r), Tracked(b));
        } else {
            if lost {
                self.answer_late(rec, now, Ghost(v), Ghost(r), Tracked(b));
            }
            // R7: the stale record leaves `records_total`.
            self.records_total = self.records_total - 1;
            proof {
                assert(!lost ==> v.space_bytes =~= Seq::new(3, |k: int| smap(self.slots@, self.n as nat, f_sb(k))));
            }
        }
    }

    /// A lost record `r` of a discarded space answered on its path's slot (`pump_late`): the slot maps become its.
    pub(in crate::recovery::state) fn answer_late(
        &mut self,
        rec: &SentRecord,
        now: u64,
        Ghost(v): Ghost<SpecRecovery>,
        Ghost(r): Ghost<SpecRecord>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).n <= MAX_PATHS,
            distinct(old(self).slots@, old(self).n as nat),
            rec_matches(*rec, r),
            v.cc == smap(old(self).slots@, old(self).n as nat, f_cc()),
            v.rtt == smap(old(self).slots@, old(self).n as nat, f_rtt()),
            v.space_bytes == Seq::new(3, |k: int| smap(old(self).slots@, old(self).n as nat, f_sb(k))),
            v.cc.contains_key(r.path),
            old(b).n() >= MAX_PATHS,
        ensures
            ({
                let w = pump_late(v, r, now);
                &&& smap(final(self).slots@, final(self).n as nat, f_cc()) == w.cc
                &&& smap(final(self).slots@, final(self).n as nat, f_rtt()) == w.rtt
                &&& forall|k: int|
                    0 <= k < 3 ==> #[trigger] smap(final(self).slots@, final(self).n as nat, f_sb(k)) == w.space_bytes[k]
            }),
            distinct(final(self).slots@, final(self).n as nat),
            forall|m: int|
                0 <= m < MAX_PATHS ==> {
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
            final(self).last_sent == old(self).last_sent,
            final(self).probes_owed == old(self).probes_owed,
            final(self).probe_first == old(self).probe_first,
            final(self).burst_sent == old(self).burst_sent,
            final(self).ack_only_last == old(self).ack_only_last,
            final(self).mark_next == old(self).mark_next,
            final(self).acked_at == old(self).acked_at,
            final(self).acked_sent == old(self).acked_sent,
            final(self).space_gen == old(self).space_gen,
            final(self).space_count == old(self).space_count,
            final(self).records_total == old(self).records_total,
            final(self).lost_n == old(self).lost_n,
            final(self).fifo == old(self).fifo,
            final(self).head == old(self).head,
            final(self).len == old(self).len,
            final(self).td0 == old(self).td0,
            final(self).td1 == old(self).td1,
            final(self).td2 == old(self).td2,
            old(b).n() - final(b).n() <= MAX_PATHS,
            final(b).asked() <= old(b).asked(),
    {
        let ghost os0 = self.slots@;
        let ghost n = self.n as nat;
        proof {
            lemma_smap_dom(os0, n, f_cc(), r.path);
        }
        let j = find_slot(&self.slots, self.n, rec.path, Tracked(b));
        proof {
            lemma_smap_get(os0, n, f_cc(), j as int);
        }
        let mut x = self.slots[j];
        // no bytes: they left the flight with the discard
        x.cc.on_lost(0, rec.time, rec.epoch, rec.path_datagram, now, Ghost(SpecRecord { size: 0, ..r }));
        self.slots[j] = x;
        proof {
            let w = pump_late(v, r, now);
            assert(self.slots@ == os0.update(j as int, x));
            lemma_smap_update(os0, n, f_cc(), j as int, x);
            lemma_smap_update(os0, n, f_rtt(), j as int, x);
            assert(smap(self.slots@, n, f_cc()) =~= w.cc);
            lemma_smap_get(os0, n, f_rtt(), j as int);
            assert(smap(os0, n, f_rtt()).insert(x.id, x.rtt@) =~= smap(os0, n, f_rtt()));
            assert forall|k: int| 0 <= k < 3 implies #[trigger] smap(self.slots@, n, f_sb(k)) == w.space_bytes[k] by {
                assert forall|m: int| 0 <= m < n implies (#[trigger] self.slots@[m]).id == os0[m].id && f_sb(k)(self.slots@[m])
                    == f_sb(k)(os0[m]) by {}
                lemma_smap_congr(self.slots@, os0, n, f_sb(k), f_sb(k));
                assert(v.space_bytes[k] == smap(os0, n, f_sb(k)));
            }
            assert(distinct(self.slots@, n)) by {
                assert forall|a: int, c: int| 0 <= a < c < n implies (#[trigger] self.slots@[a]).id != (
                #[trigger] self.slots@[c]).id by {
                    assert(self.slots@[a].id == os0[a].id && self.slots@[c].id == os0[c].id);
                }
            }
        }
    }

    /// D8, D11: record `r` of the front batch `bv` (of a live space) accounted on its path's slot and its space's
    /// counters: the slot maps become `pump_account`'s.
    pub(in crate::recovery::state) fn account(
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
            old(b).n() >= MAX_PATHS,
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
                0 <= m < MAX_PATHS ==> {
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
            final(self).last_sent == old(self).last_sent,
            final(self).probes_owed == old(self).probes_owed,
            final(self).probe_first == old(self).probe_first,
            final(self).burst_sent == old(self).burst_sent,
            final(self).ack_only_last == old(self).ack_only_last,
            final(self).mark_next == old(self).mark_next,
            final(self).acked_at == old(self).acked_at,
            final(self).acked_sent == old(self).acked_sent,
            final(self).space_gen == old(self).space_gen,
            final(self).lost_n == old(self).lost_n,
            final(self).fifo == old(self).fifo,
            final(self).head == old(self).head,
            final(self).len == old(self).len,
            final(self).td0 == old(self).td0,
            final(self).td1 == old(self).td1,
            final(self).td2 == old(self).td2,
            old(b).n() - final(b).n() <= MAX_PATHS,
            final(b).asked() <= old(b).asked(),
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
    /// What `fold_all` returned decides what the folds over the records judged before this take did.
    pub(in crate::recovery::state) proof fn lemma_prev_by(old: &Recovery, s1: Seq<PathSlot>, s2: Seq<PathSlot>, bv: SpecRecBatch, prev: Seq<u64>)
        requires
            old.wf_r(),
            old.len > 0,
            bv == bview(old.at(0)),
            s1.len() == MAX_PATHS,
            forall|m: int|
                0 <= m < MAX_PATHS ==> {
                    let x = #[trigger] s1[m];
                    let o = old.slots@[m];
                    &&& x.id == o.id
                    &&& x.run == o.run
                    &&& x.rtt == o.rtt
                    &&& x.cc@.epoch == o.cc@.epoch
                },
            forall|m: int| 0 <= m < MAX_PATHS ==> same_proj(#[trigger] s2[m], s1[m]),
            prev.len() == MAX_PATHS,
            bv.space < 2 ==> forall|m: int| 0 <= m < old.n ==> #[trigger] prev[m] == s1[m].run@.best,
            bv.space >= 2 ==> forall|m: int| 0 <= m < old.n ==> #[trigger] prev[m] == 0,
        ensures
            Self::prev_by(s2, old.n as nat, pc_before(bv), bv.floor, old.at(0).bases@, prev),
    {
        assert forall|m: int| 0 <= m < old.n implies (#[trigger] prev[m] > old.at(0).bases@[m]) == (pc_fold(
            pc_before(bv),
            s2[m].id,
            cc_key(s2[m].cc@.epoch),
            rtt_key(pc_since(s2[m].rtt@.first_sample_time, bv.floor)),
        ).best > old.at(0).bases@[m]) by {
            assert(same_proj(s2[m], s1[m]));
            assert(old.slots@[m].run@ == slot_fold(old.slots@[m], old.prefix(), old.front_floor()));
            if bv.space < 2 {
                assert(old.prefix() == pc_before(bv));
            }
        }
    }

    pub(in crate::recovery::state) proof fn lemma_after_fold(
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
            !live && !bv.lost ==> s1 == old.slots@,
            live || bv.lost ==> ({
                let w = pump_mid(old.v(), bv, r, now);
                &&& smap(s1, old.n as nat, f_cc()) == w.cc
                &&& smap(s1, old.n as nat, f_rtt()) == w.rtt
                &&& forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s1, old.n as nat, f_sb(k)) == w.space_bytes[k]
                &&& distinct(s1, old.n as nat)
            }),
            s1.len() == MAX_PATHS,
            forall|m: int|
                0 <= m < MAX_PATHS ==> {
                    let x = #[trigger] s1[m];
                    let o = old.slots@[m];
                    &&& x.id == o.id
                    &&& x.run == o.run
                    &&& x.rtt == o.rtt
                    &&& x.cc@.epoch == o.cc@.epoch
                },
            forall|m: int| 0 <= m < MAX_PATHS ==> same_proj(#[trigger] s2[m], s1[m]),
            forall|m: int|
                0 <= m < old.n ==> (#[trigger] s2[m]).run@ == run_step(
                    s1[m].run@,
                    r,
                    pc_eligible(r, s1[m].id, cc_key(s1[m].cc@.epoch), rtt_key(pc_since(s1[m].rtt@.first_sample_time, bv.floor))),
                ),
            s2.len() == MAX_PATHS,
        ensures
            ({
                let mid = pump_mid(old.v(), bv, r, now);
                &&& smap(s2, old.n as nat, f_cc()) == mid.cc
                &&& smap(s2, old.n as nat, f_rtt()) == mid.rtt
                &&& forall|k: int| 0 <= k < 3 ==> #[trigger] smap(s2, old.n as nat, f_sb(k)) == mid.space_bytes[k]
            }),
            distinct(s2, old.n as nat),
            forall|m: int| 0 <= m < old.n ==> (#[trigger] s2[m]).id == old.slots@[m].id,
            forall|m: int| 0 <= m < old.n ==> (#[trigger] s2[m]).run@ == slot_fold(s2[m], bv.records.take(bv.next + 1int), bv.floor),
    {
        let n = old.n as nat;
        lemma_maps_same(s2, s1, n);
        if !live && !bv.lost {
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
        assert forall|m: int| 0 <= m < n implies (#[trigger] s2[m]).run@ == slot_fold(s2[m], bv.records.take(bv.next + 1int), bv.floor) by {
            assert(same_proj(s2[m], s1[m]));
            lemma_fold_push(pre, r, s2[m].id, cc_key(s2[m].cc@.epoch), rtt_key(pc_since(s2[m].rtt@.first_sample_time, bv.floor)));
            assert(old.slots@[m].run@ == slot_fold(old.slots@[m], pre, bv.floor));
        }
    }

    /// The front batch one record on is still well formed.
    pub(in crate::recovery::state) proof fn lemma_fb2(fb: Batch, fb2: Batch, key: u64, rec: SentRecord)
        requires
            bwf(fb),
            fb2.tree is Some,
            seq(fb.tree) == seq![(key, rec)] + seq(fb2.tree),
            avl_wf(fb2.tree),
            fb2.space == fb.space,
            fb2.gen == fb.gen,
            fb2.lost == fb.lost,
            fb2.recs == fb.recs,
            fb2.floor == fb.floor,
            fb2.est == fb.est,
            fb2.mad == fb.mad,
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

/// The judgment of one take: the 1-RTT space is judged at its batch's last record only (`last`), over all of it, so nothing was
/// judged before it there.
#[verifier::spinoff_prover]
fn judge_take(
    slots: &mut [PathSlot; MAX_PATHS],
    n: usize,
    bases: &[u64; MAX_PATHS],
    prev: &mut [u64; MAX_PATHS],
    acked_sent: &[u64; 3],
    i: usize,
    lost: bool,
    last: bool,
    live: bool,
    floor: u64,
    Ghost(v): Ghost<SpecRecovery>,
    Ghost(bv): Ghost<SpecRecBatch>,
    Tracked(b): Tracked<&mut Budget>,
)
    requires
        n <= MAX_PATHS,
        i < 3,
        bv.space == i,
        bv.lost == lost,
        bv.floor == floor,
        pc_takes(bv) == (i < 2 || last),
        live == (bv.gen == v.space_gen[i as int]),
        v.acked_sent == acked_sent@,
        old(b).n() >= MAX_PATHS,
    ensures
        i < 2 ==> final(prev)@ == old(prev)@,
        i == 2 ==> forall|m: int| 0 <= m < MAX_PATHS ==> #[trigger] final(prev)@[m] == 0,
        !Recovery::judges(v, bv) ==> final(slots)@ == old(slots)@,
        Recovery::judges(v, bv) ==> Recovery::pc_slots(old(slots)@, final(slots)@, n as nat, bases@, final(prev)@),
        old(b).n() - final(b).n() <= MAX_PATHS,
        final(b).asked() <= old(b).asked(),
{
    if i == 2 {
        *prev = [0u64; MAX_PATHS];
    }
    if lost && (i < 2 || last) {
        judge(slots, n, bases, prev, acked_sent, i, live, floor, Ghost(v), Ghost(bv), Tracked(b));
    }
}

/// A take of a lost batch that judges (`pc_takes`): §7.6.2's response where it is due (`pc_due`): a discarded space's only while no packet
/// acknowledged in another space left after its floor.
fn judge(
    slots: &mut [PathSlot; MAX_PATHS],
    n: usize,
    bases: &[u64; MAX_PATHS],
    prev: &[u64; MAX_PATHS],
    acked_sent: &[u64; 3],
    i: usize,
    live: bool,
    floor: u64,
    Ghost(v): Ghost<SpecRecovery>,
    Ghost(bv): Ghost<SpecRecBatch>,
    Tracked(b): Tracked<&mut Budget>,
)
    requires
        n <= MAX_PATHS,
        i < 3,
        bv.space == i,
        bv.floor == floor,
        live == (bv.gen == v.space_gen[i as int]),
        v.acked_sent == acked_sent@,
        old(b).n() >= MAX_PATHS,
    ensures
        !pc_due(v, bv) ==> final(slots)@ == old(slots)@,
        pc_due(v, bv) ==> forall|m: int| 0 <= m < MAX_PATHS ==> {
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
    let (x, y) = if i == 0 {
        (acked_sent[1], acked_sent[2])
    } else if i == 1 {
        (acked_sent[0], acked_sent[2])
    } else {
        (acked_sent[0], acked_sent[1])
    };
    let since = if x > y {
        x
    } else {
        y
    };
    if live || since <= floor {
        pc_all(slots, n, bases, prev, Tracked(b));
    }
}

} // verus!
