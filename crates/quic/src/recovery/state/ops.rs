//! `Recovery`'s operations on the slots and the per-space scalars: ACK and sample, PTO and probes, the burst, sends.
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
    pub fn on_ack_newly(&mut self, k: PacketKind, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf_r(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_newly(old(self).v(), final(self).v(), k, now),
            old(b).n() - final(b).n() <= x_rec(0),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        self.pto_count = 0;
        let i = Self::idx(k);
        if now > self.acked_at[i] {
            self.acked_at[i] = now;
        }
        proof {
            assert(self.v().acked_at =~= old(self).v().acked_at.update(sp(k), max64(old(self).v().acked_at[sp(k)], now)));
            Self::lemma_v_frame(old(self), self);
            Self::lemma_parts_frame(old(self), self);
            lemma_pres_small(old(self).v(), self.v(), k, now, None, false, seq![false, false, false]);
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
            final(b).asked() <= old(b).asked(),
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
            final(b).asked() <= old(b).asked(),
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
            final(b).asked() <= old(b).asked(),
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
            final(b).asked() <= old(b).asked(),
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
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        if self.pto_count < MAX_PTO_SHIFT {
            self.pto_count = self.pto_count + 1;
        }
        let i = Self::idx(k);
        if (i == 0 || others[0]) && self.space_gen[0] == 0 {
            self.probes_owed[0] = 1;
        }
        if (i == 1 || others[1]) && self.space_gen[1] == 0 {
            self.probes_owed[1] = 1;
        }
        if (i == 2 || others[2]) && self.space_gen[2] == 0 {
            self.probes_owed[2] = 1;
        }
        if self.space_gen[i] == 0 {
            self.probe_first = Some(k);
        }
        proof {
            Self::lemma_v_frame(old(self), self);
            Self::lemma_parts_frame(old(self), self);
            let o = old(self).v();
            assert(self.v().probes_owed =~= Seq::new(
                3,
                |j: int|
                    if (j == sp(k) || others@[j]) && o.space_gen[j] == 0 {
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
            final(b).asked() <= old(b).asked(),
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
            Self::lemma_lags_kept(old(self), self);
            Self::lemma_parts_slot(old(self), self, i as int, x);
        }
    }

    /// `sb` from slot `i`'s bytes.
    pub(in crate::recovery::state) proof fn lemma_sb_slot(&self, i: int, k: int)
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
            final(b).asked() <= old(b).asked(),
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
        x.lag = x.rtt.base(0, PacketKind::Initial);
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
            lemma_fold_none(pre, x.id, cc_key(x.cc@.epoch), rtt_key(pc_since(x.rtt@.first_sample_time, old(self).front_floor())));
            Self::lemma_lags_anew(old(self), self, i as int);
            Self::lemma_parts_slot(old(self), self, i as int, x);
        }
    }

    /// The ring once its last batch was rewritten with a change to carry.
    proof fn lemma_tail_noted(old: &Recovery, new: &Recovery)
        requires
            old.parts_ok(),
            new.head == old.head,
            new.len == old.len,
            new.fifo@.len() == FIFO_CAP,
            old.len == 0 ==> new.fifo@ == old.fifo@,
            old.len > 0 ==> ({
                let p = (old.head + old.len - 1) % (FIFO_CAP as int);
                let (b, c) = (old.fifo@[p], new.fifo@[p]);
                &&& new.fifo@ == old.fifo@.update(p, c)
                &&& c == (Batch { upd: c.upd, upd_lag: c.upd_lag, upd_epoch: c.upd_epoch, ..b })
            }),
        ensures
            forall|j: int| 0 <= j < old.len - 1 ==> #[trigger] new.at(j) == old.at(j),
            forall|j: int| 0 <= j < old.len ==> Self::same_but_upd(old.at(j), #[trigger] new.at(j)),
            forall|j: int|
                0 <= j < FIFO_CAP && (j - old.head + FIFO_CAP) % (FIFO_CAP as int) >= old.len ==> #[trigger] new.fifo@[j] == old.fifo@[j],
    {
        let h = old.head as int;
        if old.len > 0 {
            Self::lemma_ring_ix(h, old.len - 1);
            assert forall|j: int| 0 <= j < old.len - 1 implies #[trigger] new.at(j) == old.at(j) by {
                Self::lemma_ring_ix(h, j);
            }
            assert forall|j: int| 0 <= j < FIFO_CAP && (j - old.head + FIFO_CAP) % (FIFO_CAP as int) >= old.len implies #[trigger] new.fifo@[j]
                == old.fifo@[j] by {
                Self::lemma_ring_ix(0, if j - h + FIFO_CAP < FIFO_CAP { j - h + FIFO_CAP } else { j - h });
            }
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
            !old(self).v().sampled,
            !old(self).v().rtt[q].has_sample ==> sent_by(old(self).v().backlog, q, now),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_sample(old(self).v(), final(self).v(), k, q, latest, ack_delay, mad, now),
            old(b).n() - final(b).n() <= x_rec(0),
            final(b).asked() <= old(b).asked(),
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
        // The batches that wait were judged by the estimate as it was (RFC 9002 B.8): the last one carries the change.
        let lag = x.rtt.base(0, PacketKind::Initial);
        if self.len == 0 {
            x.lag = lag;
        } else {
            let p = (self.head + self.len - 1) % FIFO_CAP;
            let mut t = self.fifo.replace(p, Self::blank());
            t.upd = i as u8;
            t.upd_lag = lag;
            t.upd_epoch = x.cc.epoch();
            self.fifo.set(p, t);
        }
        self.slots[i] = x;
        proof {
            self.sampled@ = true;
            let o = old(self).v();
            if old(self).len > 0 {
                let p = (old(self).head + old(self).len - 1) % (FIFO_CAP as int);
                assert(self.fifo@ =~= old(self).fifo@.update(p, self.fifo@[p]));
            }
            Self::lemma_tail_noted(old(self), self);
            Self::lemma_lags_sample(old(self), self, i as int);
            Self::lemma_set_slot(old(self), self, i as int, x);
            assert(self.v().space_bytes =~= o.space_bytes) by {
                assert(x.touched@ =~= old(self).slots@[i as int].touched@);
                assert(x.bytes@ =~= old(self).slots@[i as int].bytes@);
            }
            assert(self.backlog_v() =~= old(self).backlog_v()) by {
                assert forall|j: int| 0 <= j < self.len implies bview(#[trigger] self.at(j)) == bview(old(self).at(j)) by {
                    assert(Self::same_but_upd(old(self).at(j), self.at(j)));
                }
            }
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
                    rtt_key(pc_since(x.rtt@.first_sample_time, old(self).front_floor())),
                ) by {
                    assert(old(self).len > 0);
                    assert(o.backlog[0] == bview(old(self).at(0)));
                    assert(pre[j] == o.backlog[0].records[j]);
                }
                lemma_fold_none(pre, x.id, cc_key(x.cc@.epoch), rtt_key(pc_since(x.rtt@.first_sample_time, old(self).front_floor())));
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
            final(b).asked() <= old(b).asked(),
    {
        proof {
            lemma_rec_cost_values();
        }
        tick(Tracked(b), 1);
        self.add_path_core(q);
    }

    /// `add_path`'s work, on no budget: its caller charges it (`add_path`), or is the shared admit step of the pre-cutover
    /// chain, which charges nothing (QC-6a2, ruling QC6A2-R2).
    pub fn add_path_core(&mut self, q: PathId)
        requires
            old(self).wf_r(),
            !old(self).v().cc.contains_key(q),
            old(self).v().cc.dom().len() < MAX_PATHS,
        ensures
            final(self).wf_r(),
            rec_step_add_path(old(self).v(), final(self).v(), q),
    {
        proof {
            lemma_smap_total(self.slots@, self.n as nat, f_cc(), q);
        }
        let rtt = PathRtt::new();
        let lag = rtt.base(0, PacketKind::Initial);
        let x = PathSlot {
            id: q,
            rtt,
            cc: PathCc::new(0),
            run: PcRun::new(),
            bytes: [0, 0, 0],
            touched: [false, false, false],
            lag,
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
            Self::lemma_lags_anew(old(self), self, n as int);
            assert forall|j: int| 1 <= j < self.len implies (#[trigger] self.at(j)).next@ == 0 by {
                assert(self.at(j) == old(self).at(j));
            }
            assert forall|j: int| 0 <= j < self.n implies (#[trigger] self.slots@[j]).run@ == slot_fold(
                self.slots@[j],
                self.prefix(),
                self.front_floor(),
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
            in_flight ==> old(self).v().space_gen[sp(k)] == 0,
            in_flight && !probe ==> size <= cc_room_spec(old(self).v(), q),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf_r(),
            rec_step_sent(old(self).v(), final(self).v(), k, pn, time, q, size, in_flight, probe),
            old(b).n() - final(b).n() <= x_rec(0),
            final(b).asked() <= old(b).asked(),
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
        self.last_sent[i] = time;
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
            assert(v.last_sent =~= o.last_sent.update(i as int, time));
            if probe {
                assert(v.probes_owed =~= o.probes_owed.update(i as int, 0));
            } else {
                assert(v.probes_owed =~= o.probes_owed);
            }
            assert(self.backlog_v() =~= old(self).backlog_v());
            assert(rec_step_sent(o, v, k, pn, time, q, size, in_flight, probe));
            lemma_pres_sent(o, v, k, pn, time, q, size, in_flight, probe);
            Self::lemma_lags_kept(old(self), self);
            Self::lemma_parts_slot(old(self), self, j as int, x);
        }
    }

}

} // verus!
