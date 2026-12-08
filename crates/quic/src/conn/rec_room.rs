//! QC6CUT5-R4 (QC6CUT6-R1..R3): a probe is always recordable. `poll_transmit` first frees record slots while a probe is
//! owed and fewer than a datagram's three packets fit in the table (`room_short`): a pump step frees one when the
//! backlog has work, else the oldest record of a store is evicted to it as lost (ngtcp2's `reclaim_on_pto` and its
//! bounded table, `remove_excessive_lost_pkt`). Each round is a constant number of tree operations and one pump step,
//! and there are at most three, so the call's cost stays a constant (rule 7). No timer moves earlier: a round only
//! empties stores, and keeps every other input of `rs_term` (`rs_freed`).
use super::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]
use crate::rec_link::store_link;
#[cfg(verus_keep_ghost)]
use crate::recovery::spaces::lemma_full_has;
#[cfg(verus_keep_ghost)]
use crate::sent_store::recs_view;

verus! {

/// What `rs_term`'s deadline reads of the recovery besides the loss times: the last sends, the owed probes, the PTO
/// backoff and every path's smoothed RTT and variance.
pub open spec fn timer_same(v: SpecRecovery, w: SpecRecovery) -> bool {
    &&& w.last_sent == v.last_sent
    &&& w.probes_owed == v.probes_owed
    &&& w.pto_count == v.pto_count
    &&& forall|q: PathId| #[trigger] v.rtt.contains_key(q) ==> w.rtt.contains_key(q) && w.rtt[q].smoothed
        == v.rtt[q].smoothed && w.rtt[q].var == v.rtt[q].var
}

/// A free round on `rs`: the timer inputs kept, and a store only emptied, its loss time kept while it holds a record.
pub open spec fn rs_freed(a: RecSpaces, b: RecSpaces) -> bool {
    &&& timer_same(a.view(), b.view())
    &&& forall|k: PacketKind| #[trigger] b.store(k).ents().len() > 0 ==> a.store(k).ents().len() > 0
        && b.view().loss_time[sp(k)] == a.view().loss_time[sp(k)]
}

/// One pump step on `rs`: a free round with its stores as they were, one record freed when the pump had work.
pub open spec fn pump_round(a: RecSpaces, b: RecSpaces) -> bool {
    &&& rs_freed(a, b)
    &&& forall|k: PacketKind| #[trigger] b.store(k) == a.store(k)
    &&& rec_has_backlog(a.view()) ==> b.view().records_total + 1 == a.view().records_total
    &&& !rec_has_backlog(a.view()) ==> b.view() == a.view()
}

pub proof fn lemma_freed_trans(a: RecSpaces, b: RecSpaces, c: RecSpaces)
    requires
        rs_freed(a, b),
        rs_freed(b, c),
    ensures
        rs_freed(a, c),
{
    assert forall|k: PacketKind| #[trigger] c.store(k).ents().len() > 0 implies a.store(k).ents().len() > 0
        && c.view().loss_time[sp(k)] == a.view().loss_time[sp(k)] by {
        assert(b.store(k).ents().len() > 0);
    }
}

pub proof fn lemma_freed_refl(a: RecSpaces)
    ensures
        rs_freed(a, a),
{
}

/// A pump step keeps the timer inputs (persistent congestion resets a path's minimum RTT only, §7.6.2).
pub proof fn lemma_pump_timer(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_step_pump(v, w, mad, now),
    ensures
        timer_same(v, w),
{
    if v.teardown == 0 && v.backlog.len() > 0 {
        let b = v.backlog[0];
        let r = b.records[b.next as int];
        let live = b.gen == v.space_gen[b.space as int];
        let mid = if live {
            pump_account(v, b, r, now)
        } else {
            pump_skip(v)
        };
        if b.next + 1 >= b.records.len() && live && b.lost {
            let done = SpecRecovery { backlog: v.backlog.skip(1), ..mid };
            assert(w == pc_apply(done, b.records, mad));
            assert forall|q: PathId| #[trigger] v.rtt.contains_key(q) implies w.rtt.contains_key(q) && w.rtt[q].smoothed
                == v.rtt[q].smoothed && w.rtt[q].var == v.rtt[q].var by {
                assert(done.rtt == v.rtt);
            }
        }
    }
}

/// `poll_transmit`'s eviction round: one record of a store, the oldest, evicted as lost.
pub open spec fn c_evict() -> nat {
    crate::sent_store::c_st_pop() + crate::api::cost::x_rec(0) + crate::sent_store::c_st_first()
        + crate::api::cost::x_rec(0)
}

/// One free round: an eviction when the pump has no work, then a pump step.
pub open spec fn c_free_one() -> nat {
    c_evict() + c_pump_rec()
}

/// `poll_transmit`'s free rounds: three at most.
pub open spec fn c_free() -> nat {
    3 * c_free_one()
}

impl Connection {
    /// QC6CUT5-R4: a probe is owed while open and fewer than three records (a datagram's packets) can be taken.
    pub open(super) spec fn room_short(&self) -> bool {
        &&& self.lc.phase_spec() is Open
        &&& self.rs matches Some(r) && {
            let v = r.view();
            &&& v.probes_owed[0] > 0 || v.probes_owed[1] > 0 || v.probes_owed[2] > 0
            &&& v.records_total + 3 > MAX_RECORDS
        }
    }

    /// What a free round leaves of the connection: `rs`, the pump's report's targets (`rec_kept`) and nothing else.
    pub open(super) spec fn freed_frame(o: Connection, c: Connection) -> bool {
        c == (Connection {
            streams: c.streams,
            ctx_i: c.ctx_i,
            ctx_h: c.ctx_h,
            hs_done: c.hs_done,
            peer_cids: c.peer_cids,
            local_cids: c.local_cids,
            rs: c.rs,
            ..o
        })
    }

    /// The oldest record of a non-empty store evicted to the backlog as lost (QC6CUT6-R2), its space's loss time
    /// cleared if the store emptied (`lt_ok`). The table is full and the pump has no work, so by the exact count
    /// (QC6CUT6-R1) some store holds a record.
    #[verifier::spinoff_prover]
    pub(super) fn evict_rec_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).budgeted(),
            old(self).rs->0.view().records_total > 0,
            !rec_has_backlog(old(self).rs->0.view()),
            old(bud).n() >= c_evict(),
        ensures
            final(self).wf(),
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            final(self).budgeted(),
            rs_freed(old(self).rs->0, final(self).rs->0),
            final(self).rs->0.view().records_total == old(self).rs->0.view().records_total,
            rec_has_backlog(final(self).rs->0.view()),
            forall|k: PacketKind| #[trigger] final(self).rs->0.pieces(k) == old(self).rs->0.pieces(k),
            old(bud).n() - final(bud).n() <= c_evict(),
    {
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
        }
        let ghost c0 = *self;
        proof {
            assert(c0.wf_pn());
            assert(c0.wf_parts());
        }
        let mut tmp: Option<RecSpaces> = None;
        core::mem::swap(&mut self.rs, &mut tmp);
        let mut rs = match tmp {
            Some(x) => x,
            None => {
                proof {
                    assert(false);
                }
                return;
            },
        };
        rs_evict(&mut rs, Tracked(bud));
        self.rs = Some(rs);
        proof {
            assert forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == self.rs->0.store(j).largest_acked_spec()
                && self.sent(j).wf() by {
                assert(self.rs->0.store(j).largest_acked_spec() == c0.rs->0.store(j).largest_acked_spec());
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
            Connection::lemma_rs_conn(c0, *self);
        }
    }
}

/// `evict_rec_b`'s work on `rs` alone (split for the rlimit).
#[verifier::spinoff_prover]
fn rs_evict(rs: &mut RecSpaces, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(rs).wf(),
        timers::lt_ok(*old(rs)),
        old(rs).view().records_total > 0,
        !rec_has_backlog(old(rs).view()),
        old(bud).n() >= c_evict(),
    ensures
        final(rs).wf(),
        timers::lt_ok(*final(rs)),
        rs_freed(*old(rs), *final(rs)),
        final(rs).view().records_total == old(rs).view().records_total,
        rec_has_backlog(final(rs).view()),
        forall|k: PacketKind| #[trigger] final(rs).pieces(k) == old(rs).pieces(k),
        forall|k: PacketKind| #[trigger] final(rs).store(k).next_pn_spec() == old(rs).store(k).next_pn_spec(),
        forall|k: PacketKind| #[trigger] final(rs).store(k).largest_acked_spec() == old(rs).store(k).largest_acked_spec(),
        final(rs).view().space_gen == old(rs).view().space_gen,
        final(rs).view().cc.dom() == old(rs).view().cc.dom(),
        old(bud).n() - final(bud).n() <= c_evict(),
{
    let ghost r0 = *rs;
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    proof {
        rs.lemma_wf();
        assert(store_link(r0.view(), i, recs_view(r0.store(i).ents())));
        assert(store_link(r0.view(), h, recs_view(r0.store(h).ents())));
        assert(store_link(r0.view(), o, recs_view(r0.store(o).ents())));
        lemma_full_has(r0.view(), recs_view(r0.store(i).ents()), recs_view(r0.store(h).ents()), recs_view(r0.store(o).ents()));
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
    }
    let k = if !rs.store_empty_core(i) {
        i
    } else if !rs.store_empty_core(h) {
        h
    } else {
        o
    };
    rs.evict_b(k, Tracked(bud));
    let ghost r1 = *rs;
    if rs.store_empty_core(k) {
        rs.loss_time_b(k, 0, Tracked(bud));
    }
    proof {
        let r2 = *rs;
        assert forall|k2: PacketKind| #[trigger] r2.store(k2) == r1.store(k2) by {}
        assert forall|k2: PacketKind| sp(k2) != sp(k) implies #[trigger] r2.store(k2) == r0.store(k2) by {
            assert(r1.store(k2) == r0.store(k2));
        }
        assert(rs_freed(r0, r2)) by {
            assert forall|k2: PacketKind| #[trigger] r2.store(k2).ents().len() > 0 implies r0.store(k2).ents().len() > 0
                && r2.view().loss_time[sp(k2)] == r0.view().loss_time[sp(k2)] by {
                if sp(k2) != sp(k) {
                    assert(r2.store(k2) == r0.store(k2));
                }
            }
        }
        assert(timers::lt_ok(r2)) by {
            assert forall|k2: PacketKind| #[trigger] r2.store(k2).ents().len() == 0 implies r2.view().loss_time[sp(k2)] is None by {
                if sp(k2) != sp(k) {
                    assert(r2.store(k2) == r0.store(k2));
                    assert(r0.store(k2).ents().len() == 0);
                }
            }
        }
        assert forall|k2: PacketKind| #[trigger] r2.store(k2).next_pn_spec() == r0.store(k2).next_pn_spec()
            && r2.store(k2).largest_acked_spec() == r0.store(k2).largest_acked_spec() by {
            if sp(k2) != sp(k) {
                assert(r2.store(k2) == r0.store(k2));
            }
        }
    }
}

} // verus!
