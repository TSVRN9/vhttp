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
use crate::recovery::spaces::{lemma_full_has, rec_exact};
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

/// A free round on `rs`: the timer inputs kept, a store only emptied, its loss time kept while it holds a record, and
/// the burst gate live (the table is full, so an eviction leaves another record in flight).
pub open spec fn rs_freed(a: RecSpaces, b: RecSpaces) -> bool {
    &&& timer_same(a.view(), b.view())
    &&& b.view().burst_sent == a.view().burst_sent
    &&& burst_kept(a.view(), b.view())
    &&& acked_waiting(Some(b.view())) ==> acked_waiting(Some(a.view()))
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
        w.burst_sent == v.burst_sent,
        acked_waiting(Some(w)) ==> acked_waiting(Some(v)),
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

impl Connection {
    /// QC6CUT5-R4: a probe is owed while open and fewer than three records (a datagram's packets) can be taken.
    pub open(super) spec fn room_short(&self) -> bool {
        &&& self.lc.phase_spec() is Open
        &&& {
            let v = self.rs.view();
            &&& v.probes_owed[0] > 0 || v.probes_owed[1] > 0 || v.probes_owed[2] > 0
            &&& v.records_total + 3 > MAX_RECORDS
        }
    }

    /// What a free round leaves of the connection: `rs`, the pump's report's targets (`rec_kept`) and nothing else.
    pub open(super) spec fn freed_frame(o: Connection, c: Connection) -> bool {
        &&& Connection::pns_kept(c, o)
        &&& o.tx_open() ==> c.tx_open()
        &&& c.done_pumped(o)
        &&& c.written_same(o)
        &&& c == (Connection {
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
            old(self).rs.view().records_total > 1,
            !rec_has_backlog(old(self).rs.view()),
            old(bud).n() >= c_evict(),
        ensures
            final(self).wf(),
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            rs_freed(old(self).rs, final(self).rs),
            final(self).rs.view().records_total == old(self).rs.view().records_total,
            rec_has_backlog(final(self).rs.view()),
            forall|k: PacketKind| #[trigger] final(self).rs.pieces(k) == old(self).rs.pieces(k),
            Connection::pns_kept(*final(self), *old(self)),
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
        rs_evict(&mut self.rs, Tracked(bud));
        proof {
            super::sizes::lemma_sizes_ok_sub(c0.out_log@, c0.rs, self.rs);
            Connection::lemma_rs_conn(c0, *self);
        }
    }

    /// One free round: the oldest record evicted when the pump has no work, then a pump step, which frees one record
    /// (QC6CUT6-R1).
    #[verifier::spinoff_prover]
    pub(super) fn free_one_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).rs.view().records_total > 1,
            old(bud).n() >= c_free_one(),
        ensures
            final(self).wf(),
            final(self).settled(),
            Connection::freed_frame(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            rs_freed(old(self).rs, final(self).rs),
            final(self).rs.view().records_total + 1 == old(self).rs.view().records_total,
            old(bud).n() - final(bud).n() <= c_free_one(),
    {
        proof {
            reveal(parts::wf_pn);
        }
        let ghost c0 = *self;
        let backlog = self.rs.has_backlog_core();
        if !backlog {
            self.evict_rec_b(Tracked(bud));
        }
        let ghost c1 = *self;
        proof {
            assert(c1.settled());
            Connection::lemma_rx_measure_le(c0, c1);
        }
        self.pump_rec_b(Tracked(bud));
        proof {
            lemma_freed_trans(c0.rs, c1.rs, self.rs);
            Connection::lemma_quiet_trans(c0, c1, *self);
        }
    }

    /// A free round if `room_short`, else nothing.
    #[verifier::spinoff_prover]
    pub(super) fn free_step_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_free_one(),
        ensures
            final(self).wf(),
            final(self).settled(),
            Connection::freed_frame(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            rs_freed(old(self).rs, final(self).rs),
            old(self).room_short() ==> final(self).rs.view().records_total + 1 == old(self).rs.view().records_total,
            !old(self).room_short() ==> *final(self) == *old(self),
            old(bud).n() - final(bud).n() <= c_free_one(),
    {
        proof {
            reveal(parts::wf_pn);
        }
        let short = match self.lc.phase() {
            Phase::Open => {
                let (owed, few) = self.rs.room_state_core();
                owed && few
            },
            _ => false,
        };
        if short {
            self.free_one_b(Tracked(bud));
        } else {
            proof {
                lemma_freed_refl(self.rs);
            }
        }
    }

    /// QC6CUT5-R4: up to three free rounds, after which a probe owed has a record slot for each packet of the datagram.
    #[verifier::spinoff_prover]
    pub(super) fn free_room_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_free(),
        ensures
            final(self).wf(),
            final(self).settled(),
            Connection::freed_frame(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            rs_freed(old(self).rs, final(self).rs),
            !final(self).room_short(),
            old(bud).n() - final(bud).n() <= c_free(),
    {
        proof {
            reveal(parts::wf_pn);
        }
        let ghost c0 = *self;
        self.free_step_b(Tracked(bud));
        let ghost c1 = *self;
        self.free_step_b(Tracked(bud));
        let ghost c2 = *self;
        self.free_step_b(Tracked(bud));
        proof {
            lemma_freed_trans(c0.rs, c1.rs, c2.rs);
            lemma_freed_trans(c0.rs, c2.rs, self.rs);
            Connection::lemma_quiet_trans(c0, c1, c2);
            Connection::lemma_quiet_trans(c0, c2, *self);
            c0.rs.lemma_wf();
            if self.room_short() {
                assert(c2.room_short());
                assert(c1.room_short());
                assert(c0.room_short());
            }
        }
    }

    /// No timer of a free round's result is due earlier: `rs_term` runs only for a space whose store still holds a
    /// record, and every input of its deadline is kept (`rs_freed`); nothing else a timer reads moved.
    pub(super) proof fn lemma_freed_timers(o: Connection, c: Connection)
        requires
            o.wf(),
            c.wf(),
            Connection::freed_frame(o, c),
            rs_freed(o.rs, c.rs),
        ensures
            forall|t: u64| #[trigger] o.timers_later(t) ==> c.timers_later(t),
            c.pto_spec() == o.pto_spec(),
    {
        reveal(parts::wf_pn);
        reveal(parts::wf_parts);
        assert(o.wf_pn());
        assert(c.wf_pn());
        assert(o.wf_parts());
        let (a, b) = (o.rs, c.rs);
        a.lemma_wf();
        b.lemma_wf();
        o.paths.lemma_wf();
        let q = o.paths.active_spec();
        assert(o.paths.ids().contains(q));
        assert(a.view().rtt.contains_key(q));
        // QC6CUT6-R6: every path's RTT estimate and the backoff kept, so the PTO.
        assert forall|p: PathId| #[trigger] o.paths.ids().contains(p) implies b.view().rtt[p].smoothed == a.view().rtt[p].smoothed
            && b.view().rtt[p].var == a.view().rtt[p].var by {
            assert(a.view().cc.contains_key(p));
            assert(a.view().rtt.contains_key(p));
        }
        lemma_pto_max_same(a.view(), b.view(), o.paths.ids(), o.peer_mad_spec());
        assert(c.pto_spec() == o.pto_spec());
        assert forall|k: PacketKind| #[trigger] c.rs_term(k) is None || c.rs_term(k) == o.rs_term(k) by {
            if c.rec_due(k) {
                assert(store_link(b.view(), k, recs_view(b.store(k).ents())));
                assert(store_link(a.view(), k, recs_view(a.store(k).ents())));
                assert(recs_view(b.store(k).ents()).len() == b.store(k).ents().len());
                assert(recs_view(a.store(k).ents()).len() == a.store(k).ents().len());
                assert(b.store(k).ents().len() > 0);
                assert(o.rec_due(k));
                assert(c.rec_deadline(k) == o.rec_deadline(k));
            }
        }
        assert forall|t: u64| #[trigger] o.timers_later(t) implies c.timers_later(t) by {
            if c.lc.phase_spec() is Open {
                assert forall|k: PacketKind| later(#[trigger] c.rs_term(k), t) by {
                    assert(later(o.rs_term(k), t));
                }
            }
        }
    }

    /// `poll_transmit`'s postcondition, from the state after its free rounds back to its argument: a free round moves
    /// nothing the transmit relation reads but `rs`, the streams (quietly) and the pump's report targets.
    pub(super) proof fn lemma_freed_tx(o: Connection, m: Connection, n: Connection, now: u64, r: Option<OutDatagram>)
        requires
            o.wf(),
            m.wf(),
            Connection::freed_frame(o, m),
            Connection::streams_quiet(o, m),
            rs_freed(o.rs, m.rs),
            Connection::poll_transmit_ensures(m, n, now, r),
            Connection::streams_tx(m, n),
            n.half_opened(o),
        ensures
            Connection::poll_transmit_ensures(o, n, now, r),
            Connection::streams_tx(o, n),
    {
        Connection::lemma_rec_pump_frame(o, m);
        Connection::lemma_crypto_kept_trans(o, m, n);
        Connection::lemma_freed_timers(o, m);
        Connection::lemma_pns_sent(m, o);
        lemma_rec_left_same(o.rs.view(), m.rs.view());
        assert(m.poll_left() == o.poll_left());
        assert forall|k: PacketKind| #[trigger] m.sent(k) == o.sent(k) && m.live(k) == o.live(k) by {}
        if let Some(d) = r {
            assert(m.tx_open() ==> n.tx_open());
            assert forall|i: int| 0 <= i < d@.packets.len() implies o.tx_live((#[trigger] d@.packets[i]).kind) || (
            d@.packets[i].kind is OneRtt && n.tx_open()) by {
                assert(m.live(d@.packets[i].kind) == o.live(d@.packets[i].kind));
            }
            assert(transmit_ok(o, n, d@));
            assert(n.responses_echoed(o, d@));
            assert(o.challenges_recorded(d@));
            assert(o.phase_spec() is Closing ==> only_close(d@) && n.close_sent(o, out_datagram_len(d@)));
            assert(o.mtu_failed_at(d@.path) ==> mtu_failed_frames(d@));
            assert(path_expanded(d@, o.budget_at(d@.path)));
        }
        assert(o.phase_spec() is Draining || o.phase_spec() is Closed ==> r is None);
        if o.phase_spec() is Open {
            assert forall|k: PacketKind| #[trigger] o.live(k) && o.sent(k).next_pn_spec() == pn_cap(k) implies r is None
                && n.phase_spec() is Closed by {
                assert(m.live(k) == o.live(k));
                assert(m.sent(k) == o.sent(k));
            }
        }
        assert(now < u64::MAX && o.timers_later(now) ==> n.timers_later(now));
        assert(n.crypto_kept(o));
        assert(drained_kept(n, o));
        reveal(parts::wf_streams);
        assert(o.wf_streams());
        if let Some(s0) = o.streams {
            let s1 = m.streams->0;
            if s1 == s0 {
                lemma_peer_step_refl(s0, Seq::<SpecStreamEvent>::empty());
            } else {
                lemma_peer_quiet(s0, s1);
            }
        }
        assert(Connection::streams_tx(o, m));
        Connection::lemma_stx_trans(o, m, n);
    }
}

/// With no backlog and no teardown, every record counted is a space's in flight.
proof fn lemma_no_backlog(v: SpecRecovery)
    requires
        rec_exact(v),
        !rec_has_backlog(v),
    ensures
        v.records_total == v.space_count[0] + v.space_count[1] + v.space_count[2],
        forall|k: PacketKind| #[trigger] bl_count(v, k) == 0,
{
    assert(v.backlog =~= Seq::<crate::api_spec::conn_api::SpecRecBatch>::empty());
    assert(stale_left(v) == 0);
}

/// `evict_rec_b`'s work on `rs` alone (split for the rlimit).
#[verifier::spinoff_prover]
fn rs_evict(rs: &mut RecSpaces, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(rs).wf(),
        timers::lt_ok(*old(rs)),
        old(rs).view().records_total > 1,
        !rec_has_backlog(old(rs).view()),
        old(bud).n() >= c_evict(),
    ensures
        final(rs).wf(),
        crate::recovery::spaces::epochs_kept(old(rs).view(), final(rs).view()),
        timers::lt_ok(*final(rs)),
        rs_freed(*old(rs), *final(rs)),
        final(rs).view().records_total == old(rs).view().records_total,
        rec_has_backlog(final(rs).view()),
        forall|k: PacketKind| #[trigger] final(rs).pieces(k) == old(rs).pieces(k),
        forall|k: PacketKind| #[trigger] final(rs).store(k).next_pn_spec() == old(rs).store(k).next_pn_spec(),
        super::sizes::rs_sub(*old(rs), *final(rs)),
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
    // A 1-RTT record first: before the handshake completes it is the one no timer covers (`rec_timed`), so the burst gate
    // keeps the records it waits for. After, the other two spaces are empty.
    let k = if !rs.store_empty_core(o) {
        o
    } else if !rs.store_empty_core(i) {
        i
    } else {
        h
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
            // One record of the table's leaves its store, so some store still holds one.
            lemma_no_backlog(r0.view());
            assert(r0.store(i).ents().len() + r0.store(h).ents().len() + r0.store(o).ents().len() == r0.view().records_total);
            assert(r2.store(i) == r1.store(i) && r2.store(h) == r1.store(h) && r2.store(o) == r1.store(o));
            assert(r2.store(i).ents().len() > 0 || r2.store(h).ents().len() > 0 || r2.store(o).ents().len() > 0);
            r2.lemma_flight_store(i);
            r2.lemma_flight_store(h);
            r2.lemma_flight_store(o);
            assert(burst_kept(r0.view(), r2.view())) by {
                reveal(burst_ok);
                r0.lemma_flight_store(i);
                r0.lemma_flight_store(h);
                r0.lemma_flight_store(o);
                assert forall|full: bool| #[trigger] burst_ok(r0.view(), full) implies burst_ok(r2.view(), full) by {
                    if burst_spent(r2.view()) {
                        let x = choose|x: PacketKind| #[trigger] rec_timed(r0.view(), x, full);
                        assert(rec_timed(r2.view(), i, full) || rec_timed(r2.view(), h, full) || rec_timed(r2.view(), o, full));
                    }
                }
            }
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
        super::sizes::lemma_sub_skip(r0.store(k).ents(), 1);
        super::sizes::lemma_rs_sub_step(r0, r2, k);
    }
}

} // verus!
