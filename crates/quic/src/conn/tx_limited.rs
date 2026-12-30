//! RFC 9002 §7.8: a `poll_transmit` that sends nothing marks whether the active path's congestion window is underutilized,
//! so an ACK grows the window only when the server filled it (`cc_on_acked` reads the mark); every other path, which is
//! sent no data, is marked underutilized (docs/rca/2026-12-29-a-left-path-grew.md). The marks are the last thing the
//! poll does: they write one flag per path of `rs`, which nothing the poll's postcondition states reads.
use super::*;
#[cfg(verus_keep_ghost)]
use super::rec_room::{rs_freed, timer_same};
#[cfg(verus_keep_ghost)]
use crate::api::recovery::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_paths::others_limited;
#[cfg(verus_keep_ghost)]
use crate::api_spec::evict::{path_slot, lemma_slots};

verus! {

broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

impl Connection {
    /// The active path's mark, in an open connection.
    pub(super) fn mark_limited_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= 2 * crate::api::cost::x_rec(0),
        ensures
            final(bud).asked() <= old(bud).asked(),
            Connection::marked(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).phase_spec() is Open ==> rec_limited(final(self).rs.view(), path_slot(final(self).paths.active_spec())),
            final(self).phase_spec() is Open ==> others_limited(final(self).rs.view(), path_slot(final(self).paths.active_spec())),
            final(self).rs.view().backlog == old(self).rs.view().backlog,
            final(self).rs.view().teardown == old(self).rs.view().teardown,
            old(bud).n() - final(bud).n() <= 2 * crate::api::cost::x_rec(0),
    {
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
        let ghost c0 = *self;
        proof { crate::api::cost::lemma_rec_cost_values(); }
        match self.lc.phase() {
            Phase::Open => {},
            _ => {
                proof { crate::api_spec::ld_run::lemma_marked_refl(self.rs.ld()); }
                return;
            },
        }
        let q = self.paths.active();
        proof {
            self.paths.lemma_wf();
            assert(self.paths.ids().contains(q));
            lemma_slots(self.paths.ids());
            assert(self.rs.view().cc.contains_key(path_slot(q)));
        }
        self.rs.lapse_b(slot_of(q), Tracked(bud));
        let ghost c1 = *self;
        proof {
            self.rs.lemma_did_facts(c0.rs, crate::api_spec::ld_run::LdAct::Lapse { on: path_slot(q) });
            self.rs.lemma_did_one(c0.rs, crate::api_spec::ld_run::LdAct::Lapse { on: path_slot(q) });
            assert(self.rs.view().cc.dom() =~= c0.rs.view().cc.dom());
        }
        self.rs.mark_limited_b(slot_of(q), Tracked(bud));
        proof {
            self.rs.lemma_did_facts(c1.rs, crate::api_spec::ld_run::LdAct::Limited { q: path_slot(q) });
            crate::api_spec::ld_run::lemma_marked_lapsed(c0.rs.ld(), c1.rs.ld(), self.rs.ld(), path_slot(q), c1.rs.ld().steps.last().to);
            assert(self.rs.view() == (SpecRecovery { cc: self.rs.view().cc, ..c0.rs.view() }));
            assert forall|k: PacketKind| #[trigger] self.rs.store(k).ents() == c0.rs.store(k).ents() by {}
            assert(self.rs.view().cc.dom() =~= c0.rs.view().cc.dom());
            super::sizes::lemma_rs_sub_eq(c0.rs, self.rs);
            super::sizes::lemma_sizes_ok_sub(c0.out_log@, c0.rs, self.rs);
            Connection::lemma_rs_conn(c0, *self);
        }
    }

    /// `v` with every path but `q` marked application limited.
    pub open(super) spec fn lapsed_view(v: SpecRecovery, q: crate::datagram::PathId) -> SpecRecovery {
        SpecRecovery { cc: lapsed(v.cc, q), ..v }
    }

    /// `n` is `m` but for the paths' marks.
    pub open(super) spec fn marked(m: Connection, n: Connection) -> bool {
        &&& n == (Connection { rs: n.rs, ..m })
        &&& crate::api_spec::ld_run::ld_marked(m.rs.ld(), n.rs.ld())
        &&& crate::api_spec::ld_run::sents(n.rs.ld().steps) == crate::api_spec::ld_run::sents(m.rs.ld().steps)
        &&& forall|k: PacketKind| #[trigger] n.rs.store(k) == m.rs.store(k)
        &&& forall|k: PacketKind| #[trigger] n.rs.pieces(k) == m.rs.pieces(k)
        &&& n.rs.clock() == m.rs.clock()
        &&& n.rs.view() == m.rs.view() || exists|b: bool| #[trigger] rec_step_app_limited(
            Connection::lapsed_view(m.rs.view(), path_slot(m.paths.active_spec())),
            n.rs.view(),
            path_slot(m.paths.active_spec()),
            b,
        )
    }

    /// The burst gate reads the window's use and what is in flight, which the mark leaves.
    proof fn lemma_burst_marked(v: SpecRecovery, w: SpecRecovery)
        requires
            w.burst_sent == v.burst_sent,
            forall|k: PacketKind| #[trigger] rec_flight(w, k) == rec_flight(v, k),
        ensures
            forall|full: bool| #[trigger] burst_ok(v, full) ==> burst_ok(w, full),
    {
        reveal(burst_ok);
        assert forall|full: bool| #[trigger] burst_ok(v, full) implies burst_ok(w, full) by {
            if burst_spent(w) {
                let k = choose|k: PacketKind| #[trigger] rec_timed(v, k, full);
                assert(rec_timed(w, k, full));
            }
        }
    }

    /// The mark keeps `poll_transmit`'s postcondition for a poll that sent nothing.
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_marked_tx(o: Connection, m: Connection, n: Connection, now: u64)
        requires
            m.wf(),
            n.wf(),
            n.settled(),
            Connection::marked(m, n),
            Connection::poll_transmit_ensures(o, m, now, None),
            Connection::tx_ended(o, m),
        ensures
            Connection::poll_transmit_ensures(o, n, now, None),
            Connection::tx_ended(o, n),
    {
        assert forall|k: PacketKind| #[trigger] n.recv(k) == m.recv(k) by {
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        // the spaces are `m`'s, so as out of numbers
        assert forall|k: PacketKind| #![trigger n.tx_live(k)] #![trigger m.tx_live(k)] n.tx_live(k) == m.tx_live(k) && n.sent(k) == m.sent(k) by {
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        Connection::lemma_pn_out_same(m, n);
        Connection::lemma_retired_same(m, n);
        assert(n.rec_w() == m.rec_w());
        Connection::lemma_ended_same(m, n);
        let (v, w) = (m.rs.view(), n.rs.view());
        let q = path_slot(m.paths.active_spec());
        assert(forall|k: PacketKind| #[trigger] rec_flight(w, k) == rec_flight(v, k));
        // The marks move no window, so no room.
        assert forall|p: PathId| #[trigger] v.cc.contains_key(p) implies w.cc.contains_key(p) && cc_room_spec(w, p) == cc_room_spec(v, p) && send_room_spec(w, p)
            == send_room_spec(v, p) by {
            if w != v {
                assert(lapsed(v.cc, q).contains_key(p));
            }
        }
        assert forall|p: PathId| #[trigger] m.paths.has(p) implies v.cc.contains_key(path_slot(p)) by {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
            assert(m.paths.wf());
            m.paths.lemma_wf();
            assert(m.paths.ids().contains(p));
            lemma_slots(m.paths.ids());
        }
        assert(m.paths.has(m.paths.active_spec())) by {
            reveal(parts::wf_parts);
            assert(m.paths.wf());
            m.paths.lemma_wf();
        }
        Connection::lemma_burst_marked(v, w);
        Connection::lemma_burst_marked(w, v);
        assert(timer_same(v, w));
        assert(w.backlog == v.backlog);
        assert(acked_done(Some(w)) ==> acked_done(Some(v))) by {
            reveal(acked_done);
        }
        assert forall|s: u64| #[trigger] acked_ret(Some(w), s) implies acked_ret(Some(v), s) by {
            reveal(acked_ret);
        }
        assert(rs_freed(m.rs, n.rs));
        lemma_rets_acked_same(m.rs_view(), m.peer_cids, n.peer_cids);
        super::lemma_crypt_ran(m.ctx_i, m.ctx_h, m.rs.ld(), n.rs.ld());
        assert(Connection::freed_part(m, n));
        Connection::lemma_freed_timers(m, n);
        assert forall|k: PacketKind| #[trigger] n.sent(k) == m.sent(k) && n.live(k) == m.live(k) by {}
        assert(o.phase_spec() is Open ==> n.send_ends(o, false)) by {
            if m.phase_spec() is Open && o.phase_spec() is Open {
                assert(m.tx_pns_same(o));
                assert(n.tx_pns_same(o));
            }
        }
        assert(m.acks_later(now));
        assert(n.acks_later(now)) by {
            if n.lc.phase_spec() is Open {
                assert forall|k: PacketKind| later(#[trigger] n.ack_term(k), now) by {
                    assert(n.ack_fits(k) == m.ack_fits(k));
                    assert(n.ack_term(k) == m.ack_term(k));
                }
            }
        }
        assert(n.probes_out()) by {
            assert forall|k: PacketKind| #[trigger] n.probe_fits(k) && n.lc.phase_spec() is Open implies !n.probe_owed_spec(k) by {
                assert(m.hs_keyed() == n.hs_keyed()) by { reveal(Connection::hs_keyed); }
                assert(m.probe_fits(k));
            }
        }
        assert(n.stream_fits() == m.stream_fits());
        assert(n.streams_out());
        assert(n.crypto_out()) by {
            assert forall|k: PacketKind| #[trigger] n.crypto_fits(k) && n.lc.phase_spec() is Open implies !n.crypto_due(k) by {
                assert(m.crypto_fits(k));
            }
        }
        assert(n.paths_out()) by {
            assert forall|p: PathId| #[trigger] n.path_owes(p) && n.lc.phase_spec() is Open && n.complete implies !n.path_fits(p) by {
                assert(m.path_owes(p));
                assert(n.path_packet_len(p, 4) == m.path_packet_len(p, 4));
            }
        }
        assert(n.done_state() == m.done_state());
        assert(n.crypto_kept(o));
        assert(drained_kept(n, o));
        assert(n.burst_live() == m.burst_live());
    }
}

} // verus!
