//! Transmit: the client's connection ID a datagram went under is marked as sent with, so from then on its reset token counts, and not
//! before (RFC 9000 §10.3.1; docs/rca/2026-12-25-token-before-use.md).
use super::*;
#[cfg(verus_keep_ghost)]
use crate::cid_went::marked_sent;
#[cfg(verus_keep_ghost)]
use crate::cid::sent_on;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# If the last 16 bytes of the datagram are identical in value to a
//# stateless reset token, the endpoint MUST enter the draining period
//# and not send any further packets on this connection.
/// A datagram that went out leaves the client's ID it went under marked, if that has a reset token, so the token counts from now on.
pub open spec fn sent_marked(n: crate::api_spec::conn_view::SpecConn, r: Option<SpecOutDatagram>) -> bool {
    r matches Some(d) ==> d.packets.len() > 0 && forall|i: int| 0 <= i < n.cids.peer_cids.entries().len()
        && (#[trigger] n.cids.peer_cids.entries()[i]).1@ == d.packets[0].dcid && n.cids.peer_cids.entries()[i].2 is Some ==> sent_on(n.cids.peer_cids.entries()[i].4, d.path)
}

impl Connection {
    /// `n` is `m` but for the mark on the ID `c`, of path `p`.
    pub open(super) spec fn went(m: Connection, n: Connection, c: Seq<u8>, p: u64) -> bool {
        &&& n == (Connection { peer_cids: n.peer_cids, ..m })
        &&& PeerCids::but_marks(m.peer_cids, n.peer_cids)
        &&& marked_sent(m.peer_cids.entries(), n.peer_cids.entries(), c, p)
    }

    /// `d` went out.
    pub(super) fn mark_went(&mut self, d: &OutDatagram, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            d@.packets.len() > 0,
            old(self).out_log().len() > 0,
            old(self).out_log().last() == d@,
            old(bud).n() >= crate::cid::c_pc_walk(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk(),
            Connection::went(*old(self), *final(self), d@.packets[0].dcid, d@.path),
            final(self).wf(),
            final(self).settled(),
    {
        assert(self.peer_cids.wf()) by { reveal(parts::wf_parts); }
        self.peer_cids.mark_sent(d.packets[0].dcid.as_slice(), d.path, Tracked(bud));
        proof {
            Connection::lemma_went_wf(*old(self), *self, d@);
        }
    }

    proof fn lemma_went_wf(m: Connection, n: Connection, d: SpecOutDatagram)
        requires
            m.wf(),
            m.out_log().len() > 0,
            m.out_log().last() == d,
            d.packets.len() > 0,
            Connection::went(m, n, d.packets[0].dcid, d.path),
            n.peer_cids.wf(),
        ensures
            n.wf(),
    {
        let c = d.packets[0].dcid;
        let (e0, e1) = (m.peer_cids.entries(), n.peer_cids.entries());
        PeerCids::lemma_but_marks(m.peer_cids, n.peer_cids, c, d.path);
        assert(n.wf_parts()) by { reveal(parts::wf_parts); }
        assert(n.wf_dcids()) by {
            reveal(parts::wf_dcids);
            assert forall|x: Seq<u8>| #[trigger] used_cid(e0, x) implies used_cid(e1, x) by {
                let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).1@ == x && e0[i].3;
                assert(e1[i].1@ == x && e1[i].3);
            }
        }
        assert(n.wf_hist()) by {
            reveal(parts::wf_hist);
            assert forall|i: int| 0 <= i < e1.len() implies (#[trigger] e1[i]).1 == e0[i].1 && e1[i].3 == e0[i].3 by {}
            assert forall|j: int| 0 <= j < e1.len() && (#[trigger] e1[j]).3 && e1[j].0 != n.peer_cids.current_spec() && None::<Seq<u8>> != Some(e1[j].1@) implies exists|i: int|
                0 <= i < e0.len() && (#[trigger] e0[i]).1@ == e1[j].1@ && e0[i].3 && e0[i].0 != m.peer_cids.current_spec() by {
                assert(e1[j].1 == e0[j].1 && e1[j].3 == e0[j].3 && e1[j].0 == e0[j].0);
            }
            super::hist::lemma_used_step(m.paths, e0, m.peer_cids.current_spec(), e1, n.peer_cids.current_spec(), m.closed_spec(), None);
        }
        assert(n.wf_went()) by {
            reveal(parts::wf_went);
            let l = m.out_log@;
            assert(l[l.len() - 1] == d);
            assert forall|i: int| 0 <= i < e1.len() && (#[trigger] e1[i]).4 != 0 implies crate::cid_went::gone_under(l, e1[i].1@) by {
                assert(e1[i].1 == e0[i].1);
                assert(e0[i].4 != 0 ==> crate::cid_went::gone_under(l, e0[i].1@));
                assert(l[l.len() - 1].packets[0].dcid == c);
            }
            assert forall|i: int, p: u64| 0 <= i < e1.len() && #[trigger] crate::cid::sent_on(e1[i].4, p) implies crate::cid_went::gone_on(l, e1[i].1@, p) by {
                assert(e1[i].1 == e0[i].1);
                crate::cid_went::lemma_slot_bit(e0[i].4, d.path, p);
                if !crate::cid::sent_on(e0[i].4, p) {
                    assert(e0[i].1@ == c && d.path % 16 == p % 16);
                    assert(l[l.len() - 1] == d);
                }
            }
        }
        assert(n.wf_pieces()) by { reveal(parts::wf_pieces); }
    }

    /// While the connection is open, the last datagram went under an ID that the client gave: its path held it.
    pub(super) proof fn lemma_last_given(self)
        requires
            self.wf(),
            self.phase_spec() is Open,
            self.out_log@.len() > 0,
            self.out_log@.last().packets.len() > 0,
        ensures
            crate::cid_went::cid_given(self.view_spec().cids.peer_cids.received_cids(), self.out_log@.last().packets[0].dcid),
    {
        let d = self.out_log@.last();
        let (rc, c) = (self.peer_cids.received_cids(), d.packets[0].dcid);
        assert(self.wf_pieces() && self.wf_hist());
        assert(super::hist::dgram_held(self.paths, d)) by {
            reveal(parts::wf_pieces);
            reveal(parts::wf_log_paths);
            assert(self.out_log@[self.out_log@.len() - 1] == d);
        }
        assert(crate::api_spec::cid_hist::cid_held(self.paths, d.path, c));
        assert(super::hist::cid_known(rc, c)) by {
            reveal(parts::wf_hist);
            assert(!self.closed_spec());
        }
        let s = choose|s: u64| #[trigger] rc.dom().contains(s) && rc[s].0 == c;
        assert(rc.dom().contains(s));
    }

    /// The per-space parts read nothing of the peer's IDs.
    proof fn lemma_went_spaces(m: Connection, n: Connection)
        requires
            n == (Connection { peer_cids: n.peer_cids, ..m }),
        ensures
            forall|k: PacketKind| #[trigger] n.recv(k) == m.recv(k),
            forall|k: PacketKind| #[trigger] n.sent(k) == m.sent(k),
            forall|k: PacketKind| #[trigger] n.live(k) == m.live(k),
    {
        assert forall|k: PacketKind| #[trigger] n.recv(k) == m.recv(k) by { match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} } }
        assert forall|k: PacketKind| #[trigger] n.sent(k) == m.sent(k) by { match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} } }
    }

    /// The mark keeps `transmit_ok`.
    #[verifier::spinoff_prover]
    proof fn lemma_went_ok(o: Connection, m: Connection, n: Connection, d: SpecOutDatagram)
        requires
            n == (Connection { peer_cids: n.peer_cids, ..m }),
            transmit_ok(o, m, d),
        ensures
            transmit_ok(o, n, d),
    {
        hide(out_packet_wf);
        hide(dgram_crypto);
        hide(pns_ok);
        hide(pns_built);
        Connection::lemma_went_spaces(m, n);
        assert forall|i: int| 0 <= i < d.packets.len() implies n.packet_said(o, #[trigger] d.packets[i]) by {
            assert(m.packet_said(o, d.packets[i]));
        }
    }

    /// The mark keeps what a poll says of the timers, the levels and the path.
    #[verifier::spinoff_prover]
    proof fn lemma_went_rest(o: Connection, m: Connection, n: Connection, now: u64, d: SpecOutDatagram)
        requires
            n == (Connection { peer_cids: n.peer_cids, ..m }),
            n.peer_cids.received_cids() == m.peer_cids.received_cids(),
        ensures
            m.timers_later(now) ==> n.timers_later(now),
            m.crypto_kept(o) ==> n.crypto_kept(o),
            drained_kept(m, o) ==> drained_kept(n, o),
            m.dcid_unshared(d) ==> n.dcid_unshared(d),
            m.responses_echoed(o, d) ==> n.responses_echoed(o, d),
            m.send_ends(o, true) ==> n.send_ends(o, true),
            m.half_opened(o) ==> n.half_opened(o),
            m.close_sent(o, out_datagram_len(d)) ==> n.close_sent(o, out_datagram_len(d)),
            n.out_log() == m.out_log(),
            n.phase_spec() == m.phase_spec(),
            n.now_spec() == m.now_spec(),
            n.done_state() == m.done_state(),
            n.polled() == m.polled(),
            n.peer_ids() == n.peer_cids,
            o.peer_ids() == o.peer_cids,
            n.burst_live() == m.burst_live(),
            n.poll_left() == m.poll_left(),
    {
        Connection::lemma_went_spaces(m, n);
        assert(forall|k: PacketKind| #[trigger] crypto_drained(n, k) == crypto_drained(m, k));
        assert(forall|k: PacketKind| #[trigger] n.rs_term(k) == m.rs_term(k));
    }

    /// The mark keeps `poll_transmit`'s postcondition for the poll that sent `d`.
    proof fn lemma_went_ensures(o: Connection, m: Connection, n: Connection, now: u64, d: OutDatagram)
        requires
            n.wf(),
            n.settled(),
            n == (Connection { peer_cids: n.peer_cids, ..m }),
            rets_acked(o.rs_view(), o.peer_cids, n.peer_cids),
            Connection::poll_transmit_ensures(o, m, now, Some(d)),
            n.peer_cids.received_cids() == m.peer_cids.received_cids(),
        ensures
            Connection::poll_transmit_ensures(o, n, now, Some(d)),
    {
        Connection::lemma_went_spaces(m, n);
        Connection::lemma_went_ok(o, m, n, d@);
        Connection::lemma_went_rest(o, m, n, now, d@);
    }

    /// The mark ends nothing.
    proof fn lemma_went_ended(o: Connection, m: Connection, n: Connection)
        requires
            n == (Connection { peer_cids: n.peer_cids, ..m }),
            n.peer_cids.retires_owed() == m.peer_cids.retires_owed(),
            Connection::streams_tx(o, m),
        ensures
            Connection::streams_tx(o, n),
    {
        reveal(Connection::pn_out);
        assert forall|k: PacketKind| #[trigger] n.tx_live(k) == m.tx_live(k) && n.pn_spent(k) == m.pn_spent(k) by {}
        assert forall|k: PacketKind| #[trigger] m.tx_live(k) == n.tx_live(k) && n.pn_spent(k) == m.pn_spent(k) by {}
        assert(n.pn_out() == m.pn_out());
        assert forall|k: PacketKind| #[trigger] n.crypto_held(k) == m.crypto_held(k) by {}
        Connection::lemma_retired_same(m, n);
    }

    /// Nothing more counts as sent or as acknowledged by the mark (RFC 9000 §13.3).
    pub(super) proof fn lemma_went_held(m: Connection, n: Connection, c: Seq<u8>, p: u64)
        requires
            m.wf(),
            Connection::went(m, n, c, p),
        ensures
            crate::api_spec::conn_held::held(m.view_spec()) ==> crate::api_spec::conn_held::held(n.view_spec()),
    {
        PeerCids::lemma_but_marks(m.peer_cids, n.peer_cids, c, p);
        super::bridge::lemma_bridge_phase_spec();
        let (a, b) = (m.view_spec(), n.view_spec());
        if crate::api_spec::conn_held::held(a) && b.v_phase_spec() is Open {
            crate::api_spec::conn_held::lemma_held_went(a, b);
        }
    }

    /// `poll_transmit_b`'s postcondition, from the state before the mark.
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_went_done(o: Connection, m: Connection, n: Connection, now: u64, d: OutDatagram)
        requires
            m.wf(),
            n.wf(),
            n.settled(),
            Connection::went(m, n, d@.packets[0].dcid, d@.path),
            conn_ids_sent(o.view_spec(), m.view_spec(), Some(d@)),
            Connection::poll_transmit_ensures(o, m, now, Some(d)),
            Connection::streams_tx(Connection::unpolled(o), m),
            conn_peer_step(o.view_spec(), m.view_spec()),
            conn_hist_sent(o.view_spec(), m.view_spec(), ISet::empty(), None, frame_set(m.polled())),
            frames_held(m.streams_view(), m.polled()),
            conn_credits_sent(o.view_spec(), m.view_spec()),
            conn_tx_ended(o.view_spec(), m.view_spec()),
            crate::api_spec::conn_step::frame_poll_transmit(o.view_spec(), m.view_spec()),
            conn_ld_sent(o.view_spec(), m.view_spec(), false),
            crate::api_spec::ld_sent::conn_sent_counted(o.view_spec(), m.view_spec(), Some(d@)),
            crate::api_spec::conn_paths::conn_paths_sent(o.view_spec(), m.view_spec(), Some(d@)),
            conn_paths_kept(o.view_spec(), m.view_spec()),
            crate::api_spec::crypto_log::hs_same(o.view_spec(), m.view_spec()),
        ensures
            conn_ids_sent(o.view_spec(), n.view_spec(), Some(d@)),
            Connection::poll_transmit_ensures(o, n, now, Some(d)),
            Connection::streams_tx(Connection::unpolled(o), n),
            conn_peer_step(o.view_spec(), n.view_spec()),
            conn_hist_sent(o.view_spec(), n.view_spec(), ISet::empty(), None, frame_set(n.polled())),
            frames_held(n.streams_view(), n.polled()),
            conn_credits_sent(o.view_spec(), n.view_spec()),
            conn_tx_ended(o.view_spec(), n.view_spec()),
            crate::api_spec::conn_step::frame_poll_transmit(o.view_spec(), n.view_spec()),
            conn_ld_sent(o.view_spec(), n.view_spec(), false),
            crate::api_spec::ld_sent::conn_sent_counted(o.view_spec(), n.view_spec(), Some(d@)),
            crate::api_spec::conn_paths::conn_paths_sent(o.view_spec(), n.view_spec(), Some(d@)),
            conn_paths_kept(o.view_spec(), n.view_spec()),
            crate::api_spec::crypto_log::hs_same(o.view_spec(), n.view_spec()),
            conn_limited(n.view_spec(), Some(d@)),
            sent_marked(n.view_spec(), Some(d@)),
            crate::api_spec::ld_reported::poll_anew(m.view_spec(), Some(d@)) ==> crate::api_spec::ld_reported::poll_anew(n.view_spec(), Some(d@)),
            crate::api_spec::conn_held::held(m.view_spec()) ==> crate::api_spec::conn_held::held(n.view_spec()),
    {
        Connection::lemma_went_held(m, n, d@.packets[0].dcid, d@.path);
        assert(n.view_spec().ld == m.view_spec().ld && n.view_spec().v_phase_spec() == m.view_spec().v_phase_spec()) by {
            super::bridge::lemma_bridge_phase_spec();
        }
        PeerCids::lemma_but_marks(m.peer_cids, n.peer_cids, d@.packets[0].dcid, d@.path);
        crate::cid_went::lemma_went_marked(m.peer_cids.entries(), n.peer_cids.entries(), d@.packets[0].dcid, d@.path);
        assert forall|i: int| 0 <= i < n.peer_cids.entries().len() && (#[trigger] n.peer_cids.entries()[i]).1@ == d@.packets[0].dcid implies
            crate::cid::sent_on(n.peer_cids.entries()[i].4, d@.path) by {
            crate::cid_went::lemma_slot_bit(m.peer_cids.entries()[i].4, d@.path, d@.path);
        }
        assert(rets_acked(o.rs_view(), o.peer_cids, n.peer_cids)) by { reveal(rets_acked); }
        Connection::lemma_went_ensures(o, m, n, now, d);
        Connection::lemma_went_ended(Connection::unpolled(o), m, n);
        Connection::lemma_unpolled_ended(o, n);
        Connection::lemma_conn_tx(o, n);
        Connection::lemma_conn_tx_ended(o, n);
    }
}

} // verus!
