//! A poll's first act (RFC 9000 §14.2): every path whose check for 1200 bytes is due is marked (`Connection::mark_paths`), before a
//! datagram is built. The timer that gives the challenge up may come after the poll: another connection's was served first, or an ACK
//! just made the PTO shorter. The poll proper (`poll_marked_b`) starts from the marked paths; what it says is carried back here.

use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_held::held;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{m_c_transmit, sized};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_paths::{conn_smalls, conn_paths_polled, conn_paths_sent, conn_small_due, conn_small_polled};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_step::frame_poll_transmit;

verus! {

impl Connection {
    /// `k` is `o` with other marks on its paths.
    #[verifier::opaque]
    spec fn re_marked(o: Connection, k: Connection) -> bool {
        &&& k == (Connection { paths: k.paths, ..o })
        &&& exists|now: u64, pto: u64| #[trigger] paths_marked(o.paths, k.paths, now, pto)
    }

    /// What a mark leaves of the paths.
    proof fn lemma_re_paths(o: Connection, k: Connection)
        requires
            Connection::re_marked(o, k),
        ensures
            k == (Connection { paths: k.paths, ..o }),
            k.paths.ids() == o.paths.ids(),
            k.paths.active_spec() == o.paths.active_spec(),
            k.paths.retired_spec() == o.paths.retired_spec(),
            forall|q: PathId| #[trigger] k.paths.has(q) == o.paths.has(q),
            forall|q: PathId| #[trigger] k.paths.path(q) == (SpecPath {
                mtu_failed: k.paths.path(q).mtu_failed,
                amp_trace: k.paths.path(q).amp_trace,
                ..o.paths.path(q)
            }),
            forall|q: PathId| #[trigger] o.paths.path(q).mtu_failed ==> k.paths.path(q).mtu_failed,
    {
        reveal(Connection::re_marked);
        reveal(paths_marked);
    }

    /// The accessors read no mark.
    #[verifier::spinoff_prover]
    proof fn lemma_re_reads(o: Connection, k: Connection)
        requires
            Connection::re_marked(o, k),
        ensures
            k.pto_spec() == o.pto_spec(),
            k.phase_spec() == o.phase_spec(),
            k.peer_mad_spec() == o.peer_mad_spec(),
            k.closes() == o.closes(),
            k.close_spec() == o.close_spec(),
            k.hs_keyed() == o.hs_keyed(),
            k.rx_measure() == o.rx_measure(),
            k.crypto_backlog() == o.crypto_backlog(),
            k.rec_w() == o.rec_w(),
            k.closed_retired() == o.closed_retired(),
            k.pn_out() == o.pn_out(),
            k.tx_open() == o.tx_open(),
            k.idle_term() == o.idle_term(),
            k.hs_term() == o.hs_term(),
            forall|q: PacketKind| #[trigger] k.live(q) == o.live(q),
            forall|q: PacketKind| #[trigger] k.tx_live(q) == o.tx_live(q),
            forall|q: PacketKind| #[trigger] k.sent(q) == o.sent(q),
            forall|q: PacketKind| #[trigger] k.recv(q) == o.recv(q),
            forall|q: PacketKind| #[trigger] k.no_pn(q) == o.no_pn(q),
    {
        Connection::lemma_re_paths(o, k);
        reveal(Connection::no_pn);
        reveal(Connection::pn_out);
        reveal(Connection::hs_keyed);
        assert forall|q: PacketKind| #[trigger] k.crypto_held(q) == o.crypto_held(q) by {}
        assert(o.closed_retired() == k.closed_retired()) by {
            Connection::lemma_retired_same(o, k);
            Connection::lemma_retired_same(k, o);
            if o.closed_retired() {
                assert forall|q: PacketKind| #[trigger] k.crypto_held(q) == 0 by {
                    assert(o.crypto_held(q) == 0);
                }
            }
            if k.closed_retired() {
                assert forall|q: PacketKind| #[trigger] o.crypto_held(q) == 0 by {
                    assert(k.crypto_held(q) == 0);
                }
            }
        }
        assert forall|q: PacketKind| #[trigger] k.tx_live(q) == o.tx_live(q) && k.pn_spent(q) == o.pn_spent(q) by {}
        if o.pn_out() {
            let q = choose|q: PacketKind| #[trigger] o.tx_live(q) && o.pn_spent(q);
            assert(k.tx_live(q) && k.pn_spent(q));
        }
        if k.pn_out() {
            let q = choose|q: PacketKind| #[trigger] k.tx_live(q) && k.pn_spent(q);
            assert(o.tx_live(q) && o.pn_spent(q));
        }
    }

    /// Nor do the timers: marking leaves the challenge out, and its expiry.
    #[verifier::spinoff_prover]
    proof fn lemma_re_timers(o: Connection, k: Connection, now: u64)
        requires
            Connection::re_marked(o, k),
        ensures
            o.timers_later(now) ==> k.timers_later(now),
    {
        Connection::lemma_re_paths(o, k);
        Connection::lemma_re_reads(o, k);
        assert forall|q: PacketKind| #[trigger] k.rs_term(q) == o.rs_term(q) by {
            assert(k.ld_env().live =~= o.ld_env().live);
            assert forall|j: PacketKind| #[trigger] k.pto_blocked_spec(j) == o.pto_blocked_spec(j) by {
                let a = o.paths.active_spec();
                assert(k.paths.path(a).state == o.paths.path(a).state);
                assert(k.paths.path(a).budget == o.paths.path(a).budget);
                assert(k.paths.path(a).dcid == o.paths.path(a).dcid);
            }
            assert(k.ld_env().blocked =~= o.ld_env().blocked);
        }
        assert forall|q: PathId| #[trigger] k.paths.has(q) && timed(k.paths.path(q)) implies o.paths.has(q) && timed(o.paths.path(q)) && expiry(
            k.paths.path(q),
            k.pto_spec(),
        ) == expiry(o.paths.path(q), o.pto_spec()) by {}
        if o.timers_later(now) {
            assert(forall|q: PacketKind| later(#[trigger] o.rs_term(q), now) ==> later(k.rs_term(q), now));
            assert(k.timers_later(now));
        }
    }

    /// A marked connection is settled.
    proof fn lemma_re_settled(o: Connection, k: Connection)
        requires
            Connection::re_marked(o, k),
            o.settled(),
        ensures
            k.settled(),
    {
        Connection::lemma_re_paths(o, k);
        assert(k.paths.path(k.hs_path).state == o.paths.path(o.hs_path).state);
    }

    /// The datagram, judged against what the poll found.
    #[verifier::spinoff_prover]
    proof fn lemma_unmark_datagram(o: Connection, k: Connection, n: Connection, d: SpecOutDatagram)
        requires
            Connection::re_marked(o, k),
        ensures
            transmit_ok(k, n, d) ==> transmit_ok(o, n, d),
            o.mtu_failed_at(d.path) ==> k.mtu_failed_at(d.path),
            n.responses_echoed(k, d) ==> n.responses_echoed(o, d),
            k.challenges_recorded(d) ==> o.challenges_recorded(d),
            k.budget_at(d.path) == o.budget_at(d.path),
            n.close_sent(k, out_datagram_len(d)) ==> n.close_sent(o, out_datagram_len(d)),
    {
        Connection::lemma_re_paths(o, k);
        Connection::lemma_re_reads(o, k);
        if transmit_ok(k, n, d) {
            assert forall|i: int| 0 <= i < d.packets.len() implies o.sent((#[trigger] d.packets[i]).kind).next_pn_spec() <= d.packets[i].pn by {
                assert(k.sent(d.packets[i].kind) == o.sent(d.packets[i].kind));
            }
            assert forall|q: PacketKind| pns_built(#[trigger] packets_pns(d.packets, q), o.sent(q).next_pn_spec(), n.sent(q).next_pn_spec()) by {
                assert(k.sent(q) == o.sent(q));
            }
            assert forall|i: int| 0 <= i < d.packets.len() implies n.packet_said(o, #[trigger] d.packets[i]) by {
                assert(n.packet_said(k, d.packets[i]));
            }
            assert(k.streams_view() == o.streams_view() && k.draws_spec() == o.draws_spec());
            assert forall|i: int| 0 <= i < d.packets.len() implies o.tx_keyed((#[trigger] d.packets[i]).kind) || (d.packets[i].kind is OneRtt && n.tx_open()) by {
                reveal(Connection::tx_keyed);
                let q = d.packets[i].kind;
                assert(k.tx_keyed(q) || (q is OneRtt && n.tx_open()));
                assert(k.tx_live(q) == o.tx_live(q));
            }
            assert forall|q: PacketKind| #[trigger] acks_told(o.recv(q), n.recv(q), q, d.packets) by {
                assert(k.recv(q) == o.recv(q) && acks_told(k.recv(q), n.recv(q), q, d.packets));
            }
        }
    }

    /// What the poll keeps of the CRYPTO streams.
    #[verifier::spinoff_prover]
    proof fn lemma_unmark_crypto(o: Connection, k: Connection, n: Connection)
        requires
            Connection::re_marked(o, k),
        ensures
            n.crypto_kept(k) ==> n.crypto_kept(o),
            drained_kept(n, k) ==> drained_kept(n, o),
            n.half_opened(k) ==> n.half_opened(o),
    {
        Connection::lemma_re_paths(o, k);
        assert forall|q: PacketKind| drained_kept(n, k) && #[trigger] super::helpers::crypto_drained(o, q) implies super::helpers::crypto_drained(n, q) by {
            assert(super::helpers::crypto_drained(k, q));
        }
    }

    /// How a poll ends.
    #[verifier::spinoff_prover]
    proof fn lemma_unmark_ends(o: Connection, k: Connection, n: Connection, sent: bool)
        requires
            Connection::re_marked(o, k),
        ensures
            n.send_ends(k, sent) ==> n.send_ends(o, sent),
            n.tx_pns_same(k) ==> n.tx_pns_same(o),
            k.burst_live() == o.burst_live(),
            k.poll_left() == o.poll_left(),
            k.done_state() == o.done_state(),
            k.rs_view() == o.rs_view(),
            k.peer_ids() == o.peer_ids(),
            k.now_spec() == o.now_spec(),
            k.out_log() == o.out_log(),
    {
        Connection::lemma_re_paths(o, k);
        Connection::lemma_re_reads(o, k);
        assert(n.tx_pns_same(k) ==> n.tx_pns_same(o)) by {
            assert forall|q: PacketKind| n.tx_pns_same(k) implies #[trigger] n.sent(q).next_pn_spec() == o.sent(q).next_pn_spec() by {
                assert(k.sent(q) == o.sent(q));
            }
        }
        if n.no_pn_for(k) {
            let q = choose|q: PacketKind| (k.tx_live(q) || n.tx_live(q)) && #[trigger] k.no_pn(q);
            assert(k.tx_live(q) == o.tx_live(q) && o.no_pn(q));
        }
    }

    /// `poll_transmit_ensures` of the marked connection is the unmarked one's.
    #[verifier::spinoff_prover]
    proof fn lemma_unmark_ensures(o: Connection, k: Connection, n: Connection, now: u64, r: Option<OutDatagram>)
        requires
            Connection::re_marked(o, k),
            Connection::poll_transmit_ensures(k, n, now, r),
        ensures
            Connection::poll_transmit_ensures(o, n, now, r),
    {
        Connection::lemma_re_reads(o, k);
        Connection::lemma_re_timers(o, k, now);
        if let Some(d) = r {
            Connection::lemma_unmark_datagram(o, k, n, d@);
        }
        Connection::lemma_unmark_crypto(o, k, n);
        Connection::lemma_unmark_ends(o, k, n, r is Some);
        assert forall|q: PacketKind| o.phase_spec() is Open && #[trigger] o.live(q) && o.sent(q).next_pn_spec() == pn_end(q) implies r is None
            && n.phase_spec() is Closed by {
            assert(k.live(q) && k.sent(q) == o.sent(q));
        }
        assert forall|q: PacketKind| r is None && n.phase_spec() is Open implies #[trigger] n.recv(q) == o.recv(q) by {
            assert(k.recv(q) == o.recv(q));
        }
    }

    /// ... and what the poll says over the views.
    #[verifier::spinoff_prover]
    proof fn lemma_unmark_views(o: Connection, k: Connection, n: Connection, r: Option<OutDatagram>)
        requires
            Connection::re_marked(o, k),
        ensures
            conn_ids_sent(k.view_spec(), n.view_spec(), match r { Some(d) => Some(d@), None => None }) ==> conn_ids_sent(o.view_spec(), n.view_spec(), match r { Some(d) => Some(d@), None => None }),
            close_tx_ok(k.view_spec(), match r { Some(d) => Some(d@), None => None }) ==> close_tx_ok(o.view_spec(), match r { Some(d) => Some(d@), None => None }),
            Connection::streams_tx(Connection::unpolled(k), n) ==> Connection::streams_tx(Connection::unpolled(o), n),
            conn_peer_step(k.view_spec(), n.view_spec()) ==> conn_peer_step(o.view_spec(), n.view_spec()),
            conn_hist_sent(k.view_spec(), n.view_spec(), ISet::empty(), None, frame_set(n.polled())) ==> conn_hist_sent(o.view_spec(), n.view_spec(), ISet::empty(), None, frame_set(n.polled())),
            conn_turn(k.view_spec(), n.view_spec()) ==> conn_turn(o.view_spec(), n.view_spec()),
            conn_credits_sent(k.view_spec(), n.view_spec()) ==> conn_credits_sent(o.view_spec(), n.view_spec()),
            conn_tx_ended(k.view_spec(), n.view_spec()) ==> conn_tx_ended(o.view_spec(), n.view_spec()),
            frame_poll_transmit(k.view_spec(), n.view_spec()) ==> frame_poll_transmit(o.view_spec(), n.view_spec()),
            conn_ld_sent(k.view_spec(), n.view_spec(), r is None) ==> conn_ld_sent(o.view_spec(), n.view_spec(), r is None),
            held(o.view_spec()) ==> held(k.view_spec()),
            crate::api_spec::ld_sent::conn_sent_counted(k.view_spec(), n.view_spec(), match r { Some(d) => Some(d@), None => None })
                ==> crate::api_spec::ld_sent::conn_sent_counted(o.view_spec(), n.view_spec(), match r { Some(d) => Some(d@), None => None }),
            conn_paths_kept(k.view_spec(), n.view_spec()) ==> conn_paths_kept(o.view_spec(), n.view_spec()),
            conn_chals_sent(k.view_spec(), match r { Some(d) => Some(d@), None => None }) ==> conn_chals_sent(o.view_spec(), match r { Some(d) => Some(d@), None => None }),
            crate::api_spec::crypto_log::hs_same(k.view_spec(), n.view_spec()) ==> crate::api_spec::crypto_log::hs_same(o.view_spec(), n.view_spec()),
            conn_sent_held(k.view_spec(), match r { Some(d) => Some(d@), None => None }) ==> conn_sent_held(o.view_spec(), match r { Some(d) => Some(d@), None => None }),
    {
        Connection::lemma_re_paths(o, k);
        Connection::lemma_re_reads(o, k);
        super::bridge::lemma_bridge_pto_spec();
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_peer_mad_spec();
        super::bridge::lemma_bridge_closes();
        super::bridge::lemma_bridge_close_spec();
        super::bridge::lemma_bridge_hs_keyed();
        super::bridge::lemma_bridge_live();
        super::bridge::lemma_bridge_no_pn();
        super::bridge::lemma_bridge_rx_measure();
        super::bridge::lemma_bridge_crypto_backlog();
        super::bridge::lemma_bridge_closed_retired();
        let (a, b) = (o.view_spec(), k.view_spec());
        assert forall|q: PacketKind| #[trigger] a.v_no_pn(q) == b.v_no_pn(q) && a.v_live(q) == b.v_live(q) by {
            assert(o.no_pn(q) == k.no_pn(q) && o.live(q) == k.live(q));
        }
        assert(crate::api_spec::p9c::nums_left(b) ==> crate::api_spec::p9c::nums_left(a)) by {
            assert forall|q: PacketKind| crate::api_spec::p9c::nums_left(b) && #[trigger] a.v_no_pn(q) implies !a.v_live(q) && !(q is OneRtt) by {
                assert(b.v_no_pn(q));
            }
        }
        let (x, y) = (Connection::unpolled(o), Connection::unpolled(k));
        assert(Connection::re_marked(x, y)) by { reveal(Connection::re_marked); }
        Connection::lemma_re_reads(x, y);
    }

    /// The marks, and that a datagram for a path that has one holds only probes or a close.
    #[verifier::spinoff_prover]
    proof fn lemma_small_done(o: Connection, k: Connection, n: Connection, now: u64, r: Option<OutDatagram>)
        requires
            o.wf(),
            k.wf(),
            n.wf(),
            k == (Connection { paths: k.paths, ..o }),
            conn_smalls(o.view_spec(), k.paths, n.now),
            conn_paths_sent(k.view_spec(), n.view_spec(), match r { Some(d) => Some(d@), None => None }),
            conn_paths_kept(k.view_spec(), n.view_spec()),
            conn_sent_held(k.view_spec(), match r { Some(d) => Some(d@), None => None }),
            Connection::poll_transmit_ensures(k, n, now, r),
        ensures
            conn_paths_polled(o.view_spec(), n.view_spec(), match r { Some(d) => Some(d@), None => None }),
            conn_small_polled(o.view_spec(), n.view_spec(), match r { Some(d) => Some(d@), None => None }),
    {
        let r1 = match r { Some(d) => Some(d@), None => None };
        assert(k.paths.wf() && n.paths.wf()) by { reveal(parts::wf_parts); }
        crate::api_spec::path_heard::lemma_sent_marks(k.paths, n.paths, r1, n.now);
        assert forall|q: PathId| #[trigger] o.paths.has(q) implies n.paths.path(q).mtu_failed == (o.paths.path(q).mtu_failed
            || conn_small_due(o.view_spec(), q, n.now)) by {
            reveal(paths_marked);
            assert(k.paths.has(q));
        }
        if let Some(d) = r {
            assert(k.mtu_failed_at(d@.path) ==> mtu_failed_frames(d@));
        }
    }

    /// `poll_transmit` on the budget (the transmit budget, FD-7 lane conn): an Initial and a Handshake CRYPTO chunk and
    /// a 1-RTT stream poll at most (`c_tx()`).
    pub fn poll_transmit_b(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_tx(),
        ensures
            // One packet a space at most: what its seal asks for (`mem_ask::m_seal`) has a constant bound.
            r matches Some(d) ==> d@.packets.len() <= 3,
            sized() ==> final(bud).asked() <= old(bud).asked() + m_c_transmit(),
            // RFC 9000 §19.16: the connection IDs a client may retire are those sent.
            conn_ids_sent(old(self).view_spec(), final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            Self::poll_transmit_ensures(*old(self), *final(self), now, r),
            // Rule 6 (RFC 9000 §10.2.3): a closing connection's datagram carries its close.
            close_tx_ok(old(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            old(bud).n() - final(bud).n() <= c_tx(),
            // At most one packet a number space.
            Connection::streams_tx(Connection::unpolled(*old(self)), *final(self)),
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            // The frames the streams gave (`polled_placed` puts them in the datagram) are what moved their most sent.
            conn_hist_sent(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None, frame_set(final(self).polled())),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            frames_held(final(self).streams_view(), final(self).polled()),
            // T4: the limits enforced on the peer are the ones the stream frames sent advertise.
            conn_credits_sent(old(self).view_spec(), final(self).view_spec()),
            conn_tx_ended(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2).
            crate::api_spec::conn_step::frame_poll_transmit(old(self).view_spec(), final(self).view_spec()),
            conn_ld_sent(old(self).view_spec(), final(self).view_spec(), r is None),
            // RFC 9000 §13.3: a HANDSHAKE_DONE that counts as sent is in a packet in flight, or acknowledged.
            held(old(self).view_spec()) ==> held(final(self).view_spec()),
            crate::api_spec::ld_sent::conn_sent_counted(old(self).view_spec(), final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9000 §8, §9: what the send did to the paths.
            crate::api_spec::conn_paths::conn_paths_polled(old(self).view_spec(), final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9000 §14.2: a path whose check for 1200 bytes was due as the poll began is marked, and gets probes and closes only.
            crate::api_spec::conn_paths::conn_small_polled(old(self).view_spec(), final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // N7 (COORD-R3): the paths kept, and a datagram only on one of them.
            conn_paths_kept(old(self).view_spec(), final(self).view_spec()),
            conn_chals_sent(old(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9001 §4.9: a send neither ends the handshake nor processes a packet.
            crate::api_spec::crypto_log::hs_same(old(self).view_spec(), final(self).view_spec()),
            conn_sent_held(old(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9002 §7.8: nothing more to send, so the window's use is known.
            conn_limited(final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9000 §10.3.1: the reset token of the ID it went under counts from now on.
            sent_marked(final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
    {
        let ghost o = *self;
        let t = if now > self.now { now } else { self.now };
        if matches!(self.lc.phase(), Phase::Open) {
            let pto = self.pto();
            self.mark_paths(t, pto);
            proof {
                super::bridge::lemma_bridge_pto_spec();
                assert(conn_smalls(o.view_spec(), self.paths, t));
            }
        } else {
            proof {
                assert(o.paths.wf()) by { reveal(parts::wf_parts); }
            }
        }
        let ghost k = *self;
        proof {
            assert(Connection::re_marked(o, k)) by {
                reveal(Connection::re_marked);
                if !(o.phase_spec() is Open) {
                    Connection::lemma_unmarked(o.paths);
                }
            }
            Connection::lemma_re_settled(o, k);
        }
        let r = self.poll_marked_b(now, Tracked(bud));
        proof {
            Connection::lemma_small_done(o, k, *self, now, r);
            Connection::lemma_unmark_ensures(o, k, *self, now, r);
            Connection::lemma_unmark_views(o, k, *self, r);
        }
        r
    }

    /// A clock at 0 makes no check due, but one of a challenge sent then with a PTO of 0.
    proof fn lemma_unmarked(p: Paths)
        ensures
            exists|now: u64, pto: u64| #[trigger] paths_marked(p, p, now, pto),
    {
        reveal(paths_marked);
        assert(paths_marked(p, p, 0, 1));
    }
}

} // verus!
