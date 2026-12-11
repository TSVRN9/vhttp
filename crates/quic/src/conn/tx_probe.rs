//! QC6CUT5-R1 (O2): an owed probe goes out. A packet's frames on the budgeted chain (`frames_b`, split from
//! `collect_frames_b`): its ACK, then, when the packet may elicit and space `k` owes a probe, a PING first, for which one
//! byte was kept back from the ACK (RFC 9002 §6.2.4: a probe carries an ack-eliciting frame, PING when nothing else is
//! sent; quinn and ngtcp2 add a PING to a probe with no data), then the space's other frames.
use super::*;

verus! {

impl Connection {
    /// QC6CUT5-R1: an owed probe of space `k` fits the datagram the next `poll_transmit` builds: the space is live with
    /// a packet number left (§12.3), the active path's MTU did not fail, its amplification budget leaves a byte of
    /// frames after the packet's overhead, and an Initial can be padded to 1200 bytes (§14.1).
    pub open(super) spec fn probe_fits(&self, k: PacketKind) -> bool {
        &&& self.live(k)
        &&& self.sent(k).next_pn_spec() < PN_MAX
        &&& !self.paths.mtu_failed_spec(self.paths.active_spec())
        &&& self.room_spec(k, self.left_for_ack() as nat) matches Some(r) && r >= 1
        &&& k is Initial ==> self.left_for_ack() >= MIN_INITIAL_DATAGRAM
    }

    /// Space `k` owes a probe on the budgeted chain (`rs`'s `probes_owed`, D7).
    pub open(super) spec fn probe_owed_spec(&self, k: PacketKind) -> bool {
        self.rs_view() matches Some(v) && v.probes_owed[crate::api::recovery::sp(k)] > 0
    }

    /// QC6CUT5-R1: a `poll_transmit` that sends nothing leaves no owed probe that fits (RFC 9002 §6.2.4: "When a PTO
    /// timer expires, a sender MUST send at least one ack-eliciting packet in the packet number space as a probe").
    pub open(super) spec fn probes_out(&self) -> bool {
        self.lc.phase_spec() is Open ==> forall|k: PacketKind| #[trigger] self.probe_fits(k) ==> !self.probe_owed_spec(k)
    }

    /// A connection that is not Open owes no `poll_transmit` a probe.
    pub(super) proof fn lemma_probes_out_shut(c: Connection)
        requires
            !(c.lc.phase_spec() is Open),
        ensures
            c.probes_out(),
    {
    }

    /// An owed probe of space `k` that fits, with a record slot for it (`free_room_b` keeps one).
    pub(super) open(super) spec fn probe_ready(&self, k: PacketKind) -> bool {
        &&& self.probe_fits(k)
        &&& self.probe_owed_spec(k)
        &&& self.rs_view()->0.records_total < crate::api::recovery::MAX_RECORDS
    }

    /// `tx_kept` keeps every probe's readiness and `room_short`.
    pub(super) proof fn lemma_probe_kept(&self, o: Connection)
        requires
            self.tx_kept(o),
        ensures
            forall|k: PacketKind| #[trigger] self.probe_ready(k) == o.probe_ready(k),
            forall|k: PacketKind| #[trigger] self.probe_fits(k) == o.probe_fits(k),
            forall|k: PacketKind| #[trigger] self.probe_owed_spec(k) == o.probe_owed_spec(k),
            self.room_short() == o.room_short(),
            self.left_for_ack() == o.left_for_ack(),
    {
        self.lemma_tx_kept(o);
        assert forall|k: PacketKind| #[trigger] self.probe_fits(k) == o.probe_fits(k) by {
            assert(self.header_bytes_spec(k) == o.header_bytes_spec(k));
        }
        if self.rs is Some {
            assert(self.rs->0.view() == o.rs->0.view());
        }
    }

    /// No ready probe and room for one in `o`, the same in `c`: `c` sent every probe that fits.
    pub(super) proof fn lemma_probes_out(c: Connection, o: Connection)
        requires
            c.tx_kept(o),
            !o.room_short(),
            forall|k: PacketKind| !#[trigger] o.probe_ready(k),
        ensures
            c.probes_out(),
    {
        c.lemma_probe_kept(o);
        if c.lc.phase_spec() is Open {
            assert forall|k: PacketKind| #[trigger] c.probe_fits(k) implies !c.probe_owed_spec(k) by {
                if c.probe_owed_spec(k) {
                    assert(o.probe_fits(k) && o.probe_owed_spec(k));
                    assert(!o.probe_ready(k));
                    let v = o.rs->0.view();
                    assert(o.rs_view()->0 == v);
                    match k {
                        PacketKind::Initial => assert(v.probes_owed[0] > 0),
                        PacketKind::Handshake => assert(v.probes_owed[1] > 0),
                        PacketKind::OneRtt => assert(v.probes_owed[2] > 0),
                    }
                    assert(o.room_short());
                }
            }
        }
    }

    /// The packet may carry ack-eliciting frames: §14.1's padding (`can_pad` for an Initial), the legacy window, and
    /// `rs`'s record slot with the window's room or an owed probe (`rec_room_ok`). On the budgeted chain the legacy
    /// window always has room: its mirrors keep no records (QC6CUT4-R5) and it is at least `MIN_CWND_PACKETS`.
    fn may_elicit_b(&self, k: PacketKind, can_pad: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bud).n() >= crate::api::cost::x_rec(0),
        ensures
            r == (!(k is Initial && !can_pad) && self.inflight_total() < self.recovery.cwnd_spec() && self.rec_room_ok(k)),
            r ==> self.inflight_total() < MAX_INFLIGHT,
            self.budgeted() && self.rec_room_ok(k) && (k is Initial ==> can_pad) ==> r,
            old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
    {
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
            self.recovery.lemma_wf();
        }
        let total = self.sent_i.inflight_len() as u64 + self.sent_h.inflight_len() as u64
            + self.sent_1.inflight_len() as u64;
        let rec_ok = self.rec_room(k, Tracked(bud));
        !(matches!(k, PacketKind::Initial) && !can_pad) && self.recovery.can_send(total) && rec_ok
    }

    /// The packet's leading frames: the ACK (`start_frames`), and with `probe` a PING after it, for which one byte of
    /// `room` was kept back. `r.2` frames come before the ack-eliciting ones; `r.1` bytes are left.
    fn ping_start(&self, k: PacketKind, room: usize, probe: bool, now: u64) -> (r: (Vec<Frame>, usize, usize))
        requires
            self.wf(),
            probe ==> room >= 1,
        ensures
            r.2 <= 1,
            r.2 <= r.0@.len(),
            tx_frames(frames_view(r.0@), k, r.2 as int, r.1 as nat, room as nat),
            forall|i: int| 0 <= i < r.2 ==> !ack_eliciting(spec_frame_type(#[trigger] frames_view(r.0@)[i])),
            r.2 == 1 ==> frames_view(r.0@)[0] is Ack,
            ack_ok(frames_view(r.0@), self.recv(k)),
            frame_pieces(frames_view(r.0@)) == Multiset::<PieceKey>::empty(),
            r.0@.len() == r.2 + (if probe { 1int } else { 0int }),
            !probe && self.recv(k).has_new_spec() && self.recv(k).full_ack_fits(now, self.local_tp.ack_delay_exponent, room as int)
                ==> r.2 == 1,
    {
        let (mut fs, mut left) = if probe {
            let (f, l) = self.start_frames(k, room - 1, now);
            (f, l + 1)
        } else {
            self.start_frames(k, room, now)
        };
        let n = fs.len();
        let ghost sf0 = frames_view(fs@);
        proof {
            lemma_frame_pieces_none(sf0);
        }
        if probe {
            proof {
                wire::varint::lemma_serialize_bytes::<true>(crate::codes::FRAME_PING);
                assert(spec_frame_bytes(SpecFrame::Ping).len() == 1);
            }
            let placed = try_place(Frame::Ping, &mut left, &mut fs, Ghost(k), Ghost(n as int), Ghost(room as nat));
            proof {
                assert(placed);
                lemma_ack_ok_extends(sf0, frames_view(fs@), self.recv(k), k, room as nat);
            }
        }
        (fs, left, n)
    }

    /// A packet's frames for space `k` on the budgeted chain: the ACK, then, if the packet may elicit
    /// (`may_elicit_b`), the owed probe's PING (`ping_start`) and the space's other frames (`collect_others_b`).
    /// `r.1` frames come before the ack-eliciting ones.
    #[verifier::spinoff_prover]
    pub(super) fn frames_b(&mut self, k: PacketKind, room: usize, can_pad: bool, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Vec<Frame>, usize))
        requires
            old(self).wf(),
            old(self).polled@.len() == 0,
            room <= MAX_DATAGRAM,
            old(self).settled(),
            old(bud).n() >= c_tx_col(k),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            r.1 <= 1,
            r.1 <= r.0@.len(),
            tx_frames(frames_view(r.0@), k, r.1 as int, 0, room as nat),
            forall|i: int| 0 <= i < r.1 ==> !ack_eliciting(spec_frame_type(#[trigger] frames_view(r.0@)[i])),
            r.1 == 1 ==> frames_view(r.0@)[0] is Ack,
            ack_ok(frames_view(r.0@), old(self).recv(k)),
            in_tail(final(self).polled@, frames_view(r.0@), r.1 as int),
            !(k is OneRtt) ==> final(self).polled == old(self).polled,
            pend_kept_but(pend_empty(), final(self).pend@, k),
            pend_of(final(self).pend@, k) == frame_pieces(frames_view(r.0@)),
            r.0@.len() == r.1 ==> frame_pieces(frames_view(r.0@)) == Multiset::<PieceKey>::empty(),
            r.0@.len() > r.1 ==> old(self).inflight_total() < MAX_INFLIGHT && old(self).rec_room_ok(k) && (k is Initial
                ==> can_pad),
            // §13.2.1: an ACK that fits goes in, or the packet elicits anyway.
            old(self).recv(k).has_new_spec() && old(self).recv(k).full_ack_fits(now, old(self).local_tp.ack_delay_exponent, room as int)
                ==> r.1 == 1 || r.0@.len() > r.1,
            // QC6CUT5-R1: an owed probe with a record slot and a byte of room goes out.
            old(self).probe_owed_spec(k) && old(self).rs_view()->0.records_total < crate::api::recovery::MAX_RECORDS
                && room >= 1 && (k is Initial ==> can_pad) ==> r.0@.len() > r.1,
            old(bud).n() - final(bud).n() <= c_tx_col(k),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof {
            reveal(Connection::tx_frame);
            // N8: an owed probe's space is live (`rec_inv`), so `rec_room_ok`'s generation conjunct holds.
            reveal(parts::wf_parts);
            reveal(parts::wf_pn);
            if self.rs is Some {
                self.rs->0.lemma_wf();
                assert(0 <= crate::api::recovery::sp(k) < 3);
            }
        }
        let may_elicit = self.may_elicit_b(k, can_pad, Tracked(bud));
        let probe = may_elicit && room >= 1 && self.probe_owed(k);
        let (mut fs, left, n) = self.ping_start(k, room, probe, now);
        let ghost sf1 = frames_view(fs@);
        proof {
            Connection::lemma_stx_cut(*old(self), *self);
            lemma_pend_settled(self.pend@, k);
        }
        if may_elicit {
            self.collect_others_b(k, left, &mut fs, Ghost(room as nat), Tracked(bud));
            proof {
                lemma_tracks_from_empty(sf1, frames_view(fs@), pend_of(self.pend@, k));
                lemma_ack_ok_extends(sf1, frames_view(fs@), old(self).recv(k), k, room as nat);
                lemma_in_tail_lower(self.polled@, frames_view(fs@), sf1.len() as int, n as int);
                if fs@.len() == sf1.len() {
                    assert(frames_view(fs@) =~= sf1);
                }
            }
        }
        (fs, n)
    }
}

} // verus!
