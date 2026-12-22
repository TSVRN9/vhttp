//! QC6CUT5-R1 (O2): an owed probe goes out. A packet's frames on the budgeted chain (`frames_b`, split from
//! `collect_frames_b`): its ACK, then, when the packet may elicit and space `k` owes a probe, a PING first, for which one
//! byte was kept back from the ACK (RFC 9002 §6.2.4: a probe carries an ack-eliciting frame, PING when nothing else is
//! sent; quinn and ngtcp2 add a PING to a probe with no data), then the space's other frames.
use super::*;

verus! {

/// HANDSHAKE_DONE is one of `fs`.
#[verifier::opaque]
pub open spec fn has_done(fs: Seq<SpecFrame>) -> bool {
    exists|i: int| 0 <= i < fs.len() && #[trigger] fs[i] is HandshakeDone
}

/// A 1-RTT packet of `ps` carries HANDSHAKE_DONE.
#[verifier::opaque]
pub open spec fn done_in(ps: Seq<SpecOutPacket>) -> bool {
    exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt && has_done(ps[i].frames)
}

/// The recovery's backlog holds a record an ACK acknowledged (RFC 9002 A.7), not yet reported.
pub open spec fn acked_waiting(v: Option<crate::api_spec::conn_api::SpecRecovery>) -> bool {
    v matches Some(v) && exists|i: int| 0 <= i < v.backlog.len() && !(#[trigger] v.backlog[i]).lost
}

/// A frame of `a` is one of any `b` that extends it.
pub(super) proof fn lemma_done_extends(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    requires
        extends(a, b),
    ensures
        has_done(a) ==> has_done(b),
{
    reveal(has_done);
    if has_done(a) {
        let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] is HandshakeDone;
        assert(b[i] == a[i]);
    }
}

pub(super) proof fn lemma_done_push(ps: Seq<SpecOutPacket>, p: SpecOutPacket)
    ensures
        done_in(ps) || (p.kind is OneRtt && has_done(p.frames)) ==> done_in(ps.push(p)),
{
    reveal(done_in);
    if done_in(ps) {
        let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt && has_done(ps[i].frames);
        assert(ps.push(p)[i] == ps[i]);
    }
    assert(ps.push(p)[ps.len() as int] == p);
}

/// Packets of the same kinds and frames (padding aside) carry HANDSHAKE_DONE alike.
pub(super) proof fn lemma_done_same(a: Seq<SpecOutPacket>, b: Seq<SpecOutPacket>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).kind == b[i].kind && a[i].frames == b[i].frames,
    ensures
        done_in(a) ==> done_in(b),
{
    reveal(done_in);
    if done_in(a) {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).kind is OneRtt && has_done(a[i].frames);
        assert(b[i].kind == a[i].kind);
    }
}

/// HANDSHAKE_DONE elicits an ACK (RFC 9000 §13.2.1): a packet without an ack-eliciting frame has none.
pub(super) proof fn lemma_done_elicits(fs: Seq<SpecFrame>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !ack_eliciting(spec_frame_type(#[trigger] fs[i])),
    ensures
        !has_done(fs),
{
    reveal(has_done);
}

/// At most an ACK, which is no HANDSHAKE_DONE, and what it leaves of `room`.
proof fn lemma_start_ok(a: Seq<SpecFrame>, k: PacketKind, left: nat, room: nat)
    requires
        tx_frames(a, k, a.len() as int, left, room),
        a.len() <= 1,
        a.len() == 1 ==> a[0] is Ack,
    ensures
        hd_ok(a, false),
        left <= room,
{
}

/// `tx_frames` with less left, or more room.
proof fn lemma_tx_slack(a: Seq<SpecFrame>, k: PacketKind, base: int, left: nat, room: nat, left2: nat, room2: nat)
    requires
        tx_frames(a, k, base, left, room),
        left2 + room <= left + room2,
    ensures
        tx_frames(a, k, base, left2, room2),
{
}

/// A PING after the frames `a` is no HANDSHAKE_DONE.
proof fn lemma_ping_hd(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    requires
        hd_ok(a, false),
        extends(a, b),
        b.len() == a.len() + 1,
        b.last() == SpecFrame::Ping,
    ensures
        hd_ok(b, false),
{
    assert forall|i: int| 0 <= i < b.len() implies !(#[trigger] b[i] is HandshakeDone) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        }
    }
}

impl Connection {
    /// QC6CUT5-R1: an owed probe of space `k` fits the datagram the next `poll_transmit` builds: the space is live with
    /// a packet number left (§12.3), the active path's MTU did not fail, its amplification budget leaves a byte of
    /// frames after the packet's overhead, and an Initial can be padded to 1200 bytes (§14.1).
    pub open(super) spec fn probe_fits(&self, k: PacketKind) -> bool {
        &&& self.live(k)
        &&& self.sent(k).next_pn_spec() < pn_cap(k)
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

    /// ruling POLLC-R1: an owed stream frame fits the datagram the next `poll_transmit` builds: 1-RTT packets may be sent
    /// (`tx_open`, before the handshake completes too), with a packet number left (§12.3), the active path's MTU not
    /// failed, a record slot with the window's room (`rec_room_ok`), and room at the active path's budget for the largest ACK, a PING and `POLL_MIN` bytes (in which
    /// `Streams::poll_frames` always sends an owed frame).
    pub open(super) spec fn stream_fits(&self) -> bool {
        &&& self.tx_open()
        &&& self.sent(PacketKind::OneRtt).next_pn_spec() < PN_MAX
        &&& !self.paths.mtu_failed_spec(self.paths.active_spec())
        &&& self.rec_room_ok(PacketKind::OneRtt)
        &&& self.room_spec(PacketKind::OneRtt, self.left_for_ack() as nat) matches Some(r) && r >= FULL_ACK_LEN + 1
            + crate::streams::POLL_MIN
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
    //# The server MUST send a HANDSHAKE_DONE
    //# frame as soon as the handshake is complete.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-3.1
    //# From any state that is one of "Ready", "Send", or "Data Sent", an
    //# application can signal that it wishes to abandon transmission of
    //# stream data.  Alternatively, an endpoint might receive a STOP_SENDING
    //# frame from its peer.  In either case, the endpoint sends a
    //# RESET_STREAM frame, which causes the stream to enter the "Reset Sent"
    //# state.
    /// ruling POLLC-R1: a `poll_transmit` that sends nothing leaves no owed stream frame that fits: no MAX_DATA,
    /// MAX_STREAMS, RESET_STREAM, STOP_SENDING or MAX_STREAM_DATA pending, no lost STREAM range or lone FIN, and no new
    /// STREAM bytes within their stream's credit while the connection's is at least `FLOOR` (`Streams::tx_clear`; RFC
    /// 9000 §3.1, §3.5, §4, §13.3). Nor, on the same condition, an owed HANDSHAKE_DONE (`out_clear`).
    pub open(super) spec fn streams_out(&self) -> bool {
        self.lc.phase_spec() is Open && self.stream_fits() ==> self.out_clear()
    }

    /// Nothing the streams owe is left (`Streams::tx_clear`), nor, once the handshake is complete, a HANDSHAKE_DONE.
    pub open(super) spec fn out_clear(&self) -> bool {
        &&& self.streams matches Some(s) ==> s.tx_clear()
        &&& self.complete ==> !(self.hs_done is Pending)
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
    //# The server MUST send a HANDSHAKE_DONE
    //# frame as soon as the handshake is complete.
    /// HANDSHAKE_DONE's state from `o`: as it was, or no longer owed because it is sent (`sent`).
    pub open(super) spec fn done_by(&self, o: Connection, sent: bool) -> bool {
        self.hs_done == o.hs_done || (o.hs_done is Pending && self.hs_done is Sent && sent)
    }

    /// HANDSHAKE_DONE's state from `o` across a recovery pump step: owed or acknowledged as it was, or its record was
    /// reported: lost, so it is owed again, or acknowledged, by a record `o`'s backlog held as acknowledged.
    pub open(super) spec fn done_pumped(&self, o: Connection) -> bool {
        ||| self.hs_done == o.hs_done
        ||| self.hs_done is Pending && !(o.hs_done is Acked)
        // The send-only level opened (half_rtt.rs): nothing owed before or after.
        ||| self.hs_done is Early && o.hs_done is No
        ||| self.hs_done is Acked && acked_waiting(o.rs_view())
    }

    /// HANDSHAKE_DONE's state from `o` across a `poll_transmit` that sent `d`: `done_pumped`, or sent in `d`.
    pub open(super) spec fn done_polled(&self, o: Connection, d: SpecOutDatagram) -> bool {
        ||| self.done_pumped(o)
        ||| self.hs_done is Sent && !(o.hs_done is Acked) && done_in(d.packets)
    }

    /// `tx_kept` keeps `stream_fits`.
    pub(super) proof fn lemma_stream_fits_kept(&self, o: Connection)
        requires
            self.tx_kept(o),
        ensures
            self.stream_fits() == o.stream_fits(),
    {
        self.lemma_probe_kept(o);
        assert(self.probe_fits(PacketKind::OneRtt) == o.probe_fits(PacketKind::OneRtt));
        assert(self.header_bytes_spec(PacketKind::OneRtt) == o.header_bytes_spec(PacketKind::OneRtt));
        self.lemma_tx_kept(o);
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
        assert(self.rs.view() == o.rs.view());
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
                    let v = o.rs.view();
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

    /// The packet may carry ack-eliciting frames: §14.1's padding (`can_pad` for an Initial), and `rs`'s record slot
    /// with the window's room or an owed probe (`room_after`, `n` packets of the datagram to record first).
    fn may_elicit_b(&self, k: PacketKind, can_pad: bool, n: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            n <= 3,
            old(bud).n() >= crate::api::cost::x_rec(0),
        ensures
            r == (!(k is Initial && !can_pad) && self.room_after(k, n as nat)),
            old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
    {
        let rec_ok = self.rec_room(k, n, Tracked(bud));
        !(matches!(k, PacketKind::Initial) && !can_pad) && rec_ok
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
            hd_ok(frames_view(r.0@), false),
            // An ACK and a PING.
            forall|w: Seq<u8>| #[trigger] crypto_in(frames_view(r.0@), w),
            r.0@.len() == r.2 + (if probe { 1int } else { 0int }),
            !probe && self.recv(k).has_new_spec() && self.recv(k).full_ack_fits(now, self.local_tp.ack_delay_exponent, room as int)
                ==> r.2 == 1,
            // ruling POLLC-R1: the ACK and the PING take at most `FULL_ACK_LEN + 1` bytes.
            r.1 + FULL_ACK_LEN + 1 >= room,
    {
        hide(Connection::wf);
        hide(tx_frames);
        hide(ack_ok);
        hide(hd_ok);
        let (mut fs, mut left) = if probe {
            let (f, l) = self.start_frames(k, room - 1, now);
            proof {
                lemma_start_ok(frames_view(f@), k, l as nat, (room - 1) as nat);
                lemma_tx_slack(frames_view(f@), k, f@.len() as int, l as nat, (room - 1) as nat, (l + 1) as nat, room as nat);
            }
            (f, l + 1)
        } else {
            let (f, l) = self.start_frames(k, room, now);
            proof {
                lemma_start_ok(frames_view(f@), k, l as nat, room as nat);
            }
            (f, l)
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
                lemma_tx_slack(frames_view(fs@), k, n as int, left as nat, room as nat, 0, room as nat);
                lemma_ack_ok_extends(sf0, frames_view(fs@), self.recv(k), k, room as nat);
                assert(frames_view(fs@).last() == fs@.last()@);
                lemma_ping_hd(sf0, frames_view(fs@));
            }
        }
        proof {
            let sf = frames_view(fs@);
            assert forall|i: int| 0 <= i < sf.len() implies !(#[trigger] sf[i] is Crypto) by {
                if i < sf0.len() {
                    assert(sf[i] == sf0[i]);
                }
            }
        }
        (fs, left, n)
    }

    /// A packet's frames for space `k` on the budgeted chain: the ACK, then, if the packet may elicit
    /// (`may_elicit_b`), the owed probe's PING (`ping_start`) and the space's other frames (`collect_others_b`).
    /// `r.1` frames come before the ack-eliciting ones.
    #[verifier::spinoff_prover]
    pub(super) fn frames_b(&mut self, k: PacketKind, room: usize, can_pad: bool, m: u64, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Vec<Frame>, usize))
        requires
            old(self).wf(),
            old(self).polled@.len() == 0,
            room <= MAX_DATAGRAM,
            pend_of(old(self).pend@, k) == Multiset::<PieceKey>::empty(),
            m <= 3,
            old(bud).n() >= c_tx_col(k),
        ensures
            final(self).done_by(*old(self), k is OneRtt && has_done(frames_view(r.0@))),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            r.1 <= 1,
            r.1 <= r.0@.len(),
            tx_frames(frames_view(r.0@), k, r.1 as int, 0, room as nat),
            forall|i: int| 0 <= i < r.1 ==> !ack_eliciting(spec_frame_type(#[trigger] frames_view(r.0@)[i])),
            r.1 == 1 ==> frames_view(r.0@)[0] is Ack,
            hd_ok(frames_view(r.0@), old(self).complete),
            old(self).crypto_sent_ok(frames_view(r.0@), k),
            ack_ok(frames_view(r.0@), old(self).recv(k)),
            in_tail(final(self).polled@, frames_view(r.0@), r.1 as int),
            !(k is OneRtt) ==> final(self).polled == old(self).polled,
            pend_kept_but(old(self).pend@, final(self).pend@, k),
            pend_of(final(self).pend@, k) == frame_pieces(frames_view(r.0@)),
            r.0@.len() == r.1 ==> frame_pieces(frames_view(r.0@)) == Multiset::<PieceKey>::empty(),
            r.0@.len() > r.1 ==> old(self).room_after(k, m as nat) && (k is Initial
                ==> can_pad),
            // §13.2.1: an ACK that fits goes in, or the packet elicits anyway.
            old(self).recv(k).has_new_spec() && old(self).recv(k).full_ack_fits(now, old(self).local_tp.ack_delay_exponent, room as int)
                ==> r.1 == 1 || r.0@.len() > r.1,
            // QC6CUT5-R1: an owed probe of a live space with a record slot and a byte of room goes out.
            old(self).live(k) && old(self).probe_owed_spec(k) && old(self).rs_view()->0.records_total + m < crate::api::recovery::MAX_RECORDS
                && room >= 1 && (k is Initial ==> can_pad) ==> r.0@.len() > r.1,
            old(bud).n() - final(bud).n() <= c_tx_col(k),
            Connection::streams_tx(*old(self), *final(self)),
            // ruling POLLC-R1: a 1-RTT packet that may elicit, with room for the ACK, a PING and `POLL_MIN` bytes,
            // and no ack-eliciting frame, had a stream poll that found nothing owed.
            k is OneRtt && old(self).room_after(k, m as nat) && room >= FULL_ACK_LEN + 1 + crate::streams::POLL_MIN && r.0@.len()
                == r.1 ==> final(self).out_clear(),
    {
        proof {
            reveal(Connection::tx_frame);
            // N8: an owed probe's space is live (`rec_inv`), so `rec_room_ok`'s generation conjunct holds.
            reveal(parts::wf_parts);
            reveal(parts::wf_pn);
            self.rs.lemma_wf();
            assert(0 <= crate::api::recovery::sp(k) < 3);
        }
        let may_elicit = self.may_elicit_b(k, can_pad, m, Tracked(bud));
        let probe = may_elicit && room >= 1 && self.probe_owed(k);
        let (mut fs, left, n) = self.ping_start(k, room, probe, now);
        let ghost sf1 = frames_view(fs@);
        proof {
            Connection::lemma_stx_cut(*old(self), *self);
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
