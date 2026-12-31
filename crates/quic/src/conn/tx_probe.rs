//! QC6CUT5-R1 (O2): an owed probe goes out. A packet's frames on the budgeted chain (`frames_b`, split from
//! `collect_frames_b`): its ACK, then, when the packet may elicit and space `k` owes a probe, a PING first, for which one
//! byte was kept back from the ACK (RFC 9002 §6.2.4: a probe carries an ack-eliciting frame, PING when nothing else is
//! sent; quinn and ngtcp2 add a PING to a probe with no data), then the space's other frames.
use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{frame_push, lemma_sized, m_frames, scratch, sized, start};

verus! {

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

/// The probe's PING after a packet's leading ACK `fs`, in the byte kept back: `l` bytes of `room - 1` were left.
#[verifier::spinoff_prover]
fn place_ping(fs: &mut Vec<Frame>, l: usize, k: PacketKind, Ghost(r): Ghost<RecvPns>, Ghost(t): Ghost<crate::api_spec::crypto_log::SpecTlsOut>, Ghost(room): Ghost<nat>, Tracked(bud): Tracked<&mut Budget>) -> (left: usize)
    requires
        l < usize::MAX,
        room >= 1,
        tx_frames(frames_view(old(fs)@), k, old(fs)@.len() as int, l as nat, (room - 1) as nat),
        old(fs)@.len() <= 1,
        ack_ok(frames_view(old(fs)@), r),
        no_stream(frames_view(old(fs)@)),
        hd_ok(frames_view(old(fs)@), false),
        old(fs)@.len() == 1 ==> frames_view(old(fs)@)[0] is Ack,
        forall|i: int| 0 <= i < old(fs)@.len() ==> !ack_eliciting(spec_frame_type(#[trigger] frames_view(old(fs)@)[i])),
    ensures
        final(bud).asked() <= old(bud).asked() + scratch(1) + frame_push(),
        final(bud).n() == old(bud).n(),
        left == l,
        tx_frames(frames_view(final(fs)@), k, old(fs)@.len() as int, left as nat, room),
        extends(frames_view(old(fs)@), frames_view(final(fs)@)),
        final(fs)@.len() == old(fs)@.len() + 1,
        frame_pieces(frames_view(final(fs)@)) == Multiset::<PieceKey>::empty(),
        crypto_of(frames_view(final(fs)@), k, t),
        old(fs)@.len() == 1 ==> frames_view(final(fs)@)[0] is Ack,
        frames_view(final(fs)@).last() is Ping,
        forall|i: int| 0 <= i < old(fs)@.len() ==> !ack_eliciting(spec_frame_type(#[trigger] frames_view(final(fs)@)[i])),
        ack_ok(frames_view(final(fs)@), r),
        no_stream(frames_view(final(fs)@)),
        plain_frames(frames_view(final(fs)@)),
        no_new_id(frames_view(final(fs)@)),
        hd_ok(frames_view(final(fs)@), false),
        forall|g: Seq<Seq<u8>>| #[trigger] frames_drawn(g, frames_view(final(fs)@)),
{
    let mut left = l + 1;
    let ghost sf0 = frames_view(fs@);
    proof {
        wire::varint::lemma_serialize_bytes::<true>(crate::codes::FRAME_PING);
        assert(spec_frame_bytes(SpecFrame::Ping).len() == 1);
    }
    let placed = try_place(Frame::Ping, &mut left, fs, Ghost(k), Ghost(old(fs)@.len() as int), Ghost(room), Tracked(bud));
    proof {
        assert(placed);
        lemma_ack_ok_extends(sf0, frames_view(fs@), r, k, room);
        lemma_frame_pieces_none(sf0);
        assert(frames_view(fs@) =~= sf0.push(SpecFrame::Ping));
        lemma_ping_hd(sf0, frames_view(fs@));
        lemma_plain_start(sf0, frames_view(fs@));
        assert forall|i: int| 0 <= i < sf0.len() implies frames_view(fs@)[i] == #[trigger] sf0[i] by {}
    }
    left
}

impl Connection {
    /// QC6CUT5-R1: an owed probe of space `k` fits the datagram the next `poll_transmit` builds: the space is live with
    /// a packet number left (§12.3), the active path's MTU did not fail, its amplification budget leaves a byte of
    /// frames after the packet's overhead, TLS gave the keys to seal it with (`hs_keyed`), and an Initial can be padded to 1200 bytes (§14.1).
    pub open(super) spec fn probe_fits(&self, k: PacketKind) -> bool {
        &&& self.live(k)
        &&& k is Handshake ==> self.hs_keyed()
        &&& self.sent(k).next_pn_spec() < pn_end(k)
        &&& !self.paths.mtu_failed_spec(self.paths.active_spec())
        &&& self.room_spec(k, self.left_for_ack() as nat) matches Some(r) && r >= 1
        &&& k is Initial ==> self.left_for_ack() >= MIN_INITIAL_DATAGRAM
    }

    /// Space `k` owes a probe on the budgeted chain (`rs`'s `probes_owed`, D7).
    pub open(super) spec fn probe_owed_spec(&self, k: PacketKind) -> bool {
        self.rs_view() matches Some(v) && v.probes_owed[crate::api::recovery::sp(k)] > 0
    }

    /// Space `k` owes a probe that fits.
    pub open(super) spec fn probe_goes(&self, k: PacketKind) -> bool {
        self.probe_fits(k) && self.probe_owed_spec(k)
    }

    /// The next `poll_transmit` sends a probe, given a record slot for it: one owed fits, and no space in use is out of
    /// packet numbers, which would end the connection without a word (§12.3).
    pub open(super) spec fn probe_due(&self) -> bool {
        &&& self.lc.phase_spec() is Open
        &&& self.nums_left()
        &&& self.probe_goes(PacketKind::Initial) || self.probe_goes(PacketKind::Handshake) || self.probe_goes(PacketKind::OneRtt)
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
    //# When a PTO timer expires, a sender MUST send at least one ack-
    //# eliciting packet in the packet number space as a probe.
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

    /// The client's connection IDs, and the retirements owed for them.
    pub open(super) spec fn peer_ids(&self) -> PeerCids {
        self.peer_cids
    }

    /// Our connection IDs, and those owed to the client.
    pub open(super) spec fn local_ids(&self) -> LocalCids {
        self.local_cids
    }

    /// HANDSHAKE_DONE's state.
    pub open(super) spec fn done_state(&self) -> HsDone {
        self.hs_done
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
    //# The server MUST send a HANDSHAKE_DONE
    //# frame as soon as the handshake is complete.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
    //# An endpoint that receives a NEW_CONNECTION_ID frame with a sequence
    //# number smaller than the Retire Prior To field of a previously
    //# received NEW_CONNECTION_ID frame MUST send a corresponding
    //# RETIRE_CONNECTION_ID frame that retires the newly received connection
    //# ID, unless it has already done so for that sequence number.
    /// No owed HANDSHAKE_DONE, no NEW_CONNECTION_ID or RETIRE_CONNECTION_ID in its queue, and no owed stream frame
    /// (`Streams::tx_clear`): what a `poll_transmit` that sends nothing leaves when a 1-RTT packet fits (`streams_out`).
    pub open(super) spec fn owed_clear(&self) -> bool {
        &&& self.complete ==> !(self.hs_done is Pending) && crate::cid::cids_clear(self.local_cids, self.peer_cids)
        &&& self.streams matches Some(s) ==> s.tx_clear()
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-3.1
    //# From any state that is one of "Ready", "Send", or "Data Sent", an
    //# application can signal that it wishes to abandon transmission of
    //# stream data.  Alternatively, an endpoint might receive a STOP_SENDING
    //# frame from its peer.  In either case, the endpoint sends a
    //# RESET_STREAM frame, which causes the stream to enter the "Reset Sent"
    //# state.
    /// ruling POLLC-R1: a `poll_transmit` that sends nothing leaves no owed HANDSHAKE_DONE (RFC 9001
    /// §4.1.2, RFC 9000 §13.3) and no owed stream frame that fits: no MAX_DATA,
    /// MAX_STREAMS, RESET_STREAM, STOP_SENDING or MAX_STREAM_DATA pending, no lost STREAM range or lone FIN, and no new
    /// STREAM bytes within their stream's credit while the connection's is at least `FLOOR` (`Streams::tx_clear`; RFC
    /// 9000 §3.1, §3.5, §4, §13.3). Nor, on the same condition, an owed
    /// HANDSHAKE_DONE, NEW_CONNECTION_ID or RETIRE_CONNECTION_ID (`owed_clear`).
    pub open(super) spec fn streams_out(&self) -> bool {
        self.lc.phase_spec() is Open && self.stream_fits() ==> self.owed_clear()
    }

    /// Both CRYPTO send contexts are `o`'s.
    pub open(super) spec fn ctxs_same(&self, o: Connection) -> bool {
        self.ctx_i == o.ctx_i && self.ctx_h == o.ctx_h
    }

    /// Level `k` owes the peer handshake bytes a packet may carry now: a lost range, bytes never sent (`dat_due_spec`: the cap
    /// on ranges and the slots for short pieces let them go), or any of the two while nothing of the level is in flight.
    pub open(super) spec fn crypto_due(&self, k: PacketKind) -> bool {
        match k {
            PacketKind::Initial => ctx_due(self.ctx_i),
            PacketKind::Handshake => ctx_due(self.ctx_h),
            PacketKind::OneRtt => false,
        }
    }

    /// A CRYPTO frame of level `k` fits the datagram the next `poll_transmit` builds: `stream_fits`'s conditions, and for an
    /// Initial §14.1's 1200 bytes.
    pub open(super) spec fn crypto_fits(&self, k: PacketKind) -> bool {
        &&& self.live(k)
        &&& !self.paths.mtu_failed_spec(self.paths.active_spec())
        &&& self.rec_room_for(k, false)
        &&& self.room_spec(k, self.left_for_ack() as nat) matches Some(r) && r >= FULL_ACK_LEN + 1 + crate::streams::POLL_MIN
        &&& k is Initial ==> self.left_for_ack() >= MIN_INITIAL_DATAGRAM
    }

    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.1
    //# In all handshakes, the server MUST send the EncryptedExtensions
    //# message immediately after the ServerHello message.
    /// A `poll_transmit` that sends nothing leaves no CRYPTO byte that is lost or was never sent and could go: the flight TLS
    /// handed over leaves as fast as §8.1's budget, the window and the padding rule let it (RFC 9000 §13.3).
    pub open(super) spec fn crypto_out(&self) -> bool {
        self.lc.phase_spec() is Open ==> forall|k: PacketKind| #[trigger] self.crypto_fits(k) ==> !self.crypto_due(k)
    }

    /// `tx_kept` keeps `crypto_fits`.
    pub(super) proof fn lemma_crypto_fits_kept(&self, o: Connection)
        requires
            self.tx_kept(o),
        ensures
            forall|k: PacketKind| #[trigger] self.crypto_fits(k) == o.crypto_fits(k),
    {
        self.lemma_probe_kept(o);
        self.lemma_tx_kept(o);
        assert forall|k: PacketKind| #[trigger] self.crypto_fits(k) == o.crypto_fits(k) by {
            assert(self.probe_fits(k) == o.probe_fits(k));
            assert(self.header_bytes_spec(k) == o.header_bytes_spec(k));
        }
    }

    /// `tx_kept` keeps `stream_fits`, while HANDSHAKE_DONE is where it was.
    pub(super) proof fn lemma_stream_fits_kept(&self, o: Connection)
        requires
            self.tx_kept(o),
            self.hs_done == o.hs_done,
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

    /// With numbers left in every space, no space in use is out of them.
    pub(super) proof fn lemma_nums_no_out(&self)
        requires
            self.nums_left(),
        ensures
            !self.no_pn_left(),
    {
        assert forall|k: PacketKind| #[trigger] self.tx_live(k) implies !self.no_pn(k) by {}
    }

    /// A probe that is to go, with a datagram's record slots free, is ready.
    pub(super) proof fn lemma_due_ready(&self)
        requires
            !self.room_short(),
        ensures
            self.probe_due() ==> self.probe_ready(PacketKind::Initial) || self.probe_ready(PacketKind::Handshake)
                || self.probe_ready(PacketKind::OneRtt),
    {
    }

    /// `tx_kept` keeps every probe's readiness and `room_short`.
    pub(super) proof fn lemma_probe_kept(&self, o: Connection)
        requires
            self.tx_kept(o),
        ensures
            forall|k: PacketKind| #[trigger] self.probe_ready(k) == o.probe_ready(k),
            forall|k: PacketKind| #[trigger] self.probe_fits(k) == o.probe_fits(k),
            forall|k: PacketKind| #[trigger] self.probe_owed_spec(k) == o.probe_owed_spec(k),
            self.nums_left() == o.nums_left(),
            self.probe_due() == o.probe_due(),
            self.room_short() == o.room_short(),
            self.left_for_ack() == o.left_for_ack(),
    {
        self.lemma_tx_kept(o);
        assert(self.hs_keyed() == o.hs_keyed()) by { reveal(Connection::hs_keyed); }
        assert forall|k: PacketKind| #[trigger] self.probe_fits(k) == o.probe_fits(k) by {
            assert(self.header_bytes_spec(k) == o.header_bytes_spec(k));
        }
        assert(self.rs.view() == o.rs.view());
        assert forall|k: PacketKind| #[trigger] self.no_pn(k) == o.no_pn(k) by {
            reveal(Connection::no_pn);
            assert(self.sent(k) == o.sent(k));
        }
        assert(self.nums_left() == o.nums_left()) by {
            if self.nums_left() {
                assert forall|k: PacketKind| #[trigger] o.no_pn(k) implies !o.live(k) && !(k is OneRtt) by {
                    assert(self.no_pn(k) && self.live(k) == o.live(k));
                }
            }
            if o.nums_left() {
                assert forall|k: PacketKind| #[trigger] self.no_pn(k) implies !self.live(k) && !(k is OneRtt) by {
                    assert(o.no_pn(k) && self.live(k) == o.live(k));
                }
            }
        }
    }

    /// No ready probe and room for one in `o`, the same in `c`: `c` sent every probe that fits.
    pub(super) proof fn lemma_probes_out(c: Connection, o: Connection)
        requires
            c.tx_kept(o),
            o.nums_left(),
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
                    assert(o.probe_goes(k));
                    assert(o.probe_due()) by {
                        match k {
                            PacketKind::Initial => {},
                            PacketKind::Handshake => {},
                            PacketKind::OneRtt => {},
                        }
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
            final(bud).asked() <= old(bud).asked(),
            r == (!(k is Initial && !can_pad) && self.room_after(k, n as nat)),
            old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
    {
        let rec_ok = self.rec_room(k, n, Tracked(bud));
        !(matches!(k, PacketKind::Initial) && !can_pad) && rec_ok
    }

    /// The packet's leading frames: the ACK (`start_frames`), and with `probe` a PING after it, for which one byte of
    /// `room` was kept back. `r.2` frames come before the ack-eliciting ones; `r.1` bytes are left.
    #[verifier::spinoff_prover]
    fn ping_start(&self, k: PacketKind, room: usize, probe: bool, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Vec<Frame>, usize, usize))
        requires
            self.wf(),
            probe ==> room >= 1,
        ensures
            final(bud).asked() <= old(bud).asked() + start(),
            final(bud).n() == old(bud).n(),
            r.2 <= 1,
            r.2 <= r.0@.len(),
            !probe ==> r.0@.len() == r.2,
            tx_frames(frames_view(r.0@), k, r.2 as int, r.1 as nat, room as nat),
            forall|i: int| 0 <= i < r.2 ==> !ack_eliciting(spec_frame_type(#[trigger] frames_view(r.0@)[i])),
            r.2 == 1 ==> frames_view(r.0@)[0] is Ack,
            ack_ok(frames_view(r.0@), self.recv(k)),
            frames_timed(frames_view(r.0@), self.recv(k).heard(), now, self.local_tp@.ack_delay_exponent),
            no_stream(frames_view(r.0@)),
            frames_drawn(self.issued_g@, frames_view(r.0@)),
            plain_frames(frames_view(r.0@)),
            no_new_id(frames_view(r.0@)),
            frames_retire(frames_view(r.0@), self.peer_cids),
            frame_pieces(frames_view(r.0@)) == Multiset::<PieceKey>::empty(),
            hd_ok(frames_view(r.0@), false),
            crypto_of(frames_view(r.0@), k, self.tls_out@),
            r.0@.len() == r.2 + (if probe { 1int } else { 0int }),
            !probe && self.recv(k).has_new_spec() && self.recv(k).full_ack_fits(now, self.local_tp.ack_delay_exponent, room as int)
                ==> r.2 == 1,
            // ruling POLLC-R1: the ACK and the PING take at most `FULL_ACK_LEN + 1` bytes.
            r.1 + FULL_ACK_LEN + 1 >= room,
    {
        if !probe {
            let (fs, left) = self.start_frames(k, room, now, Tracked(bud));
            proof {
                lemma_frame_pieces_none(frames_view(fs@));
                lemma_plain_start(frames_view(fs@), frames_view(fs@));
                lemma_lead_retire(frames_view(fs@), frames_view(fs@), self.peer_cids);
            }
            let n = fs.len();
            return (fs, left, n);
        }
        let (mut fs, l) = self.start_frames(k, room - 1, now, Tracked(bud));
        let ghost sf0 = frames_view(fs@);
        let n = fs.len();
        let left = place_ping(&mut fs, l, k, Ghost(self.recv(k)), Ghost(self.tls_out@), Ghost(room as nat), Tracked(bud));
        proof {
            lemma_lead_retire(sf0, frames_view(fs@), self.peer_cids);
            crate::api_spec::acks::lemma_timed_extends(sf0, frames_view(fs@), self.recv(k).heard(), now, self.local_tp@.ack_delay_exponent);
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
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            room <= MAX_DATAGRAM,
            pend_of(old(self).pend@, k) == Multiset::<PieceKey>::empty(),
            m <= 3,
            old(bud).n() >= c_tx_col(k),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + m_frames(k),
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
            ack_ok(frames_view(r.0@), old(self).recv(k)),
            frames_timed(frames_view(r.0@), old(self).recv(k).heard(), now, old(self).local_tp@.ack_delay_exponent),
            frames_written(old(self).streams, frames_view(r.0@)),
            frames_drawn(old(self).issued_g@, frames_view(r.0@)),
            in_tail(final(self).polled@, frames_view(r.0@), r.1 as int),
            !(k is OneRtt) ==> final(self).polled == old(self).polled,
            !(k is OneRtt) ==> final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec(),
            final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec() + ids_of(frames_view(r.0@)),
            dues_out(old(self).dues(), Seq::empty(), final(self).dues(), frames_view(r.0@)),
            pend_kept_but(old(self).pend@, final(self).pend@, k),
            pend_of(final(self).pend@, k) == frame_pieces(frames_view(r.0@)),
            r.0@.len() == r.1 ==> frame_pieces(frames_view(r.0@)) == Multiset::<PieceKey>::empty(),
            r.0@.len() > r.1 ==> old(self).room_after_for(k, m as nat, frames_view(r.0@).contains(SpecFrame::HandshakeDone)) && (k is Initial
                ==> can_pad),
            // §13.2.1: an ACK that fits goes in, or the packet elicits anyway.
            old(self).recv(k).has_new_spec() && old(self).recv(k).full_ack_fits(now, old(self).local_tp.ack_delay_exponent, room as int)
                ==> r.1 == 1 || r.0@.len() > r.1,
            // QC6CUT5-R1: an owed probe of a live space with a record slot and a byte of room goes out.
            old(self).live(k) && old(self).probe_owed_spec(k) && old(self).rs_view()->0.records_total + m < crate::api::recovery::MAX_RECORDS
                && room >= 1 && (k is Initial ==> can_pad) ==> r.0@.len() > r.1,
            old(bud).n() - final(bud).n() <= c_tx_col(k),
            Connection::streams_tx(*old(self), *final(self)),
            crypto_of(frames_view(r.0@), k, old(self).tls_out@),
            frames_retire(frames_view(r.0@), old(self).peer_cids),
            // ruling POLLC-R1: a 1-RTT packet that may elicit, with room for the ACK, a PING and `POLL_MIN` bytes,
            // and no ack-eliciting frame, had a stream poll that found nothing owed.
            k is OneRtt && old(self).room_after(k, m as nat) && room >= FULL_ACK_LEN + 1 + crate::streams::POLL_MIN && r.0@.len()
                == r.1 ==> final(self).owed_clear(),
            // The same of the CRYPTO poll of an Initial or a Handshake packet (`crypto_out`).
            k is OneRtt || r.0@.len() == r.1 ==> final(self).ctxs_same(*old(self)),
            !(k is OneRtt) && old(self).room_after(k, m as nat) && (k is Initial ==> can_pad) && room >= FULL_ACK_LEN + 1
                + crate::streams::POLL_MIN && r.0@.len() == r.1 ==> !final(self).crypto_due(k),
    {
        broadcast use crate::api_spec::ld_run::group_ld_grew;
        proof {
            if sized() {
                lemma_sized();
            }
        }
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
        let (mut fs, left, n) = self.ping_start(k, room, probe, now, Tracked(bud));
        let ghost sf1 = frames_view(fs@);
        proof {
            Connection::lemma_stx_cut(*old(self), *self);
            lemma_in_tail_none(self.polled@, sf1, n as int);
            lemma_ids_none(sf1);
            assert(self.local_cids.sent_spec() + ids_of(sf1) =~= self.local_cids.sent_spec());
            lemma_dues_more(old(self).dues(), Seq::empty(), self.dues(), sf1);
        }
        if may_elicit {
            let ghost p1 = self.dues();
            self.collect_others_b(k, left, &mut fs, Ghost(room as nat), Tracked(bud));
            proof {
                lemma_dues_trans(old(self).dues(), Seq::empty(), p1, sf1, self.dues(), frames_view(fs@));
                lemma_ids_out_from(old(self).local_cids.sent_spec(), sf1, self.local_cids.sent_spec(), frames_view(fs@));
                lemma_tracks_from_empty(sf1, frames_view(fs@), pend_of(self.pend@, k));
                lemma_ack_ok_extends(sf1, frames_view(fs@), old(self).recv(k), k, room as nat);
                lemma_no_more_acks(sf1, frames_view(fs@), k, room as nat);
                crate::api_spec::acks::lemma_timed_extends(sf1, frames_view(fs@), old(self).recv(k).heard(), now, old(self).local_tp@.ack_delay_exponent);
                lemma_in_tail_lower(self.polled@, frames_view(fs@), sf1.len() as int, n as int);
                if fs@.len() == sf1.len() {
                    assert(frames_view(fs@) =~= sf1);
                }
            }
        }
        // Past the reserve only HANDSHAKE_DONE or a probe's PING let anything in.
        proof {
            if may_elicit && fs@.len() > n {
                old(self).lemma_room_built(k, m as nat, frames_view(fs@).contains(SpecFrame::HandshakeDone));
            }
        }
        (fs, n)
    }
}

} // verus!
