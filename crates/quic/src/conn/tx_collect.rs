//! Transmit: choosing and collecting the frames of a packet.

use super::*;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

impl Connection {
    /// The frames the latest `poll_transmit` took from `Streams::poll_frames`: each counts as sent,
    /// so each is in the datagram it returned (P8).
    pub open(super) spec fn polled(&self) -> Seq<SpecFrame> {
        self.polled@
    }

    /// The ack-eliciting packets in flight, across the spaces.
    pub(super) open(super) spec fn inflight_total(&self) -> int {
        (self.sent_i.inflight_spec().len() + self.sent_h.inflight_spec().len()
            + self.sent_1.inflight_spec().len()) as int
    }

    pub(super) open(super) spec fn active_dcid_spec(&self) -> Seq<u8> {
        self.paths.path(self.paths.active_spec()).dcid->0
    }

    /// The Destination Connection ID of a packet of space `k`.
    pub(super) open(super) spec fn space_dcid(&self, k: PacketKind) -> Seq<u8> {
        match k {
            PacketKind::OneRtt => self.active_dcid_spec(),
            _ => self.ids@.client_scid,
        }
    }

    /// A packet's bytes before its packet number. A long header reserves a 2-byte Length.
    pub(super) open(super) spec fn header_bytes_spec(&self, k: PacketKind) -> nat {
        match k {
            PacketKind::OneRtt => (1 + self.active_dcid_spec().len()) as nat,
            PacketKind::Initial => (7 + self.ids@.client_scid.len() + LOCAL_CID_LEN + 1 + 2) as nat,
            PacketKind::Handshake => (7 + self.ids@.client_scid.len() + LOCAL_CID_LEN + 2) as nat,
        }
    }

    /// What collecting frames leaves alone: all of `wf` but the frame sources.
    pub(super) open(super) spec fn tx_kept(&self, o: Connection) -> bool {
        &&& self.events == o.events
        &&& self.idle == o.idle
        &&& self.hs_path == o.hs_path
        &&& self.ids == o.ids
        &&& self.local_tp == o.local_tp
        &&& self.peer_tp == o.peer_tp
        &&& self.paths == o.paths
        &&& self.lc == o.lc
        &&& self.recovery == o.recovery
        &&& self.recv_i == o.recv_i
        &&& self.recv_h == o.recv_h
        &&& self.recv_1 == o.recv_1
        &&& self.sent_i == o.sent_i
        &&& self.sent_h == o.sent_h
        &&& self.sent_1 == o.sent_1
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.complete == o.complete
        &&& self.crx_i == o.crx_i
        &&& self.crx_h == o.crx_h
        &&& self.crx_1 == o.crx_1
        &&& self.peer_cids.entries() == o.peer_cids.entries()
        &&& self.cid_updates == o.cid_updates
        &&& self.chal_used == o.chal_used
        &&& self.out_log@ == o.out_log@
        &&& self.rs_view() == o.rs_view()
    }

    /// A packet of space `k` that fits `room`, from `collect_frames` on state `self`.
    pub(super) open(super) spec fn packet_ok(&self, p: SpecOutPacket, k: PacketKind, room: nat) -> bool {
        &&& p.kind == k
        &&& p.pn == self.sent(k).next_pn_spec()
        &&& p.dcid == self.space_dcid(k)
        &&& out_packet_wf(p, self.sent(k).largest_acked_spec())
        &&& out_packet_len(p) <= room + self.header_bytes_spec(k) + p.pn_len + AEAD_TAG_LEN + 3
        &&& ack_ok(p.frames, self.recv(k))
        &&& no_path_frames(p.frames)
    }

    pub(super) fn sent_ref(&self, k: PacketKind) -> (r: &SentPackets)
        ensures
            *r == self.sent(k),
    {
        match k {
            PacketKind::Initial => &self.sent_i,
            PacketKind::Handshake => &self.sent_h,
            PacketKind::OneRtt => &self.sent_1,
        }
    }

    pub(super) fn recv_ref(&self, k: PacketKind) -> (r: &RecvPns)
        ensures
            *r == self.recv(k),
    {
        match k {
            PacketKind::Initial => &self.recv_i,
            PacketKind::Handshake => &self.recv_h,
            PacketKind::OneRtt => &self.recv_1,
        }
    }

    pub(super) proof fn lemma_header_bytes(&self, k: PacketKind)
        requires
            self.wf(),
        ensures
            self.header_bytes_spec(k) <= 40,
    {
        reveal(parts::wf_dcids); reveal(parts::wf_parts);
        self.paths.lemma_wf();
        assert(path_ok(self.paths.path(self.paths.active_spec())));
    }

    /// `header_bytes_spec`.
    #[verifier::spinoff_prover]
    pub(super) fn header_bytes(&self, k: PacketKind) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self.header_bytes_spec(k),
            n <= 40,
    {
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            assert(path_ok(self.paths.path(self.paths.active_spec())));
        }
        match k {
            PacketKind::OneRtt => match self.paths.dcid(self.paths.active()) {
                Some(d) => 1 + d.len(),
                None => {
                    proof {
                        assert(false);
                    }
                    0
                },
            },
            PacketKind::Initial => 7 + self.ids.client_scid().len() + LOCAL_CID_LEN + 1 + 2,
            PacketKind::Handshake => 7 + self.ids.client_scid().len() + LOCAL_CID_LEN + 2,
        }
    }

    /// The frame room a packet of space `k` has in `left` bytes of datagram; None on underflow. An
    /// unencodable packet number takes the longest encoding here: `collect_frames` closes on it.
    #[verifier::spinoff_prover]
    pub(super) fn room_for(&self, k: PacketKind, left: usize) -> (r: Option<usize>)
        requires
            self.wf(),
            left <= MAX_DATAGRAM,
        ensures
            r matches Some(room) ==> room <= MAX_DATAGRAM && forall|n: nat|
                #[trigger] min_pn_len(self.sent(k).next_pn_spec(), self.sent(k).largest_acked_spec(), n) ==> room
                    + self.header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= left,
            match r {
                Some(x) => self.room_spec(k, left as nat) == Some(x as nat),
                None => self.room_spec(k, left as nat) is None,
            },
    {
        proof { reveal(parts::wf_parts); }
        proof {
            self.sent(k).lemma_wf();
        }
        let pn_len = match pn_encode_len(self.sent_ref(k).next_pn(), self.sent_ref(k).largest_acked()) {
            Some(n) => n as usize,
            None => 4,
        };
        proof {
            let pn = self.sent(k).next_pn_spec();
            let la = self.sent(k).largest_acked_spec();
            if pn_len < 4 {
                assert(!pn_len_ok(pn, la, 1) ==> pn_len != 1);
            }
            assert(pn_len as nat == (if pn_len_ok(pn, la, 1) { 1nat } else if pn_len_ok(pn, la, 2) { 2nat } else if pn_len_ok(pn, la, 3) { 3nat } else { 4nat })) by {
                assert(pn_len_ok(pn, la, pn_len as nat) || !pn_len_ok(pn, la, 3));
            }
        }
        let need = self.header_bytes(k) + pn_len + AEAD_TAG_LEN + 3;
        if left < need {
            return None;
        }
        Some(left - need)
    }

    /// The ACK for space `k`, if one goes in this packet: only with room for every remembered range
    /// (3d Task 2 binding), so it reports every ack-eliciting packet number not yet reported.
    #[verifier::spinoff_prover]
    pub(super) fn start_frames(&self, k: PacketKind, room: usize, now: u64) -> (r: (Vec<Frame>, usize))
        requires
            self.wf(),
        ensures
            tx_frames(frames_view(r.0@), k, r.0@.len() as int, r.1 as nat, room as nat),
            r.0@.len() <= 1,
            ack_ok(frames_view(r.0@), self.recv(k)),
            r.0@.len() == 1 ==> frames_view(r.0@)[0] is Ack,
            self.recv(k).has_new_spec() && self.recv(k).full_ack_fits(now, self.local_tp.ack_delay_exponent, room as int)
                ==> r.0@.len() == 1,
            forall|i: int|
                0 <= i < r.0@.len() ==> !ack_eliciting(
                    spec_frame_type(#[trigger] frames_view(r.0@)[i]),
                ),
    {
        proof { reveal(parts::wf_parts); }
        let mut fs: Vec<Frame> = Vec::new();
        proof {
            assert(frames_view(fs@) =~= Seq::<SpecFrame>::empty());
        }
        if !self.recv_ref(k).has_new() {
            return (fs, room);
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.6
        //# ACK frames MUST only be carried in a packet that has the same packet
        //# number space as the packet being acknowledged; see Section 12.1.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.6
        //# For
        //# instance, packets that are protected with 1-RTT keys MUST be
        //# acknowledged in packets that are also protected with 1-RTT keys.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.3
        //# An acknowledgment for a 1-RTT
        //# packet MUST be carried in a 1-RTT packet.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.6
        //= type=exception
        //= reason=We never accept 0-RTT.
        //# Packets that a client sends with 0-RTT packet protection MUST be
        //# acknowledged by the server in packets protected by 1-RTT keys.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.3
        //= type=exception
        //= reason=client-only
        //# A client MUST NOT send 0-RTT packets once it starts processing 1-RTT
        //# packets from the server.
        match self.recv_ref(k).build_ack(now, self.local_tp.ack_delay_exponent, room) {
            None => (fs, room),
            // Every range or none, so an ACK reports every packet number not yet reported.
            Some(a) => if a.ranges.len() + 1 != self.recv_ref(k).range_len() {
                (fs, room)
            } else {
                let ghost g = a@;
                let ghost rc = self.recv(k);
                let f = Frame::Ack(a);
                let n = frame_len(&f);
                let ghost sf = f@;
                fs.push(f);
                proof {
                    let d = if rc.kind_spec() is OneRtt {
                        ack_delay_field(now, rc.largest_time_spec(), self.local_tp@.ack_delay_exponent)
                    } else {
                        0
                    };
                    rc.lemma_wf();
                    assert(g == rc.ack_candidate(g.ranges.len() as nat, d));
                    assert(ack_full(g, rc));
                    assert(frames_view(fs@) =~= seq![sf]);
                    lemma_frames_bytes_push(Seq::<SpecFrame>::empty(), sf);
                    assert(seq![sf] =~= Seq::<SpecFrame>::empty().push(sf));
                }
                (fs, room - n)
            },
        }
    }

    /// One CRYPTO frame, sized for its offset, which is the one `poll_data` uses next. Not a loop on
    /// `next_off`: it can stay Some while `poll_data` sends nothing (`next_off`'s doc).
    #[verifier::spinoff_prover]
    pub(super) fn crypto_frame(
        &mut self,
        k: PacketKind,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
    )
        requires
            old(self).wf(),
            !(k is OneRtt),
            room <= MAX_DATAGRAM,
            tx_frames(frames_view(old(fs)@), k, base, *old(left) as nat, room),
        ensures
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            final(self).streams == old(self).streams,
            final(self).polled == old(self).polled,
            tx_frames(frames_view(final(fs)@), k, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            pend_kept_but(old(self).pend@, final(self).pend@, k),
            tracks(frames_view(old(fs)@), frames_view(final(fs)@), pend_of(old(self).pend@, k), pend_of(final(self).pend@, k)),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            self.ctx_i.lemma_wf();
            self.ctx_h.lemma_wf();
        }
        let next = match k {
            PacketKind::Initial => self.ctx_i.next_off(),
            _ => self.ctx_h.next_off(),
        };
        let off = match next {
            Some(o) => o,
            None => return,
        };
        let head = 1 + varint_len(off) + 2;
        // D19: the packet's frame cap (`tx_frames`).
        if *left <= head || fs.len() >= crate::sent::MAX_REC_FRAMES {
            return;
        }
        let max_len = *left - head;
        proof {
            lemma_ctx_both(*self);
        }
        let chunk = match k {
            PacketKind::Initial => self.ctx_i.poll_data(max_len as u64, VARINT_MAX),
            _ => self.ctx_h.poll_data(max_len as u64, VARINT_MAX),
        };
        proof {
            // A discarded space's context is terminal, so `next_off` was `None` and no poll happened.
            lemma_ctx_both(*self);
        }
        if let Some(c) = chunk {
            let ghost sf0 = frames_view(fs@);
            let ghost g = SpecFrame::Crypto { offset: c.off, data: c.data@ };
            push_crypto(c.off, c.data, head, left, fs, Ghost(k), Ghost(base), Ghost(room));
            proof {
                lemma_tracks_push(sf0, g, pend_of(old(self).pend@, k));
            }
            // D10 (b): the piece joins the context's flight and `pend` (fresh: `poll_data`).
            let ghost np = pend_with(old(self).pend@, k, msum(pend_of(old(self).pend@, k), ms_of(piece_of(g))));
            proof {
                Connection::lemma_crypto_poll(*old(self), *self, k, g, np);
            }
            self.set_pend(Ghost(np));
        }
    }

    /// `tx_kept` composes (split from `control_frames` for the rlimit).
    pub(super) proof fn lemma_tx_kept_trans(a: Connection, b: Connection, c: Connection)
        requires
            b.tx_kept(a),
            c.tx_kept(b),
        ensures
            c.tx_kept(a),
    {
    }

    /// HANDSHAKE_DONE, then the CIDs we owe the peer and the retirements we owe it. Sent is set here,
    /// with the frame: an ACK-only packet can go out while the frame waits for congestion window.
    #[verifier::spinoff_prover]
    pub(super) fn control_frames(
        &mut self,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
    )
        requires
            old(self).wf(),
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, base, *old(left) as nat, room),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            final(self).streams == old(self).streams,
            final(self).polled == old(self).polled,
            tx_frames(frames_view(final(fs)@), PacketKind::OneRtt, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            frame_pieces(frames_view(final(fs)@)) == frame_pieces(frames_view(old(fs)@)),
            final(self).pend == old(self).pend,
            final(self).hs_done == old(self).hs_done || (old(self).hs_done is Pending && final(self).hs_done is Sent),
            old(self).hs_done is Pending && final(self).hs_done is Sent ==> frames_view(
                final(fs)@,
            )[old(fs)@.len() as int] is HandshakeDone,
            // HANDSHAKE_DONE counts as Sent only with its frame; a CID leaves its queue only with one.
            final(self).local_cids.pending_spec().len() + final(self).peer_cids.retire_pending_spec().len()
                + final(fs)@.len() == old(self).local_cids.pending_spec().len()
                + old(self).peer_cids.retire_pending_spec().len() + old(fs)@.len() + (if old(self).hs_done is Pending
                && final(self).hs_done is Sent {
                1int
            } else {
                0int
            }),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(Connection::tx_frame); }
        let ghost n0 = fs@.len();
        let ghost s0 = *self;
        let ghost v0 = frames_view(fs@);
        self.handshake_done_frame(left, fs, Ghost(base), Ghost(room));
        proof {
            if fs@.len() == n0 + 1 {
                assert(frames_view(fs@)[n0 as int] == fs@.last()@);
            }
        }
        let ghost s1 = *self;
        let ghost v1 = frames_view(fs@);
        let ghost n1 = fs@.len();
        self.new_cid_frames(left, fs, Ghost(base), Ghost(room));
        let ghost s2 = *self;
        let ghost v2 = frames_view(fs@);
        let ghost n2 = fs@.len();
        self.retire_cid_frames(left, fs, Ghost(base), Ghost(room));
        proof {
            // The three steps composed one fact at a time (split for the rlimit).
            assert(extends(v0, v1) && extends(v1, v2) && extends(v2, frames_view(fs@)));
            assert(frame_pieces(frames_view(fs@)) == frame_pieces(v0));
            assert(s1.peer_cids == s0.peer_cids && s1.local_cids == s0.local_cids);
            assert(s2.peer_cids == s1.peer_cids && s2.hs_done == s1.hs_done);
            assert(self.local_cids == s2.local_cids && self.hs_done == s2.hs_done);
            Connection::lemma_tx_kept_trans(s0, s1, s2);
            Connection::lemma_tx_kept_trans(s0, s2, *self);
        }
    }

    /// HANDSHAKE_DONE if it is owed and fits: it counts as Sent exactly when it is placed.
    #[verifier::spinoff_prover]
    pub(super) fn handshake_done_frame(
        &mut self,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
    )
        requires
            old(self).wf(),
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, base, *old(left) as nat, room),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            final(self).streams == old(self).streams,
            final(self).polled == old(self).polled,
            tx_frames(frames_view(final(fs)@), PacketKind::OneRtt, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            frame_pieces(frames_view(final(fs)@)) == frame_pieces(frames_view(old(fs)@)),
            final(self).pend == old(self).pend,
            (final(fs)@.len() == old(fs)@.len() + 1) <==> (old(self).hs_done is Pending
                && final(self).hs_done is Sent),
            final(fs)@.len() == old(fs)@.len() ==> final(self).hs_done == old(self).hs_done,
            final(fs)@.len() == old(fs)@.len() + 1 ==> final(fs)@.last()@ is HandshakeDone,
            final(fs)@.len() <= old(fs)@.len() + 1,
            final(self).local_cids == old(self).local_cids,
            final(self).peer_cids == old(self).peer_cids,
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(Connection::tx_frame); }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-19.20
        //# Servers MUST
        //# NOT send a HANDSHAKE_DONE frame before completing the handshake.
        // P9: this is 1-RTT, so `complete`; the long-header spaces do not permit the frame.
        if matches!(self.hs_done, HsDone::Pending) {
            let f = Frame::HandshakeDone;
            if try_place(f, left, fs, Ghost(PacketKind::OneRtt), Ghost(base), Ghost(room)) {
                self.hs_done = HsDone::Sent;
            }
        }
    }

    /// Each NEW_CONNECTION_ID that fits, stopping at the first that does not.
    #[verifier::spinoff_prover]
    pub(super) fn new_cid_frames(
        &mut self,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
    )
        requires
            old(self).wf(),
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, base, *old(left) as nat, room),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            final(self).streams == old(self).streams,
            final(self).polled == old(self).polled,
            tx_frames(frames_view(final(fs)@), PacketKind::OneRtt, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            frame_pieces(frames_view(final(fs)@)) == frame_pieces(frames_view(old(fs)@)),
            final(self).pend == old(self).pend,
            final(self).hs_done == old(self).hs_done,
            final(self).local_cids.pending_spec().len() + final(fs)@.len() == old(self).local_cids.pending_spec().len()
                + old(fs)@.len(),
            final(self).peer_cids == old(self).peer_cids,
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        let ghost sf0 = frames_view(fs@);
        let ghost total = self.local_cids.pending_spec().len() + fs@.len();
        loop
            invariant
                Connection::tx_frame(*old(self), *self),
                self.wf(),
                self.tx_kept(s0),
                self.streams == s0.streams,
                self.polled == s0.polled,
                self.hs_done == s0.hs_done,
                tx_frames(frames_view(fs@), PacketKind::OneRtt, base, *left as nat, room),
                extends(sf0, frames_view(fs@)),
                frame_pieces(frames_view(fs@)) == frame_pieces(sf0),
                self.pend == s0.pend,
                self.local_cids.pending_spec().len() + fs@.len() == total,
                self.peer_cids == s0.peer_cids,
            decreases self.local_cids.pending_spec().len(),
        {
            proof { reveal(parts::wf_parts); reveal(Connection::tx_frame); }
            let f = match self.local_cids.pending_frame() {
                Some(f) => f,
                None => break,
            };
            proof {
                assert(f@ is NewConnectionId);
            }
            if !try_place(f, left, fs, Ghost(PacketKind::OneRtt), Ghost(base), Ghost(room)) {
                break;
            }
            let ghost c = *self;
            self.local_cids.commit_pending();
            proof {
                assert(self.wf_cidq()) by {
                    reveal(parts::wf_cidq);
                    assert(c.wf_cidq());
                }
            }
        }
    }

    /// Each RETIRE_CONNECTION_ID that fits, stopping at the first that does not.
    #[verifier::spinoff_prover]
    pub(super) fn retire_cid_frames(
        &mut self,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
    )
        requires
            old(self).wf(),
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, base, *old(left) as nat, room),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            final(self).streams == old(self).streams,
            final(self).polled == old(self).polled,
            tx_frames(frames_view(final(fs)@), PacketKind::OneRtt, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            frame_pieces(frames_view(final(fs)@)) == frame_pieces(frames_view(old(fs)@)),
            final(self).pend == old(self).pend,
            final(self).hs_done == old(self).hs_done,
            final(self).peer_cids.retire_pending_spec().len() + final(fs)@.len() == old(
                self,
            ).peer_cids.retire_pending_spec().len() + old(fs)@.len(),
            final(self).local_cids == old(self).local_cids,
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        let ghost s0 = *self;
        let ghost sf0 = frames_view(fs@);
        let ghost total = self.peer_cids.retire_pending_spec().len() + fs@.len();
        loop
            invariant
                Connection::tx_frame(*old(self), *self),
                self.wf(),
                self.tx_kept(s0),
                self.streams == s0.streams,
                self.polled == s0.polled,
                self.hs_done == s0.hs_done,
                tx_frames(frames_view(fs@), PacketKind::OneRtt, base, *left as nat, room),
                extends(sf0, frames_view(fs@)),
                frame_pieces(frames_view(fs@)) == frame_pieces(sf0),
                self.pend == s0.pend,
                self.peer_cids.retire_pending_spec().len() + fs@.len() == total,
                self.local_cids == s0.local_cids,
            decreases self.peer_cids.retire_pending_spec().len(),
        {
            proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); reveal(Connection::tx_frame); }
            let f = match self.peer_cids.pending_retire() {
                Some(f) => f,
                None => break,
            };
            if !try_place(f, left, fs, Ghost(PacketKind::OneRtt), Ghost(base), Ghost(room)) {
                break;
            }
            self.peer_cids.commit_retire();
        }
    }

    /// Everything `Streams::poll_frames` has that fits `left`. Each frame it returns counts as sent:
    /// `polled` records them for P8.
    #[verifier::spinoff_prover]
    pub(super) fn stream_frames(
        &mut self,
        left: usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
    )
        requires
            old(self).wf(),
            old(self).polled@.len() == 0,
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, base, left as nat, room),
        ensures
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            tx_frames(frames_view(final(fs)@), PacketKind::OneRtt, base, 0, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            final(self).polled@ == frames_view(final(fs)@).skip(old(fs)@.len() as int),
            final(fs)@.len() == old(fs)@.len() ==> final(fs)@ == old(fs)@,
            pend_kept_but(old(self).pend@, final(self).pend@, PacketKind::OneRtt),
            tracks(frames_view(old(fs)@), frames_view(final(fs)@), old(self).pend@.o, final(self).pend@.o),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost s0 = self.streams->0;
        let ghost out0 = fs@;
        match &mut self.streams {
            Some(s) => {
                s.poll_frames(left, fs);
                proof {
                    lemma_polled(s0, out0, fs@, base, left as nat, room);
                }
            },
            None => {
                proof {
                    assert(frames_view(fs@).skip(out0.len() as int) =~= Seq::<SpecFrame>::empty());
                }
            },
        }
        // D10 (b): the polled pieces join `pend`, each stream's flight gained exactly them.
        let ghost np = if old(self).streams is Some {
            pend_with(old(self).pend@, PacketKind::OneRtt, msum(old(self).pend@.o, frame_pieces(frames_view(fs@.skip(out0.len() as int)))))
        } else {
            old(self).pend@
        };
        proof {
            if old(self).streams is Some {
                Connection::lemma_stream_poll(*old(self), *self, out0, fs@, np);
            }
            Connection::lemma_ev_tx(*old(self), *self);
        }
        self.pend = Ghost(np);
        self.polled = Ghost(frames_view(fs@).skip(out0.len() as int));
    }

    /// The frames after the ACK, in a packet of space `k`: the ACK, if any, is all of `old(fs)`.
    #[verifier::spinoff_prover]
    pub(super) fn collect_others(
        &mut self,
        k: PacketKind,
        left: usize,
        fs: &mut Vec<Frame>,
        Ghost(room): Ghost<nat>,
    )
        requires
            old(self).wf(),
            old(self).polled@.len() == 0,
            room <= MAX_DATAGRAM,
            tx_frames(frames_view(old(fs)@), k, old(fs)@.len() as int, left as nat, room),
        ensures
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            tx_frames(frames_view(final(fs)@), k, old(fs)@.len() as int, 0, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            in_tail(final(self).polled@, frames_view(final(fs)@), old(fs)@.len() as int),
            !(k is OneRtt) ==> final(self).polled == old(self).polled,
            pend_kept_but(old(self).pend@, final(self).pend@, k),
            tracks(frames_view(old(fs)@), frames_view(final(fs)@), pend_of(old(self).pend@, k), pend_of(final(self).pend@, k)),
    {
        let n = fs.len();
        let ghost base = n as int;
        let ghost f0 = frames_view(fs@);
        let mut left = left;
        match k {
            PacketKind::OneRtt => {
                self.control_frames(&mut left, fs, Ghost(base), Ghost(room));
                let ghost mid = fs@;
                self.stream_frames(left, fs, Ghost(base), Ghost(room));
                proof {
                    lemma_in_tail(frames_view(fs@), mid.len() as int, base);
                    assert(fs@.len() == n ==> fs@ == mid);
                    lemma_tracks_trans(f0, frames_view(mid), frames_view(fs@), old(self).pend@.o, old(self).pend@.o, self.pend@.o);
                }
            },
            _ => {
                self.crypto_frame(k, &mut left, fs, Ghost(base), Ghost(room));
                proof {
                    assert(self.polled@ =~= Seq::<SpecFrame>::empty());
                }
            },
        }
        // Nothing ack-eliciting was appended, so `left` still counts.
        if fs.len() == n && self.probe(k) {
            let ghost f1 = frames_view(fs@);
            let _ = try_place(Frame::Ping, &mut left, fs, Ghost(k), Ghost(base), Ghost(room));
            proof {
                lemma_tracks_trans(f0, f1, frames_view(fs@), pend_of(old(self).pend@, k), pend_of(self.pend@, k), pend_of(self.pend@, k));
            }
        }
    }

    /// QC6-CUT5: a probe of space `k` is owed (RFC 9002 A.9 `OnLossDetectionTimeout`): `rs`'s count, else the
    /// pre-cutover chain's flag.
    pub(super) fn probe_owed(&self, k: PacketKind) -> (r: bool)
        requires
            self.wf(),
        ensures
            self.rs_view() matches Some(v) ==> r == (v.probes_owed[crate::api::recovery::sp(k)] > 0),
    {
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
        }
        match &self.rs {
            Some(r) => r.probe_state_core(k).0,
            None => self.probe(k),
        }
    }

    pub(super) fn probe(&self, k: PacketKind) -> (r: bool) {
        match k {
            PacketKind::Initial => self.probe_i,
            PacketKind::Handshake => self.probe_h,
            PacketKind::OneRtt => self.probe_1,
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
    //# An endpoint MUST acknowledge all ack-eliciting Initial and Handshake
    //# packets immediately and all ack-eliciting 0-RTT and 1-RTT packets
    //# within its advertised max_ack_delay, with the following exception.
    /// An ACK-only packet may go, and its ACK is due: a packet that elicits no ACK gets none alone.
    #[verifier::spinoff_prover]
    pub(super) fn ack_due(&self, k: PacketKind, now: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == ack_is_due(self.recv(k), spec_ms_to_us(self.local_tp.max_ack_delay), now),
            r ==> self.recv(k).ack_only_allowed_spec(),
    {
        proof { reveal(parts::wf_parts); }
        if !self.recv_ref(k).ack_only_allowed() {
            return false;
        }
        match self.recv_ref(k).ack_deadline(ms_to_us(self.local_tp.max_ack_delay)) {
            Some(d) => d <= now,
            None => false,
        }
    }

    /// The packet with these frames and packet number length, before the commit.
    #[verifier::spinoff_prover]
    pub(super) fn make_packet(
        &self,
        k: PacketKind,
        fs: Vec<Frame>,
        pn_len: u8,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
    ) -> (p: OutPacket)
        requires
            self.wf(),
            fs@.len() >= 1,
            room <= MAX_DATAGRAM,
            tx_frames(frames_view(fs@), k, base, 0, room),
            min_pn_len(self.sent(k).next_pn_spec(), self.sent(k).largest_acked_spec(), pn_len as nat),
        ensures
            p@.kind == k,
            p@.pn == self.sent(k).next_pn_spec(),
            p@.dcid == self.space_dcid(k),
            p@.frames == frames_view(fs@),
            out_packet_wf(p@, self.sent(k).largest_acked_spec()),
            out_packet_len(p@) <= room + self.header_bytes_spec(k) + p@.pn_len + AEAD_TAG_LEN + 3,
    {
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            assert(path_ok(self.paths.path(self.paths.active_spec())));
        }
        let ghost frames = frames_view(fs@);
        let (dcid, scid, spin) = match k {
            PacketKind::OneRtt => {
                let d = match self.paths.dcid(self.paths.active()) {
                    Some(d) => slice_to_vec(d),
                    None => {
                        proof {
                            assert(false);
                        }
                        Vec::new()
                    },
                };
                (d, Vec::new(), self.spin)
            },
            _ => {
                let l = self.ids.local_scid();
                (slice_to_vec(self.ids.client_scid()), slice_to_vec(l.as_slice()), false)
            },
        };
        let mut p = OutPacket {
            kind: k,
            dcid,
            scid,
            pn: self.sent_ref(k).next_pn(),
            pn_len,
            frames: fs,
            padding: 0,
            spin,
        };
        proof {
            assert(p@.frames == frames);
        }
        add_sample_padding(&mut p);
        proof {
            lemma_room(p@, room, self.header_bytes_spec(k));
        }
        p
    }

    /// The frames of the next packet of space `k`, taken from their sources; None if nothing is due.
    /// `room` is for the frames alone (`room_for`).
    #[verifier::spinoff_prover]
    pub(super) fn collect_frames(
        &mut self,
        k: PacketKind,
        room: usize,
        can_pad: bool,
        now: u64,
    ) -> (r: Option<(OutPacket, bool, bool)>)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).live(k),
            old(self).polled@.len() == 0,
            room <= MAX_DATAGRAM,
            old(self).settled(),
        ensures
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() is Open ==> final(self).tx_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            r is None ==> final(self).now == old(self).now,
            final(self).phase_spec() is Open || final(self).phase_spec() is Closed,
            r is None ==> final(self).polled@.len() == 0,
            !(k is OneRtt) ==> final(self).polled == old(self).polled,
            // §13.2.1: a due ACK that fits goes out.
            final(self).phase_spec() is Open && old(self).recv(k).has_new_spec() && old(self).recv(k).full_ack_fits(
                now,
                old(self).local_tp.ack_delay_exponent,
                room as int,
            ) && ack_is_due(
                old(self).recv(k),
                spec_ms_to_us(old(self).local_tp.max_ack_delay),
                now,
            ) ==> r is Some,
            r matches Some((p, eliciting, ack_only)) ==> {
                &&& final(self).phase_spec() is Open
                &&& old(self).packet_ok(p@, k, room as nat)
                &&& eliciting == exists|i: int|
                    0 <= i < p@.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p@.frames[i]))
                &&& ack_only == !eliciting
                &&& ack_only ==> old(self).recv(k).ack_only_allowed_spec() && p@.frames[0] is Ack
                &&& eliciting ==> old(self).inflight_total() < MAX_INFLIGHT
                &&& polled_in_packet(final(self).polled@, p@)
                &&& k is Initial && eliciting ==> can_pad
            },
            // D10 (b): `pend` holds exactly the pieces of the packet's frames, in its space.
            r is None ==> final(self).settled(),
            r matches Some((p, eliciting, _)) ==> pend_of(final(self).pend@, k) == frame_pieces(p@.frames)
                && pend_kept_but(pend_empty(), final(self).pend@, k) && (!eliciting ==> final(self).settled()),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof {
            Connection::lemma_parts_facts(*old(self));
            Connection::lemma_streams_facts(*old(self));
            self.sent(k).lemma_wf();
        }
        let pn_len = match pn_encode_len(self.sent_ref(k).next_pn(), self.sent_ref(k).largest_acked()) {
            Some(n) => n,
            None => {
                self.lc.close_silently();
                let ghost cs = *self;
                self.bury_streams();
                proof {
                    Connection::lemma_streams_conn(cs, *self);
                    Connection::close_preserves_wf_parts(*old(self), *self);
                    Connection::close_preserves_wf_streams(*old(self), *self);
                }
                return None;
            },
        };
        let (mut fs, left) = self.start_frames(k, room, now);
        let n = fs.len();
        let ghost sf0 = frames_view(fs@);
        proof {
            lemma_frame_pieces_none(sf0);
        }
        // §14.1: an Initial with ack-eliciting frames is padded to 1200, which `can_pad` allows.
        let total = self.sent_i.inflight_len() as u64 + self.sent_h.inflight_len() as u64
            + self.sent_1.inflight_len() as u64;
        let may_elicit = !(matches!(k, PacketKind::Initial) && !can_pad) && self.recovery.can_send(total);
        if may_elicit {
            self.collect_others(k, left, &mut fs, Ghost(room as nat));
            proof {
                lemma_tracks_from_empty(sf0, frames_view(fs@), pend_of(self.pend@, k));
            }
        }
        assert(!may_elicit ==> fs@.len() == n);
        let eliciting = is_ack_eliciting(fs.as_slice());
        proof {
            lemma_eliciting(fs@, n as int);
            lemma_ack_ok_extends(sf0, frames_view(fs@), old(self).recv(k), k, room as nat);
            lemma_polled_empty(self.polled@, frames_view(fs@), n as int);
            if !eliciting {
                assert(frames_view(fs@) =~= sf0);
            }
            lemma_pend_settled(self.pend@, k);
        }
        if !eliciting && !(n == 1 && self.ack_due(k, now)) {
            return None;
        }
        let p = self.make_packet(k, fs, pn_len, Ghost(n as int), Ghost(room as nat));
        Some((p, eliciting, !eliciting))
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    #[verifier::spinoff_prover]
    pub(super) fn crypto_frame_b(
        &mut self,
        k: PacketKind,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            !(k is OneRtt),
            room <= MAX_DATAGRAM,
            tx_frames(frames_view(old(fs)@), k, base, *old(left) as nat, room),
            old(bud).n() >= c_tx_crypto(),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            final(self).streams == old(self).streams,
            final(self).polled == old(self).polled,
            tx_frames(frames_view(final(fs)@), k, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            pend_kept_but(old(self).pend@, final(self).pend@, k),
            tracks(frames_view(old(fs)@), frames_view(final(fs)@), pend_of(old(self).pend@, k), pend_of(final(self).pend@, k)),
            old(bud).n() - final(bud).n() <= c_tx_crypto(),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        proof {
            self.ctx_i.lemma_wf();
            self.ctx_h.lemma_wf();
            lemma_ctx_room(self.ctx_i);
            lemma_ctx_room(self.ctx_h);
        }
        let next = match k {
            PacketKind::Initial => self.ctx_i.next_off_b(Tracked(bud)),
            _ => self.ctx_h.next_off_b(Tracked(bud)),
        };
        let off = match next {
            Some(o) => o,
            None => return,
        };
        let head = 1 + varint_len(off) + 2;
        // D19: the packet's frame cap (`tx_frames`).
        if *left <= head || fs.len() >= crate::sent::MAX_REC_FRAMES {
            return;
        }
        let max_len = *left - head;
        let chunk = self.crypto_poll_b(k, max_len, Tracked(bud));
        if let Some(c) = chunk {
            self.crypto_push(k, c, head, left, fs, Ghost(base), Ghost(room), Ghost(*old(self)));
        }
    }

    /// `crypto_frame_b`'s poll of space `k`'s CRYPTO context for at most `max_len` bytes (split for the rlimit): only
    /// that context changes, and a chunk's piece is new to its flight. A discarded space's context is terminal, so
    /// it polls nothing.
    #[verifier::spinoff_prover]
    pub(super) fn crypto_poll_b(&mut self, k: PacketKind, max_len: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Chunk>)
        requires
            old(self).wf(),
            !(k is OneRtt),
            old(bud).n() >= c_ack_part() + max_len,
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf_core(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, ..*old(self) }),
            k is Initial ==> final(self).ctx_h == old(self).ctx_h,
            k is Handshake ==> final(self).ctx_i == old(self).ctx_i,
            r is None ==> *final(self) == *old(self),
            r matches Some(c) ==> (if k is Initial { old(self).ctx_i } else { old(self).ctx_h }).next_off_spec() == Some(
                c.off,
            ),
            r matches Some(c) ==> c.off + c.data@.len() <= VARINT_MAX && c.data@.len() <= max_len && ({
                let f0 = if k is Initial { old(self).ctx_i.flight_spec() } else { old(self).ctx_h.flight_spec() };
                let f1 = if k is Initial { final(self).ctx_i.flight_spec() } else { final(self).ctx_h.flight_spec() };
                &&& c.data@.len() == 0 ==> f1 == f0
                &&& c.data@.len() > 0 ==> f1 == f0.insert((c.off, (c.off + c.data@.len()) as u64)) && !f0.contains(
                    (c.off, (c.off + c.data@.len()) as u64),
                )
            }),
            old(bud).n() - final(bud).n() <= c_ack_part() + chunk_len(r),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        proof {
            self.ctx_i.lemma_wf();
            self.ctx_h.lemma_wf();
            lemma_ctx_room(self.ctx_i);
            lemma_ctx_room(self.ctx_h);
            lemma_ctx_both(*self);
        }
        let chunk = match k {
            PacketKind::Initial => self.ctx_i.poll_data_b(max_len as u64, VARINT_MAX, Tracked(bud)),
            _ => self.ctx_h.poll_data_b(max_len as u64, VARINT_MAX, Tracked(bud)),
        };
        proof {
            lemma_ctx_both(*self);
        }
        chunk
    }

    /// `crypto_frame_b`'s polled chunk `c` as a CRYPTO frame (split for the rlimit): pushed, and its piece joins `pend`
    /// (D10 (b); fresh: `poll_data`). `c0` is the state before the poll.
    pub(super) fn crypto_push(
        &mut self,
        k: PacketKind,
        c: Chunk,
        head: usize,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
        Ghost(c0): Ghost<Connection>,
    )
        requires
            c0.wf(),
            old(self).wf_core(),
            !(k is OneRtt),
            room <= MAX_DATAGRAM,
            tx_frames(frames_view(old(fs)@), k, base, *old(left) as nat, room),
            c.off + c.data@.len() <= VARINT_MAX,
            head == 1 + rfc_varint_min_len(c.off) + 2,
            old(fs)@.len() < crate::sent::MAX_REC_FRAMES,
            head < *old(left),
            c.data@.len() <= *old(left) - head,
            old(self).sent_i == c0.sent_i,
            old(self).sent_h == c0.sent_h,
            old(self).sent_1 == c0.sent_1,
            old(self).streams == c0.streams,
            old(self).peer_tp == c0.peer_tp,
            k is Initial ==> old(self).ctx_h == c0.ctx_h,
            k is Handshake ==> old(self).ctx_i == c0.ctx_i,
            ({
                let f0 = if k is Initial { c0.ctx_i.flight_spec() } else { c0.ctx_h.flight_spec() };
                let f1 = if k is Initial { old(self).ctx_i.flight_spec() } else { old(self).ctx_h.flight_spec() };
                &&& c.data@.len() == 0 ==> f1 == f0
                &&& c.data@.len() > 0 ==> f1 == f0.insert((c.off, (c.off + c.data@.len()) as u64)) && !f0.contains(
                    (c.off, (c.off + c.data@.len()) as u64),
                )
            }),
            old(self).pend@ == c0.pend@,
            old(self).rs == c0.rs,
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            *final(self) == (Connection { pend: final(self).pend, ..*old(self) }),
            final(self).pend@ == pend_with(c0.pend@, k, msum(pend_of(c0.pend@, k), ms_of(piece_of(
                SpecFrame::Crypto { offset: c.off, data: c.data@ },
            )))),
            frames_view(final(fs)@) == frames_view(old(fs)@).push(SpecFrame::Crypto { offset: c.off, data: c.data@ }),
            tx_frames(frames_view(final(fs)@), k, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            tracks(frames_view(old(fs)@), frames_view(final(fs)@), pend_of(c0.pend@, k), pend_of(final(self).pend@, k)),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(Connection::tx_frame); }
        let ghost sf0 = frames_view(fs@);
        let ghost g = SpecFrame::Crypto { offset: c.off, data: c.data@ };
        push_crypto(c.off, c.data, head, left, fs, Ghost(k), Ghost(base), Ghost(room));
        proof {
            lemma_tracks_push(sf0, g, pend_of(c0.pend@, k));
        }
        let ghost np = pend_with(c0.pend@, k, msum(pend_of(c0.pend@, k), ms_of(piece_of(g))));
        proof {
            Connection::lemma_crypto_poll(c0, *self, k, g, np);
        }
        self.set_pend(Ghost(np));
    }

    #[verifier::spinoff_prover]
    pub(super) fn stream_frames_b(
        &mut self,
        left: usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(self).polled@.len() == 0,
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, base, left as nat, room),
            old(bud).n() >= c_tx_poll(left as nat),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            tx_frames(frames_view(final(fs)@), PacketKind::OneRtt, base, 0, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            final(self).polled@ == frames_view(final(fs)@).skip(old(fs)@.len() as int),
            final(fs)@.len() == old(fs)@.len() ==> final(fs)@ == old(fs)@,
            pend_kept_but(old(self).pend@, final(self).pend@, PacketKind::OneRtt),
            tracks(frames_view(old(fs)@), frames_view(final(fs)@), old(self).pend@.o, final(self).pend@.o),
            old(bud).n() - final(bud).n() <= c_tx_poll(left as nat),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost s0 = self.streams->0;
        let ghost out0 = fs@;
        match &mut self.streams {
            Some(s) => {
                s.poll_frames_b(left, fs, Tracked(bud));
                proof {
                    lemma_polled(s0, out0, fs@, base, left as nat, room);
                }
            },
            None => {
                proof {
                    assert(frames_view(fs@).skip(out0.len() as int) =~= Seq::<SpecFrame>::empty());
                }
            },
        }
        // D10 (b): the polled pieces join `pend`, each stream's flight gained exactly them.
        let ghost np = if old(self).streams is Some {
            pend_with(old(self).pend@, PacketKind::OneRtt, msum(old(self).pend@.o, frame_pieces(frames_view(fs@.skip(out0.len() as int)))))
        } else {
            old(self).pend@
        };
        proof {
            if old(self).streams is Some {
                Connection::lemma_stream_poll(*old(self), *self, out0, fs@, np);
            }
            Connection::lemma_ev_tx(*old(self), *self);
        }
        self.pend = Ghost(np);
        self.polled = Ghost(frames_view(fs@).skip(out0.len() as int));
    }

    /// QC6-CUT5: an ack-eliciting packet of space `k` may be recorded on `rs`: a record slot (RFC 9002 A.5; D9's
    /// probe reserve keeps one for a probe) and, unless a probe of `k` is owed (§6.2.4: probes ignore the congestion
    /// window), the active path's room for a full datagram (§7; quinn's check).
    pub(super) open(super) spec fn rec_room_ok(&self, k: PacketKind) -> bool {
        match self.rs_view() {
            Some(v) => {
                &&& v.records_total < crate::api::recovery::MAX_RECORDS
                // N8: a discarded space records nothing (the 1-RTT one at Closed).
                &&& v.space_gen[crate::api::recovery::sp(k)] == 0
                &&& v.probes_owed[crate::api::recovery::sp(k)] > 0 || crate::api::recovery::send_room_spec(
                    v,
                    self.paths.active_spec(),
                ) >= MAX_DATAGRAM
            },
            None => false,
        }
    }

    /// `rec_room_ok(k)`, on `x_rec(0)`.
    pub(super) fn rec_room(&self, k: PacketKind, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bud).n() >= crate::api::cost::x_rec(0),
        ensures
            r == self.rec_room_ok(k),
            old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
    {
        proof {
            reveal(parts::wf_parts);
            reveal(parts::wf_pn);
            self.paths.lemma_wf();
        }
        let q = self.paths.active();
        match &self.rs {
            Some(r) => {
                proof {
                    r.lemma_wf();
                    assert(r.view().cc.contains_key(q));
                }
                let (owed, slot) = r.probe_state_core(k);
                if !slot || !r.space_live(k) {
                    return false;
                }
                owed || r.rec().send_room(q, Tracked(bud)) >= MAX_DATAGRAM as u64
            },
            None => false,
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn collect_others_b(
        &mut self,
        k: PacketKind,
        left: usize,
        fs: &mut Vec<Frame>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(self).polled@.len() == 0,
            room <= MAX_DATAGRAM,
            tx_frames(frames_view(old(fs)@), k, old(fs)@.len() as int, left as nat, room),
            old(bud).n() >= c_tx_fr(k),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            tx_frames(frames_view(final(fs)@), k, old(fs)@.len() as int, 0, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            in_tail(final(self).polled@, frames_view(final(fs)@), old(fs)@.len() as int),
            !(k is OneRtt) ==> final(self).polled == old(self).polled,
            pend_kept_but(old(self).pend@, final(self).pend@, k),
            tracks(frames_view(old(fs)@), frames_view(final(fs)@), pend_of(old(self).pend@, k), pend_of(final(self).pend@, k)),
            old(bud).n() - final(bud).n() <= c_tx_fr(k),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof { reveal(Connection::tx_frame); }
        let n = fs.len();
        let ghost base = n as int;
        let ghost f0 = frames_view(fs@);
        let mut left = left;
        match k {
            PacketKind::OneRtt => {
                self.control_frames(&mut left, fs, Ghost(base), Ghost(room));
                let ghost mid = fs@;
                let ghost c1 = *self;
                proof {
                    lemma_tx_stream_le(left as nat);
                    Connection::lemma_stx_cut(*old(self), c1);
                }
                self.stream_frames_b(left, fs, Ghost(base), Ghost(room), Tracked(bud));
                proof {
                    Connection::lemma_stx_trans(*old(self), c1, *self);
                    lemma_in_tail(frames_view(fs@), mid.len() as int, base);
                    assert(fs@.len() == n ==> fs@ == mid);
                    lemma_tracks_trans(f0, frames_view(mid), frames_view(fs@), old(self).pend@.o, old(self).pend@.o, self.pend@.o);
                }
            },
            _ => {
                self.crypto_frame_b(k, &mut left, fs, Ghost(base), Ghost(room), Tracked(bud));
                proof {
                    Connection::lemma_stx_cut(*old(self), *self);
                    assert(self.polled@ =~= Seq::<SpecFrame>::empty());
                }
            },
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn collect_frames_b(
        &mut self,
        k: PacketKind,
        room: usize,
        can_pad: bool,
        now: u64,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Option<(OutPacket, bool, bool)>)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).live(k),
            old(self).polled@.len() == 0,
            room <= MAX_DATAGRAM,
            old(self).settled(),
            old(bud).n() >= c_tx_col(k),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() is Open ==> final(self).tx_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            r is None ==> final(self).now == old(self).now,
            final(self).phase_spec() is Open || final(self).phase_spec() is Closed,
            r is None ==> final(self).polled@.len() == 0,
            !(k is OneRtt) ==> final(self).polled == old(self).polled,
            // §13.2.1: a due ACK that fits goes out.
            final(self).phase_spec() is Open && old(self).recv(k).has_new_spec() && old(self).recv(k).full_ack_fits(
                now,
                old(self).local_tp.ack_delay_exponent,
                room as int,
            ) && ack_is_due(
                old(self).recv(k),
                spec_ms_to_us(old(self).local_tp.max_ack_delay),
                now,
            ) ==> r is Some,
            // QC6CUT5-R1: an owed probe with a record slot and a byte of room goes out.
            final(self).phase_spec() is Open && old(self).probe_owed_spec(k) && old(self).rs_view()->0.records_total
                < crate::api::recovery::MAX_RECORDS && room >= 1 && (k is Initial ==> can_pad) ==> r is Some,
            r matches Some((p, eliciting, ack_only)) ==> {
                &&& final(self).phase_spec() is Open
                &&& old(self).packet_ok(p@, k, room as nat)
                &&& eliciting == exists|i: int|
                    0 <= i < p@.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p@.frames[i]))
                &&& ack_only == !eliciting
                &&& ack_only ==> old(self).recv(k).ack_only_allowed_spec() && p@.frames[0] is Ack
                &&& eliciting ==> old(self).inflight_total() < MAX_INFLIGHT
                // QC6-CUT5: an ack-eliciting packet has a record slot, and the congestion window's room or an owed probe
                // (RFC 9002 §7: a full datagram's room, as quinn; §6.2.4: a probe ignores the window).
                &&& eliciting ==> old(self).rec_room_ok(k)
                &&& p@.frames.len() <= crate::sent::MAX_REC_FRAMES
                &&& polled_in_packet(final(self).polled@, p@)
                &&& k is Initial && eliciting ==> can_pad
            },
            // D10 (b): `pend` holds exactly the pieces of the packet's frames, in its space.
            r is None ==> final(self).settled(),
            r matches Some((p, eliciting, _)) ==> pend_of(final(self).pend@, k) == frame_pieces(p@.frames)
                && pend_kept_but(pend_empty(), final(self).pend@, k) && (!eliciting ==> final(self).settled()),
            old(bud).n() - final(bud).n() <= c_tx_col(k),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof { reveal(Connection::tx_frame); }
        proof {
            Connection::lemma_parts_facts(*old(self));
            Connection::lemma_streams_facts(*old(self));
            self.sent(k).lemma_wf();
        }
        let pn_len = match pn_encode_len(self.sent_ref(k).next_pn(), self.sent_ref(k).largest_acked()) {
            Some(n) => n,
            None => {
                self.lc.close_silently();
                let ghost cs = *self;
                self.bury_streams();
                proof {
                    Connection::lemma_streams_conn(cs, *self);
                    Connection::close_preserves_wf_parts(*old(self), *self);
                    Connection::close_preserves_wf_streams(*old(self), *self);
                    Connection::lemma_stx_cut(*old(self), *self);
                }
                return None;
            },
        };
        let (fs, n) = self.frames_b(k, room, can_pad, now, Tracked(bud));
        let eliciting = is_ack_eliciting(fs.as_slice());
        proof {
            lemma_eliciting(fs@, n as int);
            lemma_polled_empty(self.polled@, frames_view(fs@), n as int);
            lemma_pend_settled(self.pend@, k);
        }
        if !eliciting && !(n == 1 && self.ack_due(k, now)) {
            return None;
        }
        let p = self.make_packet(k, fs, pn_len, Ghost(n as int), Ghost(room as nat));
        Some((p, eliciting, !eliciting))
    }
}

} // verus!
