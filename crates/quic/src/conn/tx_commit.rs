//! Transmit: committing a built packet or datagram to the connection state.

use super::*;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

impl Connection {
    /// The next packet of space `k` is sent: the one after takes a larger number.
    #[verifier::spinoff_prover]
    pub(super) fn commit_pn(&mut self, k: PacketKind)
        requires
            old(self).wf(),
            old(self).sent(k).next_pn_spec() < PN_MAX,
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).sent_kept(*old(self), k),
            final(self).seen_kept(*old(self)),
            final(self).recv(k) == old(self).recv(k),
            final(self).sent(k).next_pn_spec() == old(self).sent(k).next_pn_spec() + 1,
            final(self).sent(k).inflight_spec() == old(self).sent(k).inflight_spec(),
            final(self).inflight_total() == old(self).inflight_total(),
            final(self).tx_fixed(*old(self)),
            forall|j: PacketKind| #[trigger] final(self).sent(j).inflight_spec() == old(self).sent(j).inflight_spec(),
            final(self).pend == old(self).pend,
            final(self).budgeted() == old(self).budgeted(),
            rs_pend_of(final(self).rs) == rs_pend_of(old(self).rs),
            // QC6-CUT5: `rs` took the same number; its records are all below it.
            final(self).rs_view() == old(self).rs_view(),
            final(self).rs matches Some(r) ==> r.wf() && r.clock() == old(self).rs->0.clock() && r.others_same(old(self).rs->0, k)
                && r.store(k).largest_acked_spec() == old(self).rs->0.store(k).largest_acked_spec()
                && r.store(k).ents() == old(self).rs->0.store(k).ents()
                && (forall|i: int| 0 <= i < r.store(k).ents().len() ==> (#[trigger] r.store(k).ents()[i]).0
                < old(self).sent(k).next_pn_spec())
                && (forall|j: PacketKind| #[trigger] r.pieces(j) == old(self).rs->0.pieces(j)),
    {
        proof { reveal(Connection::tx_frame); }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.3
        //# New packet numbers MUST be used for any new packets that are sent; as
        //# described in Section 17.2.5.3, reusing packet numbers could
        //# compromise packet protection.
        proof {
            assert(old(self).sent(k).wf()) by { reveal(parts::wf_parts); }
            assert(old(self).rs matches Some(r) ==> r.wf() && r.store(k).next_pn_spec() == old(self).sent(k).next_pn_spec())
                by { reveal(parts::wf_pn); }
        }
        let n = match k {
            PacketKind::Initial => self.sent_i.next_pn(),
            PacketKind::Handshake => self.sent_h.next_pn(),
            PacketKind::OneRtt => self.sent_1.next_pn(),
        };
        // QC6A-R2, QC6A1-R1: the one allocator's number, also the budgeted chain's store's last taken (RFC 9000
        // §12.3), so an ACK's Largest Acknowledged is checked against every number sent (`skip_rs` to `n + 1`).
        self.skip_rs(k, n + 1);
        let ghost m = *self;
        let _ = match k {
            PacketKind::Initial => self.sent_i.take_pn(),
            PacketKind::Handshake => self.sent_h.take_pn(),
            PacketKind::OneRtt => self.sent_1.take_pn(),
        };
        proof {
            reveal(rs_pend_of);
            Connection::lemma_skip_conn(*old(self), m, *self, k, (n + 1) as u64);
        }
    }

    /// An ACK frame went in a packet of space `k`.
    #[verifier::spinoff_prover]
    pub(super) fn commit_ack(&mut self, k: PacketKind, ack_only: bool)
        requires
            old(self).wf(),
            ack_only ==> old(self).recv(k).ack_only_allowed_spec(),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).sends_kept(*old(self)),
            final(self).seen_kept(*old(self)),
            final(self).recv(k).unreported() == Set::<u64>::empty(),
            final(self).tx_fixed(*old(self)),
            final(self).pend == old(self).pend,
            final(self).budgeted() == old(self).budgeted(),
            final(self).rs == old(self).rs,
            final(self).idle == old(self).idle,
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        match k {
            PacketKind::Initial => self.recv_i.on_ack_sent(ack_only),
            PacketKind::Handshake => self.recv_h.on_ack_sent(ack_only),
            PacketKind::OneRtt => self.recv_1.on_ack_sent(ack_only),
        }
    }

    /// Records ack-eliciting packet `p`, sent at `now`, keeping its retransmittable frames (3d D5).
    #[verifier::spinoff_prover]
    pub(super) fn commit_record(&mut self, k: PacketKind, p: &OutPacket, now: u64)
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            out_packet_sized(p@),
            p@.pn + 1 == old(self).sent(k).next_pn_spec(),
            !has_pn(old(self).sent(k).inflight_spec(), p@.pn),
            old(self).inflight_total() < MAX_INFLIGHT,
            pend_of(old(self).pend@, k) == frame_pieces(p@.frames),
            pend_kept_but(pend_empty(), old(self).pend@, k),
        ensures
            final(self).wf(),
            final(self).seen_kept(*old(self)),
            final(self).recv(k) == old(self).recv(k),
            final(self).sent_kept(*old(self), k),
            final(self).sent(k).next_pn_spec() == old(self).sent(k).next_pn_spec(),
            recorded(old(self).sent(k).inflight_spec(), final(self).sent(k).inflight_spec(), p@),
            final(self).tx_timers(*old(self), now),
            final(self).settled(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_cut(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
        let size = packet_len(p);
        let rec = SentPacket {
            pn: p.pn,
            time: now,
            size: size as u64,
            ack_eliciting: true,
            frames: record_frames(p.frames.as_slice()),
        };
        let ghost o = self.sent(k).inflight_spec();
        let ghost g = rec;
        proof {
            lemma_record_holds(p.frames@, g.frames@);
        }
        match k {
            PacketKind::Initial => {
                self.sent_i.on_sent(rec);
                self.probe_i = false;
            },
            PacketKind::Handshake => {
                self.sent_h.on_sent(rec);
                self.probe_h = false;
            },
            PacketKind::OneRtt => {
                self.sent_1.on_sent(rec);
                self.probe_1 = false;
            },
        }
        self.pend = Ghost(pend_empty());
        self.recovery.on_packet_sent(k, p.pn, size as u64, now);
        self.idle.on_eliciting_sent(now);
        proof {
            assert(self.sent(k).inflight_spec() == o.push(g));
            assert(o.push(g).drop_last() =~= o);
            assert(g.time == now);
            assert forall|j: PacketKind| j != k implies #[trigger] self.sent(j) == old(self).sent(j) by {
                match k {
                    PacketKind::Initial => { match j { PacketKind::Handshake => {}, PacketKind::OneRtt => {}, PacketKind::Initial => {} } },
                    PacketKind::Handshake => { match j { PacketKind::Handshake => {}, PacketKind::OneRtt => {}, PacketKind::Initial => {} } },
                    PacketKind::OneRtt => { match j { PacketKind::Handshake => {}, PacketKind::OneRtt => {}, PacketKind::Initial => {} } },
                }
            }
            self.lemma_tx_recorded(*old(self), k, g, now);
            // D10 (b): the record's pieces are the packet's, which were `pend`.
            Connection::lemma_commit_pieces(*old(self), *self, k, g, p@.frames);
        }
    }

    /// Every other space's records and packet numbers, every `largest_acked`, and what
    /// `poll_transmit` may not move.
    pub(super) open(super) spec fn sent_kept(&self, o: Connection, k: PacketKind) -> bool {
        &&& self.sends_kept_but(o)
        &&& !(k is Initial) ==> self.sent_i.next_pn_spec() == o.sent_i.next_pn_spec()
            && self.sent_i.inflight_spec() == o.sent_i.inflight_spec()
        &&& !(k is Handshake) ==> self.sent_h.next_pn_spec() == o.sent_h.next_pn_spec()
            && self.sent_h.inflight_spec() == o.sent_h.inflight_spec()
        &&& !(k is OneRtt) ==> self.sent_1.next_pn_spec() == o.sent_1.next_pn_spec()
            && self.sent_1.inflight_spec() == o.sent_1.inflight_spec()
        &&& self.sent_i.largest_acked_spec() == o.sent_i.largest_acked_spec()
        &&& self.sent_h.largest_acked_spec() == o.sent_h.largest_acked_spec()
        &&& self.sent_1.largest_acked_spec() == o.sent_1.largest_acked_spec()
    }

    /// `sent_kept` as `sent(j)`.
    pub(super) proof fn lemma_sent_kept(&self, o: Connection, k: PacketKind)
        requires
            self.sent_kept(o, k),
        ensures
            forall|j: PacketKind| j != k ==> #[trigger] self.sent(j).next_pn_spec() == o.sent(j).next_pn_spec(),
            forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == o.sent(j).largest_acked_spec(),
    {
        assert forall|j: PacketKind| j != k implies #[trigger] self.sent(j).next_pn_spec() == o.sent(j).next_pn_spec() by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == o.sent(j).largest_acked_spec() by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// Every space has seen the same packet numbers.
    pub(super) open(super) spec fn seen_kept(&self, o: Connection) -> bool {
        &&& self.recv_i.seen() == o.recv_i.seen()
        &&& self.recv_h.seen() == o.recv_h.seen()
        &&& self.recv_1.seen() == o.recv_1.seen()
    }

    pub(super) proof fn lemma_seen_kept(&self, o: Connection)
        requires
            self.seen_kept(o),
        ensures
            forall|j: PacketKind| #[trigger] self.recv(j).seen() == o.recv(j).seen(),
    {
        assert forall|j: PacketKind| #[trigger] self.recv(j).seen() == o.recv(j).seen() by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    pub(super) open(super) spec fn sends_kept_but(&self, o: Connection) -> bool {
        &&& self.events == o.events
        &&& self.out_log@ == o.out_log@
        &&& self.paths == o.paths
        &&& self.ids == o.ids
        &&& self.lc == o.lc
        &&& self.complete == o.complete
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.streams == o.streams
        &&& self.polled == o.polled
    }

    /// `sends_kept_but`, and every `sent`.
    pub(super) open(super) spec fn sends_kept(&self, o: Connection) -> bool {
        &&& self.sends_kept_but(o)
        &&& self.sent_i == o.sent_i
        &&& self.sent_h == o.sent_h
        &&& self.sent_1 == o.sent_1
    }

    /// Commits `p`, from `collect_frames`: its packet number, its ACK and its record.
    #[verifier::spinoff_prover]
    pub(super) fn commit_space_packet(&mut self, k: PacketKind, p: &OutPacket, eliciting: bool, ack_only: bool, now: u64)
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            p@.kind == k,
            p@.pn == old(self).sent(k).next_pn_spec(),
            p@.pn < PN_MAX,
            out_packet_sized(p@),
            ack_ok(p@.frames, old(self).recv(k)),
            ack_only ==> old(self).recv(k).ack_only_allowed_spec() && p@.frames[0] is Ack,
            eliciting ==> old(self).inflight_total() < MAX_INFLIGHT,
            pend_of(old(self).pend@, k) == frame_pieces(p@.frames),
            pend_kept_but(pend_empty(), old(self).pend@, k),
            !eliciting ==> old(self).settled(),
        ensures
            final(self).settled(),
            final(self).wf(),
            final(self).sent_kept(*old(self), k),
            final(self).sent(k).next_pn_spec() == p@.pn + 1,
            final(self).seen_kept(*old(self)),
            p@.frames[0] matches SpecFrame::Ack(a) ==> forall|u: u64|
                #[trigger] old(self).recv(k).unreported().contains(u) ==> ack_contains(a, u),
            p@.frames[0] is Ack ==> final(self).recv(k).unreported() == Set::<u64>::empty(),
            eliciting ==> recorded(old(self).sent(k).inflight_spec(), final(self).sent(k).inflight_spec(), p@),
            !eliciting ==> final(self).sent(k).inflight_spec() == old(self).sent(k).inflight_spec(),
            final(self).tx_timers(*old(self), now),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_cut(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        proof {
            lemma_not_inflight(s0.sent(k));
        }
        self.commit_pn(k);
        let ghost s1 = *self;
        proof {
            self.lemma_tx_same(s0, now);
        }
        if matches!(p.frames[0], Frame::Ack(_)) {
            proof {
                //= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
                //# Every packet SHOULD be acknowledged at least once, and ack-eliciting
                //# packets MUST be acknowledged at least once within the maximum delay
                //# an endpoint communicated using the max_ack_delay transport parameter;
                //# see Section 18.2.
                lemma_ack_reports(p@.frames[0]->Ack_0, s0.recv(k));
                assert(self.recv(k) == s0.recv(k));
            }
            self.commit_ack(k, ack_only);
            proof {
                assert forall|j: PacketKind| #[trigger] self.sent(j).inflight_spec() == s1.sent(j).inflight_spec() by {
                    assert(self.sent(j) == s1.sent(j)) by {
                        match j {
                            PacketKind::Initial => {},
                            PacketKind::Handshake => {},
                            PacketKind::OneRtt => {},
                        }
                    }
                }
                self.lemma_tx_same(s1, now);
                self.lemma_tx_trans(s1, s0, now);
            }
        }
        let ghost s2 = *self;
        if eliciting {
            self.commit_record(k, p, now);
            proof {
                self.lemma_tx_trans(s2, s0, now);
            }
        }
    }

    /// The next packet of space `k`, its frames taken and its packet number, ACK and record
    /// committed; the caller commits the datagram.
    #[verifier::spinoff_prover]
    pub(super) fn build_space_packet(
        &mut self,
        k: PacketKind,
        room: usize,
        can_pad: bool,
        now: u64,
    ) -> (r: Option<(OutPacket, bool, bool)>)
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).live(k),
            old(self).polled@.len() == 0,
            old(self).sent(k).next_pn_spec() < PN_MAX,
            room <= MAX_DATAGRAM,
            old(self).settled(),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            final(self).settled(),
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            r is None ==> final(self).polled@.len() == 0,
            r is None && final(self).phase_spec() is Open ==> final(self).tx_kept(*old(self)),
            r is None ==> final(self).now == old(self).now,
            final(self).tx_timers(*old(self), now),
            !(k is OneRtt) ==> final(self).polled == old(self).polled,
            r is None && final(self).phase_spec() is Open && old(self).recv(k).has_new_spec() && old(self).recv(k).full_ack_fits(
                now,
                old(self).local_tp.ack_delay_exponent,
                room as int,
            ) ==> !ack_is_due(
                old(self).recv(k),
                spec_ms_to_us(old(self).local_tp.max_ack_delay),
                now,
            ),
            r matches Some((p, eliciting, _)) ==> {
                &&& old(self).packet_ok(p@, k, room as nat)
                &&& polled_in_packet(final(self).polled@, p@)
                &&& k is Initial && eliciting ==> can_pad
                &&& eliciting == exists|i: int|
                    0 <= i < p@.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p@.frames[i]))
                &&& eliciting ==> recorded(old(self).sent(k).inflight_spec(), final(self).sent(k).inflight_spec(), p@)
                &&& !eliciting ==> final(self).sent(k).inflight_spec() == old(self).sent(k).inflight_spec()
                &&& final(self).sent(k).next_pn_spec() == p@.pn + 1
                &&& final(self).paths == old(self).paths
                &&& final(self).ids == old(self).ids
                &&& final(self).lc == old(self).lc
                &&& final(self).complete == old(self).complete
                &&& final(self).live_i == old(self).live_i
                &&& final(self).live_h == old(self).live_h
                &&& forall|j: PacketKind| j != k ==> #[trigger] final(self).sent(j).next_pn_spec()
                    == old(self).sent(j).next_pn_spec()
                &&& forall|j: PacketKind| #[trigger] final(self).sent(j).largest_acked_spec()
                    == old(self).sent(j).largest_acked_spec()
                &&& forall|j: PacketKind| #[trigger] final(self).recv(j).seen() == old(self).recv(j).seen()
            },
    {
        let ghost s0 = *self;
        let (p, eliciting, ack_only) = match self.collect_frames(k, room, can_pad, now) {
            Some(x) => x,
            None => {
                proof {
                    if self.phase_spec() is Open {
                        self.lemma_tx_kept_timers(s0, now);
                    } else {
                        self.lemma_tx_closed(s0, now);
                    }
                }
                return None;
            },
        };
        proof {
            self.lemma_tx_kept_timers(s0, now);
            assert(self.recv(k) == s0.recv(k));
            assert(self.sent(k) == s0.sent(k));
            assert(self.inflight_total() == s0.inflight_total());
        }
        let ghost s1 = *self;
        self.commit_space_packet(k, &p, eliciting, ack_only, now);
        proof {
            self.lemma_tx_trans(s1, s0, now);
            self.lemma_sent_kept(s1, k);
            assert(self.seen_kept(s0));
            self.lemma_seen_kept(s0);
            assert(s1.sent_i == s0.sent_i && s1.sent_h == s0.sent_h && s1.sent_1 == s0.sent_1);
            assert forall|j: PacketKind| #[trigger] s1.sent(j) == s0.sent(j) by {
                match j {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
        Some((p, eliciting, ack_only))
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
    //# Prior to validating the client address, servers MUST NOT send more
    //# than three times as many bytes as the number of bytes they have
    //# received.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
    //= type=exception
    //= reason=client-only
    //# Clients MUST ensure that UDP datagrams containing Initial packets
    //# have UDP payloads of at least 1200 bytes, adding PADDING frames as
    //# necessary.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
    //= type=exception
    //= reason=client-only
    //# To
    //# prevent this deadlock, clients MUST send a packet on a Probe Timeout
    //# (PTO); see Section 6.2 of [QUIC-RECOVERY].
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
    //= type=exception
    //= reason=client-only
    //# Specifically, the client
    //# MUST send an Initial packet in a UDP datagram that contains at least
    //# 1200 bytes if it does not have Handshake keys, and otherwise send a
    //# Handshake packet.
    /// `d` went out on `q`: the only `Paths::on_sent` and the only log push, so the budget's `Sent`
    /// entries are exactly the log (P1). The caller snapshots `next_pn` before committing `d`'s
    /// packets, which puts their numbers above every logged one.
    #[verifier::spinoff_prover]
    pub(super) fn commit_datagram(&mut self, q: PathId, d: &OutDatagram)
        requires
            old(self).wf(),
            old(self).paths.has(q),
            d@.path == q,
            out_datagram_sized(d@),
            out_datagram_len(d@) <= old(self).paths.budget_spec(q),
            out_datagram_len(d@) <= MAX_DATAGRAM,
            forall|k: PacketKind|
                #[trigger] pns_fresh(
                    log_pns(old(self).out_log@, k),
                    packets_pns(d@.packets, k),
                    old(self).sent(k).next_pn_spec(),
                ),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).pend == old(self).pend,
            final(self).out_log() == old(self).out_log().push(d@),
            final(self).sends_only_logged(*old(self)),
            final(self).lc == old(self).lc,
            final(self).paths_charged(*old(self), q),
            forall|t: u64| #[trigger] final(self).tx_timers(*old(self), t),
            final(self).expiries_kept(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_cut(*old(self), *final(self)),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
        let ghost s0 = *self;
        let n = datagram_len(d);
        self.paths.on_sent(q, n as u64);
        self.out_log = Ghost(self.out_log@.push(d@));
        proof {
            self.lemma_committed(s0, q, d@);
            // QC6CUT6-R7: a send pushes `Sent` on `q`'s trace; `rs` is not touched.
            assert(self.paths.amp_trace(q).drop_last() =~= s0.paths.amp_trace(q));
            Connection::lemma_validated_grew(s0.paths, self.paths, q);
            Connection::lemma_epoch_kept(s0, *self);
            lemma_pn_step(s0.out_log@, d@, PacketKind::Initial, s0.sent(PacketKind::Initial).next_pn_spec());
            lemma_pn_step(s0.out_log@, d@, PacketKind::Handshake, s0.sent(PacketKind::Handshake).next_pn_spec());
            lemma_pn_step(s0.out_log@, d@, PacketKind::OneRtt, s0.sent(PacketKind::OneRtt).next_pn_spec());
            assert(self.amp_blocked_spec() || !s0.amp_blocked_spec());
            reveal(Connection::tx_timers);
            assert forall|t: u64| #[trigger] self.tx_timers(s0, t) by {
                assert forall|k: PacketKind| #[trigger] self.sent(k).inflight_spec() == s0.sent(k).inflight_spec() by {
                    match k {
                        PacketKind::Initial => {},
                        PacketKind::Handshake => {},
                        PacketKind::OneRtt => {},
                    }
                }
                assert forall|r: PathId|
                    #[trigger] self.paths.has(r) && timed(self.paths.path(r)) implies s0.paths.has(r) && (self.paths.path(r).challenge
                        == s0.paths.path(r).challenge && timed(s0.paths.path(r)) || t <= self.paths.path(r).challenge.unwrap().1) by {
                    assert(s0.paths.path(r).owed == self.paths.path(r).owed);
                }
            }
        }
    }

    /// `self`'s paths are `o`'s with `q` charged for a datagram: its budget and trace, nothing else.
    /// N7 (COORD-R3): a datagram logged by a send that kept the paths goes out on one held before it.
    pub(super) proof fn lemma_sent_held(o: Connection, n: Connection, d: SpecOutDatagram)
        requires
            n.wf(),
            n.out_log() == o.out_log().push(d),
            n.paths.ids() == o.paths.ids(),
        ensures
            o.paths.has(d.path),
    {
        reveal(parts::wf_log_paths);
        assert(n.wf_log_paths());
        let i = n.out_log@.len() - 1;
        assert(n.out_log@[i] == d);
        assert(n.paths.index_spec(d.path) is Some);
    }

    pub(super) open(super) spec fn paths_charged(&self, o: Connection, q: PathId) -> bool {
        &&& kept(o.paths, self.paths, q)
        &&& self.paths.path(q).dcid == o.paths.path(q).dcid
        &&& self.paths.path(q).peer_used == o.paths.path(q).peer_used
        &&& self.paths.path(q).responses == o.paths.path(q).responses
        &&& self.paths.path(q).responses_taken == o.paths.path(q).responses_taken
        &&& self.paths.path(q).challenge == o.paths.path(q).challenge
    }

    /// Only the path's budget and the log differ.
    pub(super) open(super) spec fn sends_only_logged(&self, o: Connection) -> bool {
        &&& self.sent_i == o.sent_i
        &&& self.sent_h == o.sent_h
        &&& self.sent_1 == o.sent_1
        &&& self.recv_i == o.recv_i
        &&& self.recv_h == o.recv_h
        &&& self.recv_1 == o.recv_1
        &&& self.polled == o.polled
        &&& self.complete == o.complete
    }

    pub(super) proof fn lemma_only_logged(&self, o: Connection)
        requires
            self.sends_only_logged(o),
        ensures
            forall|j: PacketKind| #[trigger] self.sent(j) == o.sent(j),
            forall|j: PacketKind| #[trigger] self.recv(j) == o.recv(j),
    {
        assert forall|j: PacketKind| #[trigger] self.sent(j) == o.sent(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|j: PacketKind| #[trigger] self.recv(j) == o.recv(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// `self` is `o` with one datagram logged and counted on its path.
    pub(super) proof fn lemma_committed(&self, o: Connection, q: PathId, d: SpecOutDatagram)
        requires
            o.wf(),
            o.paths.has(q),
            d.path == q,
            self.paths.wf(),
            kept(o.paths, self.paths, q),
            self.paths.amp_trace(q) == o.paths.amp_trace(q).push(AmpEv::Sent(out_datagram_len(d))),
            amp_ok(self.paths.amp_trace(q)),
            self.paths.path(q).dcid == o.paths.path(q).dcid,
            self.paths.path(q).peer_used == o.paths.path(q).peer_used,
            self.out_log@ == o.out_log@.push(d),
            self.peer_cids == o.peer_cids,
        ensures
            self.wf_amp(),
            self.wf_log_paths(),
            self.wf_dcids(),
    {
        reveal(parts::wf_amp); reveal(parts::wf_log_paths);
        let log = o.out_log@;
        let t = o.paths.amp_trace(q);
        assert(t.push(AmpEv::Sent(out_datagram_len(d))).drop_last() =~= t);
        assert(self.out_log@.drop_last() =~= log);
        self.paths.lemma_wf();
        assert(o.paths.has(q));
        assert(self.wf_amp()) by {
            assert forall|r: PathId| #[trigger] self.paths.has(r) implies amp_ok(
                self.paths.amp_trace(r),
            ) && sent_entries(self.paths.amp_trace(r)) == log_sends(self.out_log@, r) by {
                assert(path_ok(self.paths.path(r)));
                assert(o.paths.has(r));
            }
        }
        assert(self.wf_log_paths()) by {
            assert forall|i: int| 0 <= i < self.out_log@.len() implies #[trigger] self.paths.index_spec(
                self.out_log@[i].path,
            ) is Some by {
                if i < log.len() {
                    assert(self.out_log@[i] == log[i]);
                    assert(o.paths.index_spec(log[i].path) is Some);
                } else {
                    assert(self.out_log@[i] == d);
                    assert(self.paths.has(q));
                }
            }
        }
        self.lemma_dcids_same(o, q);
    }

    /// The Destination Connection ID of every packet: the long-header spaces end at `complete`.
    pub(super) open(super) spec fn tx_dcid(&self) -> Seq<u8> {
        if self.complete {
            self.active_dcid_spec()
        } else {
            self.ids@.client_scid
        }
    }

    /// `p` is a packet `transmit_ok` accepts, by what `self` was before the datagram was built.
    pub(super) open(super) spec fn packet_built(&self, p: SpecOutPacket) -> bool {
        &&& out_packet_wf(p, self.sent(p.kind).largest_acked_spec())
        &&& self.sent(p.kind).next_pn_spec() <= p.pn
        &&& p.dcid == self.tx_dcid()
        &&& p.kind is OneRtt ==> self.complete
        &&& no_path_frames(p.frames)
        &&& forall|j: int|
            0 <= j < p.frames.len() ==> (#[trigger] p.frames[j] matches SpecFrame::Ack(a) ==> forall|pn: u64|
                #[trigger] ack_contains(a, pn) ==> self.recv(p.kind).seen().contains(pn))
        &&& forall|j: int| 0 <= j < p.frames.len() && #[trigger] p.frames[j] is HandshakeDone ==> self.complete
    }

    /// `self` is `o` with the packets `s` built, not yet sent.
    pub(super) open(super) spec fn built_ok(&self, o: Connection, s: Seq<SpecOutPacket>) -> bool {
        &&& self.paths == o.paths
        &&& self.ids == o.ids
        &&& self.lc == o.lc
        &&& self.complete == o.complete
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.out_log@ == o.out_log@
        &&& forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == o.sent(j).largest_acked_spec()
        &&& forall|j: PacketKind| #[trigger] self.recv(j).seen() == o.recv(j).seen()
        &&& forall|j: PacketKind| o.sent(j).next_pn_spec() <= #[trigger] self.sent(j).next_pn_spec()
        &&& forall|i: int| 0 <= i < s.len() ==> o.packet_built(#[trigger] s[i])
        &&& forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(s, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec())
    }

    /// `tx_kept` as `sent(j)`, `recv(j)` and `live(j)`.
    pub(super) proof fn lemma_tx_kept(&self, o: Connection)
        requires
            self.tx_kept(o),
        ensures
            forall|j: PacketKind| #[trigger] self.sent(j) == o.sent(j),
            forall|j: PacketKind| #[trigger] self.recv(j) == o.recv(j),
            forall|j: PacketKind| #[trigger] self.live(j) == o.live(j),
    {
        assert forall|j: PacketKind| #[trigger] self.sent(j) == o.sent(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|j: PacketKind| #[trigger] self.recv(j) == o.recv(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|j: PacketKind| #[trigger] self.live(j) == o.live(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    pub(super) proof fn lemma_built_empty(&self, o: Connection)
        requires
            self.tx_kept(o),
        ensures
            self.built_ok(o, Seq::empty()),
    {
        self.lemma_tx_kept(o);
        assert forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(Seq::empty(), k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()) by {
            assert(packets_pns(Seq::empty(), k) =~= Seq::<u64>::empty());
        }
    }

    /// A space that sent nothing changed nothing `built_ok` reads.
    pub(super) proof fn lemma_built_kept(&self, c: Connection, o: Connection, s: Seq<SpecOutPacket>)
        requires
            c.built_ok(o, s),
            self.tx_kept(c),
        ensures
            self.built_ok(o, s),
    {
        self.lemma_tx_kept(c);
        assert forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(s, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()) by {
            assert(self.sent(k) == c.sent(k));
            assert(pns_built(packets_pns(s, k), o.sent(k).next_pn_spec(), c.sent(k).next_pn_spec()));
        }
        assert forall|j: PacketKind| o.sent(j).next_pn_spec() <= #[trigger] self.sent(j).next_pn_spec() by {
            assert(self.sent(j) == c.sent(j));
            assert(o.sent(j).next_pn_spec() <= c.sent(j).next_pn_spec());
        }
    }

    /// `p`, numbered from `c`'s space `p.kind`, joins `s` once `self` has taken its number.
    pub(super) proof fn lemma_built_push(&self, c: Connection, o: Connection, s: Seq<SpecOutPacket>, p: SpecOutPacket)
        requires
            c.wf(),
            c.built_ok(o, s),
            c.live(p.kind),
            p.pn == c.sent(p.kind).next_pn_spec(),
            p.dcid == c.space_dcid(p.kind),
            out_packet_wf(p, c.sent(p.kind).largest_acked_spec()),
            ack_ok(p.frames, c.recv(p.kind)),
            no_path_frames(p.frames),
            self.paths == c.paths,
            self.ids == c.ids,
            self.lc == c.lc,
            self.complete == c.complete,
            self.live_i == c.live_i,
            self.live_h == c.live_h,
            self.out_log@ == c.out_log@,
            self.sent(p.kind).next_pn_spec() == p.pn + 1,
            forall|j: PacketKind| j != p.kind ==> #[trigger] self.sent(j).next_pn_spec() == c.sent(j).next_pn_spec(),
            forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == c.sent(j).largest_acked_spec(),
            forall|j: PacketKind| #[trigger] self.recv(j).seen() == c.recv(j).seen(),
        ensures
            self.built_ok(o, s.push(p)),
    {
        reveal(parts::wf_parts);
        let k = p.kind;
        let s2 = s.push(p);
        assert(c.wf_parts());
        assert(o.sent(k).largest_acked_spec() == c.sent(k).largest_acked_spec());
        assert(c.recv(k).seen() == o.recv(k).seen());
        assert(o.sent(k).next_pn_spec() <= c.sent(k).next_pn_spec());
        assert(p.dcid == o.tx_dcid()) by {
            match k {
                PacketKind::OneRtt => {},
                _ => {},
            }
        }
        assert forall|j: int| 0 <= j < p.frames.len() implies (#[trigger] p.frames[j] matches SpecFrame::Ack(a)
            ==> forall|pn: u64| #[trigger] ack_contains(a, pn) ==> o.recv(k).seen().contains(pn)) by {
            if let SpecFrame::Ack(a) = p.frames[j] {
                assert(ack_full(a, c.recv(k)));
            }
        }
        assert forall|j: int| 0 <= j < p.frames.len() && #[trigger] p.frames[j] is HandshakeDone implies o.complete by {
            assert(frame_permitted(spec_frame_type(p.frames[j]), k));
            match k {
                PacketKind::OneRtt => {},
                _ => {},
            }
        }
        assert(o.packet_built(p));
        assert forall|i: int| 0 <= i < s2.len() implies o.packet_built(#[trigger] s2[i]) by {
            if i < s.len() {
                assert(s2[i] == s[i]);
            }
        }
        assert(s2.drop_last() =~= s);
        assert(s2.last() == p);
        assert forall|j: PacketKind| o.sent(j).next_pn_spec() <= #[trigger] self.sent(j).next_pn_spec() by {
            assert(o.sent(j).next_pn_spec() <= c.sent(j).next_pn_spec());
        }
        assert forall|m: PacketKind|
            pns_built(#[trigger] packets_pns(s2, m), o.sent(m).next_pn_spec(), self.sent(m).next_pn_spec()) by {
            let a = packets_pns(s, m);
            assert(pns_built(a, o.sent(m).next_pn_spec(), c.sent(m).next_pn_spec()));
            if m == k {
                let b = packets_pns(s2, m);
                assert(b == a.push(p.pn));
                assert forall|x: int, y: int| 0 <= x < y < b.len() implies #[trigger] b[x] < #[trigger] b[y] by {
                    if y < a.len() {
                        assert(b[x] == a[x] && b[y] == a[y]);
                    } else {
                        assert(b[x] == a[x] && b[y] == p.pn);
                    }
                }
                assert forall|x: int| 0 <= x < b.len() implies #[trigger] b[x] < self.sent(m).next_pn_spec()
                    && o.sent(m).next_pn_spec() <= b[x] by {
                    if x < a.len() {
                        assert(b[x] == a[x]);
                    } else {
                        assert(b[x] == p.pn);
                    }
                }
            } else {
                assert(packets_pns(s2, m) == a);
                assert(self.sent(m).next_pn_spec() == c.sent(m).next_pn_spec());
            }
        }
    }

    /// `pad_datagram`'s `s2` is `s`, as far as `built_ok` reads.
    pub(super) proof fn lemma_built_padded(&self, o: Connection, s: Seq<SpecOutPacket>, s2: Seq<SpecOutPacket>, i: int, x: nat)
        requires
            self.built_ok(o, s),
            0 <= i < s.len(),
            s2 == s.update(i, padded(s[i], x)),
            forall|m: int, la: Option<u64>|
                #![trigger out_packet_wf(s2[m], la)]
                0 <= m < s.len() && out_packet_wf(s[m], la) ==> out_packet_wf(s2[m], la),
        ensures
            self.built_ok(o, s2),
            has_eliciting_initial(s2) == has_eliciting_initial(s),
    {
        assert forall|m: int| 0 <= m < s2.len() implies o.packet_built(#[trigger] s2[m]) by {
            assert(o.packet_built(s[m]));
            assert(s2[m].kind == s[m].kind);
            assert(s2[m].frames == s[m].frames);
            assert(out_packet_wf(s[m], o.sent(s[m].kind).largest_acked_spec()));
            assert(out_packet_wf(s2[m], o.sent(s[m].kind).largest_acked_spec()));
        }
        assert forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(s2, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()) by {
            lemma_pns_padded(s, i, x, k);
            assert(pns_built(packets_pns(s, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()));
        }
        if has_eliciting_initial(s) {
            let (a, b) = choose|a: int, b: int|
                0 <= a < s.len() && s[a].kind is Initial && 0 <= b < s[a].frames.len() && ack_eliciting(
                    spec_frame_type(#[trigger] s[a].frames[b]),
                );
            assert(s2[a].frames[b] == s[a].frames[b]);
        }
        if has_eliciting_initial(s2) {
            let (a, b) = choose|a: int, b: int|
                0 <= a < s2.len() && s2[a].kind is Initial && 0 <= b < s2[a].frames.len() && ack_eliciting(
                    spec_frame_type(#[trigger] s2[a].frames[b]),
                );
            assert(s[a].frames[b] == s2[a].frames[b]);
        }
    }

    /// What `commit_datagram` asks of the packets' numbers.
    pub(super) proof fn lemma_built_fresh(&self, o: Connection, s: Seq<SpecOutPacket>)
        requires
            o.wf(),
            self.built_ok(o, s),
        ensures
            forall|k: PacketKind|
                #[trigger] pns_fresh(log_pns(self.out_log@, k), packets_pns(s, k), self.sent(k).next_pn_spec()),
    {
        reveal(parts::wf_pn);
        assert(o.wf_pn());
        assert forall|k: PacketKind|
            #[trigger] pns_fresh(log_pns(self.out_log@, k), packets_pns(s, k), self.sent(k).next_pn_spec()) by {
            let l = log_pns(self.out_log@, k);
            let b = packets_pns(s, k);
            assert(pns_built(b, o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()));
            assert(pns_ok(l, o.sent(k).next_pn_spec())) by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
            assert forall|i: int, j: int| 0 <= i < l.len() && 0 <= j < b.len() implies #[trigger] l[i] < #[trigger] b[j] by {
                assert(l[i] < o.sent(k).next_pn_spec());
                assert(o.sent(k).next_pn_spec() <= b[j]);
            }
        }
    }

    /// `transmit_ok` and P6, for the packets of `d`, once `self` has committed it after `c`.
    pub(super) proof fn lemma_built_sent(&self, c: Connection, o: Connection, d: SpecOutDatagram)
        requires
            c.built_ok(o, d.packets),
            out_datagram_len(d) <= MAX_DATAGRAM,
            forall|j: PacketKind| #[trigger] self.sent(j) == c.sent(j),
            forall|j: PacketKind| #[trigger] self.recv(j) == c.recv(j),
            self.complete == c.complete,
            o.wf(),
            self.wf(),
            d.path == o.paths.active_spec(),
            self.paths_charged(c, d.path),
        ensures
            transmit_ok(o, *self, d),
            same_dcid(d),
            self.path_rules(o, d),
    {
        self.lemma_built_rules(c, o, d);
        assert forall|i: int| 0 <= i < d.packets.len() implies out_packet_wf(
            #[trigger] d.packets[i],
            self.sent(d.packets[i].kind).largest_acked_spec(),
        ) by {
            let k = d.packets[i].kind;
            assert(o.packet_built(d.packets[i]));
            assert(self.sent(k) == c.sent(k));
            assert(c.sent(k).largest_acked_spec() == o.sent(k).largest_acked_spec());
        }
        assert forall|i: int| 0 <= i < d.packets.len() implies o.sent((#[trigger] d.packets[i]).kind).next_pn_spec()
            <= d.packets[i].pn by {
            assert(o.packet_built(d.packets[i]));
        }
        assert forall|k: PacketKind| #[trigger] pns_ok(packets_pns(d.packets, k), self.sent(k).next_pn_spec()) by {
            assert(self.sent(k) == c.sent(k));
            assert(pns_built(packets_pns(d.packets, k), o.sent(k).next_pn_spec(), c.sent(k).next_pn_spec()));
        }
        assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies (
        #[trigger] d.packets[i].frames[j] matches SpecFrame::Ack(a) ==> forall|pn: u64|
            #[trigger] ack_contains(a, pn) ==> self.recv(d.packets[i].kind).seen().contains(pn)) by {
            let k = d.packets[i].kind;
            assert(o.packet_built(d.packets[i]));
            assert(self.recv(k) == c.recv(k));
            assert(c.recv(k).seen() == o.recv(k).seen());
        }
        assert forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && #[trigger] d.packets[i].frames[j]
                is HandshakeDone implies self.live(PacketKind::OneRtt) by {
            assert(o.packet_built(d.packets[i]));
        }
        assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets.len() implies #[trigger] d.packets[i].dcid
            == #[trigger] d.packets[j].dcid by {
            assert(o.packet_built(d.packets[i]));
            assert(o.packet_built(d.packets[j]));
        }
    }

    /// P12-P14 of a datagram from the data or close builders: on the active path, no PATH frame.
    pub(super) proof fn lemma_built_rules(&self, c: Connection, o: Connection, d: SpecOutDatagram)
        requires
            c.built_ok(o, d.packets),
            o.wf(),
            self.wf(),
            d.path == o.paths.active_spec(),
            self.paths_charged(c, d.path),
        ensures
            self.path_rules(o, d),
    {
        reveal(parts::wf_dcids); reveal(parts::wf_parts);
        reveal(Connection::path_rules);
        o.paths.lemma_wf();
        assert(self.paths.has(d.path)) by {
            assert(o.paths.has(d.path));
        }
        assert forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies !(#[trigger] d.packets[i].frames[j]
            is PathChallenge) && !(d.packets[i].frames[j] is PathResponse) by {
            assert(o.packet_built(d.packets[i]));
        }
        assert(self.dcid_unshared(d)) by {
            assert(o.paths.path(d.path).dcid is Some);
            assert forall|i: int| 0 <= i < d.packets.len() && #[trigger] d.packets[i].kind is OneRtt implies self.dcid_held(
                d.path,
                d.packets[i].dcid,
            ) by {
                assert(o.packet_built(d.packets[i]));
                assert(self.paths.path(d.path).dcid == o.paths.path(d.path).dcid);
                self.lemma_held(d.path, d.packets[i].dcid);
            }
        }
    }

    /// §9.5 for a path holding `c`: the pair conjunct of `wf_dcids`.
    pub(super) proof fn lemma_held(&self, q: PathId, c: Seq<u8>)
        requires
            self.wf(),
            self.paths.has(q),
            self.paths.path(q).dcid == Some(c),
        ensures
            self.dcid_held(q, c),
    {
        reveal(parts::wf_dcids);
    }

    /// Whether `paths.mtu_failed` holds for `q`.
    pub open(super) spec fn mtu_failed_at(&self, q: PathId) -> bool {
        self.paths.mtu_failed_spec(q)
    }

    /// Path `q` is in the path table.
    pub open(super) spec fn has_path(&self, q: PathId) -> bool {
        self.paths.has(q)
    }

    /// The path table is `o`'s.
    pub open(super) spec fn paths_kept(&self, o: Connection) -> bool {
        self.paths == o.paths
    }

    /// Path `q`'s amplification trace: its receives, sends and validation, in order (§8.1).
    pub open(super) spec fn amp_trace(&self, q: PathId) -> Seq<AmpEv> {
        self.paths.amp_trace(q)
    }

    /// How many bytes path `q` may be sent.
    pub open(super) spec fn budget_at(&self, q: PathId) -> u64 {
        self.paths.budget_spec(q)
    }

    /// P12 (§8.2.2): every PATH_RESPONSE in `d` is the oldest response `o` owed on `d`'s path, now
    /// moved to the taken ones. `wf` keeps the taken ones and the owed ones, in order, a subsequence
    /// of the challenges received on the path, so each echoes one challenge, once.
    pub open(super) spec fn responses_echoed(&self, o: Connection, d: SpecOutDatagram) -> bool {
        &&& one_response_at_most(d)
        &&& forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> (#[trigger] d.packets[i].frames[j] matches SpecFrame::PathResponse(
                x,
            ) ==> {
                let a = o.paths.path(d.path);
                let b = self.paths.path(d.path);
                &&& a.responses.len() > 0
                &&& x == a.responses[0]@
                &&& b.responses == a.responses.drop_first()
                &&& b.responses_taken == a.responses_taken.push(a.responses[0])
            })
    }

    /// §8.2.1 at the send: every PATH_CHALLENGE in `d` carries the data `self` owed on `d`'s path,
    /// which `next_challenge` drew.
    pub open(super) spec fn challenges_recorded(&self, d: SpecOutDatagram) -> bool {
        forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> (#[trigger] d.packets[i].frames[j] matches SpecFrame::PathChallenge(
                y,
            ) ==> {
                let a = self.paths.path(d.path);
                &&& a.owed
                &&& a.challenge is Some
                &&& y == a.challenge.unwrap().0@
            })
    }

    /// Path `q` holds DCID `c`, and any other path holding `c` has the `peer_used` `q` has.
    pub(super) open(super) spec fn dcid_held(&self, q: PathId, c: Seq<u8>) -> bool {
        &&& self.paths.path(q).dcid == Some(c)
        &&& forall|r: PathId|
            #[trigger] self.paths.has(r) && r != q && self.paths.path(r).dcid == Some(c)
                ==> self.paths.path(r).peer_used == self.paths.path(q).peer_used
    }

    /// P14 (§9.5), per state, at this send: a 1-RTT packet of `d` goes under the DCID `d`'s path
    /// holds, shared only as the NAT-rebinding MAY allows.
    pub open(super) spec fn dcid_unshared(&self, d: SpecOutDatagram) -> bool {
        forall|i: int|
            0 <= i < d.packets.len() && #[trigger] d.packets[i].kind is OneRtt ==> self.dcid_held(
                d.path,
                d.packets[i].dcid,
            )
    }

    /// P12-P14 together, `o` the connection before the datagram and `self` after. Opaque so their
    /// quantifiers stay out of `data_datagram`, which only passes this on.
    #[verifier::opaque]
    pub(super) open(super) spec fn path_rules(&self, o: Connection, d: SpecOutDatagram) -> bool {
        &&& self.responses_echoed(o, d)
        &&& o.challenges_recorded(d)
        &&& path_expanded(d, o.budget_at(d.path))
        &&& self.dcid_unshared(d)
    }

    /// `self` is `o` after a close of `n` bytes, sent as `o`'s closing state allowed: the first
    /// without a closing budget (the path's holds it), any later one charged to it.
    pub open(super) spec fn close_sent(&self, o: Connection, n: nat) -> bool {
        &&& n <= u64::MAX
        &&& o.lc.may_send_spec(n as u64)
        &&& self.lc.first_sent_spec()
        &&& !self.lc.owed_spec()
        &&& o.lc.first_sent_spec() ==> self.lc.budget_trace() == o.lc.budget_trace().push(AmpEv::Sent(n))
    }
}

/// `commit_record_b`'s work on `rs` alone (split for the rlimit): packet `p` of space `k` recorded as sent on `q` at
/// `max(now, clock)`, which it returns, with its descriptors (D19); an owed probe of `k` is consumed (A.9).
fn rs_record_b(rs: &mut RecSpaces, k: PacketKind, p: &OutPacket, now: u64, q: PathId, Tracked(bud): Tracked<&mut Budget>) -> (t: u64)
    requires
        old(rs).wf(),
        old(rs).view().cc.contains_key(q),
        out_packet_sized(p@),
        out_packet_len(p@) <= MAX_DATAGRAM,
        p@.frames.len() <= MAX_REC_FRAMES,
        p@.pn + 1 == old(rs).store(k).next_pn_spec(),
        forall|i: int| 0 <= i < old(rs).store(k).ents().len() ==> (#[trigger] old(rs).store(k).ents()[i]).0 < p@.pn,
        old(rs).view().records_total < crate::api::recovery::MAX_RECORDS,
        old(rs).view().space_gen[crate::api::recovery::sp(k)] == 0,
        old(rs).view().probes_owed[crate::api::recovery::sp(k)] > 0 || crate::api::recovery::send_room_spec(old(rs).view(), q)
            >= MAX_DATAGRAM,
        old(bud).n() >= c_tx_com(),
    ensures
        final(rs).wf(),
        crate::recovery::spaces::epochs_kept(old(rs).view(), final(rs).view()),
        t == if now > old(rs).clock() { now } else { old(rs).clock() },
        crate::api::recovery::rec_step_sent(old(rs).view(), final(rs).view(), k, p@.pn, t, q, out_packet_len(p@) as u64, true,
            old(rs).view().probes_owed[crate::api::recovery::sp(k)] > 0),
        final(rs).store(k).ents().len() > 0,
        final(rs).view().cc.dom() == old(rs).view().cc.dom(),
        final(rs).view().space_gen == old(rs).view().space_gen,
        final(rs).view().loss_time == old(rs).view().loss_time,
        forall|j: PacketKind| #[trigger] final(rs).store(j).next_pn_spec() == old(rs).store(j).next_pn_spec(),
        forall|j: PacketKind| #[trigger] final(rs).store(j).largest_acked_spec() == old(rs).store(j).largest_acked_spec(),
        forall|j: PacketKind| crate::api::recovery::sp(j) != crate::api::recovery::sp(k) ==> #[trigger] final(rs).store(j)
            == old(rs).store(j),
        final(rs).pieces(k) == old(rs).pieces(k).add(frame_pieces(p@.frames)),
        forall|j: PacketKind| crate::api::recovery::sp(j) != crate::api::recovery::sp(k) ==> #[trigger] final(rs).pieces(j)
            == old(rs).pieces(j),
        old(bud).n() - final(bud).n() <= c_tx_com(),
{
    proof {
        crate::rec_frames::lemma_frames_fit(p@.frames);
        crate::rec_frames::lemma_descs_len(p@.frames);
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
        rs.lemma_wf();
        assert(p.frames@.map_values(|f: Frame| f@) =~= p@.frames);
        assert forall|i: int| 0 <= i < p.frames@.len() implies crate::rec_frames::frame_fits(#[trigger] p.frames@[i]@) by {
            assert(p@.frames[i] == p.frames@[i]@);
        }
    }
    let size = packet_len(p);
    let c = rs.clock_val();
    let t = if now > c { now } else { c };
    let epoch = rs.epoch_core(q);
    let (owed, _) = rs.probe_state_core(k);
    let frames = crate::rec_frames::record_frames_b(p.frames.as_slice(), Tracked(bud));
    let rec = SentRecord {
        pn: p.pn,
        time: t,
        size: size as u64,
        path: q,
        epoch,
        ack_eliciting: true,
        path_datagram: false,
        acked_before: false,
        frames,
    };
    let ghost r0 = *rs;
    proof {
        crate::recovery::spaces::lemma_descs_pieces(p@.frames);
    }
    rs.on_sent_b(k, rec, owed, Tracked(bud));
    proof {
        assert(rs.store(k).ents().len() > 0);
        assert(rs.view().cc.dom() =~= r0.view().cc.dom());
        assert forall|j: PacketKind| #[trigger] rs.store(j).next_pn_spec() == r0.store(j).next_pn_spec()
            && rs.store(j).largest_acked_spec() == r0.store(j).largest_acked_spec() by {
            if crate::api::recovery::sp(j) != crate::api::recovery::sp(k) {
                assert(rs.store(j) == r0.store(j));
            } else {
                assert(j == k) by {
                    match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                }
            }
        }
    }
    t
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    /// QC6-CUT5: records ack-eliciting packet `p` of space `k` on `rs` (RFC 9002 A.5 `OnPacketSent`): its descriptors
    /// (D19), sent on the active path at `max(now, clock)` (QC6A2-R4); an owed probe of `k` is consumed (A.9), else
    /// the window's room pays (§7). The mirrors keep no record (QC6CUT4-R5).
    #[verifier::spinoff_prover]
    pub(super) fn commit_record_b(&mut self, k: PacketKind, p: &OutPacket, now: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).budgeted(),
            out_packet_sized(p@),
            out_packet_len(p@) <= MAX_DATAGRAM,
            p@.frames.len() <= MAX_REC_FRAMES,
            p@.pn + 1 == old(self).sent(k).next_pn_spec(),
            forall|i: int| 0 <= i < old(self).rs->0.store(k).ents().len() ==> (#[trigger] old(self).rs->0.store(k).ents()[i]).0
                < p@.pn,
            old(self).rec_room_ok(k),
            pend_of(old(self).pend@, k) == frame_pieces(p@.frames),
            pend_kept_but(pend_empty(), old(self).pend@, k),
            old(bud).n() >= c_tx_com(),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).sends_kept(*old(self)),
            final(self).seen_kept(*old(self)),
            forall|j: PacketKind| #[trigger] final(self).recv(j) == old(self).recv(j),
            final(self).tx_timers(*old(self), now),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_cut(*old(self), *final(self)),
            ({
                let (v0, v1) = (old(self).rs_view()->0, final(self).rs_view()->0);
                let t = if now > old(self).rs->0.clock() { now } else { old(self).rs->0.clock() };
                crate::api::recovery::rec_step_sent(v0, v1, k, p@.pn, t, old(self).paths.active_spec(), out_packet_len(p@) as u64, true,
                    v0.probes_owed[crate::api::recovery::sp(k)] > 0)
            }),
            old(bud).n() - final(bud).n() <= c_tx_com(),
    {
        proof { reveal(Connection::tx_frame); }
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
            self.paths.lemma_wf();
        }
        let ghost c0 = *self;
        let q = self.paths.active();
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
        let ghost r0 = rs;
        proof {
            rs.lemma_wf();
            assert(rs.view().cc.contains_key(q));
            assert(rs.store(k).next_pn_spec() == c0.sent(k).next_pn_spec());
        }
        let t = rs_record_b(&mut rs, k, p, now, q, Tracked(bud));
        self.rs = Some(rs);
        self.pend = Ghost(pend_empty());
        self.idle.on_eliciting_sent(now);
        proof {
            Connection::lemma_sent_conn(c0, *self, k);
            self.lemma_sent_timers(c0, k, now, p@.pn, t, q, out_packet_len(p@) as u64, r0.view().probes_owed[crate::api::recovery::sp(k)] > 0);
        }
    }

    /// QC6-CUT5: commits `p` on the budgeted chain: its packet number, its ACK and, ack-eliciting, its record on `rs`.
    #[verifier::spinoff_prover]
    pub(super) fn commit_space_packet_b(
        &mut self,
        k: PacketKind,
        p: &OutPacket,
        eliciting: bool,
        ack_only: bool,
        now: u64,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).budgeted(),
            old(self).wf(),
            p@.kind == k,
            p@.pn == old(self).sent(k).next_pn_spec(),
            p@.pn < PN_MAX,
            out_packet_sized(p@),
            out_packet_len(p@) <= MAX_DATAGRAM,
            p@.frames.len() <= MAX_REC_FRAMES,
            ack_ok(p@.frames, old(self).recv(k)),
            ack_only ==> old(self).recv(k).ack_only_allowed_spec() && p@.frames[0] is Ack,
            eliciting ==> old(self).rec_room_ok(k),
            pend_of(old(self).pend@, k) == frame_pieces(p@.frames),
            pend_kept_but(pend_empty(), old(self).pend@, k),
            !eliciting ==> old(self).settled(),
            old(bud).n() >= c_tx_com(),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).settled(),
            final(self).wf(),
            final(self).sent_kept(*old(self), k),
            final(self).sent(k).next_pn_spec() == p@.pn + 1,
            final(self).sent(k).inflight_spec() == old(self).sent(k).inflight_spec(),
            final(self).seen_kept(*old(self)),
            p@.frames[0] matches SpecFrame::Ack(a) ==> forall|u: u64|
                #[trigger] old(self).recv(k).unreported().contains(u) ==> ack_contains(a, u),
            p@.frames[0] is Ack ==> final(self).recv(k).unreported() == Set::<u64>::empty(),
            final(self).tx_timers(*old(self), now),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_cut(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= c_tx_com(),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        self.commit_pn(k);
        let ghost s1 = *self;
        proof {
            self.lemma_tx_same(s0, now);
        }
        if matches!(p.frames[0], Frame::Ack(_)) {
            proof {
                lemma_ack_reports(p@.frames[0]->Ack_0, s0.recv(k));
                assert(self.recv(k) == s0.recv(k));
            }
            self.commit_ack(k, ack_only);
            proof {
                assert forall|j: PacketKind| #[trigger] self.sent(j).inflight_spec() == s1.sent(j).inflight_spec() by {
                    assert(self.sent(j) == s1.sent(j)) by {
                        match j {
                            PacketKind::Initial => {},
                            PacketKind::Handshake => {},
                            PacketKind::OneRtt => {},
                        }
                    }
                }
                self.lemma_tx_same(s1, now);
                self.lemma_tx_trans(s1, s0, now);
            }
        }
        let ghost s2 = *self;
        if eliciting {
            proof {
                assert(self.rec_room_ok(k));
            }
            self.commit_record_b(k, p, now, Tracked(bud));
            proof {
                self.lemma_tx_trans(s2, s0, now);
                assert forall|j: PacketKind| #[trigger] self.recv(j).seen() == s2.recv(j).seen() by {}
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn build_space_packet_b(
        &mut self,
        k: PacketKind,
        room: usize,
        can_pad: bool,
        now: u64,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Option<(OutPacket, bool, bool)>)
        requires
            // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
            old(self).budgeted(),
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).live(k),
            old(self).polled@.len() == 0,
            old(self).sent(k).next_pn_spec() < PN_MAX,
            room <= MAX_DATAGRAM,
            // `room_for`'s reservation within a datagram: the packet fits `MAX_DATAGRAM` (its record's size, §14).
            forall|n: nat|
                #[trigger] min_pn_len(old(self).sent(k).next_pn_spec(), old(self).sent(k).largest_acked_spec(), n) ==> room
                    + old(self).header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= MAX_DATAGRAM,
            old(self).settled(),
            old(bud).n() >= c_tx_pkt(k),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).settled(),
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            r is None ==> final(self).polled@.len() == 0,
            r is None && final(self).phase_spec() is Open ==> final(self).tx_kept(*old(self)),
            r is None ==> final(self).now == old(self).now,
            final(self).tx_timers(*old(self), now),
            !(k is OneRtt) ==> final(self).polled == old(self).polled,
            r is None && final(self).phase_spec() is Open && old(self).recv(k).has_new_spec() && old(self).recv(k).full_ack_fits(
                now,
                old(self).local_tp.ack_delay_exponent,
                room as int,
            ) ==> !ack_is_due(
                old(self).recv(k),
                spec_ms_to_us(old(self).local_tp.max_ack_delay),
                now,
            ),
            // QC6CUT5-R1: an owed probe with a record slot and a byte of room goes out.
            final(self).phase_spec() is Open && old(self).probe_owed_spec(k) && old(self).rs_view()->0.records_total
                < crate::api::recovery::MAX_RECORDS && room >= 1 && (k is Initial ==> can_pad) ==> r is Some,
            r matches Some((p, eliciting, _)) ==> {
                &&& old(self).packet_ok(p@, k, room as nat)
                &&& polled_in_packet(final(self).polled@, p@)
                &&& k is Initial && eliciting ==> can_pad
                &&& eliciting == exists|i: int|
                    0 <= i < p@.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p@.frames[i]))
                // QC6-CUT5: the record is `rs`'s (`commit_record_b`); the mirrors keep none (QC6CUT4-R5).
                &&& final(self).sent(k).inflight_spec() == old(self).sent(k).inflight_spec()
                &&& final(self).sent(k).next_pn_spec() == p@.pn + 1
                &&& final(self).paths == old(self).paths
                &&& final(self).ids == old(self).ids
                &&& final(self).lc == old(self).lc
                &&& final(self).complete == old(self).complete
                &&& final(self).live_i == old(self).live_i
                &&& final(self).live_h == old(self).live_h
                &&& forall|j: PacketKind| j != k ==> #[trigger] final(self).sent(j).next_pn_spec()
                    == old(self).sent(j).next_pn_spec()
                &&& forall|j: PacketKind| #[trigger] final(self).sent(j).largest_acked_spec()
                    == old(self).sent(j).largest_acked_spec()
                &&& forall|j: PacketKind| #[trigger] final(self).recv(j).seen() == old(self).recv(j).seen()
            },
            old(bud).n() - final(bud).n() <= c_tx_pkt(k),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof { reveal(Connection::tx_frame); }
        let ghost s0 = *self;
        let (p, eliciting, ack_only) = match self.collect_frames_b(k, room, can_pad, now, Tracked(bud)) {
            Some(x) => x,
            None => {
                proof {
                    if self.phase_spec() is Open {
                        self.lemma_tx_kept_timers(s0, now);
                    } else {
                        self.lemma_tx_closed(s0, now);
                    }
                }
                return None;
            },
        };
        proof {
            self.lemma_tx_kept_timers(s0, now);
            assert(self.recv(k) == s0.recv(k));
            assert(self.sent(k) == s0.sent(k));
            assert(self.inflight_total() == s0.inflight_total());
        }
        let ghost s1 = *self;
        let ghost c1 = *self;
        proof {
            assert(min_pn_len(s0.sent(k).next_pn_spec(), s0.sent(k).largest_acked_spec(), p@.pn_len as nat));
            assert(out_packet_len(p@) <= MAX_DATAGRAM);
            assert(self.rec_room_ok(k) == s0.rec_room_ok(k));
            lemma_tx_com();
        }
        self.commit_space_packet_b(k, &p, eliciting, ack_only, now, Tracked(bud));
        proof {
            Connection::lemma_stx_cut(c1, *self);
            Connection::lemma_stx_trans(s0, c1, *self);
            self.lemma_tx_trans(s1, s0, now);
            self.lemma_sent_kept(s1, k);
            assert(self.seen_kept(s0));
            self.lemma_seen_kept(s0);
            assert(s1.sent_i == s0.sent_i && s1.sent_h == s0.sent_h && s1.sent_1 == s0.sent_1);
            assert forall|j: PacketKind| #[trigger] s1.sent(j) == s0.sent(j) by {
                match j {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
        Some((p, eliciting, ack_only))
    }
}

} // verus!
