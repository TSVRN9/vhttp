//! Transmit: building datagrams (data, path) and `poll_transmit`.

use super::*;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

impl Connection {
    pub fn is_live(&self, k: PacketKind) -> (r: bool)
        ensures
            r == self.live(k),
    {
        match k {
            PacketKind::Initial => self.live_i,
            PacketKind::Handshake => self.live_h,
            PacketKind::OneRtt => self.complete,
        }
    }

    /// Adds the next packet of space `k`, if it is live, due and fits what is left of `budget`.
    #[verifier::spinoff_prover]
    pub(super) fn add_space_packet(
        &mut self,
        k: PacketKind,
        budget: usize,
        can_pad: bool,
        now: u64,
        d: &mut OutDatagram,
        pad: &mut bool,
        Ghost(o): Ghost<Connection>,
    )
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            old(self).live(k) ==> old(self).sent(k).next_pn_spec() < PN_MAX,
            old(d)@.packets.len() == 0 ==> now == old(self).now,
            old(self).built_ok(o, old(d)@.packets),
            old(d)@.packets.len() <= 2,
            out_datagram_sized(old(d)@),
            budget <= MAX_DATAGRAM,
            out_datagram_len(old(d)@) <= budget,
            *old(pad) == has_eliciting_initial(old(d)@.packets),
            *old(pad) ==> can_pad,
        ensures
            final(self).budgeted() == old(self).budgeted(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            !(k is OneRtt) ==> final(self).polled@.len() == 0,
            !(final(self).phase_spec() is Open) ==> final(self).polled@.len() == 0,
            final(d)@.path == old(d)@.path,
            final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).now == old(self).now,
            final(self).tx_timers(*old(self), now),
            final(self).phase_spec() is Open && old(d)@.packets.len() == 0 && final(d)@.packets.len() == 0
                && budget == old(self).left_for_ack() ==> later(final(self).ack_term(k), now),
            final(self).phase_spec() is Open && final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).tx_kept(*old(self)),
            final(self).phase_spec() is Open ==> final(d)@.packets.len() >= old(d)@.packets.len(),
            final(self).phase_spec() is Open ==> {
                &&& final(self).built_ok(o, final(d)@.packets)
                &&& final(d)@.packets.len() <= old(d)@.packets.len() + 1
                &&& out_datagram_sized(final(d)@)
                &&& out_datagram_len(final(d)@) <= budget
                &&& *final(pad) == has_eliciting_initial(final(d)@.packets)
                &&& *final(pad) ==> can_pad
                &&& polled_placed(final(self).polled@, final(d)@)
                &&& forall|j: PacketKind| j != k ==> #[trigger] final(self).sent(j).next_pn_spec()
                    == old(self).sent(j).next_pn_spec()
            },
    {
        proof { reveal(parts::wf_parts); }
        let ghost s = d@.packets;
        proof {
            assert(polled_placed(self.polled@, d@));
            self.lemma_tx_same(*old(self), now);
            assert(self.tx_kept(*old(self)));
        }
        if !self.is_live(k) {
            return;
        }
        let left = budget - datagram_len(d);
        let room = match self.room_for(k, left) {
            Some(r) => r,
            None => return,
        };
        let (p, eliciting, _) = match self.build_space_packet(k, room, can_pad, now) {
            Some(x) => x,
            None => {
                proof {
                    if self.phase_spec() is Open {
                        (*old(self)).recv(k).lemma_owed_has_new();
                        self.lemma_ack_term_kept(*old(self), k);
                        if s.len() == 0 {
                            assert(out_datagram_len(d@) == 0);
                            assert(left == budget);
                            if budget == (*old(self)).left_for_ack() && (*old(self)).ack_fits(k) && (*old(self)).recv(k).eliciting_since_ack() > 0 {
                                assert((*old(self)).recv(k).full_ack_fits(now, (*old(self)).local_tp.ack_delay_exponent, room as int));
                                assert(!ack_is_due((*old(self)).recv(k), spec_ms_to_us((*old(self)).local_tp.max_ack_delay), now));
                            }
                        }
                        self.lemma_built_kept(*old(self), o, s);
                        self.lemma_tx_kept(*old(self));
                        assert(polled_placed(self.polled@, d@));
                    }
                }
                return;
            },
        };
        let ghost v = p@;
        d.packets.push(p);
        if matches!(k, PacketKind::Initial) && eliciting {
            *pad = true;
        }
        proof {
            let s2 = s.push(v);
            assert(d@.packets =~= s2);
            assert((*old(self)).packet_ok(v, k, room as nat));
            self.lemma_built_push(*old(self), o, s, v);
            assert(s2.drop_last() =~= s);
            assert(s2.last() == v);
            // `room_for`'s reservation, at the length `collect_frames` chose.
            assert(min_pn_len((*old(self)).sent(k).next_pn_spec(), (*old(self)).sent(k).largest_acked_spec(), v.pn_len as nat));
            assert(in_tail(self.polled@, v.frames, 0));
            lemma_space_pushed(s, v, d@, self.polled@, *old(pad), *pad, k, eliciting);
        }
    }

    /// Pads the packets built so far to 1200 bytes.
    #[verifier::spinoff_prover]
    pub(super) fn pad_built(&self, d: &mut OutDatagram, Ghost(o): Ghost<Connection>)
        requires
            self.built_ok(o, old(d)@.packets),
            1 <= old(d)@.packets.len() <= 3,
            out_datagram_sized(old(d)@),
            out_datagram_len(old(d)@) <= MIN_INITIAL_DATAGRAM,
            polled_placed(self.polled@, old(d)@),
        ensures
            final(d)@.path == old(d)@.path,
            final(d)@.packets.len() == old(d)@.packets.len(),
            self.built_ok(o, final(d)@.packets),
            out_datagram_sized(final(d)@),
            out_datagram_len(final(d)@) == MIN_INITIAL_DATAGRAM,
            polled_placed(self.polled@, final(d)@),
            has_eliciting_initial(final(d)@.packets) == has_eliciting_initial(old(d)@.packets),
    {
        let ghost s = d@.packets;
        let ghost placed = self.polled@;
        pad_datagram(d, MIN_INITIAL_DATAGRAM);
        proof {
            let s2 = d@.packets;
            let i = choose|i: int|
                #![trigger s2[i]]
                0 <= i < s.len() && s2 == s.update(i, padded(s[i], (s2[i].padding - s[i].padding) as nat))
                    && s2[i].padding >= s[i].padding;
            self.lemma_built_padded(o, s, s2, i, (s2[i].padding - s[i].padding) as nat);
            assert forall|m: int| 0 <= m < placed.len() implies frame_in_datagram(d@, #[trigger] placed[m]) by {
                let (x, y) = choose|x: int, y: int|
                    0 <= x < s.len() && 0 <= y < s[x].frames.len() && #[trigger] s[x].frames[y] == placed[m];
                assert(s2[x].frames[y] == s[x].frames[y]);
            }
        }
    }

    /// A packet of each space with something due, into the empty `d`. The split keeps
    /// `data_datagram` within rlimit 3.
    #[verifier::spinoff_prover]
    pub(super) fn add_spaces(
        &mut self,
        budget: usize,
        can_pad: bool,
        now: u64,
        d: &mut OutDatagram,
        pad: &mut bool,
        Ghost(o): Ghost<Connection>,
    )
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            now == old(self).now,
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            forall|k: PacketKind| #[trigger] old(self).live(k) ==> old(self).sent(k).next_pn_spec() < PN_MAX,
            old(self).built_ok(o, old(d)@.packets),
            old(d)@.packets.len() == 0,
            out_datagram_sized(old(d)@),
            budget <= MAX_DATAGRAM,
            budget == old(self).left_for_ack(),
            !*old(pad),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            !(final(self).phase_spec() is Open) ==> final(self).polled@.len() == 0,
            final(d)@.path == old(d)@.path,
            final(self).tx_timers(*old(self), now),
            final(self).phase_spec() is Open ==> {
                &&& final(self).built_ok(o, final(d)@.packets)
                &&& final(d)@.packets.len() <= 3
                &&& out_datagram_sized(final(d)@)
                &&& out_datagram_len(final(d)@) <= budget
                &&& *final(pad) == has_eliciting_initial(final(d)@.packets)
                &&& *final(pad) ==> can_pad
                &&& polled_placed(final(self).polled@, final(d)@)
                &&& final(d)@.packets.len() == 0 ==> final(self).acks_later(now)
            },
    {
        let ghost s00 = *self;
        proof {
            self.lemma_tx_same(s00, now);
            assert(has_eliciting_initial(d@.packets) == *pad);
            assert(out_datagram_len(d@) == 0);
            assert(self.live(PacketKind::Initial) ==> self.sent(PacketKind::Initial).next_pn_spec() < PN_MAX);
            assert(self.live(PacketKind::Handshake) ==> self.sent(PacketKind::Handshake).next_pn_spec() < PN_MAX);
            assert(self.live(PacketKind::OneRtt) ==> self.sent(PacketKind::OneRtt).next_pn_spec() < PN_MAX);
        }
        // A packet number that cannot be encoded closes silently (`collect_frames`). An earlier space's
        // packet is then recorded and unsent, harmless once Closed; OneRtt runs last, so no polled
        // frame is at risk.
        self.add_space_packet(PacketKind::Initial, budget, can_pad, now, d, pad, Ghost(o));
        if !matches!(self.lc.phase(), Phase::Open) {
            return;
        }
        let ghost s01 = *self;
        let ghost l0 = d@.packets.len();
        self.add_space_packet(PacketKind::Handshake, budget, can_pad, now, d, pad, Ghost(o));
        if !matches!(self.lc.phase(), Phase::Open) {
            proof {
                self.lemma_tx_trans(s01, s00, now);
            }
            return;
        }
        proof {
            self.lemma_tx_trans(s01, s00, now);
        }
        let ghost s02 = *self;
        let ghost l1 = d@.packets.len();
        self.add_space_packet(PacketKind::OneRtt, budget, can_pad, now, d, pad, Ghost(o));
        if !matches!(self.lc.phase(), Phase::Open) {
            proof {
                self.lemma_tx_trans(s02, s00, now);
            }
            return;
        }
        proof {
            self.lemma_tx_trans(s02, s00, now);
        }
        proof {
            if d@.packets.len() == 0 {
                assert(l0 == 0 && l1 == 0);
                self.lemma_no_packet_acks(s01, s02, now);
            }
        }
    }

    /// The ordinary datagram of the Open state: a packet of each space with something due.
    #[verifier::spinoff_prover]
    pub(super) fn data_datagram(&mut self, now: u64, Ghost(o): Ghost<Connection>) -> (r: Option<OutDatagram>)
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            now == old(self).now,
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
            forall|k: PacketKind| #[trigger] old(self).live(k) ==> old(self).sent(k).next_pn_spec() < PN_MAX,
        ensures
            final(self).budgeted() == old(self).budgeted(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == match r {
                Some(d) => old(self).out_log().push(d@),
                None => old(self).out_log(),
            },
            final(self).polled().len() > 0 ==> r is Some,
            r matches Some(d) ==> {
                &&& transmit_ok(o, *final(self), d@)
                &&& polled_placed(final(self).polled(), d@)
                &&& initial_padded(d@)
                &&& same_dcid(d@)
                &&& !o.mtu_failed_at(d@.path)
                &&& final(self).path_rules(o, d@)
            },
            final(self).tx_timers(*old(self), now),
            r is None ==> final(self).acks_later(now),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s00 = *self;
        proof {
            self.lemma_tx_same(s00, now);
        }
        // One datagram per call (the shell loops), one CRYPTO frame per space per packet.
        let q = self.paths.active();
        proof {
            self.paths.lemma_wf();
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
        //# If a QUIC endpoint determines that the PMTU between any pair of local
        //# and remote IP addresses cannot support the smallest allowed maximum
        //# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
        //# packets, except for those in PMTU probes or those containing
        //# CONNECTION_CLOSE frames, on the affected path.
        // P17: the send gate, local to this body.
        if self.paths.mtu_failed(q) {
            proof {
                assert forall|k: PacketKind| later(#[trigger] self.ack_term(k), now) by {
                    assert(!self.ack_fits(k));
                }
            }
            return None;
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
        //# The server MUST also limit the number of bytes it sends before
        //# validating the address of the client; see Section 8.
        let b = self.paths.budget(q);
        let budget = if b > MAX_DATAGRAM as u64 {
            MAX_DATAGRAM
        } else {
            b as usize
        };
        let can_pad = budget >= MIN_INITIAL_DATAGRAM;
        let mut d = OutDatagram { path: q, packets: Vec::new() };
        let mut pad = false;
        proof {
            self.lemma_built_empty(o);
            assert(d@.packets =~= Seq::<SpecOutPacket>::empty());
            assert(self.live(PacketKind::Initial) ==> self.sent(PacketKind::Initial).next_pn_spec() < PN_MAX);
            assert(self.live(PacketKind::Handshake) ==> self.sent(PacketKind::Handshake).next_pn_spec() < PN_MAX);
            assert(self.live(PacketKind::OneRtt) ==> self.sent(PacketKind::OneRtt).next_pn_spec() < PN_MAX);
        }
        self.add_spaces(budget, can_pad, now, &mut d, &mut pad, Ghost(o));
        if !matches!(self.lc.phase(), Phase::Open) {
            return None;
        }
        if d.packets.len() == 0 {
            proof {
                if self.polled@.len() > 0 {
                    assert(frame_in_datagram(d@, self.polled@[0]));
                }
            }
            return None;
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
        //# Similarly, a server MUST expand the payload of all UDP
        //# datagrams carrying ack-eliciting Initial packets to at least the
        //# smallest allowed maximum datagram size of 1200 bytes.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
        //= type=exception
        //= reason=client-only
        //# A client MUST expand the payload of all UDP datagrams carrying
        //# Initial packets to at least the smallest allowed maximum datagram
        //# size of 1200 bytes by adding PADDING frames to the Initial packet or
        //# by coalescing the Initial packet; see Section 12.2.
        if pad {
            self.pad_built(&mut d, Ghost(o));
        }
        proof {
            self.lemma_built_fresh(o, d@.packets);
            assert(self.paths == o.paths);
        }
        let ghost c = *self;
        self.commit_datagram(q, &d);
        proof {
            self.lemma_only_logged(c);
            self.lemma_built_sent(c, o, d@);
            assert(self.tx_timers(c, now));
            self.lemma_tx_trans(c, s00, now);
        }
        Some(d)
    }

    /// The length of the 1-RTT packet of PATH frames owed on `q`, with packet number length `n`.
    pub(super) open(super) spec fn path_packet_len(&self, q: PathId, n: nat) -> nat {
        let p = self.paths.path(q);
        (1 + p.dcid->0.len() + n + 9 * ((if p.responses.len() > 0 {
            1int
        } else {
            0
        }) + (if p.owed {
            1int
        } else {
            0
        })) + AEAD_TAG_LEN) as nat
    }

    /// The first path in table order with a PATH frame owed, a DCID to send it under, and room for it:
    /// the path, whether to expand to 1200, and the packet number length, which is None if the next
    /// packet number cannot be encoded. Skipped paths keep what they are owed.
    #[verifier::spinoff_prover]
    pub(super) fn choose_path(&self) -> (r: Option<(PathId, bool, Option<u8>)>)
        requires
            self.wf(),
        ensures
            r matches Some((q, padded, Some(n))) ==> {
                &&& self.paths.has(q)
                &&& self.paths.path(q).dcid is Some
                &&& self.paths.path(q).responses.len() > 0 || self.paths.path(q).owed
                &&& self.sent(PacketKind::OneRtt).next_pn_spec() < PN_MAX
                &&& min_pn_len(
                    self.sent(PacketKind::OneRtt).next_pn_spec(),
                    self.sent(PacketKind::OneRtt).largest_acked_spec(),
                    n as nat,
                )
                &&& padded == (self.paths.budget_spec(q) >= 1200)
                &&& !padded ==> self.path_packet_len(q, n as nat) <= self.paths.budget_spec(q)
                &&& self.paths.mtu_failed_spec(q) ==> padded
            },
    {
        proof { reveal(parts::wf_parts); }
        let n = self.paths.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                n == self.paths.ids().len(),
                i <= n,
            decreases n - i,
        {
            proof { reveal(parts::wf_parts); }
            let q = self.path_at(i);
            i += 1;
            let resp = self.paths.has_response(q);
            let chal = self.paths.challenge_owed(q);
            // §9.5: no DCID, nothing sent; there is no fallback to another CID.
            let dlen = match self.paths.dcid(q) {
                Some(c) => c.len(),
                None => continue,
            };
            if !resp && !chal {
                continue;
            }
            let pn_len = match self.next_pn_len(PacketKind::OneRtt) {
                Some(l) => l,
                None => return Some((q, false, None)),
            };
            proof {
                self.paths.lemma_wf();
                assert(path_ok(self.paths.path(q)));
            }
            let b = self.paths.budget(q);
            //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
            //# An endpoint MUST expand datagrams that contain a PATH_CHALLENGE frame
            //# to at least the smallest allowed maximum datagram size of 1200 bytes,
            //# unless the anti-amplification limit for the path does not permit
            //# sending a datagram of this size.
            //
            //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
            //# An endpoint MUST expand datagrams that contain a PATH_RESPONSE frame
            //# to at least the smallest allowed maximum datagram size of 1200 bytes.
            //
            //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
            //# However, an endpoint MUST NOT expand the
            //# datagram containing the PATH_RESPONSE if the resulting data exceeds
            //# the anti-amplification limit.
            let padded = b >= MIN_INITIAL_DATAGRAM as u64;
            let frames: usize = (if resp { 1 } else { 0 }) + (if chal { 1 } else { 0 });
            let len = 1 + dlen + pn_len as usize + 9 * frames + AEAD_TAG_LEN;
            // P17: a failed path is Validated, so `padded` holds there short of 2^64 bytes sent. Nothing
            // in `wf` says so, hence the guard.
            if padded || (len as u64 <= b && !self.paths.mtu_failed(q)) {
                return Some((q, padded, Some(pn_len)));
            }
        }
        None
    }

    /// The frames owed on `q`: its oldest response and its owed challenge, taken.
    #[verifier::spinoff_prover]
    pub(super) fn take_path_frames(&mut self, q: PathId, padded: bool, now: u64) -> (r: Vec<Frame>)
        requires
            old(self).wf(),
            old(self).paths.has(q),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).pend == old(self).pend,
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            kept(old(self).paths, final(self).paths, q),
            ({
                let a = old(self).paths.path(q);
                let b = final(self).paths.path(q);
                &&& b.dcid == a.dcid
                &&& b.peer_used == a.peer_used
                &&& b.budget == a.budget
                &&& a.responses.len() > 0 ==> b.responses == a.responses.drop_first() && b.responses_taken
                    == a.responses_taken.push(a.responses[0])
                &&& a.owed ==> b.challenge is Some && b.challenge.unwrap().2 == padded
                &&& r@.len() == (if a.responses.len() > 0 { 1int } else { 0 }) + (if a.owed { 1int } else { 0 })
                &&& path_frames_ok(frames_view(r@))
                &&& frames_view(r@) == path_frames_of(a)
            }),
            final(self).tx_timers(*old(self), now),
            final(self).budgeted() == old(self).budgeted(),
    {
        // `kept`'s quantifier meets every path term of `wf`: it is opened only for the two `ids`
        // facts below, in `lemma_kept_steps` and in `lemma_path_timers`. The DCID and frame facts are the lemmas'.
        hide(kept);
        hide(path_frames_ok);
        proof { reveal(Connection::tx_frame); }
        let ghost s0 = *self;
        let mut fs: Vec<Frame> = Vec::new();
        proof {
            Connection::lemma_parts_facts(s0);
            assert(frames_view(fs@) =~= Seq::<SpecFrame>::empty());
            assert(path_frames_ok(Seq::<SpecFrame>::empty())) by {
                reveal(path_frames_ok);
            }
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
        //# On receiving a PATH_CHALLENGE frame, an endpoint MUST respond by
        //# echoing the data contained in the PATH_CHALLENGE frame in a
        //# PATH_RESPONSE frame.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
        //# An endpoint MUST NOT send more than one PATH_RESPONSE frame in
        //# response to one PATH_CHALLENGE frame; see Section 13.3.
        if let Some(x) = self.paths.take_response(q) {
            let f = Frame::PathResponse(x);
            let ghost g = f@;
            fs.push(f);
            proof {
                assert(frames_view(fs@) =~= Seq::<SpecFrame>::empty().push(g));
                lemma_path_frame_push(Seq::<SpecFrame>::empty(), g);
            }
        }
        let ghost v1 = frames_view(fs@);
        let ghost p1 = self.paths;
        proof {
            assert(p1.ids() == s0.paths.ids()) by {
                reveal(kept);
            }
        }
        if let Some(y) = self.paths.take_challenge(q, padded, now) {
            let f = Frame::PathChallenge(y);
            let ghost g = f@;
            fs.push(f);
            proof {
                assert(frames_view(fs@) =~= v1.push(g));
                lemma_path_frame_push(v1, g);
            }
        }
        proof {
            assert(frames_view(fs@) =~= path_frames_of(s0.paths.path(q)));
            lemma_kept_steps(s0.paths, p1, self.paths, q);
            assert(self.paths.ids() == s0.paths.ids()) by {
                reveal(kept);
            }
            self.lemma_path_edit(s0, q);
            assert(self.paths.has(self.hs_path)) by {
                reveal(kept);
            }
            Connection::paths_edit_preserves_wf_parts(s0, *self);
            self.lemma_dcids_same(s0, q);
            self.lemma_path_timers(s0, q, now);
        }
        fs
    }

    /// `take_path_frames`'s timers: only path `q`'s challenge moved, to `now` (split from
    /// `take_path_frames` for the rlimit).
    pub(super) proof fn lemma_path_timers(&self, s0: Connection, q: PathId, now: u64)
        requires
            *self == (Connection { paths: self.paths, ..s0 }),
            kept(s0.paths, self.paths, q),
            s0.paths.has(q),
            s0.paths.path(q).owed ==> self.paths.path(q).challenge is Some && self.paths.path(q).challenge.unwrap().1 == now,
            !s0.paths.path(q).owed ==> self.paths.path(q).challenge == s0.paths.path(q).challenge && self.paths.path(q).owed == s0.paths.path(q).owed,
            self.paths.path(q).state == s0.paths.path(q).state,
            self.paths.path(q).budget == s0.paths.path(q).budget,
        ensures
            self.tx_timers(s0, now),
    {
        reveal(Connection::tx_timers);
        assert(self.amp_blocked_spec() || !s0.amp_blocked_spec());
        assert forall|k: PacketKind| #[trigger] self.sent(k).inflight_spec() == s0.sent(k).inflight_spec() by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|r: PathId|
            #[trigger] self.paths.has(r) && timed(self.paths.path(r)) implies s0.paths.has(r) && (self.paths.path(r).challenge
                == s0.paths.path(r).challenge && timed(s0.paths.path(r)) || now <= self.paths.path(r).challenge.unwrap().1) by {
            if r != q {
                assert(self.paths.path(r) == s0.paths.path(r));
            }
        }
    }

    /// The 1-RTT packet of `fs` on `q`, under `q`'s DCID. Its packet number is not taken yet.
    #[verifier::spinoff_prover]
    pub(super) fn path_packet(&self, q: PathId, fs: Vec<Frame>, pn_len: u8) -> (p: OutPacket)
        requires
            self.wf(),
            self.paths.has(q),
            self.paths.path(q).dcid is Some,
            1 <= fs@.len() <= 2,
            path_frames_ok(frames_view(fs@)),
            min_pn_len(self.sent(PacketKind::OneRtt).next_pn_spec(), self.sent(PacketKind::OneRtt).largest_acked_spec(), pn_len as nat),
        ensures
            p@.kind is OneRtt,
            p@.pn == self.sent(PacketKind::OneRtt).next_pn_spec(),
            Some(p@.dcid) == self.paths.path(q).dcid,
            p@.frames == frames_view(fs@),
            p@.pn_len == pn_len,
            p@.padding == 0,
            out_packet_wf(p@, self.sent(PacketKind::OneRtt).largest_acked_spec()),
            out_packet_len(p@) == 1 + p@.dcid.len() + pn_len + 9 * fs@.len() + AEAD_TAG_LEN,
    {
        proof { reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            assert(path_ok(self.paths.path(q)));
            self.sent(PacketKind::OneRtt).lemma_wf();
        }
        let dcid = match self.paths.dcid(q) {
            Some(d) => slice_to_vec(d),
            None => {
                proof {
                    assert(false);
                }
                Vec::new()
            },
        };
        let ghost frames = frames_view(fs@);
        let p = OutPacket {
            kind: PacketKind::OneRtt,
            dcid,
            scid: Vec::new(),
            pn: self.sent_1.next_pn(),
            pn_len,
            frames: fs,
            padding: 0,
            spin: self.spin,
        };
        proof {
            assert(p@.frames == frames);
        }
        p
    }

    /// The one packet `p` of `d`, numbered `o`'s next, is fresh once `self` has taken its number.
    pub(super) proof fn lemma_one_fresh(&self, o: Connection, d: SpecOutDatagram, p: SpecOutPacket)
        requires
            o.wf(),
            d.packets == seq![p],
            p.kind is OneRtt,
            p.pn == o.sent_1.next_pn_spec(),
            self.sent_1.next_pn_spec() == p.pn + 1,
            self.out_log@ == o.out_log@,
        ensures
            forall|k: PacketKind|
                #[trigger] pns_fresh(log_pns(self.out_log@, k), packets_pns(d.packets, k), self.sent(k).next_pn_spec()),
    {
        reveal(parts::wf_pn);
        let s = d.packets;
        assert(o.wf_pn());
        assert forall|k: PacketKind|
            #[trigger] pns_fresh(log_pns(self.out_log@, k), packets_pns(s, k), self.sent(k).next_pn_spec()) by {
            let l = log_pns(self.out_log@, k);
            let b = packets_pns(s, k);
            lemma_one_packet(p, k);
            if k is OneRtt {
                assert(pns_ok(l, o.sent_1.next_pn_spec()));
                assert forall|i: int, j: int| 0 <= i < l.len() && 0 <= j < b.len() implies #[trigger] l[i] < #[trigger] b[j] by {
                    assert(b[j] == p.pn);
                    assert(l[i] < o.sent_1.next_pn_spec());
                }
            }
        }
    }

    /// `transmit_ok` and the shape of a one-packet datagram of PATH frames.
    pub(super) proof fn lemma_one_sent(&self, o: Connection, d: SpecOutDatagram, p: SpecOutPacket)
        requires
            d.packets == seq![p],
            out_datagram_len(d) <= MAX_DATAGRAM,
            p.kind is OneRtt,
            p.pn == o.sent_1.next_pn_spec(),
            out_packet_wf(p, o.sent_1.largest_acked_spec()),
            forall|j: int|
                0 <= j < p.frames.len() ==> #[trigger] p.frames[j] is PathResponse || p.frames[j] is PathChallenge,
            self.sent_1.next_pn_spec() == p.pn + 1,
            self.sent_1.largest_acked_spec() == o.sent_1.largest_acked_spec(),
        ensures
            transmit_ok(o, *self, d),
            same_dcid(d),
            initial_padded(d),
    {
        let s = d.packets;
        assert(forall|i: int| 0 <= i < s.len() ==> i == 0 && #[trigger] s[i] == p);
        assert forall|k: PacketKind| #[trigger] pns_ok(packets_pns(s, k), self.sent(k).next_pn_spec()) by {
            lemma_one_packet(p, k);
        }
        if has_eliciting_initial(s) {
            let (a, b) = choose|a: int, b: int|
                0 <= a < s.len() && s[a].kind is Initial && 0 <= b < s[a].frames.len() && ack_eliciting(
                    spec_frame_type(#[trigger] s[a].frames[b]),
                );
            assert(s[a] == p);
        }
    }

    /// `send_path_datagram`'s timers: only the idle timer moved since `c2`, to `now` at the latest
    /// (split from `send_path_datagram` for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_idle_timers(&self, c2: Connection, s0: Connection, now: u64)
        requires
            c2.tx_timers(s0, now),
            *self == (Connection { idle: self.idle, ..c2 }),
            self.idle.last == c2.idle.last || self.idle.last == now,
        ensures
            self.tx_timers(s0, now),
    {
        reveal(Connection::tx_timers);
        if !(self.lc.phase_spec() is Closed) {
            assert forall|k: PacketKind|
                #[trigger] self.sent(k).inflight_spec() == s0.sent(k).inflight_spec() || (self.sent(k).inflight_spec().len() > 0
                    && now <= self.sent(k).inflight_spec().last().time) by {
                assert(c2.sent(k).inflight_spec() == s0.sent(k).inflight_spec() || (c2.sent(k).inflight_spec().len() > 0
                    && now <= c2.sent(k).inflight_spec().last().time));
                assert(self.sent(k) == c2.sent(k)) by {
                    match k {
                        PacketKind::Initial => {},
                        PacketKind::Handshake => {},
                        PacketKind::OneRtt => {},
                    }
                }
            }
            assert forall|r: PathId|
                #[trigger] self.paths.has(r) && timed(self.paths.path(r)) implies s0.paths.has(r) && (self.paths.path(r).challenge
                    == s0.paths.path(r).challenge && timed(s0.paths.path(r)) || now <= self.paths.path(r).challenge.unwrap().1) by {
                assert(c2.paths.has(r) && timed(c2.paths.path(r)));
            }
            assert forall|k: PacketKind| #[trigger] self.rs_term(k) == c2.rs_term(k) by {}
        }
    }

    /// P12-P14's frame rules for a one-packet datagram of `q`'s owed PATH frames (split from
    /// `send_path_datagram` for the rlimit).
    pub(super) proof fn lemma_path_frames_rules(&self, o: Connection, d: SpecOutDatagram, w: SpecOutPacket, q: PathId)
        requires
            d.packets == seq![w],
            d.path == q,
            w.kind is OneRtt,
            w.frames == path_frames_of(o.paths.path(q)),
            path_ok(o.paths.path(q)),
            o.paths.path(q).responses.len() > 0 ==> self.paths.path(q).responses == o.paths.path(q).responses.drop_first()
                && self.paths.path(q).responses_taken == o.paths.path(q).responses_taken.push(o.paths.path(q).responses[0]),
            self.dcid_held(q, w.dcid),
        ensures
            only_path_frames(d),
            o.challenges_recorded(d),
            self.responses_echoed(o, d),
            self.dcid_unshared(d),
    {
        let sf = path_frames_of(o.paths.path(q));
        lemma_path_frames_of(o.paths.path(q));
        assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies #[trigger] d.packets[i].frames[j]
            is PathResponse || d.packets[i].frames[j] is PathChallenge by {
            assert(d.packets[i] == w);
            assert(w.frames[j] == sf[j]);
        }
        assert(o.challenges_recorded(d)) by {
            assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies (#[trigger] d.packets[i].frames[j] matches SpecFrame::PathChallenge(
                y,
            ) ==> {
                let a = o.paths.path(d.path);
                &&& a.owed
                &&& a.challenge is Some
                &&& y == a.challenge.unwrap().0@
            }) by {
                assert(d.packets[i] == w);
                assert(w.frames[j] == sf[j]);
            }
        }
        assert(self.responses_echoed(o, d)) by {
            assert forall|i1: int, j1: int, i2: int, j2: int|
                0 <= i1 < d.packets.len() && 0 <= j1 < d.packets[i1].frames.len() && 0 <= i2 < d.packets.len() && 0 <= j2
                    < d.packets[i2].frames.len() && #[trigger] d.packets[i1].frames[j1] is PathResponse
                    && #[trigger] d.packets[i2].frames[j2] is PathResponse implies i1 == i2 && j1 == j2 by {
                assert(d.packets[i1] == w && d.packets[i2] == w);
                assert(w.frames[j1] == sf[j1] && w.frames[j2] == sf[j2]);
            }
            assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies (#[trigger] d.packets[i].frames[j] matches SpecFrame::PathResponse(
                x,
            ) ==> {
                let a = o.paths.path(d.path);
                let b = self.paths.path(d.path);
                &&& a.responses.len() > 0
                &&& x == a.responses[0]@
                &&& b.responses == a.responses.drop_first()
                &&& b.responses_taken == a.responses_taken.push(a.responses[0])
            }) by {
                assert(d.packets[i] == w);
                assert(w.frames[j] == sf[j]);
            }
        }
        assert(self.dcid_unshared(d)) by {
            assert forall|i: int| 0 <= i < d.packets.len() && #[trigger] d.packets[i].kind is OneRtt implies self.dcid_held(
                d.path,
                d.packets[i].dcid,
            ) by {
                assert(d.packets[i] == w);
            }
        }
    }

    /// Takes the frames owed on `q`, builds their packet and commits it. `q`'s budget was checked by
    /// `choose_path`, before anything was taken.
    #[verifier::spinoff_prover]
    pub(super) fn send_path_datagram(&mut self, q: PathId, expand: bool, pn_len: u8, now: u64, Ghost(o): Ghost<Connection>) -> (d: OutDatagram)
        requires
            o.wf(),
            old(self).wf(),
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
            old(self).paths.has(q),
            old(self).paths.path(q).dcid is Some,
            old(self).paths.path(q).responses.len() > 0 || old(self).paths.path(q).owed,
            old(self).sent(PacketKind::OneRtt).next_pn_spec() < PN_MAX,
            min_pn_len(
                old(self).sent(PacketKind::OneRtt).next_pn_spec(),
                old(self).sent(PacketKind::OneRtt).largest_acked_spec(),
                pn_len as nat,
            ),
            expand == (old(self).paths.budget_spec(q) >= 1200),
            !expand ==> old(self).path_packet_len(q, pn_len as nat) <= old(self).paths.budget_spec(q),
            old(self).paths.mtu_failed_spec(q) ==> expand,
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).pend == old(self).pend,
            final(self).polled@.len() == 0,
            final(self).out_log() == old(self).out_log().push(d@),
            d@.path == q,
            transmit_ok(o, *final(self), d@),
            initial_padded(d@),
            same_dcid(d@),
            o.mtu_failed_at(q) ==> mtu_failed_frames(d@) && out_datagram_len(d@) == 1200,
            final(self).path_rules(o, d@),
            only_path_frames(d@),
            final(self).tx_timers(*old(self), now),
            // §8.2.3: only a sent challenge's real size can validate the MTU.
            o.paths.path(q).owed ==> final(self).paths.path(q).challenge is Some
                && final(self).paths.path(q).challenge.unwrap().2 == (out_datagram_len(d@) == 1200),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_cut(*old(self), *final(self)),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        let fs = self.take_path_frames(q, expand, now);
        let ghost sf = frames_view(fs@);
        let ghost s1 = *self;
        let p = self.path_packet(q, fs, pn_len);
        let ghost v = p@;
        let mut ps: Vec<OutPacket> = Vec::new();
        ps.push(p);
        let mut d = OutDatagram { path: q, packets: ps };
        proof {
            assert(d@.packets =~= seq![v]);
            lemma_one_packet(v, v.kind);
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
        //# However, the endpoint MUST initiate
        //# another path validation with an expanded datagram to verify that the
        //# path supports the required MTU.
        if expand {
            pad_datagram(&mut d, MIN_INITIAL_DATAGRAM);
        }
        let ghost w = d@.packets[0];
        proof {
            assert(d@.packets =~= seq![w]);
            let la = s1.sent_1.largest_acked_spec();
            if expand {
                let i = choose|i: int|
                    #![trigger d@.packets[i]]
                    0 <= i < seq![v].len() && d@.packets == seq![v].update(
                        i,
                        padded(seq![v][i], (d@.packets[i].padding - seq![v][i].padding) as nat),
                    ) && d@.packets[i].padding >= seq![v][i].padding;
                assert(i == 0);
                assert(seq![v][0] == v);
                assert(out_packet_wf(seq![v][0], la));
                assert(out_packet_wf(d@.packets[0], la));
            }
        }
        self.commit_pn(PacketKind::OneRtt);
        proof {
            self.lemma_one_fresh(s1, d@, w);
            self.lemma_tx_same(s1, now);
            self.lemma_tx_trans(s1, s0, now);
        }
        let ghost c = *self;
        self.commit_datagram(q, &d);
        let ghost c2 = *self;
        // §10.1: these packets are ack-eliciting, though not recorded (E2).
        self.idle.on_eliciting_sent(now);
        proof {
            assert(c2.tx_timers(c, now));
            c2.lemma_tx_trans(c, s0, now);
            self.lemma_idle_timers(c2, s0, now);
            reveal(Connection::path_rules);
            self.lemma_one_sent(o, d@, w);
            lemma_path_frames_of(o.paths.path(q));
            assert(sf == path_frames_of(o.paths.path(q)));
            s1.paths.lemma_wf();
            assert(self.paths.has(q)) by {
                assert(s1.paths.has(q));
            }
            self.lemma_held(q, w.dcid);
            s0.paths.lemma_wf();
            assert(path_ok(o.paths.path(q))) by {
                assert(o.paths.has(q));
            }
            assert(w.frames == sf);
            self.lemma_path_frames_rules(o, d@, w, q);
        }
        d
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
    //# An endpoint MUST NOT delay transmission of a
    //# packet containing a PATH_RESPONSE frame unless constrained by
    //# congestion control.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
    //# A PATH_RESPONSE frame MUST be sent on the network path where the
    //# PATH_CHALLENGE frame was received.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
    //= type=exception
    //= reason=One shared placeholder Recovery: old-path records acked after on_path_validated still raise cwnd. Path packets are unrecorded (E2), which covers only these. carryover tr-37 closes it.
    //# Packets sent on the old path MUST NOT contribute to
    //# congestion control or RTT estimation for the new path.
    // One shared Recovery, so old-path records acked after on_path_validated still raise cwnd (carryover tr-37).
    // One datagram per owed response, outside congestion control (E2): on a validated path 62 bytes in draws 4800 out
    // (77:1), attacker-paced; every owed response in one 1200-byte packet gives 19:1 (carryover bind-path-amp).
    /// PATH_RESPONSE and PATH_CHALLENGE datagrams, ahead of data: one 1-RTT packet, not recorded (E2).
    /// A None with the connection still Open has left what `tx_kept` reads alone.
    #[verifier::spinoff_prover]
    pub(super) fn build_path_datagram(&mut self, now: u64, Ghost(o): Ghost<Connection>) -> (r: Option<OutDatagram>)
        requires
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            r is None ==> final(self).now == old(self).now,
            final(self).wf(),
            final(self).settled(),
            final(self).polled@.len() == 0,
            final(self).out_log() == match r {
                Some(d) => old(self).out_log().push(d@),
                None => old(self).out_log(),
            },
            r is None && final(self).phase_spec() is Open ==> final(self).tx_kept(o),
            r matches Some(d) ==> {
                &&& transmit_ok(o, *final(self), d@)
                &&& initial_padded(d@)
                &&& same_dcid(d@)
                &&& o.mtu_failed_at(d@.path) ==> mtu_failed_frames(d@) && out_datagram_len(d@) == 1200
                &&& final(self).path_rules(o, d@)
                &&& only_path_frames(d@)
                &&& o.paths.path(d@.path).owed ==> final(self).paths.path(d@.path).challenge is Some
                    && final(self).paths.path(d@.path).challenge.unwrap().2 == (out_datagram_len(d@) == 1200)
            },
            final(self).tx_timers(*old(self), now),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_cut(*old(self), *final(self)),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost s0 = *self;
        proof {
            self.lemma_tx_same(s0, now);
        }
        // PATH frames arrive only in 1-RTT.
        if !self.complete {
            return None;
        }
        match self.choose_path() {
            None => None,
            Some((_, _, None)) => {
                self.lc.close_silently();
                let ghost cs = *self;
                self.bury_streams();
                proof {
                    Connection::lemma_streams_conn(cs, *self);
                }
                proof {
                    self.lemma_tx_closed(s0, now);
                }
                None
            },
            Some((q, padded, Some(pn_len))) => Some(self.send_path_datagram(q, padded, pn_len, now, Ghost(o))),
        }
    }

    /// One datagram, or None. P1 (§8, §8.1, §14.1): `commit_datagram` is the only `on_sent`, and it
    /// counts the padded datagram, so `wf_amp` bounds 3e's written bytes (`out_packet_len`), per path.
    pub fn poll_transmit(&mut self, now: u64) -> (r: Option<OutDatagram>)
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Self::poll_transmit_ensures(*old(self), *final(self), now, r),
    {
        let r = self.poll_transmit_body(now);
        // QC6CUT5-R1: no `rs`, so no owed probe.
        proof {
            assert forall|k: PacketKind| #[trigger] self.probe_fits(k) implies !self.probe_owed_spec(k) by {}
        }
        r
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8
    //# Therefore, after receiving packets from an address that is not yet
    //# validated, an endpoint MUST limit the amount of data it sends to the
    //# unvalidated address to three times the amount of data received from
    //# that address.
    #[verifier::spinoff_prover]
    pub(super) fn poll_transmit_body(&mut self, now: u64) -> (r: Option<OutDatagram>)
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == match r {
                Some(d) => old(self).out_log().push(d@),
                None => old(self).out_log(),
            },
            r matches Some(d) ==> transmit_ok(*old(self), *final(self), d@),
            final(self).polled().len() > 0 ==> r is Some,
            r matches Some(d) ==> polled_placed(final(self).polled(), d@),
            final(self).sent(PacketKind::Initial).inflight_spec().len() + final(self).sent(
                PacketKind::Handshake,
            ).inflight_spec().len() + final(self).sent(PacketKind::OneRtt).inflight_spec().len()
                <= MAX_INFLIGHT,
            // P2.
            r matches Some(d) ==> initial_padded(d@),
            // P3.
            old(self).phase_spec() is Draining || old(self).phase_spec() is Closed ==> r is None,
            r matches Some(d) ==> (old(self).phase_spec() is Closing ==> only_close(d@) && final(self).close_sent(
                *old(self),
                out_datagram_len(d@),
            )),
            // P6.
            r matches Some(d) ==> same_dcid(d@),
            // P17.
            r matches Some(d) ==> (old(self).mtu_failed_at(d@.path) ==> mtu_failed_frames(d@)),
            // P12.
            r matches Some(d) ==> final(self).responses_echoed(*old(self), d@),
            // §8.2.1: challenge data is what was drawn for the path.
            r matches Some(d) ==> old(self).challenges_recorded(d@),
            // P13.
            r matches Some(d) ==> path_expanded(d@, old(self).budget_at(d@.path)),
            // P14.
            r matches Some(d) ==> final(self).dcid_unshared(d@),
            // §12.3.
            old(self).phase_spec() is Open ==> forall|k: PacketKind|
                #[trigger] old(self).live(k) && old(self).sent(k).next_pn_spec() == PN_MAX ==> r is None
                    && final(self).phase_spec() is Closed,
            // A send moves no timer to `now` or before.
            now < u64::MAX && old(self).timers_later(now) ==> final(self).timers_later(now),
            // §13.2.1: nothing more to send, so no ACK that could go is due.
            r is None ==> final(self).acks_later(now),
            // The nonce's domain (3e `protect_ok`): every packet number is below 2^62 - 1.
            r matches Some(d) ==> forall|i: int|
                0 <= i < d@.packets.len() ==> (#[trigger] d@.packets[i]).pn < PN_MAX,
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *old(self);
        let ghost n0 = now;
        proof {
            reveal(Connection::path_rules);
        }
        if now > self.now {
            self.now = now;
        }
        self.polled = Ghost(Seq::empty());
        match self.lc.phase() {
            //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.2
            //# While otherwise identical to the closing state, an
            //# endpoint in the draining state MUST NOT send any packets.
            Phase::Draining | Phase::Closed => return None,
            Phase::Closing => {
                let r = self.build_close(Ghost(o));
                proof {
                    if r is Some {
                        lemma_only_close(r->0@);
                        lemma_transmit_pn_max(o, *self, r->0@);
                    }
                    if n0 < u64::MAX && o.timers_later(n0) && !(self.lc.phase_spec() is Closed) {
                        assert(self.pto_spec() == o.pto_spec());
                        assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies n0 < expiry(self.paths.path(q), self.pto_spec()) by {
                            assert(self.paths.path(q).challenge == o.paths.path(q).challenge);
                            assert(o.paths.has(q) && timed(o.paths.path(q)));
                        }
                    }
                }
                return r;
            },
            Phase::Open => {},
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
        //# If the packet number for sending
        //# reaches 2^62-1, the sender MUST close the connection without sending
        //# a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
        //# a Stateless Reset (Section 10.3) in response to further packets that
        //# it receives.
        // Checked for every live space before anything is polled.
        if (self.live_i && self.sent_i.next_pn() >= PN_MAX) || (self.live_h && self.sent_h.next_pn() >= PN_MAX) || (
        self.complete && self.sent_1.next_pn() >= PN_MAX) {
            self.lc.close_silently();
            let ghost cs = *self;
            self.bury_streams();
            proof {
                Connection::lemma_streams_conn(cs, *self);
            }
            return None;
        }
        proof {
            assert forall|k: PacketKind| #[trigger] o.live(k) implies o.sent(k).next_pn_spec() < PN_MAX by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
        proof {
            assert(self.tx_kept(o));
        }
        self.poll_open(Ghost(n0), Ghost(o))
    }

    /// `poll_transmit` once Open with every live space's packet number below `PN_MAX`: PATH frames
    /// first, then data. `o` is the connection `poll_transmit` was called on.
    #[verifier::spinoff_prover]
    pub(super) fn poll_open(&mut self, Ghost(n0): Ghost<u64>, Ghost(o): Ghost<Connection>) -> (r: Option<OutDatagram>)
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
            o.now <= old(self).now,
            n0 <= old(self).now,
            forall|k: PacketKind| #[trigger] o.live(k) ==> o.sent(k).next_pn_spec() < PN_MAX,
        ensures
            final(self).budgeted() == old(self).budgeted(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == match r {
                Some(d) => o.out_log().push(d@),
                None => o.out_log(),
            },
            r matches Some(d) ==> transmit_ok(o, *final(self), d@),
            final(self).polled().len() > 0 ==> r is Some,
            r matches Some(d) ==> polled_placed(final(self).polled(), d@),
            r matches Some(d) ==> initial_padded(d@),
            r matches Some(d) ==> same_dcid(d@),
            r matches Some(d) ==> (o.mtu_failed_at(d@.path) ==> mtu_failed_frames(d@)),
            r matches Some(d) ==> final(self).responses_echoed(o, d@),
            r matches Some(d) ==> o.challenges_recorded(d@),
            r matches Some(d) ==> path_expanded(d@, o.budget_at(d@.path)),
            r matches Some(d) ==> final(self).dcid_unshared(d@),
            n0 < u64::MAX && o.timers_later(n0) ==> final(self).timers_later(n0),
            r is None ==> final(self).acks_later(n0),
            r matches Some(d) ==> forall|i: int|
                0 <= i < d@.packets.len() ==> (#[trigger] d@.packets[i]).pn < PN_MAX,
            final(self).crypto_kept(o),
            drained_kept(*final(self), o),
    {
        proof {
            reveal(Connection::path_rules);
        }
        let now = self.now;
        let ghost s0 = *self;
        proof {
            s0.lemma_tx_kept_timers(o, now);
        }
        if let Some(d) = self.build_path_datagram(now, Ghost(o)) {
            proof {
                self.lemma_tx_trans(s0, o, now);
                self.lemma_tx_crypto(o, now);
                if n0 < u64::MAX && o.timers_later(n0) {
                    self.lemma_tx_later(o, now, n0);
                }
                lemma_transmit_pn_max(o, *self, d@);
            }
            return Some(d);
        }
        if !matches!(self.lc.phase(), Phase::Open) {
            proof {
                self.lemma_tx_phase(s0, now);
                self.lemma_tx_trans(s0, o, now);
                self.lemma_tx_crypto(o, now);
            }
            return None;
        }
        let ghost s1 = *self;
        proof {
            self.lemma_tx_kept_timers(o, now);
            self.lemma_tx_kept(o);
            assert forall|k: PacketKind| #[trigger] self.live(k) implies self.sent(k).next_pn_spec() < PN_MAX by {
                assert(o.live(k));
                assert(self.sent(k) == o.sent(k));
            }
        }
        let r = self.data_datagram(now, Ghost(o));
        proof {
            self.lemma_tx_trans(s1, o, now);
            self.lemma_tx_crypto(o, now);
            if n0 < u64::MAX && o.timers_later(n0) {
                self.lemma_tx_later(o, now, n0);
            }
            if r is None && self.lc.phase_spec() is Open {
                assert forall|k: PacketKind| later(#[trigger] self.ack_term(k), n0) by {
                    assert(later(self.ack_term(k), now));
                }
            }
            if r is Some {
                lemma_transmit_pn_max(o, *self, r->0@);
            }
        }
        r
    }

    /// Test support (3d2 preflight M9): `sent(k)` jumps to packet number `next`, as if the numbers
    /// below it were used. `wf_pn` holds because `next` only grows.
    #[doc(hidden)]
    #[verifier::spinoff_prover]
    pub fn skip_pns_for_test(&mut self, k: PacketKind, next: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).sent(k).next_pn_spec() <= next <= PN_MAX,
            old(self).sent(k).inflight_spec().len() == 0,
        ensures
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).sent(k).next_pn_spec() == next,
    {
        // The budgeted chain's store skips the same numbers (`wf_pn`'s tie).
        proof {
            assert(old(self).rs matches Some(r) ==> r.wf() && r.store(k).next_pn_spec() == old(self).sent(k).next_pn_spec())
                by { reveal(parts::wf_pn); }
        }
        self.skip_rs(k, next);
        let ghost m = *self;
        proof {
            assert(old(self).sent(k).wf()) by { reveal(parts::wf_parts); }
            old(self).sent(k).lemma_wf();
        }
        self.skip_mirror(k, next);
        proof {
            Connection::lemma_skip_conn(*old(self), m, *self, k, next);
        }
    }

    /// `skip_pns_for_test`'s parts: `sent(k)` and `rs`'s store `k` moved to `next` together, nothing else changed.
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_skip_conn(o: Connection, m: Connection, c: Connection, k: PacketKind, next: u64)
        requires
            o.wf(),
            o.sent(k).next_pn_spec() <= next <= PN_MAX,
            m == (Connection { rs: m.rs, ..o }),
            c == (Connection { sent_i: c.sent_i, sent_h: c.sent_h, sent_1: c.sent_1, ..m }),
            Connection::sent_moved(m, c, k),
            c.sent(k).wf(),
            c.sent(k).next_pn_spec() == next,
            (m.rs is Some) == (o.rs is Some),
            m.rs matches Some(r) ==> {
                &&& r.wf()
                &&& r.view() == o.rs->0.view()
                &&& r.others_same(o.rs->0, k)
                &&& r.store(k).next_pn_spec() == next
                &&& r.store(k).ents() == o.rs->0.store(k).ents()
                &&& r.store(k).largest_acked_spec() == o.rs->0.store(k).largest_acked_spec()
                &&& forall|j: PacketKind| #[trigger] r.pieces(j) == o.rs->0.pieces(j)
            },
        ensures
            c.wf(),
            o.settled() ==> c.settled(),
    {
        reveal(parts::wf_pn);
        reveal(parts::wf_parts);
        reveal(parts::wf_pieces);
        reveal(rs_pend_of);
        assert(o.wf_pn() && o.wf_pieces());
        assert(rs_pend_of(c.rs) == rs_pend_of(o.rs));
        // QC6CUT6-R7: `take_pn_at` keeps the view, so `wf_epoch`.
        Connection::lemma_epoch_view(o, c);
    }

    /// `skip_pns_for_test`'s store: `rs`'s store `k` moves to `next` (`take_pn_at`); nothing else changes.
    pub(super) fn skip_rs(&mut self, k: PacketKind, next: u64)
        requires
            old(self).rs matches Some(r) ==> r.wf() && r.store(k).next_pn_spec() == old(self).sent(k).next_pn_spec(),
            old(self).sent(k).next_pn_spec() <= next <= PN_MAX,
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            (final(self).rs is Some) == (old(self).rs is Some),
            final(self).rs matches Some(r) ==> {
                &&& r.wf()
                &&& r.view() == old(self).rs->0.view()
                &&& r.others_same(old(self).rs->0, k)
                &&& r.store(k).next_pn_spec() == next
                &&& r.store(k).ents() == old(self).rs->0.store(k).ents()
                &&& r.store(k).largest_acked_spec() == old(self).rs->0.store(k).largest_acked_spec()
                &&& forall|j: PacketKind| #[trigger] r.pieces(j) == old(self).rs->0.pieces(j)
                &&& r.clock() == old(self).rs->0.clock()
                &&& forall|i: int| 0 <= i < r.store(k).ents().len() ==> (#[trigger] r.store(k).ents()[i]).0
                    < old(self).sent(k).next_pn_spec()
            },
    {
        proof { reveal(Connection::tx_frame); }
        proof {
            if let Some(r) = old(self).rs {
                r.lemma_wf();
                r.store(k).lemma_wf();
            }
        }
        let n0 = match k {
            PacketKind::Initial => self.sent_i.next_pn(),
            PacketKind::Handshake => self.sent_h.next_pn(),
            PacketKind::OneRtt => self.sent_1.next_pn(),
        };
        if n0 < next {
            let mut tmp: Option<RecSpaces> = None;
            core::mem::swap(&mut self.rs, &mut tmp);
            if let Some(mut r) = tmp {
                r.take_pn_at(k, next - 1);
                self.rs = Some(r);
            }
        }
    }

    /// `skip_pns_for_test`'s mirror: `sent(k)` restarts at `next`, empty, with its largest acknowledged
    /// (QC6CUT4-R5); nothing else changes.
    fn skip_mirror(&mut self, k: PacketKind, next: u64)
        requires
            old(self).sent(k).wf(),
            old(self).sent(k).next_pn_spec() <= next <= PN_MAX,
            old(self).sent(k).inflight_spec().len() == 0,
        ensures
            *final(self) == (Connection { sent_i: final(self).sent_i, sent_h: final(self).sent_h, sent_1: final(self).sent_1, ..*old(self) }),
            Connection::sent_moved(*old(self), *final(self), k),
            final(self).sent(k).wf(),
            final(self).sent(k).next_pn_spec() == next,
    {
        let la = self.sent_ref(k).largest_acked();
        match k {
            PacketKind::Initial => self.sent_i = SentPackets::new_at(next),
            PacketKind::Handshake => self.sent_h = SentPackets::new_at(next),
            PacketKind::OneRtt => self.sent_1 = SentPackets::new_at(next),
        }
        // QC6CUT4-R5: the mirror keeps the store's largest acknowledged.
        if let Some(a) = la {
            proof {
                old(self).sent(k).lemma_wf();
            }
            match k {
                PacketKind::Initial => self.sent_i.raise_largest_acked(a),
                PacketKind::Handshake => self.sent_h.raise_largest_acked(a),
                PacketKind::OneRtt => self.sent_1.raise_largest_acked(a),
            }
        }
        proof {
            assert(self.sent(k).inflight_spec() =~= old(self).sent(k).inflight_spec());
        }
    }

    /// `skip_mirror`'s mirrors: only `sent(k)` is new, and every mirror keeps its records (none) and largest
    /// acknowledged. Field by field, so no trigger over the states.
    pub(super) open spec fn sent_moved(o: Connection, c: Connection, k: PacketKind) -> bool {
        &&& k != PacketKind::Initial ==> c.sent_i == o.sent_i
        &&& k != PacketKind::Handshake ==> c.sent_h == o.sent_h
        &&& k != PacketKind::OneRtt ==> c.sent_1 == o.sent_1
        &&& c.sent_i.largest_acked_spec() == o.sent_i.largest_acked_spec()
        &&& c.sent_h.largest_acked_spec() == o.sent_h.largest_acked_spec()
        &&& c.sent_1.largest_acked_spec() == o.sent_1.largest_acked_spec()
        &&& c.sent_i.inflight_spec() == o.sent_i.inflight_spec()
        &&& c.sent_h.inflight_spec() == o.sent_h.inflight_spec()
        &&& c.sent_1.inflight_spec() == o.sent_1.inflight_spec()
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    /// `poll_transmit` on the budget (the transmit budget, FD-7 lane conn): an Initial and a Handshake CRYPTO chunk and
    /// a 1-RTT stream poll at most (`c_tx()`).
    pub fn poll_transmit_b(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
            old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_tx(),
        ensures
            Self::poll_transmit_ensures(*old(self), *final(self), now, r),
            old(bud).n() - final(bud).n() <= c_tx(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2).
            crate::api_spec::conn_step::frame_poll_transmit(old(self).view_spec(), final(self).view_spec()),
            // N7 (COORD-R3): the paths kept, and a datagram only on one of them.
            conn_paths_kept(old(self).view_spec(), final(self).view_spec()),
            conn_sent_held(old(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
    {
        // QC6CUT5-R4: a probe owed has its record slots before the datagram is built.
        self.free_room_b(Tracked(bud));
        let ghost m = *self;
        let r = self.poll_transmit_body_b(now, Tracked(bud));
        proof {
            reveal(Connection::tx_frame);
            Connection::lemma_freed_tx(*old(self), m, *self, now, r);
            Connection::lemma_conn_tx(*old(self), *self);
            assert(self.paths.ids() == old(self).paths.ids());
            if r is Some {
                Connection::lemma_sent_held(*old(self), *self, r->Some_0@);
            }
        }
        r
    }

    #[verifier::spinoff_prover]
    pub(super) fn add_space_packet_b(
        &mut self,
        k: PacketKind,
        budget: usize,
        can_pad: bool,
        now: u64,
        d: &mut OutDatagram,
        pad: &mut bool,
        Ghost(o): Ghost<Connection>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
            old(self).budgeted(),
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            old(self).live(k) ==> old(self).sent(k).next_pn_spec() < PN_MAX,
            old(d)@.packets.len() == 0 ==> now == old(self).now,
            old(self).built_ok(o, old(d)@.packets),
            old(d)@.packets.len() <= 2,
            out_datagram_sized(old(d)@),
            budget <= MAX_DATAGRAM,
            out_datagram_len(old(d)@) <= budget,
            *old(pad) == has_eliciting_initial(old(d)@.packets),
            *old(pad) ==> can_pad,
            old(bud).n() >= c_tx_pkt(k),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            !(k is OneRtt) ==> final(self).polled@.len() == 0,
            !(final(self).phase_spec() is Open) ==> final(self).polled@.len() == 0,
            final(d)@.path == old(d)@.path,
            final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).now == old(self).now,
            final(self).tx_timers(*old(self), now),
            final(self).phase_spec() is Open && old(d)@.packets.len() == 0 && final(d)@.packets.len() == 0
                && budget == old(self).left_for_ack() ==> later(final(self).ack_term(k), now),
            // QC6CUT5-R1: an empty datagram at the active path's budget leaves no ready probe of `k`.
            final(self).phase_spec() is Open && old(d)@.packets.len() == 0 && final(d)@.packets.len() == 0
                && budget == old(self).left_for_ack() && (k is Initial ==> can_pad) ==> !old(self).probe_ready(k),
            final(self).phase_spec() is Open && final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).tx_kept(*old(self)),
            final(self).phase_spec() is Open ==> final(d)@.packets.len() >= old(d)@.packets.len(),
            final(self).phase_spec() is Open ==> {
                &&& final(self).built_ok(o, final(d)@.packets)
                &&& final(d)@.packets.len() <= old(d)@.packets.len() + 1
                &&& out_datagram_sized(final(d)@)
                &&& out_datagram_len(final(d)@) <= budget
                &&& *final(pad) == has_eliciting_initial(final(d)@.packets)
                &&& *final(pad) ==> can_pad
                &&& polled_placed(final(self).polled@, final(d)@)
                &&& forall|j: PacketKind| j != k ==> #[trigger] final(self).sent(j).next_pn_spec()
                    == old(self).sent(j).next_pn_spec()
            },
            old(bud).n() - final(bud).n() <= c_tx_pkt(k),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        // The streams' relation passes through unopened (rlimit).
        hide(Connection::streams_tx);
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        let ghost s = d@.packets;
        proof {
            assert(polled_placed(self.polled@, d@));
            self.lemma_tx_same(*old(self), now);
            assert(self.tx_kept(*old(self)));
        }
        if !self.is_live(k) {
            proof { Connection::lemma_stx_cut(*old(self), *self); }
            return;
        }
        let left = budget - datagram_len(d);
        let room = match self.room_for(k, left) {
            Some(r) => r,
            None => {
                proof {
                    Connection::lemma_stx_cut(*old(self), *self);
                    if s.len() == 0 {
                        assert(out_datagram_len(d@) == 0);
                    }
                }
                return;
            },
        };
        self.add_built_b(k, budget, left, room, can_pad, now, d, pad, Ghost(o), Tracked(bud));
    }

    /// `add_space_packet_b` once the space is live and has room (split out for the rlimit): the packet, if one is built.
    #[verifier::spinoff_prover]
    fn add_built_b(
        &mut self,
        k: PacketKind,
        budget: usize,
        left: usize,
        room: usize,
        can_pad: bool,
        now: u64,
        d: &mut OutDatagram,
        pad: &mut bool,
        Ghost(o): Ghost<Connection>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
            old(self).budgeted(),
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            old(self).live(k) ==> old(self).sent(k).next_pn_spec() < PN_MAX,
            old(d)@.packets.len() == 0 ==> now == old(self).now,
            old(self).built_ok(o, old(d)@.packets),
            old(d)@.packets.len() <= 2,
            out_datagram_sized(old(d)@),
            budget <= MAX_DATAGRAM,
            out_datagram_len(old(d)@) <= budget,
            *old(pad) == has_eliciting_initial(old(d)@.packets),
            *old(pad) ==> can_pad,
            old(bud).n() >= c_tx_pkt(k),
            // `add_space_packet_b`'s checks: the space is live and `room_for(k, left)` gave `room`.
            old(self).live(k),
            left as int == budget - out_datagram_len(old(d)@),
            room <= MAX_DATAGRAM,
            forall|n: nat| #[trigger] min_pn_len(old(self).sent(k).next_pn_spec(), old(self).sent(k).largest_acked_spec(), n)
                ==> room + old(self).header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= left,
            old(self).room_spec(k, left as nat) == Some(room as nat),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            !(k is OneRtt) ==> final(self).polled@.len() == 0,
            !(final(self).phase_spec() is Open) ==> final(self).polled@.len() == 0,
            final(d)@.path == old(d)@.path,
            final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).now == old(self).now,
            final(self).tx_timers(*old(self), now),
            final(self).phase_spec() is Open && old(d)@.packets.len() == 0 && final(d)@.packets.len() == 0
                && budget == old(self).left_for_ack() ==> later(final(self).ack_term(k), now),
            // QC6CUT5-R1: an empty datagram at the active path's budget leaves no ready probe of `k`.
            final(self).phase_spec() is Open && old(d)@.packets.len() == 0 && final(d)@.packets.len() == 0
                && budget == old(self).left_for_ack() && (k is Initial ==> can_pad) ==> !old(self).probe_ready(k),
            final(self).phase_spec() is Open && final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).tx_kept(*old(self)),
            final(self).phase_spec() is Open ==> final(d)@.packets.len() >= old(d)@.packets.len(),
            final(self).phase_spec() is Open ==> {
                &&& final(self).built_ok(o, final(d)@.packets)
                &&& final(d)@.packets.len() <= old(d)@.packets.len() + 1
                &&& out_datagram_sized(final(d)@)
                &&& out_datagram_len(final(d)@) <= budget
                &&& *final(pad) == has_eliciting_initial(final(d)@.packets)
                &&& *final(pad) ==> can_pad
                &&& polled_placed(final(self).polled@, final(d)@)
                &&& forall|j: PacketKind| j != k ==> #[trigger] final(self).sent(j).next_pn_spec()
                    == old(self).sent(j).next_pn_spec()
            },
            old(bud).n() - final(bud).n() <= c_tx_pkt(k),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        // The streams' relation passes through unopened (rlimit).
        hide(Connection::streams_tx);
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        let ghost s = d@.packets;
        proof {
            assert(polled_placed(self.polled@, d@));
            self.lemma_tx_same(*old(self), now);
            assert(self.tx_kept(*old(self)));
        }
        let (p, eliciting, _) = match self.build_space_packet_b(k, room, can_pad, now, Tracked(bud)) {
            Some(x) => x,
            None => {
                proof {
                    if self.phase_spec() is Open {
                        (*old(self)).recv(k).lemma_owed_has_new();
                        self.lemma_ack_term_kept(*old(self), k);
                        if s.len() == 0 {
                            assert(out_datagram_len(d@) == 0);
                            assert(left == budget);
                            if budget == (*old(self)).left_for_ack() && (*old(self)).ack_fits(k) && (*old(self)).recv(k).eliciting_since_ack() > 0 {
                                assert((*old(self)).recv(k).full_ack_fits(now, (*old(self)).local_tp.ack_delay_exponent, room as int));
                                assert(!ack_is_due((*old(self)).recv(k), spec_ms_to_us((*old(self)).local_tp.max_ack_delay), now));
                            }
                        }
                        self.lemma_built_kept(*old(self), o, s);
                        self.lemma_tx_kept(*old(self));
                        assert(polled_placed(self.polled@, d@));
                    }
                }
                return;
            },
        };
        let ghost v = p@;
        d.packets.push(p);
        if matches!(k, PacketKind::Initial) && eliciting {
            *pad = true;
        }
        proof {
            let s2 = s.push(v);
            assert(d@.packets =~= s2);
            assert((*old(self)).packet_ok(v, k, room as nat));
            self.lemma_built_push(*old(self), o, s, v);
            assert(s2.drop_last() =~= s);
            assert(s2.last() == v);
            // `room_for`'s reservation, at the length `collect_frames` chose.
            assert(min_pn_len((*old(self)).sent(k).next_pn_spec(), (*old(self)).sent(k).largest_acked_spec(), v.pn_len as nat));
            assert(in_tail(self.polled@, v.frames, 0));
            lemma_space_pushed(s, v, d@, self.polled@, *old(pad), *pad, k, eliciting);
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn add_spaces_b(
        &mut self,
        budget: usize,
        can_pad: bool,
        now: u64,
        d: &mut OutDatagram,
        pad: &mut bool,
        Ghost(o): Ghost<Connection>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
            old(self).budgeted(),
            now == old(self).now,
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            forall|k: PacketKind| #[trigger] old(self).live(k) ==> old(self).sent(k).next_pn_spec() < PN_MAX,
            old(self).built_ok(o, old(d)@.packets),
            old(d)@.packets.len() == 0,
            out_datagram_sized(old(d)@),
            budget <= MAX_DATAGRAM,
            budget == old(self).left_for_ack(),
            !*old(pad),
            old(bud).n() >= c_tx_pkts(),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            !(final(self).phase_spec() is Open) ==> final(self).polled@.len() == 0,
            final(d)@.path == old(d)@.path,
            final(self).tx_timers(*old(self), now),
            final(self).phase_spec() is Open ==> {
                &&& final(self).built_ok(o, final(d)@.packets)
                &&& final(d)@.packets.len() <= 3
                &&& out_datagram_sized(final(d)@)
                &&& out_datagram_len(final(d)@) <= budget
                &&& *final(pad) == has_eliciting_initial(final(d)@.packets)
                &&& *final(pad) ==> can_pad
                &&& polled_placed(final(self).polled@, final(d)@)
                &&& final(d)@.packets.len() == 0 ==> final(self).acks_later(now)
            },
            // QC6CUT5-R1: an empty datagram keeps the sending state and leaves no ready probe.
            final(self).phase_spec() is Open && final(d)@.packets.len() == 0 ==> final(self).tx_kept(*old(self)),
            final(self).phase_spec() is Open && final(d)@.packets.len() == 0 && (budget >= MIN_INITIAL_DATAGRAM
                ==> can_pad) ==> forall|k: PacketKind| !#[trigger] old(self).probe_ready(k),
            old(bud).n() - final(bud).n() <= c_tx_pkts(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof { reveal(Connection::tx_frame); }
        let ghost s00 = *self;
        proof {
            self.lemma_tx_same(s00, now);
            assert(has_eliciting_initial(d@.packets) == *pad);
            assert(out_datagram_len(d@) == 0);
            assert(self.live(PacketKind::Initial) ==> self.sent(PacketKind::Initial).next_pn_spec() < PN_MAX);
            assert(self.live(PacketKind::Handshake) ==> self.sent(PacketKind::Handshake).next_pn_spec() < PN_MAX);
            assert(self.live(PacketKind::OneRtt) ==> self.sent(PacketKind::OneRtt).next_pn_spec() < PN_MAX);
        }
        // A packet number that cannot be encoded closes silently (`collect_frames`). An earlier space's
        // packet is then recorded and unsent, harmless once Closed; OneRtt runs last, so no polled
        // frame is at risk.
        self.add_space_packet_b(PacketKind::Initial, budget, can_pad, now, d, pad, Ghost(o), Tracked(bud));
        if !matches!(self.lc.phase(), Phase::Open) {
            return;
        }
        let ghost s01 = *self;
        let ghost l0 = d@.packets.len();
        self.add_space_packet_b(PacketKind::Handshake, budget, can_pad, now, d, pad, Ghost(o), Tracked(bud));
        proof { Connection::lemma_stx_trans(s00, s01, *self); }
        if !matches!(self.lc.phase(), Phase::Open) {
            proof {
                self.lemma_tx_trans(s01, s00, now);
            }
            return;
        }
        proof {
            self.lemma_tx_trans(s01, s00, now);
        }
        let ghost s02 = *self;
        let ghost l1 = d@.packets.len();
        self.add_space_packet_b(PacketKind::OneRtt, budget, can_pad, now, d, pad, Ghost(o), Tracked(bud));
        proof { Connection::lemma_stx_trans(s00, s02, *self); }
        if !matches!(self.lc.phase(), Phase::Open) {
            proof {
                self.lemma_tx_trans(s02, s00, now);
            }
            return;
        }
        proof {
            self.lemma_tx_trans(s02, s00, now);
        }
        proof {
            if d@.packets.len() == 0 {
                assert(l0 == 0 && l1 == 0);
                self.lemma_no_packet_acks(s01, s02, now);
                s01.lemma_probe_kept(s00);
                s02.lemma_probe_kept(s01);
                Connection::lemma_tx_kept_trans(s00, s01, s02);
                Connection::lemma_tx_kept_trans(s00, s02, *self);
                if budget >= MIN_INITIAL_DATAGRAM ==> can_pad {
                    assert(s00.probe_ready(PacketKind::Initial) ==> can_pad);
                    assert forall|k: PacketKind| !#[trigger] s00.probe_ready(k) by {
                        match k {
                            PacketKind::Initial => {},
                            PacketKind::Handshake => {},
                            PacketKind::OneRtt => {},
                        }
                    }
                }
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn data_datagram_b(&mut self, now: u64, Ghost(o): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
            old(self).budgeted(),
            now == old(self).now,
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
            forall|k: PacketKind| #[trigger] old(self).live(k) ==> old(self).sent(k).next_pn_spec() < PN_MAX,
            old(bud).n() >= c_tx_pkts(),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == match r {
                Some(d) => old(self).out_log().push(d@),
                None => old(self).out_log(),
            },
            final(self).polled().len() > 0 ==> r is Some,
            r matches Some(d) ==> {
                &&& transmit_ok(o, *final(self), d@)
                &&& polled_placed(final(self).polled(), d@)
                &&& initial_padded(d@)
                &&& same_dcid(d@)
                &&& !o.mtu_failed_at(d@.path)
                &&& final(self).path_rules(o, d@)
            },
            final(self).tx_timers(*old(self), now),
            r is None ==> final(self).acks_later(now),
            // QC6CUT5-R1.
            r is None && !old(self).room_short() ==> final(self).probes_out(),
            old(bud).n() - final(bud).n() <= c_tx_pkts(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s00 = *self;
        proof { Connection::lemma_tx_frame_refl(s00); }
        proof {
            self.lemma_tx_same(s00, now);
        }
        // One datagram per call (the shell loops), one CRYPTO frame per space per packet.
        let q = self.paths.active();
        proof {
            self.paths.lemma_wf();
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
        //# If a QUIC endpoint determines that the PMTU between any pair of local
        //# and remote IP addresses cannot support the smallest allowed maximum
        //# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
        //# packets, except for those in PMTU probes or those containing
        //# CONNECTION_CLOSE frames, on the affected path.
        // P17: the send gate, local to this body.
        if self.paths.mtu_failed(q) {
            proof {
                assert forall|k: PacketKind| later(#[trigger] self.ack_term(k), now) by {
                    assert(!self.ack_fits(k));
                }
                assert forall|k: PacketKind| !#[trigger] self.probe_fits(k) by {}
                Connection::lemma_stx_cut(*old(self), *self);
            }
            return None;
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
        //# The server MUST also limit the number of bytes it sends before
        //# validating the address of the client; see Section 8.
        let b = self.paths.budget(q);
        let budget = if b > MAX_DATAGRAM as u64 {
            MAX_DATAGRAM
        } else {
            b as usize
        };
        let can_pad = budget >= MIN_INITIAL_DATAGRAM;
        let mut d = OutDatagram { path: q, packets: Vec::new() };
        let mut pad = false;
        proof {
            self.lemma_built_empty(o);
            assert(d@.packets =~= Seq::<SpecOutPacket>::empty());
            assert(self.live(PacketKind::Initial) ==> self.sent(PacketKind::Initial).next_pn_spec() < PN_MAX);
            assert(self.live(PacketKind::Handshake) ==> self.sent(PacketKind::Handshake).next_pn_spec() < PN_MAX);
            assert(self.live(PacketKind::OneRtt) ==> self.sent(PacketKind::OneRtt).next_pn_spec() < PN_MAX);
        }
        self.add_spaces_b(budget, can_pad, now, &mut d, &mut pad, Ghost(o), Tracked(bud));
        if !matches!(self.lc.phase(), Phase::Open) {
            return None;
        }
        if d.packets.len() == 0 {
            proof {
                if self.polled@.len() > 0 {
                    assert(frame_in_datagram(d@, self.polled@[0]));
                }
                if !old(self).room_short() {
                    Connection::lemma_probes_out(*self, s00);
                }
            }
            return None;
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
        //# Similarly, a server MUST expand the payload of all UDP
        //# datagrams carrying ack-eliciting Initial packets to at least the
        //# smallest allowed maximum datagram size of 1200 bytes.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
        //= type=exception
        //= reason=client-only
        //# A client MUST expand the payload of all UDP datagrams carrying
        //# Initial packets to at least the smallest allowed maximum datagram
        //# size of 1200 bytes by adding PADDING frames to the Initial packet or
        //# by coalescing the Initial packet; see Section 12.2.
        if pad {
            self.pad_built(&mut d, Ghost(o));
        }
        proof {
            self.lemma_built_fresh(o, d@.packets);
            assert(self.paths == o.paths);
        }
        let ghost c = *self;
        self.commit_datagram(q, &d);
        proof {
            Connection::lemma_tx_frame_trans(s00, c, *self);
            Connection::lemma_stx_cut(c, *self);
            Connection::lemma_stx_trans(*old(self), c, *self);
            self.lemma_only_logged(c);
            self.lemma_built_sent(c, o, d@);
            assert(self.tx_timers(c, now));
            self.lemma_tx_trans(c, s00, now);
        }
        Some(d)
    }

    #[verifier::spinoff_prover]
    pub(super) fn poll_open_b(&mut self, Ghost(n0): Ghost<u64>, Ghost(o): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
            old(self).budgeted(),
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
            o.now <= old(self).now,
            n0 <= old(self).now,
            forall|k: PacketKind| #[trigger] o.live(k) ==> o.sent(k).next_pn_spec() < PN_MAX,
            old(bud).n() >= c_tx_pkts(),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == match r {
                Some(d) => o.out_log().push(d@),
                None => o.out_log(),
            },
            r matches Some(d) ==> transmit_ok(o, *final(self), d@),
            final(self).polled().len() > 0 ==> r is Some,
            r matches Some(d) ==> polled_placed(final(self).polled(), d@),
            r matches Some(d) ==> initial_padded(d@),
            r matches Some(d) ==> same_dcid(d@),
            r matches Some(d) ==> (o.mtu_failed_at(d@.path) ==> mtu_failed_frames(d@)),
            r matches Some(d) ==> final(self).responses_echoed(o, d@),
            r matches Some(d) ==> o.challenges_recorded(d@),
            r matches Some(d) ==> path_expanded(d@, o.budget_at(d@.path)),
            r matches Some(d) ==> final(self).dcid_unshared(d@),
            n0 < u64::MAX && o.timers_later(n0) ==> final(self).timers_later(n0),
            r is None ==> final(self).acks_later(n0),
            // QC6CUT5-R1.
            r is None && !o.room_short() ==> final(self).probes_out(),
            r matches Some(d) ==> forall|i: int|
                0 <= i < d@.packets.len() ==> (#[trigger] d@.packets[i]).pn < PN_MAX,
            final(self).crypto_kept(o),
            drained_kept(*final(self), o),
            old(bud).n() - final(bud).n() <= c_tx_pkts(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof {
            reveal(Connection::path_rules);
        }
        let now = self.now;
        let ghost s0 = *self;
        proof {
            s0.lemma_tx_kept_timers(o, now);
        }
        if let Some(d) = self.build_path_datagram(now, Ghost(o)) {
            proof {
                Connection::lemma_stx_cut(s0, *self);
                self.lemma_tx_trans(s0, o, now);
                self.lemma_tx_crypto(o, now);
                if n0 < u64::MAX && o.timers_later(n0) {
                    self.lemma_tx_later(o, now, n0);
                }
                lemma_transmit_pn_max(o, *self, d@);
            }
            return Some(d);
        }
        if !matches!(self.lc.phase(), Phase::Open) {
            proof {
                Connection::lemma_stx_cut(s0, *self);
                self.lemma_tx_phase(s0, now);
                self.lemma_tx_trans(s0, o, now);
                self.lemma_tx_crypto(o, now);
            }
            return None;
        }
        let ghost s1 = *self;
        proof {
            self.lemma_tx_kept_timers(o, now);
            self.lemma_tx_kept(o);
            assert forall|k: PacketKind| #[trigger] self.live(k) implies self.sent(k).next_pn_spec() < PN_MAX by {
                assert(o.live(k));
                assert(self.sent(k) == o.sent(k));
            }
            self.lemma_probe_kept(o);
        }
        let r = self.data_datagram_b(now, Ghost(o), Tracked(bud));
        proof {
            Connection::lemma_tx_frame_trans(s0, s1, *self);
            Connection::lemma_stx_cut(s0, s1);
            Connection::lemma_stx_trans(s0, s1, *self);
            self.lemma_tx_trans(s1, o, now);
            self.lemma_tx_crypto(o, now);
            if n0 < u64::MAX && o.timers_later(n0) {
                self.lemma_tx_later(o, now, n0);
            }
            if r is None && self.lc.phase_spec() is Open {
                assert forall|k: PacketKind| later(#[trigger] self.ack_term(k), n0) by {
                    assert(later(self.ack_term(k), now));
                }
            }
            if r is Some {
                lemma_transmit_pn_max(o, *self, r->0@);
            }
        }
        r
    }

    /// `poll_transmit_body_b` from Closing (split for the rlimit): the CONNECTION_CLOSE datagram, when one is due
    /// (RFC 9000 §10.2.1), and nothing else.
    #[verifier::spinoff_prover]
    fn poll_closing_b(&mut self, now: u64) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Closing,
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            Self::poll_transmit_ensures(*old(self), *final(self), now, r),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *old(self);
        let ghost n0 = now;
        proof {
            reveal(Connection::path_rules);
        }
        if now > self.now {
            self.now = now;
        }
        self.polled = Ghost(Seq::empty());
        let r = self.build_close(Ghost(o));
        proof {
            Connection::lemma_stx_cut(*old(self), *self);
            Connection::lemma_probes_out_shut(*self);
            if r is Some {
                lemma_only_close(r->0@);
                lemma_transmit_pn_max(o, *self, r->0@);
            }
            if n0 < u64::MAX && o.timers_later(n0) && !(self.lc.phase_spec() is Closed) {
                assert(self.pto_spec() == o.pto_spec());
                assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies n0 < expiry(self.paths.path(q), self.pto_spec()) by {
                    assert(self.paths.path(q).challenge == o.paths.path(q).challenge);
                    assert(o.paths.has(q) && timed(o.paths.path(q)));
                }
            }
        }
        r
    }

    #[verifier::spinoff_prover]
    pub(super) fn poll_transmit_body_b(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
            old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_tx_pkts(),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == match r {
                Some(d) => old(self).out_log().push(d@),
                None => old(self).out_log(),
            },
            r matches Some(d) ==> transmit_ok(*old(self), *final(self), d@),
            final(self).polled().len() > 0 ==> r is Some,
            r matches Some(d) ==> polled_placed(final(self).polled(), d@),
            final(self).sent(PacketKind::Initial).inflight_spec().len() + final(self).sent(
                PacketKind::Handshake,
            ).inflight_spec().len() + final(self).sent(PacketKind::OneRtt).inflight_spec().len()
                <= MAX_INFLIGHT,
            // P2.
            r matches Some(d) ==> initial_padded(d@),
            // P3.
            old(self).phase_spec() is Draining || old(self).phase_spec() is Closed ==> r is None,
            r matches Some(d) ==> (old(self).phase_spec() is Closing ==> only_close(d@) && final(self).close_sent(
                *old(self),
                out_datagram_len(d@),
            )),
            // P6.
            r matches Some(d) ==> same_dcid(d@),
            // P17.
            r matches Some(d) ==> (old(self).mtu_failed_at(d@.path) ==> mtu_failed_frames(d@)),
            // P12.
            r matches Some(d) ==> final(self).responses_echoed(*old(self), d@),
            // §8.2.1: challenge data is what was drawn for the path.
            r matches Some(d) ==> old(self).challenges_recorded(d@),
            // P13.
            r matches Some(d) ==> path_expanded(d@, old(self).budget_at(d@.path)),
            // P14.
            r matches Some(d) ==> final(self).dcid_unshared(d@),
            // §12.3.
            old(self).phase_spec() is Open ==> forall|k: PacketKind|
                #[trigger] old(self).live(k) && old(self).sent(k).next_pn_spec() == PN_MAX ==> r is None
                    && final(self).phase_spec() is Closed,
            // A send moves no timer to `now` or before.
            now < u64::MAX && old(self).timers_later(now) ==> final(self).timers_later(now),
            // §13.2.1: nothing more to send, so no ACK that could go is due.
            r is None ==> final(self).acks_later(now),
            // QC6CUT5-R1: every owed probe that fits went out (`free_room_b` kept a record slot).
            r is None && !old(self).room_short() ==> final(self).probes_out(),
            // The nonce's domain (3e `protect_ok`): every packet number is below 2^62 - 1.
            r matches Some(d) ==> forall|i: int|
                0 <= i < d@.packets.len() ==> (#[trigger] d@.packets[i]).pn < PN_MAX,
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            old(bud).n() - final(bud).n() <= c_tx_pkts(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); reveal(Connection::tx_frame); }
        let ghost o = *old(self);
        let ghost n0 = now;
        if matches!(self.lc.phase(), Phase::Closing) {
            return self.poll_closing_b(now);
        }
        proof {
            reveal(Connection::path_rules);
        }
        if now > self.now {
            self.now = now;
        }
        self.polled = Ghost(Seq::empty());
        match self.lc.phase() {
            //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.2
            //# While otherwise identical to the closing state, an
            //# endpoint in the draining state MUST NOT send any packets.
            Phase::Draining | Phase::Closed => {
                proof {
                    Connection::lemma_stx_cut(*old(self), *self);
                    Connection::lemma_probes_out_shut(*self);
                }
                return None;
            },
            Phase::Closing => {
                proof {
                    assert(false);
                }
                return None;
            },
            Phase::Open => {},
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
        //# If the packet number for sending
        //# reaches 2^62-1, the sender MUST close the connection without sending
        //# a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
        //# a Stateless Reset (Section 10.3) in response to further packets that
        //# it receives.
        // Checked for every live space before anything is polled.
        if (self.live_i && self.sent_i.next_pn() >= PN_MAX) || (self.live_h && self.sent_h.next_pn() >= PN_MAX) || (
        self.complete && self.sent_1.next_pn() >= PN_MAX) {
            self.lc.close_silently();
            let ghost cs = *self;
            self.bury_streams();
            proof {
                Connection::lemma_streams_conn(cs, *self);
                Connection::lemma_stx_cut(*old(self), *self);
                Connection::lemma_probes_out_shut(*self);
            }
            return None;
        }
        proof {
            assert forall|k: PacketKind| #[trigger] o.live(k) implies o.sent(k).next_pn_spec() < PN_MAX by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
        proof {
            assert(self.tx_kept(o));
        }
        let ghost c = *self;
        proof { Connection::lemma_stx_cut(*old(self), c); }
        let r = self.poll_open_b(Ghost(n0), Ghost(o), Tracked(bud));
        proof { Connection::lemma_stx_trans(*old(self), c, *self); }
        r
    }
}

} // verus!
