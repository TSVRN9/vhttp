//! Receive: datagram and packet intake, frame dispatch.

use super::*;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

impl Connection {
    /// What every frame helper leaves alone: `recv_*` carries `gate_packet`'s duplicate check to
    /// `RecvPns::on_packet`, and is P10's frame.
    pub(super) open(super) spec fn frames_kept(&self, o: Connection) -> bool {
        self.frames_kept_g(o, 0)
    }

    /// `frames_kept`, the CRYPTO positions held growing by at most `g` (`crypto_kept_g`).
    pub(super) open(super) spec fn frames_kept_g(&self, o: Connection, g: nat) -> bool {
        &&& self.rx_kept_g(o, g)
        &&& self.paths.ids() == o.paths.ids()
    }

    /// `frames_kept` less `paths.ids()`: also what admitting a new path leaves alone.
    pub(super) open(super) spec fn rx_kept(&self, o: Connection) -> bool {
        self.rx_kept_g(o, 0)
    }

    /// `rx_kept`, the CRYPTO positions held growing by at most `g`; `pend` unchanged (D10 (b)).
    pub(super) open(super) spec fn rx_kept_g(&self, o: Connection, g: nat) -> bool {
        &&& self.rx_core_g(o, g)
        &&& self.pend == o.pend
    }

    /// `frames_kept` but for `pend`: what reporting one acknowledged or lost frame leaves alone.
    pub(super) open(super) spec fn frames_kept_np(&self, o: Connection) -> bool {
        &&& self.rx_core_g(o, 0)
        &&& self.paths.ids() == o.paths.ids()
    }

    /// `rx_kept_g` but for `pend`.
    pub(super) open(super) spec fn rx_core_g(&self, o: Connection, g: nat) -> bool {
        &&& self.out_log@ == o.out_log@
        &&& self.recv_i == o.recv_i
        &&& self.recv_h == o.recv_h
        &&& self.recv_1 == o.recv_1
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.complete == o.complete
        &&& self.crypto_kept_g(o, g)
    }

    /// QC6-LIFT (CONN-ACK): what an rx op that is no recovery event leaves alone: `rs`, the peer's parameters (its
    /// max_ack_delay), the clock, the handshake path and every path's validation (no known path newly Validated).
    pub(super) open(super) spec fn rx_quiet(o: Connection, c: Connection) -> bool {
        &&& c.rs == o.rs
        &&& Connection::rx_fixed(o, c)
        &&& forall|q: PathId| #[trigger] c.paths.state_spec(q) is Validated && o.paths.has(q) ==> o.paths.state_spec(q) is Validated
    }

    /// What every op of `on_datagram`'s chain keeps: the clock, and the fields of ConnApi's `frame_on_datagram`
    /// (`dgram_frame`), among them the peer's parameters (QC6-LIFT's max_ack_delay) and the handshake path.
    pub(super) open(super) spec fn rx_fixed(o: Connection, c: Connection) -> bool {
        &&& c.peer_tp == o.peer_tp
        &&& c.now == o.now
        &&& c.hs_path == o.hs_path
        &&& c.local_tp == o.local_tp
        &&& c.probe_i == o.probe_i
        &&& c.probe_h == o.probe_h
        &&& c.probe_1 == o.probe_1
        &&& c.complete == o.complete
        &&& c.tokens_registered == o.tokens_registered
        &&& c.out_log == o.out_log
        &&& c.polled == o.polled
        // N9: an rx op polls nothing.
        &&& c.add_mark == o.add_mark
        &&& c.od_add == o.od_add
    }

    /// `rx_fixed` gives the datagram's frame.
    pub(super) proof fn lemma_fixed_frame(o: Connection, c: Connection)
        requires
            Connection::rx_fixed(o, c),
        ensures
            Connection::dgram_frame(o, c),
    {
        reveal(Connection::dgram_frame);
    }

    /// `rx_quiet` composes (paths are never removed: `amp_grew`).
    pub(super) proof fn lemma_rx_quiet_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::rx_quiet(a, b),
            Connection::rx_quiet(b, c),
            b.amp_grew(a),
        ensures
            Connection::rx_quiet(a, c),
    {
        assert forall|q: PathId| #[trigger] c.paths.state_spec(q) is Validated && a.paths.has(q) implies a.paths.state_spec(q) is Validated by {
            assert(b.paths.has(q));
        }
    }

    /// `frames_kept_g` composes, the growths adding up.
    pub(super) proof fn lemma_frames_kept_g_trans(a: Connection, b: Connection, c: Connection, g1: nat, g2: nat)
        requires
            b.frames_kept_g(a, g1),
            c.frames_kept_g(b, g2),
        ensures
            c.frames_kept_g(a, g1 + g2),
    {
    }

    /// `frames_kept_g` for a larger growth.
    pub(super) proof fn lemma_frames_kept_g_mono(c: Connection, o: Connection, g1: nat, g2: nat)
        requires
            c.frames_kept_g(o, g1),
            g1 <= g2,
        ensures
            c.frames_kept_g(o, g2),
    {
    }

    /// What `gate_packet` accepts. Biconditional, so what is absent is proved absent: no size rule
    /// on 1-RTT (§8.2.1's MUST NOT). An absent path has all its response room.
    pub open(super) spec fn gate_spec(&self, path: PathId, len: usize, p: &PlainPacket) -> bool {
        &&& match p.kind {
            PacketKind::Initial => len >= MIN_INITIAL_DATAGRAM && self.live_i && path == self.hs_path
                && p.scid@ == self.ids@.client_scid && (p.dcid@ == self.ids@.odcid || local_has_cid(
                self.local_cids.active_spec(),
                p.dcid@,
            )),
            PacketKind::Handshake => self.live_h && path == self.hs_path && local_has_cid(
                self.local_cids.active_spec(),
                p.dcid@,
            ),
            PacketKind::OneRtt => self.complete && local_has_cid(
                self.local_cids.active_spec(),
                p.dcid@,
            ),
        }
        &&& !self.recv(p.kind).is_duplicate_spec(p.pn)
        &&& count_ch(p.frames@) <= if self.paths.has(path) {
            MAX_RESPONSES - self.paths.path(path).responses.len()
        } else {
            MAX_RESPONSES as int
        }
    }

    /// §13.3 routing: only the matching CRYPTO send buffer and, for the stream family, `streams`
    /// change.
    pub(super) open(super) spec fn routing_kept(&self, n: Connection, k: PacketKind, f: SpecFrame) -> bool {
        &&& !(f is Crypto && k is Initial) ==> n.ctx_i == self.ctx_i
        &&& !(f is Crypto && k is Handshake) ==> n.ctx_h == self.ctx_h
        &&& !is_stream_layer_frame(f) ==> n.streams == self.streams
    }

    /// A datagram of `datagram_len` bytes on `path`, with its decrypted packets in order: 3e discards
    /// a packet it cannot decrypt and hands over the rest. `error` is the connection error that
    /// stopped the datagram, with its packet's header (frames empty): after the packets, it closes
    /// the connection only if that header passes the gate a packet would (`close_on_error`).
    pub fn on_datagram(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
    ) -> (r: Ghost<nat>)
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Self::on_datagram_ensures(*old(self), *final(self), path, datagram_len, packets, error, now, rand, r),
    {
        let Ghost(c) = self.on_datagram_body(path, datagram_len, packets, error, now, rand);
        // QC6-LIFT: the pre-cutover chain has no `rs` before or after.
        proof {
            lemma_rx_rec_steps_unfold(old(self).rs_view(), self.rs_view(), path, crate::protect::plains_view(packets@),
                self.now, old(self).peer_mad_spec(), self.rx_rec_req(*old(self), path));
        }
        Ghost(c)
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
    //# For example, if decryption fails (because the keys are
    //# not available or for any other reason), the receiver MAY either
    //# discard or buffer the packet for later processing and MUST attempt to
    //# process the remaining packets.
    #[verifier::spinoff_prover]
    pub(super) fn on_datagram_body(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
    ) -> (r: Ghost<nat>)
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            // The pipeline half (9b2 Task 10d): `c_unit()` per unit of the packets' load (`plains_load`, at most the
            // datagram's bytes): the CRYPTO stores' walks and inserts, the stream-layer frames' work, an ACK's stream
            // removals, the first Handshake packet's discard. Excluded, each a site of docs/rca/2026-11-12-cost-sweep.md
            // owned by 9b4: the received packet numbers' ranges (Q15), the ACK's walk of the in-flight records (Q16) and,
            // per acknowledged frame, its SendStream or CRYPTO context's set update (`on_data_acked`, `on_reset_acked`,
            // O(log n) each, as many as the records acknowledged; carryover cat-C15-9b4), the CID, path and stream-entry
            // tables (Q13, Q14, Q17-Q20), the frame path's event pushes (Q21), a close (`close_internal`,
            // `close_on_error`; Class B). TLS's step is quictls's (D14, 9b5). The packets' and frames' buffers it
            // frees are charged here (`c_pdrop`, `c_dgfix`, fix round 2); their builders are the opening's (Q22-Q25).
            r@ <= c_dgram(plains_load(crate::protect::plains_view(packets@))),
            // Nothing handed over: nothing freed, nothing done.
            packets@.len() == 0 && error is None ==> r@ == 0,
            // The positions held grow by at most the CRYPTO bytes of the packets, and not at all unless open.
            final(self).crypto_kept_g(*old(self), plains_crypto(crate::protect::plains_view(packets@))),
            !(old(self).phase_spec() is Open) ==> final(self).crypto_kept(*old(self)),
            // §8.1: a datagram on a known path is counted, and nothing after undoes the count.
            old(self).has_path(path) && !(old(self).phase_spec() is Draining) && !(old(
                self,
            ).phase_spec() is Closed) ==> recv_counted(
                old(self).amp_trace(path),
                final(self).amp_trace(path),
                datagram_len as nat,
            ),
            // An error alone: it closes the connection iff its header passes the gate.
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (error matches Some((_, h)) && old(
                self,
            ).gate_spec(path, datagram_len, &h) && old(self).has_path(path) ==> final(self).phase_spec() is Closing),
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (!(error matches Some((_, h))
                && old(self).gate_spec(path, datagram_len, &h)) ==> final(self).phase_spec() is Open),
    {
        let ghost mut work: nat = 0;
        let ghost pv = crate::protect::plains_view(packets@);
        proof {
            // Everything handed over is freed in this call, on every path: charged once, here.
            lemma_pdrop(pv);
            if packets@.len() > 0 || error is Some {
                work = work + c_pdrop(pv) + c_dgfix();
            }
        }
        let known = match self.arrive(path, datagram_len, now) {
            Some(k) => k,
            None => return Ghost(work),
        };
        let ghost sc = *self;
        let ghost g = plains_crypto(crate::protect::plains_view(packets@));
        proof {
            assert(forall|h: PlainPacket| sc.gate_spec(path, datagram_len, &h) == old(self).gate_spec(path, datagram_len, &h));
        }
        let Ghost(c) = self.on_counted(path, datagram_len, known, packets, error, rand);
        proof {
            Connection::lemma_dgram_post(*old(self), sc, *self, path, datagram_len as nat, known, g);
            work = work + c;
        }
        Ghost(work)
    }

    /// The clock moves to `now` (never back) and the challenge slices drawn so far are released (split from
    /// `arrive` for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn stamp(&mut self, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { now: final(self).now, chal_used: 0, ..*old(self) }),
            final(self).now >= old(self).now,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        if now > self.now {
            self.now = now;
        }
        self.chal_used = 0;
    }

    /// `on_datagram`'s start (split from it for the rlimit): the clock and the challenge slices, then, unless
    /// draining or closed (`None`), whether `path` is known and, if so, the datagram counted on it (§8.1).
    #[verifier::spinoff_prover]
    pub(super) fn arrive(&mut self, path: PathId, datagram_len: usize, now: u64) -> (r: Option<bool>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept(*old(self)),
            final(self).crypto_kept_g(*old(self), 0),
            final(self).phase_spec() == old(self).phase_spec(),
            r is None <==> (old(self).phase_spec() is Draining || old(self).phase_spec() is Closed),
            r matches Some(k) ==> k == old(self).paths.has(path) && final(self).paths.has(path) == k,
            r matches Some(k) ==> (k ==> final(self).paths.amp_trace(path) == old(self).paths.amp_trace(path).push(
                AmpEv::Recv(datagram_len as nat),
            )),
            r is Some ==> final(self).paths.path(path).responses == old(self).paths.path(path).responses,
            *final(self) == (Connection { now: final(self).now, chal_used: final(self).chal_used, paths: final(self).paths, ..*old(self) }),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK): no path added, every path's state kept.
            final(self).amp_grew(*old(self)),
            final(self).paths.ids() == old(self).paths.ids(),
            forall|q: PathId| #[trigger] final(self).paths.state_spec(q) == old(self).paths.state_spec(q),
    {
        proof { reveal(parts::wf_parts); }
        self.stamp(now);
        proof { self.lemma_grew_same(*old(self)); }
        if matches!(self.lc.phase(), Phase::Draining | Phase::Closed) {
            return None;
        }
        // A path is added only by a packet that passes the gate: slots never free, and a garbage or
        // replayed datagram from a spoofed address must not take one. Nothing is ever sent to an
        // absent path, so §8.1 loses nothing by not counting its datagrams.
        let known = self.paths.index(path).is_some();
        if known {
            let ghost s = *self;
            // §8.1: counted even if every packet is dropped.
            self.count_recv(path, datagram_len as u64);
            proof { self.lemma_grew_trans(s, *old(self)); }
        }
        Some(known)
    }

    /// `on_datagram`'s ensures from `on_counted`'s, after the count (split from it for the rlimit): the CRYPTO
    /// frame composes across the count, and a known path's trace starts with this datagram's `Recv`.
    pub(super) proof fn lemma_dgram_post(o: Connection, sc: Connection, c: Connection, path: PathId, n: nat, known: bool, g: nat)
        requires
            sc.crypto_kept_g(o, 0),
            sc.crypto_kept(o),
            c.crypto_kept_g(sc, g),
            !(o.phase_spec() is Open) ==> c.crypto_kept(sc),
            c.amp_grew(sc),
            known ==> sc.paths.has(path) && sc.paths.amp_trace(path) == o.paths.amp_trace(path).push(AmpEv::Recv(n)),
        ensures
            c.crypto_kept_g(o, g),
            !(o.phase_spec() is Open) ==> c.crypto_kept(o),
            known ==> recv_counted(o.paths.amp_trace(path), c.paths.amp_trace(path), n),
    {
        Connection::lemma_crypto_kept_g_trans(o, sc, c, 0, g);
        if !(o.phase_spec() is Open) {
            Connection::lemma_crypto_kept_trans(o, sc, c);
        }
        reveal(recv_counted);
        if known {
            let t0 = o.paths.amp_trace(path);
            assert(c.paths.amp_trace(path).take(t0.len() + 1 as int) =~= t0.push(AmpEv::Recv(n))) by {
                assert(sc.paths.amp_trace(path) == t0.push(AmpEv::Recv(n)));
            }
        }
    }

    /// `on_datagram` once the datagram is counted: `known` is whether `path` was in the table. Returns the packets'
    /// costs, `c_unit()` per unit of their load.
    #[verifier::spinoff_prover]
    pub(super) fn on_counted(
        &mut self,
        path: PathId,
        datagram_len: usize,
        known: bool,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        rand: &[u8; RAND_LEN],
    ) -> (r: Ghost<nat>)
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            !(old(self).phase_spec() is Draining) && !(old(self).phase_spec() is Closed),
            known == old(self).paths.has(path),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        ensures
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            final(self).crypto_kept_g(*old(self), plains_crypto(crate::protect::plains_view(packets@))),
            !(old(self).phase_spec() is Open) ==> final(self).crypto_kept(*old(self)),
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (error matches Some((_, h)) && old(
                self,
            ).gate_spec(path, datagram_len, &h) && old(self).paths.has(path) ==> final(self).phase_spec() is Closing),
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (!(error matches Some((_, h))
                && old(self).gate_spec(path, datagram_len, &h)) ==> *final(self) == *old(self)),
            r@ <= c_unit() * plains_load(crate::protect::plains_view(packets@)),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost g = plains_crypto(crate::protect::plains_view(packets@));
        let ghost mut work: nat = 0;
        let mut known = known;
        proof {
            self.lemma_grew_same(*self);
        }
        if matches!(self.lc.phase(), Phase::Closing) {
            // §10.2.1: packets are not processed.
            if known {
                self.lc.on_recv_closing(datagram_len as u64);
            }
            proof {
                self.lemma_grew_same(*old(self));
            }
            return Ghost(work);
        }
        let ghost np = packets@.len();
        // §12.2: the first packet's DCID, even if the gate drops that packet.
        let first = if packets.len() > 0 {
            slice_to_vec(packets[0].dcid.as_slice())
        } else {
            match &error {
                Some((_, h)) => slice_to_vec(h.dcid.as_slice()),
                None => return Ghost(work),
            }
        };
        let ghost s1 = *self;
        let now = self.now;
        //= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
        //# Receivers MUST be able to
        //# process coalesced packets.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
        //# The receiver of coalesced QUIC packets MUST
        //# individually process each QUIC packet and separately acknowledge
        //# them, as if they were received as the payload of different UDP
        //# datagrams.
        if packets.len() > 0 {
            let ghost ps = packets@;
            proof {
                assert(crate::protect::plains_view(ps).take(0) =~= Seq::<SpecPlain>::empty());
            }
            for p in it: packets
                invariant
                    !self.budgeted(),
                    !old(self).budgeted(),
                    it.seq() == ps,
                    g == plains_crypto(crate::protect::plains_view(ps)),
                    self.wf(),
                    self.settled(),
                    self.out_log() == old(self).out_log(),
                    known == self.paths.has(path),
                    self.phase_spec() is Open,
                    self.amp_grew(s1),
                    self.crypto_kept_g(s1, plains_crypto(crate::protect::plains_view(ps).take(it.index() as int))),
                    work <= c_unit() * plains_load(crate::protect::plains_view(ps).take(it.index() as int)),
                    s1 == *old(self),
                    forall|j: int| 0 <= j < it.seq().len() ==> plain_wf(#[trigger] it.seq()[j]@),
            {
                let ghost i = it.index() as int;
                let ghost b = *self;
                let ghost pv = p@;
                proof {
                    assert(it.seq()[it.index()] == p);
                    assert(plain_wf(it.seq()[it.index()]@));
                    assert(crate::protect::plains_view(ps)[i] == p@);
                    lemma_plains_crypto_take(crate::protect::plains_view(ps), i);
                    lemma_plains_crypto_take(crate::protect::plains_view(ps), i + 1);
                    lemma_plains_load_take(crate::protect::plains_view(ps), i);
                    lemma_plains_load_take(crate::protect::plains_view(ps), i + 1);
                }
                let (r, Ghost(c)) = self.on_counted_one(path, datagram_len, known, first.as_slice(), p, now, rand);
                proof {
                    self.lemma_grew_trans(b, s1);
                    Connection::lemma_crypto_kept_g_trans(s1, b, *self, plains_crypto(crate::protect::plains_view(ps).take(i)), frames_crypto(pv.frames));
                    Connection::lemma_crypto_kept_g_mono(*self, s1, plains_crypto(crate::protect::plains_view(ps).take(i + 1)), g);
                    work = work + c;
                    lemma_unit_step(work, c, plains_load(crate::protect::plains_view(ps).take(i)), plain_load(pv), plains_load(crate::protect::plains_view(ps)), plains_load(crate::protect::plains_view(ps).take(i + 1)));
                }
                match r {
                    Some(kn) => known = kn,
                    None => return Ghost(work),
                }
            }
            proof {
                assert(crate::protect::plains_view(ps).take(ps.len() as int) =~= crate::protect::plains_view(ps));
            }
        }
        proof {
            if np == 0 {
                Connection::lemma_crypto_kept_g_refl(*self, g);
            }
        }
        if let Some((code, h)) = error {
            proof {
                if np == 0 {
                    assert(*self == s1);
                }
            }
            let ghost b4 = *self;
            self.close_on_error(path, datagram_len, first.as_slice(), known, code, &h, Ghost(RxCx { path, packets: Seq::empty(), now: 0, mad: 0 }));
            proof {
                self.lemma_grew_trans(b4, s1);
                Connection::lemma_crypto_kept_g_trans(s1, b4, *self, g, 0);
            }
        }
        Ghost(work)
    }

    /// One packet of `on_counted`'s datagram (split from it for the rlimit): §12.2's DCID check and the gate, the
    /// path admitted if new, then the packet. `None` when the datagram stops here: a full path table, a
    /// connection error (closed), or a connection no longer open; else `Some` of whether `path` is known.
    #[verifier::spinoff_prover]
    pub(super) fn on_counted_one(
        &mut self,
        path: PathId,
        datagram_len: usize,
        known: bool,
        first: &[u8],
        p: PlainPacket,
        now: u64,
        rand: &[u8; RAND_LEN],
    ) -> (r: (Option<bool>, Ghost<nat>))
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            plain_wf(p@),
        ensures
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            final(self).crypto_kept_g(*old(self), frames_crypto(p@.frames)),
            r.0 matches Some(kn) ==> final(self).phase_spec() is Open && kn == final(self).paths.has(path),
            // The packet's (`on_packet`).
            r.1@ <= c_unit() * plain_load(p@),
            final(self).budgeted() == old(self).budgeted(),
    {
        let ghost g = frames_crypto(p@.frames);
        let ghost mut work: nat = 0;
        proof {
            self.lemma_grew_same(*self);
        }
        // §12.2: a packet with another DCID is ignored.
        if eq_bytes(p.dcid.as_slice(), first) && self.gate_packet(path, datagram_len, &p) {
            let mut known = known;
            if !known {
                let ghost b0 = *self;
                // §9: at `MAX_PATHS` the datagram is dropped uncounted.
                let ok = self.ensure_path(path);
                if !ok {
                    return (None, Ghost(work));
                }
                let ghost b1 = *self;
                // §8.1: the whole datagram, including packets the gate already dropped.
                self.count_recv(path, datagram_len as u64);
                proof {
                    self.lemma_grew_trans(b1, b0);
                    Connection::lemma_crypto_kept_trans(b0, b1, *self);
                }
                known = true;
            }
            let ghost b2 = *self;
            //= https://www.rfc-editor.org/rfc/rfc9000#section-5.2
            //# An
            //# endpoint MUST generate a connection error if processing the contents
            //# of these packets prior to discovering an error, or fully revert any
            //# changes made during that processing.
            let (r, Ghost(c)) = self.on_packet(path, p, now, rand);
            proof {
                self.lemma_grew_trans(b2, *old(self));
                Connection::lemma_crypto_kept_g_trans(*old(self), b2, *self, 0, g);
                work = work + c;
            }
            if let Err(c) = r {
                let ghost b3 = *self;
                self.close_internal(c);
                proof {
                    self.lemma_grew_same(b3);
                    self.lemma_grew_trans(b3, *old(self));
                    Connection::lemma_crypto_kept_g_trans(*old(self), b3, *self, g, 0);
                }
                return (None, Ghost(work));
            }
            // CONNECTION_CLOSE, or a closed connection.
            if !matches!(self.lc.phase(), Phase::Open) {
                return (None, Ghost(work));
            }
            return (Some(known), Ghost(work));
        }
        (Some(known), Ghost(work))
    }

    /// A path not in the table admitted (`ensure_path`) and the datagram counted on it (`count_recv`, §8.1); false at
    /// `MAX_PATHS`, nothing changed (split from `on_counted_one_b` and `close_on_error` for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn admit_count(&mut self, path: PathId, n: u64, Ghost(cx): Ghost<RxCx>) -> (ok: bool)
        requires
            old(self).wf(),
            old(self).settled(),
            !old(self).paths.has(path),
            cx.path == path,
        ensures
            Connection::paths_within(*old(self), *final(self), path),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).rx_kept(*old(self)),
            final(self).crypto_kept(*old(self)),
            ok ==> final(self).paths.has(path),
            !ok ==> *final(self) == *old(self),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the path's slot on `rs`.
            ok && old(self).budgeted() ==> Connection::rx_add_work(*old(self), *final(self), seq![RxRecEv::AddPath(path)], cx),
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
    {
        let ghost b0 = *self;
        let ok = self.ensure_path(path);
        if !ok {
            return false;
        }
        let ghost b1 = *self;
        self.count_recv(path, n);
        proof {
            Connection::lemma_dgram_frame_trans(b0, b1, *self);
            self.lemma_grew_trans(b1, b0);
            Connection::lemma_crypto_kept_trans(b0, b1, *self);
            if b0.budgeted() {
                Connection::lemma_add_path(b0, b1, *self, cx);
            }
        }
        true
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-14
    //# Therefore, an endpoint MUST NOT close a connection
    //# when it receives a datagram that does not meet size constraints; the
    //# endpoint MAY discard such datagrams.
    /// The connection error of the packet with header `h`, which stopped its datagram: it closes
    /// the connection only if `h` passes `gate_packet` and the §12.2 DCID check, as a packet must
    /// to be processed. Otherwise the packet is discarded like any gated-out packet.
    #[verifier::spinoff_prover]
    pub(super) fn close_on_error(&mut self, path: PathId, len: usize, first: &[u8], known: bool, code: u64, h: &PlainPacket, Ghost(cx): Ghost<RxCx>)
        requires
            cx.path == path,
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            code <= VARINT_MAX,
            plain_wf(h@),
        ensures
            Connection::paths_within(*old(self), *final(self), path),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept(*old(self)),
            !(h.dcid@ == first@ && old(self).gate_spec(path, len, h)) ==> *final(self) == *old(self),
            h.dcid@ == first@ && old(self).gate_spec(path, len, h) && old(self).paths.has(path)
                ==> final(self).phase_spec() is Closing,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): at most the path's admission.
            old(self).budgeted() ==> exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_add_work(*old(self), *final(self), e, cx),
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
    {
        proof {
            reveal(Connection::dgram_frame);
            Connection::lemma_add_nil(*self, cx);
            self.lemma_grew_same(*self);
        }
        let ghost mut e_add: Seq<RxRecEv> = Seq::empty();
        if !(eq_bytes(h.dcid.as_slice(), first) && self.gate_packet(path, len, h)) {
            return;
        }
        if !known {
            // §9: at `MAX_PATHS` the datagram is dropped uncounted.
            // §8.1: the whole datagram, as for a packet that admits the path.
            if !self.admit_count(path, len as u64, Ghost(cx)) {
                return;
            }
            proof { e_add = seq![RxRecEv::AddPath(path)]; }
        }
        let ghost b2 = *self;
        let now = self.now;
        let reason: Vec<u8> = Vec::new();
        self.close_body(code, false, reason.as_slice(), now);
        proof {
            self.lemma_grew_same(b2);
            if old(self).budgeted() {
                Connection::lemma_still_struct(b2, *self, path);
                Connection::lemma_add_still(*old(self), b2, *self, e_add, cx);
            }
        }
    }

    /// `path` is known, or now added; false at `MAX_PATHS`.
    #[verifier::spinoff_prover]
    pub(super) fn ensure_path(&mut self, path: PathId) -> (ok: bool)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            Connection::paths_within(*old(self), *final(self), path),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).rx_kept(*old(self)),
            ok ==> final(self).paths.has(path),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK): only the path table and `rs` move: a new path's slot on `rs` (`rec_step_add_path`),
            // every known path's state kept.
            *final(self) == (Connection { paths: final(self).paths, rs: final(self).rs, ..*old(self) }),
            old(self).paths.has(path) || !ok ==> *final(self) == *old(self),
            ok && !old(self).paths.has(path) && old(self).rs is Some ==> crate::api::recovery::rec_step_add_path(
                old(self).rs_view()->0, final(self).rs_view()->0, path),
            old(self).rs is None ==> final(self).rs is None,
            forall|q: PathId| q != path ==> #[trigger] final(self).paths.path(q) == old(self).paths.path(q),
            Connection::dgram_frame(*old(self), *final(self)),
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        if self.paths.index(path).is_some() {
            proof {
                reveal(Connection::dgram_frame);
                self.lemma_grew_same(*self);
            }
            return true;
        }
        let ok = self.admit_path(path);
        proof { reveal(Connection::dgram_frame); }
        ok
    }

    /// `ensure_path` for a path not in the table (split from it for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn admit_path(&mut self, path: PathId) -> (ok: bool)
        requires
            old(self).wf(),
            old(self).settled(),
            !old(self).paths.has(path),
        ensures
            Connection::paths_within(*old(self), *final(self), path),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).rx_kept(*old(self)),
            ok ==> final(self).paths.has(path),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK): only the path table and `rs` move: a new path's slot on `rs` (`rec_step_add_path`),
            // every known path's state kept.
            *final(self) == (Connection { paths: final(self).paths, rs: final(self).rs, ..*old(self) }),
            !ok ==> *final(self) == *old(self),
            ok && !old(self).paths.has(path) && old(self).rs is Some ==> crate::api::recovery::rec_step_add_path(
                old(self).rs_view()->0, final(self).rs_view()->0, path),
            old(self).rs is None ==> final(self).rs is None,
            forall|q: PathId| q != path ==> #[trigger] final(self).paths.path(q) == old(self).paths.path(q),
    {
        proof { reveal(parts::wf_amp); reveal(parts::wf_log_paths); reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        let ghost s0 = *self;
        if !self.paths.insert(path) {
            return false;
        }
        // QC6A2-R4: the recovery's slot for the new path (`wf_pn`'s path tie).
        let ghost s1 = *self;
        proof {
            assert forall|q: PathId| #[trigger] s1.paths.has(q) implies s0.paths.has(q) || q == path by {
                let i = choose|i: int| 0 <= i < s1.paths.ids().len() && s1.paths.ids()[i] == q;
                if i < s0.paths.ids().len() {
                    assert(s0.paths.ids()[i] == q);
                }
            }
        }
        if let Some(r) = &mut self.rs {
            let ghost r0 = *r;
            proof {
                reveal(parts::wf_pn);
                assert(!s0.paths.ids().contains(path));
                assert(!r.view().cc.contains_key(path));
                assert(r.view().cc.dom().len() == s0.paths.ids().len());
            }
            r.add_path_core(path);
            proof {
                reveal(parts::wf_pn);
                reveal(rs_pend_of);
                assert(r.view().cc.dom().len() == r0.view().cc.dom().len() + 1);
                assert(s0.wf_pn());
                assert(s1.paths.ids() =~= s0.paths.ids().push(path));
                assert(r0 == s0.rs->0);
                assert(r.view().cc.dom().len() == s1.paths.ids().len());
                assert(r.wf());
                assert(r.view().space_gen == r0.view().space_gen);
                assert(r.store(PacketKind::Initial).next_pn_spec() == r0.store(PacketKind::Initial).next_pn_spec());
                assert(r.store(PacketKind::Handshake).next_pn_spec() == r0.store(PacketKind::Handshake).next_pn_spec());
                assert(r.store(PacketKind::OneRtt).next_pn_spec() == r0.store(PacketKind::OneRtt).next_pn_spec());
                assert forall|q: PathId| #[trigger] s1.paths.ids().contains(q) <==> r.view().cc.contains_key(q) by {
                    let n = s0.paths.ids().len() as int;
                    assert(s1.paths.ids()[n] == path);
                    if s1.paths.ids().contains(q) {
                        let i = choose|i: int| 0 <= i < s1.paths.ids().len() && s1.paths.ids()[i] == q;
                        if i < n {
                            assert(s0.paths.ids()[i] == q);
                        }
                    }
                    if s0.paths.ids().contains(q) {
                        let j = choose|j: int| 0 <= j < n && s0.paths.ids()[j] == q;
                        assert(s1.paths.ids()[j] == q);
                    }
                    assert(r.view().cc.contains_key(q) == (q == path || r0.view().cc.contains_key(q)));
                }
                assert(rs_pend_of(Some(*r)) == rs_pend_of(Some(r0)));
                assert(r.view().backlog == r0.view().backlog && r.view().teardown == r0.view().teardown);
            }
        }
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_pieces);
            reveal(rs_pend_of);
            assert(s0.wf_pn());
            assert(self.out_log@ == s0.out_log@ && self.sent_i == s0.sent_i && self.sent_h == s0.sent_h && self.sent_1 == s0.sent_1);
            assert(self.live_i == s0.live_i && self.live_h == s0.live_h);
            if self.rs is None {
                assert(s0.rs is None);
            } else {
                let r = self.rs->0;
                let r0 = s0.rs->0;
                assert(s0.rs is Some);
                assert(r.wf());
                assert(r.view().cc.dom().len() == self.paths.ids().len());
                assert forall|q: PathId| #[trigger] self.paths.ids().contains(q) <==> r.view().cc.contains_key(q) by {}
                assert(r.view().space_gen == r0.view().space_gen);
                assert(r.store(PacketKind::Initial) == r0.store(PacketKind::Initial));
                assert(r.store(PacketKind::Handshake) == r0.store(PacketKind::Handshake));
                assert(r.store(PacketKind::OneRtt) == r0.store(PacketKind::OneRtt));
                assert(r.store(PacketKind::Initial).next_pn_spec() == self.sent_i.next_pn_spec());
                assert(r.store(PacketKind::Handshake).next_pn_spec() == self.sent_h.next_pn_spec());
                assert(r.store(PacketKind::OneRtt).next_pn_spec() == self.sent_1.next_pn_spec());
                assert(self.live_i ==> r.view().space_gen[crate::api::recovery::sp(PacketKind::Initial)] == 0);
                assert(self.live_h ==> r.view().space_gen[crate::api::recovery::sp(PacketKind::Handshake)] == 0);
            }
            assert(self.wf_pn());
            assert(self.wf_pieces());
            // QC6CUT6-R7: the new slot starts in epoch 0; every other path and slot as it was.
            assert(self.wf_epoch()) by {
                reveal(parts::wf_epoch);
                assert(s0.wf_epoch());
                if self.rs is Some {
                    let r = self.rs->0;
                    let r0 = s0.rs->0;
                    assert forall|q: PathId| #[trigger] r.view().cc.contains_key(q) && !(self.paths.state_spec(q)
                        is Validated) implies r.view().cc[q].epoch == 0 by {
                        if q != path {
                            assert(r0.view().cc.contains_key(q));
                            assert(self.paths.path(q) == s0.paths.path(q));
                        }
                    }
                }
            }
        }
        proof {
            let log = self.out_log@;
            s0.paths.lemma_wf();
            self.paths.lemma_wf();
            assert forall|q: PathId| #[trigger] self.paths.has(q) implies q == path || s0.paths.has(q) by {
                let i = choose|i: int| 0 <= i < self.paths.ids().len() && self.paths.ids()[i] == q;
                if i < s0.paths.ids().len() {
                    assert(s0.paths.ids()[i] == q);
                }
            }
            assert forall|q: PathId| #[trigger] s0.paths.has(q) implies self.paths.has(q) by {
                let i = choose|i: int| 0 <= i < s0.paths.ids().len() && s0.paths.ids()[i] == q;
                assert(self.paths.ids()[i] == q);
            }
            assert forall|i: int| 0 <= i < log.len() implies (#[trigger] log[i]).path != path by {
                assert(s0.paths.index_spec(log[i].path) is Some);
            }
            lemma_log_sends_absent(log, path);
            assert(self.paths.has(path)) by {
                assert(self.paths.ids()[s0.paths.ids().len() as int] == path);
            }
            assert(self.wf_amp()) by {
                assert forall|q: PathId| #[trigger] self.paths.has(q) implies amp_ok(
                    self.paths.amp_trace(q),
                ) && sent_entries(self.paths.amp_trace(q)) == log_sends(log, q) by {
                    assert(path_ok(self.paths.path(q)));
                    if q == path {
                        assert(self.paths.amp_trace(q) == Seq::<AmpEv>::empty());
                        assert(log_sends(log, q) =~= sent_entries(self.paths.amp_trace(q)));
                    } else {
                        assert(s0.paths.has(q));
                    }
                }
            }
            assert(self.wf_log_paths()) by {
                assert forall|i: int| 0 <= i < log.len() implies #[trigger] self.paths.index_spec(
                    log[i].path,
                ) is Some by {
                    assert(s0.paths.index_spec(log[i].path) is Some);
                    assert(self.paths.has(log[i].path));
                }
            }
            assert(self.wf_dcids());
            assert(self.wf_parts()) by {
                assert(s0.paths.has(s0.hs_path));
            }
        }
        true
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
    //# For the purposes of
    //# avoiding amplification prior to address validation, servers MUST
    //# count all of the payload bytes received in datagrams that are
    //# uniquely attributed to a single connection.
    /// §8.1: the bytes of a datagram received on `path`.
    #[verifier::spinoff_prover]
    pub(super) fn count_recv(&mut self, path: PathId, n: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).paths.has(path),
        ensures
            Connection::paths_within(*old(self), *final(self), path),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).rx_kept(*old(self)),
            final(self).paths.has(path),
            final(self).paths.amp_trace(path) == old(self).paths.amp_trace(path).push(
                AmpEv::Recv(n as nat),
            ),
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            final(self).paths.path(path).responses == old(self).paths.path(path).responses,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK): every path kept, and its state.
            final(self).paths.ids() == old(self).paths.ids(),
            forall|q: PathId| #[trigger] final(self).paths.state_spec(q) == old(self).paths.state_spec(q),
            Connection::dgram_frame(*old(self), *final(self)),
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); reveal(Connection::dgram_frame); }
        let ghost s0 = *self;
        self.paths.on_recv(path, n);
        proof {
            self.lemma_path_event(s0, path, AmpEv::Recv(n as nat));
        }
    }

    /// A Handshake packet validates the client's address (§8.1) and ends the Initial space (RFC
    /// 9001 §4.9.1). Returns the discard's cost: one retire (`discard`, O(1) since 9b2 Task 10b; 9b2 Task 10d item 2).
    #[verifier::spinoff_prover]
    pub(super) fn validate_hs_path(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).peer_used_kept(*old(self)),
            final(self).crypto_kept(*old(self)),
            r@ <= crate::avl::c_join2() * 127 + 1 + c_sfree(),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        self.paths.set_validated(self.hs_path);
        proof {
            self.lemma_path_event(s0, s0.hs_path, AmpEv::Validated);
        }
        let Ghost(c) = self.discard(PacketKind::Initial);
        Ghost(c)
    }

    /// `self` is `o` with an event other than `Sent` pushed on `id`'s trace.
    pub(super) proof fn lemma_path_event(&self, o: Connection, id: PathId, e: AmpEv)
        requires
            o.wf(),
            o.paths.has(id),
            !(e is Sent),
            self.paths.wf(),
            kept(o.paths, self.paths, id),
            self.paths.amp_trace(id) == o.paths.amp_trace(id).push(e),
            self.paths.path(id).dcid == o.paths.path(id).dcid,
            self.paths.path(id).peer_used == o.paths.path(id).peer_used,
            self.out_log@ == o.out_log@,
            self.peer_cids == o.peer_cids,
        ensures
            self.paths.has(id),
            self.wf_amp(),
            self.wf_log_paths(),
            self.wf_dcids(),
            self.rs == o.rs ==> self.wf_epoch(),
    {
        reveal(parts::wf_parts);
        let t = o.paths.amp_trace(id);
        assert(t.push(e).drop_last() =~= t);
        assert(o.paths.has(id));
        self.lemma_path_edit(o, id);
        self.lemma_dcids_same(o, id);
        if self.rs == o.rs {
            Connection::lemma_validated_grew(o.paths, self.paths, id);
            Connection::lemma_epoch_kept(o, *self);
        }
    }

    /// QC6CUT6-R7: `b` is `a` with only path `id` edited, and `id`'s trace grew: a validated path stays validated
    /// (`path_ok`: `Validated` is `validated_in` of the trace).
    pub(super) proof fn lemma_validated_grew(a: Paths, b: Paths, id: PathId)
        requires
            a.wf(),
            b.wf(),
            a.has(id),
            kept(a, b, id),
            b.amp_trace(id).len() > 0 && b.amp_trace(id).drop_last() == a.amp_trace(id),
        ensures
            forall|q: PathId| #[trigger] a.state_spec(q) is Validated ==> b.state_spec(q) is Validated,
    {
        a.lemma_wf();
        b.lemma_wf();
        assert(b.has(id));
        assert(path_ok(a.path(id)) && path_ok(b.path(id)));
    }

    /// `self` is `o` with path `id` edited, its sends unchanged.
    pub(super) proof fn lemma_path_edit(&self, o: Connection, id: PathId)
        requires
            o.wf_amp(),
            o.wf_log_paths(),
            o.paths.wf(),
            self.paths.wf(),
            kept(o.paths, self.paths, id),
            sent_entries(self.paths.amp_trace(id)) == sent_entries(o.paths.amp_trace(id)),
            self.out_log@ == o.out_log@,
        ensures
            self.wf_amp(),
            self.wf_log_paths(),
            // QC6CUT6-R7: `id` kept validated if it was, `rs` alone.
            self.rs == o.rs && o.wf_epoch() && (o.paths.state_spec(id) is Validated ==> self.paths.state_spec(id)
                is Validated) ==> self.wf_epoch(),
    {
        reveal(parts::wf_amp); reveal(parts::wf_log_paths);
        if self.rs == o.rs && o.wf_epoch() && (o.paths.state_spec(id) is Validated ==> self.paths.state_spec(id) is Validated) {
            assert forall|q: PathId| #[trigger] o.paths.state_spec(q) is Validated implies self.paths.state_spec(q) is Validated by {
                if q != id {
                    assert(self.paths.path(q) == o.paths.path(q));
                }
            }
            Connection::lemma_epoch_kept(o, *self);
        }
        self.paths.lemma_wf();
        assert(self.wf_amp()) by {
            assert forall|q: PathId| #[trigger] self.paths.has(q) implies amp_ok(
                self.paths.amp_trace(q),
            ) && sent_entries(self.paths.amp_trace(q)) == log_sends(self.out_log@, q) by {
                assert(path_ok(self.paths.path(q)));
                assert(o.paths.has(q));
            }
        }
        assert(self.wf_log_paths()) by {
            assert forall|i: int| 0 <= i < self.out_log@.len() implies #[trigger] self.paths.index_spec(
                self.out_log@[i].path,
            ) is Some by {
                assert(o.paths.index_spec(self.out_log@[i].path) is Some);
            }
        }
    }

    /// `self` is `o` with path `id` edited, its DCID and `peer_used` unchanged.
    pub(super) proof fn lemma_dcids_same(&self, o: Connection, id: PathId)
        requires
            o.wf_dcids(),
            kept(o.paths, self.paths, id),
            self.paths.path(id).dcid == o.paths.path(id).dcid,
            self.paths.path(id).peer_used == o.paths.path(id).peer_used,
            self.peer_cids == o.peer_cids,
        ensures
            self.paths.has(id) == o.paths.has(id),
            self.wf_dcids(),
    {
        reveal(parts::wf_dcids);
        assert(self.wf_dcids()) by {
            assert forall|q: PathId| #[trigger]
                self.paths.has(q) implies (self.paths.path(q).dcid matches Some(c) ==> used_cid(
                self.peer_cids.entries(),
                c,
            )) by {
                assert(o.paths.has(q));
            }
            assert forall|q1: PathId, q2: PathId|
                #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) && q1 != q2
                    && self.paths.path(q1).dcid is Some && self.paths.path(q1).dcid
                    == self.paths.path(q2).dcid implies self.paths.path(q1).peer_used
                == self.paths.path(q2).peer_used by {
                assert(o.paths.has(q1));
                assert(o.paths.has(q2));
            }
            assert(o.paths.path(o.paths.active_spec()).dcid is Some);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
    //# Endpoints MUST discard packets that are too small to be valid QUIC
    //# packets.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
    //# Unlike other cases where datagrams are expanded, endpoints MUST NOT
    //# discard datagrams that appear to be too small when they contain
    //# PATH_CHALLENGE or PATH_RESPONSE.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
    //# When an endpoint issues a connection ID, it MUST accept packets that
    //# carry this connection ID for the duration of the connection or until
    //# its peer invalidates the connection ID via a RETIRE_CONNECTION_ID
    //# frame (Section 19.16).
    //
    //= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
    //# A server MUST NOT process
    //# incoming 1-RTT protected packets before the TLS handshake is
    //# complete.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
    //# A server MUST discard an Initial packet that is carried in a UDP
    //# datagram with a payload that is smaller than the smallest allowed
    //# maximum datagram size of 1200 bytes.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
    //# Duplicate suppression MUST
    //# happen after removing packet protection for the reasons described in
    //# Section 9.5 of [QUIC-TLS].
    /// Whether packet `p` of a `len`-byte datagram on `path` is processed. Too small a packet is
    /// `MIN_SHORT_PACKET` (route, 3b) or a failed decryption (3e), so it never reaches this
    /// point; the only size rule here is §14.1's for Initial, so small PATH_* datagrams pass. Too
    /// many PATH_CHALLENGEs drop the whole packet unacknowledged, which the peer sees as loss
    /// (§21.9 "dropping packets", at `MAX_RESPONSES`), and no challenge is lost inside an
    /// acknowledged packet.
    #[verifier::spinoff_prover]
    pub(super) fn gate_packet(&self, path: PathId, len: usize, p: &PlainPacket) -> (ok: bool)
        requires
            self.wf(),
        ensures
            ok == self.gate_spec(path, len, p),
    {
        proof { reveal(parts::wf_parts); }
        let dcid = p.dcid.as_slice();
        let duplicate = match p.kind {
            PacketKind::Initial => {
                if len < MIN_INITIAL_DATAGRAM || !self.live_i || path != self.hs_path
                    || !self.ids.initial_scid_ok(p.scid.as_slice()) || !(eq_bytes(dcid, self.ids.odcid())
                    || self.local_cids.is_active(dcid)) {
                    return false;
                }
                self.recv_i.is_duplicate(p.pn)
            },
            PacketKind::Handshake => {
                if !self.live_h || path != self.hs_path || !self.local_cids.is_active(dcid) {
                    return false;
                }
                self.recv_h.is_duplicate(p.pn)
            },
            PacketKind::OneRtt => {
                if !self.complete || !self.local_cids.is_active(dcid) {
                    return false;
                }
                self.recv_1.is_duplicate(p.pn)
            },
        };
        let room = match self.paths.index(path) {
            Some(_) => self.paths.response_room(path),
            None => MAX_RESPONSES,
        };
        !duplicate && count_challenges(p.frames.as_slice()) <= room
    }

    /// Records packet `pn` of space `k` as received at `now`, so it can be acknowledged; `on_packet` calls it
    /// only after every frame returned `Ok` (P10).
    pub(super) fn record_packet(&mut self, k: PacketKind, pn: u64, eliciting: bool, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            !old(self).recv(k).is_duplicate_spec(pn),
            pn <= PN_MAX,
        ensures
            final(self).wf(),
            final(self).settled(),
            final(self).paths == old(self).paths,
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK): only the space's receive state and the idle timer move; `pn` joins the space's
            // received history (CACK-R1).
            *final(self) == (Connection { recv_i: final(self).recv_i, recv_h: final(self).recv_h, recv_1: final(self).recv_1, idle: final(self).idle, ..*old(self) }),
            forall|j: PacketKind| #[trigger] final(self).recv(j).received_pns() == if j == k {
                old(self).recv(k).received_pns().insert(pn)
            } else {
                old(self).recv(j).received_pns()
            },
            Connection::dgram_frame(*old(self), *final(self)),
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); reveal(Connection::dgram_frame); }
        match k {
            PacketKind::Initial => self.recv_i.on_packet(pn, eliciting, now),
            PacketKind::Handshake => self.recv_h.on_packet(pn, eliciting, now),
            PacketKind::OneRtt => self.recv_1.on_packet(pn, eliciting, now),
        }
        self.idle.on_packet_processed(now);
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
    //# A packet MUST NOT be acknowledged until packet protection has been
    //# successfully removed and all frames contained in the packet have been
    //# processed.
    /// One packet that passed `gate_packet`. P10: the packet number is recorded, so the packet
    /// can be acknowledged, only after every frame returned `Ok`.
    /// Returns its cost, `c_unit()` per unit of its load (9b2 Task 10d): its frames', and the Initial space's discard
    /// when it is the first Handshake packet (`validate_hs_path`).
    pub(super) fn on_packet(
        &mut self,
        path: PathId,
        p: PlainPacket,
        now: u64,
        rand: &[u8; RAND_LEN],
    ) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            plain_wf(p@),
            !old(self).recv(p.kind).is_duplicate_spec(p.pn),
            p.kind is OneRtt ==> old(self).complete,
            old(self).live(p.kind),
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths.has(path),
            r.0 matches Err(c) ==> c <= VARINT_MAX,
            r.0 is Err ==> final(self).recv(p.kind).seen() == old(self).recv(p.kind).seen(),
            r.0 is Ok && final(self).phase_spec() is Open ==> final(self).paths.path(path).peer_used
                == Some(p.dcid@),
            final(self).crypto_kept_g(*old(self), frames_crypto(p@.frames)),
            r.1@ <= c_unit() * plain_load(p@),
            final(self).budgeted() == old(self).budgeted(),
    {
        let ghost g = frames_crypto(p@.frames);
        let ghost mut work: nat = 0;
        let k = p.kind;
        let pn = p.pn;
        let dcid = p.dcid;
        let frames = p.frames;
        let eliciting = is_ack_eliciting(frames.as_slice());
        let non_probing = has_non_probing(frames.as_slice());
        let (f, Ghost(cf)) = self.on_frames(k, path, dcid.as_slice(), frames, now, rand);
        let ghost s1 = *self;
        proof {
            work = work + cf;
            lemma_packet_cost(cf, 0, frames_load(p@.frames), plain_load(p@));
        }
        if f.is_err() {
            return (f, Ghost(work));
        }
        if !matches!(self.lc.phase(), Phase::Open) {
            return (Ok(()), Ghost(work));
        }
        let Ghost(cd) = self.after_frames(k, path, pn, dcid.as_slice(), eliciting, non_probing, now, rand);
        proof {
            lemma_packet_cost(cf, cd, frames_load(p@.frames), plain_load(p@));
            work = work + cd;
            Connection::lemma_crypto_kept_g_trans(*old(self), s1, *self, g, 0);
        }
        (Ok(()), Ghost(work))
    }

    /// The rest of `on_packet` once its frames returned `Ok` and the connection is still Open: records the packet
    /// (`record_packet`) and the DCID the peer used on `path`, then a Handshake packet validates the handshake path
    /// and a 1-RTT packet may migrate. Returns the cost of the Initial space's discard, if any.
    pub(super) fn after_frames(
        &mut self,
        k: PacketKind,
        path: PathId,
        pn: u64,
        dcid: &[u8],
        eliciting: bool,
        non_probing: bool,
        now: u64,
        rand: &[u8; RAND_LEN],
    ) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).paths.has(path),
            !old(self).recv(k).is_duplicate_spec(pn),
            pn <= PN_MAX,
            dcid@.len() <= MAX_CID_LEN,
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths.has(path),
            final(self).paths.path(path).peer_used == Some(dcid@),
            final(self).crypto_kept(*old(self)),
            r@ <= crate::avl::c_join2() * 127 + 1 + c_sfree(),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(parts::wf_parts); }
        let ghost mut work: nat = 0;
        self.record_packet(k, pn, eliciting, now);
        let ghost s1 = *self;
        self.note_peer_used(path, dcid);
        let ghost s2 = *self;
        proof {
            s2.lemma_grew_trans(s1, *old(self));
            Connection::lemma_crypto_kept_g_trans(*old(self), s1, s2, 0, 0);
        }
        match k {
            PacketKind::Handshake => {
                if !matches!(self.paths.state(self.hs_path), PathState::Validated) {
                    let Ghost(cd) = self.validate_hs_path();
                    proof {
                        work = work + cd;
                        self.lemma_grew_trans(s2, *old(self));
                        Connection::lemma_crypto_kept_g_trans(*old(self), s2, *self, 0, 0);
                    }
                }
            },
            PacketKind::OneRtt => {
                self.after_one_rtt(path, non_probing, pn, now, rand);
                proof {
                    self.lemma_grew_trans(s2, *old(self));
                    Connection::lemma_crypto_kept_g_trans(*old(self), s2, *self, 0, 0);
                }
            },
            PacketKind::Initial => {},
        }
        Ghost(work)
    }

    /// The frames of one packet, stopping at the first error or once no longer Open: in `[CC,
    /// Stream]`, `streams` is None by the second frame. Returns their costs, `c_unit()` per unit of their load.
    #[verifier::spinoff_prover]
    pub(super) fn on_frames(
        &mut self,
        k: PacketKind,
        path: PathId,
        dcid: &[u8],
        frames: Vec<Frame>,
        now: u64,
        rand: &[u8; RAND_LEN],
    ) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            frames_received(frames_view(frames@), k),
            dcid@.len() <= MAX_CID_LEN,
            k is OneRtt ==> old(self).complete,
            old(self).live(k),
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).frames_kept_g(*old(self), frames_crypto(frames_view(frames@))),
            r.0 matches Err(c) ==> c <= VARINT_MAX,
            r.1@ <= c_unit() * frames_load(frames_view(frames@)),
            final(self).budgeted() == old(self).budgeted(),
    {
        let ghost fs = frames@;
        let ghost mut work: nat = 0;
        proof {
            assert(frames_view(fs).take(0) =~= Seq::<SpecFrame>::empty());
        }
        for f in it: frames
            invariant
                !self.budgeted(),
                !old(self).budgeted(),
                self.amp_grew(*old(self)),
                self.wf(),
                self.settled(),
                self.frames_kept_g(*old(self), frames_crypto(frames_view(fs).take(it.index() as int))),
                work <= c_unit() * frames_load(frames_view(fs).take(it.index() as int)),
                self.phase_spec() is Open,
                self.paths.has(path),
                it.seq() == fs,
                frames_received(frames_view(fs), k),
                dcid@.len() <= MAX_CID_LEN,
                k is OneRtt ==> self.complete,
                self.live(k),
        {
            let ghost i = it.index() as int;
            let ghost s0 = *self;
            proof {
                assert(fs[i] == f);
                assert(frames_view(fs)[i] == f@);
                lemma_frames_crypto_take(frames_view(fs), i);
                lemma_frames_crypto_take(frames_view(fs), i + 1);
                lemma_frames_load_take(frames_view(fs), i);
                lemma_frames_load_take(frames_view(fs), i + 1);
            }
            let (r, Ghost(c)) = self.on_frame(k, path, dcid, &f, now, rand);
            proof {
                Connection::lemma_frames_kept_g_trans(*old(self), s0, *self, frames_crypto(frames_view(fs).take(i)), frame_crypto(f@));
                Connection::lemma_frames_kept_g_mono(*self, *old(self), frames_crypto(frames_view(fs).take(i + 1)), frames_crypto(frames_view(fs)));
                work = work + c;
                lemma_unit_step(work, c, frames_load(frames_view(fs).take(i)), frame_load(f@), frames_load(frames_view(fs)), frames_load(frames_view(fs).take(i + 1)));
            }
            if r.is_err() {
                return (r, Ghost(work));
            }
            if !matches!(self.lc.phase(), Phase::Open) {
                return (Ok(()), Ghost(work));
            }
        }
        proof {
            assert(frames_view(fs).take(fs.len() as int) =~= frames_view(fs));
        }
        (Ok(()), Ghost(work))
    }

    /// Dispatches one frame. Returns its cost, within `c_unit()` per unit of its load (9b2 Task 10d): a CRYPTO
    /// frame's store work, a stream-layer frame's stream work, an ACK's stream removals. Excluded: the CID and path
    /// frames' tables and responses (Q13, Q14, Q17, Q18: docs/rca/2026-11-12-cost-sweep.md, 9b4).
    #[verifier::spinoff_prover]
    pub(super) fn on_frame(
        &mut self,
        k: PacketKind,
        path: PathId,
        dcid: &[u8],
        f: &Frame,
        now: u64,
        rand: &[u8; RAND_LEN],
    ) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).budgeted(),
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            frame_wf(f@),
            frame_permitted(spec_frame_type(f@), k),
            !(f@ is HandshakeDone),
            dcid@.len() <= MAX_CID_LEN,
            k is OneRtt ==> old(self).complete,
            old(self).live(k),
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept_g(*old(self), frame_crypto(f@)),
            r.0 matches Err(c) ==> c <= VARINT_MAX,
            r.1@ <= c_unit() * frame_load(f@),
            final(self).budgeted() == old(self).budgeted(),
    {
        // The stream family reaches only 1-RTT, so `wf`'s `complete` clause gives `streams`.
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            if is_stream_layer_frame(f@) {
                if let SpecFrame::Stream { offset, fin, .. } = f@ {
                    lemma_stream_type_bits(if offset > 0 { 4 } else { 0 }, if fin { 1 } else { 0 });
                }
                assert(k is OneRtt);
            }
            lemma_frame_unit(f@);
            self.lemma_n_live();
        }
        let ghost mut work: nat = 0;
        match f {
            Frame::Padding | Frame::Ping => (Ok(()), Ghost(work)),
            // `frames_received` excludes it.
            Frame::HandshakeDone => {
                proof {
                    assert(false);
                }
                (Ok(()), Ghost(work))
            },
            Frame::Ack(a) => {
                let ghost n0 = self.n_live();
                let (r, Ghost(c)) = self.on_ack_frame(k, a, now);
                proof {
                    work = work + c;
                    assert(work <= c_ack()) by (nonlinear_arith)
                        requires
                            work == c,
                            c <= (n0 - self.n_live()) * c_gc(),
                            n0 <= max_entries(),
                            c_ack() == max_entries() * c_gc(),
                    ;
                }
                (r, Ghost(work))
            },
            Frame::Crypto { offset, data } => {
                let (r, Ghost(c)) = self.on_crypto_frame(k, *offset, data.as_slice(), now);
                proof {
                    work = work + c;
                }
                (r, Ghost(work))
            },
            Frame::ConnectionClose { .. } => {
                let pto = self.pto();
                self.lc.enter_draining(now, pto);
                let ghost cs = *self;
                self.bury_streams();
                proof {
                    Connection::lemma_streams_conn(cs, *self);
                }
                (Ok(()), Ghost(work))
            },
            Frame::ResetStream { .. }
            | Frame::StopSending { .. }
            | Frame::Stream { .. }
            | Frame::MaxData(_)
            | Frame::MaxStreamData { .. }
            | Frame::MaxStreams { .. }
            | Frame::DataBlocked(_)
            | Frame::StreamDataBlocked { .. }
            | Frame::StreamsBlocked { .. } => {
                let (r, Ghost(c)) = self.on_stream_frame(f, now);
                proof {
                    work = work + c;
                }
                (r, Ghost(work))
            },
            Frame::NewConnectionId { .. } | Frame::RetireConnectionId(_) => (
                self.on_cid_frame(dcid, f, rand),
                Ghost(work),
            ),
            Frame::PathChallenge(_) | Frame::PathResponse(_) => (self.on_path_frame(path, f, now, rand), Ghost(work)),
        }
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    pub fn on_datagram_b(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).budgeted(),
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_dgram(plains_load(crate::protect::plains_view(packets@))),
        ensures
            Self::on_datagram_ensures_b(*old(self), *final(self), path, datagram_len, packets, error, now, rand),
            old(bud).n() - final(bud).n() <= c_dgram(plains_load(crate::protect::plains_view(packets@))),
            // Nothing handed over: nothing freed, nothing done.
            packets@.len() == 0 && error is None ==> old(bud).n() - final(bud).n() <= 0,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            // QS4-R2: the streams take a step (`conn_peer_step`), the peer limits kept.
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
            // H34F-R14: the events appended weigh at most the packets' load.
            h3s_events_load(ev_pushed(old(self).view_spec().streams.events, final(self).view_spec().streams.events))
                <= plains_load(crate::protect::plains_view(packets@)),
            // The frame (G2).
            crate::api_spec::conn_step::frame_on_datagram(old(self).view_spec(), final(self).view_spec()),
            // N7 (COORD-R3): at most the datagram's path added.
            conn_paths_within(old(self).view_spec(), final(self).view_spec(), path),
            // N9: the CIDs issued are `rand`'s.
            conn_issued_by(old(self).view_spec(), final(self).view_spec(), rand_cids(rand@)),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.on_datagram_body_b(path, datagram_len, packets, error, now, rand, Tracked(bud));
            proof { Connection::lemma_conn_rx(*old(self), *self); }
        };
        proof {
            lemma_rs_kept_view(o_rk, *self);
            reveal(Connection::dgram_frame);
            Connection::lemma_issued_by_fields(o_rk, *self, rand_cids(rand@));
        }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_datagram_body_b(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).budgeted(),
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_dgram(plains_load(crate::protect::plains_view(packets@))),
        ensures
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            // The pipeline half (9b2 Task 10d): `c_unit()` per unit of the packets' load (`plains_load`, at most the
            // datagram's bytes): the CRYPTO stores' walks and inserts, the stream-layer frames' work, an ACK's stream
            // removals, the first Handshake packet's discard. Excluded, each a site of docs/rca/2026-11-12-cost-sweep.md
            // owned by 9b4: the received packet numbers' ranges (Q15), the ACK's walk of the in-flight records (Q16) and,
            // per acknowledged frame, its SendStream or CRYPTO context's set update (`on_data_acked`, `on_reset_acked`,
            // O(log n) each, as many as the records acknowledged; carryover cat-C15-9b4), the CID, path and stream-entry
            // tables (Q13, Q14, Q17-Q20), the frame path's event pushes (Q21), a close (`close_internal`,
            // `close_on_error`; Class B). TLS's step is quictls's (D14, 9b5). The packets' and frames' buffers it
            // frees are charged here (`c_pdrop`, `c_dgfix`, fix round 2); their builders are the opening's (Q22-Q25).
            old(bud).n() - final(bud).n() <= c_dgram(plains_load(crate::protect::plains_view(packets@))),
            // Nothing handed over: nothing freed, nothing done.
            packets@.len() == 0 && error is None ==> old(bud).n() - final(bud).n() <= 0,
            // The positions held grow by at most the CRYPTO bytes of the packets, and not at all unless open.
            final(self).crypto_kept_g(*old(self), plains_crypto(crate::protect::plains_view(packets@))),
            !(old(self).phase_spec() is Open) ==> final(self).crypto_kept(*old(self)),
            // §8.1: a datagram on a known path is counted, and nothing after undoes the count.
            old(self).has_path(path) && !(old(self).phase_spec() is Draining) && !(old(
                self,
            ).phase_spec() is Closed) ==> recv_counted(
                old(self).amp_trace(path),
                final(self).amp_trace(path),
                datagram_len as nat,
            ),
            // An error alone: it closes the connection iff its header passes the gate.
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (error matches Some((_, h)) && old(
                self,
            ).gate_spec(path, datagram_len, &h) && old(self).has_path(path) ==> final(self).phase_spec() is Closing),
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (!(error matches Some((_, h))
                && old(self).gate_spec(path, datagram_len, &h)) ==> final(self).phase_spec() is Open),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            // G2: the datagram's frame.
            Connection::dgram_frame(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK): the recovery's events, sound, in order and complete.
            rx_rec_steps(old(self).rs_view(), final(self).rs_view(), path, crate::protect::plains_view(packets@),
                final(self).now, old(self).peer_mad_spec(), final(self).rx_rec_req(*old(self), path)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        let ghost pv = crate::protect::plains_view(packets@);
        proof {
            // Everything handed over is freed in this call, on every path: charged once, here.
            lemma_pdrop(pv);
        }
        if packets.len() > 0 || error.is_some() {
            tick_pdrop(&packets, Tracked(bud));
            tick(Tracked(bud), 27);
            proof {
                assert(c_dgfix() == 27);
            }
        }
        self.on_arrived_b(path, datagram_len, packets, error, now, rand, Tracked(bud));
        proof {
            if pv.len() == 0 {
                assert(plains_load(pv) == 0);
                assert(c_unit() * 0 == 0);
            }
        }
    }

    /// `on_datagram_body_b` after the datagram's charge (split out for the rlimit): the count, then the packets.
    #[verifier::spinoff_prover]
    pub(super) fn on_arrived_b(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).budgeted(),
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_unit() * plains_load(crate::protect::plains_view(packets@)),
        ensures
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            old(bud).n() - final(bud).n() <= c_unit() * plains_load(crate::protect::plains_view(packets@)),
            // The positions held grow by at most the CRYPTO bytes of the packets, and not at all unless open.
            final(self).crypto_kept_g(*old(self), plains_crypto(crate::protect::plains_view(packets@))),
            !(old(self).phase_spec() is Open) ==> final(self).crypto_kept(*old(self)),
            // §8.1: a datagram on a known path is counted, and nothing after undoes the count.
            old(self).has_path(path) && !(old(self).phase_spec() is Draining) && !(old(
                self,
            ).phase_spec() is Closed) ==> recv_counted(
                old(self).amp_trace(path),
                final(self).amp_trace(path),
                datagram_len as nat,
            ),
            // An error alone: it closes the connection iff its header passes the gate.
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (error matches Some((_, h)) && old(
                self,
            ).gate_spec(path, datagram_len, &h) && old(self).has_path(path) ==> final(self).phase_spec() is Closing),
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (!(error matches Some((_, h))
                && old(self).gate_spec(path, datagram_len, &h)) ==> final(self).phase_spec() is Open),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            // G2: the datagram's frame.
            Connection::dgram_frame(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK): the recovery's events, sound, in order and complete.
            rx_rec_steps(old(self).rs_view(), final(self).rs_view(), path, crate::protect::plains_view(packets@),
                final(self).now, old(self).peer_mad_spec(), final(self).rx_rec_req(*old(self), path)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        let ghost pv = crate::protect::plains_view(packets@);
        let known = match self.arrive(path, datagram_len, now) {
            Some(k) => k,
            None => {
                proof {
                    Connection::lemma_rx_cut(*old(self), *self);
                    reveal(Connection::dgram_frame);
                    let cx = RxCx { path, packets: pv, now: self.now, mad: old(self).peer_mad_spec() };
                    Connection::lemma_still_struct(*old(self), *self, path);
                    Connection::lemma_work_still(*old(self), *self, cx);
                    Connection::lemma_work_steps(*old(self), *self, Seq::<RxRecEv>::empty(), cx);
                }
                return;
            },
        };
        let ghost sc = *self;
        proof { Connection::lemma_rx_cut(*old(self), sc); }
        let ghost g = plains_crypto(crate::protect::plains_view(packets@));
        proof {
            assert(forall|h: PlainPacket| sc.gate_spec(path, datagram_len, &h) == old(self).gate_spec(path, datagram_len, &h));
            Connection::lemma_room_kept(*old(self), sc, 0, g, g);
        }
        let ghost cx = RxCx { path, packets: pv, now: sc.now, mad: sc.peer_mad_spec() };
        self.on_counted_b(path, datagram_len, known, packets, error, rand, Tracked(bud), Ghost(cx));
        proof {
            Connection::lemma_work_arrive(*old(self), sc, *self, cx);
            Connection::lemma_rx_trans(*old(self), sc, *self);
            Connection::lemma_dgram_post(*old(self), sc, *self, path, datagram_len as nat, known, g);
            assert(Connection::dgram_frame(*old(self), sc)) by { reveal(Connection::dgram_frame); }
            Connection::lemma_dgram_frame_trans(*old(self), sc, *self);
            if pv.len() == 0 {
                assert(plains_load(pv) == 0);
                assert(c_unit() * 0 == 0);
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_counted_b(
        &mut self,
        path: PathId,
        datagram_len: usize,
        known: bool,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
    )
        requires
            // QC6-LIFT (CONN-ACK): the datagram `cx`, handled at its time.
            cx.packets == crate::protect::plains_view(packets@),
            cx.path == path,
            cx.now == old(self).now,
            cx.mad == old(self).peer_mad_spec(),
            old(self).budgeted(),
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            !(old(self).phase_spec() is Draining) && !(old(self).phase_spec() is Closed),
            known == old(self).paths.has(path),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_unit() * plains_load(crate::protect::plains_view(packets@)),
        ensures
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            final(self).crypto_kept_g(*old(self), plains_crypto(crate::protect::plains_view(packets@))),
            !(old(self).phase_spec() is Open) ==> final(self).crypto_kept(*old(self)),
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (error matches Some((_, h)) && old(
                self,
            ).gate_spec(path, datagram_len, &h) && old(self).paths.has(path) ==> final(self).phase_spec() is Closing),
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (!(error matches Some((_, h))
                && old(self).gate_spec(path, datagram_len, &h)) ==> *final(self) == *old(self)),
            old(bud).n() - final(bud).n() <= c_unit() * plains_load(crate::protect::plains_view(packets@)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the datagram's recovery events.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(*old(self), *final(self), e, cx),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        proof {
            reveal(parts::wf_streams);
            reveal(parts::wf_parts);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_still_struct(*self, *self, path);
            Connection::lemma_work_still(*self, *self, cx);
        }
        proof {
            self.lemma_grew_same(*self);
        }
        if matches!(self.lc.phase(), Phase::Closing) {
            // §10.2.1: packets are not processed.
            if known {
                self.lc.on_recv_closing(datagram_len as u64);
            }
            proof {
                reveal(Connection::dgram_frame);
                self.lemma_grew_same(*old(self));
                Connection::lemma_rx_cut(*old(self), *self);
                Connection::lemma_still_struct(*old(self), *self, path);
                Connection::lemma_work_still(*old(self), *self, cx);
            }
            return;
        }
        let ghost np = packets@.len();
        // §12.2: the first packet's DCID, even if the gate drops that packet.
        let first = if packets.len() > 0 {
            slice_to_vec(packets[0].dcid.as_slice())
        } else {
            match &error {
                Some((_, h)) => slice_to_vec(h.dcid.as_slice()),
                None => {
                    proof { Connection::lemma_rx_cut(*old(self), *self); }
                    return;
                },
            }
        };
        self.on_counted_open_b(path, datagram_len, known, first, packets, error, rand, Tracked(bud), Ghost(cx));
    }

    /// `on_counted_b` on an open connection, from the first packet's DCID on (split out for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn on_counted_open_b(
        &mut self,
        path: PathId,
        datagram_len: usize,
        known: bool,
        first: Vec<u8>,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
    )
        requires
            // QC6-LIFT (CONN-ACK): the datagram `cx`, handled at its time.
            cx.packets == crate::protect::plains_view(packets@),
            cx.path == path,
            cx.now == old(self).now,
            cx.mad == old(self).peer_mad_spec(),
            old(self).budgeted(),
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            old(self).phase_spec() is Open,
            packets@.len() > 0 || error is Some,
            // §12.2: the first packet's DCID, even if the gate drops that packet.
            packets@.len() > 0 ==> first@ == packets@[0].dcid@,
            packets@.len() == 0 ==> (error matches Some((_, h)) && first@ == h.dcid@),
            known == old(self).paths.has(path),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_unit() * plains_load(crate::protect::plains_view(packets@)),
        ensures
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            final(self).crypto_kept_g(*old(self), plains_crypto(crate::protect::plains_view(packets@))),
            !(old(self).phase_spec() is Open) ==> final(self).crypto_kept(*old(self)),
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (error matches Some((_, h)) && old(
                self,
            ).gate_spec(path, datagram_len, &h) && old(self).paths.has(path) ==> final(self).phase_spec() is Closing),
            packets@.len() == 0 && old(self).phase_spec() is Open ==> (!(error matches Some((_, h))
                && old(self).gate_spec(path, datagram_len, &h)) ==> *final(self) == *old(self)),
            old(bud).n() - final(bud).n() <= c_unit() * plains_load(crate::protect::plains_view(packets@)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the datagram's recovery events.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(*old(self), *final(self), e, cx),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        let ghost g = plains_crypto(crate::protect::plains_view(packets@));
        let mut known = known;
        let ghost np = packets@.len();
        proof {
            reveal(parts::wf_streams);
            reveal(parts::wf_parts);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_still_struct(*self, *self, path);
            self.lemma_grew_same(*self);
        }
        let ghost s1 = *self;
        proof {
            Connection::lemma_rx_cut(s1, *self);
            Connection::lemma_dupto_still(s1, s1, cx);
        }
        let ghost mut evs: Seq<RxRecEv> = Seq::empty();
        let ghost mut dn: int = 0;
        let now = self.now;
        //= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
        //# Receivers MUST be able to
        //# process coalesced packets.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
        //# The receiver of coalesced QUIC packets MUST
        //# individually process each QUIC packet and separately acknowledge
        //# them, as if they were received as the payload of different UDP
        //# datagrams.
        if packets.len() > 0 {
            let r = self.on_counted_pkts_b(path, datagram_len, known, first.as_slice(), packets, now, rand, Tracked(bud), Ghost(cx));
            match r {
                Some(kn) => known = kn,
                None => return,
            }
            proof {
                evs = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_dgram_upto(s1, *self, e, cx, np as int);
                dn = np as int;
            }
        }
        proof {
            if np == 0 {
                Connection::lemma_crypto_kept_g_refl(*self, g);
            }
        }
        if let Some((code, h)) = error {
            proof {
                if np == 0 {
                    assert(*self == s1);
                }
            }
            let ghost b4 = *self;
            self.close_on_error(path, datagram_len, first.as_slice(), known, code, &h, Ghost(cx));
            proof {
                let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_add_work(b4, *self, e, cx);
                Connection::lemma_dgram_frame_keys(s1, b4);
                Connection::lemma_dupto_add(s1, b4, *self, evs, e2, cx, dn);
                evs = evs + e2;
                Connection::lemma_dgram_frame_trans(s1, b4, *self);
                Connection::lemma_rx_cut(b4, *self);
                Connection::lemma_rx_trans(s1, b4, *self);
                self.lemma_grew_trans(b4, s1);
                Connection::lemma_crypto_kept_g_trans(s1, b4, *self, g, 0);
            }
        }
        proof { Connection::lemma_dupto_work(s1, *self, evs, cx, dn); }
    }

    /// `on_counted_b`'s packets, in datagram order (split out for the rlimit): `None` once a packet closed the
    /// connection, else whether the path is known after the last.
    #[verifier::spinoff_prover]
    pub(super) fn on_counted_pkts_b(
        &mut self,
        path: PathId,
        datagram_len: usize,
        known: bool,
        first: &[u8],
        packets: Vec<PlainPacket>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
    ) -> (r: Option<bool>)
        requires
            cx.packets == crate::protect::plains_view(packets@),
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.mad == old(self).peer_mad_spec(),
            old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(bud).n() >= c_unit() * plains_load(crate::protect::plains_view(packets@)),
        ensures
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            final(self).crypto_kept_g(*old(self), plains_crypto(crate::protect::plains_view(packets@))),
            old(bud).n() - final(bud).n() <= c_unit() * plains_load(crate::protect::plains_view(packets@)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            r is None ==> exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(*old(self), *final(self), e, cx),
            r matches Some(kn) ==> kn == final(self).paths.has(path) && final(self).phase_spec() is Open,
            r is Some ==> exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_dgram_upto(*old(self), *final(self), e, cx,
                packets@.len() as int),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        let ghost s1 = *self;
        let ghost b0 = bud.n();
        let ghost g = plains_crypto(crate::protect::plains_view(packets@));
        let mut known = known;
        proof {
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_rx_cut(s1, *self);
            Connection::lemma_still_struct(s1, s1, path);
            Connection::lemma_dupto_still(s1, s1, cx);
            self.lemma_grew_same(*self);
        }
        let ghost mut evs: Seq<RxRecEv> = Seq::empty();
        let ghost ps = packets@;
        proof {
            assert(crate::protect::plains_view(ps).take(0) =~= Seq::<SpecPlain>::empty());
        }
        for p in it: packets
            invariant
                Connection::rx_dgram_upto(s1, *self, evs, cx, it.index() as int),
                self.peer_tp == s1.peer_tp,
                self.hs_path == s1.hs_path,
                cx.packets == crate::protect::plains_view(ps),
                cx.path == path,
                cx.now == now,
                cx.mad == s1.peer_mad_spec(),
                Connection::dgram_frame(s1, *self),
                Connection::paths_within(s1, *self, path),
                self.now == s1.now,
                now == s1.now,
                Connection::streams_rx(s1, *self),
                Connection::ev_load(s1, *self) <= plains_load(crate::protect::plains_view(ps).take(it.index() as int)),
                self.budgeted() == old(self).budgeted(),
                Connection::rs_kept(*old(self), *self),
                self.budgeted(),
                it.seq() == ps,
                g == plains_crypto(crate::protect::plains_view(ps)),
                self.wf(),
                self.settled(),
                self.out_log() == old(self).out_log(),
                known == self.paths.has(path),
                self.phase_spec() is Open,
                self.amp_grew(s1),
                self.crypto_kept_g(s1, plains_crypto(crate::protect::plains_view(ps).take(it.index() as int))),
                b0 == old(bud).n(),
                b0 >= c_unit() * plains_load(crate::protect::plains_view(ps)),
                b0 - bud.n() <= c_unit() * plains_load(crate::protect::plains_view(ps).take(it.index() as int)),
                s1 == *old(self),
                forall|j: int| 0 <= j < it.seq().len() ==> plain_wf(#[trigger] it.seq()[j]@),
                s1.crypto_room(g),
                Connection::n9_from(s1, *self, rand_cids(rand@)),
        {
            let ghost i = it.index() as int;
            let ghost b = *self;
            let ghost pv = p@;
            proof {
                assert(it.seq()[it.index()] == p);
                assert(plain_wf(it.seq()[it.index()]@));
                assert(crate::protect::plains_view(ps)[i] == p@);
                lemma_plains_crypto_take(crate::protect::plains_view(ps), i);
                lemma_plains_crypto_take(crate::protect::plains_view(ps), i + 1);
                lemma_plains_load_take(crate::protect::plains_view(ps), i);
                lemma_plains_load_take(crate::protect::plains_view(ps), i + 1);
            }
            let ghost u0 = bud.n();
            proof {
                lemma_unit_room(b0, u0, plains_load(crate::protect::plains_view(ps).take(i)), plain_load(pv), plains_load(crate::protect::plains_view(ps)), plains_load(crate::protect::plains_view(ps).take(i + 1)));
                Connection::lemma_room_kept(s1, *self, plains_crypto(crate::protect::plains_view(ps).take(i)), frames_crypto(pv.frames), g);
            }
            let r = self.on_counted_one_b(path, datagram_len, known, first, p, now, rand, Tracked(bud), Ghost(cx), Ghost(i));
            proof {
                Connection::lemma_n9_trans(s1, b, *self, rand_cids(rand@));
                Connection::lemma_dgram_frame_trans(s1, b, *self);
                Connection::lemma_dgram_frame_keys(b, *self);
                let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(b, *self, e, cx, i);
                Connection::lemma_dupto_step(s1, b, *self, evs, e2, cx, i);
                evs = evs + e2;
                Connection::lemma_rx_trans(s1, b, *self);
                self.lemma_grew_trans(b, s1);
                Connection::lemma_crypto_kept_g_trans(s1, b, *self, plains_crypto(crate::protect::plains_view(ps).take(i)), frames_crypto(pv.frames));
                Connection::lemma_crypto_kept_g_mono(*self, s1, plains_crypto(crate::protect::plains_view(ps).take(i + 1)), g);
                lemma_unit_step_b(b0, u0, bud.n(), plains_load(crate::protect::plains_view(ps).take(i)), plain_load(pv), plains_load(crate::protect::plains_view(ps).take(i + 1)));
            }
            match r {
                Some(kn) => known = kn,
                None => {
                    proof { Connection::lemma_dupto_work(s1, *self, evs, cx, i + 1); }
                    return None;
                },
            }
        }
        proof {
            assert(crate::protect::plains_view(ps).take(ps.len() as int) =~= crate::protect::plains_view(ps));
        }
        Some(known)
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_counted_one_b(
        &mut self,
        path: PathId,
        datagram_len: usize,
        known: bool,
        first: &[u8],
        p: PlainPacket,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
    ) -> (r: Option<bool>)
        requires
            // QC6-LIFT (CONN-ACK): packet `i` of the datagram `cx`, handled at its time.
            0 <= i < cx.packets.len(),
            cx.packets[i] == p@,
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.mad == old(self).peer_mad_spec(),
            old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            plain_wf(p@),
            old(self).crypto_room(frames_crypto(p@.frames)),
            old(bud).n() >= c_unit() * plain_load(p@),
        ensures
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            final(self).crypto_kept_g(*old(self), frames_crypto(p@.frames)),
            r matches Some(kn) ==> final(self).phase_spec() is Open && kn == final(self).paths.has(path),
            Connection::paths_within(*old(self), *final(self), path),
            // The packet's (`on_packet`).
            old(bud).n() - final(bud).n() <= c_unit() * plain_load(p@),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plain_load(p@),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the packet's recovery events, after its path's admission.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(*old(self), *final(self), e, cx, i),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        let ghost g = frames_crypto(p@.frames);
        proof {
            self.lemma_grew_same(*self);
            Connection::lemma_rx_cut(*old(self), *self);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_still_struct(*self, *self, path);
            Connection::lemma_one_still(*self, *self, cx, i);
            Connection::lemma_add_nil(*self, cx);
        }
        let ghost mut e_add: Seq<RxRecEv> = Seq::empty();
        // §12.2: a packet with another DCID is ignored.
        if eq_bytes(p.dcid.as_slice(), first) && self.gate_packet(path, datagram_len, &p) {
            let mut known = known;
            if !known {
                // §9: at `MAX_PATHS` the datagram is dropped uncounted; §8.1: else the whole datagram is counted,
                // including packets the gate already dropped.
                let ok = self.admit_count(path, datagram_len as u64, Ghost(cx));
                if !ok {
                    proof {
                        Connection::lemma_rx_cut(*old(self), *self);
                        Connection::lemma_one_still(*old(self), *self, cx, i);
                    }
                    return None;
                }
                proof { e_add = seq![RxRecEv::AddPath(path)]; }
                known = true;
            }
            let ghost b2 = *self;
            //= https://www.rfc-editor.org/rfc/rfc9000#section-5.2
            //# An
            //# endpoint MUST generate a connection error if processing the contents
            //# of these packets prior to discovering an error, or fully revert any
            //# changes made during that processing.
            proof { Connection::lemma_dgram_frame_keys(*old(self), b2); }
            proof {
                Connection::lemma_crypto_kept_g_refl(*old(self), 0);
                Connection::lemma_room_kept(*old(self), b2, 0, g, g);
            }
            let r = self.on_packet_b(path, p, now, rand, Tracked(bud), Ghost(cx), Ghost(i));
            let ghost e1 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_packet_work(b2, *self, e, cx, i);
            proof {
                Connection::lemma_paths_within_ids(*old(self), b2, *self, path);
                Connection::lemma_one_cat(*old(self), b2, *self, e_add, e1, cx, i);
                Connection::lemma_dgram_frame_trans(*old(self), b2, *self);
                self.lemma_grew_trans(b2, *old(self));
                Connection::lemma_crypto_kept_g_trans(*old(self), b2, *self, 0, g);
                Connection::lemma_rx_cut(*old(self), b2);
                Connection::lemma_rx_trans(*old(self), b2, *self);
            }
            if let Err(c) = r {
                let ghost b3 = *self;
                self.close_internal(c);
                proof {
                    assert(Connection::dgram_frame(b3, *self)) by { reveal(Connection::dgram_frame); }
                    Connection::lemma_paths_within_ids(*old(self), b3, *self, path);
                    Connection::lemma_dgram_frame_trans(*old(self), b3, *self);
                    Connection::lemma_rx_cut(b3, *self);
                    Connection::lemma_rx_trans(*old(self), b3, *self);
                    self.lemma_grew_same(b3);
                    self.lemma_grew_trans(b3, *old(self));
                    Connection::lemma_crypto_kept_g_trans(*old(self), b3, *self, g, 0);
                    Connection::lemma_dgram_frame_keys(*old(self), b3);
                    Connection::lemma_still_struct(b3, *self, path);
                    Connection::lemma_one_after(*old(self), b3, *self, e_add + e1, cx, i);
                }
                return None;
            }
            // CONNECTION_CLOSE, or a closed connection.
            if !matches!(self.lc.phase(), Phase::Open) {
                return None;
            }
            return Some(known);
        }
        Some(known)
    }

    #[verifier::spinoff_prover]
    pub(super) fn validate_hs_path_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_disc(),
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).peer_used_kept(*old(self)),
            final(self).crypto_kept(*old(self)),
            old(bud).n() - final(bud).n() <= c_disc(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the received histories kept (CACK-R1); only the handshake path's state moves; the
            // Initial space's discard on `rs`.
            forall|j: PacketKind| #[trigger] final(self).recv(j).received_pns() == old(self).recv(j).received_pns(),
            forall|q: PathId| q != old(self).hs_path ==> #[trigger] final(self).paths.state_spec(q) == old(self).paths.state_spec(q),
            !final(self).live(PacketKind::Initial),
            old(self).live(PacketKind::Initial) && old(self).rs is Some ==> crate::api::recovery::rec_step_discard(
                old(self).rs_view()->0, final(self).rs_view()->0, PacketKind::Initial, old(self).rs->0.store(PacketKind::Initial).ents().len()),
            !old(self).live(PacketKind::Initial) ==> final(self).rs == old(self).rs,
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        self.paths.set_validated(self.hs_path);
        proof {
            self.lemma_path_event(s0, s0.hs_path, AmpEv::Validated);
        }
        let ghost s1 = *self;
        self.discard_b(PacketKind::Initial, Tracked(bud));
        proof {
            reveal(Connection::moved_discard);
            reveal(Connection::dgram_frame);
            assert(s1.rs == s0.rs && s1.live_i == s0.live_i && s1.recv_i == s0.recv_i && s1.now == s0.now);
        }
    }

    pub(super) fn on_packet_b(
        &mut self,
        path: PathId,
        p: PlainPacket,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
    ) -> (r: Result<(), u64>)
        requires
            // QC6-LIFT (CONN-ACK): packet `i` of the datagram `cx`, handled at its time.
            0 <= i < cx.packets.len(),
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.mad == old(self).peer_mad_spec(),
            cx.packets[i] == p@,
            old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            plain_wf(p@),
            !old(self).recv(p.kind).is_duplicate_spec(p.pn),
            p.kind is OneRtt ==> old(self).complete,
            old(self).live(p.kind),
            old(self).crypto_room(frames_crypto(p@.frames)),
            old(bud).n() >= c_unit() * plain_load(p@),
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths.has(path),
            r matches Err(c) ==> c <= VARINT_MAX,
            r is Err ==> final(self).recv(p.kind).seen() == old(self).recv(p.kind).seen(),
            r is Ok && final(self).phase_spec() is Open ==> final(self).paths.path(path).peer_used
                == Some(p.dcid@),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).crypto_kept_g(*old(self), frames_crypto(p@.frames)),
            old(bud).n() - final(bud).n() <= c_unit() * plain_load(p@),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plain_load(p@),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the packet's recovery events.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_packet_work(*old(self), *final(self), e, cx, i),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        let ghost g = frames_crypto(p@.frames);
        let ghost b0 = bud.n();
        proof {
            lemma_packet_cost(c_unit() * frames_load(p@.frames), c_disc(), frames_load(p@.frames), plain_load(p@));
        }
        let k = p.kind;
        let pn = p.pn;
        let dcid = p.dcid;
        let frames = p.frames;
        let eliciting = is_ack_eliciting(frames.as_slice());
        let non_probing = has_non_probing(frames.as_slice());
        let f = self.on_frames_b(k, path, dcid.as_slice(), frames, now, rand, Tracked(bud), Ghost(cx), Ghost(i));
        let ghost s1 = *self;
        let ghost e1 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(*old(self), s1, e, cx, i, f is Ok);
        proof {
            Connection::lemma_packet_frames(*old(self), s1, e1, cx, i, f is Ok);
            Connection::lemma_dgram_frame_keys(*old(self), s1);
        }
        if f.is_err() {
            return f;
        }
        if !matches!(self.lc.phase(), Phase::Open) {
            return Ok(());
        }
        self.after_frames_b(k, path, pn, dcid.as_slice(), eliciting, non_probing, now, rand, Tracked(bud), Ghost(cx), Ghost(i));
        proof {
            let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(s1, *self, e, cx, i);
            Connection::lemma_packet_cat(*old(self), s1, *self, e1, e2, cx, i);
            Connection::lemma_rx_cut(s1, *self);
            Connection::lemma_rx_trans(*old(self), s1, *self);
            Connection::lemma_crypto_kept_g_trans(*old(self), s1, *self, g, 0);
            Connection::lemma_dgram_frame_trans(*old(self), s1, *self);
        }
        Ok(())
    }

    pub(super) fn after_frames_b(
        &mut self,
        k: PacketKind,
        path: PathId,
        pn: u64,
        dcid: &[u8],
        eliciting: bool,
        non_probing: bool,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
    )
        requires
            // QC6-LIFT (CONN-ACK): packet `i` of the datagram `cx`.
            old(self).budgeted(),
            0 <= i < cx.packets.len(),
            cx.path == path,
            cx.packets[i].kind == k,
            cx.packets[i].pn == pn,
            old(self).wf(),
            old(self).settled(),
            old(self).paths.has(path),
            !old(self).recv(k).is_duplicate_spec(pn),
            pn <= PN_MAX,
            dcid@.len() <= MAX_CID_LEN,
            old(bud).n() >= c_disc(),
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths.has(path),
            final(self).paths.path(path).peer_used == Some(dcid@),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).crypto_kept(*old(self)),
            old(bud).n() - final(bud).n() <= c_disc(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the record's events (the Initial discard).
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(*old(self), *final(self), e, cx, i),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        proof { reveal(parts::wf_parts); }
        self.record_packet(k, pn, eliciting, now);
        let ghost s1 = *self;
        proof {
            Connection::lemma_after_record(*old(self), s1, cx, i);
            s1.lemma_grew_same(*old(self));
        }
        self.note_peer_used(path, dcid);
        let ghost s2 = *self;
        proof {
            s2.lemma_grew_trans(s1, *old(self));
            Connection::lemma_crypto_kept_g_trans(*old(self), s1, s2, 0, 0);
            Connection::lemma_fixed_frame(s1, s2);
            Connection::lemma_dgram_frame_trans(*old(self), s1, s2);
            Connection::lemma_still_quiet(s1, s2, path, 0);
            Connection::lemma_after_still(*old(self), s1, s2, Seq::<RxRecEv>::empty(), cx, i);
        }
        match k {
            PacketKind::Handshake => {
                if !matches!(self.paths.state(self.hs_path), PathState::Validated) {
                    self.validate_hs_path_b(Tracked(bud));
                    proof {
                        Connection::lemma_after_discard(*old(self), s2, *self, cx, i);
                        Connection::lemma_dgram_frame_trans(*old(self), s2, *self);
                        self.lemma_grew_trans(s2, *old(self));
                        Connection::lemma_crypto_kept_g_trans(*old(self), s2, *self, 0, 0);
                    }
                }
            },
            PacketKind::OneRtt => {
                self.after_one_rtt(path, non_probing, pn, now, rand);
                proof {
                    Connection::lemma_fixed_frame(s2, *self);
                    Connection::lemma_dgram_frame_trans(*old(self), s2, *self);
                    Connection::lemma_still_quiet(s2, *self, path, 0);
                    Connection::lemma_after_still(*old(self), s2, *self, Seq::<RxRecEv>::empty(), cx, i);
                    self.lemma_grew_trans(s2, *old(self));
                    Connection::lemma_crypto_kept_g_trans(*old(self), s2, *self, 0, 0);
                }
            },
            PacketKind::Initial => {},
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_frames_b(
        &mut self,
        k: PacketKind,
        path: PathId,
        dcid: &[u8],
        frames: Vec<Frame>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
    ) -> (r: Result<(), u64>)
        requires
            // QC6-LIFT (CONN-ACK): packet `i` of the datagram `cx`, handled at its time.
            0 <= i < cx.packets.len(),
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.mad == old(self).peer_mad_spec(),
            cx.packets[i].frames == frames_view(frames@),
            cx.packets[i].kind == k,
            old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            old(self).crypto_room(frames_crypto(frames_view(frames@))),
            frames_received(frames_view(frames@), k),
            dcid@.len() <= MAX_CID_LEN,
            k is OneRtt ==> old(self).complete,
            old(self).live(k),
            old(bud).n() >= c_unit() * frames_load(frames_view(frames@)),
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).frames_kept_g(*old(self), frames_crypto(frames_view(frames@))),
            r matches Err(c) ==> c <= VARINT_MAX,
            old(bud).n() - final(bud).n() <= c_unit() * frames_load(frames_view(frames@)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= frames_load(frames_view(frames@)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frames' recovery events; all of them when every frame ran.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(*old(self), *final(self), e, cx, i, r is Ok),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        let ghost fs = frames@;
        let ghost b0 = bud.n();
        proof {
            assert(frames_view(fs).take(0) =~= Seq::<SpecFrame>::empty());
            Connection::lemma_rx_cut(*old(self), *self);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_upto_nil(*self, cx, i);
        }
        let ghost mut evs: Seq<RxRecEv> = Seq::empty();
        for f in it: frames
            invariant
                Connection::rx_frames_upto(*old(self), *self, evs, cx, i, it.index() as int),
                self.peer_tp == old(self).peer_tp,
                self.hs_path == old(self).hs_path,
                0 <= i < cx.packets.len(),
                cx.packets[i].frames == frames_view(fs),
                cx.packets[i].kind == k,
                cx.path == path,
                cx.now == now,
                now == old(self).now,
                cx.mad == old(self).peer_mad_spec(),
                Connection::dgram_frame(*old(self), *self),
                self.now == old(self).now,
                Connection::streams_rx(*old(self), *self),
                Connection::ev_load(*old(self), *self) <= frames_load(frames_view(fs).take(it.index() as int)),
                self.budgeted() == old(self).budgeted(),
                Connection::rs_kept(*old(self), *self),
                self.budgeted(),
                self.amp_grew(*old(self)),
                self.wf(),
                self.settled(),
                self.frames_kept_g(*old(self), frames_crypto(frames_view(fs).take(it.index() as int))),
                old(self).crypto_room(frames_crypto(frames_view(fs))),
                b0 == old(bud).n(),
                b0 >= c_unit() * frames_load(frames_view(fs)),
                b0 - bud.n() <= c_unit() * frames_load(frames_view(fs).take(it.index() as int)),
                self.phase_spec() is Open,
                self.paths.has(path),
                it.seq() == fs,
                frames_received(frames_view(fs), k),
                dcid@.len() <= MAX_CID_LEN,
                k is OneRtt ==> self.complete,
                self.live(k),
                Connection::n9_from(*old(self), *self, rand_cids(rand@)),
        {
            let ghost x = it.index() as int;
            let ghost s0 = *self;
            proof {
                assert(fs[x] == f);
                assert(frames_view(fs)[x] == f@);
                lemma_frames_crypto_take(frames_view(fs), x);
                lemma_frames_crypto_take(frames_view(fs), x + 1);
                lemma_frames_load_take(frames_view(fs), x);
                lemma_frames_load_take(frames_view(fs), x + 1);
            }
            let ghost u0 = bud.n();
            proof {
                lemma_unit_room(b0, u0, frames_load(frames_view(fs).take(x)), frame_load(f@), frames_load(frames_view(fs)), frames_load(frames_view(fs).take(x + 1)));
                Connection::lemma_room_kept(*old(self), *self, frames_crypto(frames_view(fs).take(x)), frame_crypto(f@), frames_crypto(frames_view(fs)));
            }
            let r = self.on_frame_b(k, path, dcid, &f, now, rand, Tracked(bud), Ghost(cx), Ghost(i), Ghost(x));
            proof {
                Connection::lemma_n9_trans(*old(self), s0, *self, rand_cids(rand@));
                Connection::lemma_dgram_frame_trans(*old(self), s0, *self);
                Connection::lemma_dgram_frame_keys(s0, *self);
                let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(s0, *self, e, cx, i, x, r is Ok);
                Connection::lemma_upto_step(*old(self), s0, *self, evs, e2, cx, i, x, r is Ok);
                evs = evs + e2;
                Connection::lemma_rx_trans(*old(self), s0, *self);
                Connection::lemma_frames_kept_g_trans(*old(self), s0, *self, frames_crypto(frames_view(fs).take(x)), frame_crypto(f@));
                Connection::lemma_frames_kept_g_mono(*self, *old(self), frames_crypto(frames_view(fs).take(x + 1)), frames_crypto(frames_view(fs)));
                lemma_unit_step_b(b0, u0, bud.n(), frames_load(frames_view(fs).take(x)), frame_load(f@), frames_load(frames_view(fs).take(x + 1)));
            }
            if r.is_err() {
                proof { Connection::lemma_frames_false(*old(self), *self, evs, cx, i, r is Ok); }
                return r;
            }
            if !matches!(self.lc.phase(), Phase::Open) {
                let rr: Result<(), u64> = Ok(());
                proof { Connection::lemma_frames_false(*old(self), *self, evs, cx, i, rr is Ok); }
                return rr;
            }
        }
        let rr: Result<(), u64> = Ok(());
        proof {
            assert(frames_view(fs).take(fs.len() as int) =~= frames_view(fs));
            Connection::lemma_upto_fin(*old(self), *self, evs, cx, i, rr is Ok);
        }
        rr
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_frame_b(
        &mut self,
        k: PacketKind,
        path: PathId,
        dcid: &[u8],
        f: &Frame,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        Ghost(j): Ghost<int>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).crypto_room(frame_crypto(f@)),
            old(self).budgeted(),
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            // QC6-LIFT (CONN-ACK): `f` is frame `j` of packet `i` of the datagram `cx`, handled at its time.
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] == f@,
            cx.packets[i].kind == k,
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.mad == old(self).peer_mad_spec(),
            frame_wf(f@),
            frame_permitted(spec_frame_type(f@), k),
            !(f@ is HandshakeDone),
            dcid@.len() <= MAX_CID_LEN,
            k is OneRtt ==> old(self).complete,
            old(self).live(k),
            old(bud).n() >= c_unit() * frame_load(f@),
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept_g(*old(self), frame_crypto(f@)),
            r matches Err(c) ==> c <= VARINT_MAX,
            old(bud).n() - final(bud).n() <= c_unit() * frame_load(f@),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            // H34F-R14: the events appended weigh at most the frame's load.
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
            // QC6CUT6-R7, RFC 9000 §9.4: a PATH_RESPONSE that validates a path resets that path's slot on `rs`.
            f@ is PathResponse ==> forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api::recovery::rec_step_validated(old(self).rs_view()->0, final(self).rs_view()->0, q),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frame's recovery event.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *final(self), e, cx, i, j, r is Ok),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        let ghost mut evs: Seq<RxRecEv> = Seq::empty();
        // The stream family reaches only 1-RTT, so `wf`'s `complete` clause gives `streams`.
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            if is_stream_layer_frame(f@) {
                if let SpecFrame::Stream { offset, fin, .. } = f@ {
                    lemma_stream_type_bits(if offset > 0 { 4 } else { 0 }, if fin { 1 } else { 0 });
                }
                assert(k is OneRtt);
            }
            lemma_frame_unit(f@);
            self.lemma_n_live();
            Connection::lemma_dgram_frame_refl(*self);
        }
        let r = match f {
            Frame::Padding | Frame::Ping => {
                proof {
                    Connection::lemma_still_struct(*old(self), *self, path);
                    Connection::lemma_frame_still(*old(self), *self, cx, i, j, true);
                }
                Ok(())
            },
            // `frames_received` excludes it.
            Frame::HandshakeDone => {
                proof {
                    assert(false);
                }
                Ok(())
            },
            // QC6-CUT5: the ACK runs on `rs` (RFC 9002 A.7; lazy reporting drained by `backlog_step`, ruling L-QC-1).
            // QC6CUT6-R7: a PATH_RESPONSE's §9.4 reset of the validated path's slot on `rs`.
            Frame::Ack(_) | Frame::PathResponse(_) => {
                let r = self.on_frame_rec_b(k, path, f, now, rand, Tracked(bud), Ghost(cx), Ghost(i), Ghost(j));
                proof { evs = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *self, e, cx, i, j, r is Ok); }
                r
            },
            Frame::Crypto { offset, data } => {
                proof { Connection::lemma_room_level(*self, k, data@.len()); }
                let r = self.on_crypto_frame_b(k, *offset, data.as_slice(), now, Tracked(bud));
                proof { Connection::lemma_frame_quiet(*old(self), *self, cx, i, j, r is Ok, frame_crypto(f@)); }
                r
            },
            Frame::ConnectionClose { .. } => {
                let pto = self.pto();
                self.lc.enter_draining(now, pto);
                let ghost cs = *self;
                self.bury_streams();
                proof {
                    Connection::lemma_streams_conn(cs, *self);
                    reveal(Connection::dgram_frame);
                    Connection::lemma_still_struct(*old(self), *self, path);
                    Connection::lemma_frame_still(*old(self), *self, cx, i, j, true);
                }
                Ok(())
            },
            Frame::ResetStream { .. }
            | Frame::StopSending { .. }
            | Frame::Stream { .. }
            | Frame::MaxData(_)
            | Frame::MaxStreamData { .. }
            | Frame::MaxStreams { .. }
            | Frame::DataBlocked(_)
            | Frame::StreamDataBlocked { .. }
            | Frame::StreamsBlocked { .. } => {
                let r = self.on_stream_frame_b(f, now, Tracked(bud));
                proof { Connection::lemma_frame_quiet(*old(self), *self, cx, i, j, r is Ok, frame_crypto(f@)); }
                r
            },
            Frame::NewConnectionId { .. } | Frame::RetireConnectionId(_) => {
                let r = self.on_cid_frame(dcid, f, rand);
                proof { Connection::lemma_frame_quiet(*old(self), *self, cx, i, j, r is Ok, frame_crypto(f@)); }
                r
            },
            Frame::PathChallenge(_) => {
                let r = self.on_path_frame(path, f, now, rand);
                proof { Connection::lemma_frame_quiet(*old(self), *self, cx, i, j, r is Ok, frame_crypto(f@)); }
                r
            },
        };
        proof {
            // Only ACK and the stream-layer frames touch the streams or the events; every other arm cuts at most.
            if !(f@ is Ack) && !(f@ is PathResponse) && !is_stream_layer_frame(f@) {
                Connection::lemma_rx_cut(*old(self), *self);
            }
            assert(Connection::rx_frame_work(*old(self), *self, evs, cx, i, j, r is Ok));
        }
        r
    }

    /// `on_frame_b`'s recovery frames, ACK and PATH_RESPONSE (split from it for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn on_frame_rec_b(
        &mut self,
        k: PacketKind,
        path: PathId,
        f: &Frame,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        Ghost(j): Ghost<int>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).budgeted(),
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            // QC6-LIFT (CONN-ACK): `f` is frame `j` of packet `i` of the datagram `cx`, handled at its time.
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] == f@,
            cx.packets[i].kind == k,
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.mad == old(self).peer_mad_spec(),
            f@ is Ack || f@ is PathResponse,
            frame_wf(f@),
            frame_permitted(spec_frame_type(f@), k),
            !(f@ is HandshakeDone),
            k is OneRtt ==> old(self).complete,
            old(self).live(k),
            old(bud).n() >= c_unit() * frame_load(f@),
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept_g(*old(self), frame_crypto(f@)),
            r matches Err(c) ==> c <= VARINT_MAX,
            old(bud).n() - final(bud).n() <= c_unit() * frame_load(f@),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            // H34F-R14: the events appended weigh at most the frame's load.
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
            // QC6CUT6-R7, RFC 9000 §9.4: a PATH_RESPONSE that validates a path resets that path's slot on `rs`.
            f@ is PathResponse ==> forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api::recovery::rec_step_validated(old(self).rs_view()->0, final(self).rs_view()->0, q),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frame's recovery event.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *final(self), e, cx, i, j, r is Ok),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        let ghost mut evs: Seq<RxRecEv> = Seq::empty();
        proof {
            lemma_frame_unit(f@);
            Connection::lemma_dgram_frame_refl(*self);
        }
        let r = match f {
            // QC6-CUT5: the ACK runs on `rs` (RFC 9002 A.7; lazy reporting drained by `backlog_step`, ruling L-QC-1).
            Frame::Ack(a) => {
                proof {
                    super::rec_ack::lemma_rs_ack_room();
                }
                let r = self.on_ack_frame_rs(k, a, now, Tracked(bud));
                proof {
                    reveal(Connection::dgram_frame);
                    Connection::lemma_base_struct(*old(self), *self, path);
                    if r is Ok {
                        Connection::lemma_frame_ack(*old(self), *self, cx, i, j, r is Ok, a@);
                        evs = seq![RxRecEv::Ack(i as nat, j as nat)];
                    } else {
                        Connection::lemma_still_struct(*old(self), *self, path);
                        Connection::lemma_frame_still(*old(self), *self, cx, i, j, r is Ok);
                    }
                }
                r
            },
            // QC6CUT6-R7: §9.4's reset of the validated path's slot on `rs`.
            Frame::PathResponse(d) => {
                proof {
                    crate::api::cost::lemma_rec_cost_values();
                }
                self.on_path_response_rec_b(*d, now, rand, Tracked(bud));
                proof {
                    Connection::lemma_fixed_frame(*old(self), *self);
                    Connection::lemma_base_frames(*old(self), *self, path, 0);
                    if exists|q: PathId| #[trigger] Connection::newly_validated(*old(self), *self, q) {
                        let q = choose|q: PathId| #[trigger] Connection::newly_validated(*old(self), *self, q);
                        Connection::lemma_frame_validated(*old(self), *self, q, cx, i, j, true);
                        evs = seq![RxRecEv::Validated(q, i as nat, j as nat)];
                    } else {
                        Connection::lemma_no_validated(*old(self), *self);
                        Connection::lemma_still_parts(*old(self), *self, path);
                        Connection::lemma_frame_still(*old(self), *self, cx, i, j, true);
                    }
                }
                Ok(())
            },
            _ => {
                proof {
                    assert(false);
                }
                Ok(())
            },
        };
        proof {
            if f@ is Ack {
                lemma_ev_load_none(self.events@);
            } else {
                Connection::lemma_rx_cut(*old(self), *self);
            }
            assert(Connection::rx_frame_work(*old(self), *self, evs, cx, i, j, r is Ok));
        }
        r
    }
}

} // verus!
