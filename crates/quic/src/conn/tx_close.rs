//! Transmit: CONNECTION_CLOSE packets and the closing datagram.

use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{close_one, frame_push, lemma_sized, m_closing, measure, packet_list, sized, spaces_list};

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

impl Connection {
    /// The packet number length the next packet of space `k` takes; None if the space cannot number one.
    pub(super) fn next_pn_len(&self, k: PacketKind) -> (r: Option<u8>)
        requires
            self.wf(),
        ensures
            r matches Some(n) ==> self.sent(k).next_pn_spec() < pn_end(k) && min_pn_len(
                self.sent(k).next_pn_spec(),
                self.sent(k).largest_acked_spec(),
                n as nat,
            ),
            r is None ==> self.no_pn(k),
            r is None ==> self.pn_spent(k),
    {
        proof { reveal(parts::wf_parts); reveal(Connection::no_pn); }
        if self.sent_next_pn(k) >= pn_end_of(k) {
            return None;
        }
        pn_encode_len(self.sent_next_pn(k), self.sent_largest_acked(k))
    }

    /// The close's packet for space `k`; its packet number is not taken yet.
    pub(super) fn close_packet(&self, k: PacketKind, pn_len: u8, app: bool, code: u64, reason: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (p: OutPacket)
        requires
            self.wf(),
            code <= VARINT_MAX,
            reason@.len() <= 64,
            self.close_spec() == Some((app, code, reason@)),
            min_pn_len(self.sent(k).next_pn_spec(), self.sent(k).largest_acked_spec(), pn_len as nat),
        ensures
            final(bud).asked() <= old(bud).asked() + close_one(),
            final(bud).n() == old(bud).n(),
            self.close_built(p@, k),
    {
        proof { Budget::ask(bud, 64); }
        let f = close_frame(app, code, reason, k);
        let ghost g = f@;
        proof {
            lemma_close_len(g);
            assert(g == close_frame_spec(app, code, reason@, k)) by {
                if app && !(k is OneRtt) {
                    assert(g->ConnectionClose_reason =~= Seq::<u8>::empty());
                }
            }
        }
        let mut fs: Vec<Frame> = Vec::new();
        proof { Budget::ask(bud, frame_push()); }
        fs.push(f);
        proof {
            assert(frames_view(fs@) =~= seq![g]);
            assert(seq![g] =~= Seq::<SpecFrame>::empty().push(g));
            lemma_frames_bytes_push(Seq::<SpecFrame>::empty(), g);
            assert(frames_view(fs@)[0] == g);
            assert(CLOSE_FRAME_MAX <= MAX_DATAGRAM);
        }
        proof {
            self.lemma_header_bytes(k);
        }
        self.make_packet(k, fs, pn_len, Ghost(1int), Ghost(CLOSE_FRAME_MAX as nat), Tracked(bud))
    }

    /// `p` is `self`'s close for space `k`: one CONNECTION_CLOSE carrying the recorded close at `k`'s level
    /// (`close_frame_spec`, RFC 9000 §10.2.3), under the next packet number.
    pub(super) open(super) spec fn close_built(&self, p: SpecOutPacket, k: PacketKind) -> bool {
        &&& p.kind == k
        &&& p.pn == self.sent(k).next_pn_spec()
        &&& p.dcid == self.space_dcid(k)
        &&& k is OneRtt ==> p.spin == spin_for(self.spin, p.dcid)
        &&& packet_drawn(self.issued_g@, p)
        &&& k is OneRtt || p.scid == self.issued_g@[0]
        &&& out_packet_wf(p, self.sent(k).largest_acked_spec())
        &&& out_packet_len(p) <= CLOSE_PACKET_MAX
        &&& p.frames.len() == 1
        &&& p.padding == 0
        &&& self.close_spec() matches Some(c) && p.frames[0] == close_frame_spec(c.0, c.1, c.2, k)
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
    //# After the handshake is confirmed (see
    //# Section 4.1.2 of [QUIC-TLS]), an endpoint MUST send any
    //# CONNECTION_CLOSE frames in a 1-RTT packet.
    /// Rule 6's second fact (`p9c::close_carries`, on the connection): a datagram polled from `o`, closing, carries the
    /// close `o` recorded, and nothing else, at the live key levels, one of them the highest.
    /// And a datagram goes, of an open connection or a closing one, only if every space in use can number a packet more.
    pub open(super) spec fn close_tx(o: Connection, r: Option<OutDatagram>) -> bool {
        r matches Some(d) ==> o.nums_left() && (o.phase_spec() is Closing ==> (o.close_spec() matches Some(c) && close_carries_at(
            o.live(PacketKind::Initial),
            o.hs_keyed(),
            o.live(PacketKind::OneRtt),
            c,
            d@,
        )))
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
    //# If the packet number for sending
    //# reaches 2^62-1, the sender MUST close the connection without sending
    //# a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
    //# a Stateless Reset (Section 10.3) in response to further packets that
    //# it receives.
    /// Every space in use, and the 1-RTT one whether it is or not, can number a packet more.
    pub open(super) spec fn nums_left(&self) -> bool {
        forall|k: PacketKind| #[trigger] self.no_pn(k) ==> !self.live(k) && !(k is OneRtt)
    }

    /// A closing connection that can number no packet in some space sends nothing, and cannot after (RFC 9000 §12.3, §10.2).
    pub open(super) spec fn dry_quiet(o: Connection, c: Connection, r: Option<OutDatagram>) -> bool {
        o.phase_spec() is Closing && o.pn_out() ==> r is None && !(c.phase_spec() is Open) && (c.phase_spec() is Closing ==> c.pn_out())
    }

    /// With a number left in every space, none is out of them.
    pub(super) proof fn lemma_numbers_in(&self)
        requires
            self.nums_left(),
        ensures
            !self.pn_out(),
    {
        reveal(Connection::pn_out);
        reveal(Connection::no_pn);
        if self.pn_out() {
            let k = choose|k: PacketKind| #[trigger] self.tx_live(k) && self.pn_spent(k);
            assert(self.no_pn(k));
        }
    }

    /// The clock moving and nothing polled leaves a connection as out of numbers as it was.
    pub(super) proof fn lemma_pn_out_clock(o: Connection, c: Connection)
        requires
            c == (Connection { now: c.now, polled: c.polled, ..o }),
        ensures
            c.pn_out() == o.pn_out(),
    {
        Connection::lemma_pn_out_same(o, c);
    }

    /// Spaces as in use and as numbered are as out of numbers.
    pub(super) proof fn lemma_pn_out_same(o: Connection, c: Connection)
        requires
            forall|k: PacketKind| #![trigger c.tx_live(k)] #![trigger o.tx_live(k)] c.tx_live(k) == o.tx_live(k) && c.sent(k) == o.sent(k),
        ensures
            c.pn_out() == o.pn_out(),
    {
        reveal(Connection::pn_out);
        if o.pn_out() {
            let k = choose|k: PacketKind| #[trigger] o.tx_live(k) && o.pn_spent(k);
            assert(c.tx_live(k) && c.pn_spent(k));
        }
        if c.pn_out() {
            let k = choose|k: PacketKind| #[trigger] c.tx_live(k) && c.pn_spent(k);
            assert(o.tx_live(k) && o.pn_spent(k));
        }
    }

    /// What `close_tx` reads of `close_built`.
    proof fn lemma_built_frame(&self, p: SpecOutPacket, k: PacketKind)
        requires
            self.close_built(p, k),
        ensures
            p.kind == k,
            self.close_spec() matches Some(c) && p.frames =~= seq![close_frame_spec(c.0, c.1, c.2, k)],
    {
    }

    /// Packets of one close frame each, one per space of `close_spaces`, are `close_carries_at`.
    proof fn lemma_close_carries(li: bool, lh: bool, l1: bool, c: (bool, u64, Seq<u8>), d: SpecOutDatagram, ks: Seq<PacketKind>)
        requires
            ks.len() > 0,
            ks == (if l1 { seq![PacketKind::OneRtt] } else { spec_close_spaces(li, lh, false) }),
            d.packets.len() == ks.len(),
            forall|i: int| 0 <= i < ks.len() ==> (#[trigger] d.packets[i]).kind == ks[i] && d.packets[i].frames
                == seq![close_frame_spec(c.0, c.1, c.2, ks[i])],
        ensures
            close_carries_at(li, lh, l1, c, d),
    {
        let w: int = if !l1 && li && lh { 1 } else { 0 };
        assert(d.packets[w].kind == top_live(li, lh, l1));
        if li && !l1 {
            assert(d.packets[0].kind is Initial);
        }
    }

    /// The datagram of `close_packets` for `close_spaces`' spaces is `close_tx`.
    proof fn lemma_close_tx(&self, d: OutDatagram, spaces: Seq<PacketKind>)
        requires
            d@.packets.len() == spaces.len(),
            spaces.len() > 0,
            self.complete ==> spaces == seq![PacketKind::OneRtt],
            !self.complete ==> spaces == spec_close_spaces(self.live_i, self.hs_keyed(), false),
            forall|i: int| 0 <= i < d@.packets.len() ==> self.close_built(#[trigger] d@.packets[i], spaces[i]),
            self.nums_left(),
        ensures
            Connection::close_tx(*self, Some(d)),
    {
        hide(close_carries_at);
        let c = self.close_spec()->0;
        self.lemma_built_frame(d@.packets[0], spaces[0]);
        assert forall|i: int| 0 <= i < spaces.len() implies (#[trigger] d@.packets[i]).kind == spaces[i]
            && d@.packets[i].frames == seq![close_frame_spec(c.0, c.1, c.2, spaces[i])] by {
            self.lemma_built_frame(d@.packets[i], spaces[i]);
        }
        Connection::lemma_close_carries(self.live_i, self.hs_keyed(), self.complete, c, d@, spaces);
    }

    /// `close_tx` from `m`, which freed recovery room on `o`, on `o`'s view.
    pub(super) proof fn lemma_close_tx_view(o: Connection, m: Connection, r: Option<OutDatagram>)
        requires
            Connection::freed_frame(o, m),
            super::rec_room::rs_freed(o.rs, m.rs),
            Connection::close_tx(m, r),
        ensures
            close_tx_ok(o.view_spec(), match r { Some(d) => Some(d@), None => None }),
    {
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_close_spec();
        super::bridge::lemma_bridge_closes();
        super::bridge::lemma_bridge_live();
        super::bridge::lemma_bridge_hs_keyed();
        super::bridge::lemma_bridge_no_pn();
        assert(m.hs_keyed() == o.hs_keyed()) by { reveal(Connection::hs_keyed); }
        if r is Some {
            assert forall|k: PacketKind| #[trigger] o.no_pn(k) implies !o.live(k) && !(k is OneRtt) by {
                reveal(Connection::no_pn);
                assert(m.no_pn(k));
            }
        }
    }

    /// `close_tx` from `c`, `o` with a later clock and nothing polled.
    pub(super) proof fn lemma_close_tx_from(o: Connection, c: Connection, r: Option<OutDatagram>)
        requires
            c == (Connection { now: c.now, polled: c.polled, ..o }),
            Connection::close_tx(c, r),
        ensures
            Connection::close_tx(o, r),
    {
        assert(c.hs_keyed() == o.hs_keyed()) by { reveal(Connection::hs_keyed); }
        assert forall|k: PacketKind| #[trigger] o.no_pn(k) == c.no_pn(k) by { reveal(Connection::no_pn); }
    }

    /// `spaces` are distinct live spaces with keys, at most 2 (`close_spaces`).
    pub(super) open(super) spec fn spaces_ok(&self, spaces: Seq<PacketKind>) -> bool {
        &&& spaces.len() <= 2
        &&& forall|i: int| 0 <= i < spaces.len() ==> self.live(#[trigger] spaces[i]) && self.tx_keyed(spaces[i])
        &&& forall|i: int, j: int| 0 <= i < j < spaces.len() ==> #[trigger] spaces[i] != #[trigger] spaces[j]
        // §12.2: a short header can only be the last.
        &&& forall|i: int| 0 <= i < spaces.len() - 1 ==> !(#[trigger] spaces[i] is OneRtt)
    }

    pub(super) proof fn lemma_spaces_ok(&self, spaces: Seq<PacketKind>)
        requires
            self.wf(),
            self.complete ==> spaces == seq![PacketKind::OneRtt],
            !self.complete ==> spaces == spec_close_spaces(self.live_i, self.hs_keyed(), false),
        ensures
            self.spaces_ok(spaces),
    {
        reveal(Connection::tx_keyed);
        reveal(Connection::hs_keyed);
        if !self.complete {
            let i0 = if self.live_i {
                seq![PacketKind::Initial]
            } else {
                Seq::empty()
            };
            let h0 = if self.hs_keyed() {
                seq![PacketKind::Handshake]
            } else {
                Seq::empty()
            };
            assert(spaces =~= i0 + h0);
            assert forall|i: int| 0 <= i < spaces.len() implies self.live(#[trigger] spaces[i]) && self.tx_keyed(spaces[i]) by {
                if self.live_i && i == 0 {
                    assert(spaces[i] == PacketKind::Initial);
                } else {
                    assert(spaces[i] == PacketKind::Handshake);
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < spaces.len() implies #[trigger] spaces[i]
                != #[trigger] spaces[j] by {
                assert(spaces[i] == PacketKind::Initial && spaces[j] == PacketKind::Handshake);
            }
        } else {
            assert(spaces[0] == PacketKind::OneRtt);
        }
    }

    /// The close's packets, one per space; None if a space cannot number one.
    #[verifier::spinoff_prover]
    pub(super) fn close_packets(&self, spaces: &Vec<PacketKind>, app: bool, code: u64, reason: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Vec<OutPacket>>)
        requires
            self.wf(),
            code <= VARINT_MAX,
            reason@.len() <= 64,
            self.close_spec() == Some((app, code, reason@)),
            spaces@.len() <= 2,
        ensures
            final(bud).asked() <= old(bud).asked() + packet_list() + 2 * close_one(),
            final(bud).n() == old(bud).n(),
            r is None ==> exists|i: int| 0 <= i < spaces@.len() && self.pn_spent(#[trigger] spaces@[i]),
            r matches Some(ps) ==> {
                &&& ps@.len() == spaces@.len()
                &&& forall|i: int| 0 <= i < ps@.len() ==> self.close_built(#[trigger] ps@[i]@, spaces@[i])
                &&& forall|i: int| 0 <= i < ps@.len() ==> self.sent(#[trigger] spaces@[i]).next_pn_spec() < pn_end(spaces@[i])
                &&& packets_len(packets_view(ps@)) <= CLOSE_PACKET_MAX * ps@.len()
            },
    {
        proof { Budget::ask(bud, packet_list()); }
        let mut ps: Vec<OutPacket> = Vec::new();
        let mut j: usize = 0;
        proof {
            assert(packets_view(ps@) =~= Seq::<SpecOutPacket>::empty());
        }
        while j < spaces.len()
            invariant
                bud.n() == old(bud).n(),
                bud.asked() <= old(bud).asked() + packet_list() + j * close_one(),
                self.wf(),
                code <= VARINT_MAX,
                reason@.len() <= 64,
                self.close_spec() == Some((app, code, reason@)),
                spaces@.len() <= 2,
                j <= spaces@.len(),
                ps@.len() == j,
                forall|i: int| 0 <= i < j ==> self.close_built(#[trigger] ps@[i]@, spaces@[i]),
                forall|i: int| 0 <= i < j ==> self.sent(#[trigger] spaces@[i]).next_pn_spec() < pn_end(spaces@[i]),
                packets_len(packets_view(ps@)) <= CLOSE_PACKET_MAX * j,
            decreases spaces@.len() - j,
        {
            let k = spaces[j];
            let n = match self.next_pn_len(k) {
                Some(n) => n,
                None => {
                    proof { assert(j * close_one() <= 2 * close_one()) by (nonlinear_arith) requires j <= 2; }
                    return None;
                },
            };
            let p = self.close_packet(k, n, app, code, reason, Tracked(bud));
            let ghost v = p@;
            let ghost s = packets_view(ps@);
            ps.push(p);
            proof {
                let s2 = packets_view(ps@);
                assert(s2 =~= s.push(v));
                assert(s2.drop_last() =~= s);
                assert(s2.last() == v);
            }
            proof { assert((j + 1) * close_one() == j * close_one() + close_one()) by (nonlinear_arith); }
            j += 1;
        }
        proof { assert(j * close_one() <= 2 * close_one()) by (nonlinear_arith) requires j <= 2; }
        Some(ps)
    }

    /// The numbers of `s`'s packets, built on `o` for the distinct spaces `spaces`, are taken.
    #[verifier::spinoff_prover]
    pub(super) fn commit_close_pns(&mut self, spaces: &Vec<PacketKind>, Ghost(s): Ghost<Seq<SpecOutPacket>>, Ghost(o): Ghost<Connection>)
        requires
            !old(self).closed_spec(),
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).tx_kept(o),
            !(o.phase_spec() is Open),
            old(self).spaces_ok(spaces@),
            s.len() == spaces@.len(),
            forall|i: int| 0 <= i < s.len() ==> old(self).close_built(#[trigger] s[i], spaces@[i]),
            forall|i: int| 0 <= i < s.len() ==> old(self).sent(#[trigger] spaces@[i]).next_pn_spec() < pn_end(spaces@[i]),
        ensures
            final(self).peer_cids == old(self).peer_cids,
            final(self).hs_done == old(self).hs_done,
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).built_ok(o, s),
            final(self).polled == old(self).polled,
            final(self).tx_fixed(*old(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // COORD-CT121: numbers taken, no record made.
            forall|k: PacketKind| #[trigger] final(self).rs.store(k).ents() == old(self).rs.store(k).ents(),
            crate::api_spec::ld_run::sents(final(self).rs.ld().steps) == crate::api_spec::ld_run::sents(old(self).rs.ld().steps),
    {
        proof { reveal(Connection::tx_frame); }
        let ghost c0 = *self;
        let mut j: usize = 0;
        proof {
            self.lemma_built_empty(o);
            assert(s.take(0) =~= Seq::<SpecOutPacket>::empty());
        }
        while j < spaces.len()
            invariant
                !c0.closed_spec(),
                !self.closed_spec(),
                self.peer_cids == c0.peer_cids,
                Connection::tx_frame(*old(self), *self),
                Connection::streams_cut(c0, *self),
                c0 == *old(self),
                o.wf(),
                c0.tx_kept(o),
                !(o.phase_spec() is Open),
                c0.spaces_ok(spaces@),
                s.len() == spaces@.len(),
                forall|i: int| 0 <= i < s.len() ==> c0.close_built(#[trigger] s[i], spaces@[i]),
                forall|i: int| 0 <= i < s.len() ==> c0.sent(#[trigger] spaces@[i]).next_pn_spec() < pn_end(spaces@[i]),
                self.wf(),
                self.settled(),
                j <= spaces@.len(),
                self.built_ok(o, s.take(j as int)),
                self.polled == c0.polled,
                self.hs_done == c0.hs_done,
                self.tx_fixed(c0),
                forall|i: int| j <= i < s.len() ==> self.sent(#[trigger] spaces@[i]).next_pn_spec() == c0.sent(spaces@[i]).next_pn_spec(),
                forall|k: PacketKind| #[trigger] self.rs.store(k).ents() == c0.rs.store(k).ents(),
                crate::api_spec::ld_run::sents(self.rs.ld().steps) == crate::api_spec::ld_run::sents(c0.rs.ld().steps),
            decreases spaces@.len() - j,
        {
            let k = spaces[j];
            let ghost c = *self;
            let ghost v = s[j as int];
            proof {
                assert(c0.close_built(s[j as int], spaces@[j as int]));
                assert(c0.sent(spaces@[j as int]).next_pn_spec() < pn_end(spaces@[j as int]));
                assert(self.sent(k).next_pn_spec() == c0.sent(k).next_pn_spec());
            }
            self.commit_pn(k);
            proof {
                super::sizes::lemma_ents_kept(c.rs, self.rs, k);
                Connection::lemma_tx_levels(c, *self);
                Connection::lemma_tx_levels(*old(self), c);
                Connection::lemma_tx_frame_trans(*old(self), c, *self);
                self.lemma_sent_kept(c, k);
                self.lemma_seen_kept(c);
                assert(c0.live(k));
                assert(c.live(k));
                assert(c0.tx_keyed(k) && c.tx_keyed(k)) by { reveal(Connection::tx_keyed); reveal(Connection::hs_keyed); }
                c0.lemma_tx_kept(o);
                assert(c.sent(k).largest_acked_spec() == o.sent(k).largest_acked_spec());
                assert(c.space_dcid(k) == c0.space_dcid(k));
                assert forall|i: int| 0 <= i < v.frames.len() implies (#[trigger] v.frames[i] matches SpecFrame::Ack(a)
                    ==> i == 0 && ack_full(a, c.recv(k))) by {
                    assert(i == 0);
                }
                assert forall|i: int| 0 <= i < v.frames.len() implies !(#[trigger] v.frames[i] is PathChallenge) && !(
                v.frames[i] is PathResponse) by {
                    assert(i == 0);
                }
                assert forall|m: PacketKind| #[trigger] acks_told(c.recv(m), self.recv(m), m, seq![v]) by {
                    match m { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                    assert(self.recv(m) == c.recv(m));
                    assert(v.frames[0] is ConnectionClose);
                    lemma_told_one(c.recv(m), self.recv(m), m, v);
                }
                assert(frames_retire(v.frames, c.peer_cids)) by { reveal(frames_retire); }
                assert(c.packet_timed(v)) by { reveal(frames_timed); }
                assert(c.phase_spec() == o.phase_spec());
                assert forall|i: int| 0 <= i < j implies !(#[trigger] s.take(j as int)[i].kind is OneRtt) by {
                    assert(c0.close_built(s[i], spaces@[i]));
                    assert(!(spaces@[i] is OneRtt));
                }
                assert forall|i: int| 0 <= i < j implies (#[trigger] s.take(j as int)[i]).kind != v.kind by {
                    assert(c0.close_built(s[i], spaces@[i]));
                    assert(spaces@[i] != spaces@[j as int]);
                }
                self.lemma_built_push(c, o, s.take(j as int), v);
                assert(s.take(j as int + 1) =~= s.take(j as int).push(v));
                assert forall|i: int| j + 1 <= i < s.len() implies self.sent(#[trigger] spaces@[i]).next_pn_spec()
                    == c0.sent(spaces@[i]).next_pn_spec() by {
                    assert(spaces@[j as int] != spaces@[i]);
                }
            }
            j += 1;
        }
        proof {
            assert(s.take(s.len() as int) =~= s);
        }
    }

    /// `close_packets`' datagram is under the cap, packet by packet and whole.
    proof fn lemma_close_sized(&self, d: OutDatagram, spaces: Seq<PacketKind>)
        requires
            d.packets@.len() == spaces.len(),
            spaces.len() <= 2,
            forall|i: int| 0 <= i < d.packets@.len() ==> self.close_built(#[trigger] d.packets@[i]@, spaces[i]),
            packets_len(packets_view(d.packets@)) <= CLOSE_PACKET_MAX * d.packets@.len(),
        ensures
            d@.packets.len() == spaces.len(),
            forall|i: int| 0 <= i < d@.packets.len() ==> out_packet_sized(#[trigger] d@.packets[i]),
            forall|i: int| 0 <= i < d@.packets.len() ==> self.close_built(#[trigger] d@.packets[i], spaces[i]),
            out_datagram_len(d@) <= CLOSE_PACKET_MAX * 2,
            spaces.len() == 1 && spaces[0] is OneRtt && (self.close_spec() matches Some(c) && c.2.len() == 0) ==> out_datagram_len(d@)
                <= CLOSE_BARE_MAX,
    {
        let s = d@.packets;
        assert forall|i: int| 0 <= i < s.len() implies out_packet_sized(#[trigger] s[i]) by {
            assert(s[i] == d.packets@[i]@);
            assert(self.close_built(d.packets@[i]@, spaces[i]));
        }
        assert forall|i: int| 0 <= i < s.len() implies self.close_built(#[trigger] s[i], spaces[i]) by {
            assert(s[i] == d.packets@[i]@);
        }
        assert(out_datagram_len(d@) <= CLOSE_PACKET_MAX * 2) by {
            assert(CLOSE_PACKET_MAX * s.len() <= CLOSE_PACKET_MAX * 2) by (nonlinear_arith)
                requires
                    s.len() <= 2,
            ;
        }
        if spaces.len() == 1 && spaces[0] is OneRtt && (self.close_spec() matches Some(c) && c.2.len() == 0) {
            let c = self.close_spec()->Some_0;
            let p = s[0];
            assert(self.close_built(p, spaces[0]));
            let g = close_frame_spec(c.0, c.1, c.2, PacketKind::OneRtt);
            assert(p.frames =~= seq![g]);
            assert(g->ConnectionClose_reason.len() == 0);
            assert(frame_wf(g)) by {
                assert(out_packet_wf(p, self.sent(spaces[0]).largest_acked_spec()));
            }
            lemma_close_len(g);
            assert(seq![g] =~= Seq::<SpecFrame>::empty().push(g));
            lemma_frames_bytes_push(Seq::<SpecFrame>::empty(), g);
            assert(packets_len(s.drop_last()) == 0) by {
                assert(s.drop_last() =~= Seq::<SpecOutPacket>::empty());
            }
            assert(s.last() == p);
        }
    }

    /// What `build_close` does to `a`, `o` with its clock moved: `r` is the close sent, if one is due.
    pub(super) open(super) spec fn close_step(o: Connection, a: Connection, m: Connection, r: Option<OutDatagram>) -> bool {
        &&& m.peer_cids == a.peer_cids
        &&& m.hs_done == a.hs_done
        &&& m.idle == a.idle
        &&& crate::api_spec::ld_run::sents(m.rs.ld().steps) == crate::api_spec::ld_run::sents(a.rs.ld().steps)
        &&& Connection::tx_frame(a, m)
        &&& m.wf()
        &&& m.settled()
        &&& m.polled@.len() == 0
        &&& m.out_log() == match r {
            Some(d) => a.out_log().push(d@),
            None => a.out_log(),
            }
        &&& (r matches Some(d) ==> {
                &&& transmit_ok(o, m, d@)
                &&& out_datagram_len(d@) <= MAX_DATAGRAM
                &&& only_close(d@)
                &&& same_dcid(d@)
                &&& m.close_sent(o, out_datagram_len(d@))
                &&& m.path_rules(o, d@)
                &&& m.poll_left() < a.poll_left()
            })
        &&& Connection::close_tx(a, r)
        &&& (r is None ==> m.close_out())
        &&& (r is None ==> m.closes() == a.closes() && m.owed_kept(a))
        &&& (r is None ==> m.tx_pns_same(a))
        &&& (r is Some ==> m.lc.phase_spec() is Closing)
        &&& (m.lc.phase_spec() is Closed || (m.lc.phase_spec() is Closing
                && m.lc.deadline_spec() == if r is Some && a.lc.choice_spec() && !a.lc.first_sent_spec() {
                    Some(crate::lifecycle::restart_at(a.lc.deadline_spec(), a.now, m.pto_spec()))
                } else {
                    a.lc.deadline_spec()
                }))
        &&& m.expiries_kept(a)
        &&& crate::api_spec::path_heard::paths_sent(a.paths, m.paths, match r { Some(d) => Some(d@), None => None }, a.now)
        &&& Connection::asks_timed(a, m, match r { Some(d) => Some(d@), None => None })
        &&& Connection::streams_cut(a, m)
        &&& Connection::tx_ended(a, m)
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
    //# An endpoint in the closing
    //# state sends a packet containing a CONNECTION_CLOSE frame in response
    //# to any incoming packet that it attributes to the connection.
    /// The Closing state's datagram, if a close is owed and within both budgets: the path's (§8.1) and
    /// the closing state's (`Lifecycle`). A packet number is taken only when the datagram goes.
    #[verifier::spinoff_prover]
    pub(super) fn build_close(&mut self, Ghost(o): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Closing,
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
        ensures
            Connection::close_step(o, *old(self), *final(self), r),
            Connection::dry_quiet(*old(self), *final(self), r),
            r matches Some(d) ==> d@.packets.len() <= 3,
            sized() ==> final(bud).asked() <= old(bud).asked() + m_closing(),
            final(bud).n() == old(bud).n(),
    {
        proof {
            if sized() {
                lemma_sized();
            }
        }
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
        }
        proof { crate::api_spec::path_heard::lemma_sent_none(self.paths, self.now); }
        let q = self.paths.active();
        let (app, code, reason) = match self.lc.close_info() {
            Some((a, c, r)) => (*a, *c, byteq::room::copy_in(r.as_slice(), Tracked(byteq::budget::Budget::room(bud, 64)))),
            None => {
                proof { self.lc.lemma_close_owed(); }
                return None;
            },
        };
        // Checked for every space in use, not only those the close would go in: the 1-RTT one may be open before the handshake is
        // complete (conn/half_rtt.rs).
        //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
        //# If the packet number for sending reaches 2^62-1, the sender MUST
        //# close the connection without sending a CONNECTION_CLOSE frame or any
        //# further packets;
        // Closing already, it sends nothing more and keeps the period the client was told of (§10.2;
        // docs/rca/2026-12-29-closing-forgotten-for-numbers.md).
        if !self.pns_left() {
            proof { reveal(Connection::pn_out); }
            return None;
        }
        proof { old(self).lemma_numbers_in(); }
        proof { Budget::ask(bud, spaces_list()); }
        let keyed = self.is_hs_keyed();
        let spaces = close_spaces(self.complete, self.live_i, keyed, self.complete);
        proof {
            self.lemma_spaces_ok(spaces@);
        }
        let ps = match self.close_packets(&spaces, app, code, reason.as_slice(), Tracked(bud)) {
            Some(ps) => ps,
            None => {
                // A close needs a packet number: the space is out of them (§12.3), or the next one
                // can't be encoded against `largest_acked`.
                proof {
                    let i = choose|i: int| 0 <= i < spaces@.len() && self.pn_spent(#[trigger] spaces@[i]);
                    assert(self.live(spaces@[i]) && self.tx_live(spaces@[i]));
                    reveal(Connection::pn_out);
                }
                return None;
            },
        };
        proof {
            // An unfinished handshake has a level to close at: its Initial space, or the Handshake one that took its place.
            assert(self.spaces_kept());
            assert(spaces@.len() > 0) by {
                reveal(Connection::hs_keyed);
                if !self.complete {
                    assert(self.live_i || self.hs_keyed());
                    assert(spaces@.len() == (if self.live_i { 1int } else { 0 }) + (if self.hs_keyed() { 1int } else { 0 }));
                }
            }
        }
        let d = OutDatagram { path: q, packets: ps };
        let ghost s = d@.packets;
        proof {
            self.lemma_close_sized(d, spaces@);
        }
        proof {
            self.lemma_close_tx(d, spaces@);
        }
        proof { Budget::ask(bud, measure()); }
        let n = datagram_len(&d) as u64;
        //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
        //# An endpoint in the closing state MUST either discard
        //# packets received from an unvalidated address or limit the cumulative
        //# size of packets it sends to an unvalidated address to three times the
        //# size of packets it receives from that address.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
        //# To avoid being used for an amplification attack,
        //# such endpoints MUST limit the cumulative size of packets it sends to
        //# three times the cumulative size of the packets that are received and
        //# attributed to the connection.
        if n > self.paths.budget(q) || !self.lc.may_send_close(n) {
            proof {
                assert(n <= CLOSE_DATAGRAM_MAX) by { assert(CLOSE_PACKET_MAX * 2 == CLOSE_DATAGRAM_MAX); }
                self.lc.lemma_may_send(n, CLOSE_DATAGRAM_MAX);
                if self.complete && (self.close_spec() matches Some(c) && c.2.len() == 0) {
                    assert(spaces@.len() == 1 && spaces@[0] is OneRtt);
                    assert(n <= CLOSE_BARE_MAX);
                    self.lc.lemma_may_send(n, CLOSE_BARE_MAX);
                }
            }
            return None;
        }
        self.send_close(q, &d, n, &spaces, Ghost(o), Tracked(bud));
        Some(d)
    }

    /// `build_close`'s send, within both budgets (split for the rlimit): the close packets' numbers taken, the datagram
    /// logged and charged to path `q` and to the closing state.
    #[verifier::spinoff_prover]
    fn send_close(&mut self, q: PathId, d: &OutDatagram, n: u64, spaces: &Vec<PacketKind>, Ghost(o): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>)
        requires
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
            old(self).spaces_ok(spaces@),
            q == old(self).paths.active_spec(),
            d@.path == q,
            d@.packets.len() == spaces@.len(),
            spaces@.len() > 0,
            forall|i: int| 0 <= i < d@.packets.len() ==> old(self).close_built(#[trigger] d@.packets[i], spaces@[i]),
            forall|i: int| 0 <= i < d@.packets.len() ==> old(self).sent(#[trigger] spaces@[i]).next_pn_spec() < pn_end(spaces@[i]),
            out_datagram_sized(d@),
            out_datagram_len(d@) <= MAX_DATAGRAM,
            n == out_datagram_len(d@),
            n <= old(self).paths.budget_spec(q),
            old(self).lc.phase_spec() is Closing,
            old(self).lc.may_send_spec(n),
        ensures
            final(self).peer_cids == old(self).peer_cids,
            final(bud).asked() == old(bud).asked() + measure(),
            final(bud).n() == old(bud).n(),
            final(self).hs_done == old(self).hs_done,
            final(self).idle == old(self).idle,
            crate::api_spec::ld_run::sents(final(self).rs.ld().steps) == crate::api_spec::ld_run::sents(old(self).rs.ld().steps),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).polled@.len() == 0,
            final(self).out_log() == old(self).out_log().push(d@),
            transmit_ok(o, *final(self), d@),
            only_close(d@),
            same_dcid(d@),
            final(self).close_sent(o, out_datagram_len(d@)),
            final(self).path_rules(o, d@),
            final(self).poll_left() < old(self).poll_left(),
            final(self).lc.phase_spec() is Closing,
            final(self).now == old(self).now,
            final(self).lc.may_spec() == old(self).lc.may_spec(),
            final(self).lc.close_spec() == old(self).lc.close_spec(),
            final(self).lc.closes_spec() == old(self).lc.closes_spec() + 1,
            final(self).lc.deadline_spec() == if old(self).lc.choice_spec() && !old(self).lc.first_sent_spec() {
                Some(crate::lifecycle::restart_at(old(self).lc.deadline_spec(), old(self).now, final(self).pto_spec()))
            } else {
                old(self).lc.deadline_spec()
            },
            final(self).expiries_kept(*old(self)),
            crate::api_spec::path_heard::paths_sent(old(self).paths, final(self).paths, Some(d@), old(self).now),
            Connection::asks_timed(*old(self), *final(self), Some(d@)),
            Connection::streams_cut(*old(self), *final(self)),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
        }
        let ghost s = d@.packets;
        let ghost c0 = *self;
        proof { self.lc.lemma_may_send_closing(out_datagram_len(d@) as u64); }
        self.commit_close_pns(spaces, Ghost(s), Ghost(o));
        proof {
            self.lemma_built_fresh(o, s);
            assert(self.paths == c0.paths);
            // COORD-CT121: a close is not recorded; its numbers are above every record.
            super::sizes::lemma_rs_sub_ents(o.rs, self.rs);
            Connection::lemma_built_unrec(*self, o, s);
            self.lemma_built_no_response(o, d@);
            self.lemma_built_crypto(o, d@);
            self.lemma_built_held(o, d@);
        }
        let ghost c = *self;
        self.commit_datagram(q, d, Tracked(bud));
        let pto = self.pto();
        let ghost cl = *self;
        self.lc.on_close_sent(n, self.now, pto);
        proof {
            self.lemma_only_logged(c);
            self.lemma_built_sent(c, o, d@);
            c.lemma_built_plain(o, d@.packets);
            crate::api_spec::path_heard::lemma_sent_plain(c.paths, self.paths, d@, c0.now);
            assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s[i].frames.len() implies #[trigger] s[i].frames[j]
                is ConnectionClose by {
                assert(c0.close_built(s[i], spaces@[i]));
                assert(j == 0);
            }
            assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).padding == 0 by {
                assert(c0.close_built(s[i], spaces@[i]));
            }
            crate::api_spec::path_heard::lemma_asked_plain(c.paths, self.paths, d@, c0.now, old(self).chal_pto_spec(d@.path));
        }
    }
}

} // verus!
