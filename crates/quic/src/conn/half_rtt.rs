//! The send-only 1-RTT level (docs/design/half-rtt.md): from our Finished until the handshake completes, 1-RTT packets are
//! sent (RFC 9001 §4.1.4, RFC 8446 §4.4.4) and none is opened (RFC 9001 §5.7). `tx_live` says which spaces a packet may
//! be built for; `live` keeps its meaning, a completed 1-RTT level, for all that receives, times or updates keys.
use super::*;

verus! {

impl Connection {
    /// 1-RTT packets may be sent: the handshake is complete, or the send-only level is open (`HsDone` left `No`, which it
    /// never returns to), which the client's transport parameters come before: TLS gives them with its 1-RTT secrets.
    pub open(super) spec fn tx_open(&self) -> bool {
        self.complete || !(self.hs_done is No) && self.peer_tp is Some
    }

    /// A packet of space `k` may be built: the space is live, or it is the 1-RTT one and `tx_open`.
    pub open(super) spec fn tx_live(&self, k: PacketKind) -> bool {
        match k {
            PacketKind::OneRtt => self.tx_open(),
            _ => self.live(k),
        }
    }

    /// A packet of space `k` may be built and sealed: `tx_live`, and at the Handshake level TLS has given its keys.
    #[verifier::opaque]
    pub open(super) spec fn tx_keyed(&self, k: PacketKind) -> bool {
        self.tx_live(k) && (k is Handshake ==> self.hs_keyed())
    }

    /// Our flight is out, Finished last: the Handshake CRYPTO stream holds bytes and every one was sent at least once (TLS
    /// writes the flight in one call, tls `theorem_flight_order`), and the peer's transport parameters gave the streams.
    pub open(super) spec fn flight_sent(&self) -> bool {
        &&& self.streams is Some
        &&& self.ctx_h.all_written().len() > 0
        &&& self.ctx_h.sent_end_spec() == self.ctx_h.all_written().len()
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
    //# Endpoints MUST NOT require any data to be received from
    //# the peer prior to sending the SETTINGS frame; settings MUST be sent
    //# as soon as the transport is ready to send data.
    /// The level opens at the first `poll_transmit` after our flight: with `streams_out`, a `None` from it then leaves no
    /// owed stream frame that fits, h3's SETTINGS included, and nothing of the peer's was waited for.
    pub open(super) spec fn half_opened(&self, o: Connection) -> bool {
        o.phase_spec() is Open && self.phase_spec() is Open && o.flight_sent() ==> self.tx_open()
    }

    /// `open_half_rtt` leaves HANDSHAKE_DONE's state, or opens the level.
    pub open(super) spec fn half_step(&self, o: Connection) -> bool {
        self.hs_done == o.hs_done || self.hs_done is Early && o.hs_done is No
    }

    /// The level's step, the free rounds and the step again, as one `freed_frame` (`lemma_freed_tx`).
    pub(super) proof fn lemma_half_freed(o: Connection, e: Connection, f: Connection, m: Connection)
        requires
            e == (Connection { hs_done: e.hs_done, ..o }),
            e.half_step(o),
            Connection::freed_frame(e, f),
            Connection::streams_quiet(e, f),
            m == (Connection { hs_done: m.hs_done, ..f }),
            m.half_step(f),
        ensures
            Connection::freed_frame(o, m),
            Connection::streams_quiet(o, m),
    {
        if crate::api_spec::ld_held::told_held(o.rs.ld(), o.hs_done) && !(e.hs_done == o.hs_done) {
            crate::api_spec::ld_held::lemma_told_early(o.rs.ld());
        }
        if crate::api_spec::ld_held::told_held(f.rs.ld(), f.hs_done) && !(m.hs_done == f.hs_done) {
            crate::api_spec::ld_held::lemma_told_early(f.rs.ld());
        }
    }

    /// `is_live`, for `tx_live`.
    pub(super) fn is_tx_live(&self, k: PacketKind) -> (r: bool)
        ensures
            r == self.tx_live(k),
    {
        match k {
            PacketKind::OneRtt => self.complete || !matches!(self.hs_done, HsDone::No) && self.peer_tp.is_some(),
            _ => self.is_live(k),
        }
    }

    /// `hs_keyed`.
    pub(super) fn is_hs_keyed(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.hs_keyed(),
    {
        proof { reveal(Connection::hs_keyed); reveal(parts::wf_parts); reveal(parts::wf_written); }
        self.live_h && (self.ctx_h.written_len() > 0 || !self.live_i)
    }

    /// Before the Handshake keys the level holds nothing to send: no packet was opened there, so none is unacknowledged, and TLS
    /// wrote nothing.
    pub(super) proof fn lemma_unkeyed_idle(&self)
        requires
            self.wf(),
            self.live_h,
            !self.hs_keyed(),
        ensures
            self.ack_term(PacketKind::Handshake) is None,
            !self.crypto_due(PacketKind::Handshake),
    {
        reveal(Connection::hs_keyed);
        reveal(parts::wf_parts);
        reveal(parts::wf_written);
        lemma_ctx_both(*self);
        self.recv_h.lemma_none_owed();
        self.ctx_h.lemma_unwritten();
    }

    /// The level's step leaves what probe is to go, and the room for it.
    pub(super) proof fn lemma_half_due(o: Connection, e: Connection)
        requires
            e == (Connection { hs_done: e.hs_done, ..o }),
        ensures
            e.probe_due() == o.probe_due(),
            e.room_short() == o.room_short(),
    {
        reveal(Connection::hs_keyed);
        reveal(Connection::no_pn);
        assert forall|k: PacketKind| #[trigger] e.no_pn(k) == o.no_pn(k) by {
            assert(e.sent(k) == o.sent(k));
        }
        assert forall|k: PacketKind| #[trigger] e.live(k) == o.live(k) by {}
        assert(e.nums_left() == o.nums_left()) by {
            if e.nums_left() {
                assert forall|k: PacketKind| #[trigger] o.no_pn(k) implies !o.live(k) && !(k is OneRtt) by {
                    assert(e.no_pn(k) && e.live(k) == o.live(k));
                }
            }
            if o.nums_left() {
                assert forall|k: PacketKind| #[trigger] e.no_pn(k) implies !e.live(k) && !(k is OneRtt) by {
                    assert(o.no_pn(k) && e.live(k) == o.live(k));
                }
            }
        }
        assert forall|k: PacketKind| #[trigger] e.probe_goes(k) == o.probe_goes(k) by {
            assert(e.header_bytes_spec(k) == o.header_bytes_spec(k));
            assert(e.hs_keyed() == o.hs_keyed());
        }
    }

    /// ... and so does a poll's clock.
    pub(super) proof fn lemma_clock_due(o: Connection, c: Connection)
        requires
            c == (Connection { now: c.now, polled: c.polled, ..o }),
        ensures
            c.probe_due() == o.probe_due(),
            c.room_short() == o.room_short(),
    {
        reveal(Connection::hs_keyed);
        reveal(Connection::no_pn);
        assert forall|k: PacketKind| #[trigger] c.no_pn(k) == o.no_pn(k) by {
            assert(c.sent(k) == o.sent(k));
        }
        assert(c.nums_left() == o.nums_left()) by {
            if c.nums_left() {
                assert forall|k: PacketKind| #[trigger] o.no_pn(k) implies !o.live(k) && !(k is OneRtt) by {
                    assert(c.no_pn(k) && c.live(k) == o.live(k));
                }
            }
            if o.nums_left() {
                assert forall|k: PacketKind| #[trigger] c.no_pn(k) implies !c.live(k) && !(k is OneRtt) by {
                    assert(o.no_pn(k) && c.live(k) == o.live(k));
                }
            }
        }
        assert forall|k: PacketKind| #[trigger] c.probe_goes(k) == o.probe_goes(k) by {
            assert(c.header_bytes_spec(k) == o.header_bytes_spec(k));
            assert(c.hs_keyed() == o.hs_keyed());
        }
    }

    /// Opens the send-only level once our flight is out.
    pub(super) fn open_half_rtt(&mut self)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { hs_done: final(self).hs_done, ..*old(self) }),
            old(self).tx_open() ==> final(self).tx_open(),
            final(self).half_step(*old(self)),
            old(self).phase_spec() is Open && old(self).flight_sent() ==> final(self).tx_open(),
            !(old(self).phase_spec() is Open) ==> *final(self) == *old(self),
    {
        let ghost o = *self;
        proof {
            reveal(parts::wf_parts);
            reveal(parts::wf_streams);
        }
        if matches!(self.hs_done, HsDone::No) && !self.complete && matches!(self.lc.phase(), Phase::Open) && self.streams.is_some() {
            let n = self.ctx_h.written_len();
            if n > 0 && self.ctx_h.sent_end() == n {
                self.hs_done = HsDone::Early;
                proof {
                    reveal(parts::wf_pn);
                    assert(o.wf_pn());
                    assert(self.wf_pn());
                }
            }
        }
    }
}

/// No HANDSHAKE_DONE among `sf`, unless `full`: the handshake is complete (P9, RFC 9000 §19.20).
pub(super) open spec fn hd_ok(sf: Seq<SpecFrame>, full: bool) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> (#[trigger] sf[i] is HandshakeDone ==> full)
}

/// A 1-RTT packet sent before the handshake completes goes alone: the long headers carry the client's Source Connection
/// ID, the short one the path's (P6).
pub(super) open spec fn lone_early(complete: bool, s: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i].kind is OneRtt ==> complete || s.len() == 1)
}

} // verus!
