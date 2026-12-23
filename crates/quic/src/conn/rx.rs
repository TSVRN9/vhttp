//! Receive: datagram and packet intake, frame dispatch.

use super::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use crate::api_spec::frame_fx::{
    dgram_fx, lemma_one_fx, lemma_one_fx_still, lemma_pkts_done, lemma_pkts_fx_nil, lemma_pkts_fx_push, one_fx, path_only, pkts_done, pkts_fx, frame_fx, frames_done, frames_fx, lemma_frames_done, lemma_frames_fx_nil, lemma_frames_fx_push, lemma_marks_refl, lemma_packet_fx, no_slot, none_validated,
    marks_only, packet_fx, packet_recorded,
};
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::clock_after;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed};

impl Connection {
    /// What every frame helper leaves alone: `recv_*` carries `gate_packet`'s duplicate check to
    /// `RecvPns::on_packet_b`, and is P10's frame.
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
        &&& self.owe == o.owe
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
        &&& Connection::rx_hush(o, c)
        &&& paths_idle(o.paths, c.paths)
    }

    /// `rx_quiet` but for the PATH_CHALLENGEs the paths took.
    pub(super) open(super) spec fn rx_hush(o: Connection, c: Connection) -> bool {
        &&& c.rs == o.rs
        &&& Connection::rx_fixed(o, c)
        &&& forall|q: PathId| #[trigger] c.paths.state_spec(q) is Validated && o.paths.has(q) ==> o.paths.state_spec(q) is Validated
    }

    /// What every op of `on_datagram`'s chain keeps: the clock, and the fields of ConnApi's `frame_on_datagram`
    /// (`dgram_frame`), among them the peer's parameters (QC6-LIFT's max_ack_delay) and the handshake path.
    pub(super) open(super) spec fn rx_fixed(o: Connection, c: Connection) -> bool {
        &&& c.ids == o.ids
        &&& c.peer_tp == o.peer_tp
        &&& c.now == o.now
        &&& c.hs_dl == o.hs_dl
        &&& c.hs_done == o.hs_done
        &&& c.tls_left == o.tls_left
        &&& c.hs_path == o.hs_path
        &&& c.local_tp == o.local_tp
        &&& c.complete == o.complete
        &&& c.tokens_registered == o.tokens_registered
        &&& c.out_log == o.out_log
        &&& c.polled == o.polled
        &&& c.done_g == o.done_g
        &&& c.owe == o.owe
        &&& c.tls_out == o.tls_out
        // N9: an rx op polls nothing.
        &&& c.add_mark == o.add_mark
        &&& c.od_add == o.od_add
        &&& c.recv_1.got_at() == o.recv_1.got_at()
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
            final(self).now == clock_after(old(self).now, now),
            Connection::rs_left(*old(self), *final(self)),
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
            paths_idle(old(self).paths, final(self).paths),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept(*old(self)),
            final(self).crypto_kept_g(*old(self), 0),
            final(self).phase_spec() == old(self).phase_spec(),
            r is None <==> (old(self).phase_spec() is Draining || old(self).phase_spec() is Closed),
            r matches Some(k) ==> k == old(self).paths.has(path) && final(self).paths.has(path) == k,
            r == Some(true) ==> final(self).slack(path),
            r matches Some(k) ==> (k ==> final(self).paths.amp_trace(path) == old(self).paths.amp_trace(path).push(
                AmpEv::Recv(datagram_len as nat),
            )),
            r is Some ==> final(self).paths.path(path).responses == old(self).paths.path(path).responses,
            r is None ==> final(self).paths == old(self).paths,
            *final(self) == (Connection { now: final(self).now, chal_used: final(self).chal_used, paths: final(self).paths, ..*old(self) }),
            final(self).now == clock_after(old(self).now, now),
            Connection::rs_left(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK): no path added, every path's state kept.
            final(self).amp_grew(*old(self)),
            final(self).paths.ids() == old(self).paths.ids(),
            forall|q: PathId| #[trigger] final(self).paths.state_spec(q) == old(self).paths.state_spec(q),
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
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

    /// The gate over the view (split from `on_counted_one_b` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_gate_view(&self, path: PathId, len: usize, p: &PlainPacket)
        ensures
            self.gate_spec(path, len, p) == self.view_spec().v_gate_spec(path, len, p@),
    {
        super::bridge::lemma_bridge_gate_spec();
    }

    /// `on_counted_one_b`'s close after a refused packet: `o` to `b`, then `close_internal` to `c` (split for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_counted_closed(o: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, path: PathId, g: nat, cx: RxCx, i: int)
        requires
            b.wf(),
            c == (Connection { now: c.now, lc: c.lc, streams: c.streams, dead: c.dead, ..b }),
            c.now == b.now,
            c.crypto_same(b),
            Connection::streams_cut(b, c),
            c.phase_spec() is Closed ==> b.phase_spec() is Closed,
            Connection::paths_within(o, b, path),
            Connection::dgram_frame(o, b),
            Connection::streams_rx(o, b, one_rtt_frames(cx.packets)),
            b.amp_grew(o),
            b.crypto_kept_g(o, g),
            Connection::rx_one_work(o, b, e, cx, i),
            cx.path == path,
        ensures
            Connection::paths_within(o, c, path),
            Connection::dgram_frame(o, c),
            Connection::streams_rx(o, c, one_rtt_frames(cx.packets)),
            Connection::ev_load(o, c) == Connection::ev_load(o, b),
            c.amp_grew(o),
            c.crypto_kept_g(o, g),
            Connection::rx_one_work(o, c, e, cx, i),
    {
        assert(Connection::dgram_frame(b, c)) by { reveal(Connection::dgram_frame); }
        Connection::lemma_paths_within_ids(o, b, c, path);
        Connection::lemma_dgram_frame_trans(o, b, c);
        assert(forall|q: PathId| #[trigger] c.is_home(q) == b.is_home(q));
        Connection::lemma_rx_cut(b, c);
        Connection::lemma_rx_trans(o, b, c, one_rtt_frames(cx.packets));
        c.lemma_grew_same(b);
        c.lemma_grew_trans(b, o);
        Connection::lemma_crypto_kept_g_trans(o, b, c, g, 0);
        Connection::lemma_dgram_frame_keys(o, b);
        Connection::lemma_still_struct(b, c, path);
        Connection::lemma_one_after(o, b, c, e, cx, i);
    }

    /// The packet (`b` to `c`) after its path's admission (`o` to `b`; split from `on_counted_one_b` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_one_then(o: Connection, b: Connection, c: Connection, path: PathId, g: nat, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx, i: int, ks: Seq<Seq<u8>>, cs: Seq<Seq<u8>>, sp: bool)
        requires
            Connection::admitted(o, b, e1, cx),
            b.wf(),
            c.paths.ids() == b.paths.ids(),
            c.paths.has(path),
            c.amp_grew(b),
            c.crypto_kept_g(b, g),
            Connection::rw_kept(b, c),
            Connection::streams_rx(b, c, one_rtt_frames(cx.packets)),
            Connection::dgram_frame(b, c),
            Connection::rx_packet_work(b, c, e2, cx, i),
            Connection::n9_from(b, c, ks, cs, sp),
            cx.path == path,
            i >= 0,
        ensures
            Connection::paths_within(o, c, path),
            Connection::rx_one_work(o, c, e1 + e2, cx, i),
            Connection::dgram_frame(o, c),
            c.amp_grew(o),
            c.crypto_kept_g(o, g),
            Connection::rw_kept(o, c),
            Connection::streams_rx(o, c, one_rtt_frames(cx.packets)),
            Connection::ev_load(o, c) == Connection::ev_load(b, c),
            Connection::n9_from(o, c, ks, cs, sp),
            path_only(o.view_spec(), b.view_spec()),
            b.out_log() == o.out_log(),
            b.now == o.now,
            o.phase_spec() is Open,
    {
        reveal(Connection::admitted);
        Connection::lemma_paths_within_ids(o, b, c, path);
        Connection::lemma_one_cat(o, b, c, e1, e2, cx, i);
        Connection::lemma_dgram_frame_trans(o, b, c);
        c.lemma_grew_trans(b, o);
        Connection::lemma_crypto_kept_g_trans(o, b, c, 0, g);
        Connection::lemma_rx_cut(o, b);
        Connection::lemma_rx_trans(o, b, c, one_rtt_frames(cx.packets));
        Connection::lemma_n9_trans(o, b, c, ks, cs, sp);
    }

    /// `admit_count`'s frame over the views (split from `on_counted_one_b` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_counted_view(o: Connection, m: Connection)
        requires
            Connection::pns_kept(m, o),
            m == (Connection { paths: m.paths, rs: m.rs, ..o }),
            none_validated(o.view_spec(), m.view_spec()),
        ensures
            path_only(o.view_spec(), m.view_spec()),
    {
        let (a, b) = (o.view_spec(), m.view_spec());
        assert(b.spaces.sent_i == a.spaces.sent_i && b.spaces.sent_h == a.spaces.sent_h && b.spaces.sent_1 == a.spaces.sent_1);
        assert(b.spaces == a.spaces);
    }

    /// A path not in the table admitted (`ensure_path`) and the datagram counted on it (`count_recv`, §8.1); false at
    /// `MAX_PATHS`, nothing changed (split from `on_counted_one_b` and `close_on_error` for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn admit_count(&mut self, path: PathId, n: u64, Ghost(cx): Ghost<RxCx>) -> (ok: bool)
        requires
            old(self).wf(),
            old(self).settled(),
            !old(self).paths.has(path),
            old(self).complete,
            cx.path == path,
        ensures
            Connection::pns_kept(*final(self), *old(self)),
            *final(self) == (Connection { paths: final(self).paths, rs: final(self).rs, ..*old(self) }),
            !ok ==> no_slot(old(self).paths, path),
            // T4: a path added changes nothing a frame is judged by (frame_stop.rs).
            final(self).rxq() == old(self).rxq(),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && final(self).paths.state_spec(q) is Validated ==> known_path(old(self).paths, q).state is Validated,
            forall|k: PacketKind| #[trigger] final(self).recv(k) == old(self).recv(k),
            paths_idle(old(self).paths, final(self).paths),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).rx_kept(*old(self)),
            final(self).crypto_kept(*old(self)),
            ok ==> final(self).paths.has(path) && final(self).slack(path),
            !ok ==> *final(self) == *old(self),
            // §8.1: a new path is not validated.
            path_only(old(self).view_spec(), final(self).view_spec()),
            Connection::rs_left(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the path's slot on `rs`.
            ok ==> Connection::rx_add_work(*old(self), *final(self), seq![RxRecEv::AddPath(path)], cx),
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
            Connection::lemma_add_path(b0, b1, *self, cx);
            assert(none_validated(b0.view_spec(), self.view_spec())) by {
                assert forall|q: PathId| #[trigger] self.paths.has(q) && self.paths.state_spec(q) is Validated implies b0.paths.has(q)
                    && b0.paths.state_spec(q) is Validated by {
                    assert(self.paths.state_spec(q) == b1.paths.state_spec(q));
                    assert(q != path);
                    assert(b1.paths.ids().contains(q));
                    assert(b1.paths.has(q));
                    assert(b1.paths.path(q) == b0.paths.path(q));
                }
            }
            Connection::lemma_counted_view(b0, *self);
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
    pub(super) fn close_on_error(&mut self, path: PathId, len: usize, first: &[u8], known: bool, code: u64, h: &PlainPacket, Ghost(cx): Ghost<RxCx>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_gate(),
            cx.path == path,
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            code <= VARINT_MAX,
            plain_wf(h@),
        ensures
            final(self).phase_spec() is Closing || *final(self) == *old(self),
            final(self).phase_spec() is Open ==> *final(self) == *old(self),
            // The gate; the header's own frames (`count_challenges`: the opening hands none) and the close are not charged.
            old(bud).n() - final(bud).n() <= c_gate(),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept(*old(self)),
            !(h.dcid@ == first@ && old(self).gate_spec(path, len, h)) ==> *final(self) == *old(self),
            h.dcid@ == first@ && old(self).gate_spec(path, len, h) && old(self).paths.has(path)
                ==> final(self).phase_spec() is Closing,
            final(self).phase_spec() is Open ==> *final(self) == *old(self),
            final(self).phase_spec() is Open || final(self).phase_spec() is Closing,
            final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && c == code
                && why == Seq::<u8>::empty()),
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            Connection::rx_ended(*old(self), *final(self)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): at most the path's admission.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_add_work(*old(self), *final(self), e, cx),
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
    {
        proof {
            reveal(Connection::dgram_frame);
            Connection::lemma_add_nil(*self, cx);
            self.lemma_grew_same(*self);
        }
        let ghost mut e_add: Seq<RxRecEv> = Seq::empty();
        if !(eq_bytes(h.dcid.as_slice(), first) && self.gate_packet(path, len, h, count_challenges(h.frames.as_slice()), Tracked(bud))) {
            return;
        }
        if !known {
            // §9: at `MAX_PATHS` the datagram is dropped uncounted.
            // §8.1: the whole datagram, as for a packet that admits the path.
            proof { self.lemma_solo(path); }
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
            Connection::lemma_still_struct(b2, *self, path);
            Connection::lemma_add_still(*old(self), b2, *self, e_add, cx);
        }
    }

    /// `path` is known, or now added; false at `MAX_PATHS`.
    #[verifier::spinoff_prover]
    pub(super) fn ensure_path(&mut self, path: PathId) -> (ok: bool)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).paths.has(path) || old(self).complete,
        ensures
            Connection::pns_kept(*final(self), *old(self)),
            !ok ==> no_slot(old(self).paths, path),
            // T4: a path added changes nothing a frame is judged by (frame_stop.rs).
            final(self).rxq() == old(self).rxq(),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && final(self).paths.state_spec(q) is Validated ==> known_path(old(self).paths, q).state is Validated,
            paths_idle(old(self).paths, final(self).paths),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).rx_kept(*old(self)),
            ok ==> final(self).paths.has(path),
            Connection::rs_left(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK): only the path table and `rs` move: a new path's slot on `rs` (`rec_step_add_path`),
            // every known path's state kept.
            *final(self) == (Connection { paths: final(self).paths, rs: final(self).rs, ..*old(self) }),
            old(self).paths.has(path) || !ok ==> *final(self) == *old(self),
            // §8.1: a new path is not validated.
            ok && !old(self).paths.has(path) ==> !(final(self).paths.state_spec(path) is Validated),
            ok && !old(self).paths.has(path) ==> crate::api::recovery::rec_step_add_path(
                old(self).rs_view()->0, final(self).rs_view()->0, path_slot(path)),
            ok && !old(self).paths.has(path) ==> crate::api_spec::evict::rec_path_in(
                old(self).rs_view()->0, final(self).rs_view()->0, path),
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
            old(self).complete,
        ensures
            Connection::pns_kept(*final(self), *old(self)),
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
            !ok ==> no_slot(old(self).paths, path),
            // T4: a path added changes nothing a frame is judged by (frame_stop.rs).
            final(self).rxq() == old(self).rxq(),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && final(self).paths.state_spec(q) is Validated ==> known_path(old(self).paths, q).state is Validated,
            paths_idle(old(self).paths, final(self).paths),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).rx_kept(*old(self)),
            ok ==> final(self).paths.has(path),
            Connection::rs_left(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK): only the path table and `rs` move: a new path's slot on `rs` (`rec_step_add_path`),
            // every known path's state kept.
            *final(self) == (Connection { paths: final(self).paths, rs: final(self).rs, ..*old(self) }),
            !ok ==> *final(self) == *old(self),
            ok && !old(self).paths.has(path) ==> crate::api::recovery::rec_step_add_path(
                old(self).rs_view()->0, final(self).rs_view()->0, path_slot(path)),
            ok && !old(self).paths.has(path) ==> crate::api_spec::evict::rec_path_in(
                old(self).rs_view()->0, final(self).rs_view()->0, path),
            forall|q: PathId| q != path ==> #[trigger] final(self).paths.path(q) == old(self).paths.path(q),
            // §8.1: a new path is not validated.
            ok ==> !(final(self).paths.state_spec(path) is Validated),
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
        {
            let ghost r0 = self.rs;
            proof {
                reveal(parts::wf_pn);
                assert(!s0.paths.ids().contains(path));
                s1.paths.lemma_wf();
                assert(slots(s1.paths.ids()) =~= slots(s0.paths.ids()).push(path_slot(path)));
                assert(!self.rs.view().cc.contains_key(path_slot(path))) by {
                    crate::api_spec::evict::lemma_slots(s0.paths.ids());
                    if slots(s0.paths.ids()).contains(path_slot(path)) {
                        let q = choose|q: PathId| #[trigger] s0.paths.ids().contains(q) && path_slot(q) == path_slot(path);
                        assert(s0.paths.has(q));
                        assert(s1.paths.has(q)) by {
                            let j = choose|j: int| 0 <= j < s0.paths.ids().len() && s0.paths.ids()[j] == q;
                            assert(s1.paths.ids()[j] == q);
                        }
                        assert(s1.paths.has(path)) by {
                            assert(s1.paths.ids()[s0.paths.ids().len() as int] == path);
                        }
                    }
                }
                assert(self.rs.view().cc.dom().len() == s0.paths.ids().len());
            }
            self.rs.add_path_core(slot_of(path));
            proof {
                let r = self.rs;
                reveal(parts::wf_pn);
                reveal(rs_pend_of);
                assert(r.view().cc.dom().len() == r0.view().cc.dom().len() + 1);
                assert(s0.wf_pn());
                assert(s1.paths.ids() =~= s0.paths.ids().push(path));
                assert(r0 == s0.rs);
                assert(r.view().cc.dom().len() == s1.paths.ids().len());
                assert(r.wf());
                assert(r.view().space_gen == r0.view().space_gen);
                assert(r.store(PacketKind::Initial).next_pn_spec() == r0.store(PacketKind::Initial).next_pn_spec());
                assert(r.store(PacketKind::Handshake).next_pn_spec() == r0.store(PacketKind::Handshake).next_pn_spec());
                assert(r.store(PacketKind::OneRtt).next_pn_spec() == r0.store(PacketKind::OneRtt).next_pn_spec());
                assert forall|q: PathId| #[trigger] slots(s1.paths.ids()).contains(q) <==> r.view().cc.contains_key(q) by {
                    let n = s0.paths.ids().len() as int;
                    let (l0, l1) = (slots(s0.paths.ids()), slots(s1.paths.ids()));
                    assert(l1[n] == path_slot(path));
                    if l1.contains(q) {
                        let i = choose|i: int| 0 <= i < l1.len() && l1[i] == q;
                        if i < n {
                            assert(l0[i] == q);
                        }
                    }
                    if l0.contains(q) {
                        let j = choose|j: int| 0 <= j < n && l0[j] == q;
                        assert(l1[j] == q);
                    }
                    assert(r.view().cc.contains_key(q) == (q == path_slot(path) || r0.view().cc.contains_key(q)));
                }
                assert(rs_pend_of(r) == rs_pend_of(r0));
                assert(r.view().backlog == r0.view().backlog && r.view().teardown == r0.view().teardown);
            }
        }
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_pieces);
            reveal(rs_pend_of);
            assert(s0.wf_pn());
            assert(self.live_i == s0.live_i && self.live_h == s0.live_h);
            {
                let r = self.rs;
                let r0 = s0.rs;
                assert(r.wf());
                assert(r.view().cc.dom().len() == self.paths.ids().len());
                assert forall|q: PathId| #[trigger] slots(self.paths.ids()).contains(q) <==> r.view().cc.contains_key(q) by {}
                assert(r.view().space_gen == r0.view().space_gen);
                assert(r.store(PacketKind::Initial) == r0.store(PacketKind::Initial));
                assert(r.store(PacketKind::Handshake) == r0.store(PacketKind::Handshake));
                assert(r.store(PacketKind::OneRtt) == r0.store(PacketKind::OneRtt));
                assert(self.live_i ==> r.view().space_gen[crate::api::recovery::sp(PacketKind::Initial)] == 0);
                assert(self.live_h ==> r.view().space_gen[crate::api::recovery::sp(PacketKind::Handshake)] == 0);
            }
            assert(self.wf_pn());
            assert(self.wf_pieces());
            // QC6CUT6-R7: the new slot starts in epoch 0; every other path and slot as it was.
            assert(self.wf_epoch()) by {
                reveal(parts::wf_epoch);
                assert(s0.wf_epoch());
                let r = self.rs;
                let r0 = s0.rs;
                self.paths.lemma_wf();
                assert forall|q: PathId| #[trigger] self.paths.has(q) && r.view().cc.contains_key(path_slot(q))
                    implies r.view().cc[path_slot(q)].epoch <= epoch_cap(q, self.paths.state_spec(q) is Validated) by {
                    if q != path {
                        assert(self.paths.has(path)) by {
                            assert(self.paths.ids()[s0.paths.ids().len() as int] == path);
                        }
                        assert(s0.paths.has(q));
                        assert(r0.view().cc.contains_key(path_slot(q)));
                        assert(self.paths.path(q) == s0.paths.path(q));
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
                assert(s0.paths.ever(log[i].path));
            }
            lemma_log_sends_absent(log, path);
            assert(self.paths.has(path)) by {
                assert(self.paths.ids()[s0.paths.ids().len() as int] == path);
            }
            assert(self.wf_amp()) by {
                assert forall|q: PathId| #[trigger] self.paths.ever(q) implies amp_ok(
                    self.paths.amp_trace(q),
                ) && sent_entries(self.paths.amp_trace(q)) == log_sends(log, q)
                    && crate::api_spec::p6::resp_ok(log, self.paths.path(q), q) by {
                    assert(path_ok(self.paths.path(q)));
                    if q == path {
                        crate::api_spec::p6::lemma_resp_count_absent(log, path);
                        reveal(crate::api_spec::p6::resp_ok);
                        assert(self.paths.amp_trace(q) == Seq::<AmpEv>::empty());
                        assert(log_sends(log, q) =~= sent_entries(self.paths.amp_trace(q)));
                    } else {
                        assert(s0.paths.ever(q));
                    }
                }
            }
            assert(self.wf_log_paths()) by {
                assert forall|i: int| 0 <= i < log.len() implies #[trigger] self.paths.ever(log[i].path) by {
                    assert(s0.paths.ever(log[i].path));
                }
                assert forall|i: int| 0 <= i < log.len() implies super::hist::dgram_held(self.paths, #[trigger] log[i]) by {
                    assert(super::hist::dgram_held(s0.paths, log[i]));
                    assert forall|j: int| 0 <= j < log[i].packets.len() implies crate::api_spec::cid_hist::cid_held(self.paths, log[i].path,
                        (#[trigger] log[i].packets[j]).dcid) by {
                        assert(crate::api_spec::cid_hist::cid_held(s0.paths, log[i].path, log[i].packets[j].dcid));
                    }
                }
            }
            assert(self.wf_solo()) by { reveal(parts::wf_solo); }
            assert(self.wf_hist()) by {
                self.lemma_hist_same(s0);
            }
            assert(self.wf_dcids());
            assert(self.wf_parts()) by {
                assert(s0.paths.has(s0.hs_path));
            }
            // A new slot takes nothing out of flight and spends no allowance.
            crate::recovery::spaces::RecSpaces::lemma_burst_stores(s0.rs, self.rs);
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
            paths_idle(old(self).paths, final(self).paths),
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
            Connection::rs_left(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK): every path kept, and its state.
            final(self).paths.ids() == old(self).paths.ids(),
            forall|q: PathId| #[trigger] final(self).paths.state_spec(q) == old(self).paths.state_spec(q),
            Connection::dgram_frame(*old(self), *final(self)),
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
            // the datagram's PATH_CHALLENGEs may be owed one.
            final(self).slack(path),
    {
        proof { reveal(parts::wf_parts); reveal(Connection::dgram_frame); }
        let ghost s0 = *self;
        self.paths.on_recv(path, n);
        proof {
            assert(crate::api_spec::p6::resp_ok(s0.out_log@, s0.paths.path(path), path)) by {
                reveal(parts::wf_amp);
                assert(s0.wf_amp());
                assert(s0.paths.ever(path));
            }
            crate::api_spec::p6::lemma_resp_recv(s0.out_log@, s0.paths.path(path), self.paths.path(path), path, n as nat);
            self.lemma_path_event(s0, path, AmpEv::Recv(n as nat));
        }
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
            self.paths.path(id).responses == o.paths.path(id).responses,
            self.paths.path(id).dcid == o.paths.path(id).dcid,
            self.paths.path(id).peer_used == o.paths.path(id).peer_used,
            self.paths.path(id).dcids == o.paths.path(id).dcids,
            self.paths.path(id).peer_dcids == o.paths.path(id).peer_dcids,
            self.closed_spec() == o.closed_spec(),
            self.hs_path == o.hs_path,
            self.ids == o.ids,
            self.out_log@ == o.out_log@,
            self.peer_cids == o.peer_cids,
        ensures
            self.paths.has(id),
            self.wf_amp(),
            self.wf_log_paths(),
            self.wf_dcids(),
            self.wf_hist(),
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
            kept_but(a, b, id),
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
            kept_but(o.paths, self.paths, id),
            sent_entries(self.paths.amp_trace(id)) == sent_entries(o.paths.amp_trace(id)),
            // the trace kept or continued, and no response owed without the slack for its datagram.
            o.paths.has(id),
            o.paths.amp_trace(id).len() <= self.paths.amp_trace(id).len(),
            forall|i: int| 0 <= i < o.paths.amp_trace(id).len() ==> #[trigger] self.paths.amp_trace(id)[i]
                == o.paths.amp_trace(id)[i],
            self.paths.path(id).responses.len() == 0 || self.paths.path(id).responses.len()
                == o.paths.path(id).responses.len() || o.slack(id),
            self.out_log@ == o.out_log@,
            forall|c: Seq<u8>| #[trigger] o.paths.path(id).dcids.contains(c) ==> self.paths.path(id).dcids.contains(c),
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
            assert forall|q: PathId| #[trigger] self.paths.ever(q) implies amp_ok(
                self.paths.amp_trace(q),
            ) && sent_entries(self.paths.amp_trace(q)) == log_sends(self.out_log@, q)
                && crate::api_spec::p6::resp_ok(self.out_log@, self.paths.path(q), q) by {
                assert(path_ok(self.paths.path(q)));
                assert(o.paths.ever(q));
                if q == id {
                    crate::api_spec::p6::lemma_resp_edit(o.out_log@, o.paths.path(id), self.paths.path(id), id);
                }
            }
        }
        assert(self.wf_log_paths()) by {
            assert forall|i: int| 0 <= i < self.out_log@.len() implies #[trigger] self.paths.ever(self.out_log@[i].path) by {
                assert(o.paths.ever(self.out_log@[i].path));
            }
            assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_held(self.paths, #[trigger] self.out_log@[i]) by {
                super::hist::lemma_dgram_kept(o.paths, self.paths, id, self.out_log@[i]);
            }
        }
    }

    /// `self` is `o` with path `id` edited, its DCID and `peer_used` unchanged.
    pub(super) proof fn lemma_dcids_same(&self, o: Connection, id: PathId)
        requires
            o.wf_dcids(),
            o.wf_hist(),
            kept_but(o.paths, self.paths, id),
            self.paths.path(id).dcid == o.paths.path(id).dcid,
            self.paths.path(id).peer_used == o.paths.path(id).peer_used,
            self.paths.path(id).dcids == o.paths.path(id).dcids,
            self.paths.path(id).peer_dcids == o.paths.path(id).peer_dcids,
            self.closed_spec() == o.closed_spec(),
            self.hs_path == o.hs_path,
            self.ids == o.ids,
            self.peer_cids == o.peer_cids,
        ensures
            self.paths.has(id) == o.paths.has(id),
            self.wf_dcids(),
            self.wf_hist(),
    {
        self.lemma_hist_edit(o, id);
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
    /// acknowledged packet. `challenges`: the packet's PATH_CHALLENGE frames, counted by the caller.
    #[verifier::spinoff_prover]
    pub(super) fn gate_packet(&self, path: PathId, len: usize, p: &PlainPacket, challenges: usize, Tracked(bud): Tracked<&mut Budget>) -> (ok: bool)
        requires
            self.wf(),
            challenges == count_ch(p.frames@),
            old(bud).n() >= c_gate(),
        ensures
            old(bud).n() - final(bud).n() <= c_gate(),
            ok == self.gate_spec(path, len, p),
    {
        proof { reveal(parts::wf_parts); }
        let dcid = p.dcid.as_slice();
        let duplicate = match p.kind {
            PacketKind::Initial => {
                if len < MIN_INITIAL_DATAGRAM || !self.live_i || path != self.hs_path
                    || !self.ids.initial_scid_ok(p.scid.as_slice()) || !(eq_bytes(dcid, self.ids.odcid())
                    || self.local_cids.is_active(dcid, Tracked(bud))) {
                    return false;
                }
                self.recv_i.is_duplicate(p.pn, Tracked(bud))
            },
            PacketKind::Handshake => {
                if !self.live_h || path != self.hs_path || !self.local_cids.is_active(dcid, Tracked(bud)) {
                    return false;
                }
                self.recv_h.is_duplicate(p.pn, Tracked(bud))
            },
            PacketKind::OneRtt => {
                if !self.complete || !self.local_cids.is_active(dcid, Tracked(bud)) {
                    return false;
                }
                self.recv_1.is_duplicate(p.pn, Tracked(bud))
            },
        };
        let room = match self.paths.index(path) {
            Some(_) => self.paths.response_room(path),
            None => MAX_RESPONSES,
        };
        !duplicate && challenges <= room
    }

    /// Records packet `pn` of space `k` as received at `now`, so it can be acknowledged; `on_packet` calls it
    /// only after every frame returned `Ok` (P10).
    pub(super) fn record_packet(&mut self, k: PacketKind, pn: u64, eliciting: bool, now: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_rp_add(),
            old(self).wf(),
            old(self).settled(),
            !old(self).recv(k).is_duplicate_spec(pn),
            pn <= PN_MAX,
            now == old(self).now,
            old(self).live(k),
            !(old(self).phase_spec() is Closed),
            // RFC 9001 §4.9.1: a Handshake packet is recorded once the Initial space is discarded.
            k is Handshake ==> !old(self).live(PacketKind::Initial),
        ensures
            old(bud).n() - final(bud).n() <= c_rp_add(),
            final(self).wf(),
            final(self).pend@ == pend_empty(),
            final(self).owe@.len() == 0,
            // The first Handshake packet still owes the Initial space's discard (`initial_done`).
            !(k is Handshake) || !old(self).live_i ==> final(self).settled(),
            final(self).paths == old(self).paths,
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept(*old(self)),
            Connection::rs_left(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK): only the space's receive state and the idle timer move; `pn` joins the space's
            // received history (CACK-R1).
            *final(self) == (Connection { recv_i: final(self).recv_i, recv_h: final(self).recv_h, recv_1: final(self).recv_1, idle: final(self).idle, rx_open: Ghost(true), ..*old(self) }),
            forall|j: PacketKind| #[trigger] final(self).recv(j).received_pns() == if j == k {
                old(self).recv(k).received_pns().insert(pn)
            } else {
                old(self).recv(j).received_pns()
            },
            Connection::dgram_frame(*old(self), *final(self)),
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); reveal(Connection::dgram_frame); self.recv(k).lemma_wf(); self.recv(k).lemma_got_at(); }
        match k {
            PacketKind::Initial => self.recv_i.on_packet_b(pn, eliciting, now, Tracked(bud)),
            PacketKind::Handshake => self.recv_h.on_packet_b(pn, eliciting, now, Tracked(bud)),
            PacketKind::OneRtt => self.recv_1.on_packet_b(pn, eliciting, now, Tracked(bud)),
        }
        self.rx_open = Ghost(true);
        proof { self.lemma_acks_grew(*old(self)); }
        self.idle.on_packet_processed(now);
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
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            !old(self).rx_open_spec(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_dgram(crate::protect::plains_view(packets@)) + c_open(),
        ensures
            !final(self).rx_open_spec(),
            // What the datagram did (api_spec/frame_fx.rs).
            dgram_fx(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@)),
            Self::on_datagram_ensures_b(*old(self), *final(self), path, datagram_len, packets, error, now, rand),
            old(bud).n() - final(bud).n() <= c_dgram(crate::protect::plains_view(packets@)),
            // Nothing handed over: nothing freed, nothing done.
            packets@.len() == 0 && error is None ==> old(bud).n() - final(bud).n() <= 0,
            Connection::rs_left(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            // QS4-R2: the streams take a step (`conn_peer_step`), the peer limits kept.
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), one_rtt_frames(crate::protect::plains_view(packets@)), None),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
            // H34F-R14: the events appended weigh at most the packets' load.
            h3s_events_load(ev_pushed(old(self).view_spec().streams.events, final(self).view_spec().streams.events))
                <= plains_load(crate::protect::plains_view(packets@)),
            // The frame (G2).
            crate::api_spec::conn_step::frame_on_datagram(old(self).view_spec(), final(self).view_spec()),
            // N7 (COORD-R3): at most the datagram's path added.
            conn_paths_within(old(self).view_spec(), final(self).view_spec(), path),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            old(self).phase_spec() is Open && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && datagram_refused(old(self).out_log(), crate::protect::plains_view(packets@), error_code(error), c)),
            // Rule 6: an error whose packet passes the gate ends the connection (RFC 9000 §11).
            final(self).error_ends(path, datagram_len, crate::protect::plains_view(packets@), error),
            // N9: the CIDs issued are `rand`'s.
            conn_issued_by(old(self).view_spec(), final(self).view_spec(), rand_cids(rand@)),
            // §8.2.1: the challenges started carry `rand`'s data.
            conn_chals_by(old(self).view_spec(), final(self).view_spec(), rand_chals(rand@)),
            // §17.4: the spin bit is kept or drawn.
            conn_spin_by(old(self).view_spec(), final(self).view_spec(), rand_spin(rand@)),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            conn_frames_judged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@), error_code(error)),
            crate::rfc_conn::conn_rx_logged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, now, crate::protect::plains_view(packets@), error_code(error)),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost pv = crate::protect::plains_view(packets@);
            self.on_datagram_body_b(path, datagram_len, packets, error, now, rand, Tracked(bud));
            let ghost m = *self;
            proof { super::bridge::lemma_bridge_now_spec(); }
            let ghost l = crate::rfc_conn::lemma_rx_logged(o_rk.view_spec(), m.view_spec(), path, datagram_len, now, pv, error_code(error));
            self.rx_log = Ghost(l);
            self.rx_open = Ghost(false);
            proof {
                Connection::lemma_logged_acks(o_rk, m, *self);
                Connection::lemma_relogged(o_rk, m, *self, path);
                crate::api_spec::frame_fx::lemma_fx_relogged(o_rk.view_spec(), m.view_spec(), self.view_spec(), path, datagram_len, pv);
                Connection::lemma_conn_rx(*old(self), *self, one_rtt_frames(crate::protect::plains_view(packets@)));
                Connection::lemma_conn_rx_ended(*old(self), *self);
            }
        };
        proof {
            lemma_rs_kept_view(o_rk, *self);
            reveal(Connection::dgram_frame);
            Connection::lemma_issued_by_fields(o_rk, *self, rand_cids(rand@), rand_chals(rand@), rand_spin(rand@));
            lemma_rx_burst(o_rk.rs_view(), self.rs_view(), path, crate::protect::plains_view(packets@), self.now_spec(),
                o_rk.peer_ack_tp_spec(), self.rx_rec_req(o_rk, path));
        }
        r_rk
    }

    /// Once the datagram's packets are logged, the received histories are of logged packets again.
    proof fn lemma_logged_acks(o: Connection, m: Connection, c: Connection)
        requires
            o.wf(),
            !o.rx_open@,
            m.wf(),
            c == (Connection { rx_log: c.rx_log, rx_open: Ghost(false), ..m }),
            crate::rfc_acks::conn_got_in(o.view_spec()) ==> crate::rfc_acks::conn_got_in(c.view_spec()),
        ensures
            c.wf(),
    {
        super::bridge::lemma_bridge_recv();
        reveal(parts::wf_acks);
        reveal(Connection::recv);
        assert(o.wf_acks());
        assert(c.wf_acks());
    }

    /// The log is read by nothing the datagram's clauses are about.
    proof fn lemma_relogged(o: Connection, m: Connection, c: Connection, path: PathId)
        requires
            c == (Connection { rx_log: c.rx_log, rx_open: c.rx_open, ..m }),
        ensures
            m.pns_same(o) ==> c.pns_same(o),
            c.rx_rec_req(o, path) == m.rx_rec_req(o, path),
            forall|src: ISet<SpecFrame>| Connection::streams_rx(o, m, src) ==> #[trigger] Connection::streams_rx(o, c, src),
            forall|ps: Seq<SpecPlain>, took: Seq<bool>| #[trigger] m.dgram_took(o, path, ps, took) ==> c.dgram_took(o, path, ps, took),
    {
        assert forall|ps: Seq<SpecPlain>, took: Seq<bool>| #[trigger] m.dgram_took(o, path, ps, took) implies c.dgram_took(o, path, ps, took) by {
            reveal(Connection::dgram_took);
            assert(forall|k: PacketKind| #[trigger] c.recv(k) == m.recv(k));
        }
        assert(forall|q: PathId| #[trigger] c.is_home(q) == m.is_home(q));
        assert(m.stranded() ==> c.stranded());
        assert(c.phase_spec() == m.phase_spec() && c.close_spec() == m.close_spec());
        assert(Connection::rx_ended(o, m) ==> Connection::rx_ended(o, c));
        assert(Connection::no_revival(o, m) ==> Connection::no_revival(o, c));
        assert(c.events@ == m.events@ && c.streams == m.streams);
        assert(forall|k: PacketKind| c.sent(k) == m.sent(k));
        assert(forall|k: PacketKind| c.recv(k) == m.recv(k));
        let (a, b) = (c.rx_rec_req(o, path), m.rx_rec_req(o, path));
        assert(a.recorded =~= b.recorded);
        assert(a.validated =~= b.validated);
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
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_dgram(crate::protect::plains_view(packets@)) + c_open(),
        ensures
            // What the datagram did (api_spec/frame_fx.rs).
            dgram_fx(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@)),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).phase_spec() is Open ==> exists|took: Seq<bool>| took.len() == packets@.len() && #[trigger] final(self).dgram_took(*old(self), path, crate::protect::plains_view(packets@), took),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            // The pipeline half: each kind of frame's own cost (`rx_cost::c_frame`: the CRYPTO
            // stores' walks and inserts, the stream-layer frames' work, an ACK's ranges, a PATH_RESPONSE's reset), each
            // packet's gate and record (`c_record`: its new burst allowance, and a Handshake packet's discard), and once the
            // streams the datagram opens. The records an ACK acknowledges are reported by
            // `backlog_step`, one a call at `c_pump_rec`. Excluded, each a site of docs/rca/2026-11-12-cost-sweep.md owned by 9b4:
            // the path tables (Q17, Q18), the reset tokens' walks (Q26, Q27), the frame path's event
            // pushes (Q21), a close (`close_internal`, `close_on_error`; Class B). TLS's step is quictls's (D14, 9b5). The packets'
            // and frames' buffers it frees are charged here (`c_pdrop`, `c_dgfix`); their builders are the opening's (Q22-Q25).
            old(bud).n() - final(bud).n() <= c_dgram(crate::protect::plains_view(packets@)),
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
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(crate::protect::plains_view(packets@))),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            // G2: the datagram's frame.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == clock_after(old(self).now, now),
            // QC6-LIFT (CONN-ACK): the recovery's events, sound, in order and complete.
            rx_rec_steps(old(self).rs_view(), final(self).rs_view(), path, crate::protect::plains_view(packets@),
                final(self).now, old(self).peer_ack_tp_spec(), final(self).rx_rec_req(*old(self), path)),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            old(self).phase_spec() is Open && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && datagram_refused(old(self).out_log(), crate::protect::plains_view(packets@), error_code(error), c)),
            // Rule 6: an error whose packet passes the gate ends the connection (RFC 9000 §11).
            final(self).error_ends(path, datagram_len, crate::protect::plains_view(packets@), error),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            conn_frames_judged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@), error_code(error)),
    {
        let ghost pv = crate::protect::plains_view(packets@);
        proof {
            self.lemma_conn_open_debt();
        }
        // Everything handed over is freed in this call, on every path: charged once, here.
        if packets.len() > 0 || error.is_some() {
            tick_pdrop(&packets, Tracked(bud));
            tick(Tracked(bud), 27);
            proof {
                assert(c_dgfix() == 27);
            }
        }
        self.on_arrived_b(path, datagram_len, packets, error, now, rand, Tracked(bud));
    }

    /// `on_arrived_b` of a connection past closing (split from it for the rlimit): only the clock and the slices moved.
    #[verifier::spinoff_prover]
    proof fn lemma_not_arrived(o: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<u64>, rand: Seq<u8>)
        requires
            o.wf(),
            c.wf(),
            o.phase_spec() is Draining || o.phase_spec() is Closed,
            c == (Connection { now: c.now, chal_used: c.chal_used, ..o }),
            Connection::rs_left(o, c),
            Connection::n9_kept(o, c),
        ensures
            dgram_fx(o.view_spec(), c.view_spec(), path, len, ps),
            Connection::paths_within(o, c, path),
            Connection::streams_rx(o, c, one_rtt_frames(ps)),
            Connection::ev_load(o, c) == 0,
            Connection::dgram_frame(o, c),
            rx_rec_steps(o.rs_view(), c.rs_view(), path, ps, c.now, o.peer_ack_tp_spec(), c.rx_rec_req(o, path)),
            Connection::n9_from(o, c, rand_cids(rand), rand_chals(rand), rand_spin(rand)),
            conn_frames_judged(o.view_spec(), c.view_spec(), path, len, ps, err),
    {
        assert(conn_frames_judged(o.view_spec(), c.view_spec(), path, len, ps, err)) by {
            reveal(conn_frames_judged);
            super::bridge::lemma_bridge_phase_spec();
            super::bridge::lemma_bridge_recv();
        }
        Connection::lemma_ended_same(o, c);
        Connection::lemma_rx_cut(o, c);
        Connection::lemma_n9_trans(o, c, c, rand_cids(rand), rand_chals(rand), rand_spin(rand));
        reveal(Connection::dgram_frame);
        reveal(dgram_fx);
        let cx = RxCx { path, packets: ps, now: c.now, tp: o.peer_ack_tp_spec() };
        Connection::lemma_still_struct(o, c, path);
        Connection::lemma_work_still(o, c, cx);
        Connection::lemma_work_steps(o, c, Seq::<RxRecEv>::empty(), cx);
    }

    /// What `on_counted_b` did from `s`, over the count from `o` to `s` (split from `on_arrived_b` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_arrived(o: Connection, s: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<u64>, cx: RxCx, rand: Seq<u8>)
        requires
            o.wf(),
            s.wf(),
            c.wf(),
            s == (Connection { now: s.now, chal_used: s.chal_used, paths: s.paths, ..o }),
            s.paths.ids() == o.paths.ids(),
            s.paths.has(path) == o.paths.has(path),
            forall|q: PathId| #[trigger] s.paths.state_spec(q) == o.paths.state_spec(q),
            s.paths.path(path).responses == o.paths.path(path).responses,
            Connection::rs_left(o, s),
            s.amp_grew(o),
            Connection::n9_kept(o, s),
            !(o.phase_spec() is Draining) && !(o.phase_spec() is Closed),
            Connection::n9_from(s, c, rand_cids(rand), rand_chals(rand), rand_spin(rand)),
            conn_frames_judged(s.view_spec(), c.view_spec(), path, len, ps, err),
            s.phase_spec() is Open && ps.len() > 0 ==> c.phase_spec() is Closing || pkts_done(s.view_spec(), c.view_spec(), path, len, ps),
            ps.len() == 0 ==> c.streams == s.streams || c.streams is None,
            cx.path == path,
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(s, c, e, cx),
            Connection::streams_rx(s, c, one_rtt_frames(ps)),
            Connection::dgram_frame(s, c),
        ensures
            Connection::n9_from(o, c, rand_cids(rand), rand_chals(rand), rand_spin(rand)),
            conn_frames_judged(o.view_spec(), c.view_spec(), path, len, ps, err),
            rx_rec_steps(o.rs_view(), c.rs_view(), cx.path, cx.packets, cx.now, cx.tp, c.rx_rec_req(o, cx.path)),
            dgram_fx(o.view_spec(), c.view_spec(), path, len, ps),
            Connection::streams_rx(o, c, one_rtt_frames(ps)),
            Connection::ev_load(o, c) == Connection::ev_load(s, c),
            Connection::dgram_frame(o, c),
    {
        Connection::lemma_rx_cut(o, s);
        Connection::lemma_n9_trans(o, s, c, rand_cids(rand), rand_chals(rand), rand_spin(rand));
        Connection::lemma_arrived_judged(o, s, c, path, len, ps, err);
        Connection::lemma_work_arrive(o, s, c, cx);
        Connection::lemma_arrived_fx(o, s, c, path, len, ps);
        Connection::lemma_rx_trans(o, s, c, one_rtt_frames(ps));
        assert(Connection::dgram_frame(o, s)) by { reveal(Connection::dgram_frame); }
        Connection::lemma_dgram_frame_trans(o, s, c);
    }

    /// The frames judged from the state before the count (split from `on_arrived_b` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_arrived_judged(o: Connection, s: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<u64>)
        requires
            o.wf(),
            s == (Connection { now: s.now, chal_used: s.chal_used, paths: s.paths, ..o }),
            s.paths.ids() == o.paths.ids(),
            s.paths.has(path) == o.paths.has(path),
            forall|q: PathId| #[trigger] s.paths.state_spec(q) == o.paths.state_spec(q),
            s.paths.path(path).responses == o.paths.path(path).responses,
            conn_frames_judged(s.view_spec(), c.view_spec(), path, len, ps, err),
        ensures
            conn_frames_judged(o.view_spec(), c.view_spec(), path, len, ps, err),
    {
        assert forall|h: SpecPlain| #[trigger] s.view_spec().v_gate_spec(path, len, h) == o.view_spec().v_gate_spec(path, len, h) by {
            Connection::lemma_gate_same(o, s, path, len, h);
        }
        assert(Connection::got_no(o, s)) by { reveal(Connection::got_no); }
        Connection::lemma_judged_counted(o, s, c, path, len, ps, err);
    }

    /// `dgram_fx` over the count of the datagram, `o` to `s` (split from `on_arrived_b` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_arrived_fx(o: Connection, s: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>)
        requires
            o.wf(),
            c.wf(),
            s == (Connection { now: s.now, chal_used: s.chal_used, paths: s.paths, ..o }),
            s.paths.ids() == o.paths.ids(),
            forall|q: PathId| #[trigger] s.paths.state_spec(q) == o.paths.state_spec(q),
            s.phase_spec() is Open && ps.len() > 0 ==> c.phase_spec() is Closing || pkts_done(s.view_spec(), c.view_spec(), path, len, ps),
            ps.len() == 0 ==> c.streams == s.streams || c.streams is None,
            Connection::no_revival(s, c),
        ensures
            dgram_fx(o.view_spec(), c.view_spec(), path, len, ps),
    {
        reveal(dgram_fx);
        reveal(parts::wf_streams);
        assert(o.wf_streams() && c.wf_streams());
        assert forall|q: PathId| #[trigger] s.paths.has(q) implies o.paths.has(q) by {
            assert(s.paths.ids().contains(q));
        }
        assert(path_only(o.view_spec(), s.view_spec()));
        let v = c.view_spec();
        assert(SpecConn { rx_log: v.rx_log, ..v } == v);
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
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_plains(crate::protect::plains_view(packets@)) + c_gate() + old(self).open_debt() + c_open(),
        ensures
            // What the datagram did (api_spec/frame_fx.rs).
            dgram_fx(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@)),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).phase_spec() is Open ==> exists|took: Seq<bool>| took.len() == packets@.len() && #[trigger] final(self).dgram_took(*old(self), path, crate::protect::plains_view(packets@), took),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_plains(crate::protect::plains_view(packets@)) + c_gate() + old(self).open_debt(),
            packets@.len() == 0 ==> old(bud).n() - final(bud).n() <= c_gate(),
            packets@.len() == 0 && error is None ==> old(bud).n() <= final(bud).n(),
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
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(crate::protect::plains_view(packets@))),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            // G2: the datagram's frame.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == clock_after(old(self).now, now),
            // QC6-LIFT (CONN-ACK): the recovery's events, sound, in order and complete.
            rx_rec_steps(old(self).rs_view(), final(self).rs_view(), path, crate::protect::plains_view(packets@),
                final(self).now, old(self).peer_ack_tp_spec(), final(self).rx_rec_req(*old(self), path)),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            old(self).phase_spec() is Open && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && datagram_refused(old(self).out_log(), crate::protect::plains_view(packets@), error_code(error), c)),
            // Rule 6: an error whose packet passes the gate ends the connection (RFC 9000 §11).
            final(self).error_ends(path, datagram_len, crate::protect::plains_view(packets@), error),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            conn_frames_judged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@), error_code(error)),
    {
        hide(plain_wf);
        let ghost pv = crate::protect::plains_view(packets@);
        let known = match self.arrive(path, datagram_len, now) {
            Some(k) => k,
            None => {
                proof { Connection::lemma_not_arrived(*old(self), *self, path, datagram_len, pv, error_code(error), rand@); }
                return;
            },
        };
        let ghost sc = *self;
        let ghost g = plains_crypto(crate::protect::plains_view(packets@));
        proof {
            assert(forall|h: PlainPacket| sc.gate_spec(path, datagram_len, &h) == old(self).gate_spec(path, datagram_len, &h));
            Connection::lemma_room_kept(*old(self), sc, 0, g, g);
        }
        let ghost cx = RxCx { path, packets: pv, now: sc.now, tp: sc.peer_ack_tp_spec() };
        self.on_counted_b(path, datagram_len, known, packets, error, rand, Tracked(bud), Ghost(cx));
        proof {
            Connection::lemma_arrived(*old(self), sc, *self, path, datagram_len, pv, error_code(error), cx, rand@);
            if self.phase_spec() is Open {
                let took = choose|took: Seq<bool>| took.len() == packets@.len() && #[trigger] self.dgram_took(sc, path, pv, took);
                assert forall|k: PacketKind| #[trigger] sc.recv(k).received_pns() == old(self).recv(k).received_pns() by {
                    assert(sc.recv(k) == old(self).recv(k));
                }
                assert(old(self).paths.wf()) by { reveal(parts::wf_parts); }
                Connection::lemma_rx_cut(*old(self), sc);
                Connection::lemma_quiet_streams(*old(self), sc, SpecFrame::Ping);
                Connection::lemma_took_arrive(*old(self), sc, *self, path, pv, took);
            }
            Connection::lemma_dgram_post(*old(self), sc, *self, path, datagram_len as nat, known, g);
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
            cx.tp == old(self).peer_ack_tp_spec(),
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            !(old(self).phase_spec() is Draining) && !(old(self).phase_spec() is Closed),
            known == old(self).paths.has(path),
            known ==> old(self).slack(path),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_plains(crate::protect::plains_view(packets@)) + c_gate() + old(self).open_debt() + c_open(),
        ensures
            // No packet: no frame, so the streams are kept or closed.
            packets@.len() == 0 ==> final(self).streams == old(self).streams || final(self).streams is None,
            // What the packets did (api_spec/frame_fx.rs).
            old(self).phase_spec() is Open && packets@.len() > 0 ==> final(self).phase_spec() is Closing || pkts_done(old(self).view_spec(),
                final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@)),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).phase_spec() is Open ==> exists|took: Seq<bool>| took.len() == packets@.len() && #[trigger] final(self).dgram_took(*old(self), path, crate::protect::plains_view(packets@), took),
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
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_plains(crate::protect::plains_view(packets@)) + c_gate() + old(self).open_debt(),
            packets@.len() == 0 ==> old(bud).n() - final(bud).n() <= c_gate(),
            packets@.len() == 0 && error is None ==> old(bud).n() <= final(bud).n(),
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the datagram's recovery events.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(*old(self), *final(self), e, cx),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            old(self).phase_spec() is Open && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && datagram_refused(old(self).out_log(), crate::protect::plains_view(packets@), error_code(error), c)),
            // Rule 6: an error whose packet passes the gate ends the connection (RFC 9000 §11).
            final(self).error_ends(path, datagram_len, crate::protect::plains_view(packets@), error),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            conn_frames_judged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@), error_code(error)),
    {
        proof {
            reveal(parts::wf_streams);
            reveal(parts::wf_parts);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_still_struct(*self, *self, path);
            Connection::lemma_work_still(*self, *self, cx);
            super::bridge::lemma_bridge_phase_spec();
            super::bridge::lemma_bridge_recv();
            reveal(conn_frames_judged);
            Connection::lemma_took_nil(*self, path, cx.packets);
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

    //= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
    //# Errors that result in the connection being unusable, such as an
    //# obvious violation of protocol semantics or corruption of state that
    //# affects an entire connection, MUST be signaled using a
    //# CONNECTION_CLOSE frame (Section 19.19).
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
            cx.tp == old(self).peer_ack_tp_spec(),
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            old(self).phase_spec() is Open,
            packets@.len() > 0 || error is Some,
            // §12.2: the first packet's DCID, even if the gate drops that packet.
            packets@.len() > 0 ==> first@ == packets@[0].dcid@,
            packets@.len() == 0 ==> (error matches Some((_, h)) && first@ == h.dcid@),
            known == old(self).paths.has(path),
            known ==> old(self).slack(path),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_plains(crate::protect::plains_view(packets@)) + c_gate() + old(self).open_debt() + c_open(),
        ensures
            // No packet: no frame, so the streams are kept or closed.
            packets@.len() == 0 ==> final(self).streams == old(self).streams || final(self).streams is None,
            // What the packets did (api_spec/frame_fx.rs).
            old(self).phase_spec() is Open && packets@.len() > 0 ==> final(self).phase_spec() is Closing || pkts_done(old(self).view_spec(),
                final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@)),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).phase_spec() is Open ==> exists|took: Seq<bool>| took.len() == packets@.len() && #[trigger] final(self).dgram_took(*old(self), path, crate::protect::plains_view(packets@), took),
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
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_plains(crate::protect::plains_view(packets@)) + c_gate() + old(self).open_debt(),
            packets@.len() == 0 ==> old(bud).n() - final(bud).n() <= c_gate(),
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the datagram's recovery events.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(*old(self), *final(self), e, cx),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            old(self).phase_spec() is Open && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && datagram_refused(old(self).out_log(), crate::protect::plains_view(packets@), error_code(error), c)),
            // Rule 6: an error whose packet passes the gate ends the connection (RFC 9000 §11).
            final(self).error_ends(path, datagram_len, crate::protect::plains_view(packets@), error),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            conn_frames_judged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@), error_code(error)),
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
            Connection::lemma_took_nil(s1, path, cx.packets);
        }
        let ghost mut evs: Seq<RxRecEv> = Seq::empty();
        let ghost mut dn: int = 0;
        let ghost mut m = *self;
        let ghost mut mr: Option<bool> = None;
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
                None => {
                    proof {
                        Connection::lemma_dgram_judged(s1, *self, *self, path, datagram_len, cx.packets, r, error_code(error));
                        if self.phase_spec() is Closing {
                            lemma_datagram_refused_err(s1.out_log(), cx.packets, error_code(error), (self.close_spec()->0).1);
                        }
                    }
                    return
                },
            }
            proof {
                evs = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_dgram_upto(s1, *self, e, cx, np as int);
                dn = np as int;
                m = *self;
                mr = r;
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
            self.close_on_error(path, datagram_len, first.as_slice(), known, code, &h, Ghost(cx), Tracked(bud));
            proof {
                let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_add_work(b4, *self, e, cx);
                if self.phase_spec() is Closing {
                    lemma_datagram_refused(s1.out_log(), cx.packets, Some(code), 0, code);
                }
                Connection::lemma_dgram_frame_keys(s1, b4);
                Connection::lemma_dupto_add(s1, b4, *self, evs, e2, cx, dn);
                Connection::lemma_got_no(b4, *self, e2, cx);
                evs = evs + e2;
                Connection::lemma_dgram_frame_trans(s1, b4, *self);
                Connection::lemma_rx_cut(b4, *self);
                Connection::lemma_rx_trans(s1, b4, *self, one_rtt_frames(cx.packets));
                self.lemma_grew_trans(b4, s1);
                Connection::lemma_crypto_kept_g_trans(s1, b4, *self, g, 0);
            }
        }
        proof {
            if self.recv_i == m.recv_i && self.recv_h == m.recv_h && self.recv_1 == m.recv_1 {
                assert(Connection::got_no(m, *self)) by { reveal(Connection::got_no); reveal(Connection::recv); }
            }
            if np > 0 {
                Connection::lemma_dgram_judged(s1, m, *self, path, datagram_len, cx.packets, mr, error_code(error));
            } else {
                Connection::lemma_dgram_empty(s1, *self, path, datagram_len, cx.packets, error_code(error));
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
            packets@.len() > 0 && first@ == packets@[0].dcid@,
            cx.packets == crate::protect::plains_view(packets@),
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            known ==> old(self).slack(path),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(bud).n() >= c_plains(crate::protect::plains_view(packets@)) + old(self).open_debt() + c_open(),
        ensures
            // What the packets did (api_spec/frame_fx.rs).
            final(self).phase_spec() is Closing || pkts_done(old(self).view_spec(), final(self).view_spec(), path, datagram_len,
                crate::protect::plains_view(packets@)),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).phase_spec() is Open ==> exists|took: Seq<bool>| took.len() == packets@.len() && #[trigger] final(self).dgram_took(*old(self), path, crate::protect::plains_view(packets@), took),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            final(self).crypto_kept_g(*old(self), plains_crypto(crate::protect::plains_view(packets@))),
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_plains(crate::protect::plains_view(packets@)) + old(self).open_debt(),
            packets@.len() == 0 ==> old(bud).n() <= final(bud).n(),
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(cx.packets)),
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            r is None ==> exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(*old(self), *final(self), e, cx),
            r is None && final(self).phase_spec() is Open ==> !final(self).paths.has(path),
            r matches Some(kn) ==> kn == final(self).paths.has(path) && final(self).phase_spec() is Open,
            r is Some ==> exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_dgram_upto(*old(self), *final(self), e, cx,
                packets@.len() as int),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && datagram_refused(old(self).out_log(), crate::protect::plains_view(packets@), None, c)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            Connection::pkts_judged(*old(self), *final(self), path, datagram_len, first@, crate::protect::plains_view(packets@), r),
    {
        hide(plain_wf);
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
        let ghost mut took: Seq<bool> = Seq::empty();
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            Connection::lemma_took_nil(*self, path, cx.packets);
        }
        let ghost ps = packets@;
        proof {
            assert(crate::protect::plains_view(ps).take(0) =~= Seq::<SpecPlain>::empty());
            lemma_pkts_fx_nil(s1.view_spec(), path, datagram_len, first@);
            lemma_packets_none(s1.view_spec(), path, datagram_len, first@, crate::protect::plains_view(ps));
        }
        for p in it: packets
            invariant
                pkts_fx(s1.view_spec(), self.view_spec(), path, datagram_len, first@, crate::protect::plains_view(ps).take(it.index() as int)),
                ps.len() > 0 && first@ == crate::protect::plains_view(ps)[0].dcid,
                Connection::rx_dgram_upto(s1, *self, evs, cx, it.index() as int),
                packets_run(s1.view_spec(), path, datagram_len, first@, crate::protect::plains_view(ps).take(it.index() as int), self.view_spec()),
                self.dgram_took(s1, path, cx.packets, took),
                took.len() == it.index(),
                self.peer_tp == s1.peer_tp,
                self.hs_path == s1.hs_path,
                cx.packets == crate::protect::plains_view(ps),
                cx.path == path,
                cx.now == now,
                cx.tp == s1.peer_ack_tp_spec(),
                Connection::dgram_frame(s1, *self),
                Connection::paths_within(s1, *self, path),
                self.now == s1.now,
                now == s1.now,
                Connection::streams_rx(s1, *self, one_rtt_frames(cx.packets)),
                Connection::ev_load(s1, *self) <= plains_load(crate::protect::plains_view(ps).take(it.index() as int)),
                Connection::rs_left(*old(self), *self),
                it.seq() == ps,
                g == plains_crypto(crate::protect::plains_view(ps)),
                self.wf(),
                self.settled(),
                self.out_log() == old(self).out_log(),
                known == self.paths.has(path),
                known ==> self.slack(path),
                self.phase_spec() is Open,
                self.amp_grew(s1),
                self.crypto_kept_g(s1, plains_crypto(crate::protect::plains_view(ps).take(it.index() as int))),
                b0 == old(bud).n(),
                b0 >= c_plains(crate::protect::plains_view(ps)) + s1.open_debt() + c_open(),
                it.index() == 0 ==> bud.n() == b0,
                b0 + self.open_debt() <= bud.n() + c_plains(crate::protect::plains_view(ps).take(it.index() as int)) + s1.open_debt(),
                s1 == *old(self),
                forall|j: int| 0 <= j < it.seq().len() ==> plain_wf(#[trigger] it.seq()[j]@),
                s1.crypto_room(g),
                Connection::n9_from(s1, *self, rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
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
            proof {
                lemma_c_plains_take(crate::protect::plains_view(ps), i);
                lemma_c_plains_take(crate::protect::plains_view(ps), i + 1);
                Connection::lemma_room_kept(s1, *self, plains_crypto(crate::protect::plains_view(ps).take(i)), frames_crypto(pv.frames), g);
            }
            let r = self.on_counted_one_b(path, datagram_len, known, first, p, now, rand, Tracked(bud), Ghost(cx), Ghost(i));
            proof {
                Connection::lemma_pkts_turn(s1, b, *self, path, datagram_len, first@, crate::protect::plains_view(ps), i, r);
                Connection::lemma_n9_trans(s1, b, *self, rand_cids(rand@), rand_chals(rand@), rand_spin(rand@));
                if !(self.phase_spec() is Closing) {
                    lemma_pkts_fx_push(s1.view_spec(), b.view_spec(), self.view_spec(), path, datagram_len, first@,
                        crate::protect::plains_view(ps).take(i), pv);
                    assert(crate::protect::plains_view(ps).take(i).push(pv) =~= crate::protect::plains_view(ps).take(i + 1));
                }
                Connection::lemma_dgram_frame_trans(s1, b, *self);
                Connection::lemma_dgram_frame_keys(b, *self);
                let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(b, *self, e, cx, i);
                Connection::lemma_dupto_step(s1, b, *self, evs, e2, cx, i);
                evs = evs + e2;
                if self.phase_spec() is Open {
                    let t = choose|t: bool| #[trigger] Connection::packet_took(b, *self, path, pv, t);
                    Connection::lemma_took_step(s1, b, *self, path, cx.packets, took, t);
                    took = took.push(t);
                }
                Connection::lemma_rx_trans(s1, b, *self, one_rtt_frames(cx.packets));
                self.lemma_grew_trans(b, s1);
                Connection::lemma_crypto_kept_g_trans(s1, b, *self, plains_crypto(crate::protect::plains_view(ps).take(i)), frames_crypto(pv.frames));
                Connection::lemma_crypto_kept_g_mono(*self, s1, plains_crypto(crate::protect::plains_view(ps).take(i + 1)), g);
            }
            match r {
                Some(kn) => known = kn,
                None => {
                    proof {
                        Connection::lemma_dupto_work(s1, *self, evs, cx, i + 1);
                        if !(self.phase_spec() is Closing) {
                            lemma_pkts_done(s1.view_spec(), self.view_spec(), path, datagram_len, crate::protect::plains_view(ps), i + 1);
                        }
                        if self.phase_spec() is Open {
                            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
                            Connection::lemma_took_pad(s1, *self, path, cx.packets, took);
                        }
                        if self.phase_spec() is Closing {
                            lemma_datagram_refused(s1.out_log(), crate::protect::plains_view(ps), None, i, (self.close_spec()->0).1);
                        }
                    }
                    return None;
                },
            }
        }
        proof {
            assert(crate::protect::plains_view(ps).take(ps.len() as int) =~= crate::protect::plains_view(ps));
            lemma_pkts_done(s1.view_spec(), self.view_spec(), path, datagram_len, crate::protect::plains_view(ps), ps.len() as int);
            Connection::lemma_pkts_all(s1, *self, path, datagram_len, first@, crate::protect::plains_view(ps), Some(known));
        }
        Some(known)
    }

    /// `s` is `o` with the packet's path in the table: admitted by `e` and the datagram counted, or there before.
    #[verifier::opaque]
    pub(super) open(super) spec fn admitted(o: Connection, s: Connection, e: Seq<RxRecEv>, cx: RxCx) -> bool {
        &&& o.wf() && o.phase_spec() is Open
        &&& s == (Connection { paths: s.paths, rs: s.rs, ..o })
        &&& Connection::pns_kept(s, o)
        &&& Connection::paths_within(o, s, cx.path)
        &&& s.amp_grew(o)
        &&& s.crypto_kept_g(o, 0)
        &&& Connection::dgram_frame(o, s)
        &&& Connection::rx_add_work(o, s, e, cx)
        &&& Connection::rs_left(o, s)
        &&& Connection::n9_kept(o, s)
        &&& path_only(o.view_spec(), s.view_spec())
        &&& s.rxq() == o.rxq()
        &&& s.hs_path == o.hs_path
        &&& forall|p: SpecPlain| #[trigger] Connection::packet_took(o, s, cx.path, p, false)
    }

    /// `on_admitted_b`'s ensures but for the charge: `s` the admitted state, `m` after the packet's frames, `c` after the
    /// close an error makes.
    #[verifier::spinoff_prover]
    proof fn lemma_admitted_ran(o: Connection, s: Connection, m: Connection, c: Connection, path: PathId, datagram_len: usize, first: Seq<u8>, p: PlainPacket, now: u64, rand: Seq<u8>, cx: RxCx, i: int, e_add: Seq<RxRecEv>, x: Result<(), u64>, r: Option<bool>)
        requires
            x is Ok,
            0 <= i < cx.packets.len(),
            cx.packets[i] == p@,
            cx.path == path,
            p@.dcid == first,
            o.gate_spec(path, datagram_len, &p),
            o.view_spec().v_gate_spec(path, datagram_len, p@),
            Connection::admitted(o, s, e_add, cx),
            s.wf() && s.slack(path) && s.paths.has(path),
            m.wf() && m.settled() && c.wf() && c.settled(),
            x is Ok ==> packet_fx(s.view_spec(), m.view_spec(), path, p@),
            m.amp_grew(s),
            m.out_log() == s.out_log(),
            m.paths.has(path),
            m.paths.ids() == s.paths.ids(),
            m.crypto_kept_g(s, frames_crypto(p@.frames)),
            Connection::rw_kept(s, m),
            x is Ok ==> m.burst_live(),
            Connection::streams_rx(s, m, one_rtt_frames(cx.packets)),
            Connection::ev_load(s, m) <= plain_load(p@),
            Connection::dgram_frame(s, m),
            m.now == s.now,
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_packet_work(s, m, e, cx, i),
            m.close_carried(x),
            x is Err ==> m.phase_spec() is Open || m.phase_spec() is Closing,
            x matches Err(q) ==> packet_refused(s.out_log(), p@, q),
            Connection::n9_from(s, m, rand_cids(rand), rand_chals(rand), rand_spin(rand)),
            Connection::packet_judged(s, m, p@, x),
            x is Ok ==> c == m,
            x matches Err(q) ==> {
                &&& c == (Connection { now: c.now, lc: c.lc, streams: c.streams, dead: c.dead, ..m })
                &&& c.now == m.now
                &&& c.crypto_same(m)
                &&& c.streams is None
                &&& Connection::rs_kept(m, c)
                &&& c.phase_spec() is Closing
                &&& m.phase_spec() is Open ==> c.close_spec() == Some((false, q, Seq::<u8>::empty()))
                &&& !(m.phase_spec() is Open) ==> c.close_spec() == m.close_spec()
            },
            r == if x is Ok && m.phase_spec() is Open { Some(true) } else { None },
        ensures
            // What the packet did (api_spec/frame_fx.rs).
            c.phase_spec() is Closing || one_fx(o.view_spec(), c.view_spec(), path, datagram_len, first, p@),
            r is None && c.phase_spec() is Open ==> !c.paths.has(path) && no_slot(c.paths, path),
            c.wf(),
            c.settled(),
            c.out_log() == o.out_log(),
            c.amp_grew(o),
            c.crypto_kept_g(o, frames_crypto(p@.frames)),
            r matches Some(kn) ==> c.phase_spec() is Open && kn == c.paths.has(path)
                && (kn ==> c.slack(path)),
            Connection::paths_within(o, c, path),
            // The packet's (`on_packet`).
            Connection::rs_left(o, c),
            Connection::streams_rx(o, c, one_rtt_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(o, c) <= plain_load(p@),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(o, c),
            c.now == o.now,
            // QC6-LIFT (CONN-ACK): the packet's recovery events, after its path's admission.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, c, e, cx, i),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            // Stopped with the connection open only for a path not held (§9: at `MAX_PATHS`).
            r is None && c.phase_spec() is Open ==> !c.paths.has(path),
            r is None && c.phase_spec() is Closing ==> (c.close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && packet_refused(o.out_log(), p@, c)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(o, c, rand_cids(rand), rand_chals(rand), rand_spin(rand)),
    {
        hide(none_validated);
        hide(Connection::amp_grew);
        hide(Connection::paths_within);
        hide(Connection::crypto_kept_g);
        hide(Connection::streams_rx);
        hide(Connection::ev_load);
        hide(Connection::wf);
        hide(Connection::close_carried);
        hide(Connection::slack);
        let g = frames_crypto(p@.frames);
        let e1 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_packet_work(s, m, e, cx, i);
        Connection::lemma_one_then(o, s, m, path, g, e_add, e1, cx, i, rand_cids(rand), rand_chals(rand), rand_spin(rand));
        Connection::lemma_admitted_end(o, s, m, c, path, cx, i, e_add, x);
        Connection::lemma_admitted_fx(o, s, m, path, datagram_len, first, cx, i, e_add);
        if m.phase_spec() is Open {
            Connection::lemma_admitted_slack(s, m, path);
        }
    }

    /// `lemma_admitted_ran` for a packet refused, the connection then closed.
    #[verifier::spinoff_prover]
    proof fn lemma_admitted_err(o: Connection, s: Connection, m: Connection, c: Connection, path: PathId, datagram_len: usize, first: Seq<u8>, p: PlainPacket, now: u64, rand: Seq<u8>, cx: RxCx, i: int, e_add: Seq<RxRecEv>, x: Result<(), u64>, r: Option<bool>)
        requires
            x is Err,
            0 <= i < cx.packets.len(),
            cx.packets[i] == p@,
            cx.path == path,
            p@.dcid == first,
            o.gate_spec(path, datagram_len, &p),
            o.view_spec().v_gate_spec(path, datagram_len, p@),
            Connection::admitted(o, s, e_add, cx),
            s.wf() && s.slack(path) && s.paths.has(path),
            m.wf() && m.settled() && c.wf() && c.settled(),
            x is Ok ==> packet_fx(s.view_spec(), m.view_spec(), path, p@),
            m.amp_grew(s),
            m.out_log() == s.out_log(),
            m.paths.has(path),
            m.paths.ids() == s.paths.ids(),
            m.crypto_kept_g(s, frames_crypto(p@.frames)),
            Connection::rw_kept(s, m),
            x is Ok ==> m.burst_live(),
            Connection::streams_rx(s, m, one_rtt_frames(cx.packets)),
            Connection::ev_load(s, m) <= plain_load(p@),
            Connection::dgram_frame(s, m),
            m.now == s.now,
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_packet_work(s, m, e, cx, i),
            m.close_carried(x),
            x is Err ==> m.phase_spec() is Open || m.phase_spec() is Closing,
            x matches Err(q) ==> packet_refused(s.out_log(), p@, q),
            Connection::n9_from(s, m, rand_cids(rand), rand_chals(rand), rand_spin(rand)),
            Connection::packet_judged(s, m, p@, x),
            x is Ok ==> c == m,
            x matches Err(q) ==> {
                &&& c == (Connection { now: c.now, lc: c.lc, streams: c.streams, dead: c.dead, ..m })
                &&& c.now == m.now
                &&& c.crypto_same(m)
                &&& c.streams is None
                &&& Connection::rs_kept(m, c)
                &&& c.phase_spec() is Closing
                &&& m.phase_spec() is Open ==> c.close_spec() == Some((false, q, Seq::<u8>::empty()))
                &&& !(m.phase_spec() is Open) ==> c.close_spec() == m.close_spec()
            },
            r == if x is Ok && m.phase_spec() is Open { Some(true) } else { None },
        ensures
            // What the packet did (api_spec/frame_fx.rs).
            c.phase_spec() is Closing || one_fx(o.view_spec(), c.view_spec(), path, datagram_len, first, p@),
            r is None && c.phase_spec() is Open ==> !c.paths.has(path) && no_slot(c.paths, path),
            c.wf(),
            c.settled(),
            c.out_log() == o.out_log(),
            c.amp_grew(o),
            c.crypto_kept_g(o, frames_crypto(p@.frames)),
            r matches Some(kn) ==> c.phase_spec() is Open && kn == c.paths.has(path)
                && (kn ==> c.slack(path)),
            Connection::paths_within(o, c, path),
            // The packet's (`on_packet`).
            Connection::rs_left(o, c),
            Connection::streams_rx(o, c, one_rtt_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(o, c) <= plain_load(p@),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(o, c),
            c.now == o.now,
            // QC6-LIFT (CONN-ACK): the packet's recovery events, after its path's admission.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, c, e, cx, i),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            // Stopped with the connection open only for a path not held (§9: at `MAX_PATHS`).
            r is None && c.phase_spec() is Open ==> !c.paths.has(path),
            r is None && c.phase_spec() is Closing ==> (c.close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && packet_refused(o.out_log(), p@, c)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(o, c, rand_cids(rand), rand_chals(rand), rand_spin(rand)),
    {
        hide(none_validated);
        hide(Connection::amp_grew);
        hide(Connection::paths_within);
        hide(Connection::crypto_kept_g);
        hide(Connection::streams_rx);
        hide(Connection::ev_load);
        hide(Connection::wf);
        hide(Connection::close_carried);
        hide(Connection::slack);
        let g = frames_crypto(p@.frames);
        let e1 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_packet_work(s, m, e, cx, i);
        Connection::lemma_one_then(o, s, m, path, g, e_add, e1, cx, i, rand_cids(rand), rand_chals(rand), rand_spin(rand));
        Connection::lemma_admitted_end(o, s, m, c, path, cx, i, e_add, x);
        Connection::lemma_counted_closed(o, m, c, e_add + e1, path, g, cx, i);
    }

    /// The path keeps its room (split from `lemma_admitted_ran` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_admitted_slack(s: Connection, m: Connection, path: PathId)
        requires
            s.wf(),
            m.wf(),
            s.slack(path),
            s.paths.has(path),
            m.paths.ids() == s.paths.ids(),
            m.amp_grew(s),
            m.out_log() == s.out_log(),
        ensures
            m.slack(path),
    {
        m.lemma_slack_kept(s, path);
    }

    /// The close, if the packet made one, is the RFC's (split from `lemma_admitted_ran` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_admitted_end(o: Connection, s: Connection, m: Connection, c: Connection, path: PathId, cx: RxCx, i: int, e_add: Seq<RxRecEv>, x: Result<(), u64>)
        requires
            Connection::admitted(o, s, e_add, cx),
            m.close_carried(x),
            x is Err ==> m.phase_spec() is Open || m.phase_spec() is Closing,
            x matches Err(q) ==> packet_refused(s.out_log(), cx.packets[i], q),
            x is Ok ==> c == m,
            x matches Err(q) ==> {
                &&& m.phase_spec() is Open ==> c.close_spec() == Some((false, q, Seq::<u8>::empty()))
                &&& !(m.phase_spec() is Open) ==> c.close_spec() == m.close_spec()
            },
        ensures
            c.phase_spec() is Closing ==> (c.close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && packet_refused(o.out_log(), cx.packets[i], c)),
    {
        assert(s.out_log() == o.out_log()) by { reveal(Connection::admitted); }
    }

    /// What the packet did, from before its path's admission (split from `lemma_admitted_ran` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_admitted_fx(o: Connection, s: Connection, m: Connection, path: PathId, datagram_len: usize, first: Seq<u8>, cx: RxCx, i: int, e_add: Seq<RxRecEv>)
        requires
            Connection::admitted(o, s, e_add, cx),
            cx.packets[i].dcid == first,
            o.view_spec().v_gate_spec(path, datagram_len, cx.packets[i]),
            packet_fx(s.view_spec(), m.view_spec(), path, cx.packets[i]),
        ensures
            one_fx(o.view_spec(), m.view_spec(), path, datagram_len, first, cx.packets[i]),
    {
        assert(path_only(o.view_spec(), s.view_spec())) by { reveal(Connection::admitted); }
        lemma_one_fx(o.view_spec(), s.view_spec(), m.view_spec(), path, datagram_len, first, cx.packets[i]);
    }

    /// The path's admission takes no frame, so the packet's step from `s` is one from `o`.
    #[verifier::spinoff_prover]
    proof fn lemma_admitted_then(o: Connection, s: Connection, m: Connection, path: PathId, cx: RxCx, i: int, e_add: Seq<RxRecEv>)
        requires
            Connection::admitted(o, s, e_add, cx),
            cx.path == path,
            m.amp_grew(s),
            Connection::packet_took(s, m, path, cx.packets[i], true),
        ensures
            Connection::packet_took(o, m, path, cx.packets[i], true),
    {
        reveal(Connection::admitted);
        Connection::lemma_admit_took(o, s, m, path, cx.packets[i], true);
    }

    /// `lemma_admitted_ran`'s last clause, the frames judged.
    #[verifier::spinoff_prover]
    proof fn lemma_admitted_judged(o: Connection, s: Connection, m: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, p: PlainPacket, cx: RxCx, i: int, e_add: Seq<RxRecEv>, x: Result<(), u64>, r: Option<bool>)
        requires
            cx.packets[i] == p@,
            p@.dcid == first,
            o.gate_spec(path, len, &p),
            Connection::admitted(o, s, e_add, cx),
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, c, e, cx, i),
            m.close_carried(x),
            x is Err ==> m.phase_spec() is Open || m.phase_spec() is Closing,
            Connection::dgram_frame(o, c),
            c.now == o.now,
            Connection::packet_judged(s, m, p@, x),
            x is Ok ==> c == m,
            x matches Err(q) ==> {
                &&& c.phase_spec() is Closing
                &&& m.phase_spec() is Open ==> c.close_spec() == Some((false, q, Seq::<u8>::empty()))
                &&& !(m.phase_spec() is Open) ==> c.close_spec() == m.close_spec()
            },
            r == if x is Ok && m.phase_spec() is Open { Some(true) } else { None },
        ensures
            Connection::one_judged(o, c, path, len, first, p@, r),
    {
        assert(s.rxq() == o.rxq()) by { reveal(Connection::admitted); }
        let e = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, c, e, cx, i);
        Connection::lemma_one_got(o, s, m, c, path, len, first, p, x, r, e, cx, i);
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
    //# Errors that result in the connection being unusable, such as an
    //# obvious violation of protocol semantics or corruption of state that
    //# affects an entire connection, MUST be signaled using a
    //# CONNECTION_CLOSE frame (Section 19.19).
    /// `on_taken_b` once the path is held (split from it for the rlimit): the packet's frames, and a close for one in error.
    #[verifier::spinoff_prover]
    pub(super) fn on_admitted_b(
        &mut self,
        path: PathId,
        datagram_len: usize,
        Ghost(first): Ghost<Seq<u8>>,
        p: PlainPacket,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        Ghost(o): Ghost<Connection>,
        Ghost(e_add): Ghost<Seq<RxRecEv>>,
    ) -> (r: Option<bool>)
        requires
            0 <= i < cx.packets.len(),
            cx.packets[i] == p@,
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            Connection::admitted(o, *old(self), e_add, cx),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            old(self).slack(path),
            plain_wf(p@),
            old(self).crypto_room(frames_crypto(p@.frames)),
            old(bud).n() >= p@.frames.len() + c_frames(p@.frames) + c_record(p.kind) + old(self).open_debt() + c_open(),
            p@.dcid == first,
            o.gate_spec(path, datagram_len, &p),
            o.view_spec().v_gate_spec(path, datagram_len, p@),
            !old(self).recv(p.kind).is_duplicate_spec(p.pn),
            p.kind is OneRtt ==> old(self).complete,
            old(self).live(p.kind),
        ensures
            // What the packet did (api_spec/frame_fx.rs).
            final(self).phase_spec() is Closing || one_fx(o.view_spec(), final(self).view_spec(), path, datagram_len, first, p@),
            r is None && final(self).phase_spec() is Open ==> !final(self).paths.has(path) && no_slot(final(self).paths, path),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == o.out_log(),
            final(self).amp_grew(o),
            final(self).crypto_kept_g(o, frames_crypto(p@.frames)),
            r matches Some(kn) ==> final(self).phase_spec() is Open && kn == final(self).paths.has(path)
                && (kn ==> final(self).slack(path)),
            Connection::paths_within(o, *final(self), path),
            // The packet's (`on_packet`).
            old(bud).n() + final(self).open_debt() <= final(bud).n() + p@.frames.len() + c_frames(p@.frames) + c_record(p.kind) + old(self).open_debt(),
            Connection::rs_left(o, *final(self)),
            Connection::streams_rx(o, *final(self), one_rtt_frames(cx.packets)),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).phase_spec() is Open ==> exists|t: bool| #[trigger] Connection::packet_took(o, *final(self), path, p@, t),
            // H34F-R14.
            Connection::ev_load(o, *final(self)) <= plain_load(p@),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(o, *final(self)),
            final(self).now == o.now,
            // QC6-LIFT (CONN-ACK): the packet's recovery events, after its path's admission.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, *final(self), e, cx, i),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            // Stopped with the connection open only for a path not held (§9: at `MAX_PATHS`).
            r is None && final(self).phase_spec() is Open ==> !final(self).paths.has(path),
            r is None && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && packet_refused(o.out_log(), p@, c)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(o, *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            Connection::one_judged(o, *final(self), path, datagram_len, first, p@, r),
    {
        hide(plain_wf);
        hide(Connection::amp_grew);
        let ghost p0 = p;
        let ghost s = *self;
        //= https://www.rfc-editor.org/rfc/rfc9000#section-5.2
        //# An
        //# endpoint MUST generate a connection error if processing the contents
        //# of these packets prior to discovering an error, or fully revert any
        //# changes made during that processing.
        let r = self.on_packet_b(path, p, now, rand, Tracked(bud), Ghost(cx), Ghost(i));
        let ghost m = *self;
        if let Err(c) = r {
            self.close_internal(c);
            proof {
                Connection::lemma_admitted_err(o, s, m, *self, path, datagram_len, first, p0, now, rand@, cx, i, e_add, r, None);
                Connection::lemma_admitted_judged(o, s, m, *self, path, datagram_len, first, p0, cx, i, e_add, r, None);
            }
            return None;
        }
        proof {
            if m.phase_spec() is Open {
                Connection::lemma_admitted_then(o, s, m, path, cx, i, e_add);
            }
        }
        // CONNECTION_CLOSE, or a closed connection.
        let res = if matches!(self.lc.phase(), Phase::Open) { Some(true) } else { None };
        proof {
            Connection::lemma_admitted_ran(o, s, m, *self, path, datagram_len, first, p0, now, rand@, cx, i, e_add, r, res);
            Connection::lemma_admitted_judged(o, s, m, *self, path, datagram_len, first, p0, cx, i, e_add, r, res);
        }
        res
    }

    /// `on_counted_one_b` for a packet the gate let through (split from it for the rlimit): its path admitted if it is new,
    /// then its frames, and a close for a frame in error.
    #[verifier::spinoff_prover]
    pub(super) fn on_taken_b(
        &mut self,
        path: PathId,
        datagram_len: usize,
        known: bool,
        Ghost(first): Ghost<Seq<u8>>,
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
            cx.tp == old(self).peer_ack_tp_spec(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            known ==> old(self).slack(path),
            plain_wf(p@),
            old(self).crypto_room(frames_crypto(p@.frames)),
            old(bud).n() >= p@.frames.len() + c_frames(p@.frames) + c_record(p.kind) + old(self).open_debt() + c_open(),
            // The gate let it through (§5.2, §12.2).
            p@.dcid == first,
            old(self).gate_spec(path, datagram_len, &p),
            old(self).view_spec().v_gate_spec(path, datagram_len, p@),
            !old(self).recv(p.kind).is_duplicate_spec(p.pn),
            p.kind is OneRtt ==> old(self).complete,
            old(self).live(p.kind),
        ensures
            // What the packet did (api_spec/frame_fx.rs).
            final(self).phase_spec() is Closing || one_fx(old(self).view_spec(), final(self).view_spec(), path, datagram_len, first, p@),
            r is None && final(self).phase_spec() is Open ==> !final(self).paths.has(path) && no_slot(final(self).paths, path),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            final(self).crypto_kept_g(*old(self), frames_crypto(p@.frames)),
            r matches Some(kn) ==> final(self).phase_spec() is Open && kn == final(self).paths.has(path)
                && (kn ==> final(self).slack(path)),
            Connection::paths_within(*old(self), *final(self), path),
            // The packet's (`on_packet`).
            old(bud).n() + final(self).open_debt() <= final(bud).n() + p@.frames.len() + c_frames(p@.frames) + c_record(p.kind) + old(self).open_debt(),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).phase_spec() is Open ==> exists|t: bool| #[trigger] Connection::packet_took(*old(self), *final(self), path, p@, t),
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plain_load(p@),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the packet's recovery events, after its path's admission.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(*old(self), *final(self), e, cx, i),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            // Stopped with the connection open only for a path not held (§9: at `MAX_PATHS`).
            r is None && final(self).phase_spec() is Open ==> !final(self).paths.has(path),
            r is None && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && packet_refused(old(self).out_log(), p@, c)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            Connection::one_judged(*old(self), *final(self), path, datagram_len, first, p@, r),
    {
        hide(plain_wf);
        hide(none_validated);
        hide(Connection::amp_grew);
        hide(Connection::paths_within);
        let ghost g = frames_crypto(p@.frames);
        proof {
            self.lemma_grew_same(*self);
            Connection::lemma_rx_cut(*old(self), *self);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_still_struct(*self, *self, path);
            Connection::lemma_add_nil(*self, cx);
            assert(Connection::paths_within(*self, *self, path)) by { reveal(Connection::paths_within); }
        }
        let ghost mut e_add: Seq<RxRecEv> = Seq::empty();
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            Connection::lemma_took_nil(*self, path, cx.packets);
        }
        if !known {
            // §9: at `MAX_PATHS` the datagram is dropped uncounted; §8.1: else the whole datagram is counted,
            // including packets the gate already dropped.
            proof { self.lemma_solo(path); }
            let ok = self.admit_count(path, datagram_len as u64, Ghost(cx));
            if !ok {
                proof {
                    Connection::lemma_one_refused(*old(self), path, datagram_len, first, p);
                    Connection::lemma_rx_cut(*old(self), *self);
                    Connection::lemma_one_still(*old(self), *self, cx, i);
                    lemma_one_fx_still(self.view_spec(), path, datagram_len, first, cx.packets[i]);
                    Connection::lemma_quiet_streams(*old(self), *self, SpecFrame::Ping);
                    Connection::lemma_admitted_took(*old(self), *self, path, cx.packets[i]);
                }
                return None;
            }
            proof { e_add = seq![RxRecEv::AddPath(path)]; }
        }
        proof {
            assert(path_only(old(self).view_spec(), self.view_spec())) by {
                if *self == *old(self) {
                    reveal(none_validated);
                }
            }
            Connection::lemma_dgram_frame_keys(*old(self), *self);
            Connection::lemma_crypto_kept_g_refl(*old(self), 0);
            Connection::lemma_room_kept(*old(self), *self, 0, g, g);
            if !known {
                Connection::lemma_rx_cut(*old(self), *self);
                Connection::lemma_quiet_streams(*old(self), *self, SpecFrame::Ping);
                assert forall|p: SpecPlain| #[trigger] Connection::packet_took(*old(self), *self, path, p, false) by {
                    Connection::lemma_admitted_took(*old(self), *self, path, p);
                }
            }
            assert(Connection::admitted(*old(self), *self, e_add, cx)) by { reveal(Connection::admitted); }
        }
        self.on_admitted_b(path, datagram_len, Ghost(first), p, now, rand, Tracked(bud), Ghost(cx), Ghost(i), Ghost(*old(self)), Ghost(e_add))
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
    //# Errors that result in the connection being unusable, such as an
    //# obvious violation of protocol semantics or corruption of state that
    //# affects an entire connection, MUST be signaled using a
    //# CONNECTION_CLOSE frame (Section 19.19).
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
            cx.tp == old(self).peer_ack_tp_spec(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            known ==> old(self).slack(path),
            plain_wf(p@),
            old(self).crypto_room(frames_crypto(p@.frames)),
            old(bud).n() >= c_plain(p@) + old(self).open_debt() + c_open(),
        ensures
            // What the packet did (api_spec/frame_fx.rs).
            final(self).phase_spec() is Closing || one_fx(old(self).view_spec(), final(self).view_spec(), path, datagram_len, first@, p@),
            r is None && final(self).phase_spec() is Open ==> !final(self).paths.has(path) && no_slot(final(self).paths, path),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).phase_spec() is Open ==> exists|t: bool| #[trigger] Connection::packet_took(*old(self), *final(self), path, p@, t),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            final(self).crypto_kept_g(*old(self), frames_crypto(p@.frames)),
            r matches Some(kn) ==> final(self).phase_spec() is Open && kn == final(self).paths.has(path)
                && (kn ==> final(self).slack(path)),
            Connection::paths_within(*old(self), *final(self), path),
            // The packet's (`on_packet`).
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_plain(p@) + old(self).open_debt(),
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plain_load(p@),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the packet's recovery events, after its path's admission.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(*old(self), *final(self), e, cx, i),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            // Stopped with the connection open only for a path not held (§9: at `MAX_PATHS`).
            r is None && final(self).phase_spec() is Open ==> !final(self).paths.has(path),
            r is None && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && packet_refused(old(self).out_log(), p@, c)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            Connection::one_judged(*old(self), *final(self), path, datagram_len, first@, p@, r),
    {
        hide(plain_wf);
        proof {
            self.lemma_grew_same(*self);
            Connection::lemma_rx_cut(*old(self), *self);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_still_struct(*self, *self, path);
            Connection::lemma_one_still(*self, *self, cx, i);
            Connection::lemma_add_nil(*self, cx);
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            Connection::lemma_took_nil(*self, path, cx.packets);
            assert(Connection::packet_took(*self, *self, path, p@, false));
        }
        proof {
            self.lemma_gate_view(path, datagram_len, &p);
        }
        // §12.2: a packet with another DCID is ignored.
        tick(Tracked(bud), 1);
        if eq_bytes(p.dcid.as_slice(), first) && {
            let (_, _, ch) = scan_frames_b(p.frames.as_slice(), Tracked(bud));
            self.gate_packet(path, datagram_len, &p, ch, Tracked(bud))
        } {
            return self.on_taken_b(path, datagram_len, known, Ghost(first@), p, now, rand, Tracked(bud), Ghost(cx), Ghost(i));
        }
        proof { lemma_one_fx_still(self.view_spec(), path, datagram_len, first@, cx.packets[i]); }
        proof { Connection::lemma_one_dropped(*old(self), path, datagram_len, first@, p, known); }
        Some(known)
    }

    #[verifier::spinoff_prover]
    pub(super) fn validate_hs_path_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).pend@ == pend_empty(),
            old(self).owe@.len() == 0,
            old(bud).n() >= c_disc(),
        ensures
            final(self).local_cids == old(self).local_cids,
            final(self).peer_cids == old(self).peer_cids,
            paths_took(old(self).paths, final(self).paths, old(self).hs_path, old(self).hs_path, Seq::empty()),
            forall|p: PathId| #[trigger] paths_took(old(self).paths, final(self).paths, old(self).hs_path, p, Seq::empty()),
            // C8: no close here (docs/design/rfcq-verus.md).
            final(self).lc == old(self).lc,
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).peer_used_kept(*old(self)),
            final(self).crypto_kept(*old(self)),
            old(bud).n() - final(bud).n() <= c_disc(),
            Connection::rs_left(*old(self), *final(self)),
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
            final(self).recv_h == old(self).recv_h,
            final(self).live_h == old(self).live_h,
            old(self).live(PacketKind::Initial) ==> crate::api::recovery::rec_step_discard(
                old(self).rs_view()->0, final(self).rs_view()->0, PacketKind::Initial, old(self).rs.store(PacketKind::Initial).ents().len()),
            !old(self).live(PacketKind::Initial) ==> final(self).rs == old(self).rs,
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
            // T4: only the Initial level's judge moves (frame_stop.rs).
            packet_settles(PacketKind::Handshake, old(self).rxq(), final(self).rxq()),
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
            assert(self.paths == s1.paths);
            assert forall|p: PathId| #[trigger] paths_took(s0.paths, self.paths, s0.hs_path, p, Seq::empty()) by {
                lemma_took_idle(s0.paths, self.paths, s0.hs_path, p);
            }
            assert(s1.rs == s0.rs && s1.live_i == s0.live_i && s1.recv_i == s0.recv_i && s1.now == s0.now);
            assert(self.rs.store(PacketKind::Initial).next_pn_spec() == s1.rs.store(PacketKind::Initial).next_pn_spec());
            assert(self.rs.store(PacketKind::Handshake).next_pn_spec() == s1.rs.store(PacketKind::Handshake).next_pn_spec());
            assert(self.rs.store(PacketKind::OneRtt).next_pn_spec() == s1.rs.store(PacketKind::OneRtt).next_pn_spec());
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
    //# A packet MUST NOT be acknowledged until packet protection has been
    //# successfully removed and all frames contained in the packet have been
    //# processed.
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
            cx.tp == old(self).peer_ack_tp_spec(),
            cx.packets[i] == p@,
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            old(self).slack(path),
            plain_wf(p@),
            !old(self).recv(p.kind).is_duplicate_spec(p.pn),
            p.kind is OneRtt ==> old(self).complete,
            old(self).live(p.kind),
            old(self).crypto_room(frames_crypto(p@.frames)),
            old(bud).n() >= p@.frames.len() + c_frames(p@.frames) + c_record(p.kind) + old(self).open_debt() + c_open(),
        ensures
            // Its frames processed, then its record (api_spec/frame_fx.rs).
            r is Ok ==> packet_fx(old(self).view_spec(), final(self).view_spec(), path, p@),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            r is Ok && final(self).phase_spec() is Open ==> Connection::packet_took(*old(self), *final(self), path, p@, true),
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
            old(bud).n() + final(self).open_debt() <= final(bud).n() + p@.frames.len() + c_frames(p@.frames) + c_record(p.kind) + old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            // RFC 9002 §7.7: a packet processed opened a new allowance; one that failed closes the connection.
            r is Ok ==> final(self).burst_live(),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plain_load(p@),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the packet's recovery events.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_packet_work(*old(self), *final(self), e, cx, i),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            r is Err ==> final(self).phase_spec() is Open || final(self).phase_spec() is Closing,
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            r matches Err(c) ==> packet_refused(old(self).out_log(), p@, c),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            Connection::packet_judged(*old(self), *final(self), p@, r),
    {
        let ghost g = frames_crypto(p@.frames);
        let k = p.kind;
        let pn = p.pn;
        let dcid = p.dcid;
        let frames = p.frames;
        let (eliciting, non_probing, _) = scan_frames_b(frames.as_slice(), Tracked(bud));
        let f = self.on_frames_b(k, path, dcid.as_slice(), frames, now, rand, Tracked(bud), Ghost(cx), Ghost(i));
        let ghost s1 = *self;
        let ghost e1 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(*old(self), s1, e, cx, i, f is Ok);
        proof {
            Connection::lemma_packet_frames(*old(self), s1, e1, cx, i, f is Ok);
            Connection::lemma_dgram_frame_keys(*old(self), s1);
        }
        if f.is_err() {
            proof { Connection::lemma_packet_judged(*old(self), s1, s1, p@, f, f); }
            return f;
        }
        if !matches!(self.lc.phase(), Phase::Open) {
            proof { lemma_packet_fx(old(self).view_spec(), s1.view_spec(), self.view_spec(), path, p@); }
            proof { Connection::lemma_packet_judged(*old(self), s1, s1, p@, f, Ok(())); }
            return Ok(());
        }
        proof { reveal(parts::wf_parts); s1.recv(k).lemma_wf(); }
        self.after_frames_b(k, path, pn, dcid.as_slice(), eliciting, non_probing, now, rand, Tracked(bud), Ghost(cx), Ghost(i));
        proof {
            Connection::lemma_packet_judged(*old(self), s1, *self, p@, f, Ok(()));
            let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(s1, *self, e, cx, i);
            lemma_packet_fx(old(self).view_spec(), s1.view_spec(), self.view_spec(), path, p@);
            Connection::lemma_packet_cat(*old(self), s1, *self, e1, e2, cx, i);
            Connection::lemma_rx_cut(s1, *self);
            Connection::lemma_rx_trans(*old(self), s1, *self, one_rtt_frames(cx.packets));
            Connection::lemma_crypto_kept_g_trans(*old(self), s1, *self, g, 0);
            Connection::lemma_dgram_frame_trans(*old(self), s1, *self);
            assert forall|j: PacketKind| #[trigger] s1.recv(j) == old(self).recv(j) by {}
            assert(!old(self).recv(k).received_pns().contains(pn)) by {
                old(self).recv(k).lemma_wf();
                reveal(parts::wf_parts);
            }
            Connection::lemma_quiet_streams(s1, *self, SpecFrame::Ping);
            Connection::lemma_packet_took(*old(self), s1, *self, path, cx.packets[i]);
        }
        Ok(())
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
    //# Senders MUST either use pacing or limit such bursts.
    /// A new burst allowance on `rs` (docs/design/burst-allowance.md): `on_datagram` calls it for a packet recorded,
    /// `on_timeout` for a due timer. O(1).
    #[verifier::spinoff_prover]
    pub(super) fn burst_reset_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= crate::api::cost::x_rec(0),
        ensures
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            final(self).wf(),
            crate::api::recovery::rec_step_burst_reset(old(self).rs_view()->0, final(self).rs_view()->0),
            Connection::pns_kept(*final(self), *old(self)),
            Connection::rs_left(*old(self), *final(self)),
            final(self).burst_live(),
            old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
    {
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
        let ghost c0 = *self;
        self.rs.burst_reset_b(Tracked(bud));
        proof {
            assert forall|k: PacketKind| #[trigger] self.rs.store(k).ents() == c0.rs.store(k).ents() by {}
            super::sizes::lemma_rs_sub_eq(c0.rs, self.rs);
            super::sizes::lemma_sizes_ok_sub(c0.out_log@, c0.rs, self.rs);
            Connection::lemma_rs_conn(c0, *self);
        }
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
            0 <= i < cx.packets.len(),
            cx.path == path,
            cx.packets[i].kind == k,
            cx.packets[i].pn == pn,
            old(self).wf(),
            old(self).settled(),
            old(self).paths.has(path),
            !old(self).recv(k).is_duplicate_spec(pn),
            // The space is live, so `pn` is new to its history too (§12.3).
            old(self).live(k),
            old(self).phase_spec() is Open,
            now == old(self).now,
            pn <= PN_MAX,
            dcid@.len() <= MAX_CID_LEN,
            old(bud).n() >= c_record(k),
        ensures
            // The record, and nothing the frames did undone (api_spec/frame_fx.rs).
            packet_recorded(old(self).view_spec(), final(self).view_spec(), cx.packets[i]),
            paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, Seq::empty()),
            forall|j: PacketKind| #[trigger] final(self).recv(j).received_pns() == if j == k {
                old(self).recv(j).received_pns().insert(pn)
            } else {
                old(self).recv(j).received_pns()
            },
            // C8: no close here (docs/design/rfcq-verus.md).
            final(self).lc == old(self).lc,
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths.has(path),
            final(self).paths.path(path).peer_used == Some(dcid@),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).crypto_kept(*old(self)),
            old(bud).n() - final(bud).n() <= c_record(k),
            Connection::rs_left(*old(self), *final(self)),
            final(self).burst_live(),
            Connection::streams_cut(*old(self), *final(self)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the record's events (the new burst allowance, the Initial discard).
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(*old(self), *final(self), e, cx, i),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
            // T4: what the next packet is judged by (frame_stop.rs).
            packet_settles(k, old(self).rxq(), final(self).rxq()),
    {
        proof {
            reveal(parts::wf_parts);
            self.recv(k).lemma_wf();
            lemma_marks_refl(self.peer_cids);
            crate::api::cost::lemma_rec_cost_values();
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_crypto_kept_g_refl(*self, 0);
            self.lemma_grew_same(*self);
            Connection::lemma_quiet_took(*self, *self, path, SpecFrame::Ping);
        }
        //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
        //# Handshake packet and a server MUST discard Initial keys when it first
        //# successfully processes a Handshake packet.
        // `live_i` too: the discard is owed however the path was validated.
        if matches!(k, PacketKind::Handshake) && (self.live_i || !matches!(self.paths.state(self.hs_path), PathState::Validated)) {
            self.validate_hs_path_b(Tracked(bud));
        }
        let ghost s00 = *self;
        proof { assert(packet_settles(k, old(self).rxq(), s00.rxq())); }
        self.record_packet(k, pn, eliciting, now, Tracked(bud));
        let ghost s01 = *self;
        self.burst_reset_b(Tracked(bud));
        let ghost s1 = *self;
        proof {
            assert(s1.rs.store(PacketKind::Initial).next_pn_spec() == s01.rs.store(PacketKind::Initial).next_pn_spec());
            assert(s1.rs.store(PacketKind::Handshake).next_pn_spec() == s01.rs.store(PacketKind::Handshake).next_pn_spec());
            assert(s1.rs.store(PacketKind::OneRtt).next_pn_spec() == s01.rs.store(PacketKind::OneRtt).next_pn_spec());
            assert(s1.rxq() == s00.rxq());
        }
        proof {
            Connection::lemma_fixed_frame(s01, s1);
            Connection::lemma_dgram_frame_trans(*old(self), s00, s01);
            Connection::lemma_dgram_frame_trans(*old(self), s01, s1);
            Connection::lemma_dgram_frame_keys(*old(self), s1);
            Connection::lemma_crypto_kept_g_trans(*old(self), s00, s01, 0, 0);
            Connection::lemma_crypto_kept_g_trans(*old(self), s01, s1, 0, 0);
            assert forall|j: PacketKind| #[trigger] s1.recv(j).received_pns() == if j == k {
                old(self).recv(j).received_pns().insert(pn)
            } else {
                old(self).recv(j).received_pns()
            } by {
                assert(s1.recv(j) == s01.recv(j));
                assert(s00.recv(j).received_pns() == old(self).recv(j).received_pns());
            }
            Connection::lemma_after_record(*old(self), s00, s1, cx, i);
            s1.lemma_grew_same(s00);
            s1.lemma_grew_trans(s00, *old(self));
        }
        let ghost ev = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(*old(self), s1, e, cx, i);
        self.note_peer_used(path, dcid, Tracked(bud));
        let ghost s2 = *self;
        proof {
            s2.lemma_grew_trans(s1, *old(self));
            Connection::lemma_crypto_kept_g_trans(*old(self), s1, s2, 0, 0);
            Connection::lemma_fixed_frame(s1, s2);
            Connection::lemma_dgram_frame_trans(*old(self), s1, s2);
            Connection::lemma_still_quiet(s1, s2, path, 0);
            Connection::lemma_after_still(*old(self), s1, s2, ev, cx, i);
            assert(paths_took(old(self).paths, s1.paths, old(self).hs_path, path, Seq::empty()));
            Connection::lemma_quiet_took(s1, s2, path, SpecFrame::Ping);
            lemma_took_cat(old(self).paths, s1.paths, s2.paths, old(self).hs_path, path, Seq::empty(), Seq::empty());
            assert(Seq::<SpecFrame>::empty() + Seq::<SpecFrame>::empty() =~= Seq::<SpecFrame>::empty());
            assert forall|j: PacketKind| #[trigger] s2.recv(j) == s1.recv(j) by {}
        }
        match k {
            PacketKind::OneRtt => {
                self.after_one_rtt(path, non_probing, pn, now, rand, Tracked(bud));
                proof {
                    Connection::lemma_fixed_frame(s2, *self);
                    Connection::lemma_dgram_frame_trans(*old(self), s2, *self);
                    Connection::lemma_still_quiet(s2, *self, path, 0);
                    Connection::lemma_after_still(*old(self), s2, *self, ev, cx, i);
                    self.lemma_grew_trans(s2, *old(self));
                    Connection::lemma_crypto_kept_g_trans(*old(self), s2, *self, 0, 0);
                    Connection::lemma_quiet_took(s2, *self, path, SpecFrame::Ping);
                    lemma_took_cat(old(self).paths, s2.paths, self.paths, old(self).hs_path, path, Seq::empty(), Seq::empty());
                    assert forall|j: PacketKind| #[trigger] self.recv(j) == s2.recv(j) by {}
                }
            },
            PacketKind::Initial | PacketKind::Handshake => {},
        }
        proof {
            reveal(packet_recorded);
            assert forall|q: PathId| #[trigger] old(self).paths.has(q) && self.paths.state_spec(q) is Validated
                && !(old(self).paths.state_spec(q) is Validated) implies k is Handshake && q == old(self).hs_path by {
                if !(k is Handshake && q == old(self).hs_path) {
                    assert(s00.paths.state_spec(q) == old(self).paths.state_spec(q));
                    assert(s1.paths.state_spec(q) == s00.paths.state_spec(q));
                    assert(s2.paths.has(q));
                    assert(!(s2.paths.state_spec(q) is Validated));
                }
            }
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(self.view_spec(), k);
            let (vm, vb) = (old(self).view_spec(), self.view_spec());
            assert(vb.lc.lc == vm.lc.lc);
            assert(vb.streams.streams == vm.streams.streams);
            assert(vb.streams.events == vm.streams.events);
            assert(vb.cids.local_cids == vm.cids.local_cids);
            assert(marks_only(vm.cids.peer_cids, vb.cids.peer_cids));
            crate::api_spec::frame_fx::lemma_marks_ids(vm.cids.peer_cids, vb.cids.peer_cids);
            assert(self.recv(k).received_pns().contains(pn));
            assert(vb.v_recv(k).received_pns().contains(pn));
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
            cx.tp == old(self).peer_ack_tp_spec(),
            cx.packets[i].frames == frames_view(frames@),
            cx.packets[i].kind == k,
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            old(self).slack(path),
            old(self).crypto_room(frames_crypto(frames_view(frames@))),
            frames_received(frames_view(frames@), k),
            dcid@.len() <= MAX_CID_LEN,
            k is OneRtt ==> old(self).complete,
            old(self).live(k),
            old(bud).n() >= c_frames(frames_view(frames@)) + old(self).open_debt() + c_open(),
        ensures
            // Every frame of the packet was processed, in order (api_spec/frame_fx.rs).
            r is Ok ==> frames_done(old(self).view_spec(), final(self).view_spec(), path, dcid@, frames_view(frames@)),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            r is Ok && final(self).phase_spec() is Open ==> paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, frames_view(frames@)),
            r is Ok && final(self).phase_spec() is Open ==> streams_took(old(self).streams, final(self).streams, frames_view(frames@)),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).frames_kept_g(*old(self), frames_crypto(frames_view(frames@))),
            r matches Err(c) ==> c <= VARINT_MAX,
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_frames(frames_view(frames@)) + old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= frames_load(frames_view(frames@)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frames' recovery events; all of them when every frame ran.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(*old(self), *final(self), e, cx, i, r is Ok),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            r is Err ==> final(self).phase_spec() is Open || final(self).phase_spec() is Closing,
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            r matches Err(c) ==> packet_refused(old(self).out_log(), cx.packets[i], c),
            // T4: each frame's verdict, in order, up to the first that ends the connection (frame_stop.rs).
            Connection::frames_judged(*old(self), *final(self), k, dcid@, frames_view(frames@), r),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
    {
        let ghost fs = frames@;
        let ghost b0 = bud.n();
        proof {
            assert(frames_view(fs).take(0) =~= Seq::<SpecFrame>::empty());
            Connection::lemma_rx_cut(*old(self), *self);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_upto_nil(*self, cx, i);
            lemma_frames_fx_nil(self.view_spec(), path, dcid@);
            lemma_frames_none(self.rxq(), k, dcid@, frames_view(fs));
            reveal(parts::wf_parts);
            Connection::lemma_frames_took_nil(*self, path, frames_view(fs));
        }
        let ghost mut evs: Seq<RxRecEv> = Seq::empty();
        for f in it: frames
            invariant
                frames_fx(old(self).view_spec(), self.view_spec(), path, dcid@, frames_view(fs).take(it.index() as int)),
                Connection::rx_frames_upto(*old(self), *self, evs, cx, i, it.index() as int),
                frames_run(old(self).rxq(), k, dcid@, frames_view(fs).take(it.index() as int), self.rxq()),
                Connection::frames_took(*old(self), *self, path, frames_view(fs), it.index() as int),
                old(self).paths.has(path),
                old(self).slack(path),
                self.peer_tp == old(self).peer_tp,
                self.hs_path == old(self).hs_path,
                0 <= i < cx.packets.len(),
                cx.packets[i].frames == frames_view(fs),
                cx.packets[i].kind == k,
                cx.path == path,
                cx.now == now,
                now == old(self).now,
                cx.tp == old(self).peer_ack_tp_spec(),
                Connection::dgram_frame(*old(self), *self),
                self.now == old(self).now,
                Connection::streams_rx(*old(self), *self, one_rtt_frames(cx.packets)),
                Connection::ev_load(*old(self), *self) <= frames_load(frames_view(fs).take(it.index() as int)),
                Connection::rw_kept(*old(self), *self),
                self.amp_grew(*old(self)),
                self.wf(),
                self.settled(),
                self.frames_kept_g(*old(self), frames_crypto(frames_view(fs).take(it.index() as int))),
                old(self).crypto_room(frames_crypto(frames_view(fs))),
                b0 == old(bud).n(),
                b0 >= c_frames(frames_view(fs)) + old(self).open_debt() + c_open(),
                b0 + self.open_debt() <= bud.n() + c_frames(frames_view(fs).take(it.index() as int)) + old(self).open_debt(),
                self.phase_spec() is Open,
                self.paths.has(path),
                it.seq() == fs,
                frames_received(frames_view(fs), k),
                dcid@.len() <= MAX_CID_LEN,
                k is OneRtt ==> self.complete,
                self.live(k),
                Connection::n9_from(*old(self), *self, rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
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
            proof {
                lemma_c_frames_take(frames_view(fs), x);
                lemma_c_frames_take(frames_view(fs), x + 1);
                Connection::lemma_room_kept(*old(self), *self, frames_crypto(frames_view(fs).take(x)), frame_crypto(f@), frames_crypto(frames_view(fs)));
            }
            proof { self.lemma_slack_kept(*old(self), path); }
            tick(Tracked(bud), 1);
            let r = self.on_frame_b(k, path, dcid, &f, now, rand, Tracked(bud), Ghost(cx), Ghost(i), Ghost(x));
            proof {
                Connection::lemma_frames_turn(*old(self), s0, *self, k, dcid@, frames_view(fs), x, r);
                Connection::lemma_n9_trans(*old(self), s0, *self, rand_cids(rand@), rand_chals(rand@), rand_spin(rand@));
                if r is Ok {
                    lemma_frames_fx_push(old(self).view_spec(), s0.view_spec(), self.view_spec(), path, dcid@, frames_view(fs).take(x), f@);
                    assert(frames_view(fs).take(x).push(f@) =~= frames_view(fs).take(x + 1));
                }
                Connection::lemma_dgram_frame_trans(*old(self), s0, *self);
                Connection::lemma_dgram_frame_keys(s0, *self);
                let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(s0, *self, e, cx, i, x, r is Ok);
                Connection::lemma_upto_step(*old(self), s0, *self, evs, e2, cx, i, x, r is Ok);
                evs = evs + e2;
                Connection::lemma_rx_trans(*old(self), s0, *self, one_rtt_frames(cx.packets));
                Connection::lemma_frames_kept_g_trans(*old(self), s0, *self, frames_crypto(frames_view(fs).take(x)), frame_crypto(f@));
                Connection::lemma_frames_kept_g_mono(*self, *old(self), frames_crypto(frames_view(fs).take(x + 1)), frames_crypto(frames_view(fs)));
                if r is Ok && self.phase_spec() is Open {
                    Connection::lemma_frames_took_step(*old(self), s0, *self, path, frames_view(fs), x);
                }
            }
            if let Err(c) = &r {
                proof { lemma_packet_refused(old(self).out_log(), cx.packets[i], x, *c); }
                proof { Connection::lemma_frames_false(*old(self), *self, evs, cx, i, r is Ok); }
                return r;
            }
            if !matches!(self.lc.phase(), Phase::Open) {
                let rr: Result<(), u64> = Ok(());
                proof {
                    Connection::lemma_frames_false(*old(self), *self, evs, cx, i, rr is Ok);
                    lemma_frames_done(old(self).view_spec(), self.view_spec(), path, dcid@, frames_view(fs), x + 1);
                }
                proof { reveal(Connection::frames_judged); }
                return rr;
            }
        }
        let rr: Result<(), u64> = Ok(());
        proof {
            assert(frames_view(fs).take(fs.len() as int) =~= frames_view(fs));
            reveal(Connection::frames_took);
            Connection::lemma_upto_fin(*old(self), *self, evs, cx, i, rr is Ok);
            lemma_frames_done(old(self).view_spec(), self.view_spec(), path, dcid@, frames_view(fs), fs.len() as int);
            Connection::lemma_frames_all(*old(self), *self, k, dcid@, frames_view(fs));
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
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            f@ is PathChallenge ==> old(self).slack(path),
            // QC6-LIFT (CONN-ACK): `f` is frame `j` of packet `i` of the datagram `cx`, handled at its time.
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] == f@,
            cx.packets[i].kind == k,
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            frame_wf(f@),
            frame_permitted(spec_frame_type(f@), k),
            !(f@ is HandshakeDone),
            dcid@.len() <= MAX_CID_LEN,
            k is OneRtt ==> old(self).complete,
            old(self).live(k),
            old(bud).n() >= c_frame(f@) + old(self).open_debt() + c_open(),
        ensures
            // What the frame did (api_spec/frame_fx.rs).
            r is Ok ==> frame_fx(old(self).view_spec(), final(self).view_spec(), path, dcid@, f@),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            r is Ok && final(self).phase_spec() is Open ==> paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, seq![f@]),
            r is Ok && final(self).phase_spec() is Open ==> streams_took(old(self).streams, final(self).streams, seq![f@]),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept_g(*old(self), frame_crypto(f@)),
            r matches Err(c) ==> c <= VARINT_MAX,
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_frame(f@) + old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(cx.packets)),
            // H34F-R14: the events appended weigh at most the frame's load.
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
            // QC6CUT6-R7, RFC 9000 §9.4: a PATH_RESPONSE that validates a path resets that path's slot on `rs`.
            f@ is PathResponse ==> forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api::recovery::rec_step_validated(old(self).rs_view()->0, final(self).rs_view()->0, path_slot(q)),
            // §8.2.2, §19.17: a PATH_CHALLENGE's response is owed on the path it came on, with its data, once.
            f@ matches SpecFrame::PathChallenge(y) ==> challenge_taken(old(self).paths.path(path), final(self).paths.path(path), y)
                && kept(old(self).paths, final(self).paths, path),
            // §8.2.2, §8.2.3: a PATH_RESPONSE validates the path whose challenge it answers, whatever path it came on.
            f@ matches SpecFrame::PathResponse(y) ==> response_taken(old(self).paths, final(self).paths, y),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frame's recovery event.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *final(self), e, cx, i, j, r is Ok),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            r is Err ==> final(self).phase_spec() is Open || final(self).phase_spec() is Closing,
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            r matches Err(c) ==> frame_refused(old(self).out_log(), k, f@, c),
            // T4: the verdict, and what moved (frame_stop.rs).
            Connection::frame_judged(*old(self), *final(self), k, dcid@, f@, r),
            // C7, both ways: the frame is refused iff its kind's RFC rule says so, with that rule's code.
            r matches Err(c) ==> super::rx_frames::allowed_conn_frame_err(old(self).rx_limits(k), dcid@, f@, c),
            (exists|c: u64| #[trigger] super::rx_frames::allowed_conn_frame_err(old(self).rx_limits(k), dcid@, f@, c)) ==> r is Err,
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
    {
        // Each arm's verdict comes from its lemma (`lemma_verdict_*`); unfolded over every kind at once the rules are
        // what this fn's rlimit went on.
        hide(super::rx_frames::allowed_conn_frame_err);
        let ghost mut evs: Seq<RxRecEv> = Seq::empty();
        let ghost lim = self.rx_limits(k);
        proof {
            if is_stream_layer_frame(f@) {
                if let SpecFrame::Stream { offset, fin, .. } = f@ {
                    lemma_stream_type_bits(if offset > 0 { 4 } else { 0 }, if fin { 1 } else { 0 });
                }
                assert(k is OneRtt);
            }
            self.lemma_n_live();
            Connection::lemma_dgram_frame_refl(*self);
        }
        let r = match f {
            Frame::Padding | Frame::Ping | Frame::ConnectionClose { .. } => {
                self.on_frame_still_b(k, path, f, now, rand, Ghost(cx), Ghost(i), Ghost(j));
                proof { super::rx_frames::lemma_verdict_none(lim, dcid@, f@); }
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
                let r = self.on_frame_rec_b(k, path, Ghost(dcid@), f, now, rand, Tracked(bud), Ghost(cx), Ghost(i), Ghost(j));
                proof { evs = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *self, e, cx, i, j, r is Ok); }
                proof { super::rx_frames::lemma_verdict_rec(lim, dcid@, f@, r); }
                r
            },
            Frame::Crypto { offset, data } => {
                proof { reveal(frame_fx); Connection::lemma_room_level(*self, k, data@.len()); }
                let r = self.on_crypto_frame_b(k, *offset, data.as_slice(), now, Tracked(bud));
                proof {
                    Connection::lemma_frame_quiet(*old(self), *self, cx, i, j, r is Ok, frame_crypto(f@));
                    super::rx_frames::lemma_verdict_crypto(lim, dcid@, f@, r);
                }
                r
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
                // The stream family reaches only 1-RTT, so `wf`'s `complete` clause gives `streams`.
                proof { assert(self.streams is Some) by { reveal(parts::wf_streams); reveal(parts::wf_parts); } }
                let r = self.on_stream_frame_b(Ghost(path), Ghost(dcid@), f, now, Tracked(bud));
                proof { Connection::lemma_frame_quiet(*old(self), *self, cx, i, j, r is Ok, frame_crypto(f@)); }
                proof { super::rx_frames::lemma_verdict_stream(lim, dcid@, f@, r); }
                r
            },
            Frame::NewConnectionId { .. } | Frame::RetireConnectionId(_) => {
                let r = self.on_cid_frame(Ghost(path), dcid, f, rand, Tracked(bud));
                proof { Connection::lemma_frame_quiet(*old(self), *self, cx, i, j, r is Ok, frame_crypto(f@)); }
                proof { super::rx_frames::lemma_verdict_cid(lim, old(self).rx_limits(PacketKind::OneRtt), dcid@, f@, r); }
                r
            },
            Frame::PathChallenge(_) => {
                self.on_path_frame(path, Ghost(dcid@), f, now, rand);
                let r: Result<(), u64> = Ok(());
                proof {
                    Connection::lemma_frame_quiet(*old(self), *self, cx, i, j, r is Ok, frame_crypto(f@));
                    assert(old(self).paths.wf()) by { reveal(parts::wf_parts); }
                    lemma_took_challenge(old(self).paths, self.paths, old(self).hs_path, path, f@->PathChallenge_0);
                }
                proof { super::rx_frames::lemma_verdict_none(lim, dcid@, f@); }
                r
            },
        };
        proof {
            assert(super::rx_frames::verdict_ok(lim, dcid@, f@, r));
            // Only ACK and the stream-layer frames touch the streams or the events; every other arm cuts at most.
            if !(f@ is Ack) && !(f@ is PathResponse) && !frame_still(f@) {
                Connection::lemma_arm_took(*old(self), *self, path, f@, one_rtt_frames(cx.packets));
            }
            assert(Connection::rx_frame_work(*old(self), *self, evs, cx, i, j, r is Ok));
        }
        r
    }

    /// `on_frame_b`'s frames that touch no table: PADDING, PING and CONNECTION_CLOSE (split from it for the rlimit).
    #[verifier::spinoff_prover]
    fn on_frame_still_b(
        &mut self,
        k: PacketKind,
        path: PathId,
        f: &Frame,
        now: u64,
        rand: &[u8; RAND_LEN],
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        Ghost(j): Ghost<int>,
    )
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] == f@,
            cx.packets[i].kind == k,
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            frame_still(f@),
            crate::frame::frame_wf(f@),
        ensures
            // T4 (frame_stop.rs).
            forall|k: PacketKind, d: Seq<u8>| #[trigger] Connection::frame_judged(*old(self), *final(self), k, d, f@, Ok(())),
            final(self).phase_spec() is Open ==> paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, seq![f@]),
            final(self).phase_spec() is Open ==> streams_took(old(self).streams, final(self).streams, seq![f@]),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept_g(*old(self), frame_crypto(f@)),
            final(self).open_debt() <= old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(cx.packets)),
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            Connection::rx_frame_work(*old(self), *final(self), Seq::<RxRecEv>::empty(), cx, i, j, true),
            f@ is ConnectionClose ==> final(self).phase_spec() is Draining,
            final(self).close_carried(Ok::<(), u64>(())),
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
            forall|dcid: Seq<u8>| #[trigger] frame_fx(old(self).view_spec(), final(self).view_spec(), path, dcid, f@),
    {
        proof {
            reveal(parts::wf_streams);
            reveal(parts::wf_parts);
            self.lemma_n_live();
            Connection::lemma_dgram_frame_refl(*self);
            self.lc.lemma_open_no_close();
        }
        if let Frame::ConnectionClose { .. } = f {
            let pto = self.pto();
            self.lc.enter_draining(now, pto);
            let ghost cs = *self;
            self.bury_streams();
            proof {
                Connection::lemma_streams_conn(cs, *self);
                reveal(Connection::dgram_frame);
            }
        }
        proof {
            reveal(frame_fx);
            Connection::lemma_still_struct(*old(self), *self, path);
            Connection::lemma_frame_still(*old(self), *self, cx, i, j, true);
            Connection::lemma_judged_still(*old(self), *self, f@, Ok(()));
            Connection::lemma_arm_took(*old(self), *self, path, f@, one_rtt_frames(cx.packets));
        }
    }

    /// `on_frame_b`'s recovery frames, ACK and PATH_RESPONSE (split from it for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn on_frame_rec_b(
        &mut self,
        k: PacketKind,
        path: PathId,
        Ghost(dcid): Ghost<Seq<u8>>,
        f: &Frame,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        Ghost(j): Ghost<int>,
    ) -> (r: Result<(), u64>)
        requires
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
            cx.tp == old(self).peer_ack_tp_spec(),
            f@ is Ack || f@ is PathResponse,
            frame_wf(f@),
            frame_permitted(spec_frame_type(f@), k),
            !(f@ is HandshakeDone),
            k is OneRtt ==> old(self).complete,
            old(self).live(k),
            old(bud).n() >= c_frame(f@) + old(self).open_debt() + c_open(),
        ensures
            // What the frame did (api_spec/frame_fx.rs).
            r is Ok ==> frame_fx(old(self).view_spec(), final(self).view_spec(), path, dcid, f@),
            r is Ok && final(self).phase_spec() is Open ==> paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, seq![f@]),
            r is Ok && final(self).phase_spec() is Open ==> streams_took(old(self).streams, final(self).streams, seq![f@]),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept_g(*old(self), frame_crypto(f@)),
            r matches Err(c) ==> c <= VARINT_MAX,
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_frame(f@) + old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), one_rtt_frames(cx.packets)),
            // H34F-R14: the events appended weigh at most the frame's load.
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
            // QC6CUT6-R7, RFC 9000 §9.4: a PATH_RESPONSE that validates a path resets that path's slot on `rs`.
            f@ is PathResponse ==> forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api::recovery::rec_step_validated(old(self).rs_view()->0, final(self).rs_view()->0, path_slot(q)),
            // §8.2.2, §8.2.3: a PATH_RESPONSE validates the path whose challenge it answers, whatever path it came on.
            f@ matches SpecFrame::PathResponse(y) ==> response_taken(old(self).paths, final(self).paths, y),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frame's recovery event.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *final(self), e, cx, i, j, r is Ok),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            r is Err ==> final(self).phase_spec() is Open || final(self).phase_spec() is Closing,
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            r matches Err(c) ==> frame_refused(old(self).out_log(), k, f@, c),
            // T4: the verdict, and what moved (frame_stop.rs).
            forall|d: Seq<u8>| #[trigger] Connection::frame_judged(*old(self), *final(self), k, d, f@, r),
            // Rule 5, both ways (RFC 9000 §13.1): an ACK of a packet we did not send, and only that, is refused here.
            r is Err ==> r == Err::<(), u64>(PROTOCOL_VIOLATION) && f@ is Ack,
            r is Err <==> f@ is Ack && crate::sent_store::allowed_ack_largest_err(
                f@->Ack_0.largest,
                old(self).sent(k).next_pn_spec(),
            ),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@), rand_chals(rand@), rand_spin(rand@)),
    {
        let ghost mut evs: Seq<RxRecEv> = Seq::empty();
        proof {
            Connection::lemma_dgram_frame_refl(*self);
        }
        let r = match f {
            // QC6-CUT5: the ACK runs on `rs` (RFC 9002 A.7; lazy reporting drained by `backlog_step`, ruling L-QC-1).
            Frame::Ack(a) => {
                proof {
                    assert(c_frame(f@) == c_rs_ack(a.ranges@.len() as nat));
                }
                let r = self.on_ack_frame_rs(k, a, now, Tracked(bud));
                proof {
                    reveal(frame_fx);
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
                proof { assert(response_data(old(self).paths, self.paths, *d)); }
                proof {
                    assert(self.rs.store(PacketKind::Initial).next_pn_spec() == old(self).rs.store(PacketKind::Initial).next_pn_spec());
                    assert(self.rs.store(PacketKind::Handshake).next_pn_spec() == old(self).rs.store(PacketKind::Handshake).next_pn_spec());
                    assert(self.rs.store(PacketKind::OneRtt).next_pn_spec() == old(self).rs.store(PacketKind::OneRtt).next_pn_spec());
                    assert(self.peer_cids.wf() && self.peer_cids.holds_all()) by { reveal(parts::wf_parts); }
                    Connection::lemma_judged_still(*old(self), *self, f@, Ok(()));
                    Connection::lemma_fixed_frame(*old(self), *self);
                    assert(frame_fx(old(self).view_spec(), self.view_spec(), path, dcid, f@)) by {
                        reveal(frame_fx);
                        assert forall|q: PathId| #[trigger] old(self).paths.has(q) && !(old(self).paths.state_spec(q) is Validated)
                            && self.paths.state_spec(q) is Validated implies (old(self).paths.path(q).challenge matches Some((x, _, _))
                            && x@ == d@ && !old(self).paths.path(q).owed) by {
                            assert(Connection::newly_validated(*old(self), *self, q));
                        }
                    }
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
            if self.phase_spec() is Open {
                Connection::lemma_quiet_streams(*old(self), *self, f@);
            }
            reveal(parts::wf_parts);
            if f@ is Ack {
                lemma_took_idle(old(self).paths, self.paths, old(self).hs_path, path);
                lemma_took_other(old(self).paths, self.paths, old(self).hs_path, path, f@);
            } else {
                lemma_took_response(old(self).paths, self.paths, old(self).hs_path, path, f@->PathResponse_0);
            }
        }
        r
    }
}

} // verus!
