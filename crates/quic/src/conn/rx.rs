//! Receive: datagram and packet intake, frame dispatch.

use super::*;
use crate::api_spec::conn_view::SpecConn;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// The frames' judgement reads no `redraw_at` of the view reached.
proof fn lemma_frames_redraw(old: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, new: SpecConn, c: SpecConn, err: Option<(u64, SpecPlain)>)
    requires
        conn_frames_judged(old, new, path, len, ps, err),
        c == (SpecConn { redraw_at: c.redraw_at, ..new }),
    ensures
        conn_frames_judged(old, c, path, len, ps, err),
{
    use crate::api_spec::conn_vocab::unfold::*;
    reveal(conn_frames_judged);
    lemma_view_redraw(path, len, new, c);
    lemma_unfold_v_pns_same(new, old);
    lemma_unfold_v_pns_same(c, old);
    if old.v_phase_spec() is Open && ps.len() > 0 {
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(old, path, len, v0)
            && #[trigger] packets_from(v0, path, len, ps, n, v, new, err);
        lemma_from_redraw(v0, path, len, ps, n, v, new, c, err);
    }
}

/// The marks of the packets processed read no `redraw_at` of the view reached.
proof fn lemma_marked_redraw(old: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, new: SpecConn, c: SpecConn, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        conn_marked(old, new, path, len, ps, err, took),
        c == (SpecConn { redraw_at: c.redraw_at, ..new }),
    ensures
        conn_marked(old, c, path, len, ps, err, took),
{
    use crate::api_spec::conn_vocab::unfold::*;
    reveal(conn_marked);
    lemma_view_redraw(path, len, new, c);
    assert forall|h: SpecPlain| #[trigger] c.v_refused_new(old, ps, took, h) == new.v_refused_new(old, ps, took, h) by {
        lemma_unfold_v_refused_new(new, old, ps, took, h);
        lemma_unfold_v_refused_new(c, old, ps, took, h);
        lemma_unfold_v_live(new, h.kind);
        lemma_unfold_v_live(c, h.kind);
    }
    if old.v_phase_spec() is Open && ps.len() > 0 {
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(old, path, len, v0)
            && #[trigger] marks_from(v0, path, len, ps, n, v, new, err, took) && err_new(old, new, len, ps, n, err, took);
        lemma_from_redraw(v0, path, len, ps, n, v, new, c, err);
        assert(marks_from(v0, path, len, ps, n, v, c, err, took));
        assert(err_new(old, c, len, ps, n, err, took));
    }
}

/// The accessors the judgement reads of the view reached.
proof fn lemma_view_redraw(path: PathId, len: usize, new: SpecConn, c: SpecConn)
    requires
        c == (SpecConn { redraw_at: c.redraw_at, ..new }),
    ensures
        c.v_phase_spec() == new.v_phase_spec(),
        c.v_close_spec() == new.v_close_spec(),
        rxq_of(c) == rxq_of(new),
        no_room(c, path) == no_room(new, path),
        forall|x: SpecConn| #![trigger new.v_pns_keyed(x)] #![trigger c.v_pns_keyed(x)] new.v_pns_keyed(x) == c.v_pns_keyed(x),
        forall|v: SpecConn| #[trigger] gate_kept(v, new, path, len) ==> gate_kept(v, c, path, len),
        forall|v: SpecConn| #![trigger crate::conn::frame_stop::rx_same(new, v)] #![trigger crate::conn::frame_stop::rx_same(c, v)]
            crate::conn::frame_stop::rx_same(new, v) == crate::conn::frame_stop::rx_same(c, v),
{
    use crate::api_spec::conn_vocab::unfold::*;
    lemma_unfold_v_phase_spec(new);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_close_spec(new);
    lemma_unfold_v_close_spec(c);
    lemma_unfold_v_closes(new);
    lemma_unfold_v_closes(c);
    lemma_unfold_v_now_spec(new);
    lemma_unfold_v_now_spec(c);
    lemma_unfold_v_has_path(new, path);
    lemma_unfold_v_has_path(c, path);
    assert forall|x: SpecConn| #![trigger new.v_pns_keyed(x)] #![trigger c.v_pns_keyed(x)] new.v_pns_keyed(x) == c.v_pns_keyed(x) by {
        lemma_unfold_v_pns_same(new, x);
        lemma_unfold_v_pns_same(c, x);
        lemma_unfold_v_keyed_same(new, x);
        lemma_unfold_v_keyed_same(c, x);
    }
    assert forall|v: SpecConn| #[trigger] gate_kept(v, new, path, len) implies gate_kept(v, c, path, len) by {
        assert forall|k: PacketKind| #[trigger] c.v_recv(k) == v.v_recv(k) by {
            lemma_unfold_v_recv(new, k);
            lemma_unfold_v_recv(c, k);
            assert(new.v_recv(k) == v.v_recv(k));
        }
        assert forall|p: SpecPlain| #[trigger] c.v_gate_spec(path, len, p) == v.v_gate_spec(path, len, p) by {
            lemma_unfold_v_gate_spec(new, path, len, p);
            lemma_unfold_v_gate_spec(c, path, len, p);
            assert(new.v_gate_spec(path, len, p) == v.v_gate_spec(path, len, p));
        }
    }
}

/// The run of the packets reads no `redraw_at` of the view reached.
proof fn lemma_from_redraw(v0: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, n: int, v: SpecConn, new: SpecConn, c: SpecConn, err: Option<(u64, SpecPlain)>)
    requires
        packets_from(v0, path, len, ps, n, v, new, err),
        c == (SpecConn { redraw_at: c.redraw_at, ..new }),
    ensures
        packets_from(v0, path, len, ps, n, v, c, err),
{
    lemma_view_redraw(path, len, new, c);
    reveal(packet_stops);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_pns_same(new, v);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_pns_same(c, v);
    assert(crate::conn::frame_stop::rx_same(new, v) == crate::conn::frame_stop::rx_same(c, v));
}

impl Connection {
    /// What every frame helper leaves alone: `recv_*` carries `gate_packet`'s duplicate check to
    /// `RecvPns::on_packet_b`, and is P10's frame.
    pub(super) open(super) spec fn frames_kept(&self, o: Connection) -> bool {
        self.frames_kept_g(o, 0)
    }

    /// What a pending mark stands on, for the packet's end (`settle_stranding`): no ID left unused, and another path.
    #[verifier::opaque]
    pub(super) open(super) spec fn strand_ready(&self) -> bool {
        self.pend@.stranding ==> crate::api_spec::p10a::all_used(self.peer_cids.entries()) && self.two_paths()
    }

    /// `frames_kept`, but that the mark of a pending stranding may have moved (`PendPieces::stranding`).
    pub(super) open(super) spec fn frames_marked(&self, o: Connection) -> bool {
        self.frames_marked_g(o, 0)
    }

    /// `frames_kept_g`, likewise.
    pub(super) open(super) spec fn frames_marked_g(&self, o: Connection, g: nat) -> bool {
        &&& self.rx_core_g(o, g)
        &&& self.paths.ids() == o.paths.ids()
        &&& self.pend@ == (PendPieces { stranding: self.pend@.stranding, ..o.pend@ })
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
        &&& Connection::rx_quiet_any(o, c)
        &&& c.paths.active_spec() == o.paths.active_spec()
    }

    /// `rx_quiet` where the connection may move to another path (a retired connection ID).
    pub(super) open(super) spec fn rx_quiet_any(o: Connection, c: Connection) -> bool {
        &&& Connection::rx_calm(o, c)
        &&& crate::api_spec::path_heard::tr_same(o.paths, c.paths)
    }

    /// `rx_quiet` where validations may start (`paths_step` says which).
    pub(super) open(super) spec fn rx_calm(o: Connection, c: Connection) -> bool {
        &&& Connection::rx_hush(o, c)
        &&& paths_idle(o.paths, c.paths)
    }

    /// `rx_calm` where the paths may have taken PATH_CHALLENGEs.
    pub(super) open(super) spec fn rx_hush(o: Connection, c: Connection) -> bool {
        &&& c.rs == o.rs
        &&& Connection::rx_fixed(o, c)
        &&& forall|q: PathId| #[trigger] c.paths.state_spec(q) is Validated && o.paths.has(q) ==> o.paths.state_spec(q) is Validated
    }

    /// What every op of `on_datagram`'s chain keeps: the clock, and the fields of ConnApi's `frame_on_datagram`
    /// (`dgram_frame`), among them the peer's parameters (QC6-LIFT's max_ack_delay) and the handshake path.
    pub(super) open(super) spec fn rx_fixed(o: Connection, c: Connection) -> bool {
        &&& Connection::shut_rx(o, c)
        &&& c.ids == o.ids
        &&& c.live_h == o.live_h
        &&& c.peer_tp == o.peer_tp
        &&& c.now == o.now
        &&& c.idle == o.idle
        &&& Connection::none_recorded(o, c)
        &&& c.hs_dl == o.hs_dl
        &&& c.hs_done == o.hs_done
        &&& c.tls_left == o.tls_left
        &&& c.written_same(o)
        &&& c.hs_path == o.hs_path
        &&& c.ids == o.ids
        &&& c.local_tp == o.local_tp
        &&& c.complete == o.complete
        &&& c.tokens_registered == o.tokens_registered
        &&& c.out_log == o.out_log
        &&& c.polled == o.polled
        &&& c.tls_out == o.tls_out
        // N9: an rx op polls nothing.
        &&& c.add_mark == o.add_mark
        &&& c.od_add == o.od_add
    }

    /// `rx_fixed` gives the datagram's frame.
    pub(super) proof fn lemma_fixed_frame(o: Connection, c: Connection)
        requires
            Connection::rx_fixed(o, c),
            o.chal_used <= 2 ==> c.chal_used <= 2,
            o.chal_used <= c.chal_used,
            Connection::probes_kept(o, c),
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
        Connection::lemma_calm_trans(a, b, c);
        crate::api_spec::path_heard::lemma_tr_trans(a.paths, b.paths, c.paths);
    }

    pub(super) proof fn lemma_rx_quiet_any_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::rx_quiet_any(a, b),
            Connection::rx_quiet_any(b, c),
            b.amp_grew(a),
        ensures
            Connection::rx_quiet_any(a, c),
    {
        Connection::lemma_calm_trans(a, b, c);
        crate::api_spec::path_heard::lemma_tr_trans(a.paths, b.paths, c.paths);
    }

    /// A move, then steps that stay (split for `rewrite_stale`'s rlimit).
    pub(super) proof fn lemma_rx_quiet_then(a: Connection, b: Connection, c: Connection)
        requires
            a == b || Connection::rx_quiet_any(a, b),
            Connection::rx_quiet(b, c),
            b.amp_grew(a),
        ensures
            Connection::rx_quiet_any(a, c),
    {
        if a != b {
            Connection::lemma_rx_quiet_any_trans(a, b, c);
        }
    }

    pub(super) proof fn lemma_calm_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::rx_calm(a, b),
            Connection::rx_calm(b, c),
            b.amp_grew(a),
        ensures
            Connection::rx_calm(a, c),
    {
        assert forall|q: PathId| #[trigger] c.paths.state_spec(q) is Validated && a.paths.has(q) implies a.paths.state_spec(q) is Validated by {
            assert(b.paths.has(q));
        }
    }

    /// `frames_marked_g` composes, the growths adding up.
    pub(super) proof fn lemma_frames_marked_g_trans(a: Connection, b: Connection, c: Connection, g1: nat, g2: nat)
        requires
            b.frames_marked_g(a, g1),
            c.frames_marked_g(b, g2),
        ensures
            c.frames_marked_g(a, g1 + g2),
    {
    }

    /// `frames_marked_g` for a larger growth.
    pub(super) proof fn lemma_frames_marked_g_mono(c: Connection, o: Connection, g1: nat, g2: nat)
        requires
            c.frames_marked_g(o, g1),
            g1 <= g2,
        ensures
            c.frames_marked_g(o, g2),
    {
    }

    /// Frame `x` of `fs`, from `b` to `c`, after those before it, from `a`: what the datagram's frame, the streams, the CIDs and
    /// the CRYPTO bytes of the prefix come to.
    proof fn lemma_frame_onto(a: Connection, b: Connection, c: Connection, fs: Seq<SpecFrame>, x: int, rand: Seq<u8>, src: ISet<SpecFrame>)
        requires
            0 <= x < fs.len(),
            b.wf(),
            Connection::n9_from(a, b, rand),
            Connection::n9_from(b, c, rand) || Connection::n9_kept(b, c),
            Connection::dgram_frame(a, b),
            Connection::dgram_frame(b, c),
            Connection::streams_rx(a, b, src),
            Connection::streams_rx(b, c, src),
            Connection::ev_load(a, b) <= frames_load(fs.take(x)),
            Connection::ev_load(b, c) <= frame_load(fs[x]),
            b.frames_marked_g(a, frames_crypto(fs.take(x))),
            c.frames_marked_g(b, frame_crypto(fs[x])),
        ensures
            Connection::n9_from(a, c, rand),
            Connection::dgram_frame(a, c),
            Connection::streams_rx(a, c, src),
            Connection::ev_load(a, c) <= frames_load(fs.take(x + 1)),
            Connection::ev_load(a, c) <= frames_load(fs),
            c.frames_marked_g(a, frames_crypto(fs.take(x + 1))),
            c.frames_marked_g(a, frames_crypto(fs)),
    {
        lemma_frames_crypto_take(fs, x);
        lemma_frames_crypto_take(fs, x + 1);
        lemma_frames_load_take(fs, x);
        lemma_frames_load_take(fs, x + 1);
        Connection::lemma_n9_trans(a, b, c, rand);
        Connection::lemma_dgram_frame_trans(a, b, c);
        Connection::lemma_rx_trans(a, b, c, src);
        Connection::lemma_frames_marked_g_trans(a, b, c, frames_crypto(fs.take(x)), frame_crypto(fs[x]));
        Connection::lemma_frames_marked_g_mono(c, a, frames_crypto(fs.take(x + 1)), frames_crypto(fs));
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
    pub(super) fn stamp(&mut self, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { now: final(self).now, chal_used: 0, ..*old(self) }),
            final(self).now == crate::api_spec::ld_run::clamped(now, old(self).now),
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
            crate::path::stays_home(old(self).paths, final(self).paths),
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
            final(self).now == crate::api_spec::ld_run::clamped(now, old(self).now),
            r is Some ==> final(self).paths.path(path).responses == old(self).paths.path(path).responses,
            r != Some(true) ==> final(self).paths == old(self).paths,
            *final(self) == (Connection { now: final(self).now, chal_used: final(self).chal_used, paths: final(self).paths, ..*old(self) }),
            final(self).chal_used == 0,
            forall|q: PathId| #[trigger] crate::api_spec::conn_paths::path_unprobed(final(self).paths, q) ==> crate::api_spec::conn_paths::path_unprobed(old(self).paths, q),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            chals_same(old(self).paths, final(self).paths),
            Connection::rs_left(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK): no path added, every path's state kept.
            final(self).amp_grew(*old(self)),
            final(self).paths.ids() == old(self).paths.ids(),
            forall|q: PathId| #[trigger] final(self).paths.state_spec(q) == old(self).paths.state_spec(q),
            r is None ==> final(self).paths == old(self).paths,
            Connection::counted(old(self).paths, final(self).paths, path, datagram_len as nat),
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
            proof { self.lemma_grew_trans(s, *old(self)); reveal(Connection::dgram_frame); }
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

    /// A path not in the table admitted (`ensure_path`) and the datagram counted on it (`count_recv`, §8.1); false at
    /// `MAX_PATHS`, nothing changed (split from `on_counted_one_b` for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn admit_count(&mut self, path: PathId, n: u64, Ghost(cx): Ghost<RxCx>) -> (ok: bool)
        requires
            cx.len == n,
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            !old(self).paths.has(path),
            old(self).complete,
            cx.path == path,
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && final(self).paths.state_spec(q) is Validated ==> known_path(old(self).paths, q).state is Validated,
            forall|k: PacketKind| #[trigger] final(self).recv(k) == old(self).recv(k),
            paths_idle(old(self).paths, final(self).paths),
            // T4: a path added changes nothing a frame is judged by (frame_stop.rs).
            final(self).rxq() == old(self).rxq(),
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
            !ok ==> old(self).paths.ids().len() >= crate::path::MAX_PATHS || !old(self).paths.fresh_id(path),
            Connection::rs_left(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the path's slot on `rs`.
            ok ==> Connection::rx_add_work(*old(self), *final(self), seq![RxRecEv::AddPath(path)], cx),
            ok ==> crate::api_spec::ld_frames::ld_idle(old(self).ld_run(), final(self).ld_run()),
            // RFC 9002 A.1: the path's estimator is started, and no other.
            ok ==> crate::api_spec::ld_resp::gap_path(old(self).ld_run(), final(self).ld_run(), old(self).paths, final(self).paths, path),
            final(self).peer_tp == old(self).peer_tp,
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
            crate::api_spec::ld_frames::lemma_idle_one(b0.ld_run(), b1.ld_run(), crate::api_spec::ld_run::LdAct::Path { q: path_slot(path) });
            assert(b1.ld_run().steps[b0.ld_run().steps.len() as int].act == crate::api_spec::ld_run::LdAct::Path { q: path_slot(path) });
            assert(self.peer_tp == b0.peer_tp) by { reveal(Connection::dgram_frame); }
            Connection::lemma_dgram_frame_trans(b0, b1, *self);
            self.lemma_grew_trans(b1, b0);
            Connection::lemma_crypto_kept_trans(b0, b1, *self);
            Connection::lemma_add_path(b0, b1, *self, cx);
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
    pub(super) fn close_on_error(&mut self, path: PathId, len: usize, first: &[u8], code: u64, h: &PlainPacket, Ghost(cx): Ghost<RxCx>, Tracked(bud): Tracked<&mut Budget>)
        requires
            cx.len == len,
            old(bud).n() >= c_gate(),
            cx.path == path,
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            code <= VARINT_MAX,
            plain_wf(h@),
        ensures
            final(bud).asked() <= old(bud).asked() + crate::ask::m_new_path(),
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
            h.dcid@ == first@ && old(self).gate_spec(path, len, h) && !old(self).path_shut(path) ==> final(self).phase_spec() is Closing,
            final(self).phase_spec() is Open ==> *final(self) == *old(self),
            final(self).phase_spec() is Open || final(self).phase_spec() is Closing,
            final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && c == code
                && why == Seq::<u8>::empty()),
            final(self).phase_spec() is Closing ==> Connection::admits(*old(self), h@),
            crate::api_spec::path_by::path_held(old(self).paths, final(self).paths, path, false),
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
            // A packet refused was not processed (RFC 9001 §4.9.1), and its number is not taken.
            final(self).view_spec().v_pns_same(old(self).view_spec()),
            final(self).live_i == old(self).live_i,
            final(self).peer_cids == old(self).peer_cids,
    {
        proof {
            reveal(Connection::dgram_frame);
            Connection::lemma_add_nil(*self, cx);
            self.lemma_grew_same(*self);
            super::frame_stop::lemma_pns_chain(self.view_spec(), self.view_spec(), self.view_spec());
        }
        if !(eq_bytes(h.dcid.as_slice(), first) && self.gate_packet(path, len, h, count_challenges(h.frames.as_slice()), Tracked(bud))) {
            return;
        }
        proof { Connection::lemma_gate_admits(*self, path, len, h); }
        // §9: a path is taken up by a packet processed alone. The close goes where the connection is, so none is needed for it.
        let ghost b2 = *self;
        let now = self.now;
        let reason: Vec<u8> = Vec::new();
        proof { bud.ask(0); }  // no reason phrase, so no byte
        self.close_body(code, false, reason.as_slice(), now);
        proof {
            self.lemma_grew_same(b2);
            Connection::lemma_still_struct(b2, *self, path);
            Connection::lemma_add_still(*old(self), b2, *self, Seq::empty(), cx);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_pns_same(self.view_spec(), old(self).view_spec());
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(self.view_spec());
        }
    }

    /// `path` is known, or now added; false at `MAX_PATHS`.
    #[verifier::spinoff_prover]
    pub(super) fn ensure_path(&mut self, path: PathId) -> (ok: bool)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).paths.has(path) || old(self).complete,
            // The PTO that a closing period was given stays (RFC 9000 §10.2): a path is added only to an open connection.
            old(self).phase_spec() is Open,
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && final(self).paths.state_spec(q) is Validated ==> known_path(old(self).paths, q).state is Validated,
            paths_idle(old(self).paths, final(self).paths),
            // T4: a path added changes nothing a frame is judged by (frame_stop.rs).
            final(self).rxq() == old(self).rxq(),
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
            !ok ==> old(self).paths.ids().len() >= crate::path::MAX_PATHS || !old(self).paths.fresh_id(path),
            ok && !old(self).paths.has(path) ==> crate::api::recovery::rec_step_add_path(
                old(self).rs_view()->0, final(self).rs_view()->0, path_slot(path)),
            ok && !old(self).paths.has(path) ==> crate::api_spec::evict::rec_path_in(
                old(self).rs_view()->0, final(self).rs_view()->0, path),
            ok && !old(self).paths.has(path) ==> crate::api_spec::ld_heard::did_one(old(self).ld_run(), final(self).ld_run(), crate::api_spec::ld_run::LdAct::Path { q: path_slot(path) }),
            forall|q: PathId| q != path ==> #[trigger] final(self).paths.path(q) == old(self).paths.path(q),
            // RFC 9000 §8: a path new to the connection starts with no history.
            ok && !old(self).paths.has(path) ==> !old(self).paths.ever(path) && final(self).paths.amp_trace(path) == Seq::<AmpEv>::empty(),
            forall|q: PathId| q != path ==> #[trigger] final(self).paths.ever(q) == old(self).paths.ever(q),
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
        proof {
            reveal(Connection::dgram_frame);
            assert(old(self).paths.wf()) by { reveal(parts::wf_parts); }
            old(self).paths.lemma_wf();
            let a = old(self).paths.active_spec();
            assert(old(self).paths.has(a));
            assert(self.paths.path(a) == old(self).paths.path(a));
        }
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
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && final(self).paths.state_spec(q) is Validated ==> known_path(old(self).paths, q).state is Validated,
            paths_idle(old(self).paths, final(self).paths),
            // T4: a path added changes nothing a frame is judged by (frame_stop.rs).
            final(self).rxq() == old(self).rxq(),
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
            !ok ==> old(self).paths.ids().len() >= crate::path::MAX_PATHS || !old(self).paths.fresh_id(path),
            ok && !old(self).paths.has(path) ==> crate::api::recovery::rec_step_add_path(
                old(self).rs_view()->0, final(self).rs_view()->0, path_slot(path)),
            ok && !old(self).paths.has(path) ==> crate::api_spec::evict::rec_path_in(
                old(self).rs_view()->0, final(self).rs_view()->0, path),
            ok && !old(self).paths.has(path) ==> crate::api_spec::ld_heard::did_one(old(self).ld_run(), final(self).ld_run(), crate::api_spec::ld_run::LdAct::Path { q: path_slot(path) }),
            forall|q: PathId| q != path ==> #[trigger] final(self).paths.path(q) == old(self).paths.path(q),
            chals_same(old(self).paths, final(self).paths),
            // RFC 9000 §8: a path new to the connection starts with no history.
            ok && !old(self).paths.has(path) ==> !old(self).paths.ever(path) && final(self).paths.amp_trace(path) == Seq::<AmpEv>::empty(),
            forall|q: PathId| q != path ==> #[trigger] final(self).paths.ever(q) == old(self).paths.ever(q),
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
            assert forall|q: PathId| #[trigger] s1.paths.chals(q) == s0.paths.chals(q) by {
                assert(s1.paths.ever(q) == (s0.paths.ever(q) || q == path));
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
                self.rs.lemma_did_one(r0, crate::api_spec::ld_run::LdAct::Path { q: path_slot(path) });
                lemma_crypt_did(self.ctx_i, self.ctx_h, r0.ld(), self.rs.ld(), crate::api_spec::ld_run::LdAct::Path { q: path_slot(path) });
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
                assert(self.live_i == (r.view().space_gen[crate::api::recovery::sp(PacketKind::Initial)] == 0));
                assert(self.live_h == (r.view().space_gen[crate::api::recovery::sp(PacketKind::Handshake)] == 0));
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
    pub(super) fn count_recv(&mut self, path: PathId, n: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).paths.has(path),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            paths_idle(old(self).paths, final(self).paths),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).rx_kept(*old(self)),
            final(self).paths.has(path),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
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
            Connection::counted(old(self).paths, final(self).paths, path, n as nat),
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
            // The handshake's validation comes while its path is the only one.
            e is Validated ==> id == o.hs_path && (!o.complete || forall|q: PathId| #[trigger] o.paths.has(q) ==> q == o.hs_path),
            self.paths.wf(),
            kept(o.paths, self.paths, id),
            self.paths.amp_trace(id) == o.paths.amp_trace(id).push(e),
            self.paths.path(id).responses == o.paths.path(id).responses,
            self.paths.path(id).dcid == o.paths.path(id).dcid,
            self.paths.path(id).peer_used == o.paths.path(id).peer_used,
            self.paths.path(id).dcids == o.paths.path(id).dcids,
            self.paths.path(id).peer_dcids == o.paths.path(id).peer_dcids,
            self.paths.path(id).lone ==> o.paths.path(id).lone,
            self.closed_spec() == o.closed_spec(),
            self.hs_path == o.hs_path,
            self.ids == o.ids,
            self.out_log@ == o.out_log@,
            self.pend@.stranding == o.pend@.stranding,
            self.peer_cids == o.peer_cids,
        ensures
            self.paths.has(id),
            self.wf_amp(),
            self.wf_log_paths(),
            self.wf_dcids(),
            self.wf_hist(),
            self.rs == o.rs && self.recv_h == o.recv_h ==> self.wf_epoch(),
    {
        reveal(parts::wf_parts);
        let t = o.paths.amp_trace(id);
        assert(t.push(e).drop_last() =~= t);
        assert(o.paths.has(id));
        self.lemma_path_edit(o, id);
        assert(super::hist::proof_kept(o.paths, self.paths, o.hs_path)) by {
            o.paths.lemma_wf();
            if e is Validated && !o.complete {
                assert(o.wf_solo());
                reveal(parts::wf_solo);
                assert forall|q: PathId| #[trigger] o.paths.has(q) implies q == o.hs_path by {
                    let i = choose|i: int| 0 <= i < o.paths.ids().len() && o.paths.ids()[i] == q;
                    assert(o.paths.ids()[i] == q);
                }
            }
            super::hist::lemma_proof_event(o.paths, self.paths, id, e, o.hs_path);
        }
        self.lemma_dcids_same(o, id);
        if self.rs == o.rs && self.recv_h == o.recv_h {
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
            forall|q: PathId| a.has(q) && (#[trigger] a.path(q)).mtu_ok ==> b.path(q).mtu_ok,
    {
        a.lemma_wf();
        b.lemma_wf();
        assert(b.has(id));
        assert(path_ok(a.path(id)) && path_ok(b.path(id)));
        let t = b.amp_trace(id);
        assert(crate::api_spec::path_heard::tr_grew(a.amp_trace(id), t)) by {
            assert forall|i: int| 0 <= i < a.amp_trace(id).len() implies #[trigger] t[i] == a.amp_trace(id)[i] by {
                assert(t.drop_last()[i] == t[i]);
            }
        }
        crate::api_spec::path_run::lemma_mtu_grew(a.path(id), b.path(id));
        assert forall|q: PathId| a.has(q) && (#[trigger] a.path(q)).mtu_ok implies b.path(q).mtu_ok by {
            if q != id {
                assert(b.path(q) == a.path(q));
            }
        }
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
            // the trace kept or continued, and no response owed without the slack for its datagram.
            o.paths.has(id),
            o.paths.amp_trace(id).len() <= self.paths.amp_trace(id).len(),
            forall|i: int| 0 <= i < o.paths.amp_trace(id).len() ==> #[trigger] self.paths.amp_trace(id)[i]
                == o.paths.amp_trace(id)[i],
            self.paths.path(id).responses.len() == 0 || self.paths.path(id).responses.len()
                == o.paths.path(id).responses.len() || o.slack(id),
            self.out_log@ == o.out_log@,
            forall|c: Seq<u8>| #[trigger] o.paths.path(id).dcids.contains(c) ==> self.paths.path(id).dcids.contains(c),
            self.paths.path(id).lone ==> o.paths.path(id).lone && self.paths.path(id).dcid == o.paths.path(id).dcid && self.paths.path(id).dcids
                == o.paths.path(id).dcids,
        ensures
            self.wf_amp(),
            self.wf_log_paths(),
            self.paths.amp_trace(id) == o.paths.amp_trace(id) ==> crate::api_spec::path_heard::tr_same(o.paths, self.paths),
            // QC6CUT6-R7: `id` kept validated if it was, `rs` alone.
            self.rs == o.rs && self.recv_h == o.recv_h && self.hs_path == o.hs_path && o.wf_epoch() && (o.paths.state_spec(id)
                is Validated ==> self.paths.state_spec(id) is Validated) ==> self.wf_epoch(),
    {
        if self.paths.amp_trace(id) == o.paths.amp_trace(id) {
            crate::api_spec::path_heard::lemma_tr_edit(o.paths, self.paths, id);
        }
        reveal(parts::wf_amp); reveal(parts::wf_log_paths);
        if self.rs == o.rs && self.recv_h == o.recv_h && self.hs_path == o.hs_path && o.wf_epoch() && (o.paths.state_spec(id) is Validated ==> self.paths.state_spec(id) is Validated) {
            assert forall|q: PathId| #[trigger] o.paths.state_spec(q) is Validated implies self.paths.state_spec(q) is Validated by {
                if q != id {
                    assert(self.paths.path(q) == o.paths.path(q));
                }
            }
            o.paths.lemma_wf();
            self.paths.lemma_wf();
            assert(self.paths.has(id));
            assert(crate::path::path_ok(o.paths.path(id)) && crate::path::path_ok(self.paths.path(id)));
            crate::api_spec::path_run::lemma_mtu_grew(o.paths.path(id), self.paths.path(id));
            if self.hs_path != id {
                assert(self.paths.path(self.hs_path) == o.paths.path(o.hs_path));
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
            assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_spent(self.paths, #[trigger] self.out_log@[i]) by {
                super::hist::lemma_spent_kept(o.paths, self.paths, id, self.out_log@[i]);
            }
        }
    }

    /// `self` is `o` with path `id` edited, its DCID and `peer_used` unchanged.
    pub(super) proof fn lemma_dcids_same(&self, o: Connection, id: PathId)
        requires
            o.wf_dcids(),
            o.wf_hist(),
            super::hist::proof_kept(o.paths, self.paths, o.hs_path) && o.paths.has(o.hs_path),
            kept(o.paths, self.paths, id),
            self.paths.path(id).dcid == o.paths.path(id).dcid,
            self.paths.path(id).peer_used == o.paths.path(id).peer_used,
            self.paths.path(id).dcids == o.paths.path(id).dcids,
            self.paths.path(id).peer_dcids == o.paths.path(id).peer_dcids,
            self.paths.path(id).lone ==> o.paths.path(id).lone,
            self.closed_spec() == o.closed_spec(),
            self.hs_path == o.hs_path,
            self.ids == o.ids,
            self.peer_cids == o.peer_cids,
            self.pend@.stranding == o.pend@.stranding,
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
            ) || (self.pend@.stranding || self.closed_spec()) && q == self.paths.active_spec() && !peer_has_cid(self.peer_cids.entries(), c)) by {
                assert(o.paths.has(q));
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
    pub(super) fn gate_packet(&self, path: PathId, len: usize, p: &PlainPacket, challenges: usize, Tracked(bud): Tracked<&mut Budget>) -> (ok: bool)
        requires
            self.wf(),
            challenges == count_ch(p.frames@),
            old(bud).n() >= c_gate(),
        ensures
            final(bud).asked() <= old(bud).asked(),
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
            now == old(self).now,
            old(bud).n() >= c_rp_add(),
            old(self).wf(),
            old(self).pend@ == pend_empty(),
            !old(self).recv(k).is_duplicate_spec(pn),
            !old(self).recv(k).received_pns().contains(pn),
            pn <= PN_MAX,
            // RFC 9001 §4.9.1: a Handshake packet is recorded once the Initial space is discarded.
            k is Handshake ==> !old(self).live(PacketKind::Initial),
            // RFC 9000 §8.1: and once it validated the address of the handshake's path.
            k is Handshake ==> old(self).paths.state_spec(old(self).hs_path) is Validated,
            // §14.2: ... which showed that it takes 1200 bytes.
            k is Handshake ==> old(self).paths.path(old(self).hs_path).mtu_ok,
            old(self).initial_done() || k is Handshake && old(self).live(k),
            old(self).live(k),
            old(self).phase_spec() is Open,
        ensures
            final(bud).asked() <= old(bud).asked() + crate::ask::m_cid(),
            old(bud).n() - final(bud).n() <= c_rp_add(),
            final(self).wf(),
            final(self).settled(),
            final(self).paths == old(self).paths,
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept_g(*old(self), 0),
            Connection::rs_left(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK): only the space's receive state and the idle timer move; `pn` joins the space's
            // received history (CACK-R1). And with the first Handshake packet the client's first connection ID goes out of use.
            *final(self) == (Connection { recv_i: final(self).recv_i, recv_h: final(self).recv_h, recv_1: final(self).recv_1, idle: final(self).idle,
                cid_updates: final(self).cid_updates, ..*old(self) }),
            forall|j: PacketKind| #[trigger] final(self).recv(j).received_pns() == if j == k {
                old(self).recv(k).received_pns().insert(pn)
            } else {
                old(self).recv(j).received_pns()
            },
            Connection::recv_moved(*old(self), *final(self), k, pn, eliciting),
            Connection::recv_others(*old(self), *final(self), k),
            Connection::dgram_frame(*old(self), *final(self)),
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); reveal(parts::wf_cidq); reveal(Connection::dgram_frame); reveal(Connection::recv_moved); }
        match k {
            PacketKind::Initial => self.recv_i.on_packet_b(pn, eliciting, now, Tracked(bud)),
            PacketKind::Handshake => {
                // The Initial keys went with this packet (RFC 9001 §4.9.1), and the ID the client chose for them goes too. Not before: a
                // connection that ends with no Handshake packet processed keeps the ID until its state is dropped.
                let first = self.recv_h.largest().is_none();
                proof { self.recv_h.lemma_wf(); }
                self.recv_h.on_packet_b(pn, eliciting, now, Tracked(bud));
                if first {
                    let ghost l0 = self.cid_updates@;
                    self.cid_updates.push(CidUpdate::Remove(crate::mem::exact_copy_in(self.ids.odcid(), Tracked(byteq::budget::Budget::room(bud, self.ids@.odcid.len())))));
                    proof {
                        lemma_adds_push(l0, self.cid_updates@.last());
                        assert(l0.push(self.cid_updates@.last()) =~= self.cid_updates@);
                        super::cid_route::lemma_route_drop_od(self.routed_g@, self.dirty_g@ == 0, l0, self.ids@.odcid,
                            self.issued_g@, self.cid_updates@.last());
                        assert(cids_only(self.cid_updates@));
                    }
                }
            },
            PacketKind::OneRtt => self.recv_1.on_packet_b(pn, eliciting, now, Tracked(bud)),
        }
        self.idle.on_packet_processed(now);
        proof {
            assert(k is Handshake ==> self.recv_h.received_pns().contains(pn));
            let o = *old(self);
            assert(self.recv(k).received_pns() == o.recv(k).received_pns().insert(pn));
            assert(!o.recv(k).received_pns().contains(pn)) by {
                o.recv(k).lemma_wf();
                assert(o.recv(k).whole());
            }
            assert(self.recv(k).received_pns().contains(pn));
            assert(Connection::idle_rx(o, *self));
            assert(self.wf_epoch()) by {
                assert(o.wf_epoch());
                reveal(parts::wf_epoch);
            }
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
        first: bool,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            // A further pass (`api_spec::passes`) goes on where the one before it left the connection.
            first || old(self).mid(path, now),
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_dgram(crate::protect::plains_view(packets@)) + c_open(),
        ensures
            final(self).amp_grew(*old(self)),
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plains_load(crate::protect::plains_view(packets@)) + crate::ask::m_cid() + crate::ask::m_new_path(),
            // 0x1000 of the cap is left to the caller (`pipeline::receive_b`: the reset tokens compared).
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + 0x1000 <= old(bud).asked() + crate::api_spec::mem_ask::m_c_datagram(crate::crypto_count::plains_load(crate::protect::plains_view(packets@))),
            Self::on_datagram_ensures_b(*old(self), *final(self), path, datagram_len, packets, error, now, rand, first),
            old(bud).n() - final(bud).n() <= c_dgram(crate::protect::plains_view(packets@)),
            // Nothing handed over: nothing freed, nothing done.
            packets@.len() == 0 && error is None ==> old(bud).n() - final(bud).n() <= 0,
            Connection::rs_left(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            conn_shut_now(old(self).view_spec(), final(self).view_spec()),
            // QS4-R2: the streams take a step (`conn_peer_step`), the peer limits kept.
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), packets_frames(crate::protect::plains_view(packets@)), None),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
            old(self).view_spec().streams.streams is None ==> final(self).view_spec().streams.streams is None,
            // H34F-R14: the events appended weigh at most the packets' load.
            h3s_events_load(ev_pushed(old(self).view_spec().streams.events, final(self).view_spec().streams.events))
                <= plains_load(crate::protect::plains_view(packets@)),
            // The frame (G2).
            crate::api_spec::conn_step::frame_on_datagram(old(self).view_spec(), final(self).view_spec()),
            // N7 (COORD-R3): at most the datagram's path added.
            conn_paths_within(old(self).view_spec(), final(self).view_spec(), path),
            conn_paths_fresh(old(self).view_spec(), final(self).view_spec()),
            crate::api_spec::conn_paths::conn_chals_in(old(self).view_spec(), final(self).view_spec(), rand@, first),
            // What a further pass starts from; behind a 1-RTT packet, its datagram's last, there is none.
            has_short(crate::protect::plains_view(packets@)) || !(final(self).phase_spec() is Open) || final(self).mid(path, now),
            // §17.4: the spin bit is kept.
            conn_spin_kept(old(self).view_spec(), final(self).view_spec()),
            // RFC 9000 §9.3, §9.3.3: a move leaves both paths asked.
            crate::api_spec::conn_paths::conn_moved_asked(old(self).view_spec(), final(self).view_spec()),
            // §8.2.1: the second validation is put off only for want of a draw.
            crate::api_spec::conn_paths::conn_probes_kept(old(self).view_spec(), final(self).view_spec()),
            // RFC 9001 §4.9: a Handshake packet is processed only if the datagram has one.
            crate::api_spec::crypto_log::hs_moved_by(old(self).view_spec(), final(self).view_spec(), crate::protect::plains_view(packets@)),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            old(self).phase_spec() is Open && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && datagram_refused(old(self).out_log(), crate::protect::plains_view(packets@), error_code(error), c)),
            // Rule 6: an error whose packet passes the gate ends the connection (RFC 9000 §11).
            final(self).error_ends(path, datagram_len, crate::protect::plains_view(packets@), error),
            // N9: the CIDs issued are `rand`'s.
            conn_issued_by(old(self).view_spec(), final(self).view_spec(), rand_cids(rand@)),
            // Nothing is sent, a NEW_CONNECTION_ID neither.
            final(self).view_spec().cids.local_cids.sent_spec() == old(self).view_spec().cids.local_cids.sent_spec(),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            conn_frames_judged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
            crate::rfc_conn::conn_rx_logged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, now, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
            final(self).phase_spec() is Open && crate::api_spec::conn_paths::v_wants_id(final(self).view_spec()) ==> final(self).view_spec().redraw_at == final(self).view_spec().now,
    {
        hide(Connection::on_datagram_ensures_b);
        let ghost o_rk = *self;
        let r_rk = {
            let ghost pv = crate::protect::plains_view(packets@);
            self.on_datagram_body_b(path, datagram_len, packets, error, now, rand, first, Tracked(bud));
            let ghost m = *self;
            let ghost l = Connection::lemma_dgram_logged(o_rk, m, path, datagram_len, now, pv, crate::protect::error_view(error));
            self.rx_log = Ghost(l);
            proof {
                assert(*self == (Connection { rx_log: Ghost(l), ..m }));
                Connection::lemma_dgram_ensures(o_rk, m, *self, path, datagram_len, packets, error, now, rand, first);
                Connection::lemma_relogged_rest(o_rk, m, *self, path, datagram_len, pv, error, rand@);
                Connection::lemma_dgram_views(*old(self), *self, packets_frames(pv), rand@, first);
                assert(Connection::probes_kept(*old(self), *self));
            }
        };
        r_rk
    }

    /// `on_datagram_ensures_b` of the connection `c`, which is `m` with the datagram's packets logged: `m` is as `on_datagram_body_b`
    /// leaves it, the rest of the `requires` as `lemma_dgram_logged` says it.
    #[verifier::spinoff_prover]
    proof fn lemma_dgram_ensures(
        o: Connection,
        m: Connection,
        c: Connection,
        path: PathId,
        len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        first: bool,
    )
        requires
            c == (Connection { rx_log: c.rx_log, ..m }),
            m.wf() && m.settled(),
            m.out_log() == o.out_log(),
            m.crypto_kept_g(o, plains_crypto(crate::protect::plains_view(packets@))),
            !(o.phase_spec() is Open) ==> m.crypto_kept(o),
            first && o.has_path(path) && !(o.phase_spec() is Draining) && !(o.phase_spec() is Closed) ==> recv_counted(o.amp_trace(path), m.amp_trace(path), len as nat),
            packets@.len() == 0 && o.phase_spec() is Open ==> (error matches Some((_, h)) && o.gate_spec(path, len, &h) && o.has_path(path) ==> m.phase_spec() is Closing),
            packets@.len() == 0 && o.phase_spec() is Open ==> (!(error matches Some((_, h)) && o.gate_spec(path, len, &h)) ==> m.phase_spec() is Open),
            m.now == crate::api_spec::ld_run::clamped(now, o.now),
            Connection::dgram_out(o, m),
            Connection::rx_steps(o, m, RxCx { path, packets: crate::protect::plains_view(packets@), now: m.now, tp: o.peer_ack_tp_spec(), at: o.paths.active_spec(), len: len as nat, rand: rand@ }, first),
            m.crypto_came(o, crate::protect::plains_view(packets@)) ==> c.crypto_came(o, crate::protect::plains_view(packets@)),
            m.crypto_came(o, crate::protect::plains_view(packets@)),
            c.rx_rec_req(o, path) == m.rx_rec_req(o, path),
            crate::rfc_conn::conn_rx_logged(o.view_spec(), c.view_spec(), path, len, now, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
            exists|took: Seq<bool>| took.len() == crate::protect::plains_view(packets@).len() && #[trigger] c.dgram_in(o, crate::protect::plains_view(packets@), took, crate::protect::error_view(error))
                && (c.phase_spec() is Open ==> c.dgram_took(o, path, crate::protect::plains_view(packets@), took))
                && crate::rfc_conn::conn_took_logged(o.view_spec(), c.view_spec(), path, len, now, crate::protect::plains_view(packets@), crate::protect::error_view(error), took),
        ensures
            Self::on_datagram_ensures_b(o, c, path, len, packets, error, now, rand, first),
            crate::api_spec::crypto_log::hs_moved_by(o.view_spec(), c.view_spec(), crate::protect::plains_view(packets@)),
    {
        let pv = crate::protect::plains_view(packets@);
        Connection::lemma_shut_logs_none(o, c, path, len, now, pv, crate::protect::error_view(error));
        Connection::lemma_relogged_rest(o, m, c, path, len, pv, error, rand@);
        Connection::lemma_dgram_recs(o, c, RxCx { path, packets: pv, now: c.now, tp: o.peer_ack_tp_spec(), at: o.paths.active_spec(), len: len as nat, rand: rand@ }, first);
    }

    /// A connection that is not open logs no packet.
    proof fn lemma_shut_logs_none(o: Connection, c: Connection, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            crate::rfc_conn::conn_rx_logged(o.view_spec(), c.view_spec(), path, len, now, ps, e),
        ensures
            !(o.phase_spec() is Open) ==> c.rx_log@ == o.rx_log@,
    {
        reveal(crate::rfc_conn::conn_rx_logged);
        super::bridge::lemma_bridge_phase_spec();
    }

    /// `lemma_relogged` for the rest of what `on_datagram_b` says of the connection.
    #[verifier::spinoff_prover]
    proof fn lemma_relogged_rest(o: Connection, m: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, PlainPacket)>, rand: Seq<u8>)
        requires
            c == (Connection { rx_log: c.rx_log, ..m }),
        ensures
            m.wf() ==> c.wf(),
            m.settled() ==> c.settled(),
            m.crypto_kept(o) && c.rx_log == m.rx_log ==> c.crypto_kept(o),
            forall|n: nat| #[trigger] m.crypto_kept_g(o, n) ==> c.crypto_kept_g(o, n),
            c.amp_trace(path) == m.amp_trace(path),
            c.ld_run() == m.ld_run(),
            c.rs_view() == m.rs_view(),
            c.rx_paths(o, len as nat, rand) == m.rx_paths(o, len as nat, rand),
            Connection::rs_left(o, m) ==> Connection::rs_left(o, c),
            Connection::dgram_out(o, m) ==> Connection::dgram_out(o, c),
            forall|first: bool| #[trigger] Connection::n9_in(o, m, rand, first) ==> Connection::n9_in(o, c, rand, first),
            forall|now: u64| #[trigger] m.mid(path, now) ==> c.mid(path, now),
            Connection::moved_asked(o, m) ==> Connection::moved_asked(o, c),
            Connection::paths_within(o, m, path) ==> Connection::paths_within(o, c, path),
            m.error_ends(path, len, ps, e) ==> c.error_ends(path, len, ps, e),
            Connection::shut_after(o, m) ==> conn_shut_now(o.view_spec(), c.view_spec()),
    {
        Connection::lemma_shut_view(o, c);
        assert(forall|k: PacketKind| #[trigger] c.sent(k) == m.sent(k));
    }

    /// What the recovery's events of a datagram say of the burst and of the Handshake packets.
    proof fn lemma_dgram_recs(o: Connection, c: Connection, cx: RxCx, first: bool)
        requires
            Connection::dgram_out(o, c),
            Connection::rx_steps(o, c, cx, first),
            cx.now == c.now,
            exists|took: Seq<bool>, e: Option<(u64, SpecPlain)>| took.len() == cx.packets.len() && #[trigger] c.dgram_in(o, cx.packets, took, e),
        ensures
            rx_rec_steps(o.rs_view(), c.rs_view(), o.ld_run(), c.ld_run(), cx.path, cx.packets, c.now_spec(), cx.tp, c.rx_rec_req(o, cx.path), paths_in(c.rx_paths(o, cx.len, cx.rand), first)),
            rx_burst_step(o.rs_view(), c.rs_view(), c.rx_rec_req(o, cx.path)),
            crate::api_spec::crypto_log::hs_moved_by(o.view_spec(), c.view_spec(), cx.packets),
    {
        lemma_rx_burst(o.rs_view(), c.rs_view(), o.ld_run(), c.ld_run(), cx.path, cx.packets, cx.now, cx.tp, c.rx_rec_req(o, cx.path), paths_in(c.rx_paths(o, cx.len, cx.rand), first));
        Connection::lemma_hs_moved(o, c, cx.path, cx.packets, cx.now, cx.tp, paths_in(c.rx_paths(o, cx.len, cx.rand), first));
    }

    /// What a datagram's frame gives over the views.
    proof fn lemma_dgram_views(o: Connection, c: Connection, src: ISet<SpecFrame>, rand: Seq<u8>, first: bool)
        requires
            o.wf(),
            c.wf(),
            Connection::streams_rx(o, c, src),
            Connection::rs_left(o, c),
            Connection::dgram_out(o, c),
            Connection::n9_in(o, c, rand, first),
            Connection::moved_asked(o, c),
            Connection::probes_kept(o, c),
        ensures
            conn_peer_step(o.view_spec(), c.view_spec()),
            crate::api_spec::conn_paths::conn_probes_kept(o.view_spec(), c.view_spec()),
            conn_limits_kept(o.view_spec(), c.view_spec()),
            o.view_spec().streams.streams is None ==> c.view_spec().streams.streams is None,
            conn_hist_step(o.view_spec(), c.view_spec(), src, None),
            conn_turn(o.view_spec(), c.view_spec()),
            Connection::rx_ended(o, c) <==> conn_rx_ended(o.view_spec(), c.view_spec()),
            conn_rec_kept(o.view_spec(), c.view_spec()),
            conn_issued_by(o.view_spec(), c.view_spec(), rand_cids(rand)),
            crate::api_spec::conn_paths::conn_chals_in(o.view_spec(), c.view_spec(), rand, first),
            conn_spin_kept(o.view_spec(), c.view_spec()),
            crate::api_spec::conn_paths::conn_moved_asked(o.view_spec(), c.view_spec()),
    {
        Connection::lemma_conn_rx(o, c, src);
        Connection::lemma_conn_rx_ended(o, c);
        lemma_rs_kept_view(o, c);
        Connection::lemma_op_fields(o, c, rand, first);
        Connection::lemma_moved_asked_view(o, c);
    }

    /// What `moved_asked` says, over the views.
    #[verifier::spinoff_prover]
    proof fn lemma_moved_asked_view(o: Connection, c: Connection)
        requires
            Connection::moved_asked(o, c),
        ensures
            crate::api_spec::conn_paths::conn_moved_asked(o.view_spec(), c.view_spec()),
    {
        super::bridge::lemma_bridge_pto_spec();
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_now_spec();
    }

    /// The packets processed, logged: `m` is the connection before `on_datagram_b` logs them.
    #[verifier::spinoff_prover]
    proof fn lemma_dgram_logged(o: Connection, m: Connection, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>) -> (l: Seq<crate::api_spec::conn_view::RxPkt>)
        requires
            m.took_all(o, path, len, ps, e),
            conn_frames_judged(o.view_spec(), m.view_spec(), path, len, ps, e),
            Connection::streams_rx(o, m, packets_frames(ps)),
        ensures
            ({
                let c = Connection { rx_log: Ghost(l), ..m };
                &&& conn_frames_judged(o.view_spec(), c.view_spec(), path, len, ps, e)
                &&& crate::rfc_conn::conn_rx_logged(o.view_spec(), c.view_spec(), path, len, now, ps, e)
                &&& exists|took: Seq<bool>| took.len() == ps.len() && #[trigger] c.dgram_in(o, ps, took, e) && (c.phase_spec() is Open ==> c.dgram_took(o, path, ps, took))
                    && crate::rfc_conn::conn_took_logged(o.view_spec(), c.view_spec(), path, len, now, ps, e, took)
                &&& Connection::streams_rx(o, c, packets_frames(ps))
                &&& m.tx_pns_same(o) ==> c.tx_pns_same(o)
                &&& m.crypto_came(o, ps) ==> c.crypto_came(o, ps)
                &&& c.rx_rec_req(o, path) == m.rx_rec_req(o, path)
            }),
    {
        let took = m.lemma_n_open(o, path, len, ps, e);
        assert(o.view_spec().ld == o.ld_run() && m.view_spec().ld == m.ld_run());
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_peer_ack_tp_spec();
        let l = crate::rfc_conn::lemma_rx_logged(o.view_spec(), m.view_spec(), path, len, now, ps, e, took);
        let c = Connection { rx_log: Ghost(l), ..m };
        Connection::lemma_relogged(o, m, c, path);
        assert(c.dgram_in(o, ps, took, e));
        assert(c.view_spec() == (crate::api_spec::conn_view::SpecConn { rx_log: l, ..m.view_spec() }));
        l
    }

    /// `lemma_relogged` for the streams and the ground of a silent end.
    proof fn lemma_relogged_rx(o: Connection, m: Connection, c: Connection)
        requires
            c == (Connection { rx_log: c.rx_log, ..m }),
        ensures
            forall|src: ISet<SpecFrame>| Connection::streams_rx(o, m, src) ==> #[trigger] Connection::streams_rx(o, c, src),
    {
        Connection::lemma_ended_same(m, c);
        assert forall|q: PathId| #[trigger] c.is_home(q) == m.is_home(q) by {}
        assert(m.stranded() ==> c.stranded());
        assert(forall|k: PacketKind| #[trigger] c.crypto_held(k) == m.crypto_held(k));
        assert(c.rx_measure() == m.rx_measure());
        assert(c.crypto_backlog() == m.crypto_backlog());
        assert(c.rec_w() == m.rec_w());
        assert(m.closed_retired() ==> c.closed_retired());
        assert(c.phase_spec() == m.phase_spec() && c.close_spec() == m.close_spec());
        assert(c.streams == m.streams && c.events@ == m.events@);
        assert(Connection::ended_less(o, m) ==> Connection::ended_less(o, c));
        assert(Connection::rx_ended(o, m) ==> Connection::rx_ended(o, c));
        assert(Connection::no_revival(o, m) ==> Connection::no_revival(o, c));
        assert forall|src: ISet<SpecFrame>| Connection::streams_rx(o, m, src) implies #[trigger] Connection::streams_rx(o, c, src) by {
            let n = ev_pushed(o.events@, m.events@);
            if let Some(s0) = o.streams {
                if m.streams is None {
                    let s1 = choose|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n);
                    assert(s1.wf() && peer_step(s0, s1, n));
                }
            }
        }
    }

    /// `lemma_relogged` for the packets processed.
    proof fn lemma_relogged_took(o: Connection, m: Connection, c: Connection, path: PathId)
        requires
            c == (Connection { rx_log: c.rx_log, ..m }),
        ensures
            forall|ps: Seq<SpecPlain>, took: Seq<bool>, e: Option<(u64, SpecPlain)>| #[trigger] m.dgram_in(o, ps, took, e) ==> c.dgram_in(o, ps, took, e),
            forall|ps: Seq<SpecPlain>, took: Seq<bool>| #[trigger] m.dgram_took(o, path, ps, took) ==> c.dgram_took(o, path, ps, took),
    {
        assert(forall|k: PacketKind| #[trigger] c.crypto_frames(k) == m.crypto_frames(k));
        assert(forall|k: PacketKind| #[trigger] c.recv(k) == m.recv(k));
        assert forall|ps: Seq<SpecPlain>, took: Seq<bool>, e: Option<(u64, SpecPlain)>| #[trigger] m.dgram_in(o, ps, took, e) implies c.dgram_in(o, ps, took, e) by {
            reveal(Connection::dgram_in);
            assert(e matches Some((_, h)) ==> c.refused_new(o, ps, took, h) == m.refused_new(o, ps, took, h));
        }
        assert forall|ps: Seq<SpecPlain>, took: Seq<bool>| #[trigger] m.dgram_took(o, path, ps, took) implies c.dgram_took(o, path, ps, took) by {
            reveal(Connection::dgram_took);
        }
    }

    /// The log is read by nothing the datagram's clauses are about.
    proof fn lemma_relogged(o: Connection, m: Connection, c: Connection, path: PathId)
        requires
            c == (Connection { rx_log: c.rx_log, ..m }),
        ensures
            m.tx_pns_same(o) ==> c.tx_pns_same(o),
            forall|ps: Seq<SpecPlain>| #[trigger] m.crypto_came(o, ps) ==> c.crypto_came(o, ps),
            c.rx_rec_req(o, path) == m.rx_rec_req(o, path),
            forall|src: ISet<SpecFrame>| Connection::streams_rx(o, m, src) ==> #[trigger] Connection::streams_rx(o, c, src),
            forall|ps: Seq<SpecPlain>, took: Seq<bool>, e: Option<(u64, SpecPlain)>| #[trigger] m.dgram_in(o, ps, took, e) ==> c.dgram_in(o, ps, took, e),
            forall|ps: Seq<SpecPlain>, took: Seq<bool>| #[trigger] m.dgram_took(o, path, ps, took) ==> c.dgram_took(o, path, ps, took),
    {
        Connection::lemma_relogged_rx(o, m, c);
        Connection::lemma_relogged_took(o, m, c, path);
        assert(forall|k: PacketKind| #[trigger] c.crypto_frames(k) == m.crypto_frames(k));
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
        first: bool,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            // A further pass (`api_spec::passes`) goes on where the one before it left the connection.
            first || old(self).mid(path, now),
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_dgram(crate::protect::plains_view(packets@)) + c_open(),
        ensures
            final(self).amp_grew(*old(self)),
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plains_load(crate::protect::plains_view(packets@)) + crate::ask::m_cid() + crate::ask::m_new_path(),
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + 0x1000 <= old(bud).asked() + crate::api_spec::mem_ask::m_c_datagram(crate::crypto_count::plains_load(crate::protect::plains_view(packets@))),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).took_all(*old(self), path, datagram_len, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            Connection::shut_after(*old(self), *final(self)),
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
            // §8.1: a datagram on a known path is counted by its first pass, and nothing after undoes the count.
            first && old(self).has_path(path) && !(old(self).phase_spec() is Draining) && !(old(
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
            Connection::streams_rx(*old(self), *final(self), packets_frames(crate::protect::plains_view(packets@))),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            // G2: the datagram's frame.
            Connection::probes_kept(*old(self), *final(self)),
            Connection::dgram_out(*old(self), *final(self)),
            // RFC 9000 §9.3, §9.3.3: a move leaves both paths asked.
            Connection::moved_asked(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK): the recovery's events, sound, in order and complete.
            Connection::rx_steps(*old(self), *final(self), RxCx {
                path,
                packets: crate::protect::plains_view(packets@),
                now: final(self).now,
                tp: old(self).peer_ack_tp_spec(),
                at: old(self).paths.active_spec(),
                len: datagram_len as nat,
                rand: rand@,
            }, first),
            final(self).crypto_came(*old(self), crate::protect::plains_view(packets@)),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            old(self).phase_spec() is Open && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && datagram_refused(old(self).out_log(), crate::protect::plains_view(packets@), error_code(error), c)),
            final(self).now == crate::api_spec::ld_run::clamped(now, old(self).now),
            // Rule 6: an error whose packet passes the gate ends the connection (RFC 9000 §11).
            final(self).error_ends(path, datagram_len, crate::protect::plains_view(packets@), error),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_in(*old(self), *final(self), rand@, first),
            // What a further pass starts from; behind a 1-RTT packet, its datagram's last, there is none.
            has_short(crate::protect::plains_view(packets@)) || !(final(self).phase_spec() is Open) || final(self).mid(path, now),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            conn_frames_judged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
            // RFC 9000 §5.1.1: an ID still short is drawn again at once (`arm_redraw`).
            final(self).phase_spec() is Open && crate::api_spec::conn_paths::v_wants_id(final(self).view_spec()) ==> final(self).redraw_at == final(self).now,
    {
        let ghost pv = crate::protect::plains_view(packets@);
        proof {
            self.lemma_conn_open_debt();
            if crate::api_spec::mem_ask::sized() {
                crate::api_spec::mem_ask::lemma_sized();
                assert((max_entries() + 1) * crate::streams::entry_node() <= (max_entries() + 1) * 640) by (nonlinear_arith)
                    requires
                        crate::streams::entry_node() <= 640,
                ;
            }
        }
        // Everything handed over is freed in this call, on every path: charged once, here.
        if packets.len() > 0 || error.is_some() {
            tick_pdrop(&packets, Tracked(bud));
            tick(Tracked(bud), 27);
            proof {
                assert(c_dgfix() == 27);
            }
        }
        let ghost e0 = error;
        let ghost now0 = now;
        self.on_arrived_b(path, datagram_len, packets, error, now, rand, first, Tracked(bud));
        let ghost m = *self;
        let now = self.now;
        self.arm_redraw(now);
        proof {
            let cx = RxCx { path, packets: pv, now: self.now, tp: old(self).peer_ack_tp_spec(), at: old(self).paths.active_spec(), len: datagram_len as nat, rand: rand@ };
            Connection::lemma_armed(*old(self), m, *self, cx, crate::protect::error_view(e0), packets_frames(pv), first, e0, now0);
        }
    }

    /// What the datagram's processing left holds with the redraw armed: none of it reads `redraw_at`.
    proof fn lemma_armed(o: Connection, m: Connection, c: Connection, cx: RxCx, e: Option<(u64, SpecPlain)>, src: ISet<SpecFrame>, first: bool, er: Option<(u64, PlainPacket)>, at: u64)
        requires
            c == (Connection { redraw_at: c.redraw_at, ..m }),
        ensures
            m.wf() ==> c.wf(),
            m.settled() ==> c.settled(),
            c.open_ask() == m.open_ask(),
            c.phase_spec() == m.phase_spec() && c.close_spec() == m.close_spec() && c.now == m.now && c.out_log() == m.out_log(),
            c.amp_trace(cx.path) == m.amp_trace(cx.path),
            Connection::paths_within(o, m, cx.path) ==> Connection::paths_within(o, c, cx.path),
            Connection::shut_after(o, m) ==> Connection::shut_after(o, c),
            m.crypto_kept_g(o, plains_crypto(cx.packets)) ==> c.crypto_kept_g(o, plains_crypto(cx.packets)),
            m.crypto_kept(o) ==> c.crypto_kept(o),
            Connection::ev_load(o, c) == Connection::ev_load(o, m),
            Connection::probes_kept(o, m) ==> Connection::probes_kept(o, c),
            Connection::dgram_out(o, m) ==> Connection::dgram_out(o, c),
            Connection::moved_asked(o, m) ==> Connection::moved_asked(o, c),
            m.error_ends(cx.path, cx.len as usize, cx.packets, er) ==> c.error_ends(cx.path, cx.len as usize, cx.packets, er),
            Connection::n9_in(o, m, cx.rand, first) ==> Connection::n9_in(o, c, cx.rand, first),
            m.mid(cx.path, at) ==> c.mid(cx.path, at),
            m.took_all(o, cx.path, cx.len as usize, cx.packets, e) ==> c.took_all(o, cx.path, cx.len as usize, cx.packets, e),
            Connection::rs_left(o, m) ==> Connection::rs_left(o, c),
            Connection::streams_rx(o, m, src) ==> Connection::streams_rx(o, c, src),
            Connection::rx_steps(o, m, cx, first) ==> Connection::rx_steps(o, c, cx, first),
            m.crypto_came(o, cx.packets) ==> c.crypto_came(o, cx.packets),
            conn_frames_judged(o.view_spec(), m.view_spec(), cx.path, cx.len as usize, cx.packets, e)
                ==> conn_frames_judged(o.view_spec(), c.view_spec(), cx.path, cx.len as usize, cx.packets, e),
    {
        let (path, len, pv) = (cx.path, cx.len as usize, cx.packets);
        assert forall|k: PacketKind| #![trigger c.sent(k)] #![trigger m.sent(k)] c.sent(k) == m.sent(k) by {}
        assert forall|k: PacketKind| #![trigger c.live(k)] #![trigger m.live(k)] c.live(k) == m.live(k) by {}
        assert forall|k: PacketKind| #![trigger c.recv(k)] #![trigger m.recv(k)] c.recv(k) == m.recv(k) by {}
        assert forall|k: PacketKind| #![trigger c.crypto_frames(k)] #![trigger m.crypto_frames(k)] c.crypto_frames(k) == m.crypto_frames(k) by {}
        assert(c.rx_rec_req(o, path).recorded =~= m.rx_rec_req(o, path).recorded);
        assert(c.rx_rec_req(o, path).validated =~= m.rx_rec_req(o, path).validated);
        assert(c.rx_rec_req(o, path) == m.rx_rec_req(o, path));
        assert(c.stranded() == m.stranded());
        assert(c.pto_spec() == m.pto_spec() && c.lc == m.lc && c.now == m.now);
        assert(Connection::shut_on(o, m) == Connection::shut_on(o, c));
        assert(c.rx_measure() == m.rx_measure() && c.crypto_backlog() == m.crypto_backlog() && c.rec_w() == m.rec_w());
        assert forall|k: PacketKind| #![trigger c.crypto_held(k)] #![trigger m.crypto_held(k)] c.crypto_held(k) == m.crypto_held(k) by {}
        assert(c.closed_retired() == m.closed_retired());
        assert(Connection::ended_less(o, m) == Connection::ended_less(o, c));
        assert(c.closes() == m.closes() && c.close_spec() == m.close_spec() && c.phase_spec() == m.phase_spec());
        let (vm, vc) = (m.view_spec(), c.view_spec());
        assert(vc == SpecConn { redraw_at: c.redraw_at, ..vm });
        if conn_frames_judged(o.view_spec(), vm, path, len, pv, e) {
            lemma_frames_redraw(o.view_spec(), path, len, pv, vm, vc, e);
        }
        Connection::lemma_armed_took(o, m, c, cx, e);
    }

    /// `lemma_armed`'s half for the frames taken.
    proof fn lemma_armed_took(o: Connection, m: Connection, c: Connection, cx: RxCx, e: Option<(u64, SpecPlain)>)
        requires
            c == (Connection { redraw_at: c.redraw_at, ..m }),
        ensures
            m.took_all(o, cx.path, cx.len as usize, cx.packets, e) ==> c.took_all(o, cx.path, cx.len as usize, cx.packets, e),
    {
        let (path, len, pv) = (cx.path, cx.len as usize, cx.packets);
        assert forall|k: PacketKind| #![trigger c.sent(k)] #![trigger m.sent(k)] c.sent(k) == m.sent(k) by {}
        assert forall|k: PacketKind| #![trigger c.live(k)] #![trigger m.live(k)] c.live(k) == m.live(k) by {}
        assert forall|k: PacketKind| #![trigger c.recv(k)] #![trigger m.recv(k)] c.recv(k) == m.recv(k) by {}
        assert forall|k: PacketKind| #![trigger c.crypto_frames(k)] #![trigger m.crypto_frames(k)] c.crypto_frames(k) == m.crypto_frames(k) by {}
        assert(c.rx_rec_req(o, path).recorded =~= m.rx_rec_req(o, path).recorded);
        assert(c.rx_rec_req(o, path).validated =~= m.rx_rec_req(o, path).validated);
        assert(c.rx_rec_req(o, path) == m.rx_rec_req(o, path));
        assert(c.stranded() == m.stranded());
        assert(c.pto_spec() == m.pto_spec() && c.lc == m.lc && c.now == m.now);
        assert(Connection::shut_on(o, m) == Connection::shut_on(o, c));
        assert(c.rx_measure() == m.rx_measure() && c.crypto_backlog() == m.crypto_backlog() && c.rec_w() == m.rec_w());
        assert forall|k: PacketKind| #![trigger c.crypto_held(k)] #![trigger m.crypto_held(k)] c.crypto_held(k) == m.crypto_held(k) by {}
        assert(c.closed_retired() == m.closed_retired());
        assert(Connection::ended_less(o, m) == Connection::ended_less(o, c));
        assert(c.closes() == m.closes() && c.close_spec() == m.close_spec() && c.phase_spec() == m.phase_spec());
        let (vm, vc) = (m.view_spec(), c.view_spec());
        assert(vc == SpecConn { redraw_at: c.redraw_at, ..vm });
        if conn_frames_judged(o.view_spec(), vm, path, len, pv, e) {
            lemma_frames_redraw(o.view_spec(), path, len, pv, vm, vc, e);
        }
        reveal(Connection::took_all);
        if m.took_all(o, path, len, pv, e) {
            let took = choose|took: Seq<bool>| #[trigger] m.took_by(o, path, pv, e, took) && conn_marked(o.view_spec(), m.view_spec(), path, len, pv, e, took);
            reveal(Connection::dgram_took);
            assert(c.peer_ack_tp_spec() == m.peer_ack_tp_spec() && c.ld_run() == m.ld_run() && c.now == m.now && c.paths == m.paths);
            reveal(Connection::dgram_in);
            assert(c.dgram_in(o, pv, took, e));
            assert(c.cut_took(o, pv, took));
            assert(c.phase_spec() is Open ==> c.dgram_took(o, path, pv, took));
            assert(c.took_by(o, path, pv, e, took));
            lemma_marked_redraw(o.view_spec(), path, len, pv, vm, vc, e, took);
        }
    }

    /// An ID still short is drawn again at `at` (`next_timeout`): a draw was refused, or the call made none.
    pub(super) fn arm_redraw(&mut self, at: u64)
        requires
            old(self).wf(),
        ensures
            *final(self) == (Connection { redraw_at: final(self).redraw_at, ..*old(self) }),
            final(self).phase_spec() is Open && crate::api_spec::conn_paths::v_wants_id(final(self).view_spec())
                ==> final(self).redraw_at == at,
            final(self).redraw_at == at || final(self).redraw_at == old(self).redraw_at,
    {
        if !matches!(self.lc.phase(), Phase::Open) || !self.complete {
            return;
        }
        let limit = match &self.peer_tp {
            Some(t) => t.active_connection_id_limit,
            None => return,
        };
        let n = self.local_cids.active_len() as u64;
        if n < limit && n < crate::cid::ISSUE_CAP_ACTIVE && self.local_cids.ever_len() < crate::cid::ISSUE_CAP_LIFETIME {
            self.redraw_at = at;
        }
    }

    /// What the arrival left of the paths and of the connection's own fields stays through the datagram (split from `on_arrived_b`
    /// for the rlimit).
    proof fn lemma_arrived_moved(o: Connection, sc: Connection, c: Connection, path: PathId, len: nat)
        requires
            o.wf(),
            sc == (Connection { now: sc.now, chal_used: sc.chal_used, paths: sc.paths, ..o }),
            sc.paths.ids() == o.paths.ids(),
            sc.paths.active_spec() == o.paths.active_spec(),
            Connection::counted(o.paths, sc.paths, path, len),
            forall|q: PathId| #[trigger] crate::api_spec::conn_paths::path_unprobed(sc.paths, q) ==> crate::api_spec::conn_paths::path_unprobed(o.paths, q),
            Connection::paths_within(sc, c, path),
            Connection::moved_asked(sc, c),
            Connection::probes_kept(sc, c),
            Connection::dgram_out(sc, c),
        ensures
            Connection::paths_within(o, c, path),
            Connection::moved_asked(o, c),
            Connection::probes_kept(o, c),
            Connection::dgram_out(o, c),
    {
        assert forall|q: PathId| #[trigger] o.paths.has(q) implies sc.paths.has(q) by {}
        assert forall|q: PathId| #[trigger] c.paths.has(q) implies o.paths.has(q) || q == path by {
            assert(sc.paths.has(q) == o.paths.has(q));
        }
        assert forall|q: PathId| #[trigger] c.paths.has(q) implies o.paths.has(q) || !o.paths.ever(q) by {
            assert(sc.paths.has(q) == o.paths.has(q));
            assert(sc.paths.ever(q) == o.paths.ever(q));
        }
        assert forall|q: PathId| #[trigger] o.paths.has(q) implies c.paths.has(q) by {
            assert(sc.paths.has(q));
        }
    }

    /// `on_arrived_b` on a connection that takes no datagram (split from it for the rlimit): only the clock moved.
    proof fn lemma_arrived_none(o: Connection, c: Connection, path: PathId, len: usize, pv: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, rand: Seq<u8>)
        requires
            o.wf(),
            o.phase_spec() is Draining || o.phase_spec() is Closed,
            c == (Connection { now: c.now, chal_used: c.chal_used, ..o }),
            c.chal_used == 0,
            o.now <= c.now,
        ensures
            conn_frames_judged(o.view_spec(), c.view_spec(), path, len, pv, e),
            Connection::retired_same(o, c) && o.closed_retired() ==> c.closed_retired(),
            Connection::rx_ended(o, c),
            Connection::paths_within(o, c, path),
            Connection::rs_left(o, c),
            Connection::moved_asked(o, c),
            Connection::probes_kept(o, c),
            Connection::n9_op(o, c, rand),
            Connection::streams_rx(o, c, packets_frames(pv)),
            Connection::ev_load(o, c) == 0,
            Connection::dgram_out(o, c),
            c.crypto_came(o, pv),
            Connection::rx_steps(o, c, RxCx { path, packets: pv, now: c.now, tp: o.peer_ack_tp_spec(), at: o.paths.active_spec(), len: len as nat, rand }, true),
            c.took_all(o, path, len, pv, e),
    {
        Connection::lemma_retired_same(o, c);
        assert(conn_frames_judged(o.view_spec(), c.view_spec(), path, len, pv, e)) by {
            reveal(conn_frames_judged);
            super::bridge::lemma_bridge_phase_spec();
        }
        Connection::lemma_ended_same(o, c);
        Connection::lemma_rx_cut(o, c);
        reveal(Connection::dgram_frame);
        let cx = RxCx { path, packets: pv, now: c.now, tp: o.peer_ack_tp_spec(), at: o.paths.active_spec(), len: len as nat, rand };
        Connection::lemma_still_struct(o, c, path);
        Connection::lemma_work_still(o, c, cx);
        crate::api_spec::path_heard::lemma_heard_same(o.paths, c.paths, Seq::empty(), o.hs_path, cx, true);
        Connection::lemma_work_steps(o, c, Seq::<RxRecEv>::empty(), cx, true);
        Connection::lemma_n_none(o, c, path, len, pv, e);
    }

    /// The count (`arrive`, from `o` to `sc`) changes nothing the gate reads: the verdicts and marks from `sc` are those from `o`.
    #[verifier::spinoff_prover]
    proof fn lemma_arrived_took(o: Connection, sc: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            o.wf(),
            sc.paths.wf(),
            sc == (Connection { now: sc.now, chal_used: sc.chal_used, paths: sc.paths, ..o }),
            sc.paths.has(path) == o.paths.has(path),
            !o.paths.has(path) ==> sc.paths == o.paths,
            sc.paths.path(path).responses == o.paths.path(path).responses,
            paths_idle(o.paths, sc.paths),
            sc.paths.active_spec() == o.paths.active_spec(),
            sc.paths.ids() == o.paths.ids(),
            forall|q: PathId| #[trigger] sc.paths.state_spec(q) == o.paths.state_spec(q),
            forall|src: ISet<SpecFrame>| #[trigger] Connection::streams_rx(o, sc, src),
            crate::api_spec::path_by::paths_by(o.paths, sc.paths, path, ISet::empty()),
            c.amp_grew(sc),
            c.phase_spec() is Open ==> sc.phase_spec() is Open,
            c.took_all(sc, path, len, ps, e),
            conn_frames_judged(sc.view_spec(), c.view_spec(), path, len, ps, e),
            crate::path::stays_home(o.paths, sc.paths),
        ensures
            c.took_all(o, path, len, ps, e),
            conn_frames_judged(o.view_spec(), c.view_spec(), path, len, ps, e),
    {
        o.lemma_path_shut(path);
        sc.lemma_path_shut(path);
        lemma_gate_kept(o.view_spec(), sc.view_spec(), path, len);
        super::bridge::lemma_bridge_has_path();
        Connection::lemma_judged_counted(o, sc, c, path, len, ps, e);
        assert forall|k: PacketKind| #[trigger] sc.recv(k).received_pns() == o.recv(k).received_pns() by {
            assert(sc.recv(k) == o.recv(k));
        }
        if c.phase_spec() is Open {
            Connection::lemma_quiet_streams(o, sc, SpecFrame::Ping);
        }
        Connection::lemma_n_arrive(o, sc, c, path, len, ps, e);
    }

    /// `on_arrived_b`: the count (`o` to `sc`) before the packets (`sc` to `c`) changes nothing of what they took, or recovery's events.
    proof fn lemma_arrived_all(o: Connection, sc: Connection, c: Connection, len: usize, e: Option<(u64, SpecPlain)>, cx: RxCx)
        requires
            sc.paths.active_spec() == o.paths.active_spec(),
            o.wf(),
            sc.paths.wf(),
            cx.len == len,
            cx.at == sc.paths.active_spec(),
            sc == (Connection { now: sc.now, chal_used: sc.chal_used, paths: sc.paths, ..o }),
            sc.paths.has(cx.path) == o.paths.has(cx.path),
            !o.paths.has(cx.path) ==> sc.paths == o.paths,
            sc.paths.path(cx.path).responses == o.paths.path(cx.path).responses,
            paths_idle(o.paths, sc.paths),
            sc.paths.ids() == o.paths.ids(),
            forall|q: PathId| #[trigger] sc.paths.state_spec(q) == o.paths.state_spec(q),
            forall|src: ISet<SpecFrame>| #[trigger] Connection::streams_rx(o, sc, src),
            Connection::counted(o.paths, sc.paths, cx.path, cx.len),
            sc.frames_same(o),
            sc.amp_grew(o),
            c.amp_grew(sc),
            c.phase_spec() is Open ==> sc.phase_spec() is Open,
            c.took_all(sc, cx.path, len, cx.packets, e),
            conn_frames_judged(sc.view_spec(), c.view_spec(), cx.path, len, cx.packets, e),
            exists|v: Seq<RxRecEv>| #[trigger] Connection::rx_work(sc, c, v, cx),
            crate::path::stays_home(o.paths, sc.paths),
        ensures
            c.took_all(o, cx.path, len, cx.packets, e),
            conn_frames_judged(o.view_spec(), c.view_spec(), cx.path, len, cx.packets, e),
            c.crypto_came(o, cx.packets),
            Connection::rx_steps(o, c, cx, true),
    {
        Connection::lemma_count_by(o.paths, sc.paths, cx.path, cx.len);
        Connection::lemma_arrived_took(o, sc, c, cx.path, len, cx.packets, e);
        Connection::lemma_work_arrive(o, sc, c, cx);
    }

    /// `on_arrived_b`: the count (`o` to `sc`) before the packets (`sc` to `c`) changes nothing of the streams, the CRYPTO bytes, the bytes
    /// counted and the IDs drawn.
    proof fn lemma_arrived_rest(o: Connection, sc: Connection, c: Connection, known: bool, cx: RxCx)
        requires
            sc.wf(),
            Connection::streams_rx(o, sc, packets_frames(cx.packets)),
            Connection::ev_load(o, sc) == 0,
            Connection::streams_rx(sc, c, packets_frames(cx.packets)),
            Connection::ev_load(sc, c) <= plains_load(cx.packets),
            sc.crypto_kept_g(o, 0),
            sc.crypto_kept(o),
            c.crypto_kept_g(sc, plains_crypto(cx.packets)),
            !(o.phase_spec() is Open) ==> c.crypto_kept(sc),
            c.amp_grew(sc),
            known ==> sc.paths.has(cx.path) && sc.paths.amp_trace(cx.path) == o.paths.amp_trace(cx.path).push(AmpEv::Recv(cx.len)),
            Connection::n9_from(Connection { chal_used: 0, ..o }, sc, cx.rand) || Connection::n9_kept(Connection { chal_used: 0, ..o }, sc),
            Connection::n9_from(sc, c, cx.rand) || Connection::n9_kept(sc, c),
            sc.phase_spec() == o.phase_spec() && c.now == sc.now,
        ensures
            Connection::shut_after(o, c),
            Connection::streams_rx(o, c, packets_frames(cx.packets)),
            Connection::ev_load(o, c) <= plains_load(cx.packets),
            c.crypto_kept_g(o, plains_crypto(cx.packets)),
            !(o.phase_spec() is Open) ==> c.crypto_kept(o),
            known ==> recv_counted(o.paths.amp_trace(cx.path), c.paths.amp_trace(cx.path), cx.len),
            Connection::n9_op(o, c, cx.rand),
    {
        Connection::lemma_rx_trans(o, sc, c, packets_frames(cx.packets));
        Connection::lemma_dgram_post(o, sc, c, cx.path, cx.len, known, plains_crypto(cx.packets));
        Connection::lemma_n9_trans(Connection { chal_used: 0, ..o }, sc, c, cx.rand);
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
        first: bool,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            // A further pass (`api_spec::passes`) goes on where the one before it left the connection.
            first || old(self).mid(path, now),
            old(self).wf(),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(self).settled(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(bud).n() >= c_plains(crate::protect::plains_view(packets@)) + c_gate() + old(self).open_debt() + c_open(),
        ensures
            final(self).amp_grew(*old(self)),
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plains_load(crate::protect::plains_view(packets@)) + crate::ask::m_cid() + crate::ask::m_new_path(),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).took_all(*old(self), path, datagram_len, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            Connection::shut_after(*old(self), *final(self)),
            final(self).out_log() == old(self).out_log(),
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_plains(crate::protect::plains_view(packets@)) + c_gate() + old(self).open_debt(),
            packets@.len() == 0 ==> old(bud).n() - final(bud).n() <= c_gate(),
            packets@.len() == 0 && error is None ==> old(bud).n() <= final(bud).n(),
            // The positions held grow by at most the CRYPTO bytes of the packets, and not at all unless open.
            final(self).crypto_kept_g(*old(self), plains_crypto(crate::protect::plains_view(packets@))),
            !(old(self).phase_spec() is Open) ==> final(self).crypto_kept(*old(self)),
            // §8.1: a datagram on a known path is counted by its first pass, and nothing after undoes the count.
            first && old(self).has_path(path) && !(old(self).phase_spec() is Draining) && !(old(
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
            Connection::streams_rx(*old(self), *final(self), packets_frames(crate::protect::plains_view(packets@))),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            // G2: the datagram's frame.
            Connection::probes_kept(*old(self), *final(self)),
            Connection::dgram_out(*old(self), *final(self)),
            // RFC 9000 §9.3, §9.3.3: a move leaves both paths asked.
            Connection::moved_asked(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK): the recovery's events, sound, in order and complete.
            Connection::rx_steps(*old(self), *final(self), RxCx {
                path,
                packets: crate::protect::plains_view(packets@),
                now: final(self).now,
                tp: old(self).peer_ack_tp_spec(),
                at: old(self).paths.active_spec(),
                len: datagram_len as nat,
                rand: rand@,
            }, first),
            final(self).crypto_came(*old(self), crate::protect::plains_view(packets@)),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            old(self).phase_spec() is Open && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && datagram_refused(old(self).out_log(), crate::protect::plains_view(packets@), error_code(error), c)),
            final(self).now == crate::api_spec::ld_run::clamped(now, old(self).now),
            // Rule 6: an error whose packet passes the gate ends the connection (RFC 9000 §11).
            final(self).error_ends(path, datagram_len, crate::protect::plains_view(packets@), error),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_in(*old(self), *final(self), rand@, first),
            // What a further pass starts from; behind a 1-RTT packet, its datagram's last, there is none.
            has_short(crate::protect::plains_view(packets@)) || !(final(self).phase_spec() is Open) || final(self).mid(path, now),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            conn_frames_judged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
    {
        let ghost pv = crate::protect::plains_view(packets@);
        let known = match if first {
            self.arrive(path, datagram_len, now)
        } else {
            // The first pass counted the datagram, and its time is the connection's.
            proof {
                reveal(parts::wf_parts);
                self.lemma_grew_same(*self);
                Connection::lemma_ended_same(*self, *self);
            }
            Some(self.paths.index(path).is_some())
        } {
            Some(k) => k,
            None => {
                proof {
                    Connection::lemma_arrived_none(*old(self), *self, path, datagram_len, pv, crate::protect::error_view(error), rand@);
                }
                return;
            },
        };
        let ghost sc = *self;
        proof {
            Connection::lemma_rx_cut(*old(self), sc);
            assert(sc.paths.wf()) by { reveal(parts::wf_parts); }
        }
        let ghost g = plains_crypto(crate::protect::plains_view(packets@));
        proof {
            assert(forall|h: PlainPacket| sc.gate_spec(path, datagram_len, &h) == old(self).gate_spec(path, datagram_len, &h));
            Connection::lemma_room_kept(*old(self), sc, 0, g, g);
        }
        let ghost cx = RxCx { path, packets: pv, now: sc.now, tp: sc.peer_ack_tp_spec(), at: sc.paths.active_spec(), len: datagram_len as nat, rand: rand@ };
        self.on_counted_all_b(path, datagram_len, known, packets, error, rand, Tracked(bud), Ghost(cx));
        proof {
            if first {
                Connection::lemma_arrived_all(*old(self), sc, *self, datagram_len, crate::protect::error_view(error), cx);
                Connection::lemma_arrived_rest(*old(self), sc, *self, known, cx);
                Connection::lemma_arrived_moved(*old(self), sc, *self, path, datagram_len as nat);
            } else {
                Connection::lemma_arrived_moved(*old(self), sc, *self, path, datagram_len as nat);
                Connection::lemma_work_pass(sc, *self, cx);
            }
            assert(sc.amp_grew(*old(self)));
            self.lemma_grew_trans(sc, *old(self));
            Connection::lemma_work_stays(sc, *self, cx);
        }
    }

    /// The packets (`on_counted_b`), then, if they moved the connection to another path, the challenges to both
    /// (`ask_moved`).
    #[verifier::spinoff_prover]
    pub(super) fn on_counted_all_b(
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
            old(self).chal_used <= 2,
            cx.rand == rand@,
            cx.len == datagram_len,
            // QC6-LIFT (CONN-ACK): the datagram `cx`, handled at its time.
            cx.packets == crate::protect::plains_view(packets@),
            cx.path == path,
            cx.now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            cx.at == old(self).paths.active_spec(),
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
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plains_load(crate::protect::plains_view(packets@)) + crate::ask::m_cid() + crate::ask::m_new_path(),
            // What the datagram's next pass starts from.
            final(self).fit(path),
            has_short(cx.packets) || final(self).chal_used <= 2,
            // RFC 9000 §9.3, §9.3.3: a move leaves both paths asked.
            Connection::moved_asked(*old(self), *final(self)),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).took_all(*old(self), path, datagram_len, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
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
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            // G2: the datagram's frame, and the clock.
            Connection::probes_kept(*old(self), *final(self)),
            Connection::dgram_out(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the datagram's recovery events.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(*old(self), *final(self), e, cx),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            old(self).phase_spec() is Open && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && datagram_refused(old(self).out_log(), crate::protect::plains_view(packets@), error_code(error), c)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
            // Rule 6: an error whose packet passes the gate ends the connection (RFC 9000 §11).
            final(self).error_ends(path, datagram_len, crate::protect::plains_view(packets@), error),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            conn_frames_judged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
    {
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
        }
        let before = self.paths.active();
        let ghost s0 = *self;
        let ghost e0 = error;
        self.on_counted_b(path, datagram_len, known, packets, error, rand, Tracked(bud), Ghost(cx));
        let ghost m = *self;
        proof { Connection::lemma_work_stays(s0, m, cx); }
        proof {
            reveal(Connection::dgram_frame);
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
        }
        if matches!(self.lc.phase(), Phase::Open) && self.paths.active() != before {
            let now = self.now;
            self.ask_moved(before, now, rand);
            proof {
                if self.paths.has(path) {
                    self.lemma_slack_kept(m, path);
                }
                Connection::lemma_n9_trans(s0, m, *self, rand@);
                Connection::lemma_proved_on(m, *self);
                self.lemma_grew_trans(m, s0);
                Connection::lemma_crypto_kept_g_trans(s0, m, *self, plains_crypto(cx.packets), 0);
                Connection::lemma_rx_cut(m, *self);
                Connection::lemma_rx_trans(s0, m, *self, packets_frames(cx.packets));
                let e = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(s0, m, e, cx);
                Connection::lemma_calm_parts(m, *self, path, 0);
                crate::api_spec::path_heard::lemma_heard_step(m.paths, self.paths, Seq::empty(), s0.hs_path, cx, crate::api_spec::path_heard::PathWhy::Packet, 0, 0);
                Connection::lemma_work_asked(s0, m, *self, e, cx);
                m.lemma_path_shut(path);
                self.lemma_path_shut(path);
                lemma_gate_kept(m.view_spec(), self.view_spec(), path, datagram_len);
                crate::api_spec::path_by::lemma_by_step(m.paths, self.paths, path, crate::api_spec::path_heard::PathWhy::Packet, cx.now, cx.rand, arbitrary(), ISet::empty());
                crate::api_spec::path_by::lemma_held_step(m.paths, self.paths, path, crate::api_spec::path_heard::PathWhy::Packet, cx.now, cx.rand);
                assert(self.paths.wf()) by { reveal(parts::wf_parts); }
                Connection::lemma_n_calm(s0, m, *self, path, datagram_len, cx.packets, crate::protect::error_view(e0));
                Connection::lemma_judged_asked(s0, m, *self, path, datagram_len, cx.packets, crate::protect::error_view(e0));
                if let Some((_, h)) = e0 {
                    assert(self.gate_spec(path, datagram_len, &h) == m.gate_spec(path, datagram_len, &h));
                }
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
            cx.rand == rand@,
            cx.len == datagram_len,
            // QC6-LIFT (CONN-ACK): the datagram `cx`, handled at its time.
            cx.packets == crate::protect::plains_view(packets@),
            cx.path == path,
            cx.now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            cx.at == old(self).paths.active_spec(),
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
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plains_load(crate::protect::plains_view(packets@)) + crate::ask::m_cid() + crate::ask::m_new_path(),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).took_all(*old(self), path, datagram_len, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            // What the datagram's next pass starts from.
            final(self).fit(path),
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
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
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
            Connection::n9_from(*old(self), *final(self), rand@),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            conn_frames_judged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
    {
        proof {
            reveal(parts::wf_streams);
            reveal(parts::wf_parts);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_still_struct(*self, *self, path);
            Connection::lemma_work_still(*self, *self, cx);
            Connection::lemma_took_nil(*self, path, cx.packets);
            super::bridge::lemma_bridge_phase_spec();
            reveal(conn_frames_judged);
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
                Connection::lemma_n_none(*old(self), *self, path, datagram_len, cx.packets, crate::protect::error_view(error));
                super::bridge::lemma_bridge_has_path();
                Connection::lemma_ended_less_view(*old(self), *self);
            }
            return;
        }
        let ghost np = packets@.len();
        // §12.2: the first packet's DCID, even if the gate drops that packet.
        let first = if packets.len() > 0 {
            byteq::room::copy_in(packets[0].dcid.as_slice(), Tracked(byteq::budget::Budget::room(bud, packets@[0].dcid@.len())))
        } else {
            match &error {
                Some((_, h)) => {
                    byteq::room::copy_in(h.dcid.as_slice(), Tracked(byteq::budget::Budget::room(bud, h.dcid@.len())))
                },
                None => {
                    proof {
                        Connection::lemma_rx_cut(*old(self), *self);
                        Connection::lemma_n_nil(*self, path, datagram_len, Seq::empty(), cx.packets, None);
                        super::bridge::lemma_bridge_pns_keyed();
                        assert(self.pns_keyed(*old(self)));
                    }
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
            cx.rand == rand@,
            cx.len == datagram_len,
            // QC6-LIFT (CONN-ACK): the datagram `cx`, handled at its time.
            cx.packets == crate::protect::plains_view(packets@),
            cx.path == path,
            cx.now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            cx.at == old(self).paths.active_spec(),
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
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plains_load(crate::protect::plains_view(packets@)) + crate::ask::m_new_path(),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).took_all(*old(self), path, datagram_len, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            // What the datagram's next pass starts from.
            final(self).fit(path),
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
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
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
            Connection::n9_from(*old(self), *final(self), rand@),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            conn_frames_judged(old(self).view_spec(), final(self).view_spec(), path, datagram_len, crate::protect::plains_view(packets@), crate::protect::error_view(error)),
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
        proof { reveal(Connection::asks_rx); }
        let ghost s1 = *self;
        proof {
            Connection::lemma_rx_cut(s1, *self);
            Connection::lemma_dupto_still(s1, s1, cx);
            Connection::lemma_n_nil(s1, path, datagram_len, first@, cx.packets, None);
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
                        self.lemma_n_err(s1, path, datagram_len, cx.packets, crate::protect::error_view(error));
                        Connection::lemma_dgram_judged(s1, *self, *self, path, datagram_len, cx.packets, r, crate::protect::error_view(error));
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
            self.close_on_error(path, datagram_len, first.as_slice(), code, &h, Ghost(cx), Tracked(bud));
            proof {
                Connection::lemma_n9_trans(s1, b4, *self, rand@);
                let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_add_work(b4, *self, e, cx);
                if self.phase_spec() is Closing {
                    lemma_datagram_refused(s1.out_log(), cx.packets, Some(code), 0, code);
                }
                Connection::lemma_dgram_frame_keys(s1, b4);
                Connection::lemma_within_upto(s1, b4, *self, evs, cx, dn);
                Connection::lemma_dupto_add(s1, b4, *self, evs, e2, cx, dn);
                evs = evs + e2;
                Connection::lemma_dgram_frame_trans(s1, b4, *self);
                Connection::lemma_rx_cut(b4, *self);
                Connection::lemma_rx_trans(s1, b4, *self, packets_frames(cx.packets));
                self.lemma_grew_trans(b4, s1);
                Connection::lemma_crypto_kept_g_trans(s1, b4, *self, g, 0);
                if !(self.phase_spec() is Open) {
                    Connection::lemma_gate_taken(b4, path, datagram_len, first@, h);
                    assert(Connection::err_ended(b4, *self, path, datagram_len, first@, Some((code, h@))));
                }
                Connection::lemma_add_from(b4, *self, e2, cx);
                assert(b4.took_n(s1, path, datagram_len, first@, cx.packets, None, cx.packets.len()));
                Connection::lemma_add_by(b4, *self, e2, cx);
                Connection::lemma_n_after(s1, b4, *self, path, datagram_len, first@, cx.packets, Some((code, h@)), g);
            }
        }
        proof {
            Connection::lemma_dupto_work(s1, *self, evs, cx, dn);
            if error is None {
                crate::api_spec::ld_from::lemma_from_refl(self.ld_run(), ISet::empty());
                crate::api_spec::ld_frames::lemma_idle_refl(self.ld_run());
                crate::api_spec::path_by::lemma_by_self(self.paths, path, ISet::empty());
                Connection::lemma_n_after(s1, *self, *self, path, datagram_len, first@, cx.packets, None, g);
            }
        }
        proof {
            super::bridge::lemma_bridge_gate_spec();
            if np > 0 {
                Connection::lemma_dgram_judged(s1, m, *self, path, datagram_len, cx.packets, mr, crate::protect::error_view(error));
            } else {
                Connection::lemma_dgram_empty(s1, *self, path, datagram_len, cx.packets, crate::protect::error_view(error));
            }
        }
    }

    /// One turn of `on_counted_pkts_b`: packets `0..i` took `o` to `b`, packet `i` took `b` to `c` (split for the rlimit).
    proof fn lemma_counted_step(o: Connection, b: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx, i: int, g: nat, rand: Seq<u8>, r: Option<bool>)
        requires
            0 <= i < cx.packets.len(),
            cx.path == path,
            Connection::paths_within(o, b, path),
            Connection::paths_within(b, c, path),
            Connection::rx_dgram_upto(o, b, e1, cx, i),
            Connection::rx_one_work(b, c, e2, cx, i),
            b.took_n(o, path, len, first, cx.packets, None, i as nat),
            c.took_one(b, path, len, first, cx.packets[i]),
            Connection::one_judged(b, c, path, len, first, cx.packets[i], r),
            r matches Some(kn) ==> c.phase_spec() is Open && c.paths.has(path) == kn,
            first == cx.packets[0].dcid,
            o.phase_spec() is Open,
            b.phase_spec() is Open,
            b.wf(),
            c.wf(),
            b.out_log() == o.out_log(),
            c.out_log() == b.out_log(),
            b.hs_path == o.hs_path,
            Connection::dgram_frame(o, b),
            Connection::dgram_frame(b, c),
            b.amp_grew(o),
            c.amp_grew(b),
            b.crypto_kept_g(o, g),
            c.crypto_kept_g(b, frames_crypto(cx.packets[i].frames)),
            Connection::n9_from(o, b, rand),
            Connection::n9_from(b, c, rand),
            Connection::streams_rx(o, b, packets_frames(cx.packets)),
            Connection::streams_rx(b, c, packets_frames(cx.packets)),
        ensures
            Connection::rx_dgram_upto(o, c, e1 + e2, cx, i + 1),
            Connection::paths_within(o, c, path),
            r is Some ==> c.took_n(o, path, len, first, cx.packets, None, (i + 1) as nat),
            r is None ==> c.took_all(o, path, len, cx.packets, None),
            Connection::n9_from(o, c, rand),
            Connection::dgram_frame(o, c),
            c.peer_tp == b.peer_tp,
            c.hs_path == b.hs_path,
            Connection::streams_rx(o, c, packets_frames(cx.packets)),
            Connection::ev_load(o, c) == Connection::ev_load(o, b) + Connection::ev_load(b, c),
            c.amp_grew(o),
            c.crypto_kept_g(o, g + frames_crypto(cx.packets[i].frames)),
    {
        Connection::lemma_n9_trans(o, b, c, rand);
        Connection::lemma_dgram_frame_trans(o, b, c);
        Connection::lemma_dgram_frame_keys(b, c);
        Connection::lemma_within_upto(o, b, c, e1, cx, i);
        Connection::lemma_dupto_step(o, b, c, e1, e2, cx, i);
        Connection::lemma_n_step(o, b, c, path, len, first, cx.packets, i as nat, g, rand, r);
        Connection::lemma_rx_trans(o, b, c, packets_frames(cx.packets));
        c.lemma_grew_trans(b, o);
        Connection::lemma_crypto_kept_g_trans(o, b, c, g, frames_crypto(cx.packets[i].frames));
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
            cx.rand == rand@,
            cx.len == datagram_len,
            cx.packets == crate::protect::plains_view(packets@),
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            cx.at == old(self).paths.active_spec(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            known ==> old(self).slack(path),
            // §12.2: the first packet's DCID.
            packets@.len() > 0 ==> first@ == packets@[0].dcid@,
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            old(self).crypto_room(plains_crypto(crate::protect::plains_view(packets@))),
            old(bud).n() >= c_plains(crate::protect::plains_view(packets@)) + old(self).open_debt() + c_open(),
        ensures
            Connection::asks_rx(*old(self), old(bud).asked(), *final(self), final(bud).asked(), crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plains_load(crate::protect::plains_view(packets@))),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            r is Some ==> final(self).took_n(*old(self), path, datagram_len, first@, crate::protect::plains_view(packets@), None, packets@.len()),
            r is None ==> final(self).took_all(*old(self), path, datagram_len, crate::protect::plains_view(packets@), None),
            Connection::paths_within(*old(self), *final(self), path),
            final(self).wf(),
            final(self).settled(),
            // What the datagram's next pass starts from.
            final(self).fit(path),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            final(self).crypto_kept_g(*old(self), plains_crypto(crate::protect::plains_view(packets@))),
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_plains(crate::protect::plains_view(packets@)) + old(self).open_debt(),
            packets@.len() == 0 ==> old(bud).n() <= final(bud).n(),
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            Connection::ev_load(*old(self), *final(self)) <= plains_load(crate::protect::plains_view(packets@)),
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            r is None ==> exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(*old(self), *final(self), e, cx),
            r is None && final(self).phase_spec() is Open ==> final(self).path_shut(path),
            r matches Some(kn) ==> kn == final(self).paths.has(path) && final(self).phase_spec() is Open,
            r is Some ==> exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_dgram_upto(*old(self), *final(self), e, cx,
                packets@.len() as int),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && datagram_refused(old(self).out_log(), crate::protect::plains_view(packets@), None, c)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            Connection::pkts_judged(*old(self), *final(self), path, datagram_len, first@, crate::protect::plains_view(packets@), r),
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
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            Connection::lemma_n_nil(*self, path, datagram_len, first@, cx.packets, None);
        }
        let ghost ps = packets@;
        proof {
            lemma_plains_ask(crate::protect::plains_view(ps), 0);
            Connection::lemma_asks_kept(s1, old(bud).asked(), *self, bud.asked(), 0);
            assert(crate::protect::plains_view(ps).take(0) =~= Seq::<SpecPlain>::empty());
            lemma_packets_none(s1.view_spec(), path, datagram_len, first@, crate::protect::plains_view(ps));
        }
        // RFC 9002 §6.1.2: the path whose time threshold the datagram's ACK frames use, whatever a frame before them moves the connection to.
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
        }
        let at = self.paths.active();
        for p in it: packets
            invariant
                Connection::asks_rx(s1, old(bud).asked(), *self, bud.asked(), plains_ask(crate::protect::plains_view(ps), it.index() as int)),
                Connection::rx_dgram_upto(s1, *self, evs, cx, it.index() as int),
                self.took_n(s1, path, datagram_len, first@, cx.packets, None, it.index() as nat),
                packets_run(s1.view_spec(), path, datagram_len, first@, crate::protect::plains_view(ps).take(it.index() as int), self.view_spec()),
                self.peer_tp == s1.peer_tp,
                self.hs_path == s1.hs_path,
                cx.packets == crate::protect::plains_view(ps),
                cx.path == path,
                cx.now == now,
                cx.at == at,
                self.paths.has(at),
                cx.rand == rand@,
                cx.len == datagram_len,
                cx.tp == s1.peer_ack_tp_spec(),
                Connection::dgram_frame(s1, *self),
                Connection::paths_within(s1, *self, path),
                self.now == s1.now,
                now == s1.now,
                Connection::streams_rx(s1, *self, packets_frames(cx.packets)),
                Connection::ev_load(s1, *self) <= plains_load(crate::protect::plains_view(ps).take(it.index() as int)),
                Connection::rs_left(*old(self), *self),
                it.seq() == ps,
                ps.len() > 0 ==> first@ == cx.packets[0].dcid,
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
                Connection::n9_from(s1, *self, rand@),
        {
            let ghost i = it.index() as int;
            let ghost b = *self;
            let ghost ab = bud.asked();
            let ghost pv = p@;
            proof {
                assert(it.seq()[it.index()] == p);
                assert(plain_wf(it.seq()[it.index()]@));
                assert(crate::protect::plains_view(ps)[i] == p@);
                lemma_takes(crate::protect::plains_view(ps), i);
                Connection::lemma_room_kept(s1, *self, plains_crypto(crate::protect::plains_view(ps).take(i)), frames_crypto(pv.frames), g);
            }
            let r = self.on_counted_one_b(path, datagram_len, known, first, p, now, at, rand, Tracked(bud), Ghost(cx), Ghost(i));
            proof {
                Connection::lemma_asks_packet(s1, old(bud).asked(), b, ab, *self, bud.asked(), crate::protect::plains_view(ps), i);
                Connection::lemma_pkts_turn(s1, b, *self, path, datagram_len, first@, crate::protect::plains_view(ps), i, r);
                let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(b, *self, e, cx, i);
                Connection::lemma_counted_step(s1, b, *self, path, datagram_len, first@, evs, e2, cx, i, plains_crypto(crate::protect::plains_view(ps).take(i)), rand@, r);
                evs = evs + e2;
                Connection::lemma_crypto_kept_g_mono(*self, s1, plains_crypto(crate::protect::plains_view(ps).take(i + 1)), g);
            }
            match r {
                Some(kn) => known = kn,
                None => {
                    proof {
                        Connection::lemma_dupto_work(s1, *self, evs, cx, i + 1);
                        if self.phase_spec() is Closing {
                            lemma_datagram_refused(s1.out_log(), crate::protect::plains_view(ps), None, i, (self.close_spec()->0).1);
                        }
                    }
                    return None;
                },
            }
        }
        proof {
            Connection::lemma_asks_kept(*self, bud.asked(), *self, bud.asked(), 0);
            lemma_plains_ask(crate::protect::plains_view(ps), ps.len() as int);
            Connection::lemma_asks_then(s1, old(bud).asked(), *self, bud.asked(), *self, bud.asked(), plains_ask(crate::protect::plains_view(ps), ps.len() as int), 0);
            assert(crate::protect::plains_view(ps).take(ps.len() as int) =~= crate::protect::plains_view(ps));
            Connection::lemma_pkts_all(s1, *self, path, datagram_len, first@, crate::protect::plains_view(ps), Some(known));
        }
        Some(known)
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
        at: PathId,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
    ) -> (r: Option<bool>)
        requires
            cx.rand == rand@,
            cx.len == datagram_len,
            // QC6-LIFT (CONN-ACK): packet `i` of the datagram `cx`, handled at its time.
            0 <= i < cx.packets.len(),
            cx.packets[i] == p@,
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            cx.at == at,
            old(self).paths.has(at),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            known ==> old(self).slack(path),
            plain_wf(p@),
            old(self).crypto_room(frames_crypto(p@.frames)),
            old(bud).n() >= c_plain(p@) + old(self).open_debt() + c_open(),
        ensures
            Connection::asks_rx(*old(self), old(bud).asked(), *final(self), final(bud).asked(), crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plain_load(p@)),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            final(self).took_one(*old(self), path, datagram_len, first@, p@),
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
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plain_load(p@),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the packet's recovery events, after its path's admission.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(*old(self), *final(self), e, cx, i),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            // Stopped with the connection open only for a path not held (§9: at `MAX_PATHS`).
            r is None && final(self).phase_spec() is Open ==> final(self).path_shut(path),
            r is None && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, why)) && why == Seq::<u8>::empty()
                && packet_refused(old(self).out_log(), p@, c)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            Connection::one_judged(*old(self), *final(self), path, datagram_len, first@, p@, r),
    {
        proof {
            self.lemma_grew_same(*self);
            Connection::lemma_rx_cut(*old(self), *self);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_still_struct(*self, *self, path);
            Connection::lemma_one_still(*self, *self, cx, i);
            Connection::lemma_add_nil(*self, cx);
            Connection::lemma_one_nil(*self, path, datagram_len, first@, p@);
            Connection::lemma_asks_kept(*self, bud.asked(), *self, bud.asked(), 0);
        }
        // §12.2: a packet with another DCID is ignored.
        tick(Tracked(bud), 1);
        if eq_bytes(p.dcid.as_slice(), first) && {
            let (_, _, ch) = scan_frames_b(p.frames.as_slice(), Tracked(bud));
            self.gate_packet(path, datagram_len, &p, ch, Tracked(bud))
        } {
            proof {
                Connection::lemma_gate_admits(*self, path, datagram_len, &p);
                Connection::lemma_asks_kept(*old(self), old(bud).asked(), *self, bud.asked(), 0);
            }
            let ghost a1 = bud.asked();
            let r = self.on_gated_one_b(path, datagram_len, known, p, now, at, rand, Tracked(bud), Ghost(cx), Ghost(i), Ghost(first@));
            proof {
                Connection::lemma_one_stopped(*old(self), *self, path, datagram_len, first@, cx.packets[i], r);
                Connection::lemma_asks_then(*old(self), old(bud).asked(), *old(self), a1, *self, bud.asked(), 0, crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plain_load(p@));
            }
            return r;
        }
        proof {
            Connection::lemma_one_dropped(*old(self), path, datagram_len, first@, p, known);
            Connection::lemma_gate_taken(*self, path, datagram_len, first@, p);
            Connection::lemma_asks_kept(*old(self), old(bud).asked(), *self, bud.asked(), 0);
        }
        Some(known)
    }

    /// What `on_gated_one_b` keeps of a connection whose path table is full: it drops the packet and changes nothing.
    proof fn lemma_gated_dropped(o: Connection, path: PathId, first: Seq<u8>, len: usize, cx: RxCx, i: int, g: nat, rand: Seq<u8>)
        requires
            o.wf(),
            o.phase_spec() is Open,
            cx.path == path,
            !o.paths.has(path),
        ensures
            o.took_one(o, path, len, first, cx.packets[i]),
            o.amp_grew(o),
            o.crypto_kept_g(o, g),
            Connection::paths_within(o, o, path),
            Connection::rs_left(o, o),
            Connection::streams_rx(o, o, packets_frames(cx.packets)),
            Connection::ev_load(o, o) == 0,
            Connection::dgram_frame(o, o),
            Connection::rx_one_work(o, o, Seq::<RxRecEv>::empty(), cx, i),
            Connection::n9_from(o, o, rand),
    {
        o.lemma_grew_same(o);
        crate::api_spec::ld_frames::lemma_idle_refl(o.ld_run());
        Connection::lemma_dgram_frame_refl(o);
        Connection::lemma_crypto_kept_g_refl(o, g);
        Connection::lemma_still_struct(o, o, path);
        Connection::lemma_rx_cut(o, o);
        Connection::lemma_one_still(o, o, cx, i);
        assert(o.paths.wf()) by {
            reveal(parts::wf_parts);
        }
        Connection::lemma_quiet_streams(o, o, SpecFrame::Ping);
        Connection::lemma_admitted_took(o, o, path, cx.packets[i]);
        Connection::lemma_got_same(o, o, cx.packets[i].kind, Seq::empty());
        assert(o.records_only(o, false, cx.packets[i].kind, cx.packets[i].pn)) by { reveal(Connection::records_only); }
        Connection::lemma_in_pre(o, o, o, cx.packets[i], false);
        crate::api_spec::ld_from::lemma_from_refl(o.ld_run(), crate::api_spec::ld_from::took_if(cx.packets[i], false));
        crate::api_spec::path_by::lemma_by_self(o.paths, o.hs_path, crate::api_spec::path_by::one_if(cx.packets[i], false));
        crate::api_spec::chals_by::lemma_chals_self(o.paths, path, seq![cx.packets[i]], seq![false]);
        Connection::lemma_cut_nil(o, cx.packets[i]);
        Connection::lemma_one(o, o, path, len, first, cx.packets[i], false);
    }

    /// `on_gated_one_b`'s two steps in one: the path's admission (`o` to `b`), then the packet (`b` to `c`) (split for the rlimit).
    proof fn lemma_gated_chain(o: Connection, b: Connection, c: Connection, path: PathId, g: nat, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx, i: int, rand: Seq<u8>, k: PacketKind, pn: u64)
        requires
            o.wf(),
            b.wf(),
            cx.path == path,
            i >= 0,
            Connection::n9_from(o, b, rand) || Connection::n9_kept(o, b),
            Connection::n9_from(b, c, rand),
            Connection::paths_within(o, b, path),
            c.paths.ids() == b.paths.ids(),
            c.paths.has(path),
            Connection::rx_add_work(o, b, e1, cx),
            Connection::rx_packet_work(b, c, e2, cx, i),
            Connection::dgram_frame(o, b),
            Connection::dgram_frame(b, c),
            b.amp_grew(o),
            c.amp_grew(b),
            b.crypto_kept_g(o, 0),
            c.crypto_kept_g(b, g),
            Connection::streams_left(o, b),
            Connection::rx_ended(o, b),
            Connection::streams_rx(b, c, packets_frames(cx.packets)),
            forall|j: PacketKind| #[trigger] b.recv(j).received_pns() == o.recv(j).received_pns(),
            b.odcid_spec() == o.odcid_spec() && b.client_scid_spec() == o.client_scid_spec(),
            c.records_only(b, true, k, pn),
        ensures
            c.records_only(o, true, k, pn),
            Connection::n9_from(o, c, rand),
            Connection::paths_within(o, c, path),
            Connection::rx_one_work(o, c, e1 + e2, cx, i),
            Connection::dgram_frame(o, c),
            c.amp_grew(o),
            c.crypto_kept_g(o, g),
            Connection::streams_rx(o, c, packets_frames(cx.packets)),
            Connection::ev_load(o, c) == Connection::ev_load(b, c),
    {
        Connection::lemma_records_from(o, b, c, c, true, k, pn);
        Connection::lemma_n9_trans(o, b, c, rand);
        Connection::lemma_paths_within_ids(o, b, c, path);
        Connection::lemma_dgram_frame_keys(o, b);
        Connection::lemma_one_cat(o, b, c, e1, e2, cx, i);
        Connection::lemma_dgram_frame_trans(o, b, c);
        c.lemma_grew_trans(b, o);
        Connection::lemma_crypto_kept_g_trans(o, b, c, 0, g);
        assert(b.client_scid_spec() == o.client_scid_spec()) by { reveal(Connection::dgram_frame); }
        Connection::lemma_rx_cut(o, b);
        Connection::lemma_rx_trans(o, b, c, packets_frames(cx.packets));
    }

    /// The end of `on_gated_one_b` for a packet that ran and left the connection open, from the path's admission `b` to `c` (split for the rlimit).
    proof fn lemma_gated_ran(o: Connection, b: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, p: PlainPacket, r: Result<(), u64>, e: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            cx.packets[i] == p@,
            Connection::rx_one_work(o, c, e, cx, i),
            o.wf(),
            o.gate_spec(path, len, &p),
            p@.dcid == first,
            plain_wf(p@),
            Connection::packet_took(o, b, path, p@, false),
            b.hs_path == o.hs_path,
            b.amp_grew(o),
            c.amp_grew(b),
            b.rxq() == o.rxq(),
            forall|j: PacketKind| #[trigger] b.recv(j) == o.recv(j),
            b.now == o.now,
            c.now == o.now,
            cx.now == o.now && cx.tp == o.peer_ack_tp_spec(),
            Connection::dgram_frame(o, c),
            c.paths.has(path),
            r is Ok,
            c.phase_spec() is Open,
            Connection::packet_judged(b, c, p@, r),
            Connection::packet_took(b, c, path, p@, true),
            Connection::recv_moved(b, c, p.kind, p.pn, crate::payload::frames_elicit(p@.frames)),
            Connection::recv_others(b, c, p.kind),
            c.live(PacketKind::Initial) == (o.live(PacketKind::Initial) && !(p.kind is Handshake)),
            Connection::rx_one_work(o, c, e, cx, i),
            0 <= i < cx.packets.len(),
            cx.packets[i] == p@,
            crate::api_spec::path_by::paths_by(o.paths, c.paths, o.hs_path, crate::api_spec::path_by::one_if(p@, true)),
            crate::api_spec::chals_by::chals_by(o.paths, c.paths, path, seq![p@], seq![true]),
            Connection::admits(o, p@),
            b.frames_same(o),
            c.close_carried(r),
            c.got(b, p.kind, p@.frames),
            c.records_only(o, true, p.kind, p.pn),
            Connection::marks_one(o, c, path, len, first, p@),
        ensures
            c.took_one(o, path, len, first, p@),
            Connection::one_judged(o, c, path, len, first, p@, Some(true)),
    {
        reveal(Connection::recv_moved);
        Connection::lemma_one_from(o, c, e, cx, i);
        Connection::lemma_in_pre(o, b, c, p@, true);
        Connection::lemma_admit_took(o, b, c, path, p@, true);
        Connection::lemma_gate_moved(o, b, c, path, len, p);
        assert(o.paths.wf()) by { reveal(parts::wf_parts); }
        Connection::lemma_gate_follows(o, b, c, path, p@, r);
        assert(Connection::cut_one(o, c, p@, true)) by { Connection::lemma_dgram_frame_keys(o, c); }
        Connection::lemma_one_taken(o, b, c, c, path, len, first, p, r, Some(true));
        Connection::lemma_one(o, c, path, len, first, p@, true);
        // The packet is recorded.
        if p.kind is Handshake {
            assert(c.recv(p.kind).grew_by(b.recv(p.kind), p.pn, b.now));
            assert(c.recv(p.kind).received_pns() == b.recv(p.kind).received_pns().insert(p.pn));
            assert(b.recv(p.kind).received_pns().insert(p.pn).contains(p.pn));
            assert(c.recv(PacketKind::Handshake).received_pns().contains(p.pn));
            assert(c.recv(PacketKind::Handshake).received_pns() != Set::<u64>::empty());
        }
    }

    /// A packet's refusal, from `o` to `b`, then the close it makes (`close_internal`, from `b` to `c`): what `on_gated_one_b`
    /// keeps, kept.
    pub(super) proof fn lemma_gated_shut(o: Connection, b: Connection, c: Connection, path: PathId, g: nat, e: Seq<RxRecEv>, cx: RxCx, i: int, rand: Seq<u8>)
        requires
            b.wf(),
            c.wf(),
            cx.path == path,
            Connection::paths_within(o, b, path),
            Connection::dgram_frame(o, b),
            Connection::streams_rx(o, b, packets_frames(cx.packets)),
            Connection::n9_from(o, b, rand),
            Connection::n9_kept(b, c),
            b.amp_grew(o),
            b.crypto_kept_g(o, g),
            Connection::rx_one_work(o, b, e, cx, i),
            // `close_internal`'s.
            c == (Connection { now: c.now, lc: c.lc, streams: c.streams, dead: c.dead, ..b }),
            c.rx_measure() <= b.rx_measure(),
            b.phase_spec() is Open ==> c.phase_spec() is Closing,
            !(b.phase_spec() is Open) ==> c.phase_spec() == b.phase_spec() && c.close_spec() == b.close_spec() && c.closes() == b.closes(),
            c.crypto_same(b),
            c.streams is None,
            c.now == b.now,
            Connection::shut_rx(b, c),
        ensures
            Connection::paths_within(o, c, path),
            Connection::dgram_frame(o, c),
            Connection::streams_rx(o, c, packets_frames(cx.packets)),
            Connection::n9_from(o, c, rand),
            Connection::ev_load(o, c) == Connection::ev_load(o, b),
            c.amp_grew(o),
            c.crypto_kept_g(o, g),
            Connection::rx_one_work(o, c, e, cx, i),
    {
        assert(Connection::dgram_frame(b, c)) by { reveal(Connection::dgram_frame); }
        Connection::lemma_paths_within_ids(o, b, c, path);
        Connection::lemma_dgram_frame_trans(o, b, c);
        if !(b.phase_spec() is Open) {
            Connection::lemma_retired_same(b, c);
            Connection::lemma_ended_same(b, c);
        }
        Connection::lemma_rx_cut(b, c);
        Connection::lemma_rx_trans(o, b, c, packets_frames(cx.packets));
        Connection::lemma_n9_trans(o, b, c, rand);
        c.lemma_grew_same(b);
        c.lemma_grew_trans(b, o);
        Connection::lemma_crypto_kept_g_trans(o, b, c, g, 0);
        Connection::lemma_dgram_frame_keys(o, b);
        Connection::lemma_still_struct(b, c, path);
        Connection::lemma_one_after(o, b, c, e, cx, i);
    }

    /// `on_gated_one_b`: the packet ran (`m`) and failed, and the connection closed (`c`); split for the rlimit.
    pub(super) proof fn lemma_gated_err(o: Connection, b: Connection, m: Connection, x: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, cx: RxCx, i: int, p: PlainPacket, r: Result<(), u64>)
        requires
            r is Err,
            cx.packets[i] == p@,
            Connection::admits(o, p@),
            b.frames_same(o),
            m.records_only(o, true, p.kind, p.pn),
            // `x` the connection closed, `c` once its Initial space is gone with a Handshake packet (rx_gone.rs).
            x == (Connection { now: x.now, lc: x.lc, streams: x.streams, dead: x.dead, ..m }),
            Connection::initial_gone(x, c, p@.kind is Handshake),
            m.live(PacketKind::Initial) == o.live(PacketKind::Initial),
            !(c.phase_spec() is Open),
            m.phase_spec() is Open ==> c.phase_spec() is Closing && c.close_spec() == Some((false, r->Err_0, Seq::<u8>::empty())),
            !(m.phase_spec() is Open) ==> c.phase_spec() == m.phase_spec() && c.close_spec() == m.close_spec(),
            m.close_carried(r),
            packet_refused(o.out_log(), p@, r->Err_0),
            Connection::marks_one(o, c, path, len, first, p@),
            p@.dcid == first && o.gate_spec(path, len, &p),
            b.rxq() == o.rxq(),
            Connection::packet_judged(b, m, p@, r),
            crate::api_spec::ld_from::ld_from(o.ld_run(), c.ld_run(), crate::api_spec::ld_from::took_if(p@, true)),
            Connection::cut_one(o, c, p@, true),
            crate::api_spec::path_by::paths_by(o.paths, c.paths, o.hs_path, crate::api_spec::path_by::one_if(p@, true)),
            crate::api_spec::chals_by::chals_by(o.paths, c.paths, path, seq![p@], seq![true]),
            c.paths.has(path),
            m.phase_spec() is Closed ==> crate::conn::frame_stop::ran_or_ended(b.rxq(), p.kind, p@.dcid, p@.frames, m.peer_cids),
        ensures
            c.took_mid(o, path, len, first, p@),
            Connection::one_judged(o, c, path, len, first, p@, None),
    {
        reveal(Connection::initial_gone);
        reveal(Connection::moved_discard);
        assert forall|j: PacketKind| #[trigger] c.recv(j).received_pns() == m.recv(j).received_pns() by {
            assert(x.recv(j) == m.recv(j));
        }
        assert(c.records_only(o, true, p.kind, p.pn)) by { reveal(Connection::records_only); }
        Connection::lemma_in_pre(o, b, c, p@, true);
        Connection::lemma_one(o, c, path, len, first, p@, true);
        Connection::lemma_one_taken(o, b, m, c, path, len, first, p, r, None);
    }

    /// `on_gated_one_b`: the packet's frames ended the connection (`m`), which then lost its Initial space to a Handshake packet (`c`).
    pub(super) proof fn lemma_gated_ended(o: Connection, b: Connection, m: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, cx: RxCx, i: int, p: PlainPacket, r: Result<(), u64>)
        requires
            r is Ok,
            cx.packets[i] == p@,
            Connection::admits(o, p@),
            b.frames_same(o),
            m.records_only(o, true, p.kind, p.pn),
            Connection::initial_gone(m, c, p@.kind is Handshake),
            m.live(PacketKind::Initial) == o.live(PacketKind::Initial),
            !(m.phase_spec() is Open),
            Connection::marks_one(o, c, path, len, first, p@),
            p@.dcid == first && o.gate_spec(path, len, &p),
            b.rxq() == o.rxq(),
            Connection::packet_judged(b, m, p@, r),
            crate::api_spec::ld_from::ld_from(o.ld_run(), c.ld_run(), crate::api_spec::ld_from::took_if(p@, true)),
            Connection::cut_one(o, c, p@, true),
            crate::api_spec::path_by::paths_by(o.paths, c.paths, o.hs_path, crate::api_spec::path_by::one_if(p@, true)),
            crate::api_spec::chals_by::chals_by(o.paths, c.paths, path, seq![p@], seq![true]),
            c.paths.has(path),
            m.phase_spec() is Closed ==> crate::conn::frame_stop::ran_or_ended(b.rxq(), p.kind, p@.dcid, p@.frames, m.peer_cids),
        ensures
            c.took_mid(o, path, len, first, p@),
            Connection::one_judged(o, c, path, len, first, p@, None),
            !(c.phase_spec() is Open) && !(c.phase_spec() is Closing),
    {
        reveal(Connection::initial_gone);
        reveal(Connection::moved_discard);
        assert(!(m.phase_spec() is Closing)) by { reveal(Connection::packet_judged); }
        assert forall|j: PacketKind| #[trigger] c.recv(j).received_pns() == m.recv(j).received_pns() by {}
        assert(c.records_only(o, true, p.kind, p.pn)) by { reveal(Connection::records_only); }
        Connection::lemma_in_pre(o, b, c, p@, true);
        Connection::lemma_one(o, c, path, len, first, p@, true);
        Connection::lemma_one_taken(o, b, m, c, path, len, first, p, r, None);
    }

    /// What an admission leaves for the packet it admits.
    #[verifier::spinoff_prover]
    proof fn lemma_admitted(o: Connection, c: Connection, g: nat)
        requires
            Connection::dgram_frame(o, c),
            c.crypto_kept(o),
            o.crypto_room(g),
            forall|k: PacketKind| #[trigger] c.recv(k) == o.recv(k),
        ensures
            c.peer_tp == o.peer_tp,
            c.hs_path == o.hs_path,
            Connection::shut_rx(o, c),
            c.odcid_spec() == o.odcid_spec() && c.client_scid_spec() == o.client_scid_spec(),
            forall|j: PacketKind| #[trigger] c.recv(j).received_pns() == o.recv(j).received_pns(),
            c.crypto_room(g),
    {
        Connection::lemma_dgram_frame_keys(o, c);
        Connection::lemma_dgram_shut(o, c);
        assert(c.odcid_spec() == o.odcid_spec() && c.client_scid_spec() == o.client_scid_spec()) by { reveal(Connection::dgram_frame); }
        Connection::lemma_crypto_kept_g_refl(o, 0);
        Connection::lemma_room_kept(o, c, 0, g, g);
    }

    /// `on_gated_one_b`'s first step: the path admitted when it is new, or the packet dropped as no path is free (split for the
    /// rlimit). `r.1`: the recovery's event.
    #[verifier::spinoff_prover]
    fn admit_gated_b(&mut self, path: PathId, datagram_len: usize, known: bool, Tracked(bud): Tracked<&mut Budget>, Ghost(p): Ghost<PlainPacket>,
        Ghost(cx): Ghost<RxCx>, Ghost(i): Ghost<int>, Ghost(first): Ghost<Seq<u8>>) -> (r: (bool, Ghost<Seq<RxRecEv>>))
        requires
            0 <= i < cx.packets.len(),
            cx.packets[i] == p@,
            cx.path == path,
            cx.len == datagram_len,
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            known ==> old(self).slack(path),
            old(self).gate_spec(path, datagram_len, &p),
            p@.dcid == first,
        ensures
            final(bud).n() == old(bud).n(),
            final(bud).asked() <= old(bud).asked() + crate::ask::m_new_path(),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).wf(),
            final(self).settled(),
            final(self).phase_spec() is Open,
            final(self).now == old(self).now,
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            Connection::dgram_frame(*old(self), *final(self)),
            Connection::rs_left(*old(self), *final(self)),
            Connection::paths_within(*old(self), *final(self), path),
            !r.0 ==> {
                &&& *final(self) == *old(self)
                &&& !old(self).paths.has(path)
                &&& old(self).path_shut(path)
                &&& Connection::asks_rx(*old(self), old(bud).asked(), *final(self), final(bud).asked(), crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plain_load(p@))
                &&& old(self).took_one(*old(self), path, datagram_len, first, p@)
                &&& old(self).crypto_kept_g(*old(self), frames_crypto(p@.frames))
                &&& Connection::streams_rx(*old(self), *old(self), packets_frames(cx.packets))
                &&& Connection::ev_load(*old(self), *old(self)) == 0
                &&& Connection::rx_one_work(*old(self), *old(self), Seq::<RxRecEv>::empty(), cx, i)
                &&& Connection::n9_from(*old(self), *old(self), cx.rand)
                &&& Connection::one_judged(*old(self), *old(self), path, datagram_len, first, p@, None)
            },
            r.0 ==> {
                &&& final(self).paths.has(path)
                &&& final(self).slack(path)
                &&& final(self).rxq() == old(self).rxq()
                &&& final(self).rx_kept(*old(self))
                &&& final(self).crypto_kept(*old(self))
                &&& final(self).frames_same(*old(self))
                &&& final(self).peer_tp == old(self).peer_tp
                &&& final(self).hs_path == old(self).hs_path
                &&& forall|k: PacketKind| #[trigger] final(self).recv(k) == old(self).recv(k)
                &&& Connection::n9_kept(*old(self), *final(self))
                &&& Connection::rx_add_work(*old(self), *final(self), r.1@, cx)
                &&& Connection::packet_took(*old(self), *final(self), path, p@, false)
            },
    {
        hide(Connection::amp_grew);
        proof { Connection::lemma_gate_taken(*self, path, datagram_len, first, p); }
        let ghost g = frames_crypto(p@.frames);
        let ghost mut e_add: Seq<RxRecEv> = Seq::empty();
        proof {
            self.lemma_grew_same(*self);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_add_nil(*self, cx);
            Connection::lemma_still_struct(*self, *self, path);
            Connection::lemma_one_nil(*self, path, datagram_len, first, p@);
        }
        if !known {
            // §9: at `MAX_PATHS` the datagram is dropped uncounted; §8.1: else the whole datagram is counted,
            // including packets the gate already dropped.
            proof { self.lemma_solo(path); }
            proof {
                bud.ask(crate::ask::m_new_path());
            }
            let ok = self.admit_count(path, datagram_len as u64, Ghost(cx));
            if !ok {
                proof {
                    Connection::lemma_asks_new_path(*old(self), old(bud).asked(), *self, bud.asked(), p@);
                    Connection::lemma_one_refused(*old(self), path, datagram_len, first, p);
                    Connection::lemma_gated_dropped(*old(self), path, first, datagram_len, cx, i, g, cx.rand);
                }
                return (false, Ghost(Seq::empty()));
            }
            proof {
                e_add = seq![RxRecEv::AddPath(path)];
                Connection::lemma_dgram_shut(*old(self), *self);
                Connection::lemma_rx_cut(*old(self), *self);
                Connection::lemma_quiet_streams(*old(self), *self, SpecFrame::Ping);
                Connection::lemma_idle_none(*old(self), *self);
                assert(self.paths.wf()) by { reveal(parts::wf_parts); }
                assert(crate::path::stays_home(old(self).paths, self.paths));
                Connection::lemma_admitted_took(*old(self), *self, path, cx.packets[i]);
            }
        }
        proof { Connection::lemma_dgram_frame_keys(*old(self), *self); }
        (true, Ghost(e_add))
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
    //# Errors that result in the connection being unusable, such as an
    //# obvious violation of protocol semantics or corruption of state that
    //# affects an entire connection, MUST be signaled using a
    //# CONNECTION_CLOSE frame (Section 19.19).
    /// `on_counted_one_b` past the gate (split for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn on_gated_one_b(
        &mut self,
        path: PathId,
        datagram_len: usize,
        known: bool,
        p: PlainPacket,
        now: u64,
        at: PathId,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        Ghost(first): Ghost<Seq<u8>>,
    ) -> (r: Option<bool>)
        requires
            // QC6-LIFT (CONN-ACK): packet `i` of the datagram `cx`, handled at its time.
            0 <= i < cx.packets.len(),
            cx.packets[i] == p@,
            cx.path == path,
            cx.rand == rand@,
            cx.len == datagram_len,
            cx.now == now,
            now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            cx.at == at,
            old(self).paths.has(at),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            known == old(self).paths.has(path),
            known ==> old(self).slack(path),
            plain_wf(p@),
            old(self).crypto_room(frames_crypto(p@.frames)),
            // The gate let it through; its work is charged but for that.
            old(self).gate_spec(path, datagram_len, &p),
            Connection::admits(*old(self), p@),
            p@.dcid == first,
            old(bud).n() >= p@.frames.len() + c_frames(p@.frames) + c_record(p@.kind) + old(self).open_debt() + c_open(),
        ensures
            Connection::asks_rx(*old(self), old(bud).asked(), *final(self), final(bud).asked(), crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plain_load(p@)),
            // RFC 9000 §8.2.2, §8.2.3 (conn/rx_paths.rs): the PATH frames taken.
            final(self).took_one(*old(self), path, datagram_len, first, p@),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(*old(self)),
            final(self).crypto_kept_g(*old(self), frames_crypto(p@.frames)),
            r matches Some(kn) ==> final(self).phase_spec() is Open && kn == final(self).paths.has(path)
                && (kn ==> final(self).slack(path)),
            Connection::paths_within(*old(self), *final(self), path),
            // The packet's (`on_packet`).
            old(bud).n() + final(self).open_debt() <= final(bud).n() + p@.frames.len() + c_frames(p@.frames) + c_record(p@.kind) + old(self).open_debt(),
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plain_load(p@),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the packet's recovery events, after its path's admission.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(*old(self), *final(self), e, cx, i),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            r is None && final(self).phase_spec() is Open ==> final(self).path_shut(path),
            r is None && final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, _))
                && packet_refused(old(self).out_log(), p@, c)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
            // T4 (frame_stop.rs): the packet ran, or stopped the datagram.
            Connection::one_judged(*old(self), *final(self), path, datagram_len, first, p@, r),
    {
        let ghost g = frames_crypto(p@.frames);
        let ghost p0 = p;
        proof { Connection::lemma_gate_taken(*self, path, datagram_len, first, p); }
        let (ok, Ghost(e_add)) = self.admit_gated_b(path, datagram_len, known, Tracked(bud), Ghost(p), Ghost(cx), Ghost(i), Ghost(first));
        if !ok {
            return None;
        }
        let ghost b2 = *self;
        let ghost a2 = bud.asked();
        //= https://www.rfc-editor.org/rfc/rfc9000#section-5.2
        //# An
        //# endpoint MUST generate a connection error if processing the contents
        //# of these packets prior to discovering an error, or fully revert any
        //# changes made during that processing.
        proof { Connection::lemma_admitted(*old(self), b2, g); }
        let hs = matches!(p.kind, PacketKind::Handshake);
        let mut may = false;
        let r = self.on_packet_b(path, p, now, at, rand, Tracked(bud), Ghost(cx), Ghost(i), &mut may);
        let ghost e1 = if r is Err || !(self.phase_spec() is Open) {
            choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(b2, *self, e, cx, i, false)
        } else {
            choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_packet_work(b2, *self, e, cx, i)
        };
        proof {
            if r is Err || !(self.phase_spec() is Open) {
                Connection::lemma_packet_frames(b2, *self, e1, cx, i, false);
            }
            Connection::lemma_gated_chain(*old(self), b2, *self, path, g, e_add, e1, cx, i, rand@, p0.kind, p0.pn);
        }
        // An error, CONNECTION_CLOSE, or a closed connection.
        if r.is_err() || !matches!(self.lc.phase(), Phase::Open) {
            let ghost b3 = *self;
            let ghost a3 = bud.asked();
            proof {
                if hs && !old(self).live(PacketKind::Initial) {
                    Connection::lemma_hs_before(*old(self));
                }
            }
            self.shut_gated_b(r, may, hs, Tracked(bud), Ghost(*old(self)), Ghost(b2), Ghost(p0), Ghost(path), Ghost(datagram_len), Ghost(first), Ghost(e_add), Ghost(e1), Ghost(cx), Ghost(i));
            proof { Connection::lemma_asks_ended(*old(self), old(bud).asked(), b2, a2, b3, a3, *self, bud.asked(), p0@); }
            return None;
        }
        proof {
            Connection::lemma_one_by(*old(self), *self, e_add + e1, cx, i);
            Connection::lemma_gated_ran(*old(self), b2, *self, path, datagram_len, first, p0, r, e_add + e1, cx, i);
        }
        proof { self.lemma_slack_kept(b2, path); }
        proof { Connection::lemma_asks_gated(*old(self), old(bud).asked(), b2, a2, *self, bud.asked(), p0@); }
        Some(true)
    }

    #[verifier::spinoff_prover]
    pub(super) fn validate_hs_path_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            // A Handshake packet was processed, so the handshake is not complete.
            old(self).live(PacketKind::Handshake),
            old(self).pend@ == pend_empty(),
            old(bud).n() >= c_disc(),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(bud).asked() <= old(bud).asked() + crate::conn::m_pns(),
            paths_took(old(self).paths, final(self).paths, old(self).hs_path, old(self).hs_path, Seq::empty()),
            forall|p: PathId| #[trigger] paths_took(old(self).paths, final(self).paths, old(self).hs_path, p, Seq::empty()),
            final(self).paths.state_spec(final(self).hs_path) is Validated,
            final(self).paths.path(final(self).hs_path).mtu_ok,
            // C8: no close here (docs/design/rfcq-verus.md).
            final(self).lc == old(self).lc,
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).pend@ == pend_empty(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths.ids() == old(self).paths.ids(),
            crate::api_spec::path_heard::claims_kept(old(self).paths, final(self).paths),
            final(self).peer_used_kept(*old(self)),
            final(self).crypto_kept_g(*old(self), 0) && final(self).pns_same(*old(self)) && final(self).rx_log == old(self).rx_log,
            old(bud).n() - final(bud).n() <= c_disc(),
            Connection::rs_base(*old(self), *final(self)),
            !(old(self).phase_spec() is Closing && old(self).live(PacketKind::Initial)) ==> Connection::rs_left(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the received histories kept (CACK-R1); only the handshake path's state moves; the
            // Initial space's discard on `rs`.
            forall|j: PacketKind| #[trigger] final(self).recv(j).received_pns() == old(self).recv(j).received_pns(),
            forall|j: PacketKind| (#[trigger] final(self).recv(j)).holds_as(old(self).recv(j)),
            forall|q: PathId| q != old(self).hs_path ==> #[trigger] final(self).paths.state_spec(q) == old(self).paths.state_spec(q),
            !final(self).live(PacketKind::Initial),
            final(self).recv_h == old(self).recv_h,
            final(self).recv_1 == old(self).recv_1,
            final(self).live_h == old(self).live_h,
            old(self).live(PacketKind::Initial) ==> crate::api::recovery::rec_step_discard(
                old(self).rs_view()->0, final(self).rs_view()->0, PacketKind::Initial, old(self).rs.store(PacketKind::Initial).ents().len()),
            old(self).live(PacketKind::Initial) ==> crate::api_spec::ld_heard::did_one(old(self).ld_run(), final(self).ld_run(), crate::api_spec::ld_run::LdAct::Discard { k: PacketKind::Initial }),
            !old(self).live(PacketKind::Initial) ==> final(self).rs == old(self).rs,
            // RFC 9000 §8.1: the handshake's path is validated, and nothing else happens to any path.
            final(self).paths.amp_trace(old(self).hs_path) == old(self).paths.amp_trace(old(self).hs_path).push(AmpEv::Validated),
            forall|q: PathId| #[trigger] final(self).paths.ever(q) == old(self).paths.ever(q),
            forall|q: PathId| q != old(self).hs_path ==> #[trigger] final(self).paths.path(q) == old(self).paths.path(q),
            final(self).paths.state_spec(old(self).hs_path) is Validated && final(self).hs_path == old(self).hs_path,
            // N9: no CID issued.
            Connection::n9_kept(*old(self), *final(self)),
            Connection::recv_others(*old(self), *final(self), PacketKind::Handshake),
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
            assert(s0.paths.wf() && self.paths.wf()) by { reveal(parts::wf_parts); }
            crate::api_spec::path_heard::lemma_one_claims(s0.paths, self.paths, s0.hs_path, AmpEv::Validated);
            // The discard moves no round trip, and `pto_spec` has no backoff.
            s0.lemma_pto_spec_kept(*self);
            crate::cid::lemma_stay_same(s0.local_cids, self.local_cids);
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
        at: PathId,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        may: &mut bool,
    ) -> (r: Result<(), u64>)
        requires
            cx.rand == rand@,
            // QC6-LIFT (CONN-ACK): packet `i` of the datagram `cx`, handled at its time.
            0 <= i < cx.packets.len(),
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            cx.at == at,
            old(self).paths.has(at),
            cx.packets[i] == p@,
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            old(self).slack(path),
            plain_wf(p@),
            !old(self).recv(p.kind).is_duplicate_spec(p.pn),
            // Row mm-rec-paths: the gate lets an Initial or Handshake packet by on the handshake's path alone.
            !(p.kind is OneRtt) ==> path == old(self).hs_path,
            p.kind is OneRtt ==> old(self).complete,
            old(self).live(p.kind),
            old(self).crypto_room(frames_crypto(p@.frames)),
            old(bud).n() >= p@.frames.len() + c_frames(p@.frames) + c_record(p.kind) + old(self).open_debt() + c_open(),
        ensures
            // The new path's bytes are left to the caller.
            Connection::asks_rx(*old(self), old(bud).asked(), *final(self), final(bud).asked(), (crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::plain_load(p@) - crate::ask::m_new_path()) as nat),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            r is Ok && final(self).phase_spec() is Open ==> Connection::packet_took(*old(self), *final(self), path, p@, true)
                && final(self).got(*old(self), p.kind, p@.frames) && Connection::recv_moved(*old(self), *final(self), p.kind, p.pn, crate::payload::frames_elicit(p@.frames)),
            // Row mm-rec-paths: recovery and the paths moved frame by frame, then as the packet's record does (api_spec/ld_resp.rs).
            r is Ok && final(self).phase_spec() is Open ==> crate::api_spec::ld_resp::pkt_moved(old(self).ld_run(), final(self).ld_run(), old(self).paths, final(self).paths, old(self).hs_path, path, p.kind, p@.frames, now, old(self).peer_ack_tp_spec()),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths.has(path),
            r matches Err(c) ==> c <= VARINT_MAX,
            r is Err ==> final(self).recv(p.kind).seen() == old(self).recv(p.kind).seen(),
            final(self).records_only(*old(self), true, p.kind, p.pn),
            r is Ok && final(self).phase_spec() is Open ==> final(self).paths.path(path).peer_used
                == Some(p.dcid@),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).crypto_kept_g(*old(self), frames_crypto(p@.frames)),
            old(bud).n() + final(self).open_debt() <= final(bud).n() + p@.frames.len() + c_frames(p@.frames) + c_record(p.kind) + old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            // RFC 9002 §7.7: a packet processed opened a new allowance; one that failed closes the connection.
            r is Ok ==> final(self).burst_live(),
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= plain_load(p@),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the packet's recovery events.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_packet_work(*old(self), *final(self), e, cx, i),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            r matches Err(c) ==> packet_refused(old(self).out_log(), p@, c),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
            r is Ok && final(self).phase_spec() is Open ==> Connection::recv_others(*old(self), *final(self), p.kind),
            // T4: the frames judged in order, up to the first that ends the connection (frame_stop.rs).
            Connection::packet_judged(*old(self), *final(self), p@, r),
            // RFC 9001 §4.9.1: the Initial space goes with a Handshake packet recorded. One that failed or ended the connection leaves
            // it to the caller (`drop_initial_b`): only its frames ran, and the record's cost is left.
            final(self).live(PacketKind::Initial) == (old(self).live(PacketKind::Initial) && !(p.kind is Handshake && r is Ok && final(self).phase_spec() is Open)),
            r is Err || !(final(self).phase_spec() is Open) ==> {
                // The bytes of its frames alone: what the packet has left pays for the Initial space's (`drop_initial_b`).
                &&& Connection::asks_rx(*old(self), old(bud).asked(), *final(self), final(bud).asked(), crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frames_load(p@.frames))
                &&& exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(*old(self), *final(self), e, cx, i, false)
                &&& old(bud).n() + final(self).open_debt() <= final(bud).n() + p@.frames.len() + c_frames(p@.frames) + old(self).open_debt()
            },
            final(self).phase_spec() is Closed ==> crate::conn::frame_stop::ran_or_ended(old(self).rxq(), p@.kind, p@.dcid, p@.frames, final(self).peer_cids),
    {
        proof { reveal(Connection::asks_rx); }
        let ghost g = frames_crypto(p@.frames);
        let k = p.kind;
        let pn = p.pn;
        let dcid = p.dcid;
        let frames = p.frames;
        let (eliciting, non_probing, _) = scan_frames_b(frames.as_slice(), Tracked(bud));
        proof {
            assert(eliciting == crate::payload::frames_elicit(p@.frames)) by { lemma_elicit_view(frames@); }
            assert(non_probing == !crate::api_spec::conn_paths::frames_probe(p@.frames)) by { lemma_probe_view(frames@); }
        }
        let f = self.on_frames_b(k, path, dcid.as_slice(), frames, now, at, rand, Tracked(bud), Ghost(cx), Ghost(i), may);
        let ghost s1 = *self;
        let ghost e1 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(*old(self), s1, e, cx, i, f is Ok);
        proof {
            Connection::lemma_packet_frames(*old(self), s1, e1, cx, i, f is Ok);
            if f is Err || !(s1.phase_spec() is Open) {
                Connection::lemma_frames_end(*old(self), s1, e1, cx, i, f is Ok);
            }
            Connection::lemma_dgram_frame_keys(*old(self), s1);
            assert(s1.records_only(*old(self), true, k, pn)) by {
                reveal(Connection::dgram_frame);
                reveal(Connection::records_only);
                assert forall|j: PacketKind| #[trigger] s1.recv(j) == old(self).recv(j) by {}
            }
        }
        if f.is_err() {
            proof { Connection::lemma_packet_judged(*old(self), s1, s1, p@, f, f); }
            return f;
        }
        if !matches!(self.lc.phase(), Phase::Open) {
            proof { Connection::lemma_packet_judged(*old(self), s1, s1, p@, f, Ok(())); }
            return Ok(());
        }
        proof { reveal(parts::wf_parts); s1.recv(k).lemma_wf(); }
        self.after_frames_b(k, path, pn, dcid.as_slice(), eliciting, non_probing, now, rand, Tracked(bud), Ghost(cx), Ghost(i));
        proof {
            Connection::lemma_packet_judged(*old(self), s1, *self, p@, f, Ok(()));
            let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(s1, *self, e, cx, i);
            Connection::lemma_packet_cat(*old(self), s1, *self, e1, e2, cx, i);
            Connection::lemma_rx_cut(s1, *self);
            Connection::lemma_rx_trans(*old(self), s1, *self, packets_frames(cx.packets));
            Connection::lemma_crypto_kept_g_trans(*old(self), s1, *self, g, 0);
            Connection::lemma_dgram_frame_trans(*old(self), s1, *self);
            assert forall|j: PacketKind| #[trigger] s1.recv(j) == old(self).recv(j) by {}
            assert(self.odcid_spec() == s1.odcid_spec() && self.client_scid_spec() == s1.client_scid_spec()) by { reveal(Connection::dgram_frame); }
            assert(Connection::recv_moved(*old(self), *self, k, pn, eliciting)) by { reveal(Connection::recv_moved); }
            assert(!old(self).recv(k).received_pns().contains(pn)) by {
                old(self).recv(k).lemma_wf();
                reveal(parts::wf_parts);
            }
            Connection::lemma_quiet_streams(s1, *self, SpecFrame::Ping);
            Connection::lemma_n9_trans(*old(self), s1, *self, rand@);
            assert(self.peer_tp == old(self).peer_tp) by { reveal(Connection::dgram_frame); }
            Connection::lemma_idle_one(*old(self), *self, k, pn);
            Connection::lemma_after_pkt(*old(self), s1, *self, path, e2, cx, i, p@.frames, now);
            assert(old(self).paths.wf()) by { reveal(parts::wf_parts); }
            assert(self.hs_path == old(self).hs_path) by { reveal(Connection::dgram_frame); }
            self.lemma_home_ids();
            Connection::lemma_packet_took(*old(self), s1, *self, path, cx.packets[i]);
            assert(self.records_only(*old(self), true, k, pn)) by { reveal(Connection::records_only); }
        }
        Ok(())
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
    //# Senders MUST either use pacing or limit such bursts.
    /// A new burst allowance on `rs` (docs/design/burst-allowance.md): `on_datagram` calls it for a packet recorded,
    /// `on_timeout` for a loss or a PTO it declared. O(1).
    pub(super) fn burst_reset_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= crate::api::cost::x_rec(0),
        ensures
            final(bud).asked() <= old(bud).asked(),
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            final(self).wf(),
            crate::api::recovery::rec_step_burst_reset(old(self).rs_view()->0, final(self).rs_view()->0),
            Connection::pns_kept(*final(self), *old(self)),
            final(self).rs.ld_did(old(self).rs, crate::api_spec::ld_run::LdAct::Burst),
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

    /// What each packet's record begins with (RFC 9001 §4.9.1's discard, its number, the new burst allowance, the DCID it used):
    /// `after_frames_b` up to what only a 1-RTT packet asks for.
    #[verifier::spinoff_prover]
    fn packet_recorded_b(
        &mut self,
        k: PacketKind,
        path: PathId,
        pn: u64,
        dcid: &[u8],
        eliciting: bool,
        now: u64,
        Ghost(rand): Ghost<Seq<u8>>,
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
    )
        requires
            cx.rand == rand,
            now == old(self).now,
            cx.now == now,
            // QC6-LIFT (CONN-ACK): packet `i` of the datagram `cx`.
            0 <= i < cx.packets.len(),
            cx.path == path,
            cx.packets[i].kind == k,
            cx.packets[i].pn == pn,
            cx.packets[i].dcid == dcid@,
            old(self).wf(),
            old(self).settled(),
            old(self).paths.has(path),
            !old(self).recv(k).is_duplicate_spec(pn),
            // The space is live, so `pn` is new to its history too (§12.3).
            old(self).live(k),
            old(self).phase_spec() is Open,
            pn <= PN_MAX,
            dcid@.len() <= MAX_CID_LEN,
            old(bud).n() >= c_record(k),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(bud).asked() <= old(bud).asked() + 4 * crate::ask::m_cid() + crate::conn::m_pns(),
            paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, Seq::empty()),
            forall|j: PacketKind| #[trigger] final(self).recv(j).received_pns() == if j == k {
                old(self).recv(j).received_pns().insert(pn)
            } else {
                old(self).recv(j).received_pns()
            },
            // C8: no close here (docs/design/rfcq-verus.md).
            final(self).lc == old(self).lc,
            final(self).hs_path == old(self).hs_path,
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths.has(path),
            final(self).paths.path(path).peer_used == Some(dcid@),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).crypto_kept_g(*old(self), 0),
            old(bud).n() - final(bud).n() + super::cids::c_assign() <= c_record(k),
            Connection::rs_left(*old(self), *final(self)),
            final(self).burst_live(),
            Connection::streams_cut(*old(self), *final(self)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the record's events (the new burst allowance, the Initial discard).
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(*old(self), *final(self), e, cx, i) && Connection::rx_late(e, cx, i),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand),
            Connection::recv_others(*old(self), *final(self), k),
            // T4: what the next packet is judged by (frame_stop.rs).
            packet_settles(k, old(self).rxq(), final(self).rxq()),
            Connection::recv_moved(*old(self), *final(self), k, pn, eliciting),
            final(self).live(PacketKind::Initial) == (old(self).live(PacketKind::Initial) && !(k is Handshake)),
    {
        proof {
            reveal(parts::wf_parts);
            self.recv(k).lemma_wf();
            crate::api::cost::lemma_rec_cost_values();
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_crypto_kept_g_refl(*self, 0);
            self.lemma_grew_same(*self);
            Connection::lemma_quiet_took(*self, *self, path, SpecFrame::Ping);
            // §14.2: with the Initial space gone an earlier Handshake packet was taken (`spaces_kept`), and showed it.
            if k is Handshake && !self.live_i {
                assert(self.recv_h.received_pns() != Set::<u64>::empty());
                Connection::lemma_hs_seen_validated(*self);
            }
        }
        //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
        //# Thus, a client MUST discard Initial keys when it first sends a
        //# Handshake packet and a server MUST discard Initial keys when it first
        //# successfully processes a Handshake packet.
        // `live_i` too: the discard is owed however the path was validated.
        if matches!(k, PacketKind::Handshake) && (self.live_i || !matches!(self.paths.state(self.hs_path), PathState::Validated)) {
            self.validate_hs_path_b(Tracked(bud));
        }
        let ghost s00 = *self;
        proof {
            if s00 == *old(self) {
                crate::cid::lemma_stay_same(s00.local_cids, s00.local_cids);
            }
        }
        assert(packet_settles(k, old(self).rxq(), s00.rxq()));
        self.record_packet(k, pn, eliciting, now, Tracked(bud));
        let ghost s01 = *self;
        proof {
            assert(Connection::recv_moved(*old(self), s01, k, pn, eliciting)) by {
                reveal(Connection::recv_moved);
                assert(s00.recv(PacketKind::OneRtt) == old(self).recv(PacketKind::OneRtt));
                assert(s00.recv(PacketKind::Handshake) == old(self).recv(PacketKind::Handshake));
                assert(!(k is Handshake) ==> s00.recv(PacketKind::Initial) == old(self).recv(PacketKind::Initial));
            }
        }
        self.burst_reset_b(Tracked(bud));
        let ghost s1 = *self;
        proof {
            assert(s1.rs.store(PacketKind::Initial).next_pn_spec() == s01.rs.store(PacketKind::Initial).next_pn_spec());
            assert(s1.rs.store(PacketKind::Handshake).next_pn_spec() == s01.rs.store(PacketKind::Handshake).next_pn_spec());
            assert(s1.rs.store(PacketKind::OneRtt).next_pn_spec() == s01.rs.store(PacketKind::OneRtt).next_pn_spec());
            assert(s1.rxq() == s00.rxq());
            s1.rs.lemma_did_one(s01.rs, crate::api_spec::ld_run::LdAct::Burst);
            lemma_crypt_did(s1.ctx_i, s1.ctx_h, s01.rs.ld(), s1.rs.ld(), crate::api_spec::ld_run::LdAct::Burst);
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
            assert(Connection::recv_others(*old(self), s1, k)) by {
                assert forall|j: PacketKind| j != k && !(j is Initial && !s1.live_i) implies #[trigger] s1.recv(j) == old(self).recv(j) by {
                    assert(s1.recv(j) == s01.recv(j));
                    assert(s01.recv(j) == s00.recv(j));
                    assert(s00.recv(j) == old(self).recv(j));
                }
            }
            s1.rs.lemma_did_one(s01.rs, crate::api_spec::ld_run::LdAct::Burst);
            Connection::lemma_after_record(*old(self), s00, s1, cx, i);
            s1.lemma_grew_same(s00);
            s1.lemma_grew_trans(s00, *old(self));
        }
        let ghost ev = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(*old(self), s1, e, cx, i) && Connection::rx_unmoved(e);
        let newest = matches!(k, PacketKind::OneRtt) && match self.recv_1.largest() {
            Some(l) => l == pn,
            None => false,
        };
        self.note_peer_used(path, dcid, newest, Tracked(bud));
        let ghost s2 = *self;
        proof {
            assert(Connection::recv_moved(*old(self), s2, k, pn, eliciting)) by {
                reveal(Connection::recv_moved);
                assert forall|j: PacketKind| #[trigger] s2.recv(j) == s01.recv(j) by {}
            }
            Connection::lemma_proved_on(s1, s2);
            s2.lemma_grew_trans(s1, *old(self));
            Connection::lemma_n9_trans(*old(self), s00, s01, rand);
            Connection::lemma_n9_trans(*old(self), s01, s1, rand);
            Connection::lemma_n9_trans(*old(self), s1, s2, rand);
            Connection::lemma_crypto_kept_g_trans(*old(self), s1, s2, 0, 0);
            Connection::lemma_fixed_frame(s1, s2);
            Connection::lemma_dgram_frame_trans(*old(self), s1, s2);
            assert(Connection::stays(s1, s2, cx)) by {
                if k is OneRtt {
                    assert(cx.packets[i].kind is OneRtt);
                } else {
                    s1.lemma_one_path(path);
                }
            }
            Connection::lemma_after_used(*old(self), s1, s2, ev, cx, i);
            assert(paths_took(old(self).paths, s1.paths, old(self).hs_path, path, Seq::empty()));
            Connection::lemma_quiet_took(s1, s2, path, SpecFrame::Ping);
            lemma_took_cat(old(self).paths, s1.paths, s2.paths, old(self).hs_path, path, Seq::empty(), Seq::empty());
            assert(Seq::<SpecFrame>::empty() + Seq::<SpecFrame>::empty() =~= Seq::<SpecFrame>::empty());
            assert forall|j: PacketKind| #[trigger] s2.recv(j) == s1.recv(j) by {}
            assert(Connection::recv_others(*old(self), s2, k)) by {
                assert forall|j: PacketKind| j != k && !(j is Initial && !s2.live_i) implies #[trigger] s2.recv(j) == old(self).recv(j) by {
                    assert(s2.recv(j) == s1.recv(j));
                }
            }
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
            // RFC 9000 §9.3: only a packet that is not probing may move the connection.
            non_probing ==> !crate::api_spec::conn_paths::frames_probe(cx.packets[i].frames),
            cx.rand == rand@,
            now == old(self).now,
            cx.now == now,
            // QC6-LIFT (CONN-ACK): packet `i` of the datagram `cx`.
            0 <= i < cx.packets.len(),
            cx.path == path,
            cx.packets[i].kind == k,
            cx.packets[i].pn == pn,
            cx.packets[i].dcid == dcid@,
            old(self).wf(),
            old(self).settled(),
            old(self).paths.has(path),
            !old(self).recv(k).is_duplicate_spec(pn),
            // The space is live, so `pn` is new to its history too (§12.3).
            old(self).live(k),
            old(self).phase_spec() is Open,
            pn <= PN_MAX,
            dcid@.len() <= MAX_CID_LEN,
            old(bud).n() >= c_record(k),
        ensures
            // RFC 9000 §9.3: no move but to a usable path, or to that of a packet that did more than probe.
            final(self).paths.active_spec() != old(self).paths.active_spec() || crate::path::usable(old(self).paths.path(old(self).paths.active_spec()))
                ==> crate::path::usable(final(self).paths.path(final(self).paths.active_spec())) || final(self).paths.active_spec() == path && k is OneRtt && non_probing,
            final(bud).asked() <= old(bud).asked() + 8 * crate::ask::m_cid() + crate::conn::m_pns(),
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
            // RFC 9000 §9.3: it went where the newest non-probing packet came from, or could not.
            k is OneRtt && non_probing && final(self).recv(k).largest_spec() == Some(pn) ==> crate::api_spec::conn_paths::went_there(final(self).paths, path)
                || !crate::api_spec::conn_paths::reaches(final(self).paths, path),
            // A client with a zero-length CID has one for the path it is heard on (`path_followed`).
            k is OneRtt && final(self).peer_cids.zero_len_spec() ==> crate::api_spec::conn_paths::has_dcid(final(self).paths, path),
            k is OneRtt && path != final(self).paths.active_spec() && !crate::api_spec::conn_paths::has_dcid(final(self).paths, path)
                ==> crate::api_spec::p10a::all_held(final(self).paths, final(self).peer_cids.entries(), final(self).peer_cids.received_cids()),
            final(self).paths.path(path).peer_used == Some(dcid@),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).crypto_kept_g(*old(self), 0),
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
            Connection::n9_from(*old(self), *final(self), rand@),
            Connection::recv_others(*old(self), *final(self), k),
            // T4: what the next packet is judged by (frame_stop.rs).
            packet_settles(k, old(self).rxq(), final(self).rxq()),
            Connection::recv_moved(*old(self), *final(self), k, pn, eliciting),
            final(self).live(PacketKind::Initial) == (old(self).live(PacketKind::Initial) && !(k is Handshake)),
    {
        proof {
            reveal(parts::wf_parts);
            crate::api::cost::lemma_rec_cost_values();
        }
        self.packet_recorded_b(k, path, pn, dcid, eliciting, now, Ghost(rand@), Tracked(bud), Ghost(cx), Ghost(i));
        let ghost s2 = *self;
        let ghost ev = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(*old(self), s2, e, cx, i) && Connection::rx_late(e, cx, i);
        match k {
            PacketKind::OneRtt => {
                self.after_one_rtt(path, non_probing, pn, now, rand, Tracked(bud));
                proof {
                    Connection::lemma_fixed_frame(s2, *self);
                    Connection::lemma_dgram_frame_trans(*old(self), s2, *self);
                    Connection::lemma_calm_parts(s2, *self, path, 0);
                    crate::api_spec::path_heard::lemma_heard_step(s2.paths, self.paths, Seq::empty(), old(self).hs_path, cx, crate::api_spec::path_heard::PathWhy::Packet, 0, 0);
                    crate::api_spec::path_by::lemma_by_step(s2.paths, self.paths, old(self).hs_path, crate::api_spec::path_heard::PathWhy::Packet, cx.now, cx.rand, cx.packets[i], iset![cx.packets[i]]);
                    Connection::lemma_after_moved(*old(self), s2, *self, ev, cx, i);
                    Connection::lemma_proved_on(s2, *self);
                    self.lemma_grew_trans(s2, *old(self));
                    Connection::lemma_crypto_kept_g_trans(*old(self), s2, *self, 0, 0);
                    Connection::lemma_quiet_took(s2, *self, path, SpecFrame::Ping);
                    Connection::lemma_n9_trans(*old(self), s2, *self, rand@);
                    lemma_took_cat(old(self).paths, s2.paths, self.paths, old(self).hs_path, path, Seq::empty(), Seq::empty());
                    assert forall|j: PacketKind| #[trigger] self.recv(j) == s2.recv(j) by {}
                    assert(Connection::recv_moved(*old(self), *self, k, pn, eliciting)) by { reveal(Connection::recv_moved); }
                    assert(Connection::recv_others(*old(self), *self, k)) by {
                        assert forall|j: PacketKind| j != k && !(j is Initial && !self.live_i) implies #[trigger] self.recv(j) == old(self).recv(j) by {
                            assert(self.recv(j) == s2.recv(j));
                        }
                    }
                }
            },
            PacketKind::Initial | PacketKind::Handshake => {},
        }
    }

    /// The frames of a packet, taken in order (`on_frames_b` but for what its end decides).
    #[verifier::spinoff_prover]
    fn take_frames_b(
        &mut self,
        k: PacketKind,
        path: PathId,
        dcid: &[u8],
        frames: Vec<Frame>,
        now: u64,
        at: PathId,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        may: &mut bool,
        retired: &mut bool,
    ) -> (r: Result<(), u64>)
        requires
            cx.rand == rand@,
            // QC6-LIFT (CONN-ACK): packet `i` of the datagram `cx`, handled at its time.
            0 <= i < cx.packets.len(),
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            cx.at == at,
            old(self).paths.has(at),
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
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frames_load(frames_view(frames@)),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            r is Ok && final(self).phase_spec() is Open ==> paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, frames_view(frames@)),
            r is Ok && final(self).phase_spec() is Open ==> streams_took(old(self).streams, final(self).streams, frames_view(frames@)),
            final(self).amp_grew(*old(self)),
            final(self).hs_path == old(self).hs_path,
            final(self).wf(),
            !(final(self).phase_spec() is Closed),
            // A NEW_CONNECTION_ID taken (only one marks) leaves the walk of `on_frames_b`'s look at the mark.
            !*final(retired) ==> !final(self).pend@.stranding,
            *final(retired) ==> old(bud).n() + final(self).open_debt() + crate::cid::c_pc_walk() <= final(bud).n() + c_frames(frames_view(frames@)) + old(self).open_debt(),
            // All but the mark of a pending stranding is settled.
            (Connection { pend: old(self).pend, ..*final(self) }).settled(),
            final(self).frames_marked_g(*old(self), frames_crypto(frames_view(frames@))),
            final(self).pend@.stranding ==> {
                &&& crate::conn::frame_stop::frames_end(old(self).rxq(), k, dcid@, frames_view(frames@), None, false)
                &&& final(self).two_paths()
                &&& crate::api_spec::p10a::all_used(final(self).peer_cids.entries())
                &&& crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() + 2 * crate::ask::m_cid() + 640
                    <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frames_load(frames_view(frames@))
                &&& old(bud).n() + final(self).open_debt() + c_owed() + crate::cid::c_pc_walk() <= final(bud).n() + c_frames(frames_view(frames@)) + old(self).open_debt()
            },
            r matches Err(c) ==> c <= VARINT_MAX,
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_frames(frames_view(frames@)) + old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= frames_load(frames_view(frames@)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frames' recovery events; all of them when every frame ran.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(*old(self), *final(self), e, cx, i, r is Ok),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            r matches Err(c) ==> packet_refused(old(self).out_log(), cx.packets[i], c),
            // Row mm-rec-paths: every frame taken, recovery and the paths moved frame by frame (api_spec/ld_resp.rs).
            r is Ok && final(self).phase_spec() is Open ==> crate::api_spec::ld_resp::frames_moved(old(self).ld_run(), final(self).ld_run(), old(self).paths, final(self).paths, old(self).hs_path, path, k, frames_view(frames@), now, old(self).peer_ack_tp_spec()),
            // T4: each frame's verdict, in order, up to the first that ends the connection (frame_stop.rs).
            Connection::frames_judged(*old(self), *final(self), k, dcid@, frames_view(frames@), r),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
    {
        hide(Connection::frames_judged);  // revealed where the loop ends early (rlimit)
        *retired = false;
        let ghost fs = frames@;
        let ghost b0 = bud.n();
        proof {
            lemma_frames_ask(frames_view(fs), 0);
            lemma_frames_ask(frames_view(fs), fs.len() as int);
            assert(frames_view(fs).take(0) =~= Seq::<SpecFrame>::empty());
            Connection::lemma_rx_cut(*old(self), *self);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_upto_nil(*self, cx, i);
            reveal(parts::wf_parts);
            Connection::lemma_frames_took_nil(*self, path, frames_view(fs));
            lemma_frames_none(self.rxq(), k, dcid@, frames_view(fs));
            crate::api_spec::ld_resp::lemma_moved_nil(self.ld_run(), self.paths, self.hs_path, path, k, frames_view(fs), now, cx.tp);
        }
        let ghost mut evs: Seq<RxRecEv> = Seq::empty();
        proof {
            Connection::lemma_mark_start(*old(self), *self, bud.asked() as int, frames_view(fs), k, dcid@);
        }
        proof {
            Connection::lemma_onto_start(*old(self), *self, frames_view(fs), rand@, packets_frames(cx.packets));
        }
        for f in it: frames
            invariant
                Connection::mark_ok(*old(self), *self, *retired, b0 as int - bud.n() as int, bud.asked() as int, old(bud).asked() as int, frames_view(fs), it.index() as int, k, dcid@),
                crate::api_spec::mem_ask::sized() ==> bud.asked() + self.open_ask() <= old(bud).asked() + old(self).open_ask() + frames_ask(frames_view(fs), it.index() as int),
                Connection::rx_frames_upto(*old(self), *self, evs, cx, i, it.index() as int),
                crate::api_spec::ld_resp::frames_moved(old(self).ld_run(), self.ld_run(), old(self).paths, self.paths, old(self).hs_path, path, k, frames_view(fs).take(it.index() as int), now, cx.tp),
                self.peer_ack_tp_spec() == old(self).peer_ack_tp_spec(),
                Connection::frames_took(*old(self), *self, path, frames_view(fs), it.index() as int),
                frames_run(old(self).rxq(), k, dcid@, frames_view(fs).take(it.index() as int), self.rxq()),
                old(self).paths.has(path),
                old(self).slack(path),
                self.peer_tp == old(self).peer_tp,
                self.hs_path == old(self).hs_path,
                0 <= i < cx.packets.len(),
                cx.packets[i].frames == frames_view(fs),
                cx.packets[i].kind == k,
                cx.path == path,
                cx.now == now,
                cx.rand == rand@,
                now == old(self).now,
                cx.tp == old(self).peer_ack_tp_spec(),
                self.now == old(self).now,
                self.amp_grew(*old(self)),
                Connection::onto_ok(*old(self), *self, frames_view(fs), it.index() as int, rand@, packets_frames(cx.packets)),
                self.wf(),
                (Connection { pend: old(self).pend, ..*self }).settled(),
                old(self).crypto_room(frames_crypto(frames_view(fs))),
                b0 == old(bud).n(),
                b0 >= c_frames(frames_view(fs)) + old(self).open_debt() + c_open(),
                b0 + self.open_debt() <= bud.n() + c_frames(frames_view(fs).take(it.index() as int)) + old(self).open_debt(),
                self.phase_spec() is Open,
                self.paths.has(path),
                cx.at == at,
                self.paths.has(at),
                it.seq() == fs,
                frames_received(frames_view(fs), k),
                dcid@.len() <= MAX_CID_LEN,
                k is OneRtt ==> self.complete,
                self.live(k),
        {
            let ghost x = it.index() as int;
            let ghost s0 = *self;
            proof {
                assert(fs[x] == f);
                assert(frames_view(fs)[x] == f@);
                lemma_frames_ask(frames_view(fs), x);
                lemma_frames_crypto_take(frames_view(fs), x);
                lemma_frames_crypto_take(frames_view(fs), x + 1);
            }
            proof {
                lemma_c_frames_take(frames_view(fs), x);
                lemma_c_frames_take(frames_view(fs), x + 1);
                Connection::lemma_onto_frames(*old(self), *self, frames_view(fs), x, rand@, packets_frames(cx.packets));
                Connection::lemma_room_kept(*old(self), *self, frames_crypto(frames_view(fs).take(x)), frame_crypto(f@), frames_crypto(frames_view(fs)));
            }
            proof { self.lemma_slack_kept(*old(self), path); }
            tick(Tracked(bud), 1);
            let r = self.on_frame_marked_b(k, path, dcid, &f, now, at, rand, Tracked(bud), Ghost(cx), Ghost(i), Ghost(x), retired, Ghost(*old(self)),
                Ghost(b0 as int), Ghost(old(bud).asked() as int));
            proof {
                Connection::lemma_frames_turn(*old(self), s0, *self, k, dcid@, frames_view(fs), x, r);
                Connection::lemma_dgram_frame_keys(s0, *self);
                Connection::lemma_proved_on(s0, *self);
                let e2 = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(s0, *self, e, cx, i, x, r is Ok);
                Connection::lemma_upto_step(*old(self), s0, *self, evs, e2, cx, i, x, r is Ok);
                evs = evs + e2;
                Connection::lemma_onto_step(*old(self), s0, *self, frames_view(fs), x, rand@, packets_frames(cx.packets));
                if r is Ok && self.phase_spec() is Open {
                    Connection::lemma_frames_took_step(*old(self), s0, *self, path, frames_view(fs), x);
                    assert(s0.paths.wf() && self.paths.wf()) by {
                        reveal(parts::wf_parts);
                    }
                    Connection::lemma_frame_moved(s0, *self, e2, cx, i, x);
                    crate::api_spec::ld_resp::lemma_moved_push(old(self).ld_run(), s0.ld_run(), self.ld_run(), old(self).paths, s0.paths, self.paths, old(self).hs_path, path, k, frames_view(fs), x, now, cx.tp);
                }
            }
            if let Err(c) = &r {
                proof { Connection::lemma_onto_done(*old(self), *self, frames_view(fs), x + 1, rand@, packets_frames(cx.packets)); }
                proof { lemma_packet_refused(old(self).out_log(), cx.packets[i], x, *c); }
                proof { Connection::lemma_frames_false(*old(self), *self, evs, cx, i, r is Ok); }
                // An ACK of a number never sent (§13.1) and the retirement of the ID its own packet went to (§19.16) need not
                // close (`master::may_pass`, `frame_why`); a number past every ID sent must.
                *may = *c == PROTOCOL_VIOLATION && match &f {
                    Frame::Ack(_) => true,
                    Frame::RetireConnectionId(q) => *q <= self.local_cids.max_sent(),
                    _ => false,
                };
                proof { Connection::lemma_mark_done(*old(self), *self, *retired, b0 as int - bud.n() as int, bud.asked() as int, old(bud).asked() as int, frames_view(fs), x + 1, k, dcid@); }
                return r;
            }
            if !matches!(self.lc.phase(), Phase::Open) {
                let rr: Result<(), u64> = Ok(());
                proof { Connection::lemma_onto_done(*old(self), *self, frames_view(fs), x + 1, rand@, packets_frames(cx.packets)); }
                proof { Connection::lemma_frames_false(*old(self), *self, evs, cx, i, rr is Ok); }
                proof { reveal(Connection::frames_judged); }
                proof { Connection::lemma_mark_done(*old(self), *self, *retired, b0 as int - bud.n() as int, bud.asked() as int, old(bud).asked() as int, frames_view(fs), x + 1, k, dcid@); }
                return rr;
            }
        }
        let rr: Result<(), u64> = Ok(());
        proof {
            assert(frames_view(fs).take(fs.len() as int) =~= frames_view(fs));
            reveal(Connection::frames_took);
            Connection::lemma_onto_done(*old(self), *self, frames_view(fs), fs.len() as int, rand@, packets_frames(cx.packets));
            Connection::lemma_upto_fin(*old(self), *self, evs, cx, i, rr is Ok);
            Connection::lemma_frames_all(*old(self), *self, k, dcid@, frames_view(fs));
            Connection::lemma_mark_done(*old(self), *self, *retired, b0 as int - bud.n() as int, bud.asked() as int, old(bud).asked() as int, frames_view(fs), fs.len() as int, k, dcid@);
        }
        rr
    }

    /// What `take_frames_b`'s loop adds up over the `x` frames taken (opaque for its rlimit).
    #[verifier::opaque]
    spec fn onto_ok(a: Connection, c: Connection, fs: Seq<SpecFrame>, x: int, rand: Seq<u8>, src: ISet<SpecFrame>) -> bool {
        &&& Connection::n9_from(a, c, rand)
        &&& Connection::dgram_frame(a, c)
        &&& Connection::streams_rx(a, c, src)
        &&& Connection::ev_load(a, c) <= frames_load(fs.take(x))
        &&& c.frames_marked_g(a, frames_crypto(fs.take(x)))
        &&& Connection::rw_kept(a, c)
    }

    proof fn lemma_onto_start(a: Connection, c: Connection, fs: Seq<SpecFrame>, rand: Seq<u8>, src: ISet<SpecFrame>)
        requires
            Connection::n9_from(a, c, rand),
            Connection::dgram_frame(a, c),
            Connection::streams_rx(a, c, src),
            Connection::ev_load(a, c) == 0,
            c.frames_marked_g(a, 0),
            Connection::rw_kept(a, c),
        ensures
            Connection::onto_ok(a, c, fs, 0, rand, src),
    {
        reveal(Connection::onto_ok);
        assert(fs.take(0) =~= Seq::<SpecFrame>::empty());
        Connection::lemma_frames_marked_g_mono(c, a, 0, frames_crypto(fs.take(0)));
    }

    proof fn lemma_onto_frames(a: Connection, c: Connection, fs: Seq<SpecFrame>, x: int, rand: Seq<u8>, src: ISet<SpecFrame>)
        requires
            Connection::onto_ok(a, c, fs, x, rand, src),
        ensures
            c.frames_marked_g(a, frames_crypto(fs.take(x))),
    {
        reveal(Connection::onto_ok);
    }

    proof fn lemma_onto_step(a: Connection, b: Connection, c: Connection, fs: Seq<SpecFrame>, x: int, rand: Seq<u8>, src: ISet<SpecFrame>)
        requires
            0 <= x < fs.len(),
            b.wf(),
            Connection::onto_ok(a, b, fs, x, rand, src),
            Connection::n9_from(b, c, rand) || Connection::n9_kept(b, c),
            Connection::dgram_frame(b, c),
            Connection::streams_rx(b, c, src),
            Connection::ev_load(b, c) <= frame_load(fs[x]),
            c.frames_marked_g(b, frame_crypto(fs[x])),
            Connection::rw_kept(b, c),
        ensures
            Connection::onto_ok(a, c, fs, x + 1, rand, src),
    {
        reveal(Connection::onto_ok);
        Connection::lemma_frame_onto(a, b, c, fs, x, rand, src);
    }

    proof fn lemma_onto_done(a: Connection, c: Connection, fs: Seq<SpecFrame>, x: int, rand: Seq<u8>, src: ISet<SpecFrame>)
        requires
            Connection::onto_ok(a, c, fs, x, rand, src),
            0 <= x <= fs.len(),
        ensures
            Connection::rw_kept(a, c),
            Connection::n9_from(a, c, rand),
            Connection::dgram_frame(a, c),
            Connection::streams_rx(a, c, src),
            Connection::ev_load(a, c) <= frames_load(fs),
            c.frames_marked_g(a, frames_crypto(fs)),
    {
        reveal(Connection::onto_ok);
        lemma_frames_load_take(fs, x);
        lemma_frames_crypto_take(fs, x);
        Connection::lemma_frames_marked_g_mono(c, a, frames_crypto(fs.take(x)), frames_crypto(fs));
    }

    /// What `take_frames_b`'s loop says of the mark after `x` frames (opaque for the loop's rlimit): `used` of the walk budget
    /// so far, `asked` bytes asked for against `base` at the start.
    #[verifier::opaque]
    spec fn mark_ok(o: Connection, s: Connection, retired: bool, used: int, asked: int, base: int, fs: Seq<SpecFrame>, x: int, k: PacketKind, dcid: Seq<u8>) -> bool {
        &&& !retired ==> !s.pend@.stranding
        &&& retired ==> used + s.open_debt() + crate::cid::c_pc_walk() <= c_frames(fs.take(x)) + o.open_debt()
        &&& !(s.phase_spec() is Closed)
        &&& s.strand_ready()
        &&& s.pend@.stranding ==> {
            &&& crate::conn::frame_stop::frames_end(o.rxq(), k, dcid, fs, None, false)
            &&& used + s.open_debt() + c_owed() + crate::cid::c_pc_walk() <= c_frames(fs.take(x)) + o.open_debt()
            &&& crate::api_spec::mem_ask::sized() ==> asked + s.open_ask() + 2 * crate::ask::m_cid() + 640
                <= base + o.open_ask() + frames_ask(fs, x)
        }
    }

    proof fn lemma_mark_start(o: Connection, s: Connection, asked: int, fs: Seq<SpecFrame>, k: PacketKind, dcid: Seq<u8>)
        requires
            !s.pend@.stranding,
            !(s.phase_spec() is Closed),
        ensures
            Connection::mark_ok(o, s, false, 0, asked, asked, fs, 0, k, dcid),
    {
        reveal(Connection::strand_ready);
        reveal(Connection::mark_ok);
    }

    proof fn lemma_mark_done(o: Connection, s: Connection, retired: bool, used: int, asked: int, base: int, fs: Seq<SpecFrame>, x: int, k: PacketKind, dcid: Seq<u8>)
        requires
            Connection::mark_ok(o, s, retired, used, asked, base, fs, x, k, dcid),
            0 <= x <= fs.len(),
        ensures
            !retired ==> !s.pend@.stranding,
            retired ==> used + s.open_debt() + crate::cid::c_pc_walk() <= c_frames(fs) + o.open_debt(),
            !(s.phase_spec() is Closed),
            s.pend@.stranding ==> {
                &&& crate::conn::frame_stop::frames_end(o.rxq(), k, dcid, fs, None, false)
                &&& s.two_paths()
                &&& crate::api_spec::p10a::all_used(s.peer_cids.entries())
                &&& crate::api_spec::mem_ask::sized() ==> asked + s.open_ask() + 2 * crate::ask::m_cid() + 640
                    <= base + o.open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frames_load(fs)
                &&& used + s.open_debt() + c_owed() + crate::cid::c_pc_walk() <= c_frames(fs) + o.open_debt()
            },
    {
        reveal(Connection::strand_ready);
        reveal(Connection::mark_ok);
        lemma_c_frames_take(fs, x);
        lemma_frames_ask(fs, x);
        lemma_frames_ask(fs, fs.len() as int);
    }

    /// One frame of the loop: `s0` before it, `s` after, by `on_frame_b`'s ensures.
    proof fn lemma_mark_step(o: Connection, s0: Connection, s: Connection, was: bool, retired: bool, used0: int, used: int, asked0: int, asked: int,
        base: int, fs: Seq<SpecFrame>, x: int, k: PacketKind, dcid: Seq<u8>, r: Result<(), u64>)
        requires
            Connection::mark_ok(o, s0, was, used0, asked0, base, fs, x, k, dcid),
            0 <= x < fs.len(),
            retired == (was || fs[x] is NewConnectionId),
            // The loop's bounds at `s0`.
            used0 + s0.open_debt() <= c_frames(fs.take(x)) + o.open_debt(),
            crate::api_spec::mem_ask::sized() ==> asked0 + s0.open_ask() <= base + o.open_ask() + frames_ask(fs, x),
            frames_run(o.rxq(), k, dcid, fs.take(x), s0.rxq()),
            Connection::frame_judged(s0, s, k, dcid, fs[x], r),
            s.pend@.stranding && !s0.pend@.stranding ==> crate::conn::frame_stop::retires(fs[x]) && r is Ok,
            !(fs[x] is NewConnectionId) ==> s.pend@.stranding == s0.pend@.stranding,
            s0.strand_ready() ==> s.strand_ready(),
            !(s.phase_spec() is Closed),
            crate::api_spec::mem_ask::sized() ==> asked + s.open_ask() <= asked0 + s0.open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frame_load(fs[x]),
            used + s.open_debt() <= used0 + 1 + c_frame(fs[x]) + s0.open_debt(),
            fs[x] is NewConnectionId ==> used + s.open_debt() + crate::cid::c_pc_walk() <= used0 + 1 + c_frame(fs[x]) + s0.open_debt(),
            fs[x] is NewConnectionId && s.pend@.stranding ==> {
                &&& crate::api_spec::mem_ask::sized() ==> asked + s.open_ask() + 2 * crate::ask::m_cid() + 640
                    <= asked0 + s0.open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frame_load(fs[x])
                &&& used + s.open_debt() + c_owed() + crate::cid::c_pc_walk() <= used0 + 1 + c_frame(fs[x]) + s0.open_debt()
            },
        ensures
            Connection::mark_ok(o, s, retired, used, asked, base, fs, x + 1, k, dcid),
    {
        reveal(Connection::mark_ok);
        lemma_c_frames_take(fs, x);
        lemma_c_frames_take(fs, x + 1);
        lemma_frames_ask(fs, x);
        if s.pend@.stranding && !s0.pend@.stranding {
            reveal(Connection::frame_judged);
            crate::conn::frame_stop::lemma_frames_may_strand(o.rxq(), k, dcid, fs, x, s0.rxq());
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
        at: PathId,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        may: &mut bool,
    ) -> (r: Result<(), u64>)
        requires
            cx.rand == rand@,
            // QC6-LIFT (CONN-ACK): packet `i` of the datagram `cx`, handled at its time.
            0 <= i < cx.packets.len(),
            cx.path == path,
            cx.now == now,
            now == old(self).now,
            cx.tp == old(self).peer_ack_tp_spec(),
            cx.at == at,
            old(self).paths.has(at),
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
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frames_load(frames_view(frames@)),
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
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            // H34F-R14.
            Connection::ev_load(*old(self), *final(self)) <= frames_load(frames_view(frames@)),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frames' recovery events; all of them when every frame ran.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(*old(self), *final(self), e, cx, i, r is Ok),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            r matches Err(c) ==> packet_refused(old(self).out_log(), cx.packets[i], c),
            // Row mm-rec-paths: every frame taken, recovery and the paths moved frame by frame (api_spec/ld_resp.rs).
            r is Ok && final(self).phase_spec() is Open ==> crate::api_spec::ld_resp::frames_moved(old(self).ld_run(), final(self).ld_run(), old(self).paths, final(self).paths, old(self).hs_path, path, k, frames_view(frames@), now, old(self).peer_ack_tp_spec()),
            // T4: each frame's verdict, in order, up to the first that ends the connection (frame_stop.rs).
            Connection::frames_judged(*old(self), *final(self), k, dcid@, frames_view(frames@), r),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
            final(self).phase_spec() is Closed ==> crate::conn::frame_stop::ran_or_ended(old(self).rxq(), k, dcid@, frames_view(frames@), final(self).peer_cids),
    {
        let ghost fs = frames_view(frames@);
        let mut retired = false;
        let r = self.take_frames_b(k, path, dcid, frames, now, at, rand, Tracked(bud), Ghost(cx), Ghost(i), may, &mut retired);
        let ghost s1 = *self;
        if !retired {
            proof { Connection::lemma_mark_cleared(*old(self), s1, *self, r, cx, i, k, dcid@, fs); }
            return r;
        }
        proof {
            self.lemma_weak_of_wf();
            assert(self.paths.wf() && self.peer_cids.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
        }
        let a = self.paths.active();
        if !self.is_stale(a, Tracked(bud)) {
            // Never marked, or marked and given an ID by the close of a later frame.
            self.clear_mark();
            proof { Connection::lemma_mark_cleared(*old(self), s1, *self, r, cx, i, k, dcid@, fs); }
            return r;
        }
        self.settle_stranding(Tracked(bud));
        // An error after the last ID went: there is none to send its close with, and the end is as silent as before it.
        let silent = r.is_err() && matches!(self.lc.phase(), Phase::Closed);
        let rr: Result<(), u64> = if silent { *may = false; Ok(()) } else { r };
        proof { Connection::lemma_settled_on(*old(self), s1, *self, r, rr, cx, i, k, dcid@, fs); }
        rr
    }

    /// A mark that the frames' own closing left nothing of (`clear_mark`): `on_frames_b`'s ensures are as they were.
    #[verifier::spinoff_prover]
    proof fn lemma_mark_cleared(o: Connection, s1: Connection, c: Connection, r: Result<(), u64>, cx: RxCx, i: int, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>)
        requires
            o.wf(),
            o.settled(),
            o.phase_spec() is Open,
            0 <= i < cx.packets.len(),
            cx.packets[i].frames == fs,
            cx.packets[i].kind == k,
            cx.now == o.now,
            cx.tp == o.peer_ack_tp_spec(),
            o.paths.has(cx.path),
            frames_received(fs, k),
            // `take_frames_b`'s.
            s1.amp_grew(o),
            s1.wf(),
            (Connection { pend: o.pend, ..s1 }).settled(),
            s1.frames_marked_g(o, frames_crypto(fs)),
            r matches Err(c) ==> c <= VARINT_MAX,
            Connection::rw_kept(o, s1),
            Connection::streams_rx(o, s1, packets_frames(cx.packets)),
            Connection::ev_load(o, s1) <= frames_load(fs),
            Connection::dgram_frame(o, s1),
            s1.now == o.now,
            s1.hs_path == o.hs_path,
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(o, s1, e, cx, i, r is Ok),
            s1.close_carried(r),
            r matches Err(c) ==> packet_refused(o.out_log(), cx.packets[i], c),
            r is Ok && s1.phase_spec() is Open ==> crate::api_spec::ld_resp::frames_moved(o.ld_run(), s1.ld_run(), o.paths, s1.paths, o.hs_path, cx.path, k, fs, o.now, o.peer_ack_tp_spec()),
            r is Ok && s1.phase_spec() is Open ==> paths_took(o.paths, s1.paths, o.hs_path, cx.path, fs),
            r is Ok && s1.phase_spec() is Open ==> streams_took(o.streams, s1.streams, fs),
            Connection::frames_judged(o, s1, k, dcid, fs, r),
            Connection::n9_from(o, s1, cx.rand),
            // `clear_mark`'s.
            c == (Connection { pend: Ghost(PendPieces { stranding: false, ..s1.pend@ }), ..s1 }),
        ensures
            r is Ok && c.phase_spec() is Open ==> paths_took(o.paths, c.paths, o.hs_path, cx.path, fs),
            r is Ok && c.phase_spec() is Open ==> streams_took(o.streams, c.streams, fs),
            c.amp_grew(o),
            c.settled(),
            c.frames_kept_g(o, frames_crypto(fs)),
            Connection::rw_kept(o, c),
            Connection::streams_rx(o, c, packets_frames(cx.packets)),
            Connection::ev_load(o, c) <= frames_load(fs),
            Connection::dgram_frame(o, c),
            c.now == o.now,
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(o, c, e, cx, i, r is Ok),
            c.close_carried(r),
            r matches Err(x) ==> packet_refused(o.out_log(), cx.packets[i], x),
            r is Ok && c.phase_spec() is Open ==> crate::api_spec::ld_resp::frames_moved(o.ld_run(), c.ld_run(), o.paths, c.paths, o.hs_path, cx.path, k, fs, o.now, o.peer_ack_tp_spec()),
            Connection::frames_judged(o, c, k, dcid, fs, r),
            Connection::n9_from(o, c, cx.rand),
    {
        let e = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(o, s1, e, cx, i, r is Ok);
        reveal(Connection::rx_frames_work);
        reveal(Connection::rx_work);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::frames_judged);
        reveal(Connection::dgram_frame);
        reveal(Connection::got);
        Connection::lemma_pend_blind(c, s1);
        assert(c.pend@ == o.pend@);
        assert(c.rec_st() == s1.rec_st() && c.ld_run() == s1.ld_run());
        let (x, y) = (c.rx_rec_req(o, cx.path), s1.rx_rec_req(o, cx.path));
        assert(x.recorded =~= y.recorded);
        assert(x.validated =~= y.validated);
        assert(x == y);
        assert(Connection::rx_frames_work(o, c, e, cx, i, r is Ok));
    }

    /// The frames moved frame by frame, then the connection went back to a path with an ID, or closed.
    proof fn lemma_moved_then_idle(o: crate::api_spec::ld_run::LdRun, n: crate::api_spec::ld_run::LdRun, a: crate::path::Paths, b: crate::path::Paths, b2: crate::path::Paths, hs: PathId, path: PathId,
        k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: crate::api::recovery::AckTp)
        requires
            crate::api_spec::ld_resp::frames_moved(o, n, a, b, hs, path, k, fs, now, tp),
            fs.len() > 0,
            b.wf(),
            b2.wf(),
            b2.ids() == b.ids(),
            crate::path::stays_home(b, b2),
            paths_idle(b, b2),
            forall|q: PathId| #[trigger] b.has(q) ==> (b2.state_spec(q) is Validated <==> b.state_spec(q) is Validated),
        ensures
            crate::api_spec::ld_resp::frames_moved(o, n, a, b2, hs, path, k, fs, now, tp),
    {
        reveal_with_fuel(crate::api_spec::ld_resp::frames_moved, 1);
        let (m, p) = choose|m: crate::api_spec::ld_run::LdRun, p: crate::path::Paths| crate::api_spec::ld_resp::frames_moved(o, m, a, p, hs, path, k, fs.drop_last(), now, tp)
            && #[trigger] crate::api_spec::ld_resp::frame_moved(m, n, p, b, hs, path, (k, fs.last()), now, tp);
        assert forall|q: PathId| #[trigger] b2.has(q) == b.has(q) by {}
        assert forall|q: PathId| #[trigger] p.has(q) && p.state_spec(q) is Validated implies b2.state_spec(q) is Validated by {
            assert(b.has(q));
            assert(b.state_spec(q) is Validated);
        }
        assert(b2.ids() == p.ids());
        match fs.last() {
            SpecFrame::PathResponse(y) => {
                assert forall|q: PathId| #[trigger] b2.has(q) implies path_idle(known_path(p, q), b2.path(q)) by {
                    assert(b.has(q));
                    assert(path_idle(known_path(b, q), b2.path(q)));
                    assert(path_idle(known_path(p, q), b.path(q)));
                }
                let d = choose|d: [u8; 8]| d@ == y && #[trigger] crate::path::response_data(p, b, d);
                assert(crate::path::response_data(p, b2, d)) by {
                    assert forall|q: PathId| #[trigger] p.has(q) && !(p.state_spec(q) is Validated) && b2.state_spec(q) is Validated implies crate::path::sole_taker(p, q, d) by {
                        assert(b.has(q));
                    }
                    assert forall|q: PathId| #[trigger] p.has(q) && crate::path::sole_taker(p, q, d) implies b2.state_spec(q) is Validated
                        && (crate::path::past_wide(p.path(q).sent, d) ==> b2.path(q).mtu_ok) by {
                        assert(b.has(q));
                        assert(b.state_spec(q) is Validated);
                        assert(b2.has(q));
                        assert(path_idle(known_path(b, q), b2.path(q)));
                    }
                    assert forall|q: PathId| #[trigger] b2.has(q) && crate::path::answers(b2.path(q), d) implies crate::path::sent_elsewhere(p, q, d) by {
                        assert(b.has(q));
                        assert(path_idle(known_path(b, q), b2.path(q)));
                        assert(crate::path::answers(b.path(q), d));
                    }
                }
                assert forall|q: PathId| #[trigger] crate::api_spec::ld_resp::newly(p, b2, q) <==> crate::api_spec::ld_resp::newly(p, b, q) by {
                    if p.has(q) {
                        assert(b.has(q));
                    }
                }
                assert(paths_idle(p, b2));
                if !(n == m && forall|q: PathId| !#[trigger] crate::api_spec::ld_resp::newly(p, b, q)) {
                    let q = choose|q: PathId| #[trigger] crate::api_spec::ld_resp::resp_reset(m, n, p, b, q);
                    assert(crate::api_spec::ld_resp::resp_reset(m, n, p, b2, q));
                }
            },
            f => {
                assert forall|q: PathId| q != hs && #[trigger] b2.has(q) && b2.state_spec(q) is Validated implies known_path(b, q).state is Validated by {
                    assert(b.has(q));
                }
                crate::conn::rx_paths::lemma_took_idle(b, b2, hs, path);
                crate::conn::rx_paths::lemma_took_cat(p, b, b2, hs, path, seq![f], Seq::empty());
                assert(seq![f] + Seq::<SpecFrame>::empty() =~= seq![f]);
            },
        }
        assert(crate::api_spec::ld_frames::ld_frame(m, n, (k, fs.last()), now, tp));
        assert(p.wf() ==> b2.wf());
        match fs.last() {
            SpecFrame::PathResponse(y) => assert(crate::api_spec::ld_resp::resp_step(m, n, p, b2, y)),
            f => assert(paths_took(p, b2, hs, path, seq![f])),
        }
        assert(crate::api_spec::ld_resp::frame_moved(m, n, p, b2, hs, path, (k, fs.last()), now, tp));
    }

    /// `on_frames_b`'s ensures after `settle_stranding`, from `take_frames_b`'s (`s1`) and what settling did.
    #[verifier::spinoff_prover]
    proof fn lemma_settled_on(o: Connection, s1: Connection, c: Connection, r: Result<(), u64>, rr: Result<(), u64>, cx: RxCx, i: int, k: PacketKind,
        dcid: Seq<u8>, fs: Seq<SpecFrame>)
        requires
            o.wf(),
            o.settled(),
            o.phase_spec() is Open,
            0 <= i < cx.packets.len(),
            cx.packets[i].frames == fs,
            cx.packets[i].kind == k,
            cx.now == o.now,
            cx.tp == o.peer_ack_tp_spec(),
            o.paths.has(cx.path),
            frames_received(fs, k),
            // `take_frames_b`'s.
            s1.amp_grew(o),
            s1.wf(),
            (Connection { pend: o.pend, ..s1 }).settled(),
            s1.frames_marked_g(o, frames_crypto(fs)),
            r matches Err(c) ==> c <= VARINT_MAX,
            Connection::rw_kept(o, s1),
            Connection::streams_rx(o, s1, packets_frames(cx.packets)),
            Connection::ev_load(o, s1) <= frames_load(fs),
            Connection::dgram_frame(o, s1),
            s1.now == o.now,
            s1.hs_path == o.hs_path,
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(o, s1, e, cx, i, r is Ok),
            s1.close_carried(r),
            r matches Err(c) ==> packet_refused(o.out_log(), cx.packets[i], c),
            r is Ok && s1.phase_spec() is Open ==> crate::api_spec::ld_resp::frames_moved(o.ld_run(), s1.ld_run(), o.paths, s1.paths, o.hs_path, cx.path, k, fs, o.now, o.peer_ack_tp_spec()),
            r is Ok && s1.phase_spec() is Open ==> paths_took(o.paths, s1.paths, o.hs_path, cx.path, fs),
            r is Ok && s1.phase_spec() is Open ==> streams_took(o.streams, s1.streams, fs),
            Connection::frames_judged(o, s1, k, dcid, fs, r),
            Connection::n9_from(o, s1, cx.rand),
            s1.pend@.stranding,
            crate::api_spec::p10a::all_used(s1.peer_cids.entries()),
            !(s1.phase_spec() is Closed),
            crate::conn::frame_stop::frames_end(o.rxq(), k, dcid, fs, None, false),
            // `settle_stranding`'s.
            c.wf(),
            c.lc == s1.lc || c.phase_spec() is Closed && c.close_spec() is None && c.stranded(),
            c.peer_cids == s1.peer_cids,
            c.frames_marked(s1),
            c.hs_path == s1.hs_path,
            !c.pend@.stranding,
            Connection::rs_kept(s1, c),
            Connection::n9_kept(s1, c),
            c.amp_grew(s1),
            crate::path::stays_home(s1.paths, c.paths),
            Connection::streams_settled(s1, c),
            Connection::rx_quiet_any(s1, c),
            Connection::crx_kept(s1, c),
            c.chal_used == s1.chal_used,
            c.local_tp == s1.local_tp,
            // What the packet's end says for it.
            rr == (if r is Err && c.phase_spec() is Closed { Ok::<(), u64>(()) } else { r }),
        ensures
            r is Ok && c.phase_spec() is Open ==> paths_took(o.paths, c.paths, o.hs_path, cx.path, fs),
            r is Ok && c.phase_spec() is Open ==> streams_took(o.streams, c.streams, fs),
            c.amp_grew(o),
            c.settled(),
            c.frames_kept_g(o, frames_crypto(fs)),
            Connection::rw_kept(o, c),
            Connection::streams_rx(o, c, packets_frames(cx.packets)),
            Connection::ev_load(o, c) <= frames_load(fs),
            Connection::dgram_frame(o, c),
            c.now == o.now,
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(o, c, e, cx, i, rr is Ok),
            c.close_carried(rr),
            rr matches Err(x) ==> packet_refused(o.out_log(), cx.packets[i], x),
            rr is Ok && c.phase_spec() is Open ==> crate::api_spec::ld_resp::frames_moved(o.ld_run(), c.ld_run(), o.paths, c.paths, o.hs_path, cx.path, k, fs, o.now, o.peer_ack_tp_spec()),
            Connection::frames_judged(o, c, k, dcid, fs, rr),
            Connection::n9_from(o, c, cx.rand),
            c.phase_spec() is Closed ==> crate::conn::frame_stop::ran_or_ended(o.rxq(), k, dcid, fs, c.peer_cids),
    {
        reveal(parts::wf_parts);
        assert(s1.paths.wf() && c.paths.wf() && o.paths.wf());
        s1.paths.lemma_wf();
        c.paths.lemma_wf();
        reveal(crate::conn::frame_stop::frames_end);
        let (n, m) = choose|n: int, m: RxQ| #[trigger] crate::conn::frame_stop::frame_ends(o.rxq(), k, dcid, fs, n, m, None, false);
        assert(crate::conn::frame_stop::retires(fs[n]));
        let j = Connection::lemma_last_new_cid(fs, n);
        assert(fs[j] is NewConnectionId);
        assert(k is OneRtt);
        assert(has_short(cx.packets)) by {
            assert(cx.packets[i].kind is OneRtt);
        }
        assert(c.paths.ids() == s1.paths.ids());
        assert(s1.paths.ids() == o.paths.ids());
        assert forall|q: PathId| #[trigger] s1.paths.has(q) implies (c.paths.state_spec(q) is Validated <==> s1.paths.state_spec(q) is Validated) by {
            assert(crate::api_spec::path_reset::paths_grew(s1.paths, c.paths)) by {
                reveal(crate::api_spec::path_heard::tr_same);
                            }
            crate::api_spec::ld_resp::lemma_stays_validated(s1.paths, c.paths);
        }
        assert(c.phase_spec() is Open ==> s1.phase_spec() is Open);
        assert(c.pend@ == o.pend@);
        assert(Connection::rx_ended(o, c));
        assert(Connection::no_revival(o, c));
        if s1.streams is Some && c.streams is None {
            let x = s1.streams->0;
            assert(x.wf()) by { reveal(parts::wf_streams); }
        }
        Connection::lemma_frame_cid(s1, c, cx, i, j, r is Ok, 0);
        Connection::lemma_dgram_frame_trans(o, s1, c);
        Connection::lemma_n9_trans(o, s1, c, cx.rand);
        let e = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frames_work(o, s1, e, cx, i, r is Ok);
        let e2 = Connection::lemma_work_settled(o, s1, c, e, cx, i, j, r is Ok, rr is Ok);
        if rr is Ok && c.phase_spec() is Open {
            Connection::lemma_moved_then_idle(o.ld_run(), s1.ld_run(), o.paths, s1.paths, c.paths, o.hs_path, cx.path, k, fs, o.now, o.peer_ack_tp_spec());
            assert forall|q: PathId| q != o.hs_path && #[trigger] c.paths.has(q) && c.paths.state_spec(q) is Validated implies known_path(s1.paths, q).state is Validated by {
                assert(s1.paths.has(q));
            }
            crate::conn::rx_paths::lemma_took_idle(s1.paths, c.paths, o.hs_path, cx.path);
            assert forall|q: PathId| #[trigger] c.paths.has(q) == s1.paths.has(q) by {}
            assert forall|q: PathId| #[trigger] o.paths.has(q) == s1.paths.has(q) by {}
            crate::conn::rx_paths::lemma_took_cat(o.paths, s1.paths, c.paths, o.hs_path, cx.path, fs, Seq::empty());
            assert(fs + Seq::<SpecFrame>::empty() =~= fs);
        }
        assert(Connection::frames_judged(o, c, k, dcid, fs, rr)) by {
            reveal(Connection::frames_judged);
            if c.phase_spec() is Open {
                assert(c.rxq() == s1.rxq());
            } else if c.lc != s1.lc {
                // Closed by the packet's end: silently, whatever the frames said.
                assert(c.close_spec() is None);
                crate::conn::frame_stop::lemma_frames_end(o.rxq(), k, dcid, fs, n, m, None, false);
                if r is Ok && s1.phase_spec() is Open {
                    crate::conn::frame_stop::lemma_given_run(o.rxq(), k, dcid, fs, s1.rxq());
                }
                assert(crate::conn::frame_stop::given_by(o.peer_cids, fs, c.peer_cids));
            }
        }
        if c.phase_spec() is Closed {
            reveal(Connection::frames_judged);
            if r is Ok && s1.phase_spec() is Open {
                assert(crate::conn::frame_stop::frames_run(o.rxq(), k, dcid, fs, s1.rxq()) && s1.rxq().peer_cids == c.peer_cids);
            }
        }
    }

    /// The last NEW_CONNECTION_ID of the packet.
    proof fn lemma_last_new_cid(fs: Seq<SpecFrame>, n: int) -> (j: int)
        requires
            0 <= n < fs.len(),
            fs[n] is NewConnectionId,
        ensures
            0 <= j < fs.len(),
            fs[j] is NewConnectionId,
            forall|x: int| j < x < fs.len() ==> !(#[trigger] fs[x] is NewConnectionId),
        decreases fs.len(),
    {
        if fs.last() is NewConnectionId {
            fs.len() - 1
        } else {
            let d = fs.drop_last();
            assert(d[n] == fs[n]);
            let j = Connection::lemma_last_new_cid(d, n);
            assert(d[j] == fs[j]);
            assert forall|x: int| j < x < fs.len() implies !(#[trigger] fs[x] is NewConnectionId) by {
                if x < d.len() {
                    assert(d[x] == fs[x]);
                }
            }
            j
        }
    }

    /// `on_frame_b`'s PATH_CHALLENGE arm (split from it for the rlimit).
    proof fn lemma_arm_challenge(o: Connection, c: Connection, cx: RxCx, i: int, j: int, d: [u8; 8])
        requires
            o.wf(),
            o.paths.has(cx.path),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] == SpecFrame::PathChallenge(d@),
            c.frames_kept(o),
            Connection::rx_hush(o, c),
            Connection::n9_kept(o, c),
            Connection::challenged(o.paths, c.paths, cx.path, d),
            challenge_taken(o.paths.path(cx.path), c.paths.path(cx.path), d@),
            kept(o.paths, c.paths, cx.path),
        ensures
            Connection::rx_frame_work(o, c, seq![RxRecEv::Challenge(i as nat, j as nat)], cx, i, j, true),
            Connection::dgram_frame(o, c),
            paths_took(o.paths, c.paths, o.hs_path, cx.path, seq![SpecFrame::PathChallenge(d@)]),
    {
        Connection::lemma_calm_parts(o, c, cx.path, 0);
        Connection::lemma_frame_challenge(o, c, cx, i, j, true, d);
        Connection::lemma_fixed_frame(o, c);
        assert(o.paths.wf()) by { reveal(parts::wf_parts); }
        lemma_took_challenge(o.paths, c.paths, o.hs_path, cx.path, d@);
    }

    /// `on_frame_b`, with the mark's bookkeeping of `take_frames_b`'s loop (split from it for the rlimit). The budget's tick for
    /// the frame is the loop's.
    #[verifier::spinoff_prover]
    fn on_frame_marked_b(
        &mut self,
        k: PacketKind,
        path: PathId,
        dcid: &[u8],
        f: &Frame,
        now: u64,
        at: PathId,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        Ghost(j): Ghost<int>,
        retired: &mut bool,
        Ghost(o): Ghost<Connection>,
        Ghost(b0): Ghost<int>,
        Ghost(base): Ghost<int>,
    ) -> (r: Result<(), u64>)
        requires
            cx.rand == rand@,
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
            cx.at == at,
            old(self).paths.has(at),
            frame_wf(f@),
            frame_permitted(spec_frame_type(f@), k),
            !(f@ is HandshakeDone),
            dcid@.len() <= MAX_CID_LEN,
            k is OneRtt ==> old(self).complete,
            old(self).live(k),
            old(bud).n() >= c_frame(f@) + old(self).open_debt() + c_open(),
            Connection::mark_ok(o, *old(self), *old(retired), b0 - old(bud).n() - 1, old(bud).asked() as int, base, cx.packets[i].frames, j, k, dcid@),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] == f@,
            frames_run(o.rxq(), k, dcid@, cx.packets[i].frames.take(j), old(self).rxq()),
            b0 - old(bud).n() - 1 + old(self).open_debt() <= c_frames(cx.packets[i].frames.take(j)) + o.open_debt(),
            crate::api_spec::mem_ask::sized() ==> old(bud).asked() + old(self).open_ask() <= base + o.open_ask() + frames_ask(cx.packets[i].frames, j),
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            Connection::mark_ok(o, *final(self), *final(retired), b0 - final(bud).n(), final(bud).asked() as int, base, cx.packets[i].frames, j + 1, k, dcid@),
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frame_load(f@),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            r is Ok && final(self).phase_spec() is Open ==> paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, seq![f@]),
            r is Ok && final(self).phase_spec() is Open ==> streams_took(old(self).streams, final(self).streams, seq![f@]),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_marked_g(*old(self), frame_crypto(f@)),
            !(final(self).phase_spec() is Closed),
            r matches Err(c) ==> c <= VARINT_MAX,
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_frame(f@) + old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            // H34F-R14: the events appended weigh at most the frame's load.
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
            // QC6CUT6-R7, RFC 9000 §9.4: a PATH_RESPONSE that validates a path resets that path's slot on `rs`.
            f@ is PathResponse ==> forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api::recovery::rec_step_validated(old(self).rs_view()->0, final(self).rs_view()->0, path_slot(q))
                    && crate::api_spec::ld_heard::did_one(old(self).ld_run(), final(self).ld_run(), crate::api_spec::ld_run::LdAct::Reset { q: path_slot(q) }),
            // §8.2.2, §19.17: a PATH_CHALLENGE's response is owed on the path it came on, with its data, once.
            f@ matches SpecFrame::PathChallenge(y) ==> challenge_taken(old(self).paths.path(path), final(self).paths.path(path), y)
                && kept(old(self).paths, final(self).paths, path),
            // §8.2.2, §8.2.3: a PATH_RESPONSE validates the path whose challenge it answers, whatever path it came on.
            f@ matches SpecFrame::PathResponse(y) ==> response_taken(old(self).paths, final(self).paths, y),
            // Row mm-rec-paths: ... and what it did to the paths and recovery together (api_spec/ld_resp.rs).
            f@ matches SpecFrame::PathResponse(y) ==> crate::api_spec::ld_resp::resp_step(old(self).ld_run(), final(self).ld_run(), old(self).paths, final(self).paths, y),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frame's recovery event.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *final(self), e, cx, i, j, r is Ok),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            r matches Err(c) ==> frame_refused(old(self).out_log(), k, f@, c),
            // T4: the verdict, and what moved (frame_stop.rs).
            Connection::frame_judged(*old(self), *final(self), k, dcid@, f@, r),
            // C7, both ways: the frame is refused iff its kind's RFC rule says so, with that rule's code.
            r matches Err(c) ==> super::rx_frames::allowed_conn_frame_err(old(self).rx_limits(k), dcid@, f@, c),
            (exists|c: u64| #[trigger] super::rx_frames::allowed_conn_frame_err(old(self).rx_limits(k), dcid@, f@, c)) ==> r is Err,
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
    {
        let ghost (s0, was, n0, a0) = (*self, *retired, bud.n() as int, bud.asked() as int);
        let r = self.on_frame_b(k, path, dcid, f, now, at, rand, Tracked(bud), Ghost(cx), Ghost(i), Ghost(j));
        if matches!(f, Frame::NewConnectionId { .. }) {
            *retired = true;
        }
        proof {
            Connection::lemma_mark_step(o, s0, *self, was, *retired, b0 - n0 - 1, b0 - bud.n(), a0, bud.asked() as int, base, cx.packets[i].frames, j, k, dcid@, r);
        }
        r
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_frame_b(
        &mut self,
        k: PacketKind,
        path: PathId,
        dcid: &[u8],
        f: &Frame,
        now: u64,
        at: PathId,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        Ghost(j): Ghost<int>,
    ) -> (r: Result<(), u64>)
        requires
            cx.rand == rand@,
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
            cx.at == at,
            old(self).paths.has(at),
            frame_wf(f@),
            frame_permitted(spec_frame_type(f@), k),
            !(f@ is HandshakeDone),
            dcid@.len() <= MAX_CID_LEN,
            k is OneRtt ==> old(self).complete,
            old(self).live(k),
            old(bud).n() >= c_frame(f@) + old(self).open_debt() + c_open(),
        ensures
            // RFC 9000 §9.3.2: a frame moves the connection only to a usable path.
            crate::path::stays_home(old(self).paths, final(self).paths),
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frame_load(f@),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            r is Ok && final(self).phase_spec() is Open ==> paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, seq![f@]),
            r is Ok && final(self).phase_spec() is Open ==> streams_took(old(self).streams, final(self).streams, seq![f@]),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_marked_g(*old(self), frame_crypto(f@)),
            // The mark of a pending stranding (`settle_stranding`): only a frame that has us retire sets it.
            final(self).pend@.stranding && !old(self).pend@.stranding ==> crate::conn::frame_stop::retires(f@) && r is Ok,
            !(f@ is NewConnectionId) ==> final(self).pend@.stranding == old(self).pend@.stranding,
            old(self).strand_ready() ==> final(self).strand_ready(),
            !(final(self).phase_spec() is Closed),
            f@ is NewConnectionId ==> old(bud).n() + final(self).open_debt() + crate::cid::c_pc_walk() <= final(bud).n() + c_frame(f@) + old(self).open_debt(),
            // Marked, the frame leaves what the packet's end uses of its budgets.
            f@ is NewConnectionId && final(self).pend@.stranding ==> {
                &&& crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() + 2 * crate::ask::m_cid() + 640
                    <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frame_load(f@)
                &&& old(bud).n() + final(self).open_debt() + c_owed() + crate::cid::c_pc_walk() <= final(bud).n() + c_frame(f@) + old(self).open_debt()
            },
            r matches Err(c) ==> c <= VARINT_MAX,
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_frame(f@) + old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            // H34F-R14: the events appended weigh at most the frame's load.
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
            // QC6CUT6-R7, RFC 9000 §9.4: a PATH_RESPONSE that validates a path resets that path's slot on `rs`.
            f@ is PathResponse ==> forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api::recovery::rec_step_validated(old(self).rs_view()->0, final(self).rs_view()->0, path_slot(q))
                    && crate::api_spec::ld_heard::did_one(old(self).ld_run(), final(self).ld_run(), crate::api_spec::ld_run::LdAct::Reset { q: path_slot(q) }),
            // §8.2.2, §19.17: a PATH_CHALLENGE's response is owed on the path it came on, with its data, once.
            f@ matches SpecFrame::PathChallenge(y) ==> challenge_taken(old(self).paths.path(path), final(self).paths.path(path), y)
                && kept(old(self).paths, final(self).paths, path),
            // §8.2.2, §8.2.3: a PATH_RESPONSE validates the path whose challenge it answers, whatever path it came on.
            f@ matches SpecFrame::PathResponse(y) ==> response_taken(old(self).paths, final(self).paths, y),
            // Row mm-rec-paths: ... and what it did to the paths and recovery together (api_spec/ld_resp.rs).
            f@ matches SpecFrame::PathResponse(y) ==> crate::api_spec::ld_resp::resp_step(old(self).ld_run(), final(self).ld_run(), old(self).paths, final(self).paths, y),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frame's recovery event.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *final(self), e, cx, i, j, r is Ok),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            r matches Err(c) ==> frame_refused(old(self).out_log(), k, f@, c),
            // T4: the verdict, and what moved (frame_stop.rs).
            Connection::frame_judged(*old(self), *final(self), k, dcid@, f@, r),
            // C7, both ways: the frame is refused iff its kind's RFC rule says so, with that rule's code.
            r matches Err(c) ==> super::rx_frames::allowed_conn_frame_err(old(self).rx_limits(k), dcid@, f@, c),
            (exists|c: u64| #[trigger] super::rx_frames::allowed_conn_frame_err(old(self).rx_limits(k), dcid@, f@, c)) ==> r is Err,
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
    {
        proof { reveal(Connection::strand_ready); }
        proof { lemma_frame_ask(f@); }
        // Each arm's verdict comes from its lemma (`lemma_verdict_*`); `allowed_conn_frame_err` stays closed here (rlimit).
        let ghost mut evs: Seq<RxRecEv> = Seq::empty();
        let ghost lim = self.rx_limits(k);
        proof {
            self.lemma_n_live();
            Connection::lemma_dgram_frame_refl(*self);
        }
        let r = match f {
            Frame::Padding | Frame::Ping | Frame::ConnectionClose { .. } => {
                self.on_frame_still_b(k, path, f, now, rand, Ghost(cx), Ghost(i), Ghost(j));
                proof {
                    Connection::lemma_judged_still(*old(self), *self, f@, Ok(()));
                    super::rx_frames::lemma_verdict_none(lim, dcid@, f@);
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
                let r = self.on_frame_rec_b(k, path, f, now, at, rand, Tracked(bud), Ghost(cx), Ghost(i), Ghost(j));
                proof { evs = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *self, e, cx, i, j, r is Ok); }
                proof { super::rx_frames::lemma_verdict_rec(lim, dcid@, f@, r); }
                r
            },
            Frame::Crypto { .. }
            | Frame::ResetStream { .. }
            | Frame::StopSending { .. }
            | Frame::Stream { .. }
            | Frame::MaxData(_)
            | Frame::MaxStreamData { .. }
            | Frame::MaxStreams { .. }
            | Frame::DataBlocked(_)
            | Frame::StreamDataBlocked { .. }
            | Frame::StreamsBlocked { .. }
            | Frame::NewConnectionId { .. }
            | Frame::RetireConnectionId(_) => {
                let r = self.on_frame_app_b(k, path, dcid, f, now, rand, Tracked(bud), Ghost(cx), Ghost(i), Ghost(j));
                proof {
                    evs = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *self, e, cx, i, j, r is Ok);
                }
                r
            },
            Frame::PathChallenge(d) => {
                self.on_path_challenge(path, *d);
                let r: Result<(), u64> = Ok(());
                proof {
                    evs = seq![RxRecEv::Challenge(i as nat, j as nat)];
                    Connection::lemma_n9_kept_from(*old(self), *self, rand@);
                    Connection::lemma_arm_challenge(*old(self), *self, cx, i, j, *d);
                }
                proof { super::rx_frames::lemma_verdict_none(lim, dcid@, f@); }
                r
            },
        };
        proof {
            assert(super::rx_frames::verdict_ok(lim, dcid@, f@, r));
            // Only ACK and the stream-layer frames touch the streams or the events; every other arm cuts at most.
            if f@ is PathChallenge {
                Connection::lemma_arm_took(*old(self), *self, path, f@, packets_frames(cx.packets));
            }
            assert(Connection::rx_frame_work(*old(self), *self, evs, cx, i, j, r is Ok));
        }
        r
    }

    /// `on_frame_b`'s CRYPTO, stream-layer and connection ID frames (split from it for the rlimit).
    #[verifier::spinoff_prover]
    fn on_frame_app_b(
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
            cx.rand == rand@,
            old(self).crypto_room(frame_crypto(f@)),
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).paths.has(path),
            is_stream_layer_frame(f@) || f@ is NewConnectionId || f@ is RetireConnectionId || f@ is Crypto,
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
            crate::path::stays_home(old(self).paths, final(self).paths),
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frame_load(f@),
            // RFC 9000 §8.2.2, §8.2.3, §2.2 (conn/rx_paths.rs, streams/took.rs): the PATH and STREAM frames taken.
            r is Ok && final(self).phase_spec() is Open ==> paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, seq![f@]),
            r is Ok && final(self).phase_spec() is Open ==> streams_took(old(self).streams, final(self).streams, seq![f@]),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_marked_g(*old(self), frame_crypto(f@)),
            // The mark of a pending stranding (`settle_stranding`): only a frame that has us retire sets it.
            final(self).pend@.stranding && !old(self).pend@.stranding ==> crate::conn::frame_stop::retires(f@) && r is Ok,
            !(f@ is NewConnectionId) ==> final(self).pend@.stranding == old(self).pend@.stranding,
            old(self).strand_ready() ==> final(self).strand_ready(),
            !(final(self).phase_spec() is Closed),
            f@ is NewConnectionId ==> old(bud).n() + final(self).open_debt() + crate::cid::c_pc_walk() <= final(bud).n() + c_frame(f@) + old(self).open_debt(),
            // Marked, the frame leaves what the packet's end uses of its budgets.
            f@ is NewConnectionId && final(self).pend@.stranding ==> {
                &&& crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() + 2 * crate::ask::m_cid() + 640
                    <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frame_load(f@)
                &&& old(bud).n() + final(self).open_debt() + c_owed() + crate::cid::c_pc_walk() <= final(bud).n() + c_frame(f@) + old(self).open_debt()
            },
            r matches Err(c) ==> c <= VARINT_MAX,
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_frame(f@) + old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            // H34F-R14: the events appended weigh at most the frame's load.
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
            // QC6CUT6-R7, RFC 9000 §9.4: a PATH_RESPONSE that validates a path resets that path's slot on `rs`.
            f@ is PathResponse ==> forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api::recovery::rec_step_validated(old(self).rs_view()->0, final(self).rs_view()->0, path_slot(q))
                    && crate::api_spec::ld_heard::did_one(old(self).ld_run(), final(self).ld_run(), crate::api_spec::ld_run::LdAct::Reset { q: path_slot(q) }),
            // §8.2.2, §19.17: a PATH_CHALLENGE's response is owed on the path it came on, with its data, once.
            f@ matches SpecFrame::PathChallenge(y) ==> challenge_taken(old(self).paths.path(path), final(self).paths.path(path), y)
                && kept(old(self).paths, final(self).paths, path),
            // §8.2.2, §8.2.3: a PATH_RESPONSE validates the path whose challenge it answers, whatever path it came on.
            f@ matches SpecFrame::PathResponse(y) ==> response_taken(old(self).paths, final(self).paths, y),
            // Row mm-rec-paths: ... and what it did to the paths and recovery together (api_spec/ld_resp.rs).
            f@ matches SpecFrame::PathResponse(y) ==> crate::api_spec::ld_resp::resp_step(old(self).ld_run(), final(self).ld_run(), old(self).paths, final(self).paths, y),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frame's recovery event.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *final(self), e, cx, i, j, r is Ok),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            // C8: the RFC's reason for the close (docs/design/rfcq-verus.md).
            r matches Err(c) ==> frame_refused(old(self).out_log(), k, f@, c),
            // T4: the verdict, and what moved (frame_stop.rs).
            Connection::frame_judged(*old(self), *final(self), k, dcid@, f@, r),
            // C7, both ways: the frame is refused iff its kind's RFC rule says so, with that rule's code.
            r matches Err(c) ==> super::rx_frames::allowed_conn_frame_err(old(self).rx_limits(k), dcid@, f@, c),
            (exists|c: u64| #[trigger] super::rx_frames::allowed_conn_frame_err(old(self).rx_limits(k), dcid@, f@, c)) ==> r is Err,
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
    {
        proof { reveal(Connection::strand_ready); }
        proof { lemma_frame_ask(f@); }
        let ghost lim = self.rx_limits(k);
        proof {
            if is_stream_layer_frame(f@) {
                if let SpecFrame::Stream { offset, fin, .. } = f@ {
                    lemma_stream_type_bits(if offset > 0 { 4 } else { 0 }, if fin { 1 } else { 0 });
                }
                assert(k is OneRtt);
            }
            self.lemma_n_live();
        }
        let r = match f {
            Frame::Crypto { offset, data } => {
                proof { Connection::lemma_room_level(*self, k, data@.len()); }
                let r = self.on_crypto_frame_b(k, *offset, data.as_slice(), now, Tracked(bud));
                proof { Connection::lemma_n9_kept_from(*old(self), *self, rand@); }
                proof { assert(old(self).paths.wf() && self.paths.wf()) by { reveal(parts::wf_parts); } }
                proof { Connection::lemma_frame_crypto(*old(self), *self, cx, i, j, r is Ok, *offset, data@); }
                proof { super::rx_frames::lemma_verdict_crypto(lim, dcid@, f@, r); }
                r
            },
            Frame::NewConnectionId { .. } | Frame::RetireConnectionId(_) => {
                let r = self.on_cid_frame(dcid, f, rand, Tracked(bud));
                proof { assert(old(self).paths.wf() && self.paths.wf()) by { reveal(parts::wf_parts); } }
                proof {
                    assert(cx.packets[i].kind is OneRtt);
                    assert(has_short(cx.packets));
                    Connection::lemma_frame_cid(*old(self), *self, cx, i, j, r is Ok, frame_crypto(f@));
                }
                proof { super::rx_frames::lemma_verdict_cid(lim, old(self).rx_limits(PacketKind::OneRtt), dcid@, f@, r); }
                r
            },
            _ => {
                // The stream family reaches only 1-RTT, so `wf`'s `complete` clause gives `streams`.
                proof { assert(self.streams is Some) by { reveal(parts::wf_streams); reveal(parts::wf_parts); } }
                let r = self.on_stream_frame_b(f, now, Tracked(bud));
                proof { Connection::lemma_n9_kept_from(*old(self), *self, rand@); }
                proof { assert(old(self).paths.wf() && self.paths.wf()) by { reveal(parts::wf_parts); } }
                proof { Connection::lemma_frame_quiet(*old(self), *self, cx, i, j, r is Ok, 0); }
                proof { super::rx_frames::lemma_verdict_stream(lim, dcid@, f@, r); }
                r
            },
        };
        proof {
            assert(super::rx_frames::verdict_ok(lim, dcid@, f@, r));
            Connection::lemma_arm_took(*old(self), *self, path, f@, packets_frames(cx.packets));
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
        ensures
            crate::path::stays_home(old(self).paths, final(self).paths),
            final(self).phase_spec() is Open ==> paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, seq![f@]),
            final(self).phase_spec() is Open ==> streams_took(old(self).streams, final(self).streams, seq![f@]),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept_g(*old(self), frame_crypto(f@)),
            final(self).open_ask() <= old(self).open_ask(),
            final(self).open_debt() <= old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            Connection::rx_frame_work(*old(self), *final(self), Seq::<RxRecEv>::empty(), cx, i, j, true),
            f@ is ConnectionClose ==> final(self).phase_spec() is Draining,
            final(self).close_carried(Ok::<(), u64>(())),
            Connection::n9_from(*old(self), *final(self), rand@),
            f@ is ConnectionClose ==> !(final(self).phase_spec() is Open) && final(self).close_spec() is None,
            !(f@ is ConnectionClose) ==> *final(self) == *old(self),
            final(self).peer_cids == old(self).peer_cids,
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
            proof {
                self.lemma_pto_spec_pos();
            }
            self.lc.enter_draining(now, pto);
            let ghost cs = *self;
            self.bury_streams();
            proof {
                Connection::lemma_streams_conn(cs, *self);
                reveal(Connection::dgram_frame);
            }
        }
        proof {
            Connection::lemma_still_struct(*old(self), *self, path);
            Connection::lemma_frame_still(*old(self), *self, cx, i, j, true);
            Connection::lemma_arm_took(*old(self), *self, path, f@, packets_frames(cx.packets));
        }
    }

    /// `on_frame_b`'s recovery frames, ACK and PATH_RESPONSE (split from it for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn on_frame_rec_b(
        &mut self,
        k: PacketKind,
        path: PathId,
        f: &Frame,
        now: u64,
        at: PathId,
        rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>,
        Ghost(cx): Ghost<RxCx>,
        Ghost(i): Ghost<int>,
        Ghost(j): Ghost<int>,
    ) -> (r: Result<(), u64>)
        requires
            cx.rand == rand@,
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
            cx.at == at,
            old(self).paths.has(at),
            f@ is Ack || f@ is PathResponse,
            frame_wf(f@),
            frame_permitted(spec_frame_type(f@), k),
            !(f@ is HandshakeDone),
            k is OneRtt ==> old(self).complete,
            old(self).live(k),
            old(bud).n() >= c_frame(f@) + old(self).open_debt() + c_open(),
        ensures
            final(self).peer_cids == old(self).peer_cids,
            !(final(self).phase_spec() is Closed),
            crate::path::stays_home(old(self).paths, final(self).paths),
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + crate::api_spec::mem_ask::m_c_load() * crate::crypto_count::frame_load(f@),
            r is Ok && final(self).phase_spec() is Open ==> paths_took(old(self).paths, final(self).paths, old(self).hs_path, path, seq![f@]),
            r is Ok && final(self).phase_spec() is Open ==> streams_took(old(self).streams, final(self).streams, seq![f@]),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept_g(*old(self), frame_crypto(f@)),
            r matches Err(c) ==> c <= VARINT_MAX,
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_frame(f@) + old(self).open_debt(),
            Connection::rw_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self), packets_frames(cx.packets)),
            // H34F-R14: the events appended weigh at most the frame's load.
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
            // QC6CUT6-R7, RFC 9000 §9.4: a PATH_RESPONSE that validates a path resets that path's slot on `rs`.
            f@ is PathResponse ==> forall|q: PathId| #[trigger] Connection::newly_validated(*old(self), *final(self), q)
                ==> crate::api::recovery::rec_step_validated(old(self).rs_view()->0, final(self).rs_view()->0, path_slot(q))
                    && crate::api_spec::ld_heard::did_one(old(self).ld_run(), final(self).ld_run(), crate::api_spec::ld_run::LdAct::Reset { q: path_slot(q) }),
            // §8.2.2, §8.2.3: a PATH_RESPONSE validates the path whose challenge it answers, whatever path it came on.
            f@ matches SpecFrame::PathResponse(y) ==> response_taken(old(self).paths, final(self).paths, y),
            // Row mm-rec-paths: ... and what it did to the paths and recovery together (api_spec/ld_resp.rs).
            f@ matches SpecFrame::PathResponse(y) ==> crate::api_spec::ld_resp::resp_step(old(self).ld_run(), final(self).ld_run(), old(self).paths, final(self).paths, y),
            // G2: the datagram's frame, and the clock.
            Connection::dgram_frame(*old(self), *final(self)),
            final(self).now == old(self).now,
            // QC6-LIFT (CONN-ACK): the frame's recovery event.
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(*old(self), *final(self), e, cx, i, j, r is Ok),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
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
            Connection::n9_from(*old(self), *final(self), rand@),
    {
        proof { lemma_frame_ask(f@); }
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
                let r = self.on_ack_frame_rs(k, a, now, at, Tracked(bud));
                proof {
                    reveal(Connection::dgram_frame);
                    Connection::lemma_base_struct(*old(self), *self, path);
                    if r is Ok {
                        old(self).lemma_space_kept(k);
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
                    assert(self.peer_cids.wf()) by { reveal(parts::wf_parts); }
                    assert(old(self).paths.wf() && self.paths.wf()) by { reveal(parts::wf_parts); }
                    Connection::lemma_judged_still(*old(self), *self, f@, Ok(()));
                    Connection::lemma_fixed_frame(*old(self), *self);
                    Connection::lemma_base_frames(*old(self), *self, path, 0);
                    if exists|q: PathId| #[trigger] Connection::newly_validated(*old(self), *self, q) {
                        let q = choose|q: PathId| #[trigger] Connection::newly_validated(*old(self), *self, q);
                        Connection::lemma_frame_validated(*old(self), *self, q, cx, i, j, true, *d);
                        evs = seq![RxRecEv::Validated(q, i as nat, j as nat)];
                    } else {
                        Connection::lemma_no_validated(*old(self), *self);
                        Connection::lemma_frame_answer(*old(self), *self, cx, i, j, true, *d);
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
