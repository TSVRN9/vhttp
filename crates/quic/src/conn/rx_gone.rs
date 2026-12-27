//! RFC 9001 §4.9.1: the Initial space goes with the first Handshake packet processed, also when that packet ends the connection. Its
//! frames are refused, or close the connection, before it is recorded (rx.rs, `packet_recorded_b`), so the space goes here, before a
//! close is built: the close is then not sent under Initial keys (docs/rca/2026-12-25-close-under-initial.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::frame::SpecFrame;

verus! {

broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::api_spec::path_heard::lemma_tr_refl};

impl Connection {
    /// `drop_initial_b` from `o`, a connection no longer open: the Initial space goes if the packet that ended it was of the Handshake
    /// space (`hs`), and nothing else moves.
    #[verifier::opaque]
    pub(super) open(super) spec fn initial_gone(o: Connection, c: Connection, hs: bool) -> bool {
        &&& Connection::moved_discard(o, c)
        &&& c.live(PacketKind::Initial) == (o.live(PacketKind::Initial) && !hs)
        &&& c.live_h == o.live_h
        &&& !hs || !o.live(PacketKind::Initial) ==> c == o
        &&& forall|j: PacketKind| #[trigger] c.recv(j).received_pns() == o.recv(j).received_pns()
        &&& c.frames_same(o)
        &&& hs && o.live(PacketKind::Initial) ==> {
            &&& crate::api::recovery::rec_step_discard(o.rs_view()->0, c.rs_view()->0, PacketKind::Initial, o.rs.store(PacketKind::Initial).ents().len())
            &&& crate::api_spec::ld_heard::did_one(o.ld_run(), c.ld_run(), crate::api_spec::ld_run::LdAct::Discard { k: PacketKind::Initial })
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
    //# Thus, a client MUST discard Initial keys when it first sends a
    //# Handshake packet and a server MUST discard Initial keys when it first
    //# successfully processes a Handshake packet.  Endpoints MUST NOT send
    //# Initial packets after this point.
    #[verifier::spinoff_prover]
    pub(super) fn drop_initial_b(&mut self, hs: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            !(old(self).phase_spec() is Open),
            hs ==> old(bud).n() >= c_disc(),
        ensures
            final(bud).asked() <= old(bud).asked() + if hs { crate::conn::m_pns() } else { 0 },
            final(self).wf(),
            final(self).settled(),
            Connection::initial_gone(*old(self), *final(self), hs),
            old(bud).n() - final(bud).n() <= if hs { c_disc() } else { 0 },
            final(self).lc == old(self).lc,
            final(self).paths == old(self).paths,
            final(self).now == old(self).now,
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept_g(*old(self), 0),
            Connection::rs_left(*old(self), *final(self)),
            Connection::dgram_frame(*old(self), *final(self)),
            Connection::n9_kept(*old(self), *final(self)),
            Connection::streams_left(*old(self), *final(self)),
            Connection::rx_ended(*old(self), *final(self)),
    {
        let ghost o = *self;
        proof {
            self.lemma_grew_same(*self);
            Connection::lemma_dgram_frame_refl(*self);
            Connection::lemma_crypto_kept_g_refl(*self, 0);
            Connection::lemma_retired_same(*self, *self);
            Connection::lemma_ended_same(*self, *self);
            crate::api_spec::ld_run::lemma_quiet_refl(self.rs.ld());
            assert(Connection::initial_gone(o, o, false)) by {
                reveal(Connection::initial_gone);
                reveal(Connection::moved_discard);
            }
        }
        if hs {
            self.discard_b(PacketKind::Initial, Tracked(bud));
            proof {
                reveal(Connection::moved_discard);
                reveal(Connection::dgram_frame);
                reveal(Connection::initial_gone);
                assert(self.live_h == o.live_h);
                assert(self.frames_same(o));
                Connection::lemma_retired_same(o, *self);
                // The discard ends the backoff (RFC 9002 §6.2.2), so the PTO does not grow.
                o.lemma_pto_spec_grows(*self);
                assert(forall|q: PathId| #[trigger] self.is_home(q) == o.is_home(q));
            }
        }
    }

    /// The Initial space's end as one event at the end of Handshake packet `i`, which ended the connection.
    #[verifier::spinoff_prover]
    proof fn lemma_gone_one(x: Connection, d: Connection, cx: RxCx, i: int)
        requires
            0 <= i < cx.packets.len(),
            cx.packets[i].kind is Handshake,
            !(x.phase_spec() is Open),
            x.live(PacketKind::Initial),
            Connection::initial_gone(x, d, true),
        ensures
            Connection::rx_work(x, d, seq![RxRecEv::DiscardInitial(i as nat)], cx, None),
    {
        reveal(Connection::initial_gone);
        reveal(Connection::moved_discard);
        reveal(Connection::rx_work);
        let g = RxRecEv::DiscardInitial(i as nat);
        let es = seq![g];
        assert(es[0] == g);
        assert(es.contains(g));
        Connection::lemma_came_same(x, d, cx.packets);
        assert(rx_rec_ev_ok(x.rec_st(), d.rec_st(), g, cx.path, cx.packets, cx.now, cx.tp));
        lemma_sound_one(x.rec_st(), d.rec_st(), g, cx);
        crate::api_spec::path_heard::lemma_tr_refl(x.paths);
        crate::api_spec::path_heard::lemma_heard_same(x.paths, d.paths, es, x.hs_path, cx, false, None);
        let req = d.rx_rec_req(x, cx.path);
        assert(req.shut && req.discarded);
        assert forall|k: PacketKind, pn: u64| !#[trigger] (req.recorded)((k, pn)) by {
            assert(d.recv(k).received_pns() == x.recv(k).received_pns());
        }
        assert(rx_evs_in_order(cx.packets, es));
        assert(rx_rec_complete(es, cx.path, cx.packets, req));
    }

    /// The packet's work, with the Initial space's end after its frames.
    #[verifier::spinoff_prover]
    proof fn lemma_gone_work(o: Connection, b: Connection, m: Connection, x: Connection, d: Connection, e0: Seq<RxRecEv>, e1: Seq<RxRecEv>, cx: RxCx, i: int, hs: bool)
        requires
            0 <= i < cx.packets.len(),
            hs == (cx.packets[i].kind is Handshake),
            !(x.phase_spec() is Open),
            x.paths.has(cx.path),
            x.amp_grew(o),
            x.hs_path == o.hs_path,
            Connection::rx_add_work(o, b, e0, cx),
            Connection::rx_frames_work(b, m, e1, cx, i, false),
            Connection::rx_one_work(o, x, e0 + e1, cx, i),
            Connection::initial_gone(x, d, hs),
        ensures
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, d, e, cx, i),
    {
        let e = e0 + e1;
        if !hs || !x.live(PacketKind::Initial) {
            assert(d == x) by { reveal(Connection::initial_gone); }
            assert(Connection::rx_one_work(o, d, e, cx, i));
        } else {
            let g = RxRecEv::DiscardInitial(i as nat);
            Connection::lemma_gone_one(x, d, cx, i);
            assert(rx_evs_before(cx.packets, e, seq![g])) by {
                reveal(Connection::rx_add_work);
                reveal(Connection::rx_frames_work);
                assert forall|a: int, c: int| 0 <= a < e.len() && 0 <= c < seq![g].len() implies pos_lt(rx_ev_pos(cx.packets, #[trigger] e[a]),
                    rx_ev_pos(cx.packets, #[trigger] seq![g][c])) by {
                    if a < e0.len() {
                        assert(e[a] == e0[a]);
                    } else {
                        assert(e[a] == e1[a - e0.len()]);
                    }
                }
            }
            assert(d.paths == x.paths) by {
                reveal(Connection::initial_gone);
                reveal(Connection::moved_discard);
            }
            reveal(Connection::rx_one_work);
            assert(Connection::ld_cut(o, d, cx, i)) by {
                assert(crate::api_spec::ld_heard::did_one(x.ld_run(), d.ld_run(), crate::api_spec::ld_run::LdAct::Discard { k: PacketKind::Initial })) by { reveal(Connection::initial_gone); }
                crate::api_spec::ld_frames::lemma_idle_one(x.ld_run(), d.ld_run(), crate::api_spec::ld_run::LdAct::Discard { k: PacketKind::Initial });
                crate::api_spec::ld_frames::lemma_idle_refl(o.ld_run());
                crate::api_spec::ld_frames::lemma_upto_idle(o.ld_run(), o.ld_run(), x.ld_run(), d.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames), cx.now, cx.tp);
            }
            Connection::lemma_work_cat(o, x, d, e, seq![g], cx);
            let w = e + seq![g];
            assert forall|a: int| 0 <= a < w.len() implies rx_ev_pos(cx.packets, #[trigger] w[a]).0 == i
                || (w[a] == RxRecEv::AddPath(cx.path) && !o.paths.has(cx.path)) by {
                if a < e.len() {
                    assert(w[a] == e[a]);
                }
            }
            assert(Connection::rx_one_work(o, d, w, cx, i));
        }
    }

    /// `on_gated_one_b`: what the packet that ended the connection (`x`) left of `o`, kept where the Initial space goes too (`d`).
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_gated_gone(o: Connection, b: Connection, m: Connection, x: Connection, d: Connection, path: PathId, g: nat, e0: Seq<RxRecEv>, e1: Seq<RxRecEv>,
        cx: RxCx, i: int, hs: bool, rand: Seq<u8>)
        requires
            x.wf(),
            d.wf(),
            cx.path == path,
            0 <= i < cx.packets.len(),
            hs == (cx.packets[i].kind is Handshake),
            !(x.phase_spec() is Open),
            x.paths.has(path),
            Connection::rx_add_work(o, b, e0, cx),
            Connection::rx_frames_work(b, m, e1, cx, i, false),
            Connection::rx_one_work(o, x, e0 + e1, cx, i),
            Connection::paths_within(o, x, path),
            Connection::dgram_frame(o, x),
            Connection::streams_rx(o, x, packets_frames(cx.packets)),
            Connection::n9_from(o, x, rand),
            x.amp_grew(o),
            x.crypto_kept_g(o, g),
            // `drop_initial_b`'s.
            Connection::initial_gone(x, d, hs),
            d.paths == x.paths,
            d.crypto_kept_g(x, 0),
            Connection::dgram_frame(x, d),
            Connection::n9_kept(x, d),
            Connection::streams_left(x, d),
            Connection::rx_ended(x, d),
        ensures
            Connection::paths_within(o, d, path),
            Connection::dgram_frame(o, d),
            Connection::streams_rx(o, d, packets_frames(cx.packets)),
            Connection::ev_load(o, d) == Connection::ev_load(o, x),
            Connection::n9_from(o, d, rand),
            d.amp_grew(o),
            d.crypto_kept_g(o, g),
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, d, e, cx, i),
            crate::api_spec::ld_from::ld_from(o.ld_run(), d.ld_run(), crate::api_spec::ld_from::took_if(cx.packets[i], true)),
            Connection::ld_cut(o, d, cx, i),
    {
        Connection::lemma_dgram_frame_keys(o, x);
        Connection::lemma_gone_work(o, b, m, x, d, e0, e1, cx, i, hs);
        let e = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, d, e, cx, i);
        Connection::lemma_one_from(o, d, e, cx, i);
        Connection::lemma_paths_within_ids(o, x, d, path);
        Connection::lemma_dgram_frame_trans(o, x, d);
        Connection::lemma_rx_cut(x, d);
        Connection::lemma_rx_trans(o, x, d, packets_frames(cx.packets));
        Connection::lemma_n9_trans(o, x, d, rand);
        d.lemma_grew_same(x);
        d.lemma_grew_trans(x, o);
        Connection::lemma_crypto_kept_g_trans(o, x, d, g, 0);
    }

    /// `x` is `m` closed for the error of `r` (`close_internal`), or `m` itself if `r` holds none.
    pub(super) open spec fn shut_for(m: Connection, x: Connection, r: Result<(), u64>) -> bool {
        &&& r is Ok ==> x == m
        &&& r matches Err(c) ==> {
            &&& x == (Connection { now: x.now, lc: x.lc, streams: x.streams, dead: x.dead, ..m })
            &&& x.rx_measure() <= m.rx_measure()
            &&& m.phase_spec() is Open ==> x.phase_spec() is Closing && x.close_spec() == Some((false, c, Seq::<u8>::empty()))
            &&& !(m.phase_spec() is Open) ==> x.phase_spec() == m.phase_spec() && x.close_spec() == m.close_spec() && x.closes() == m.closes()
            &&& x.crypto_same(m)
            &&& x.streams is None
            &&& Connection::rs_kept(m, x)
            &&& x.now == m.now
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
    //# Errors that result in the connection being unusable, such as an
    //# obvious violation of protocol semantics or corruption of state that
    //# affects an entire connection, MUST be signaled using a
    //# CONNECTION_CLOSE frame (Section 19.19).
    /// `on_gated_one_b`'s end when the packet ended the connection: closed for `r`'s error, then `end_gated_b` (split for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn shut_gated_b(&mut self, r: Result<(), u64>, hs: bool, Tracked(bud): Tracked<&mut Budget>, Ghost(o): Ghost<Connection>, Ghost(b): Ghost<Connection>,
        Ghost(p): Ghost<PlainPacket>, Ghost(path): Ghost<PathId>, Ghost(len): Ghost<usize>, Ghost(first): Ghost<Seq<u8>>, Ghost(e0): Ghost<Seq<RxRecEv>>, Ghost(e1): Ghost<Seq<RxRecEv>>,
        Ghost(cx): Ghost<RxCx>, Ghost(i): Ghost<int>)
        requires
            old(self).wf(),
            old(self).settled(),
            r is Err || !(old(self).phase_spec() is Open),
            r matches Err(c) ==> c <= VARINT_MAX,
            hs ==> old(bud).n() >= c_disc(),
            hs == (p@.kind is Handshake),
            0 <= i < cx.packets.len(),
            cx.packets[i] == p@,
            cx.path == path,
            old(self).paths.has(path),
            cx.now == o.now && cx.tp == o.peer_ack_tp_spec(),
            old(self).now == o.now,
            // `on_packet_b`'s, from `b`.
            Connection::rx_add_work(o, b, e0, cx),
            Connection::rx_frames_work(b, *old(self), e1, cx, i, false),
            Connection::packet_judged(b, *old(self), p@, r),
            old(self).close_carried(r),
            r matches Err(c) ==> packet_refused(o.out_log(), p@, c),
            b.frames_same(o),
            b.rxq() == o.rxq(),
            // From `o` (`lemma_gated_chain`).
            Connection::admits(o, p@),
            p@.dcid == first && o.gate_spec(path, len, &p),
            packet_taken(o.view_spec(), path, len, first, p@),
            old(self).records_only(o, true, p.kind, p.pn),
            old(self).live(PacketKind::Initial) == o.live(PacketKind::Initial),
            Connection::rx_one_work(o, *old(self), e0 + e1, cx, i),
            Connection::paths_within(o, *old(self), path),
            Connection::dgram_frame(o, *old(self)),
            Connection::streams_rx(o, *old(self), packets_frames(cx.packets)),
            Connection::n9_from(o, *old(self), cx.rand),
            Connection::rw_kept(o, *old(self)),
            old(self).amp_grew(o),
            old(self).crypto_kept_g(o, frames_crypto(p@.frames)),
        ensures
            final(bud).asked() <= old(bud).asked() + crate::conn::m_pns(),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).took_one(o, path, len, first, p@),
            final(self).wf(),
            final(self).settled(),
            !(final(self).phase_spec() is Open),
            final(self).out_log() == old(self).out_log(),
            final(self).amp_grew(o),
            final(self).crypto_kept_g(o, frames_crypto(p@.frames)),
            Connection::paths_within(o, *final(self), path),
            old(bud).n() - final(bud).n() <= if hs { c_disc() } else { 0 },
            Connection::rs_left(o, *final(self)),
            final(self).open_debt() <= old(self).open_debt(),
            Connection::streams_rx(o, *final(self), packets_frames(cx.packets)),
            Connection::ev_load(o, *final(self)) == Connection::ev_load(o, *old(self)),
            Connection::dgram_frame(o, *final(self)),
            final(self).now == old(self).now,
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, *final(self), e, cx, i),
            final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, _)) && packet_refused(o.out_log(), p@, c)),
            Connection::n9_from(o, *final(self), cx.rand),
            Connection::one_judged(o, *final(self), path, len, first, p@, None),
    {
        hide(Connection::amp_grew);
        let ghost m = *self;
        if let Err(c) = r {
            proof { bud.ask(0); }  // no reason phrase, so no byte
            self.close_internal(c);
        }
        self.end_gated_b(hs, Tracked(bud), Ghost(o), Ghost(b), Ghost(m), Ghost(r), Ghost(p), Ghost(path), Ghost(len), Ghost(first), Ghost(e0), Ghost(e1), Ghost(cx), Ghost(i));
    }

    /// `on_gated_one_b`'s end when the packet ended the connection: its frames gave `r` and left `m`, from `b`, now closed for `r`'s error;
    /// `o` before its path was admitted.
    #[verifier::spinoff_prover]
    pub(super) fn end_gated_b(&mut self, hs: bool, Tracked(bud): Tracked<&mut Budget>, Ghost(o): Ghost<Connection>, Ghost(b): Ghost<Connection>, Ghost(m): Ghost<Connection>,
        Ghost(r): Ghost<Result<(), u64>>, Ghost(p): Ghost<PlainPacket>, Ghost(path): Ghost<PathId>, Ghost(len): Ghost<usize>, Ghost(first): Ghost<Seq<u8>>, Ghost(e0): Ghost<Seq<RxRecEv>>, Ghost(e1): Ghost<Seq<RxRecEv>>,
        Ghost(cx): Ghost<RxCx>, Ghost(i): Ghost<int>)
        requires
            Connection::shut_rx(m, *old(self)),
            old(self).wf(),
            old(self).settled(),
            Connection::shut_for(m, *old(self), r),
            m.wf(),
            m.settled(),
            r is Err || !(m.phase_spec() is Open),
            r matches Err(c) ==> c <= VARINT_MAX,
            hs ==> old(bud).n() >= c_disc(),
            hs == (p@.kind is Handshake),
            0 <= i < cx.packets.len(),
            cx.packets[i] == p@,
            cx.path == path,
            m.paths.has(path),
            cx.now == o.now && cx.tp == o.peer_ack_tp_spec(),
            m.now == o.now,
            // `on_packet_b`'s, from `b`.
            Connection::rx_add_work(o, b, e0, cx),
            Connection::rx_frames_work(b, m, e1, cx, i, false),
            Connection::packet_judged(b, m, p@, r),
            m.close_carried(r),
            r matches Err(c) ==> packet_refused(o.out_log(), p@, c),
            b.frames_same(o),
            b.rxq() == o.rxq(),
            // From `o` (`lemma_gated_chain`).
            Connection::admits(o, p@),
            p@.dcid == first && o.gate_spec(path, len, &p),
            packet_taken(o.view_spec(), path, len, first, p@),
            m.records_only(o, true, p.kind, p.pn),
            m.live(PacketKind::Initial) == o.live(PacketKind::Initial),
            Connection::rx_one_work(o, m, e0 + e1, cx, i),
            Connection::paths_within(o, m, path),
            Connection::dgram_frame(o, m),
            Connection::streams_rx(o, m, packets_frames(cx.packets)),
            Connection::n9_from(o, m, cx.rand),
            Connection::rw_kept(o, m),
            m.amp_grew(o),
            m.crypto_kept_g(o, frames_crypto(p@.frames)),
        ensures
            final(bud).asked() <= old(bud).asked() + crate::conn::m_pns(),
            final(self).streams == old(self).streams,
            final(self).took_one(o, path, len, first, p@),
            final(self).wf(),
            final(self).settled(),
            !(final(self).phase_spec() is Open),
            final(self).out_log() == m.out_log(),
            final(self).amp_grew(o),
            final(self).crypto_kept_g(o, frames_crypto(p@.frames)),
            Connection::paths_within(o, *final(self), path),
            old(bud).n() - final(bud).n() <= if hs { c_disc() } else { 0 },
            Connection::rs_left(o, *final(self)),
            final(self).open_debt() <= m.open_debt(),
            Connection::streams_rx(o, *final(self), packets_frames(cx.packets)),
            Connection::ev_load(o, *final(self)) == Connection::ev_load(o, m),
            Connection::dgram_frame(o, *final(self)),
            final(self).now == m.now,
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, *final(self), e, cx, i),
            final(self).phase_spec() is Closing ==> (final(self).close_spec() matches Some((false, c, _)) && packet_refused(o.out_log(), p@, c)),
            Connection::n9_from(o, *final(self), cx.rand),
            Connection::one_judged(o, *final(self), path, len, first, p@, None),
    {
        hide(Connection::amp_grew);
        let ghost g = frames_crypto(p@.frames);
        proof {
            if r is Err {
                Connection::lemma_gated_shut(o, m, *self, path, g, e0 + e1, cx, i, cx.rand);
            }
        }
        let ghost x = *self;
        self.drop_initial_b(hs, Tracked(bud));
        proof {
            assert(self.streams == x.streams) by {
                reveal(Connection::initial_gone);
                reveal(Connection::moved_discard);
            }
            assert(self.tx_pns_same(o)) by {
                assert forall|k: PacketKind| #[trigger] self.sent(k).next_pn_spec() == o.sent(k).next_pn_spec() by {
                    assert(self.sent(k).next_pn_spec() == x.sent(k).next_pn_spec());
                    assert(x.sent(k).next_pn_spec() == m.sent(k).next_pn_spec());
                }
            }
            Connection::lemma_gated_gone(o, b, m, x, *self, path, g, e0, e1, cx, i, hs, cx.rand);
            let e = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, *self, e, cx, i);
            Connection::lemma_one_by(o, *self, e, cx, i);
            assert(Connection::cut_one(o, *self, p@, true)) by { Connection::lemma_dgram_frame_keys(o, *self); }
            if r is Err {
                Connection::lemma_gated_err(o, b, m, x, *self, path, len, first, cx, i, p, r);
            } else {
                Connection::lemma_gated_ended(o, b, m, *self, path, len, first, cx, i, p, r);
            }
        }
    }
}

} // verus!
