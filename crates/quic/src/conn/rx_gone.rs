//! RFC 9001 §4.9.1: the Initial space goes with the first Handshake packet processed, also when that packet ends the connection. Its
//! frames are refused, or close the connection, before it is recorded (rx.rs, `packet_recorded_b`), so the space goes here, before a
//! close is built: the close is then not sent under Initial keys (docs/rca/2026-12-25-close-under-initial.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::amp::AmpEv;
use crate::datagram::PathId;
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
            Connection::rs_base(*old(self), *final(self)),
            !(old(self).phase_spec() is Closing && hs) ==> Connection::rs_left(*old(self), *final(self)),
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
                // The discard moves no round trip, and `pto_spec` has no backoff.
                o.lemma_pto_spec_kept(*self);
                assert(forall|q: PathId| #[trigger] self.is_home(q) == o.is_home(q));
            }
        }
    }

    /// The Initial space's end as one event at the end of Handshake packet `i`, which ended the connection.
    proof fn lemma_gone_one(x: Connection, d: Connection, cx: RxCx, i: int)
        requires
            0 <= i < cx.packets.len(),
            cx.packets[i].kind is Handshake,
            !(x.phase_spec() is Open),
            x.live(PacketKind::Initial),
            Connection::initial_gone(x, d, true),
        ensures
            Connection::rx_work(x, d, seq![RxRecEv::DiscardInitial(i as nat)], cx),
    {
        reveal(Connection::initial_gone);
        reveal(Connection::moved_discard);
        reveal(Connection::rx_work);
        let g = RxRecEv::DiscardInitial(i as nat);
        let es = seq![g];
        assert(es[0] == g);
        assert(es.contains(g));
        Connection::lemma_came_same(x, d, cx.packets);
        assert(rx_rec_ev_ok(x.rec_st(), d.rec_st(), g, cx.path, cx.packets, cx.now, cx.tp, cx.at));
        lemma_sound_one(x.rec_st(), d.rec_st(), g, cx);
        crate::api_spec::path_heard::lemma_tr_refl(x.paths);
        crate::api_spec::path_heard::lemma_heard_same(x.paths, d.paths, es, x.hs_path, cx, false);
        let req = d.rx_rec_req(x, cx.path);
        assert(req.shut && req.discarded);
        assert forall|k: PacketKind, pn: u64| !#[trigger] (req.recorded)((k, pn)) by {
            assert(d.recv(k).received_pns() == x.recv(k).received_pns());
        }
        assert(rx_evs_in_order(cx.packets, es));
        assert(rx_rec_complete(es, cx.path, cx.packets, req));
    }

    /// The packet's work, with the Initial space's end after its frames.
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
    pub(super) fn shut_gated_b(&mut self, r: Result<(), u64>, may: bool, hs: bool, Tracked(bud): Tracked<&mut Budget>, Ghost(o): Ghost<Connection>, Ghost(b): Ghost<Connection>,
        Ghost(p): Ghost<PlainPacket>, Ghost(path): Ghost<PathId>, Ghost(len): Ghost<usize>, Ghost(first): Ghost<Seq<u8>>, Ghost(e0): Ghost<Seq<RxRecEv>>, Ghost(e1): Ghost<Seq<RxRecEv>>,
        Ghost(cx): Ghost<RxCx>, Ghost(i): Ghost<int>)
        requires
            // RFC 9001 §4.9.1: `o`'s Initial space went only with a Handshake packet recorded.
            !o.live(PacketKind::Initial) && !o.complete ==> o.recv(PacketKind::Handshake).received_pns() != Set::<u64>::empty(),
            o.phase_spec() is Open,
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
            Connection::shut_proved(o, *final(self)),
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
            self.close_internal_may(c, may);
        }
        let had = self.live_i;
        let ghost solo = *self;
        assert(solo.recv(PacketKind::Handshake).received_pns() == m.recv(PacketKind::Handshake).received_pns());
        proof {
            if had {
                reveal(parts::wf_parts);
                reveal(parts::wf_solo);
                assert(solo.wf_solo() && !solo.complete);
                solo.paths.lemma_wf();
                assert forall|q: PathId| #[trigger] solo.paths.has(q) implies q == solo.hs_path by {
                    let k = choose|k: int| 0 <= k < solo.paths.ids().len() && solo.paths.ids()[k] == q;
                    assert(solo.paths.ids()[k] == q);
                }
            }
        }
        self.end_gated_b(hs, Tracked(bud), Ghost(o), Ghost(b), Ghost(m), Ghost(r), Ghost(p), Ghost(path), Ghost(len), Ghost(first), Ghost(e0), Ghost(e1), Ghost(cx), Ghost(i));
        // RFC 9000 §8.1: the handshake's path is validated by the Handshake packet that ends the connection too, so the
        // amplification limit holds back no close for it. Where the Initial space was gone, an earlier one had done it.
        if hs && had && !matches!(self.lc.phase(), Phase::Closed) {
            let ghost d = *self;
            proof {
                assert forall|q: PathId| #[trigger] d.paths.has(q) implies q == solo.hs_path by {
                    assert(solo.paths.has(path));
                    assert(o.paths.has(q) || q == path);
                }
            }
            self.validate_closed_b();
            proof {
                assert(o.live(PacketKind::Initial)) by {
                    reveal(Connection::shut_for);
                }
                Connection::lemma_dgram_frame_keys(o, d);
                assert(self.pto_spec() == d.pto_spec()) by {
                    assert(self.rs_view() == d.rs_view() && self.peer_mad_spec() == d.peer_mad_spec());
                }
                assert(Connection::n9_from(o, *self, cx.rand)) by {
                    assert(Connection::n9_from(o, d, cx.rand));
                    assert(crate::conn::cid_log::chals_same(d.paths, self.paths));
                    assert(Connection::n9_from(d, *self, cx.rand)) by {
                        assert(crate::conn::cid_log::issued_from(d.issued_g@, self.issued_g@, crate::conn::cid_log::rand_cids(cx.rand)));
                    }
                    Connection::lemma_n9_trans(o, d, *self, cx.rand);
                }
                assert(Connection::streams_rx(o, *self, packets_frames(cx.packets))) by {
                    assert(Connection::streams_rx(o, d, packets_frames(cx.packets)));
                    assert(Connection::shut_on(d, *self));
                    assert(Connection::rx_ended(d, *self));
                }
                assert(Connection::rs_left(o, *self)) by {
                    assert(Connection::rs_left(o, d));
                    assert(self.rec_w() == d.rec_w());
                    assert(self.rs == d.rs);
                    assert forall|k: PacketKind| #[trigger] self.sent(k).next_pn_spec() == o.sent(k).next_pn_spec() by {
                        assert(d.sent(k).next_pn_spec() == o.sent(k).next_pn_spec());
                    }
                    assert(self.tx_pns_same(o));
                }
                Connection::lemma_gated_valid(o, d, *self, path, len, first, cx, i, p);
            }
        }
        // RFC 9001 §4.9.1: an Initial space gone before the packet went with a Handshake packet recorded.
        proof {
            if self.phase_spec() is Closing && !self.live(PacketKind::Initial) && !self.complete && !(self.paths.state_spec(self.hs_path) is Validated) {
                assert(!(hs && had));
                assert(!o.live(PacketKind::Initial));
                assert(!o.complete) by { reveal(Connection::dgram_frame); }
                let x = choose|x: u64| o.recv(PacketKind::Handshake).received_pns().contains(x);
                assert(o.recv(PacketKind::Handshake).received_pns().contains(x)) by {
                    if forall|y: u64| !o.recv(PacketKind::Handshake).received_pns().contains(y) {
                        assert(o.recv(PacketKind::Handshake).received_pns() =~= Set::<u64>::empty());
                    }
                }
                assert(m.recv(PacketKind::Handshake).received_pns().contains(x)) by { reveal(Connection::records_only); }
                assert(self.recv(PacketKind::Handshake).received_pns().contains(x));
            }
        }
    }

    /// `on_gated_one_b`'s end when the packet ended the connection: its frames gave `r` and left `m`, from `b`, now closed for `r`'s error;
    /// `o` before its path was admitted.
    #[verifier::spinoff_prover]
    pub(super) fn end_gated_b(&mut self, hs: bool, Tracked(bud): Tracked<&mut Budget>, Ghost(o): Ghost<Connection>, Ghost(b): Ghost<Connection>, Ghost(m): Ghost<Connection>,
        Ghost(r): Ghost<Result<(), u64>>, Ghost(p): Ghost<PlainPacket>, Ghost(path): Ghost<PathId>, Ghost(len): Ghost<usize>, Ghost(first): Ghost<Seq<u8>>, Ghost(e0): Ghost<Seq<RxRecEv>>, Ghost(e1): Ghost<Seq<RxRecEv>>,
        Ghost(cx): Ghost<RxCx>, Ghost(i): Ghost<int>)
        requires
            o.phase_spec() is Open,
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
            final(self).live(PacketKind::Initial) == (old(self).live(PacketKind::Initial) && !hs),
            final(bud).asked() <= old(bud).asked() + crate::conn::m_pns(),
            forall|j: PacketKind| #[trigger] final(self).recv(j).received_pns() == old(self).recv(j).received_pns(),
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
            assert(self.live(PacketKind::Initial) == (x.live(PacketKind::Initial) && !hs)) by {
                reveal(Connection::initial_gone);
            }
        }
        proof {
            assert forall|j: PacketKind| #[trigger] self.recv(j).received_pns() == x.recv(j).received_pns() by {
                reveal(Connection::initial_gone);
            }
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

    /// The path of the handshake validated on a connection that a Handshake packet just ended (RFC 9000 §8.1). One that is
    /// Closed sends nothing, so it has no limit left to lift.
    #[verifier::spinoff_prover]
    fn validate_closed_b(&mut self)
        requires
            old(self).wf(),
            old(self).settled(),
            !(old(self).phase_spec() is Open),
            // Its path is the only one: the handshake was not complete as the packet came.
            forall|q: PathId| #[trigger] old(self).paths.has(q) ==> q == old(self).hs_path,
        ensures
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).amp_grew(*old(self)),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).paths.has(old(self).hs_path),
            crate::api_spec::path_heard::claims_kept(old(self).paths, final(self).paths),
            final(self).paths.path(old(self).hs_path).mtu_ok,
            forall|q: PathId| #[trigger] final(self).paths.chals(q) == old(self).paths.chals(q),
            final(self).paths.state_spec(old(self).hs_path) is Validated,
            final(self).paths.amp_trace(old(self).hs_path) == old(self).paths.amp_trace(old(self).hs_path).push(AmpEv::Validated),
            forall|q: PathId| #[trigger] final(self).paths.has(q) == old(self).paths.has(q),
            forall|q: PathId| #[trigger] final(self).paths.ever(q) == old(self).paths.ever(q),
            forall|q: PathId| q != old(self).hs_path ==> #[trigger] final(self).paths.path(q) == old(self).paths.path(q),
            final(self).paths.path(old(self).hs_path).responses == old(self).paths.path(old(self).hs_path).responses,
            final(self).paths.path(old(self).hs_path).challenges_rcvd == old(self).paths.path(old(self).hs_path).challenges_rcvd,
    {
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        self.paths.set_validated(self.hs_path);
        proof {
            self.lemma_path_event(s0, s0.hs_path, AmpEv::Validated);
            assert(s0.paths.wf() && self.paths.wf()) by { reveal(parts::wf_parts); }
            crate::api_spec::path_heard::lemma_one_claims(s0.paths, self.paths, s0.hs_path, AmpEv::Validated);
        }
    }

    /// What `end_gated_b` says of `d`, it says once the handshake's path is validated (`f`).
    proof fn lemma_gated_valid(o: Connection, d: Connection, f: Connection, path: PathId, len: usize, first: Seq<u8>, cx: RxCx, i: int, p: PlainPacket)
        requires
            f == (Connection { paths: f.paths, ..d }),
            0 <= i < cx.packets.len(),
            cx.packets[i] == p@,
            cx.packets[i].kind is Handshake,
            cx.path == path,
            !(d.phase_spec() is Open),
            o.live(PacketKind::Initial),
            !d.live(PacketKind::Initial),
            d.hs_path == o.hs_path,
            o.gate_spec(path, len, &p),
            packet_taken(o.view_spec(), path, len, first, p@),
            d.paths.has(d.hs_path),
            f.paths.has(d.hs_path),
            f.paths.path(d.hs_path).mtu_ok,
            f.paths.ids() == d.paths.ids(),
            forall|q: PathId| #[trigger] f.paths.chals(q) == d.paths.chals(q),
            f.paths.active_spec() == d.paths.active_spec(),
            f.paths.amp_trace(d.hs_path) == d.paths.amp_trace(d.hs_path).push(AmpEv::Validated),
            forall|q: PathId| #[trigger] f.paths.has(q) == d.paths.has(q),
            forall|q: PathId| #[trigger] f.paths.ever(q) == d.paths.ever(q),
            forall|q: PathId| q != d.hs_path ==> #[trigger] f.paths.path(q) == d.paths.path(q),
            crate::api_spec::path_heard::claims_kept(d.paths, f.paths),
            f.amp_grew(d),
            d.amp_grew(o),
            d.took_one(o, path, len, first, p@),
            Connection::paths_within(o, d, path),
            Connection::dgram_frame(o, d),
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, d, e, cx, i),
            Connection::one_judged(o, d, path, len, first, p@, None),
        ensures
            f.amp_grew(o),
            f.took_one(o, path, len, first, p@),
            Connection::paths_within(o, f, path),
            Connection::dgram_frame(o, f),
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, f, e, cx, i),
            Connection::one_judged(o, f, path, len, first, p@, None),
    {
        reveal(Connection::rx_one_work);
        reveal(Connection::rx_work);
        reveal(Connection::took_one);
        let e = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_one_work(o, d, e, cx, i);
        f.lemma_grew_trans(d, o);
        assert(f.live(PacketKind::Initial) == d.live(PacketKind::Initial));
        assert(f.pto_spec() == d.pto_spec()) by {
            assert(f.rs_view() == d.rs_view() && f.peer_mad_spec() == d.peer_mad_spec());
        }
        assert(Connection::shut_on(d, f));
        assert(Connection::dgram_frame(d, f)) by {
            reveal(Connection::dgram_frame);
            assert forall|q: PathId| #[trigger] crate::api_spec::conn_paths::path_unprobed(f.paths, q)
                && !crate::api_spec::conn_paths::path_unprobed(d.paths, q) implies f.chal_used >= 2 by {
                if q != d.hs_path {
                    assert(f.paths.path(q) == d.paths.path(q));
                }
            }
        }
        Connection::lemma_dgram_frame_trans(o, d, f);
        Connection::lemma_dgram_frame_keys(o, d);
        let hs = d.hs_path;
        // The Initial space went with packet `i`.
        let j = choose|j: nat| #[trigger] e.contains(RxRecEv::DiscardInitial(j));
        assert(j == i) by {
            let y = choose|y: int| 0 <= y < e.len() && e[y] == RxRecEv::DiscardInitial(j);
            assert(rx_ev_pos(cx.packets, e[y]).0 == i);
        }
        assert(crate::api_spec::path_heard::handshake_done(e, i as nat));
        lemma_valid_heard(o.paths, d.paths, f.paths, e, hs, cx, i);
        assert(Connection::rx_one_work(o, f, e, cx, i)) by {
            assert(f.rec_st() == d.rec_st()) by {
                assert(f.paths.active_spec() == d.paths.active_spec());
            }
            let (q1, q2) = (d.rx_rec_req(o, cx.path), f.rx_rec_req(o, cx.path));
            assert(q2.recorded == q1.recorded);
            assert(q2.new_path == q1.new_path);
            assert(q2.discarded == q1.discarded && q2.shut == q1.shut);
            assert(rx_rec_complete(e, cx.path, cx.packets, q1));
            assert(q2.recorded =~= q1.recorded);
            assert forall|q: PathId| #[trigger] (q2.validated)(q) == (q1.validated)(q) by {
                if q != o.hs_path {
                    assert(f.paths.state_spec(q) == d.paths.state_spec(q)) by {
                        assert(f.paths.path(q) == d.paths.path(q));
                    }
                }
            }
            assert(q2.validated =~= q1.validated);
            assert(q2 == q1);
            assert(f.crypto_came(o, cx.packets)) by {
                assert(d.crypto_came(o, cx.packets));
                assert forall|k: PacketKind| came(o.crypto_frames(k), #[trigger] f.crypto_frames(k), k, cx.packets) by {
                    assert(f.crypto_frames(k) == d.crypto_frames(k));
                }
            }
            assert(rx_sound(o.rec_st(), f.rec_st(), e, cx));
            assert(Connection::rx_grew(o, f)) by {
                assert(Connection::rx_grew(o, d));
                assert forall|k: PacketKind, pn: u64| o.recv(k).received_pns().contains(pn) implies #[trigger] f.recv(k).received_pns().contains(pn) by {
                    assert(f.recv(k) == d.recv(k));
                    assert(d.recv(k).received_pns().contains(pn));
                }
            }
            assert(Connection::ld_cut(o, f, cx, i));
            assert(crate::api_spec::path_heard::paths_heard(o.paths, f.paths, e, o.hs_path, cx, false));
            assert(crate::api_spec::path_reset::resets_traced(o.paths, f.paths, e, cx.packets));
            assert(Connection::rx_work(o, f, e, cx));
        }
        Connection::lemma_one_by(o, f, e, cx, i);
        assert(Connection::one_judged(o, f, path, len, first, p@, None)) by {
            reveal(Connection::one_judged);
            reveal(crate::conn::frame_stop::packet_stops);
            super::bridge::lemma_bridge_phase_spec();
            super::bridge::lemma_bridge_close_spec();
            assert(f.view_spec().v_phase_spec() == d.view_spec().v_phase_spec());
            assert(f.view_spec().v_close_spec() == d.view_spec().v_close_spec());
        }
        // The packet was taken, so what validated the path is it.
        assert(d.took_one(o, path, len, first, p@));
        let t = choose|t: bool| #[trigger] Connection::packet_in(o, d, p@, t) && crate::api_spec::ld_from::ld_from(o.ld_run(), d.ld_run(), crate::api_spec::ld_from::took_if(p@, t)) && Connection::cut_one(o, d, p@, t) && crate::api_spec::path_by::paths_by(o.paths, d.paths, path, crate::api_spec::path_by::one_if(p@, t)) && crate::api_spec::path_by::path_held(o.paths, d.paths, path, t) && crate::api_spec::chals_by::chals_by(o.paths, d.paths, path, seq![p@], seq![t]) && (d.phase_spec() is Open ==> Connection::packet_took(o, d, path, p@, t)) && t == Connection::marks_one(o, d, path, len, first, p@);
        assert(t);
        assert(path == d.hs_path);
        let src = crate::api_spec::path_by::one_if(p@, true);
        assert(src.contains(p@));
        crate::api_spec::path_by::lemma_by_one(d.paths, f.paths, hs, AmpEv::Validated, path, src);
        crate::api_spec::path_by::lemma_by_cat(o.paths, d.paths, f.paths, path, src, src, src);
        assert(crate::api_spec::chals_by::chals_by(o.paths, f.paths, path, seq![p@], seq![true])) by {
            assert(crate::api_spec::chals_by::chals_by(o.paths, d.paths, path, seq![p@], seq![true]));
            reveal(crate::api_spec::chals_by::chals_by);
            assert forall|y: Seq<u8>| #[trigger] crate::api_spec::chals_by::chal_n(crate::api_spec::path_heard::tr(f.paths, path), y)
                <= crate::api_spec::chals_by::chal_n(crate::api_spec::path_heard::tr(o.paths, path), y) + crate::api_spec::chals_by::chal_took(seq![p@], seq![true], y) by {
                let (u, v) = (crate::api_spec::path_heard::tr(d.paths, path), crate::api_spec::path_heard::tr(f.paths, path));
                assert(v.drop_last() =~= u);
                assert(crate::api_spec::path_heard::chals(v) == crate::api_spec::path_heard::chals(u));
                assert(v.last() == AmpEv::Validated);
                assert(crate::api_spec::chals_by::chal_n(v, y) == crate::api_spec::chals_by::chal_n(v.drop_last(), y));
                assert(crate::api_spec::chals_by::chal_n(u, y) <= crate::api_spec::chals_by::chal_n(crate::api_spec::path_heard::tr(o.paths, path), y)
                    + crate::api_spec::chals_by::chal_took(seq![p@], seq![true], y));
            }
        }
        assert(Connection::packet_in(o, f, p@, true)) by {
            reveal(Connection::packet_in);
            reveal(Connection::records_only);
            assert forall|j: PacketKind| #[trigger] f.recv(j) == d.recv(j) by {}
        }
        assert(crate::api_spec::path_by::path_held(o.paths, f.paths, path, true));
        assert(Connection::cut_one(o, f, p@, true));
        assert(t == Connection::marks_one(o, f, path, len, first, p@));
        assert(f.took_one(o, path, len, first, p@));
    }
}

/// The paths' step of `lemma_gated_valid`.
proof fn lemma_valid_heard(a: crate::path::Paths, d: crate::path::Paths, f: crate::path::Paths, e: Seq<RxRecEv>, hs: PathId, cx: RxCx, i: int)
    requires
        0 <= i < cx.packets.len(),
        cx.packets[i].kind is Handshake,
        crate::api_spec::path_heard::handshake_done(e, i as nat),
        d.has(hs),
        f.has(hs),
        d.ever(hs),
        f.amp_trace(hs) == d.amp_trace(hs).push(AmpEv::Validated),
        forall|q: PathId| #[trigger] f.ever(q) == d.ever(q),
        forall|q: PathId| q != hs ==> #[trigger] f.path(q) == d.path(q),
        crate::api_spec::path_heard::claims_kept(d, f),
        crate::api_spec::path_heard::paths_heard(a, d, e, hs, cx, false),
        crate::api_spec::path_reset::resets_traced(a, d, e, cx.packets),
        crate::api_spec::path_by::paths_by(a, d, hs, iset![cx.packets[i]]),
    ensures
        crate::api_spec::path_heard::paths_heard(a, f, e, hs, cx, false),
        crate::api_spec::path_reset::resets_traced(a, f, e, cx.packets),
        crate::api_spec::path_by::paths_by(a, f, hs, iset![cx.packets[i]]),
{
    use crate::amp::recv_sum;
    use crate::api_spec::path_heard::{chals, path_ev_ok, paths_heard, tr, tr_grew};
    reveal(paths_heard);
    let (t, u) = (tr(d, hs), tr(f, hs));
    assert(u == t.push(AmpEv::Validated));
    assert(u.drop_last() =~= t);
    assert(chals(u) == chals(t));
    assert(recv_sum(u) == recv_sum(t));
    assert forall|q: PathId| q != hs implies #[trigger] tr(f, q) == tr(d, q) by {
        assert(f.ever(q) == d.ever(q));
    }
    assert forall|q: PathId| tr_grew(tr(d, q), #[trigger] tr(f, q)) by {
        if q == hs {
            assert forall|k: int| 0 <= k < t.len() implies #[trigger] u[k] == t[k] by {}
        }
    }
    assert forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(f, q)) by {
        assert(tr_grew(tr(a, q), tr(d, q)));
        assert(tr_grew(tr(d, q), tr(f, q)));
        assert forall|k: int| 0 <= k < tr(a, q).len() implies #[trigger] tr(f, q)[k] == tr(a, q)[k] by {
            assert(tr(d, q)[k] == tr(a, q)[k]);
        }
    }
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(f, q).len() implies path_ev_ok(#[trigger] tr(f, q)[n], q, e, hs, cx) by {
        assert(tr_grew(tr(d, q), tr(f, q)));
        if n < tr(d, q).len() {
            assert(tr(f, q)[n] == tr(d, q)[n]);
            assert(path_ev_ok(tr(d, q)[n], q, e, hs, cx));
        } else {
            assert(q == hs && tr(f, q)[n] == AmpEv::Validated);
        }
    }
    assert(chals(tr(f, cx.path)) == chals(tr(d, cx.path)));
    assert forall|q: PathId| #[trigger] a.ever(q) implies f.ever(q) by {}
    assert forall|q: PathId| recv_sum(#[trigger] tr(f, q)) <= recv_sum(tr(a, q)) + if q == cx.path && !a.ever(q) { cx.len } else { 0 } by {
        assert(recv_sum(tr(d, q)) <= recv_sum(tr(a, q)) + if q == cx.path && !a.ever(q) { cx.len } else { 0 });
        assert(recv_sum(tr(f, q)) == recv_sum(tr(d, q)));
    }
    assert forall|y: int| 0 <= y < e.len() implies ((#[trigger] e[y]) matches RxRecEv::Validated(q, i2, j2)
        ==> exists|x: [u8; 8]| crate::conn::rx_frame(cx.packets, i2, j2) == Some(SpecFrame::PathResponse(x@))
            && #[trigger] crate::api_spec::path_heard::answered_since(a, f, q, x)) by {
        if let RxRecEv::Validated(q, i2, j2) = e[y] {
            let x = choose|x: [u8; 8]| crate::conn::rx_frame(cx.packets, i2, j2) == Some(SpecFrame::PathResponse(x@))
                && #[trigger] crate::api_spec::path_heard::answered_since(a, d, q, x);
            let n = choose|n: int| tr(a, q).len() <= n < tr(d, q).len() && #[trigger] tr(d, q)[n] == AmpEv::Answered(x);
            assert(tr_grew(tr(d, q), tr(f, q)));
            assert(tr(f, q)[n] == tr(d, q)[n]);
            assert(crate::api_spec::path_heard::answered_since(a, f, q, x));
        }
    }
    crate::api_spec::path_heard::lemma_tr_refl(a);
    assert(crate::api_spec::path_reset::paths_grew(d, f));
    crate::api_spec::path_reset::lemma_resets_widen(a, a, d, f, e, cx.packets);
    assert(iset![cx.packets[i]].contains(cx.packets[i]));
    crate::api_spec::path_by::lemma_by_one(d, f, hs, AmpEv::Validated, hs, iset![cx.packets[i]]);
    crate::api_spec::path_by::lemma_by_cat(a, d, f, hs, iset![cx.packets[i]], iset![cx.packets[i]], iset![cx.packets[i]]);
}

} // verus!
