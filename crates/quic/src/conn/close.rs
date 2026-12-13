//! Discard and close.

use super::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::conn_step::frame_close;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

impl Connection {
    /// Leaving Open: the streams move whole to `dead` in O(1), freed by `backlog_step` (D13). Its measure takes at
    /// most what the streams' and the open weight held (`Streams::into_dead`).
    pub(super) fn bury_streams(&mut self)
        requires
            old(self).streams matches Some(s) ==> s.wf() && old(self).dead is None,
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            *final(self) == (Connection { streams: None, dead: final(self).dead, ..*old(self) }),
            old(self).streams is None ==> final(self).dead == old(self).dead,
            old(self).streams is Some ==> (final(self).dead matches Some(d) && d.wf()),
            final(self).dead_measure() <= old(self).dead_measure() + old(self).streams_measure() + max_entries() + 1,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            // H34F-R15: the queue's bound carries once the streams are gone.
            old(self).wf_ev() ==> final(self).wf_ev(),
    {
        let ghost o = *self;
        proof { reveal(parts::wf_ev); }
        if let Some(s) = self.streams.take() {
            proof {
                assert(o.streams == Some(s));
                assert(o.streams_measure() == s.measure());
                assert(o.dead_measure() == 0);
            }
            proof {
                s.lemma_measure();
            }
            self.dead = Some(s.into_dead());
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
    //# Once its closing or draining state ends, an endpoint SHOULD discard
    //# all connection state.
    /// N8: a Closed connection's 1-RTT receive ranges (at most `MAX_ACK_RANGES` pairs, one buffer) and its undelivered
    /// stream events (its streams are gone, so nothing reads them) are dropped, as quinn and quiche drop a connection's
    /// state when its draining ends; the received history stays (CACK-R1). The events' reservation stays. Its
    /// O(`c_one_rtt_retire`) drop is charged by its callers (`discard_closed_body`'s work, `_b`'s tick).
    #[verifier::spinoff_prover]
    pub(super) fn retire_one_rtt(&mut self)
        requires
            old(self).wf(),
            old(self).phase_spec() is Closed,
        ensures
            *final(self) == (Connection { recv_1: final(self).recv_1, events: final(self).events, ..*old(self) }),
            final(self).wf(),
            final(self).recv_1.range_count() == 0,
            final(self).events@.len() == 0,
            final(self).recv_1.received_pns() == old(self).recv_1.received_pns(),
    {
        proof {
            reveal(parts::wf_parts);
            reveal(parts::wf_streams);
            reveal(Connection::phase_spec);
            reveal(parts::wf_ev);
        }
        self.recv_1.restart(PacketKind::OneRtt);
        // Not `clear`: the cost-charge gate matches calls by name (RangeSet::clear is a cost fn).
        self.events.truncate(0);
        proof {
            assert(self.streams is None);
            assert(event_views(self.events@) =~= Seq::<SpecStreamEvent>::empty());
            assert(crate::streams::sev_bytes(Seq::<SpecStreamEvent>::empty()) == 0);
            assert(crate::streams::ev_bytes(self.events@) == 0);
            assert(parts::wf_ev(self.streams, self.events@, self.peer_tp is None));
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.4
    //# The sender MUST discard all recovery state
    //# associated with those packets and MUST remove them from the count of
    //# bytes in flight.
    /// N8 (C33, RFC 9000 §10.2): at Closed, the budgeted chain's 1-RTT recovery space is discarded once it holds
    /// records (`rec_one_rtt_left`): its store moves to the teardown in O(1) (`RecSpaces::discard_b`), freed a node per
    /// later `backlog_step` (rule 7). `discard_b`'s once-only premise is the space's liveness (`space_live`); a
    /// discarded space records nothing after (`RecSpaces::wf`, `rec_room_ok`).
    #[verifier::spinoff_prover]
    pub(super) fn retire_rs_one_rtt_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= crate::api::cost::x_rec(0),
        ensures
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            final(self).wf(),
            final(self).rec_w() <= old(self).rec_w(),
            old(self).rec_left_spec() ==> final(self).rec_w() < old(self).rec_w(),
            !final(self).rec_left_spec(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
    {
        let ghost c0 = *self;
        proof {
            Connection::lemma_retire_rs_pre(c0);
        }
        let closed = matches!(self.phase(), Phase::Closed);
        let mut did = false;
        if let Some(r) = &mut self.rs {
            if closed && r.space_live(PacketKind::OneRtt) && r.space_count_core(PacketKind::OneRtt) > 0 {
                r.discard_b(PacketKind::OneRtt, Tracked(bud));
                did = true;
            }
        }
        proof {
            if did {
                Connection::lemma_retire_rs_step(c0, *self);
            } else {
                Connection::lemma_retire_rs_kept(c0);
            }
        }
    }

    /// `retire_rs_one_rtt_b`'s premises for its calls on the recovery (split out for the rlimit).
    proof fn lemma_retire_rs_pre(c0: Connection)
        requires
            c0.wf(),
        ensures
            c0.rs matches Some(r) ==> r.wf(),
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_pn);
    }

    /// `retire_rs_one_rtt_b` with nothing discarded (split out for the rlimit): no 1-RTT records were left.
    proof fn lemma_retire_rs_kept(c0: Connection)
        requires
            c0.wf(),
            c0.rs matches Some(r) ==> !(c0.phase_spec() is Closed && r.view().space_gen[crate::api::recovery::sp(
                PacketKind::OneRtt,
            )] == 0 && r.view().space_count[crate::api::recovery::sp(PacketKind::OneRtt)] > 0),
        ensures
            !c0.rec_left_spec(),
            Connection::rs_kept(c0, c0),
    {
        c0.lemma_rec_parts();
    }

    /// `retire_rs_one_rtt_b`'s discard (split out for the rlimit): the connection stays well formed, and the
    /// recovery's weight falls by the space's records.
    #[verifier::spinoff_prover]
    proof fn lemma_retire_rs_step(c0: Connection, c1: Connection)
        requires
            c0.wf(),
            c0.settled(),
            c1 == (Connection { rs: c1.rs, ..c0 }),
            c0.phase_spec() is Closed,
            c0.rs is Some && c1.rs is Some,
            c0.rs->0.wf(),
            c0.rs->0.view().space_gen[crate::api::recovery::sp(PacketKind::OneRtt)] == 0,
            c0.rs->0.view().space_count[crate::api::recovery::sp(PacketKind::OneRtt)] > 0,
            ({
                let (a, b, k) = (c0.rs->0, c1.rs->0, PacketKind::OneRtt);
                &&& b.wf()
                &&& crate::recovery::spaces::epochs_kept(a.view(), b.view())
                &&& b.clock() == a.clock()
                &&& b.others_same(a, k)
                &&& crate::api::recovery::rec_step_discard(a.view(), b.view(), k, a.store(k).ents().len())
                &&& b.store(k).ents().len() == 0
                &&& b.store(k).next_pn_spec() == a.store(k).next_pn_spec()
                &&& b.store(k).issued() == a.store(k).issued()
                &&& b.store(k).largest_acked_spec() == a.store(k).largest_acked_spec()
                &&& b.pieces(k) == Multiset::<PieceKey>::empty()
                &&& forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] b.pieces(k2) == a.pieces(k2)
            }),
        ensures
            c1.wf(),
            c1.rec_w() < c0.rec_w(),
            !c1.rec_left_spec(),
            Connection::rs_kept(c0, c1),
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_streams);
        reveal(parts::wf_pn);
        reveal(Connection::phase_spec);
        c0.lemma_rec_parts();
        c1.lemma_rec_parts();
        let (a, b, k) = (c0.rs->0, c1.rs->0, PacketKind::OneRtt);
        a.lemma_wf();
        b.lemma_wf();
        assert(c0.streams is None);
        assert(crate::sent_store::recs_view(a.store(k).ents()).len() == a.store(k).ents().len());
        crate::api::recovery_inv::lemma_weight_discard(a.view(), b.view(), k, a.store(k).ents().len());
        super::timers::lemma_discard_tie(a, b, k);
        assert(rs_dropped(c0.rs, c1.rs, k));
        Connection::lemma_drop_one_rtt(c0, c1);
        Connection::lemma_epoch_kept(c0, c1);
    }

    /// Drops an Initial or Handshake space, once (RFC 9001 §4.9). `sent(k)` is drained, not
    /// replaced: a fresh `SentPackets` would reset `next_pn` and break `wf_pn`.
    #[verifier::spinoff_prover]
    pub(super) fn discard(&mut self, k: PacketKind) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !(k is OneRtt),
            old(self).settled(),
        ensures
            // CONN-IF (G1): no stream state moves.
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).settled(),
            !final(self).live(k),
            k is Initial ==> final(self).live(PacketKind::Handshake) == old(self).live(
                PacketKind::Handshake,
            ),
            k is Handshake ==> final(self).live(PacketKind::Initial) == old(self).live(
                PacketKind::Initial,
            ),
            final(self).out_log() == old(self).out_log(),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).complete == old(self).complete,
            final(self).peer_tp == old(self).peer_tp,
            final(self).streams == old(self).streams,
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            crypto_drained(*final(self), k),
            // The store's retire (`CryptoStream::retire`) and the send context's (`SendStream::retire`). Excluded: the
            // space's in-flight drain and recovery reset (`drain_inflight`, `on_space_discarded`), the old receive
            // state's drop, the CID update's push (Q27): the cost sweep's other sites (docs/rca/2026-11-12-cost-sweep.md,
            // 9b4).
            r@ <= crate::avl::c_join2() * 127 + 1 + c_sfree(),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); reveal(parts::wf_cidq); }
        proof {
            reveal(crate::crx::crx_ok);
        }
        let ghost mut work: nat = 0;
        let mut lost: Vec<SentPacket> = Vec::new();
        match k {
            PacketKind::Initial => {
                if !self.live_i {
                    return Ghost(work);
                }
                self.live_i = false;
                self.sent_i.drain_inflight(&mut lost);
                // Retired at its end, which the glue still checks (RFC 9001 §4.1.3); the store goes to
                // the teardown slot, freed by `free_teardown`.
                let Ghost(c) = self.crx_i.retire();
                proof {
                    work = work + c;
                }
                // Its three trees move to its teardown slot in O(1), freed by `free_teardown` (D10 (e)).
                let Ghost(c2) = self.ctx_i.retire();
                proof {
                    work = work + c2;
                }
                self.recv_i.restart(k);
                let ghost l0 = self.cid_updates@;
                self.cid_updates.push(CidUpdate::Remove(slice_to_vec(self.ids.odcid())));
                proof {
                    lemma_adds_push(l0, self.cid_updates@.last());
                    assert(l0.push(self.cid_updates@.last()) =~= self.cid_updates@);
                    // N11: the original DCID put out of use with the Initial keys.
                    super::cid_route::lemma_route_drop_od(self.routed_g@, self.dirty_g@ == 0, l0, self.ids@.odcid,
                        self.local_cids.active_spec(), self.cid_updates@.last());
                }
            },
            PacketKind::Handshake => {
                if !self.live_h {
                    return Ghost(work);
                }
                self.live_h = false;
                self.sent_h.drain_inflight(&mut lost);
                let Ghost(c) = self.crx_h.retire();
                proof {
                    work = work + c;
                }
                let Ghost(c2) = self.ctx_h.retire();
                proof {
                    work = work + c2;
                }
                self.recv_h.restart(k);
            },
            PacketKind::OneRtt => {},
        }
        self.recovery.on_space_discarded(k);
        // RFC 9002 §6.4 on a connection `accept_b` built: the budgeted chain's recovery state too (QC-6a2, ruling
        // QC6A2-R2: the pre-cutover chain charges nothing).
        let ghost r0 = self.rs;
        if let Some(r) = &mut self.rs {
            r.discard_core(k);
        }
        proof {
            if self.rs is Some {
                super::timers::lemma_discard_tie(r0->0, self.rs->0, k);
            }
            assert(rs_dropped(r0, self.rs, k));
            Connection::lemma_epoch_kept(*old(self), *self);
            // D10 (b): the space's records dropped unreported and its context replaced, at a settled point.
            assert(self.sent(k).inflight_spec() =~= Seq::<SentPacket>::empty());
            Connection::lemma_drop_conn(*old(self), *self, k);
            lemma_ctx_both(*old(self));
            lemma_ctx_both(*self);
            assert(cids_only(self.cid_updates@));
            if k is Initial {
                assert(self.cid_updates@.last()->Remove_0@ == self.ids@.odcid);
            }
            lemma_backlog3(old(self).crx_i, old(self).crx_h, old(self).crx_1);
            lemma_backlog3(self.crx_i, self.crx_h, self.crx_1);
        }
        Ghost(work)
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
    //# Errors that result in the connection being unusable, such as an
    //# obvious violation of protocol semantics or corruption of state that
    //# affects an entire connection, MUST be signaled using a
    //# CONNECTION_CLOSE frame (Section 19.19).
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
    //# An endpoint that wishes to communicate a fatal
    //# connection error MUST use a CONNECTION_CLOSE frame if it is able.
    /// Closes with a transport error.
    #[verifier::spinoff_prover]
    pub(super) fn close_internal(&mut self, code: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            // The frame (G2): no other field moves.
            *final(self) == (Connection { now: final(self).now, lc: final(self).lc, streams: final(self).streams, dead: final(self).dead, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            old(self).phase_spec() is Open ==> final(self).phase_spec() is Closing
                && final(self).close_spec() == Some((false, code, Seq::<u8>::empty())),
            !(old(self).phase_spec() is Open) ==> final(self).phase_spec() == old(self).phase_spec()
                && final(self).close_spec() == old(self).close_spec(),
            final(self).crypto_same(*old(self)),
            // QS-4b: the streams are gone (to `dead`).
            final(self).streams is None,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK): the clock does not move.
            final(self).now == old(self).now,
    {
        let now = self.now;
        let none: Vec<u8> = Vec::new();
        self.close_body(code, false, none.as_slice(), now);
    }

    /// Enters the closing state (the first error wins, §11.1) and drops the streams.
    pub fn close(&mut self, code: u64, app: bool, reason: &[u8], now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_close(old(self).view_spec(), final(self).view_spec()),
            Self::close_ensures(*old(self), *final(self), code, app, reason, now),
            // QS-4b (G1): the streams close with no event (RFC 9000 §10; `conn_peer_step`'s `Some` to `None` arm).
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.close_body(code, app, reason, now);
            proof {
                Connection::lemma_conn_opened(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
    //# An endpoint enters the closing state after initiating an immediate
    //# close.
    #[verifier::spinoff_prover]
    pub(super) fn close_body(&mut self, code: u64, app: bool, reason: &[u8], now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            // The frame (G2): no other field moves.
            *final(self) == (Connection { now: final(self).now, lc: final(self).lc, streams: final(self).streams, dead: final(self).dead, ..*old(self) }),
            final(self).now == if now > old(self).now { now } else { old(self).now },
            final(self).paths_kept(*old(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            old(self).phase_spec() is Open ==> final(self).phase_spec() is Closing,
            !(old(self).phase_spec() is Open) ==> final(self).phase_spec() == old(self).phase_spec(),
            old(self).phase_spec() is Open ==> final(self).close_spec() == Some((app, code, reason_cap(reason@))),
            !(old(self).phase_spec() is Open) ==> final(self).close_spec() == old(self).close_spec(),
            final(self).events_spec() == old(self).events_spec(),
            final(self).keeps_later(*old(self)),
            final(self).crypto_same(*old(self)),
            final(self).streams is None,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost o = *self;
        proof {
            Connection::lemma_streams_facts(o);
        }
        let pto = self.pto();
        proof {
            self.lemma_pto_spec_pos();
        }
        self.close_enter(code, app, reason, now, pto);
        let ghost cs = *self;
        self.bury_streams();
        proof {
            Connection::lemma_streams_conn(cs, *self);
            Connection::close_preserves_wf_streams(o, *self);
        }
        proof {
            assert forall|t: u64| t < u64::MAX && t <= o.now && #[trigger] o.timers_later(t) implies self.timers_later(t) by {
                assert(self.pto_spec() == o.pto_spec());
            }
            assert(self.paths_kept(o));
            assert(self.wf());
            assert(self.crypto_same(o));
            assert(self.keeps_later(o));
        }
    }

    /// `close_body`'s clock and lifecycle step (split for the rlimit): `now` moves forward, then the lifecycle
    /// enters Closing (`Lifecycle::enter_closing`'s contract at the new `now`); nothing else moves.
    #[verifier::spinoff_prover]
    fn close_enter(&mut self, code: u64, app: bool, reason: &[u8], now: u64, pto: u64)
        requires
            old(self).lc.wf(),
            code <= VARINT_MAX,
        ensures
            *final(self) == (Connection { now: final(self).now, lc: final(self).lc, ..*old(self) }),
            final(self).now == if now > old(self).now { now } else { old(self).now },
            final(self).lc.wf(),
            crate::lifecycle::phase_le(old(self).lc.phase_spec(), final(self).lc.phase_spec()),
            old(self).lc.phase_spec() is Open ==> {
                &&& final(self).lc.phase_spec() == Phase::Closing
                &&& final(self).lc.deadline_spec() == Some(crate::lifecycle::spec_sat_add(final(self).now, crate::lifecycle::spec_sat3(pto)))
                &&& final(self).lc.owed_spec()
                &&& !final(self).lc.first_sent_spec()
                &&& final(self).lc.close_spec() matches Some((a, c, r)) && a == app && c == code
                    && r == reason@.take(if reason@.len() > 64 {
                    64int
                } else {
                    reason@.len() as int
                })
            },
            !(old(self).lc.phase_spec() is Open) ==> {
                &&& final(self).lc.phase_spec() == old(self).lc.phase_spec()
                &&& final(self).lc.deadline_spec() == old(self).lc.deadline_spec()
                &&& final(self).lc.close_spec() == old(self).lc.close_spec()
                &&& final(self).lc.owed_spec() == old(self).lc.owed_spec()
                &&& final(self).lc.first_sent_spec() == old(self).lc.first_sent_spec()
                &&& final(self).lc.budget_trace() == old(self).lc.budget_trace()
            },
            crate::amp::amp_ok(final(self).lc.budget_trace()),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        if now > self.now {
            self.now = now;
        }
        self.lc.enter_closing(self.now, pto, app, code, reason);
    }

    /// The peer's max_ack_delay in microseconds; its default until TLS delivers its parameters.
    pub open(super) spec fn peer_mad_spec(&self) -> u64 {
        spec_ms_to_us(
            match self.peer_tp {
                Some(t) => t.max_ack_delay,
                None => 25u64,
            },
        )
    }

    pub(super) fn peer_mad(&self) -> (r: u64)
        ensures
            r == self.peer_mad_spec(),
    {
        ms_to_us(
            match &self.peer_tp {
                Some(t) => t.max_ack_delay,
                None => 25,
            },
        )
    }

    /// The current 1-RTT probe timeout (RFC 9002 §6.2.1). On the budgeted chain (QC6CUT5-R2, ruling QC6CUT6-R6) the
    /// largest of `rs`'s over the connection's paths (`pto_max`): never below the active path's, so the idle floor
    /// (RFC 9000 §10.1: at least 3 x the current PTO), path validation's expiry (§8.2.4: 3 x the larger of the current
    /// PTO and the new path's) and the closing period (§10.2: at least 3 x the current PTO) hold, and stable when the
    /// active path changes (§9.3.2's fall back). Else the pre-cutover recovery's.
    pub(super) open(super) spec fn pto_spec(&self) -> u64 {
        match self.rs_view() {
            Some(v) => pto_max(v, self.paths.ids(), self.peer_mad_spec()),
            None => self.recovery.pto_us_spec(PacketKind::OneRtt, self.peer_mad_spec()),
        }
    }

    /// The current 1-RTT probe timeout. On `rs`, a loop over the paths (at most `MAX_PATHS`).
    #[verifier::spinoff_prover]
    pub(super) fn pto(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.pto_spec(),
    {
        proof {
            reveal(parts::wf_parts);
            reveal(parts::wf_pn);
            self.paths.lemma_wf();
        }
        let mad = self.peer_mad();
        match &self.rs {
            Some(rs) => {
                let ghost v = rs.view();
                let ghost ids = self.paths.ids();
                proof {
                    rs.lemma_wf();
                    assert(ids.take(0) =~= Seq::<PathId>::empty());
                    reveal(pto_max);
                }
                let n = self.paths.len();
                let mut m: u64 = 0;
                let mut i: usize = 0;
                while i < n
                    invariant
                        self.wf(),
                        rs.wf(),
                        v == rs.view(),
                        ids == self.paths.ids(),
                        n == ids.len(),
                        i <= n,
                        mad == self.peer_mad_spec(),
                        forall|q: PathId| #[trigger] ids.contains(q) ==> v.rtt.contains_key(q),
                        m == pto_max(v, ids.take(i as int), mad),
                    decreases n - i,
                {
                    let q = self.paths.id_at(i);
                    proof {
                        assert(ids.contains(q));
                        assert(ids.take(i + 1).drop_last() =~= ids.take(i as int));
                        assert(ids.take(i + 1).last() == q);
                        reveal(pto_max);
                    }
                    let p = rs.rec().timer_core(PacketKind::OneRtt, q, mad).3;
                    if p > m {
                        m = p;
                    }
                    i = i + 1;
                }
                proof {
                    assert(ids.take(n as int) =~= ids);
                }
                m
            },
            None => self.recovery.pto_us(PacketKind::OneRtt, self.peer_mad()),
        }
    }

    /// `pto_spec` at least the granularity (RFC 9002 §6.2.1's kGranularity floor), on either chain.
    pub(super) proof fn lemma_pto_spec_pos(&self)
        requires
            self.wf(),
        ensures
            self.pto_spec() >= crate::api::recovery::K_GRANULARITY_US,
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_pn);
        self.paths.lemma_wf();
        self.recovery.lemma_pto_pos(PacketKind::OneRtt, self.peer_mad_spec());
        if self.rs is Some {
            let a = self.paths.active_spec();
            let ids = self.paths.ids();
            assert(ids.contains(a));
            let i = choose|i: int| 0 <= i < ids.len() && ids[i] == a;
            lemma_pto_max_ge(self.rs->0.view(), ids, self.peer_mad_spec(), i);
            lemma_pto_period_pos(self.rs->0.view(), a, self.peer_mad_spec());
        }
    }
}

/// QC6CUT6-R6: the largest 1-RTT `pto_period_spec` over the paths `ids`, 0 for none.
#[verifier::opaque]
pub open spec fn pto_max(v: crate::api_spec::conn_api::SpecRecovery, ids: Seq<PathId>, mad: u64) -> u64
    decreases ids.len(),
{
    if ids.len() == 0 {
        0
    } else {
        let a = pto_max(v, ids.drop_last(), mad);
        let b = crate::api::recovery::pto_period_spec(v, ids.last(), PacketKind::OneRtt, mad);
        if a < b { b } else { a }
    }
}

/// `pto_max` is at least each path's PTO.
pub proof fn lemma_pto_max_ge(v: crate::api_spec::conn_api::SpecRecovery, ids: Seq<PathId>, mad: u64, i: int)
    requires
        0 <= i < ids.len(),
    ensures
        crate::api::recovery::pto_period_spec(v, ids[i], PacketKind::OneRtt, mad) <= pto_max(v, ids, mad),
    decreases ids.len(),
{
    reveal(pto_max);
    if i < ids.len() - 1 {
        assert(ids.drop_last()[i] == ids[i]);
        lemma_pto_max_ge(v, ids.drop_last(), mad, i);
    }
}

/// A PTO is at least the granularity: the base is, and doubling only grows it.
pub proof fn lemma_pto_period_pos(v: crate::api_spec::conn_api::SpecRecovery, q: PathId, mad: u64)
    ensures
        crate::api::recovery::pto_period_spec(v, q, PacketKind::OneRtt, mad) >= crate::api::recovery::K_GRANULARITY_US,
{
    crate::recovery::lemma_shl_grows(crate::api::recovery::rtt_base(v.rtt[q], mad, PacketKind::OneRtt), 0, v.pto_count as nat);
}

/// The paths' RTT estimates (smoothed, variance) as in `v`, the backoff no lower: `pto_max` no lower (RFC 9002
/// §6.2.1: a PTO's period depends on nothing else).
pub proof fn lemma_pto_max_grows(v: crate::api_spec::conn_api::SpecRecovery, w: crate::api_spec::conn_api::SpecRecovery, ids: Seq<PathId>, mad: u64)
    requires
        v.pto_count <= w.pto_count,
        forall|q: PathId| #[trigger] ids.contains(q) ==> w.rtt[q].smoothed == v.rtt[q].smoothed && w.rtt[q].var == v.rtt[q].var,
    ensures
        pto_max(v, ids, mad) <= pto_max(w, ids, mad),
    decreases ids.len(),
{
    reveal(pto_max);
    if ids.len() > 0 {
        let d = ids.drop_last();
        assert forall|q: PathId| #[trigger] d.contains(q) implies w.rtt[q].smoothed == v.rtt[q].smoothed && w.rtt[q].var == v.rtt[q].var by {
            let j = choose|j: int| 0 <= j < d.len() && d[j] == q;
            assert(ids[j] == q);
            assert(ids.contains(q));
        }
        lemma_pto_max_grows(v, w, d, mad);
        let q = ids.last();
        assert(ids.contains(q)) by {
            assert(ids[ids.len() - 1] == q);
        }
        let b = crate::api::recovery::rtt_base(v.rtt[q], mad, PacketKind::OneRtt);
        assert(crate::api::recovery::rtt_base(w.rtt[q], mad, PacketKind::OneRtt) == b);
        crate::recovery::lemma_shl_grows(b, v.pto_count as nat, w.pto_count as nat);
    }
}

/// The paths' RTT estimates and the backoff as in `v`: `pto_max` as in `v`.
pub proof fn lemma_pto_max_same(v: crate::api_spec::conn_api::SpecRecovery, w: crate::api_spec::conn_api::SpecRecovery, ids: Seq<PathId>, mad: u64)
    requires
        v.pto_count == w.pto_count,
        forall|q: PathId| #[trigger] ids.contains(q) ==> w.rtt[q].smoothed == v.rtt[q].smoothed && w.rtt[q].var == v.rtt[q].var,
    ensures
        pto_max(v, ids, mad) == pto_max(w, ids, mad),
{
    lemma_pto_max_grows(v, w, ids, mad);
    lemma_pto_max_grows(w, v, ids, mad);
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    #[verifier::spinoff_prover]
    pub(super) fn discard_b(&mut self, k: PacketKind, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(k is OneRtt),
            old(self).settled(),
            old(bud).n() >= c_disc_one(),
        ensures
            // The frame (G2).
            Connection::moved_discard(*old(self), *final(self)),
            // CONN-IF (G1): no stream state moves.
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).settled(),
            !final(self).live(k),
            k is Initial ==> final(self).live(PacketKind::Handshake) == old(self).live(
                PacketKind::Handshake,
            ),
            k is Handshake ==> final(self).live(PacketKind::Initial) == old(self).live(
                PacketKind::Initial,
            ),
            final(self).out_log() == old(self).out_log(),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).complete == old(self).complete,
            final(self).peer_tp == old(self).peer_tp,
            final(self).streams == old(self).streams,
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            crypto_drained(*final(self), k),
            // The store's retire (`CryptoStream::retire`) and the send context's (`SendStream::retire`). Excluded: the
            // space's in-flight drain and recovery reset (`drain_inflight`, `on_space_discarded`), the old receive
            // state's drop, the CID update's push (Q27): the cost sweep's other sites (docs/rca/2026-11-12-cost-sweep.md,
            // 9b4).
            old(bud).n() - final(bud).n() <= c_disc_one(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK): the received histories kept (CACK-R1), the clock and handshake path, and `rs`'s step.
            forall|j: PacketKind| #[trigger] final(self).recv(j).received_pns() == old(self).recv(j).received_pns(),
            final(self).now == old(self).now && final(self).hs_path == old(self).hs_path,
            old(self).live(k) && old(self).rs is Some ==> crate::api::recovery::rec_step_discard(
                old(self).rs_view()->0, final(self).rs_view()->0, k, old(self).rs->0.store(k).ents().len()),
            !old(self).live(k) ==> *final(self) == *old(self),
    {
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); reveal(parts::wf_cidq); reveal(Connection::moved_discard); }
        proof {
            reveal(crate::crx::crx_ok);
        }
        let mut lost: Vec<SentPacket> = Vec::new();
        match k {
            PacketKind::Initial => {
                if !self.live_i {
                    return;
                }
                self.live_i = false;
                self.sent_i.drain_inflight(&mut lost);
                // Retired at its end, which the glue still checks (RFC 9001 §4.1.3); the store goes to
                // the teardown slot, freed by `free_teardown`.
                self.crx_i.retire_b(Tracked(bud));
                // Its three trees move to its teardown slot in O(1), freed by `free_teardown` (D10 (e)).
                self.ctx_i.retire_b(Tracked(bud));
                self.recv_i.restart(k);
                let ghost l0 = self.cid_updates@;
                self.cid_updates.push(CidUpdate::Remove(slice_to_vec(self.ids.odcid())));
                proof {
                    lemma_adds_push(l0, self.cid_updates@.last());
                    assert(l0.push(self.cid_updates@.last()) =~= self.cid_updates@);
                    // N11: the original DCID put out of use with the Initial keys.
                    super::cid_route::lemma_route_drop_od(self.routed_g@, self.dirty_g@ == 0, l0, self.ids@.odcid,
                        self.local_cids.active_spec(), self.cid_updates@.last());
                }
            },
            PacketKind::Handshake => {
                if !self.live_h {
                    return;
                }
                self.live_h = false;
                self.sent_h.drain_inflight(&mut lost);
                self.crx_h.retire_b(Tracked(bud));
                self.ctx_h.retire_b(Tracked(bud));
                self.recv_h.restart(k);
            },
            PacketKind::OneRtt => {},
        }
        self.recovery.on_space_discarded(k);
        //= https://www.rfc-editor.org/rfc/rfc9002#section-6.4
        //# The sender MUST discard all recovery state
        //# associated with those packets and MUST remove them from the count of
        //# bytes in flight.
        let ghost r0 = self.rs;
        if let Some(r) = &mut self.rs {
            r.discard_b(k, Tracked(bud));
        }
        proof {
            if self.rs is Some {
                super::timers::lemma_discard_tie(r0->0, self.rs->0, k);
            }
            assert(rs_dropped(r0, self.rs, k));
            Connection::lemma_epoch_kept(*old(self), *self);
            // D10 (b): the space's records dropped unreported and its context replaced, at a settled point.
            assert(self.sent(k).inflight_spec() =~= Seq::<SentPacket>::empty());
            Connection::lemma_drop_conn(*old(self), *self, k);
            lemma_ctx_both(*old(self));
            lemma_ctx_both(*self);
            assert(cids_only(self.cid_updates@));
            if k is Initial {
                assert(self.cid_updates@.last()->Remove_0@ == self.ids@.odcid);
            }
            lemma_backlog3(old(self).crx_i, old(self).crx_h, old(self).crx_1);
            lemma_backlog3(self.crx_i, self.crx_h, self.crx_1);
        }
    }
}

} // verus!
