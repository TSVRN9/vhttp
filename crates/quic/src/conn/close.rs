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
                self.recv_i = RecvPns::new(k);
                self.cid_updates.push(CidUpdate::Remove(slice_to_vec(self.ids.odcid())));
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
                self.recv_h = RecvPns::new(k);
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
            assert(rs_dropped(r0, self.rs, k));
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
            self.recovery.lemma_pto_pos(PacketKind::OneRtt, self.peer_mad_spec());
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
    pub(super) open(super) spec fn peer_mad_spec(&self) -> u64 {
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

    pub(super) open(super) spec fn pto_spec(&self) -> u64 {
        self.recovery.pto_us_spec(PacketKind::OneRtt, self.peer_mad_spec())
    }

    /// The current 1-RTT probe timeout.
    #[verifier::spinoff_prover]
    pub(super) fn pto(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.pto_spec(),
    {
        proof { reveal(parts::wf_parts); }
        self.recovery.pto_us(PacketKind::OneRtt, self.peer_mad())
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    #[verifier::spinoff_prover]
    pub(super) fn discard_b(&mut self, k: PacketKind, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(k is OneRtt),
            old(self).settled(),
            old(bud).n() >= c_disc(),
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
            old(bud).n() - final(bud).n() <= c_disc(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).events == old(self).events,
    {
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); reveal(parts::wf_cidq); }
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
                self.recv_i = RecvPns::new(k);
                self.cid_updates.push(CidUpdate::Remove(slice_to_vec(self.ids.odcid())));
            },
            PacketKind::Handshake => {
                if !self.live_h {
                    return;
                }
                self.live_h = false;
                self.sent_h.drain_inflight(&mut lost);
                self.crx_h.retire_b(Tracked(bud));
                self.ctx_h.retire_b(Tracked(bud));
                self.recv_h = RecvPns::new(k);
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
            assert(rs_dropped(r0, self.rs, k));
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
