//! Discard and close.

use super::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::conn_step::frame_close;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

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
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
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
                if o.wf_ev() {
                    s.lemma_heap_ev_bytes(event_views(o.events@));
                }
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
            assert(parts::wf_ev(self.streams, self.dead, self.events@, self.peer_tp is None));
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
    pub(super) fn retire_rs_one_rtt_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= crate::api::cost::x_rec(0),
        ensures
            final(bud).asked() <= old(bud).asked(),
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            final(self).wf(),
            final(self).rec_w() <= old(self).rec_w(),
            old(self).rec_left_spec() ==> final(self).rec_w() < old(self).rec_w(),
            !final(self).rec_left_spec(),
            final(self).rs.ld() == old(self).rs.ld() || old(self).phase_spec() is Closed && crate::api_spec::ld_heard::did_one(old(self).rs.ld(), final(self).rs.ld(),
                crate::api_spec::ld_run::LdAct::Discard { k: PacketKind::OneRtt }),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::pns_kept(*final(self), *old(self)),
            old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
    {
        let ghost c0 = *self;
        proof {
            Connection::lemma_retire_rs_pre(c0);
        }
        let closed = matches!(self.phase(), Phase::Closed);
        let mut did = false;
        if closed && self.rs.space_live(PacketKind::OneRtt) && self.rs.space_count_core(PacketKind::OneRtt) > 0 {
            self.rs.discard_b(PacketKind::OneRtt, Tracked(bud));
            did = true;
        }
        proof {
            let k = PacketKind::OneRtt;
            assert forall|j: PacketKind| #[trigger] self.rs.store(j).next_pn_spec() == c0.rs.store(j).next_pn_spec()
                && self.rs.store(j).largest_acked_spec() == c0.rs.store(j).largest_acked_spec() by {
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
            if did {
                self.rs.lemma_did_one(c0.rs, crate::api_spec::ld_run::LdAct::Discard { k });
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
            c0.rs.wf(),
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_pn);
    }

    /// `retire_rs_one_rtt_b` with nothing discarded (split out for the rlimit): no 1-RTT records were left.
    proof fn lemma_retire_rs_kept(c0: Connection)
        requires
            c0.wf(),
            !(c0.phase_spec() is Closed && c0.rs.view().space_gen[crate::api::recovery::sp(PacketKind::OneRtt)] == 0
                && c0.rs.view().space_count[crate::api::recovery::sp(PacketKind::OneRtt)] > 0),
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
            c0.rs.wf(),
            c0.rs.view().space_gen[crate::api::recovery::sp(PacketKind::OneRtt)] == 0,
            c0.rs.view().space_count[crate::api::recovery::sp(PacketKind::OneRtt)] > 0,
            ({
                let (a, b, k) = (c0.rs, c1.rs, PacketKind::OneRtt);
                &&& b.wf()
                &&& crate::api_spec::ld_run::ld_quiet(a.ld(), b.ld())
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
        let (a, b, k) = (c0.rs, c1.rs, PacketKind::OneRtt);
        a.lemma_wf();
        b.lemma_wf();
        assert(c0.streams is None);
        assert(crate::sent_store::recs_view(a.store(k).ents()).len() == a.store(k).ents().len());
        crate::api::recovery_inv::lemma_weight_discard(a.view(), b.view(), k, a.store(k).ents().len());
        super::timers::lemma_discard_tie(a, b, k);
        assert(rs_dropped(c0.rs, c1.rs, k));
        super::sizes::lemma_sizes_ok_drop(c0.out_log@, a, b, k);
        Connection::lemma_drop_one_rtt(c0, c1);
        Connection::lemma_epoch_kept(c0, c1);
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
    /// The transport error about to close with `code` is one that the connection need not close for (`Lifecycle::mark_may`): nothing else
    /// moves.
    pub(super) fn mark_may_conn(&mut self, app: bool, code: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            *final(self) == (Connection { lc: final(self).lc, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).lc.deadline_spec() == old(self).lc.deadline_spec(),
            final(self).close_spec() == old(self).close_spec(),
            final(self).closes() == old(self).closes(),
            final(self).owed_kept(*old(self)),
            !(old(self).phase_spec() is Open) ==> *final(self) == *old(self),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        self.lc.mark_may(app, code);
        proof {
            assert(self.wf_parts());
            assert(self.wf_streams());
            assert(self.wf_ev());
            assert(self.wf_cidq());
            assert(self.wf_amp());
            assert(self.wf_pn());
            assert(self.wf_log_paths());
            assert(self.wf_dcids());
            assert(self.wf_hist());
            assert(self.wf_went());
            assert(self.wf_solo());
            assert(self.wf_epoch());
        }
    }

    /// `close_internal`, the error marked first as one that need not close the connection, if `may`.
    #[verifier::spinoff_prover]
    pub(super) fn close_internal_may(&mut self, code: u64, may: bool)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            Connection::shut_on(*old(self), *final(self)),
            Connection::shut_after(*old(self), *final(self)),
            final(self).closes() == old(self).closes(),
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
                && final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes() && final(self).owed_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            // QS-4b: the streams are gone (to `dead`).
            final(self).streams is None,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            // QC6-LIFT (CONN-ACK): the clock does not move.
            final(self).now == old(self).now,
    {
        if may {
            self.mark_may_conn(false, code);
        }
        self.close_internal(code);
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
    //# Errors that result in the connection being unusable, such as an
    //# obvious violation of protocol semantics or corruption of state that
    //# affects an entire connection, MUST be signaled using a
    //# CONNECTION_CLOSE frame (Section 19.19).
    /// Closes with a transport error.
    pub(super) fn close_internal(&mut self, code: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            Connection::shut_on(*old(self), *final(self)),
            Connection::shut_after(*old(self), *final(self)),
            final(self).closes() == old(self).closes(),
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
                && final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes() && final(self).owed_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            // QS-4b: the streams are gone (to `dead`).
            final(self).streams is None,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            // QC6-LIFT (CONN-ACK): the clock does not move.
            final(self).now == old(self).now,
    {
        let now = self.now;
        let none: Vec<u8> = Vec::new();
        self.close_body(code, false, none.as_slice(), now);
    }

    /// `close_internal` at `now`, which the closing period starts from (RFC 9000 §10.2).
    pub(super) fn close_at(&mut self, code: u64, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            Connection::shut_on(*old(self), *final(self)),
            Connection::shut_after(*old(self), *final(self)),
            final(self).closes() == old(self).closes(),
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
                && final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes() && final(self).owed_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            // QS-4b: the streams are gone (to `dead`).
            final(self).streams is None,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            final(self).now == crate::api_spec::ld_run::clamped(now, old(self).now),
    {
        let none: Vec<u8> = Vec::new();
        self.close_body(code, false, none.as_slice(), now);
    }

    /// Enters the closing state (the first error wins, §11.1) and drops the streams.
    pub fn close(&mut self, code: u64, app: bool, reason: &[u8], now: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
            old(bud).n() >= crate::streams::c_find() + crate::streams::c_swap(),
        ensures
            old(bud).n() - final(bud).n() <= crate::streams::c_find() + crate::streams::c_swap(),
            // at most 64 bytes of the reason (`Lifecycle::enter_closing`)
            final(bud).asked() <= old(bud).asked() + 64,
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            conn_owed_kept(old(self).view_spec(), final(self).view_spec()),
            conn_shut_now(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_close(old(self).view_spec(), final(self).view_spec()),
            Self::close_ensures(*old(self), *final(self), code, app, reason, now),
            // QS-4b (G1): the streams close with no event (RFC 9000 §10; `conn_peer_step`'s `Some` to `None` arm).
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            conn_judges_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        // RFC 9114 §6.2.1: the client's request that we stop our control stream (stream 3) need not end the connection while nothing of
        // the stream was carried (`master::app_may`), and the code does not tell that close from one that must be made. Marked so when ours
        // was stopped with nothing of it sent: the lookup and two reads.
        if app && code == h3::codes::H3_CLOSED_CRITICAL_STREAM {
            proof { reveal(parts::wf_streams); }
            let unsent = match &self.streams {
                Some(s) => s.part_reset_unsent_b(3, Tracked(bud)),
                None => false,
            };
            if unsent {
                self.mark_may_conn(app, code);
            }
        }
        let r_rk = {
            let ghost o = o_rk;
            proof {
                Budget::ask(bud, 64);
            }
            self.close_body(code, app, reason, now);
            proof {
                Connection::lemma_conn_opened(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_retired_same(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); Connection::lemma_shut_view(o_rk, *self); }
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
            Connection::shut_on(*old(self), *final(self)),
            Connection::shut_after(*old(self), *final(self)),
            final(self).closes() == old(self).closes(),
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
            !(old(self).phase_spec() is Open) ==> final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes() && final(self).owed_kept(*old(self)),
            final(self).events_spec() == old(self).events_spec(),
            final(self).keeps_later(*old(self)),
            now < u64::MAX && old(self).timers_later(now) ==> final(self).timers_later(now),
            final(self).crypto_same(*old(self)),
            final(self).streams is None,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            final(self).poll_left() <= old(self).poll_left(),
    {
        proof { reveal(parts::wf_parts); }
        let ghost o = *self;
        proof {
            Connection::lemma_streams_facts(o);
        }
        let cur = self.pto();
        proof {
            self.lemma_pto_spec_pos();
        }
        let at = if now > self.now {
            now
        } else {
            self.now
        };
        let pto = if self.pto_floor_at == at && self.pto_floor > cur {
            self.pto_floor
        } else {
            cur
        };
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
            assert(now < u64::MAX && o.timers_later(now) ==> self.timers_later(now)) by {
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
                &&& final(self).lc.close_spec() == old(self).lc.close_spec() && final(self).lc.closes_spec() == old(self).lc.closes_spec()
                &&& final(self).lc.owed_spec() == old(self).lc.owed_spec()
                &&& final(self).lc.first_sent_spec() == old(self).lc.first_sent_spec()
                &&& final(self).lc.budget_trace() == old(self).lc.budget_trace()
            },
            final(self).lc.closes_spec() == old(self).lc.closes_spec(),
            final(self).lc.may_spec() == old(self).lc.may_spec(),
            crate::amp::amp_ok(final(self).lc.budget_trace()),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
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

    /// What the peer's parameters say of its ACK frames (`AckTp`); the defaults (§18.2) until TLS delivers them.
    pub open(super) spec fn peer_ack_tp_spec(&self) -> crate::api::recovery::AckTp {
        crate::api::recovery::AckTp {
            mad: self.peer_mad_spec(),
            exp: match self.peer_tp {
                Some(t) => t.ack_delay_exponent,
                None => 3u64,
            },
        }
    }

    pub(super) fn peer_ack_tp(&self) -> (r: crate::api::recovery::AckTp)
        ensures
            r == self.peer_ack_tp_spec(),
    {
        crate::api::recovery::AckTp {
            mad: self.peer_mad(),
            exp: match &self.peer_tp {
                Some(t) => t.ack_delay_exponent,
                None => 3,
            },
        }
    }

    /// The 1-RTT probe timeout, without the probes' backoff (RFC 9002 §6.2.1; QC6CUT5-R2, ruling QC6CUT6-R6): the largest of `rs`'s over the
    /// connection's paths (`pto_max`): never below the active path's, so the idle floor (RFC 9000 §10.1: at least 3 x
    /// the current PTO), path validation's expiry (§8.2.4: 3 x the larger of the current PTO and the new path's) and
    /// the closing period (§10.2: at least 3 x the current PTO) hold, and stable when the active path changes (§9.3.2's
    /// fall back).
    pub(super) open(super) spec fn pto_spec(&self) -> u64 {
        pto_max(self.rs_view()->0, crate::api_spec::evict::slots(self.paths.ids()), self.peer_mad_spec())
    }

    /// The current 1-RTT probe timeout. On `rs`, a loop over the paths (at most `MAX_PATHS`).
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
        let rs = &self.rs;
        {
            {
                let ghost v = rs.view();
                let ghost ids = slots(self.paths.ids());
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
                        ids == slots(self.paths.ids()),
                        n == ids.len(),
                        i <= n,
                        mad == self.peer_mad_spec(),
                        forall|q: PathId| #[trigger] ids.contains(q) ==> v.rtt.contains_key(q),
                        m == pto_max(v, ids.take(i as int), mad),
                    decreases n - i,
                {
                    assert(self.paths.wf()) by {
                        reveal(parts::wf_parts);
                    }
                    let q = slot_of(self.paths.id_at(i));
                    proof {
                        assert(ids[i as int] == q);
                        assert(ids.contains(q));
                        assert(ids.take(i + 1).drop_last() =~= ids.take(i as int));
                        assert(ids.take(i + 1).last() == q);
                        reveal(pto_max);
                    }
                    let p = rs.rec().base_core(q, mad);
                    if p > m {
                        m = p;
                    }
                    i = i + 1;
                }
                proof {
                    assert(ids.take(n as int) =~= ids);
                }
                m
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
    //# A value of
    //# three times the larger of the current PTO or the PTO for the new path
    //# (using kInitialRtt, as defined in [QUIC-RECOVERY]) is RECOMMENDED.
    /// The PTO a challenge on path `q`, sent now, is waited for three times: the larger of the current path's and `q`'s, by the
    /// round trips held now (a path not yet measured has kInitialRtt's).
    pub open(super) spec fn chal_pto_spec(&self, q: PathId) -> u64 {
        let (v, mad) = (self.rs_view()->0, self.peer_mad_spec());
        let a = crate::api::recovery::rtt_base(v.rtt[path_slot(self.paths.active_spec())], mad, PacketKind::OneRtt);
        let b = crate::api::recovery::rtt_base(v.rtt[path_slot(q)], mad, PacketKind::OneRtt);
        if a < b {
            b
        } else {
            a
        }
    }

    /// The challenge the poll from `o` to `n` sent in `r` is waited for by the round trips held as it began.
    pub open(super) spec fn asks_timed(o: Connection, n: Connection, r: Option<crate::datagram::SpecOutDatagram>) -> bool {
        r matches Some(d) ==> crate::api_spec::path_heard::asked_pto(o.paths, n.paths, d.path, o.chal_pto_spec(d.path))
    }

    /// `chal_pto_spec`, at least the granularity.
    pub(super) fn chal_pto(&self, q: PathId) -> (r: u64)
        requires
            self.wf(),
            self.paths.has(q),
        ensures
            r == self.chal_pto_spec(q),
            r >= crate::api::recovery::K_GRANULARITY_US,
    {
        proof {
            reveal(parts::wf_parts);
            reveal(parts::wf_pn);
            self.paths.lemma_wf();
            self.rs.lemma_wf();
            crate::api_spec::evict::lemma_slots(self.paths.ids());
            assert(self.paths.ids().contains(self.paths.active_spec()));
            assert(self.paths.ids().contains(q));
        }
        let mad = self.peer_mad();
        let a = self.rs.rec().base_core(slot_of(self.paths.active()), mad);
        let b = self.rs.rec().base_core(slot_of(q), mad);
        if a < b {
            b
        } else {
            a
        }
    }

    /// `pto_spec` at least the granularity (RFC 9002 §6.2.1's kGranularity floor).
    pub(super) proof fn lemma_pto_spec_pos(&self)
        requires
            self.wf(),
        ensures
            self.pto_spec() >= crate::api::recovery::K_GRANULARITY_US,
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_pn);
        self.paths.lemma_wf();
        let a = path_slot(self.paths.active_spec());
        let ids = slots(self.paths.ids());
        crate::api_spec::evict::lemma_slots(self.paths.ids());
        assert(self.paths.ids().contains(self.paths.active_spec()));
        assert(ids.contains(a));
        let i = choose|i: int| 0 <= i < ids.len() && ids[i] == a;
        lemma_pto_max_ge(self.rs.view(), ids, self.peer_mad_spec(), i);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# When an ack-eliciting packet is transmitted, the sender schedules a
//# timer for the PTO period as follows:
/// The largest 1-RTT PTO over the paths `ids`, 0 for none: the period by that formula, without the backoff that §6.2.1 gives the probe timer
/// (`pto_period_spec`). With the backoff each probe would move the end of the idle timeout, and of a path's validation, past the next probe, and
/// a client that is gone would never be given up (docs/rca/2026-12-26-idle-timeout-that-never-comes.md).
#[verifier::opaque]
pub open spec fn pto_max(v: crate::api_spec::conn_api::SpecRecovery, ids: Seq<PathId>, mad: u64) -> u64
    decreases ids.len(),
{
    if ids.len() == 0 {
        0
    } else {
        let a = pto_max(v, ids.drop_last(), mad);
        let b = crate::api::recovery::rtt_base(v.rtt[ids.last()], mad, PacketKind::OneRtt);
        if a < b { b } else { a }
    }
}

/// `pto_max` is at least each path's PTO.
pub proof fn lemma_pto_max_ge(v: crate::api_spec::conn_api::SpecRecovery, ids: Seq<PathId>, mad: u64, i: int)
    requires
        0 <= i < ids.len(),
    ensures
        crate::api::recovery::rtt_base(v.rtt[ids[i]], mad, PacketKind::OneRtt) <= pto_max(v, ids, mad),
    decreases ids.len(),
{
    reveal(pto_max);
    if i < ids.len() - 1 {
        assert(ids.drop_last()[i] == ids[i]);
        lemma_pto_max_ge(v, ids.drop_last(), mad, i);
    }
}

/// The paths' RTT estimates (smoothed, variance) as in `v`: `pto_max` as in `v`, whatever probes went out.
pub proof fn lemma_pto_max_same(v: crate::api_spec::conn_api::SpecRecovery, w: crate::api_spec::conn_api::SpecRecovery, ids: Seq<PathId>, mad: u64)
    requires
        forall|q: PathId| #[trigger] ids.contains(q) ==> w.rtt[q].smoothed == v.rtt[q].smoothed && w.rtt[q].var == v.rtt[q].var,
    ensures
        pto_max(v, ids, mad) == pto_max(w, ids, mad),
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
        lemma_pto_max_same(v, w, d, mad);
        let q = ids.last();
        assert(ids.contains(q)) by {
            assert(ids[ids.len() - 1] == q);
        }
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    #[verifier::spinoff_prover]
    pub(super) fn discard_b(&mut self, k: PacketKind, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(k is OneRtt),
            old(self).pend@ == pend_empty(),
            old(bud).n() >= c_disc_one(),
        ensures
            final(bud).asked() <= old(bud).asked() + crate::conn::m_pns(),
            // The frame (G2).
            Connection::moved_discard(*old(self), *final(self)),
            // CONN-IF (G1): no stream state moves.
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).pend@ == pend_empty(),
            (old(self).settled() || k is Initial && old(self).hs_proved()) && ((old(self).phase_spec() is Open || old(self).phase_spec() is Closing) && !old(self).complete ==> k is Initial
                && old(self).live(PacketKind::Handshake) && (old(self).phase_spec() is Open ==> old(self).recv(PacketKind::Handshake).received_pns()
                != Set::<u64>::empty())) ==> final(self).settled(),
            !final(self).live(k),
            k is Initial ==> final(self).live(PacketKind::Handshake) == old(self).live(
                PacketKind::Handshake,
            ),
            k is Handshake ==> final(self).live(PacketKind::Initial) == old(self).live(
                PacketKind::Initial,
            ),
            k is Initial ==> final(self).recv_h == old(self).recv_h,
            // N11: no ID of ours goes out of use; the client's first does with its first Handshake packet (`record_packet`).
            final(self).cid_updates == old(self).cid_updates,
            final(self).recv_1 == old(self).recv_1,
            final(self).out_log() == old(self).out_log(),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).complete == old(self).complete,
            final(self).peer_tp == old(self).peer_tp,
            final(self).streams == old(self).streams,
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            final(self).crypto_kept_g(*old(self), 0) && final(self).pns_same(*old(self)) && final(self).rx_log == old(self).rx_log,
            drained_kept(*final(self), *old(self)),
            crypto_drained(*final(self), k),
            // The store's retire (`CryptoStream::retire`) and the send context's (`SendStream::retire`). Excluded: the
            // space's in-flight drain and recovery reset (`drain_inflight`, `on_space_discarded`), the old receive
            // state's drop, the CID update's push (Q27): the cost sweep's other sites (docs/rca/2026-11-12-cost-sweep.md,
            // 9b4).
            old(bud).n() - final(bud).n() <= c_disc_one(),
            Connection::rs_base(*old(self), *final(self)),
            final(self).rx_log == old(self).rx_log,
            !(old(self).phase_spec() is Closing && old(self).live(k)) ==> Connection::rs_kept(*old(self), *final(self)),
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK): the received histories kept (CACK-R1), the clock and handshake path, and `rs`'s step.
            forall|j: PacketKind| #[trigger] final(self).recv(j).received_pns() == old(self).recv(j).received_pns(),
            forall|j: PacketKind| (#[trigger] final(self).recv(j)).holds_as(old(self).recv(j)),
            final(self).now == old(self).now && final(self).hs_path == old(self).hs_path,
            old(self).live(k) ==> crate::api::recovery::rec_step_discard(
                old(self).rs_view()->0, final(self).rs_view()->0, k, old(self).rs.store(k).ents().len()),
            old(self).live(k) ==> crate::api_spec::ld_heard::did_one(old(self).ld_run(), final(self).ld_run(), crate::api_spec::ld_run::LdAct::Discard { k }),
            Connection::pns_kept(*final(self), *old(self)),
            k is Initial ==> final(self).crx_h == old(self).crx_h,
            !old(self).live(k) ==> *final(self) == *old(self),
    {
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); reveal(Connection::moved_discard); }
        proof {
            reveal(crate::crx::crx_ok);
        }
        match k {
            PacketKind::Initial => {
                if !self.live_i {
                    return;
                }
                self.live_i = false;
                // Retired at its end, which the glue still checks (RFC 9001 §4.1.3); the store goes to
                // the teardown slot, freed by `free_teardown`.
                self.crx_i.retire_b(Tracked(bud));
                // Its three trees move to its teardown slot in O(1), freed by `free_teardown` (D10 (e)).
                self.ctx_i.retire_b(Tracked(bud));
                proof { Budget::ask(bud, crate::conn::m_pns()); }
                self.recv_i.restart(k);
            },
            PacketKind::Handshake => {
                if !self.live_h {
                    return;
                }
                self.live_h = false;
                self.crx_h.retire_b(Tracked(bud));
                self.ctx_h.retire_b(Tracked(bud));
                proof { Budget::ask(bud, crate::conn::m_pns()); }
                self.recv_h.restart(k);
            },
            PacketKind::OneRtt => {},
        }
        //= https://www.rfc-editor.org/rfc/rfc9002#section-6.4
        //# The sender MUST discard all recovery state
        //# associated with those packets and MUST remove them from the count of
        //# bytes in flight.
        let ghost r0 = self.rs;
        self.rs.discard_b(k, Tracked(bud));
        proof {
            self.rs.lemma_did_one(r0, crate::api_spec::ld_run::LdAct::Discard { k });
            lemma_grew_refl(r0.ld());
            lemma_crypt_step(old(self).ctx_i, old(self).ctx_h, r0.ld(), self.ctx_i, self.ctx_h, r0.ld());
            lemma_crypt_did(self.ctx_i, self.ctx_h, r0.ld(), self.rs.ld(), crate::api_spec::ld_run::LdAct::Discard { k });
            assert forall|j: PacketKind| #[trigger] self.rs.store(j).next_pn_spec() == r0.store(j).next_pn_spec()
                && self.rs.store(j).largest_acked_spec() == r0.store(j).largest_acked_spec() by {
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
        }
        proof {
            super::timers::lemma_discard_tie(r0, self.rs, k);
            r0.lemma_wf();
            assert(r0.view().space_gen.len() == 3);
            assert(self.rs.view().space_gen =~= r0.view().space_gen.update(crate::api::recovery::sp(k), 1));
            assert(rs_dropped(r0, self.rs, k));
            super::sizes::lemma_sizes_ok_drop(old(self).out_log@, r0, self.rs, k);
            Connection::lemma_epoch_kept(*old(self), *self);
            // D10 (b): the space's records dropped unreported and its context replaced, at a settled point.
            Connection::lemma_drop_conn(*old(self), *self, k);
            lemma_ctx_both(*old(self));
            lemma_ctx_both(*self);
            lemma_backlog3(old(self).crx_i, old(self).crx_h, old(self).crx_1);
            lemma_backlog3(self.crx_i, self.crx_h, self.crx_1);
            // The discard may take the last record out of flight, so it opens a new burst allowance.
            crate::api::recovery::lemma_burst_open(self.rs.view());
        }
    }
}

} // verus!
