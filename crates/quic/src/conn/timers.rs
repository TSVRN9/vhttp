//! Timers.

use super::*;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

impl Connection {
    /// `on_timeout_body_b`'s frame from its steps': the stamp `o` to `s1`, `timeout_phase` to `s2`, `fail_paths` (or
    /// nothing) to `s5`, `timeout_open_b` (or nothing) to `c`.
    proof fn lemma_timeout_frame(o: Connection, s1: Connection, s2: Connection, s5: Connection, c: Connection)
        requires
            Connection::moved_stamp(o, s1),
            Connection::moved_phase(s1, s2),
            Connection::streams_opened(s1, s2),
            s2.streams == s1.streams || s2.streams is None,
            Connection::moved_paths(s2, s5) || s5 == s2,
            Connection::streams_opened(s2, s5),
            s5.streams == s2.streams || s5.streams is None,
            Connection::moved_open(s5, c),
        ensures
            Connection::moved_timeout(o, c),
            Connection::streams_opened(o, c),
            c.streams == o.streams || c.streams is None,
    {
        reveal(Connection::moved_stamp);
        reveal(Connection::moved_phase);
        reveal(Connection::moved_paths);
        reveal(Connection::moved_open);
        reveal(Connection::moved_timeout);
        assert(s1.streams == o.streams && s1.events == o.events && s1.lc == o.lc);
        Connection::lemma_streams_opened_trans(s1, s2, s5);
        assert(c.streams == s5.streams && c.events == s5.events && c.lc == s5.lc);
    }

    /// `streams_opened` composes (`on_timeout_body_b`'s steps).
    proof fn lemma_streams_opened_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::streams_opened(a, b),
            Connection::streams_opened(b, c),
            c.streams == b.streams || c.streams is None,
        ensures
            Connection::streams_opened(a, c),
    {
    }

    /// Sending on the handshake path is blocked by §8.1 (RFC 9002 §6.2.2.1: no PTO then).
    pub(super) open(super) spec fn amp_blocked_spec(&self) -> bool {
        !(self.paths.state_spec(self.hs_path) is Validated) && self.paths.budget_spec(self.hs_path) == 0
    }

    /// §10.1's deadline: `effective_idle_us` after `idle.last`.
    pub(super) open(super) spec fn idle_term(&self) -> Option<u64> {
        let l = self.local_tp.max_idle_timeout;
        let p = match self.peer_tp {
            Some(t) => t.max_idle_timeout,
            None => 0u64,
        };
        if l == 0 && p == 0 {
            None
        } else {
            Some(
                spec_sat_add(
                    self.idle.last,
                    spec_max(spec_ms_to_us(spec_min_nz(l, p)), spec_sat3(self.pto_spec())),
                ),
            )
        }
    }

    /// The frame room `room_for` gives a packet of space `k` in `left` bytes.
    pub(super) open(super) spec fn room_spec(&self, k: PacketKind, left: nat) -> Option<nat> {
        let pn = self.sent(k).next_pn_spec();
        let la = self.sent(k).largest_acked_spec();
        let n: nat = if pn_len_ok(pn, la, 1) { 1 } else if pn_len_ok(pn, la, 2) { 2 } else if pn_len_ok(pn, la, 3) { 3 } else { 4 };
        let need = self.header_bytes_spec(k) + n + AEAD_TAG_LEN + 3;
        if left < need { None } else { Some((left - need) as nat) }
    }

    /// A fresh datagram's budget on the active path.
    pub(super) open(super) spec fn left_for_ack(&self) -> usize {
        let b = self.paths.budget_spec(self.paths.active_spec());
        if b > MAX_DATAGRAM { MAX_DATAGRAM } else { b as usize }
    }

    pub(super) proof fn lemma_ack_term_kept(&self, o: Connection, k: PacketKind)
        requires
            self.tx_kept(o),
            self.now == o.now,
        ensures
            self.ack_term(k) == o.ack_term(k),
    {
        self.lemma_tx_kept(o);
        assert(self.active_dcid_spec() == o.active_dcid_spec());
        assert(self.header_bytes_spec(k) == o.header_bytes_spec(k));
        assert(self.room_spec(k, o.left_for_ack() as nat) == o.room_spec(k, o.left_for_ack() as nat));
    }

    /// No space built a packet, so none has an ACK due.
    pub(super) proof fn lemma_no_packet_acks(&self, s01: Connection, s02: Connection, now: u64)
        requires
            s02.tx_kept(s01),
            self.tx_kept(s02),
            s02.now == s01.now,
            self.now == s02.now,
            later(s01.ack_term(PacketKind::Initial), now),
            later(s02.ack_term(PacketKind::Handshake), now),
            later(self.ack_term(PacketKind::OneRtt), now),
        ensures
            forall|k: PacketKind| later(#[trigger] self.ack_term(k), now),
    {
        let (i, h) = (PacketKind::Initial, PacketKind::Handshake);
        self.lemma_ack_term_kept(s02, i);
        s02.lemma_ack_term_kept(s01, i);
        self.lemma_ack_term_kept(s02, h);
        assert forall|k: PacketKind| later(#[trigger] self.ack_term(k), now) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// A due ACK of space `k` can go in a fresh datagram on the active path: `data_datagram`'s send
    /// gate and budget, `start_frames`' room.
    pub(super) open(super) spec fn ack_fits(&self, k: PacketKind) -> bool {
        let a = self.paths.active_spec();
        &&& !self.paths.mtu_failed_spec(a)
        &&& self.room_spec(k, self.left_for_ack() as nat) matches Some(r) && self.recv(k).full_ack_fits(
            self.now,
            self.local_tp.ack_delay_exponent,
            r as int,
        )
    }

    /// When space `k` owes an ACK, `RecvPns::ack_deadline` for a live space.
    pub(super) open(super) spec fn ack_term(&self, k: PacketKind) -> Option<u64> {
        let r = self.recv(k);
        let first = r.first_unacked()->0;
        let m = spec_ms_to_us(self.local_tp.max_ack_delay);
        if !self.live(k) || r.eliciting_since_ack() == 0 || !self.ack_fits(k) {
            None
        } else {
            Some(
                match k {
                    PacketKind::OneRtt => if r.eliciting_since_ack() >= 2 || r.ack_blocked() {
                        first
                    } else if first + m > u64::MAX {
                        u64::MAX
                    } else {
                        (first + m) as u64
                    },
                    _ => first,
                },
            )
        }
    }

    /// When space `k`'s PTO fires: never for a dead space, with nothing in flight, or while §8.1
    /// blocks sending (RFC 9002 §6.2.2.1).
    pub(super) open(super) spec fn pto_term(&self, k: PacketKind) -> Option<u64> {
        let s = self.sent(k).inflight_spec();
        if !self.live(k) || s.len() == 0 || self.amp_blocked_spec() {
            None
        } else {
            Some(
                crate::recovery::sat_add(
                    s.last().time,
                    self.recovery.pto_us_spec(k, self.peer_mad_spec()),
                ),
            )
        }
    }

    /// The budgeted chain's recovery (`rs`) by its view: SpecConn's `rs` (tools/sc_conn_view.py maps it there).
    pub open(super) spec fn rs_view(&self) -> Option<crate::api_spec::conn_api::SpecRecovery> {
        match self.rs {
            Some(r) => Some(r.view()),
            None => None,
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
    //# When an ack-eliciting packet is transmitted, the sender schedules a
    //# timer for the PTO period as follows:
    //
    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2.1
    //# If
    //# no additional data can be sent, the server's PTO timer MUST NOT be
    //# armed until datagrams have been received from the client because
    //# packets sent on PTO count against the anti-amplification limit.
    /// Space `k`'s loss detection timer must run on `rs` (RFC 9002 A.8 `SetLossDetectionTimer`): Open, the space live
    /// (§6.4: keys not discarded; §6.2.1: 1-RTT only once the handshake is confirmed, `complete` at a server) and a
    /// record of it in flight in its store (`space_count` less the backlog's unprocessed records, which acknowledged or
    /// lost are out of flight), unless §8.1 blocks sending (§6.2.2.1) or the PTO already fired and its probe is owed
    /// with no loss time set (`owed_ok`; A.9: the probe goes out at the next `poll_transmit`, whose `probes_out`
    /// proves it, QC6CUT5-R1; A.8: a loss time takes precedence, so its timer runs while the probe is owed, QC6CUT5-R3).
    pub open(super) spec fn rec_due(&self, k: PacketKind) -> bool {
        &&& self.lc.phase_spec() is Open
        &&& self.rs_view() matches Some(v) && {
            &&& v.space_count[crate::api::recovery::sp(k)] > crate::api::recovery::bl_count(v, k)
            &&& v.probes_owed[crate::api::recovery::sp(k)] == 0 || (v.loss_time[crate::api::recovery::sp(k)] matches Some(
                t,
            ) && t < u64::MAX)
        }
        &&& self.live(k)
        &&& !self.amp_blocked_spec()
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
    //# The PTO period is the amount of time that a sender ought to wait for
    //# an acknowledgment of a sent packet.
    /// The deadline of space `k` on `rs` (A.8): its loss time if set, else the PTO period after its last in-flight
    /// send (`last_sent`, A.3's `time_of_last_ack_eliciting_packet`), on the active path's estimator.
    pub open(super) spec fn rec_deadline(&self, k: PacketKind) -> u64 {
        let v = self.rs_view()->0;
        match v.loss_time[crate::api::recovery::sp(k)] {
            Some(t) => t,
            None => crate::recovery::sat_add(
                v.last_sent[crate::api::recovery::sp(k)],
                crate::api::recovery::pto_period_spec(v, self.paths.active_spec(), k, self.peer_mad_spec()),
            ),
        }
    }

    /// Space `k`'s timer on `rs`, when it must run.
    pub open(super) spec fn rs_term(&self, k: PacketKind) -> Option<u64> {
        if self.rec_due(k) {
            Some(self.rec_deadline(k))
        } else {
            None
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
    //# A sender SHOULD restart its PTO timer every time an ack-eliciting
    //# packet is sent or acknowledged, or when Initial or Handshake keys are
    //# discarded (Section 4.9 of [QUIC-TLS]).
    /// QC6-CUT4 liveness (class C7): `r` is armed, no later than space `k`'s deadline, whenever `rs` has a record of `k`
    /// in flight and none of `rec_due`'s RFC exceptions holds.
    pub open spec fn rec_armed(&self, r: Option<u64>) -> bool {
        forall|k: PacketKind| #[trigger] self.rec_due(k) ==> r is Some && r->0 <= self.rec_deadline(k)
    }

    /// `r` is no later than every deadline `on_timeout` and `poll_transmit` act on, so a shell that
    /// sleeps until `r` misses none. A Closed connection has none: `lc.deadline` is stale there.
    pub open(super) spec fn timers_cover(&self, r: Option<u64>) -> bool {
        match self.lc.phase_spec() {
            Phase::Open => {
                &&& covers(r, self.idle_term())
                &&& forall|k: PacketKind| covers(r, #[trigger] self.ack_term(k))
                &&& forall|k: PacketKind| covers(r, #[trigger] self.pto_term(k))
                &&& forall|k: PacketKind| covers(r, #[trigger] self.rs_term(k))
                &&& forall|q: PathId|
                    #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> covers(
                        r,
                        Some(expiry(self.paths.path(q), self.pto_spec())),
                    )
            },
            Phase::Closing | Phase::Draining => {
                &&& covers(r, self.lc.deadline_spec())
                &&& forall|q: PathId|
                    #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> covers(
                        r,
                        Some(expiry(self.paths.path(q), self.pto_spec())),
                    )
            },
            Phase::Closed => r is None,
        }
    }

    /// Every validation's deadline is where it was: what a Closing send leaves.
    pub(super) open(super) spec fn expiries_kept(&self, o: Connection) -> bool {
        &&& self.crypto_same(o)
        &&& self.paths.ids() == o.paths.ids()
        &&& self.recovery == o.recovery
        &&& self.rs_view() == o.rs_view()
        &&& self.peer_tp == o.peer_tp
        &&& forall|q: PathId|
            (#[trigger] self.paths.path(q)).challenge == o.paths.path(q).challenge && self.paths.path(q).owed
                == o.paths.path(q).owed
    }

    /// What the timer terms read, other than `paths` and `lc`, and the clock.
    pub(super) open(super) spec fn clocks_kept(&self, o: Connection) -> bool {
        &&& self.now == o.now
        &&& self.idle == o.idle
        &&& self.local_tp == o.local_tp
        &&& self.peer_tp == o.peer_tp
        &&& self.hs_path == o.hs_path
        &&& self.recovery == o.recovery
        &&& self.sent_i == o.sent_i
        &&& self.sent_h == o.sent_h
        &&& self.sent_1 == o.sent_1        &&& self.rs == o.rs
    }

    /// What a send leaves alone among what the timer terms read, and the Initial CRYPTO stream.
    pub(super) open(super) spec fn tx_fixed(&self, o: Connection) -> bool {
        &&& self.crypto_same(o)
        &&& self.idle == o.idle
        &&& self.local_tp == o.local_tp
        &&& self.peer_tp == o.peer_tp
        &&& self.hs_path == o.hs_path
        &&& self.recovery == o.recovery
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.complete == o.complete
        &&& self.paths == o.paths
        &&& self.lc == o.lc
        &&& self.rs_view() == o.rs_view()
    }

    /// A send from `o` at `t` left each timer on `rs` as it was, stopped it, or moved it after `t` (a PTO period after
    /// a send at `t`, or saturated).
    pub(super) open(super) spec fn rs_tx_later(&self, o: Connection, t: u64) -> bool {
        forall|k: PacketKind|
            #[trigger] self.rs_term(k) == o.rs_term(k) || self.rs_term(k) is None || t < self.rs_term(k)->0
                || self.rs_term(k) == Some(u64::MAX)
    }

    /// A send from `o` at `t` moved a timer only to a start at or after `t`, and left the
    /// CRYPTO streams alone (`crypto_same`).
    #[verifier::opaque]
    pub(super) open(super) spec fn tx_timers(&self, o: Connection, t: u64) -> bool {
        &&& self.crypto_same(o)
        &&& self.lc.phase_spec() is Closed || {
            &&& self.lc.phase_spec() == o.lc.phase_spec()
            &&& self.paths.ids() == o.paths.ids()
            &&& self.local_tp == o.local_tp
            &&& self.peer_tp == o.peer_tp
            &&& self.hs_path == o.hs_path
            &&& self.recovery == o.recovery
            &&& self.live_i == o.live_i
            &&& self.live_h == o.live_h
            &&& self.complete == o.complete
            &&& self.idle.last == o.idle.last || t <= self.idle.last
            &&& forall|k: PacketKind|
                #[trigger] self.sent(k).inflight_spec() == o.sent(k).inflight_spec() || (self.sent(k).inflight_spec().len() > 0
                    && t <= self.sent(k).inflight_spec().last().time)
            &&& o.amp_blocked_spec() ==> self.amp_blocked_spec()
            &&& self.rs_tx_later(o, t)
            // QC6CUT6-R6: a send moves no RTT estimate or backoff, so not the PTO.
            &&& self.pto_spec() == o.pto_spec()
            &&& forall|q: PathId|
                #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> o.paths.has(q) && (self.paths.path(q).challenge
                    == o.paths.path(q).challenge && timed(o.paths.path(q)) || t <= self.paths.path(q).challenge.unwrap().1)
        }
    }

    pub(super) proof fn lemma_tx_trans(&self, m: Connection, o: Connection, t: u64)
        requires
            self.tx_timers(m, t),
            m.tx_timers(o, t),
        ensures
            self.tx_timers(o, t),
    {
        reveal(Connection::tx_timers);
        if !(self.lc.phase_spec() is Closed) {
            assert forall|k: PacketKind|
                #[trigger] self.sent(k).inflight_spec() == o.sent(k).inflight_spec() || (self.sent(k).inflight_spec().len() > 0
                    && t <= self.sent(k).inflight_spec().last().time) by {
                assert(self.sent(k).inflight_spec() == m.sent(k).inflight_spec() || (self.sent(k).inflight_spec().len() > 0
                    && t <= self.sent(k).inflight_spec().last().time));
                assert(m.sent(k).inflight_spec() == o.sent(k).inflight_spec() || (m.sent(k).inflight_spec().len() > 0
                    && t <= m.sent(k).inflight_spec().last().time));
            }
            assert forall|q: PathId|
                #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies o.paths.has(q) && (self.paths.path(q).challenge
                    == o.paths.path(q).challenge && timed(o.paths.path(q)) || t <= self.paths.path(q).challenge.unwrap().1) by {
                assert(m.paths.has(q));
                if self.paths.path(q).challenge == m.paths.path(q).challenge && timed(m.paths.path(q)) {
                    assert(m.paths.has(q) && timed(m.paths.path(q)));
                }
            }
        }
    }

    pub(super) proof fn lemma_tx_closed(&self, o: Connection, t: u64)
        requires
            self.lc.phase_spec() is Closed,
            self.crypto_same(o),
        ensures
            self.tx_timers(o, t),
    {
        reveal(Connection::tx_timers);
    }

    pub(super) proof fn lemma_tx_crypto(&self, o: Connection, t: u64)
        requires
            self.tx_timers(o, t),
        ensures
            self.crypto_kept(o),
            drained_kept(*self, o),
    {
        reveal(Connection::tx_timers);
    }

    pub(super) proof fn lemma_tx_phase(&self, o: Connection, t: u64)
        requires
            self.tx_timers(o, t),
        ensures
            self.lc.phase_spec() == o.lc.phase_spec() || self.lc.phase_spec() is Closed,
    {
        reveal(Connection::tx_timers);
    }

    /// `commit_record`'s step: space `k` gained a record stamped `now`, and the idle timer may have restarted.
    pub(super) proof fn lemma_tx_recorded(&self, o: Connection, k: PacketKind, g: SentPacket, now: u64)
        requires
            self.crypto_same(o),
            self.lc == o.lc,
            self.paths == o.paths,
            self.local_tp == o.local_tp,
            self.peer_tp == o.peer_tp,
            self.hs_path == o.hs_path,
            self.recovery == o.recovery,
            self.live_i == o.live_i,
            self.live_h == o.live_h,
            self.complete == o.complete,
            self.rs_view() == o.rs_view(),
            self.idle.last == o.idle.last || now <= self.idle.last,
            g.time == now,
            self.sent(k).inflight_spec() == o.sent(k).inflight_spec().push(g),
            forall|j: PacketKind| j != k ==> #[trigger] self.sent(j) == o.sent(j),
        ensures
            self.tx_timers(o, now),
    {
        reveal(Connection::tx_timers);
        assert forall|j: PacketKind|
            #[trigger] self.sent(j).inflight_spec() == o.sent(j).inflight_spec() || (self.sent(j).inflight_spec().len() > 0
                && now <= self.sent(j).inflight_spec().last().time) by {
            if j == k {
                assert(o.sent(k).inflight_spec().push(g).last() == g);
            }
        }
    }

    /// QC6-CUT5: a send recorded on `rs` at `t >= now` (`commit_record_b`) moved no timer to `now` or before: space
    /// `k`'s deadline is its loss time, which a record already held (`lt_ok`), or the PTO period after `t`.
    pub(super) proof fn lemma_sent_timers(
        &self,
        o: Connection,
        k: PacketKind,
        now: u64,
        pn: u64,
        t: u64,
        q: PathId,
        size: u64,
        probe: bool,
    )
        requires
            o.wf(),
            o.rs is Some,
            self.rs is Some,
            *self == (Connection { rs: self.rs, pend: self.pend, idle: self.idle, ..o }),
            self.idle.last == o.idle.last || now <= self.idle.last,
            now <= t,
            crate::api::recovery::rec_step_sent(o.rs_view()->0, self.rs_view()->0, k, pn, t, q, size, true, probe),
        ensures
            self.tx_timers(o, now),
    {
        reveal(Connection::tx_timers);
        reveal(parts::wf_pn);
        assert(o.wf_pn());
        let (v0, v1) = (o.rs_view()->0, self.rs_view()->0);
        // QC6CUT6-R6: a send moves no RTT estimate or backoff.
        assert(v1.rtt == v0.rtt && v1.pto_count == v0.pto_count);
        lemma_pto_max_same(v0, v1, o.paths.ids(), o.peer_mad_spec());
        o.rs->0.lemma_wf();
        assert(lt_ok(o.rs->0));
        assert forall|j: PacketKind|
            #[trigger] self.rs_term(j) == o.rs_term(j) || self.rs_term(j) is None || now < self.rs_term(j)->0
                || self.rs_term(j) == Some(u64::MAX) by {
            let x = crate::api::recovery::sp(j);
            if crate::api::recovery::sp(j) != crate::api::recovery::sp(k) {
                assert(v1.space_count[x] == v0.space_count[x]);
                assert(v1.probes_owed[x] == v0.probes_owed[x]);
                assert(v1.last_sent[x] == v0.last_sent[x]);
            } else if self.rec_due(j) {
                assert(j == k) by {
                    match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                }
                match v1.loss_time[x] {
                    Some(lt) => {
                        if lt < u64::MAX {
                            // A loss time is a held record's: `o`'s timer ran to it already.
                            assert(o.rs->0.store(k).ents().len() > 0);
                            assert(crate::rec_link::store_link(v0, k, crate::sent_store::recs_view(o.rs->0.store(k).ents())));
                            assert(crate::sent_store::recs_view(o.rs->0.store(k).ents()).len() == o.rs->0.store(k).ents().len());
                            assert(o.rec_due(k));
                        }
                    },
                    None => {
                        let a = self.paths.active_spec();
                        let mad = self.peer_mad_spec();
                        lemma_pto_pos(v1, a, k, mad);
                    },
                }
            }
        }
    }

    /// Collecting frames moved no timer.
    pub(super) proof fn lemma_tx_kept_timers(&self, o: Connection, t: u64)
        requires
            self.tx_kept(o),
        ensures
            self.tx_timers(o, t),
    {
        reveal(Connection::tx_timers);
        self.lemma_tx_kept(o);
    }

    /// Nothing that a timer reads moved.
    pub(super) proof fn lemma_tx_same(&self, o: Connection, t: u64)
        requires
            self.tx_fixed(o),
            forall|k: PacketKind| #[trigger] self.sent(k).inflight_spec() == o.sent(k).inflight_spec(),
        ensures
            self.tx_timers(o, t),
    {
        reveal(Connection::tx_timers);
    }

    pub(super) proof fn lemma_tx_later(&self, o: Connection, t: u64, now: u64)
        requires
            o.wf(),
            o.lc.phase_spec() is Open,
            self.tx_timers(o, t),
            o.timers_later(now),
            now <= t,
            now < u64::MAX,
        ensures
            self.timers_later(now),
    {
        reveal(Connection::tx_timers);
        if self.lc.phase_spec() is Open {
            assert(self.pto_spec() == o.pto_spec());
            self.recovery.lemma_pto_pos(PacketKind::OneRtt, self.peer_mad_spec());
            o.lemma_pto_spec_pos();
            assert(later(self.idle_term(), now));
            assert forall|k: PacketKind| later(#[trigger] self.pto_term(k), now) by {
                assert(later(o.pto_term(k), now));
                self.recovery.lemma_pto_pos(k, self.peer_mad_spec());
                assert(self.live(k) == o.live(k)) by {
                    match k {
                        PacketKind::Initial => {},
                        PacketKind::Handshake => {},
                        PacketKind::OneRtt => {},
                    }
                }
                assert(self.sent(k).inflight_spec() == o.sent(k).inflight_spec() || (self.sent(k).inflight_spec().len() > 0
                    && t <= self.sent(k).inflight_spec().last().time));
            }
            assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), now) by {
                assert(later(o.rs_term(k), now));
            }
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies now < expiry(self.paths.path(q), self.pto_spec()) by {
                assert(o.paths.has(q));
                if self.paths.path(q).challenge == o.paths.path(q).challenge && timed(o.paths.path(q)) {
                    assert(o.paths.has(q) && timed(o.paths.path(q)));
                    assert(now < expiry(o.paths.path(q), o.pto_spec()));
                }
            }
        }
    }

    /// Every timer but the ACKs' is later than `now`: what `on_timeout(now, ..)` leaves.
    pub open(super) spec fn timers_later(&self, now: u64) -> bool {
        match self.lc.phase_spec() {
            Phase::Open => {
                &&& later(self.idle_term(), now)
                &&& forall|k: PacketKind| later(#[trigger] self.pto_term(k), now)
                &&& forall|k: PacketKind| later(#[trigger] self.rs_term(k), now)
                &&& forall|q: PathId|
                    #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> now < expiry(
                        self.paths.path(q),
                        self.pto_spec(),
                    )
            },
            Phase::Closing | Phase::Draining => {
                &&& later(self.lc.deadline_spec(), now)
                &&& forall|q: PathId|
                    #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> now < expiry(
                        self.paths.path(q),
                        self.pto_spec(),
                    )
            },
            Phase::Closed => true,
        }
    }

    /// The clock `now()` reads.
    pub open(super) spec fn now_spec(&self) -> u64 {
        self.now
    }

    /// From `o`, the clock has not gone back, and every timer `o` had later than a `t` up to its
    /// clock still is: what a call between `on_timeout` and the `poll_transmit` loop must keep.
    /// Also the CRYPTO streams and completion unchanged, and no reopening, which every fn that
    /// keeps this keeps too (`lemma_keeps_crypto`).
    pub open(super) spec fn keeps_later(&self, o: Connection) -> bool {
        &&& o.now <= self.now
        &&& forall|t: u64| t < u64::MAX && t <= o.now && #[trigger] o.timers_later(t) ==> self.timers_later(t)
        &&& self.crypto_same(o)
        &&& self.lc.phase_spec() is Open ==> o.lc.phase_spec() is Open
        // Nothing received: the STREAM backlog does not grow (D13).
        &&& self.rx_measure() <= o.rx_measure()
    }

    pub proof fn lemma_keeps_crypto(&self, o: Connection)
        requires
            self.keeps_later(o),
        ensures
            self.rx_measure() <= o.rx_measure(),
            self.crypto_kept(o),
            drained_kept(*self, o),
            self.phase_spec() is Open ==> o.phase_spec() is Open,
            self.live(PacketKind::OneRtt) == o.live(PacketKind::OneRtt),
    {
    }

    pub proof fn lemma_keeps_refl(&self)
        ensures
            self.keeps_later(*self),
    {
    }

    pub proof fn lemma_keeps_trans(&self, m: Connection, o: Connection)
        requires
            self.keeps_later(m),
            m.keeps_later(o),
        ensures
            self.keeps_later(o),
    {
        assert forall|t: u64| t < u64::MAX && t <= o.now && #[trigger] o.timers_later(t) implies self.timers_later(t) by {
            assert(m.timers_later(t));
        }
    }

    pub proof fn lemma_keeps_now(&self, o: Connection)
        requires
            self.keeps_later(o),
        ensures
            o.now_spec() <= self.now_spec(),
    {
    }

    pub proof fn lemma_keeps_elim(&self, o: Connection, t: u64)
        requires
            self.keeps_later(o),
            t < u64::MAX,
            t <= o.now_spec(),
            o.timers_later(t),
        ensures
            self.timers_later(t),
    {
    }

    /// Only `streams`, `events`, `cid_updates` and `tokens_registered` moved, and no timer reads
    /// them.
    pub(super) proof fn lemma_keeps_streams(&self, o: Connection)
        requires
            *self == (Connection {
                streams: self.streams,
                events: self.events,
                cid_updates: self.cid_updates,
                tokens_registered: self.tokens_registered,
                add_mark: self.add_mark,
                od_add: self.od_add,
                ..o
            }),
            self.rx_measure() <= o.rx_measure(),
        ensures
            self.keeps_later(o),
    {
        assert forall|t: u64| t < u64::MAX && t <= o.now && #[trigger] o.timers_later(t) implies self.timers_later(t) by {
            assert(self.pto_spec() == o.pto_spec());
            if self.lc.phase_spec() is Open {
                assert(self.idle_term() == o.idle_term());
                assert forall|k: PacketKind| later(#[trigger] self.pto_term(k), t) by {
                    assert(self.pto_term(k) == o.pto_term(k));
                    assert(later(o.pto_term(k), t));
                }
                assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), t) by {
                    assert(self.rs_term(k) == o.rs_term(k));
                    assert(later(o.rs_term(k), t));
                }
            }
        }
    }

    /// Every path `o` had is still here, its amplification trace only extended: the §8.1 counts
    /// of a datagram are never undone by what processing its packets does.
    pub(super) open(super) spec fn amp_grew(&self, o: Connection) -> bool {
        forall|q: PathId| #[trigger] o.paths.has(q) ==> {
            &&& self.paths.has(q)
            &&& o.paths.amp_trace(q).len() <= self.paths.amp_trace(q).len()
            &&& forall|i: int|
                0 <= i < o.paths.amp_trace(q).len() ==> #[trigger] self.paths.amp_trace(q)[i]
                    == o.paths.amp_trace(q)[i]
        }
    }

    /// `amp_grew` composes.
    pub(super) proof fn lemma_grew_trans(&self, m: Connection, o: Connection)
        requires
            self.amp_grew(m),
            m.amp_grew(o),
        ensures
            self.amp_grew(o),
    {
        assert forall|q: PathId| #[trigger] o.paths.has(q) implies {
            &&& self.paths.has(q)
            &&& o.paths.amp_trace(q).len() <= self.paths.amp_trace(q).len()
            &&& forall|i: int|
                0 <= i < o.paths.amp_trace(q).len() ==> #[trigger] self.paths.amp_trace(q)[i]
                    == o.paths.amp_trace(q)[i]
        } by {
            assert(m.paths.has(q));
            assert forall|i: int| 0 <= i < o.paths.amp_trace(q).len() implies #[trigger] self.paths.amp_trace(q)[i]
                == o.paths.amp_trace(q)[i] by {
                assert(m.paths.amp_trace(q)[i] == o.paths.amp_trace(q)[i]);
            }
        }
    }

    /// `o`'s paths are all here with their traces unchanged.
    pub(super) proof fn lemma_grew_same(&self, o: Connection)
        requires
            forall|q: PathId| #[trigger] o.paths.has(q) ==> self.paths.has(q) && self.paths.amp_trace(q)
                == o.paths.amp_trace(q),
        ensures
            self.amp_grew(o),
    {
    }

    /// Every ACK timer is later than `now`: what draining `poll_transmit` leaves.
    pub open(super) spec fn acks_later(&self, now: u64) -> bool {
        self.lc.phase_spec() is Open ==> forall|k: PacketKind| later(#[trigger] self.ack_term(k), now)
    }

    /// `self` is `o` with PTOs fired: what `pto_term`, `idle_term` and the paths' expiries read, other
    /// than the `sent`s and a larger `pto_count`, is the same.
    pub(super) proof fn lemma_pto_later(&self, o: Connection, k: PacketKind, t: u64)
        requires
            self.sent(k).inflight_spec() == o.sent(k).inflight_spec(),
            self.live(k) == o.live(k),
            self.paths == o.paths,
            self.hs_path == o.hs_path,
            self.peer_tp == o.peer_tp,
            o.recovery.pto_count_spec() <= self.recovery.pto_count_spec(),
            later(o.pto_term(k), t),
        ensures
            later(self.pto_term(k), t),
    {
        o.recovery.lemma_pto_grows(self.recovery, k, o.peer_mad_spec());
    }

    /// `pto_spec`'s inputs from `o` (QC6CUT6-R6): the peer's max_ack_delay, the paths, each path's RTT estimate on
    /// `rs` as they were, and the backoffs no lower (a PTO fired).
    pub(super) open(super) spec fn pto_grown(&self, o: Connection) -> bool {
        &&& self.peer_tp == o.peer_tp
        &&& self.paths.ids() == o.paths.ids()
        &&& o.recovery.pto_count_spec() <= self.recovery.pto_count_spec()
        &&& match (self.rs_view(), o.rs_view()) {
            (Some(v), Some(w)) => w.pto_count <= v.pto_count && forall|q: PathId| #[trigger] o.paths.ids().contains(q)
                ==> v.rtt[q].smoothed == w.rtt[q].smoothed && v.rtt[q].var == w.rtt[q].var,
            (None, None) => true,
            _ => false,
        }
    }

    pub(super) proof fn lemma_pto_spec_grows(&self, o: Connection)
        requires
            self.pto_grown(o),
        ensures
            o.pto_spec() <= self.pto_spec(),
    {
        o.recovery.lemma_pto_grows(self.recovery, PacketKind::OneRtt, o.peer_mad_spec());
        if self.rs is Some {
            lemma_pto_max_grows(o.rs->0.view(), self.rs->0.view(), o.paths.ids(), o.peer_mad_spec());
        }
    }

    /// Open after step 6: the terms step 2, `fail_paths` and `fire_ptos` left later than `t` still are.
    pub(super) proof fn lemma_after_timeout(&self, s3: Connection, s2: Connection, s5: Connection, t: u64, pto0: u64)
        requires
            self.lc.phase_spec() is Open,
            self.lc == s3.lc,
            self.frames_kept(s3),
            self.paths == s3.paths,
            self.clocks_kept(s3),
            forall|k: PacketKind| later(#[trigger] s3.pto_term(k), t),
            forall|k: PacketKind| later(#[trigger] s3.rs_term(k), t),
            s3.lc == s5.lc,
            s3.paths == s5.paths,
            s3.idle == s2.idle,
            s3.local_tp == s2.local_tp,
            s3.peer_tp == s2.peer_tp,
            s3.pto_grown(s2),
            s2.lc.phase_spec() is Open ==> later(s2.idle_term(), t),
            s5.lc == s2.lc || s5.lc.phase_spec() is Closed,
            pto0 == s2.pto_spec(),
            forall|q: PathId| #[trigger] s5.paths.has(q) && timed(s5.paths.path(q)) ==> t < expiry(s5.paths.path(q), pto0),
        ensures
            self.timers_later(t),
    {
        assert(self.pto_grown(s2));
        self.lemma_pto_spec_grows(s2);
        assert(later(self.idle_term(), t));
        assert forall|k: PacketKind| later(#[trigger] self.pto_term(k), t) by {
            assert(later(s3.pto_term(k), t));
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), t) by {
            assert(later(s3.rs_term(k), t));
            assert(self.live(k) == s3.live(k)) by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
        assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies t < expiry(self.paths.path(q), self.pto_spec()) by {
            assert(s5.paths.has(q));
            assert(t < expiry(self.paths.path(q), pto0));
        }
    }

    pub(super) proof fn lemma_timers_weaken(&self, t: u64, now: u64)
        requires
            now <= t,
            self.timers_later(t),
        ensures
            self.timers_later(now),
    {
        if self.lc.phase_spec() is Open {
            assert forall|k: PacketKind| later(#[trigger] self.pto_term(k), now) by {
                assert(later(self.pto_term(k), t));
            }
            assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), now) by {
                assert(later(self.rs_term(k), t));
            }
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies now < expiry(self.paths.path(q), self.pto_spec()) by {
                assert(t < expiry(self.paths.path(q), self.pto_spec()));
            }
        } else if !(self.lc.phase_spec() is Closed) {
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies now < expiry(self.paths.path(q), self.pto_spec()) by {
                assert(t < expiry(self.paths.path(q), self.pto_spec()));
            }
        }
    }

    /// What `on_timeout(now, ..)` guarantees of `self`, from `o`.
    pub open(super) spec fn timed_out(&self, o: Connection, now: u64) -> bool {
        // P15 (§9.3.2, §14.2), in every phase: the active path's challenge expired, so the active path
        // is usable.
        &&& expired(o.paths.path(o.paths.active_spec()), now, o.pto_spec()) ==> usable(
            self.paths.path(self.paths.active_spec()),
        ) || self.lc.phase_spec() is Closed
        // §10.1.
        &&& o.lc.phase_spec() is Open && o.idle_term() is Some && now >= o.idle_term()->0 ==> !(
        self.lc.phase_spec() is Open)
        // §10.2.
        &&& (o.lc.phase_spec() is Closing || o.lc.phase_spec() is Draining) && o.lc.deadline_spec() is Some
            && now >= o.lc.deadline_spec()->0 ==> self.lc.phase_spec() is Closed
    }

    #[verifier::spinoff_prover]
    pub(super) fn idle_deadline(&self) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r == self.idle_term(),
    {
        let peer = match &self.peer_tp {
            Some(t) => Some(t.max_idle_timeout),
            None => None,
        };
        match effective_idle_us(self.local_tp.max_idle_timeout, peer, self.pto()) {
            Some(e) => Some(self.idle.deadline(e)),
            None => None,
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn ack_deadline_of(&self, k: PacketKind) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r == self.ack_term(k),
    {
        proof { reveal(parts::wf_parts); }
        if !self.is_live(k) {
            return None;
        }
        let q = self.paths.active();
        proof {
            self.paths.lemma_wf();
        }
        // An ACK that `data_datagram` cannot place keeps no deadline, or a shell sleeping until it
        // would spin. Only a receive or a change of active path changes that; `next_timeout` is
        // read again after both.
        if self.paths.mtu_failed(q) {
            return None;
        }
        let b = self.paths.budget(q);
        let left = if b > MAX_DATAGRAM as u64 { MAX_DATAGRAM } else { b as usize };
        let room = match self.room_for(k, left) {
            Some(r) => r,
            None => return None,
        };
        // A full ACK only grows with the clock (the ACK Delay field), so one that does not fit now
        // stays unplaceable until the budget changes.
        match self.recv_ref(k).build_ack(self.now, self.local_tp.ack_delay_exponent, room) {
            Some(a) => if a.ranges.len() + 1 != self.recv_ref(k).range_len() {
                return None;
            },
            None => return None,
        }
        self.recv_ref(k).ack_deadline(ms_to_us(self.local_tp.max_ack_delay))
    }

    #[verifier::spinoff_prover]
    pub(super) fn pto_deadline_of(&self, k: PacketKind) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r == self.pto_term(k),
    {
        proof { reveal(parts::wf_parts); }
        if !self.is_live(k) {
            return None;
        }
        let h = self.hs_path;
        let blocked = !matches!(self.paths.state(h), PathState::Validated) && self.paths.budget(h) == 0;
        self.recovery.pto_deadline(k, self.sent_ref(k).last_sent_time(), self.peer_mad(), blocked)
    }

    /// Space `k`'s timer on `rs` (`rs_term`), on no budget.
    #[verifier::spinoff_prover]
    pub(super) fn rs_deadline_of(&self, k: PacketKind) -> (r: Option<u64>)
        requires
            self.wf(),
            self.lc.phase_spec() is Open,
        ensures
            r == self.rs_term(k),
    {
        proof { reveal(parts::wf_parts); reveal(parts::wf_pn); }
        if !self.is_live(k) {
            return None;
        }
        let h = self.hs_path;
        if !matches!(self.paths.state(h), PathState::Validated) && self.paths.budget(h) == 0 {
            return None;
        }
        match &self.rs {
            None => None,
            Some(r) => {
                let a = self.paths.active();
                proof {
                    self.paths.lemma_wf();
                    r.lemma_wf();
                    assert(self.paths.ids().contains(a));
                    assert(r.view().cc.contains_key(a));
                }
                r.timer_core(k, a, self.peer_mad())
            },
        }
    }

    /// The earliest deadline of an Open connection.
    #[verifier::spinoff_prover]
    pub(super) fn open_timeout(&self) -> (r: Option<u64>)
        requires
            self.wf(),
            self.lc.phase_spec() is Open,
        ensures
            self.timers_cover(r),
            forall|now: u64| #[trigger] self.timers_later(now) && self.acks_later(now) ==> later(r, now),
            self.rec_armed(r),
    {
        proof { reveal(parts::wf_parts); }
        let m0 = self.idle_deadline();
        let m1 = earlier(m0, self.ack_deadline_of(PacketKind::Initial));
        let m2 = earlier(m1, self.ack_deadline_of(PacketKind::Handshake));
        let m3 = earlier(m2, self.ack_deadline_of(PacketKind::OneRtt));
        let m4 = earlier(m3, self.pto_deadline_of(PacketKind::Initial));
        let m5 = earlier(m4, self.pto_deadline_of(PacketKind::Handshake));
        let m6 = earlier(m5, self.pto_deadline_of(PacketKind::OneRtt));
        //= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
        //# This timer SHOULD be set as described in Section 6.2.1 of
        //# [QUIC-RECOVERY] and MUST NOT be more aggressive.
        let r6 = earlier(m6, self.rs_deadline_of(PacketKind::Initial));
        let r7 = earlier(r6, self.rs_deadline_of(PacketKind::Handshake));
        let r8 = earlier(r7, self.rs_deadline_of(PacketKind::OneRtt));
        let pd = self.paths.deadline(self.pto());
        let m7 = earlier(r8, pd);
        proof {
            lemma_covers_chain(m7, r8, r7);
            lemma_covers_chain(m7, r7, r6);
            lemma_covers_chain(m7, r6, m6);
            lemma_covers_chain(m7, m6, m5);
            lemma_covers_chain(m7, m5, m4);
            lemma_covers_chain(m7, m4, m3);
            lemma_covers_chain(m7, m3, m2);
            lemma_covers_chain(m7, m2, m1);
            lemma_covers_chain(m7, m1, m0);
            assert(covers(m7, self.idle_term()));
            assert forall|k: PacketKind| covers(m7, #[trigger] self.ack_term(k)) by {
                match k {
                    PacketKind::Initial => lemma_covers_chain(m7, m1, self.ack_term(k)),
                    PacketKind::Handshake => lemma_covers_chain(m7, m2, self.ack_term(k)),
                    PacketKind::OneRtt => lemma_covers_chain(m7, m3, self.ack_term(k)),
                }
            }
            assert forall|k: PacketKind| covers(m7, #[trigger] self.pto_term(k)) by {
                match k {
                    PacketKind::Initial => lemma_covers_chain(m7, m4, self.pto_term(k)),
                    PacketKind::Handshake => lemma_covers_chain(m7, m5, self.pto_term(k)),
                    PacketKind::OneRtt => lemma_covers_chain(m7, m6, self.pto_term(k)),
                }
            }
            assert forall|k: PacketKind| covers(m7, #[trigger] self.rs_term(k)) by {
                match k {
                    PacketKind::Initial => lemma_covers_chain(m7, r6, self.rs_term(k)),
                    PacketKind::Handshake => lemma_covers_chain(m7, r7, self.rs_term(k)),
                    PacketKind::OneRtt => lemma_covers_chain(m7, r8, self.rs_term(k)),
                }
            }
            assert(self.rec_armed(m7)) by {
                assert forall|k: PacketKind| #[trigger] self.rec_due(k) implies m7 is Some && m7->0 <= self.rec_deadline(k) by {
                    assert(covers(m7, self.rs_term(k)));
                }
            }
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies covers(
                m7,
                Some(expiry(self.paths.path(q), self.pto_spec())),
            ) by {
                assert(pd is Some);
                assert(pd->0 <= expiry(self.paths.path(q), self.pto_spec()));
            }
            assert forall|now: u64| #[trigger] self.timers_later(now) && self.acks_later(now) implies later(m7, now) by {
                assert(later(self.ack_term(PacketKind::Initial), now));
                assert(later(self.ack_term(PacketKind::Handshake), now));
                assert(later(self.ack_term(PacketKind::OneRtt), now));
                assert(later(self.pto_term(PacketKind::Initial), now));
                assert(later(self.pto_term(PacketKind::Handshake), now));
                assert(later(self.pto_term(PacketKind::OneRtt), now));
                assert(later(self.rs_term(PacketKind::Initial), now));
                assert(later(self.rs_term(PacketKind::Handshake), now));
                assert(later(self.rs_term(PacketKind::OneRtt), now));
                if let Some(d) = pd {
                    let q = choose|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) && d == expiry(self.paths.path(q), self.pto_spec());
                    assert(self.paths.has(q) && timed(self.paths.path(q)));
                }
            }
        }
        m7
    }

    /// When to call `on_timeout` next. None once Closed, or if no timer runs.
    #[verifier::spinoff_prover]
    pub fn next_timeout(&self) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            self.timers_cover(r),
            forall|now: u64| #[trigger] self.timers_later(now) && self.acks_later(now) ==> later(r, now),
            self.rec_armed(r),
    {
        match self.lc.phase() {
            Phase::Closed => None,
            Phase::Closing | Phase::Draining => self.close_timeout(),
            Phase::Open => self.open_timeout(),
        }
    }

    /// The earliest deadline of a Closing or Draining connection: its own, or a validation's, which
    /// `on_timeout` acts on until Closed (§9.3.2).
    #[verifier::spinoff_prover]
    pub(super) fn close_timeout(&self) -> (r: Option<u64>)
        requires
            self.wf(),
            self.lc.phase_spec() is Closing || self.lc.phase_spec() is Draining,
        ensures
            self.timers_cover(r),
            forall|now: u64| #[trigger] self.timers_later(now) && self.acks_later(now) ==> later(r, now),
    {
        proof { reveal(parts::wf_parts); }
        let pd = self.paths.deadline(self.pto());
        let r = earlier(self.lc.deadline(), pd);
        proof {
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies covers(
                r,
                Some(expiry(self.paths.path(q), self.pto_spec())),
            ) by {
                assert(pd is Some);
                assert(pd->0 <= expiry(self.paths.path(q), self.pto_spec()));
            }
            assert forall|now: u64| #[trigger] self.timers_later(now) && self.acks_later(now) implies later(r, now) by {
                if let Some(d) = pd {
                    let q = choose|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) && d == expiry(self.paths.path(q), self.pto_spec());
                    assert(self.paths.has(q) && timed(self.paths.path(q)));
                }
            }
        }
        r
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
    //# Upon detecting losses, a sender MUST take appropriate congestion
    //# control action.
    /// Space `k`'s PTO fired: everything in flight is lost (the placeholder, recovery.rs), its frames
    /// are requeued, and the space owes a probe (E8).
    #[verifier::spinoff_prover]
    pub(super) fn fire_pto(&mut self, k: PacketKind, now: u64)
        requires
            old(self).wf(),
        ensures
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).idle == old(self).idle,
            final(self).local_tp == old(self).local_tp,
            final(self).peer_tp == old(self).peer_tp,
            final(self).hs_path == old(self).hs_path,
            final(self).sent(k).inflight_spec().len() == 0,
            forall|j: PacketKind| j != k ==> #[trigger] final(self).sent(j) == old(self).sent(j),
            old(self).recovery.pto_count_spec() <= final(self).recovery.pto_count_spec(),
            final(self).now == old(self).now,
            final(self).budgeted() == old(self).budgeted(),
    {
        let ghost base = pend_of(old(self).pend@, k);
        let lost = self.pto_drain(k, now);
        let ghost s1 = *self;
        proof {
            assert(pend_of(self.pend@, k) == msum(base, rec_pieces(lost@)));
        }
        self.lose_records(k, &lost, Ghost(base));
        proof {
            lemma_pend_kept(old(self).pend@, self.pend@, k);
        }
        self.pto_mark(k);
    }

    /// `fire_pto`'s and `fire_pto_b`'s drain: space `k`'s records leave the mirror for `pend` (D10 (b)), and the
    /// pre-cutover recovery counts the loss; nothing else changes (split for the rlimit).
    fn pto_drain(&mut self, k: PacketKind, now: u64) -> (lost: Vec<SentPacket>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            lost@ == old(self).sent(k).inflight_spec(),
            *final(self) == (Connection { sent_i: final(self).sent_i, sent_h: final(self).sent_h, sent_1: final(self).sent_1, pend: final(self).pend, recovery: final(self).recovery, ..*old(self) }),
            k != PacketKind::Initial ==> final(self).sent_i == old(self).sent_i,
            k != PacketKind::Handshake ==> final(self).sent_h == old(self).sent_h,
            k != PacketKind::OneRtt ==> final(self).sent_1 == old(self).sent_1,
            final(self).sent(k).inflight_spec().len() == 0,
            final(self).pend@ == pend_with(old(self).pend@, k, msum(pend_of(old(self).pend@, k), rec_pieces(lost@))),
            final(self).recovery.pto_count_spec() == old(self).recovery.pto_count_spec(),
    {
        // Draining keeps every next packet number, so `wf_pn`'s log clauses hold by argument equality.
        hide(pns_ok);
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
        let mut lost: Vec<SentPacket> = Vec::new();
        match k {
            PacketKind::Initial => self.sent_i.drain_inflight(&mut lost),
            PacketKind::Handshake => self.sent_h.drain_inflight(&mut lost),
            PacketKind::OneRtt => self.sent_1.drain_inflight(&mut lost),
        }
        // D10 (b): the drained records' pieces join `pend`, to leave it frame by frame below.
        let ghost base = pend_of(old(self).pend@, k);
        let ghost np = pend_with(old(self).pend@, k, msum(base, rec_pieces(lost@)));
        proof {
            assert(lost@ =~= old(self).sent(k).inflight_spec());
            assert(self.sent(k).inflight_spec() =~= Seq::<SentPacket>::empty());
            lemma_pend_end(Seq::<SpecFrame>::empty(), lost@, base);
            Connection::lemma_take_conn(*old(self), *self, k, lost@, np);
        }
        self.pend = Ghost(np);
        self.recovery.on_packets_lost(k, lost.len(), now);
        lost
    }

    /// `fire_pto`'s records: each one's frames lost (split from it for the rlimit, as `lose_records_b`).
    #[verifier::spinoff_prover]
    fn lose_records(&mut self, k: PacketKind, lost: &Vec<SentPacket>, Ghost(base): Ghost<Multiset<PieceKey>>)
        requires
            old(self).wf(),
            pend_of(old(self).pend@, k) == msum(base, rec_pieces(lost@)),
        ensures
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).crypto_same(*old(self)),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            pend_of(final(self).pend@, k) == base,
            pend_kept_but(old(self).pend@, final(self).pend@, k),
    {
        let ghost s0 = *old(self);
        let ghost s1 = *self;
        let mut i: usize = 0;
        proof {
            assert(lost@.subrange(0, lost@.len() as int) =~= lost@);
        }
        while i < lost.len()
            invariant
                i <= lost@.len(),
                self.wf(),
                self.frames_kept_np(s0),
                self.crypto_same(s0),
                self.paths == s0.paths,
                self.lc == s0.lc,
                self.clocks_kept(s1),
                pend_of(self.pend@, k) == msum(base, rec_pieces(lost@.subrange(i as int, lost@.len() as int))),
                pend_kept_but(s0.pend@, self.pend@, k),
            decreases lost@.len() - i,
        {
            let frames = lost[i].frames.as_slice();
            let ghost fv = frames_view(frames@);
            let ghost rest = msum(base, rec_pieces(lost@.subrange(i as int + 1, lost@.len() as int)));
            proof {
                lemma_pend_rec_step(lost@, i as int, base);
                assert(fv.subrange(0, fv.len() as int) =~= fv);
            }
            let mut j: usize = 0;
            while j < frames.len()
                invariant
                    j <= frames@.len(),
                    fv == frames_view(frames@),
                    self.wf(),
                    self.frames_kept_np(s0),
                    self.crypto_same(s0),
                    self.paths == s0.paths,
                    self.lc == s0.lc,
                    self.clocks_kept(s1),
                    pend_of(self.pend@, k) == msum(frame_pieces(fv.subrange(j as int, fv.len() as int)), rest),
                    pend_kept_but(s0.pend@, self.pend@, k),
                decreases frames@.len() - j,
            {
                    proof {
                    lemma_pend_step(fv, j as int, rest);
                    assert(fv[j as int] == frames@[j as int]@);
                }
                self.on_lost_frame(k, &frames[j]);
                j += 1;
            }
            proof {
                lemma_pend_end(fv, Seq::<SentPacket>::empty(), rest);
            }
            i += 1;
        }
        proof {
            lemma_pend_end(Seq::<SpecFrame>::empty(), lost@, base);
            lemma_pend_kept(s0.pend@, self.pend@, k);
            assert(lost@.subrange(lost@.len() as int, lost@.len() as int) =~= Seq::<SentPacket>::empty());
        }
    }

    /// A PTO fired in space `k` (RFC 9002 §6.2.4): the pre-cutover recovery's backoff and the space's probe flag; nothing
    /// else changes (split from `fire_pto` and `fire_pto_b` for the rlimit).
    fn pto_mark(&mut self, k: PacketKind)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            *final(self) == (Connection { recovery: final(self).recovery, probe_i: final(self).probe_i, probe_h: final(self).probe_h, probe_1: final(self).probe_1, ..*old(self) }),
            old(self).recovery.pto_count_spec() <= final(self).recovery.pto_count_spec(),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            self.recovery.lemma_wf();
        }
        self.recovery.on_pto_fired();
        match k {
            PacketKind::Initial => self.probe_i = true,
            PacketKind::Handshake => self.probe_h = true,
            PacketKind::OneRtt => self.probe_1 = true,
        }
    }

    /// Whether space `k`'s PTO has fired by `now`.
    #[verifier::spinoff_prover]
    pub(super) fn pto_passed(&self, k: PacketKind, now: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            !r ==> later(self.pto_term(k), now),
            r ==> self.pto_term(k) is Some,
    {
        match self.pto_deadline_of(k) {
            Some(d) => now >= d,
            None => false,
        }
    }

    /// Fires every space whose PTO passed: one left due would wake the shell again at `t`. Each
    /// firing lengthens the PTO, so a space it did not fire stays later than `t`.
    #[verifier::spinoff_prover]
    pub(super) fn fire_ptos(&mut self, t: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).idle == old(self).idle,
            final(self).local_tp == old(self).local_tp,
            final(self).peer_tp == old(self).peer_tp,
            final(self).hs_path == old(self).hs_path,
            old(self).recovery.pto_count_spec() <= final(self).recovery.pto_count_spec(),
            forall|k: PacketKind| later(#[trigger] final(self).pto_term(k), t),
            final(self).now == old(self).now,
            final(self).budgeted() == old(self).budgeted(),
    {
        let ghost s0 = *self;
        let i = PacketKind::Initial;
        let h = PacketKind::Handshake;
        let o = PacketKind::OneRtt;
        if self.pto_passed(i, t) {
            self.fire_pto(i, t);
        }
        let ghost s1 = *self;
        proof {
            assert(later(s1.pto_term(i), t));
        }
        if self.pto_passed(h, t) {
            self.fire_pto(h, t);
        }
        let ghost s2 = *self;
        proof {
            assert(later(s2.pto_term(h), t));
            self.lemma_pto_later(s1, i, t);
        }
        if self.pto_passed(o, t) {
            self.fire_pto(o, t);
        }
        proof {
            assert(later(self.pto_term(o), t));
            self.lemma_pto_later(s2, i, t);
            self.lemma_pto_later(s2, h, t);
            assert forall|k: PacketKind| later(#[trigger] self.pto_term(k), t) by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
    }

    /// Abandons every expired validation, and says whether the active path's was one. Only `paths`
    /// changes.
    #[verifier::spinoff_prover]
    pub(super) fn expire_paths(&mut self, now: u64, pto0: u64) -> (active_failed: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            expired(old(self).paths.path(old(self).paths.active_spec()), now, pto0) ==> active_failed,
            forall|q: PathId|
                #[trigger] final(self).paths.has(q) && timed(final(self).paths.path(q)) ==> now < expiry(
                    final(self).paths.path(q),
                    pto0,
                ),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s = *self;
        let a = self.paths.active();
        let mut active_failed = false;
        loop
            invariant
                self.wf(),
                self.frames_kept(s),
                *self == (Connection { paths: self.paths, ..s }),
                self.paths.active_spec() == a,
                a == s.paths.active_spec(),
                !active_failed ==> self.paths.path(a) == s.paths.path(a),
            ensures
                self.wf(),
                self.frames_kept(s),
                *self == (Connection { paths: self.paths, ..s }),
                self.paths.active_spec() == a,
                expired(s.paths.path(a), now, pto0) ==> active_failed,
                forall|q: PathId|
                    #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> now < expiry(
                        self.paths.path(q),
                        pto0,
                    ),
            decreases self.paths.timed_count(),
        {
            proof { reveal(parts::wf_parts); }
            let ghost s1 = *self;
            proof {
                s1.paths.lemma_wf();
            }
            //= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
            //# This timer SHOULD be set as described in Section 6.2.1 of
            //# [QUIC-RECOVERY] and MUST NOT be more aggressive.
            match self.paths.on_timeout(now, pto0) {
                None => {
                    proof {
                        assert(s1.paths.has(a));
                    }
                    break;
                },
                Some(f) => {
                    proof {
                        self.lemma_path_edit(s1, f);
                        self.lemma_dcids_same(s1, f);
                        assert(s1.paths.has(s1.hs_path));
                    }
                    if f == a {
                        active_failed = true;
                    }
                },
            }
        }
        active_failed
    }

    /// `fall_back`'s fresh DCID for `v` leaves no path on a retired CID: `wf` again (split from
    /// `fall_back` for the rlimit).
    pub(super) proof fn lemma_fresh_wf(&self, s0: Connection, v: PathId)
        requires
            forall|q: PathId| #[trigger] s0.paths.has(q) ==> s0.not_stale(q),
            self.wf_rest(),
            self.dcids_weak(),
            kept(s0.paths, self.paths, v),
            forall|x: Seq<u8>| #[trigger]
                peer_has_cid(self.peer_cids.entries(), x) == peer_has_cid(s0.peer_cids.entries(), x),
            self.not_stale(v),
        ensures
            self.wf(),
    {
        assert forall|q: PathId| #[trigger] self.paths.has(q) implies self.not_stale(q) by {
            if q != v {
                assert(s0.paths.has(q));
                assert(s0.not_stale(q));
                if let Some(c) = self.paths.path(q).dcid {
                    assert(peer_has_cid(s0.peer_cids.entries(), c));
                    assert(peer_has_cid(self.peer_cids.entries(), c));
                }
            }
        }
        self.lemma_wf_of_weak();
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
    //# To protect the connection from failing due to such a spurious
    //# migration, an endpoint MUST revert to using the last validated peer
    //# address when validation of a new peer address fails.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
    //# If an endpoint has no state about the last validated peer address, it
    //# MUST close the connection silently by discarding all connection
    //# state.
    // Both in every phase but Closed (`on_timeout`); `next_timeout` wakes for them in Closing and
    // Draining too.
    // Only two validated paths are remembered, so after 0→1→2 with both 1 and 2 failing the connection closes although 0
    // might still work (liveness only): carryover sc-cf-validated-history.
    /// The active path is no longer usable: back to the last validated one, which `Paths::wf` makes
    /// usable. It takes an unused CID if it has lost its own, so `wf_dcids` holds; with none left,
    /// or no such path, the connection closes silently.
    #[verifier::spinoff_prover]
    pub(super) fn fall_back(&mut self)
        requires
            old(self).wf(),
        ensures
            // The frame (G2).
            Connection::moved_paths(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).frames_kept(*old(self)),
            final(self).lc == old(self).lc || final(self).lc.phase_spec() is Closed,
            usable(final(self).paths.path(final(self).paths.active_spec())) || final(self).lc.phase_spec() is Closed,
            final(self).clocks_kept(*old(self)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && timed(final(self).paths.path(q)) ==> timed(old(self).paths.path(q)) && final(self).paths.path(q).challenge == old(self).paths.path(q).challenge,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(Connection::moved_paths); reveal(Connection::moved_dcid); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
        }
        let v = match self.paths.last_validated() {
            Some(v) => v,
            None => {
                self.lc.close_silently();
                let ghost cs = *self;
                self.bury_streams();
                proof {
                    Connection::lemma_streams_conn(cs, *self);
                }
                return;
            },
        };
        self.fall_back_to(v);
    }

    /// A silent close with the streams buried (split from `fall_back_to` and `timeout_phase` for the rlimit): no
    /// connection ID is left for the validated path (RFC 9000 §9.3.2), or the idle timeout expired (§10.1).
    #[verifier::spinoff_prover]
    pub(super) fn close_bury(&mut self)
        requires
            old(self).wf(),
        ensures
            Connection::moved_paths(*old(self), *final(self)),
            Connection::moved_phase(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).frames_kept(*old(self)),
            final(self).lc.phase_spec() is Closed,
            final(self).paths == old(self).paths,
            final(self).clocks_kept(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(Connection::moved_paths); reveal(Connection::moved_phase); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        self.lc.close_silently();
        let ghost cs = *self;
        self.bury_streams();
        proof {
            Connection::lemma_streams_conn(cs, *self);
        }
    }

    /// `fall_back`'s second half (split from it for the rlimit): the validated path `v` becomes the active one.
    #[verifier::spinoff_prover]
    pub(super) fn fall_back_to(&mut self, v: PathId)
        requires
            old(self).wf(),
            old(self).paths.last_validated_spec() == Some(v),
        ensures
            // The frame (G2).
            Connection::moved_paths(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).frames_kept(*old(self)),
            final(self).lc == old(self).lc || final(self).lc.phase_spec() is Closed,
            usable(final(self).paths.path(final(self).paths.active_spec())) || final(self).lc.phase_spec() is Closed,
            final(self).clocks_kept(*old(self)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && timed(final(self).paths.path(q)) ==> timed(old(self).paths.path(q)) && final(self).paths.path(q).challenge == old(self).paths.path(q).challenge,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        // `fresh_dcid`'s `peer_used_kept` is never read here; unopened, its quantifier stays out.
        hide(Connection::peer_used_kept);
        proof { reveal(Connection::moved_paths); reveal(Connection::moved_dcid); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
        }
        if self.paths.dcid(v).is_none() {
            proof {
                self.lemma_weak_of_wf();
            }
            let ghost s0 = *self;
            if !self.fresh_dcid(v) {
                proof { assert(*self == s0); }
                self.close_bury();
                return;
            }
            proof {
                self.lemma_fresh_wf(s0, v);
            }
        }
        let ghost s1 = *self;
        self.paths.set_active(v);
        proof {
            self.lemma_active_set(s1, v);
        }
    }

    /// Steps 1 and 2: the closing, draining and idle deadlines.
    #[verifier::spinoff_prover]
    pub(super) fn timeout_phase(&mut self, t: u64)
        requires
            old(self).wf(),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            // The frame (G2).
            Connection::moved_phase(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).frames_kept(*old(self)),
            final(self).paths == old(self).paths,
            final(self).clocks_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            final(self).lc == old(self).lc || final(self).lc.phase_spec() is Closed,
            final(self).lc.phase_spec() is Open ==> later(final(self).idle_term(), t),
            !(final(self).lc.phase_spec() is Open) ==> final(self).lc.phase_spec() is Closed || later(final(self).lc.deadline_spec(), t),
            (old(self).lc.phase_spec() is Closing || old(self).lc.phase_spec() is Draining) && (old(self).lc.deadline_spec() matches Some(d) && t >= d) ==> final(self).lc.phase_spec() is Closed,
            old(self).lc.phase_spec() is Open && old(self).idle_term() is Some && t >= old(self).idle_term()->0 ==> !(final(self).lc.phase_spec() is Open),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(Connection::moved_phase); reveal(Connection::moved_dcid); }
        // Step 1: the closing and draining deadlines.
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        self.lc.on_timeout(t);
        if !matches!(self.lc.phase(), Phase::Open) {
            let ghost cs = *self;
            self.bury_streams();
            proof {
                Connection::lemma_streams_conn(cs, *self);
            }
        }
        // Step 2.
        //= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
        //# To avoid excessively small idle timeout periods, endpoints MUST
        //# increase the idle timeout period to be at least three times the
        //# current Probe Timeout (PTO).
        if matches!(self.lc.phase(), Phase::Open) {
            if let Some(d) = self.idle_deadline() {
                if t >= d {
                    self.close_bury();
                }
            }
        }
        proof {
        }
    }

    /// Steps 4 and 5.
    #[verifier::spinoff_prover]
    pub(super) fn fail_paths(&mut self, t: u64, pto0: u64)
        requires
            old(self).wf(),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            // The frame (G2).
            Connection::moved_paths(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).frames_kept(*old(self)),
            final(self).clocks_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            final(self).lc == old(self).lc || final(self).lc.phase_spec() is Closed,
            expired(old(self).paths.path(old(self).paths.active_spec()), t, pto0) ==> usable(
                final(self).paths.path(final(self).paths.active_spec()),
            ) || final(self).lc.phase_spec() is Closed,
            forall|q: PathId|
                #[trigger] final(self).paths.has(q) && timed(final(self).paths.path(q)) ==> t < expiry(
                    final(self).paths.path(q),
                    pto0,
                ),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(Connection::moved_paths); reveal(Connection::moved_dcid); }
        proof { reveal(parts::wf_parts); }
        let active_failed = self.expire_paths(t, pto0);
        let ghost s4 = *self;
        proof {
            self.paths.lemma_wf();
        }
        let a = self.paths.active();
        if active_failed && (!matches!(self.paths.state(a), PathState::Validated) || self.paths.mtu_failed(a)) {
            self.fall_back();
        }
        proof {
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies t < expiry(self.paths.path(q), pto0) by {
                assert(s4.paths.has(q));
                assert(timed(s4.paths.path(q)));
            }
        }
    }

    /// The timers `next_timeout` named. The clock never goes back, so a late or early `now` is safe.
    pub fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN])
        requires
            // QC6CUT4-R2: the pre-cutover chain runs only on a connection without `rs` (as QC6CUT2-R4).
            !old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
        ensures
            Self::on_timeout_ensures(*old(self), *final(self), now, rand),
            final(self).budgeted() == old(self).budgeted(),
    {
        self.on_timeout_body(now, rand)
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_timeout_body(&mut self, now: u64, rand: &[u8; RAND_LEN])
        requires
            // QC6CUT4-R2: the pre-cutover chain runs only on a connection without `rs` (as QC6CUT2-R4).
            !old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).timed_out(*old(self), now),
            final(self).timers_later(now),
            now <= final(self).now_spec(),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).budgeted() == old(self).budgeted(),
    {
        let ghost o = *self;
        if now > self.now {
            self.now = now;
        }
        let t = self.now;
        let pto0 = self.pto();
        self.timeout_phase(t);
        let ghost s2 = *self;
        // Steps 4 and 5, in every phase but Closed: §9.3.2 has no exception by state, and
        // `next_timeout` wakes at the earliest validation deadline in Closing and Draining too. A
        // revert in Closing moves the repeated CONNECTION_CLOSE to the validated address (it goes on
        // the active path, within its §8.1 budget and the closing byte cap); the silent close
        // outranks §10.2's SHOULD NOT on ending the closing or draining state early.
        if !matches!(self.lc.phase(), Phase::Closed) {
            self.fail_paths(t, pto0);
        }
        let ghost s5 = *self;
        // Step 3: every live space whose PTO passed.
        if matches!(self.lc.phase(), Phase::Open) {
            self.fire_ptos(t);
            let ghost s3 = *self;
            // Step 6.
            self.issue_cids(rand);
            proof {
                assert forall|k: PacketKind| later(#[trigger] s3.rs_term(k), t) by {}
                self.lemma_after_timeout(s3, s2, s5, t, pto0);
            }
        }
        proof {
            if self.lc.phase_spec() is Closing || self.lc.phase_spec() is Draining {
                assert(self.pto_spec() == pto0);
                assert(s2.lc == self.lc);
            }
            self.lemma_timers_weaken(t, now);
        }
    }

    /// What 3e's shell relies on: after `on_timeout(now)` and a `poll_transmit` loop to None, every
    /// timer is later than `now`, so sleeping until `next_timeout` cannot spin. Never called: its
    /// contract is the proof, from the three public contracts alone. That the loop ends is not
    /// proved, so it stops at `cap` as the shell does, and says nothing then.
    #[verifier::spinoff_prover]
    #[allow(dead_code)]
    pub(super) fn settled_later(&mut self, now: u64, rand: &[u8; RAND_LEN], cap: usize) -> (r: Option<Option<u64>>)
        requires
            // QC6CUT4-R2: the pre-cutover chain runs only on a connection without `rs` (as QC6CUT2-R4).
            !old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            now < u64::MAX,
        ensures
            r matches Some(t) ==> later(t, now),
    {
        self.on_timeout_body(now, rand);
        let mut i: usize = 0;
        while i < cap
            invariant
                !self.budgeted(),
                self.wf(),
                self.settled(),
                now < u64::MAX,
                self.timers_later(now),
            decreases cap - i,
        {
            if self.poll_transmit_body(now).is_none() {
                return Some(self.next_timeout());
            }
            i += 1;
        }
        None
    }
}

// ---- The budget forms (FD-7 lanes pipeline/quictls, L-PQ): twins of the timeout chain above.
/// The PTO's loss of the records `s`: a unit per record and per frame, and a frame's sending-part update
/// (`on_lost_frame_b`). Output-sensitive, reached only without `rs` (the pre-cutover chain, which QC-6b deletes).
pub open spec fn c_lost(s: Seq<SentPacket>) -> nat {
    s.len() + (1 + c_ack_part()) * rec_frames(s)
}

/// `fire_ptos_b`'s bound: every space's records in flight lost (none on the budgeted chain, `lemma_ptos_none`).
pub open spec fn c_ptos(c: Connection) -> nat {
    c_lost(c.sent(PacketKind::Initial).inflight_spec()) + c_lost(c.sent(PacketKind::Handshake).inflight_spec()) + c_lost(
        c.sent(PacketKind::OneRtt).inflight_spec(),
    )
}

/// `on_timeout_b`'s bound: the timer's work on `rs`, a constant (rule 7). QC6-CUT5: the mirrors hold no record on the
/// budgeted chain (QC6CUT4-R5), so the old PTO path loses none (`lemma_ptos_none`).
pub open spec fn c_timeout() -> nat {
    c_rs_timeout()
}

/// `lost_record_b`'s room for one frame.
proof fn lemma_frame_room(b0: nat, u: nat, cp: nat, j: nat, fl: nat)
    requires
        b0 >= (1 + cp) * fl,
        b0 - u <= (1 + cp) * j,
        j < fl,
    ensures
        u >= 1 + cp,
{
    assert((1 + cp) * fl >= (1 + cp) * j + (1 + cp)) by (nonlinear_arith)
        requires
            j + 1 <= fl,
    ;
}

/// `lost_record_b`'s spend after one frame.
proof fn lemma_frame_step(b0: nat, u0: nat, u1: nat, cp: nat, j: nat)
    requires
        b0 - u0 <= (1 + cp) * j,
        u0 - u1 <= 1 + cp,
    ensures
        b0 - u1 <= (1 + cp) * (j + 1),
{
    assert((1 + cp) * (j + 1) == (1 + cp) * j + (1 + cp)) by (nonlinear_arith);
}

/// `fire_pto_b`'s room for record `i`'s `fl` frames, after its tick.
proof fn lemma_lost_rec_fits(b0: nat, u: nat, n: nat, i: nat, cp: nat, tot: nat, fi: nat, fl: nat)
    requires
        b0 >= n + (1 + cp) * tot,
        b0 - u <= i + 1 + (1 + cp) * fi,
        i < n,
        fi + fl <= tot,
    ensures
        u >= (1 + cp) * fl,
{
    assert((1 + cp) * tot >= (1 + cp) * fi + (1 + cp) * fl) by (nonlinear_arith)
        requires
            fi + fl <= tot,
    ;
}

/// `fire_pto_b`'s spend after record `i`'s `fl` frames.
proof fn lemma_lost_rec_done(b0: nat, u0: nat, u1: nat, i: nat, cp: nat, fi: nat, fl: nat)
    requires
        b0 - u0 <= i + 1 + (1 + cp) * fi,
        u0 - u1 <= (1 + cp) * fl,
    ensures
        b0 - u1 <= i + 1 + (1 + cp) * (fi + fl),
{
    assert((1 + cp) * (fi + fl) == (1 + cp) * fi + (1 + cp) * fl) by (nonlinear_arith);
}

/// Room for record `i`'s unit in `fire_pto_b`.
proof fn lemma_lost_rec_room(b0: nat, u: nat, n: nat, i: nat, cp: nat, tot: nat, fi: nat)
    requires
        b0 >= n + (1 + cp) * tot,
        b0 - u <= i + (1 + cp) * fi,
        i < n,
        fi <= tot,
    ensures
        u >= 1,
{
    assert((1 + cp) * fi <= (1 + cp) * tot) by (nonlinear_arith)
        requires
            fi <= tot,
    ;
}

/// QC6-CUT4: the timer's work on `rs` (RFC 9002 A.9): the path's loss delay, every space's loss pass and loss time, one
/// PTO. A constant (ruling QC6CUT4-R6, amending QC6A-R2/R5: the three spaces' passes in one call).
pub open spec fn c_rs_timeout() -> nat {
    crate::api::cost::x_rec(0) + 3 * c_rs_loss() + crate::api::cost::x_rec(0)
}

/// One space's loss pass (`on_lost_b`) and loss time (`loss_time_b`).
pub open spec fn c_rs_loss() -> nat {
    crate::sent_store::c_st_lost() + crate::sent_store::c_st_first() + 2 * crate::api::cost::x_rec(0)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.2
//# If packets sent prior to the largest acknowledged packet cannot yet
//# be declared lost, then a timer SHOULD be set for the remaining time.
/// A PTO period is at least `kGranularity` (RFC 9002 §6.2.1), so a deadline after a send is later than it.
pub proof fn lemma_pto_pos(v: crate::api_spec::conn_api::SpecRecovery, a: PathId, k: PacketKind, mad: u64)
    ensures
        crate::api::recovery::pto_period_spec(v, a, k, mad) >= crate::api::recovery::K_GRANULARITY_US,
{
    let b = crate::api::recovery::rtt_base(v.rtt[a], mad, k);
    assert(b >= crate::api::recovery::K_GRANULARITY_US);
    lemma_sat_shl_ge(b, v.pto_count as nat);
}

proof fn lemma_sat_shl_ge(b: u64, n: nat)
    ensures
        crate::recovery::sat_shl(b, n) >= b,
    decreases n,
{
    if n > 0 {
        lemma_sat_shl_ge(b, (n - 1) as nat);
    }
}

/// QC6-CUT5 (wf_pn's tie): no loss time without a record of its space in the store (RFC 9002 A.8: the loss time is
/// that of a record still in flight), so a send into an empty space never meets a stale loss time.
pub open spec fn lt_ok(r: RecSpaces) -> bool {
    forall|k: PacketKind| #[trigger] r.store(k).ents().len() == 0 ==> r.view().loss_time[crate::api::recovery::sp(k)] is None
}

/// `RecSpaces::discard_core(k)` keeps wf_pn's tie: every store's largest acknowledged, and no loss time without a
/// record (the discarded space has neither).
pub(super) proof fn lemma_discard_tie(a: RecSpaces, b: RecSpaces, k: PacketKind)
    requires
        a.wf(),
        b.others_same(a, k),
        crate::api::recovery::rec_step_discard(a.view(), b.view(), k, a.store(k).ents().len()),
        b.store(k).largest_acked_spec() == a.store(k).largest_acked_spec(),
    ensures
        lt_ok(a) ==> lt_ok(b),
        forall|k2: PacketKind| #[trigger] b.store(k2).largest_acked_spec() == a.store(k2).largest_acked_spec(),
{
    a.lemma_wf();
    assert forall|k2: PacketKind| #[trigger] b.store(k2).largest_acked_spec() == a.store(k2).largest_acked_spec() by {
        if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
            assert(b.store(k2) == a.store(k2));
        } else {
            assert(k2 == k) by {
                match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
        }
    }
    if lt_ok(a) {
        assert forall|k2: PacketKind| #[trigger] b.store(k2).ents().len() == 0 implies b.view().loss_time[
            crate::api::recovery::sp(k2)] is None by {
            if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
                assert(b.store(k2) == a.store(k2));
            }
        }
    }
}

/// Space `k`'s loss pass at `t` (A.10 `DetectAndRemoveLostPackets`) once its largest acknowledged is known, then its
/// loss time, which is then none or later than `t` (or saturated): O(log n).
pub(super) fn rs_loss_pass(r: &mut RecSpaces, k: PacketKind, t: u64, delay: u64, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(r).wf(),
        old(bud).n() >= c_rs_loss(),
    ensures
        final(r).wf(),
        crate::recovery::spaces::epochs_kept(old(r).view(), final(r).view()),
        crate::api::recovery::rec_weight(final(r).view()) <= crate::api::recovery::rec_weight(old(r).view()),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).next_pn_spec() == old(r).store(k2).next_pn_spec(),
        forall|k2: PacketKind| #[trigger] final(r).pieces(k2) == old(r).pieces(k2),
        final(r).view().space_gen == old(r).view().space_gen,
        final(r).view().cc.dom() == old(r).view().cc.dom(),
        final(r).clock() == old(r).clock(),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        final(r).view().loss_time[crate::api::recovery::sp(k)] == crate::recovery::spaces::loss_time_of(final(r).store(k), delay),
        final(r).view().loss_time[crate::api::recovery::sp(k)] matches Some(x) ==> t < x || x == u64::MAX,
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] final(r).store(k2)
            == old(r).store(k2) && final(r).view().loss_time[crate::api::recovery::sp(k2)] == old(r).view().loss_time[crate::api::recovery::sp(k2)],
        lt_ok(*old(r)) ==> lt_ok(*final(r)),
        // QC6CUT6-R6: the PTO's inputs (RFC 9002 §6.2.1) are not the loss pass's.
        final(r).view().rtt == old(r).view().rtt,
        final(r).view().pto_count == old(r).view().pto_count,
        old(bud).n() - final(bud).n() <= c_rs_loss(),
{
    let ghost r00 = *r;
    proof {
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
    }
    if r.largest_acked_core(k).is_some() {
        let ghost r0 = *r;
        r.on_lost_b(k, t, delay, Tracked(bud));
        proof {
            assert forall|k2: PacketKind| #[trigger] r.store(k2).largest_acked_spec() == r0.store(k2).largest_acked_spec()
                && r.store(k2).next_pn_spec() == r0.store(k2).next_pn_spec() by {
                if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
                    assert(r.store(k2) == r0.store(k2));
                } else {
                    assert(k2 == k) by {
                        match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                    }
                }
            }
            // The first record left was not lost at `t`, so its loss time is after `t` (or saturated).
            let la = r0.store(k).largest_acked_spec()->0;
            let n = choose|n: int|
                {
                    &&& #[trigger] crate::sent_store::lost_cut(r0.store(k).ents(), la, t, delay, n)
                    &&& r.store(k).ents() == r0.store(k).ents().skip(n)
                    &&& if n > 0 {
                        crate::api::recovery::rec_step_push(r0.view(), r.view(), k, true, crate::sent_store::recs_view(r0.store(k).ents().take(n)))
                    } else {
                        r.view() == r0.view()
                    }
                };
            r0.lemma_wf();
            r0.store(k).lemma_wf();
            if r.store(k).ents().len() > 0 {
                assert(r.store(k).ents()[0] == r0.store(k).ents()[n]);
                assert(crate::sent_store::ent_ok(r0.store(k).ents()[n], r0.store(k).next_pn_spec(), r0.store(k).t_last_spec()));
                assert(!crate::sent_store::lost_rec(r0.store(k).ents()[n].1, la, t, delay));
            }
            assert(crate::recovery::spaces::loss_time_of(r.store(k), delay) matches Some(x) ==> t < x || x == u64::MAX);
            assert(r.view().loss_time == r0.view().loss_time);
            assert(forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r.store(k2) == r0.store(k2));
        }
    }
    let ghost r1 = *r;
    proof {
        assert(crate::recovery::spaces::loss_time_of(r1.store(k), delay) matches Some(x) ==> t < x || x == u64::MAX);
        assert(r1.view().loss_time == r00.view().loss_time);
        assert(forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r1.store(k2) == r00.store(k2));
    }
    r.loss_time_b(k, delay, Tracked(bud));
    proof {
        assert(r.store(k) == r1.store(k));
        let lt = crate::recovery::spaces::loss_time_of(r1.store(k), delay);
        r1.lemma_wf();
        assert(r.view().loss_time == r1.view().loss_time.update(crate::api::recovery::sp(k), lt));
        assert(r.view().loss_time[crate::api::recovery::sp(k)] == lt);
        assert forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) implies #[trigger] r.store(k2)
            == r00.store(k2) && r.view().loss_time[crate::api::recovery::sp(k2)] == r00.view().loss_time[crate::api::recovery::sp(k2)] by {
            assert(r.store(k2) == r1.store(k2));
        }
        assert forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == 0 && lt_ok(r00)
            implies r.view().loss_time[crate::api::recovery::sp(k2)] is None by {
            if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
                assert(r.store(k2) == r00.store(k2));
            }
        }
    }
}

/// QC6CUT5-R3: space `k`'s timer may run as far as owed probes go: none owed, or a loss time set (A.8: it takes
/// precedence over the PTO). A saturated loss time (`u64::MAX`) is no time at all.
pub open spec fn owed_ok(v: crate::api_spec::conn_api::SpecRecovery, k: PacketKind) -> bool {
    let x = crate::api::recovery::sp(k);
    v.probes_owed[x] == 0 || (v.loss_time[x] matches Some(t) && t < u64::MAX)
}

/// Space `k`'s timer on recovery view `v` (`Connection::rs_term` of an Open connection whose `rs` has view `v`).
pub open spec fn rterm(v: crate::api_spec::conn_api::SpecRecovery, live: bool, blocked: bool, a: PathId, mad: u64, k: PacketKind) -> Option<u64> {
    let x = crate::api::recovery::sp(k);
    if live && !blocked && v.space_count[x] > crate::api::recovery::bl_count(v, k) && owed_ok(v, k) {
        Some(match v.loss_time[x] {
            Some(t) => t,
            None => crate::recovery::sat_add(v.last_sent[x], crate::api::recovery::pto_period_spec(v, a, k, mad)),
        })
    } else {
        None
    }
}

/// The work of `rs_timeout_b` on the recovery itself, with the spaces' liveness `li`, `lh`, `lo`, §8.1's block, the
/// active path `a` and the peer's `mad`.
fn rs_timeout_r(
    r: &mut RecSpaces,
    t: u64,
    li: bool,
    lh: bool,
    lo: bool,
    blocked: bool,
    a: PathId,
    mad: u64,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(r).wf(),
        old(r).view().cc.contains_key(a),
        old(bud).n() >= c_rs_timeout(),
    ensures
        final(r).wf(),
        crate::recovery::spaces::epochs_kept(old(r).view(), final(r).view()),
        crate::api::recovery::rec_weight(final(r).view()) <= crate::api::recovery::rec_weight(old(r).view()),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).next_pn_spec() == old(r).store(k2).next_pn_spec(),
        forall|k2: PacketKind| #[trigger] final(r).pieces(k2) == old(r).pieces(k2),
        final(r).view().space_gen == old(r).view().space_gen,
        final(r).view().cc.dom() == old(r).view().cc.dom(),
        later(rterm(final(r).view(), li, blocked, a, mad, PacketKind::Initial), t),
        later(rterm(final(r).view(), lh, blocked, a, mad, PacketKind::Handshake), t),
        later(rterm(final(r).view(), lo, blocked, a, mad, PacketKind::OneRtt), t),
        lt_ok(*old(r)) ==> lt_ok(*final(r)),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        // QC6CUT6-R6: a PTO only backs off (§6.2.1); the RTT estimates stay.
        final(r).view().rtt == old(r).view().rtt,
        old(r).view().pto_count <= final(r).view().pto_count,
        old(bud).n() - final(bud).n() <= c_rs_timeout(),
{
    proof {
        crate::api::cost::lemma_rec_cost_values();
        r.lemma_wf();
    }
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    let delay = r.rec().loss_delay(a, Tracked(bud));
    rs_loss_pass(r, i, t, delay, Tracked(bud));
    let ghost r0 = *r;
    rs_loss_pass(r, h, t, delay, Tracked(bud));
    proof {
        assert(crate::api::recovery::sp(i) != crate::api::recovery::sp(h));
        assert(r.store(i) == r0.store(i));
        assert(r.view().loss_time[crate::api::recovery::sp(i)] == r0.view().loss_time[crate::api::recovery::sp(i)]);
    }
    let ghost r1 = *r;
    rs_loss_pass(r, o, t, delay, Tracked(bud));
    let ghost v = r.view();
    proof {
        r.lemma_wf();
        // Each pass leaves the others' loss times, so after the three every loss time is none or after `t`.
        assert(crate::api::recovery::sp(i) != crate::api::recovery::sp(o));
        assert(crate::api::recovery::sp(h) != crate::api::recovery::sp(o));
        assert(r.store(i) == r1.store(i));
        assert(r.store(h) == r1.store(h));
        assert forall|k2: PacketKind| (#[trigger] v.loss_time[crate::api::recovery::sp(k2)] matches Some(x) ==> t < x || x == u64::MAX) by {
            match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
    }
    let ti = r.timer_core(i, a, mad);
    let th = r.timer_core(h, a, mad);
    let to = r.timer_core(o, a, mad);
    let ei = li && !blocked && match ti { Some(d) => d <= t, None => false };
    let eh = lh && !blocked && match th { Some(d) => d <= t, None => false };
    let eo = lo && !blocked && match to { Some(d) => d <= t, None => false };
    proof {
        assert(ei == (rterm(v, li, blocked, a, mad, i) matches Some(d) && d <= t));
        assert(eh == (rterm(v, lh, blocked, a, mad, h) matches Some(d) && d <= t));
        assert(eo == (rterm(v, lo, blocked, a, mad, o) matches Some(d) && d <= t));
    }
    let ghost rv = *r;
    if ei || eh || eo {
        let k0 = if ei { i } else if eh { h } else { o };
        r.on_pto_fired_b(k0, [ei, eh, eo], Tracked(bud));
        proof {
            assert([ei, eh, eo]@ =~= seq![ei, eh, eo]);
        }
    }
    proof {
        lemma_rterm_fired(v, r.view(), li, blocked, a, mad, i, t, ei, eh, eo, ei);
        lemma_rterm_fired(v, r.view(), lh, blocked, a, mad, h, t, ei, eh, eo, eh);
        lemma_rterm_fired(v, r.view(), lo, blocked, a, mad, o, t, ei, eh, eo, eo);
        assert(r.view().loss_time == rv.view().loss_time);
        assert forall|k2: PacketKind| #[trigger] r.store(k2) == rv.store(k2) by {}
        if lt_ok(*old(r)) {
            assert forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == 0 implies r.view().loss_time[
                crate::api::recovery::sp(k2)] is None by {
                assert(r.store(k2) == rv.store(k2));
            }
        }
    }
}

/// After the PTO step from `v` (one `rec_step_pto_fired` with `others` the expired spaces, or none): a timer later than
/// `t` stays so (the backoff only grew), and an expired one's probe is owed.
proof fn lemma_rterm_fired(
    v: crate::api_spec::conn_api::SpecRecovery,
    w: crate::api_spec::conn_api::SpecRecovery,
    live: bool,
    blocked: bool,
    a: PathId,
    mad: u64,
    k: PacketKind,
    t: u64,
    ei: bool,
    eh: bool,
    eo: bool,
    e: bool,
)
    requires
        crate::api::recovery::rec_inv(v),
        if ei || eh || eo {
            crate::api::recovery::rec_step_pto_fired(
                v,
                w,
                if ei { PacketKind::Initial } else if eh { PacketKind::Handshake } else { PacketKind::OneRtt },
                seq![ei, eh, eo],
            )
        } else {
            w == v
        },
        e == (if k is Initial { ei } else if k is Handshake { eh } else { eo }),
        e == (rterm(v, live, blocked, a, mad, k) matches Some(d) && d <= t),
        v.loss_time[crate::api::recovery::sp(k)] matches Some(x) ==> t < x || x == u64::MAX,
    ensures
        later(rterm(w, live, blocked, a, mad, k), t),
{
    let x = crate::api::recovery::sp(k);
    if ei || eh || eo {
        if e {
            assert(w.probes_owed[x] == 1);
        } else {
            assert(w.probes_owed[x] == v.probes_owed[x]);
            assert(v.pto_count <= w.pto_count);
            crate::recovery::lemma_shl_grows(
                crate::api::recovery::rtt_base(v.rtt[a], mad, k),
                v.pto_count as nat,
                w.pto_count as nat,
            );
        }
    }
}

impl Connection {
    /// `rs_term` is `rterm` of the view, for an Open connection.
    pub(super) proof fn lemma_rs_term_is(&self, k: PacketKind)
        requires
            self.lc.phase_spec() is Open,
            self.rs is Some,
        ensures
            self.rs_term(k) == rterm(self.rs->0.view(), self.live(k), self.amp_blocked_spec(), self.paths.active_spec(), self.peer_mad_spec(), k),
    {
    }

    /// RFC 9002 A.9 on `rs` at `t`: every space's loss pass, then one PTO for every space whose timer has still expired
    /// (`on_pto_fired_b` on the first, `others` for the rest: one backoff step, §6.2.1), whose probes are then owed. After
    /// it every timer on `rs` is later than `t`.
    #[verifier::spinoff_prover]
    pub(super) fn rs_timeout_b(&mut self, t: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).lc.phase_spec() is Open,
            old(bud).n() >= c_rs_timeout(),
        ensures
            final(self).wf(),
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).pto_grown(*old(self)),
            forall|k: PacketKind| later(#[trigger] final(self).rs_term(k), t),
            old(bud).n() - final(bud).n() <= c_rs_timeout(),
    {
        let ghost c0 = *self;
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
        }
        let li = self.is_live(PacketKind::Initial);
        let lh = self.is_live(PacketKind::Handshake);
        let lo = self.is_live(PacketKind::OneRtt);
        let hp = self.hs_path;
        let blocked = !matches!(self.paths.state(hp), PathState::Validated) && self.paths.budget(hp) == 0;
        let a = self.paths.active();
        let mad = self.peer_mad();
        proof {
            self.paths.lemma_wf();
            assert(self.paths.ids().contains(a));
            assert(blocked == self.amp_blocked_spec());
        }
        let mut tmp: Option<RecSpaces> = None;
        core::mem::swap(&mut self.rs, &mut tmp);
        let mut r = match tmp {
            Some(r) => r,
            None => {
                core::mem::swap(&mut self.rs, &mut tmp);
                proof {
                    assert(*self == c0);
                }
                return;
            },
        };
        proof {
            assert(r.view().cc.contains_key(a));
        }
        rs_timeout_r(&mut r, t, li, lh, lo, blocked, a, mad, Tracked(bud));
        self.rs = Some(r);
        proof {
            assert forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == self.rs->0.store(j).largest_acked_spec()
                && self.sent(j).wf() by {
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
            Connection::lemma_rs_conn(c0, *self);
            assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), t) by {
                self.lemma_rs_term_is(k);
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
    }
}

impl Connection {
    /// `fire_pto` on the budget: a unit per lost record and per frame, and each frame's update. It keeps the placeholder's
    /// PTO, which declares every record in flight lost against RFC 9002 §6.2 (a PTO sends probes and marks nothing lost);
    /// its replacement on the budgeted chain is `recovery::spaces::RecSpaces::on_pto_fired_b` (QC-6a's switch, open).
    #[verifier::spinoff_prover]
    pub(super) fn fire_pto_b(&mut self, k: PacketKind, now: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_lost(old(self).sent(k).inflight_spec()),
        ensures
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).idle == old(self).idle,
            final(self).local_tp == old(self).local_tp,
            final(self).peer_tp == old(self).peer_tp,
            final(self).hs_path == old(self).hs_path,
            final(self).sent(k).inflight_spec().len() == 0,
            forall|j: PacketKind| j != k ==> #[trigger] final(self).sent(j) == old(self).sent(j),
            old(self).recovery.pto_count_spec() <= final(self).recovery.pto_count_spec(),
            final(self).now == old(self).now,
            // Output-sensitive: none on the budgeted chain (`lemma_ptos_none`).
            old(bud).n() - final(bud).n() <= c_lost(old(self).sent(k).inflight_spec()),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        let ghost base = pend_of(old(self).pend@, k);
        let lost = self.pto_drain(k, now);
        let ghost s1 = *self;
        proof {
            assert(pend_of(self.pend@, k) == msum(base, rec_pieces(lost@)));
            assert(bud.n() >= c_lost(lost@));
        }
        self.lose_records_b(k, &lost, Ghost(base), Tracked(bud));
        proof {
            Connection::lemma_rs_kept_trans(*old(self), s1, *self);
            lemma_pend_kept(old(self).pend@, self.pend@, k);
        }
        self.pto_mark(k);
    }

    /// `fire_pto_b`'s records: each one's frames lost (split from it for the rlimit; `wf_parts` stays closed here).
    #[verifier::spinoff_prover]
    fn lose_records_b(&mut self, k: PacketKind, lost: &Vec<SentPacket>, Ghost(base): Ghost<Multiset<PieceKey>>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            pend_of(old(self).pend@, k) == msum(base, rec_pieces(lost@)),
            old(bud).n() >= c_lost(lost@),
        ensures
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).crypto_same(*old(self)),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            pend_of(final(self).pend@, k) == base,
            pend_kept_but(old(self).pend@, final(self).pend@, k),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= c_lost(lost@),
    {
        let ghost s0 = *old(self);
        let ghost s1 = *self;
        let ghost b0 = bud.n();
        let ghost cp = c_ack_part();
        let mut i: usize = 0;
        proof {
            assert(lost@.subrange(0, lost@.len() as int) =~= lost@);
            assert(lost@.take(0) =~= Seq::<SentPacket>::empty());
        }
        while i < lost.len()
            invariant
                self.budgeted() == old(self).budgeted(),
                Connection::rs_kept(*old(self), *self),
                i <= lost@.len(),
                self.wf(),
                self.frames_kept_np(s0),
                self.crypto_same(s0),
                self.paths == s0.paths,
                self.lc == s0.lc,
                self.clocks_kept(s1),
                pend_of(self.pend@, k) == msum(base, rec_pieces(lost@.subrange(i as int, lost@.len() as int))),
                pend_kept_but(s0.pend@, self.pend@, k),
                cp == c_ack_part(),
                b0 == old(bud).n(),
                b0 >= c_lost(lost@),
                b0 - bud.n() <= i + (1 + cp) * rec_frames(lost@.take(i as int)),
            decreases lost@.len() - i,
        {
            proof {
                lemma_rec_frames_le(lost@, i as int);
                lemma_lost_rec_room(b0, bud.n(), lost@.len() as nat, i as nat, cp, rec_frames(lost@),
                    rec_frames(lost@.take(i as int)));
            }
            tick(Tracked(bud), 1);
            let ghost s2 = *self;
            let frames = lost[i].frames.as_slice();
            let ghost fv = frames_view(frames@);
            let ghost rest = msum(base, rec_pieces(lost@.subrange(i as int + 1, lost@.len() as int)));
            let ghost fi = rec_frames(lost@.take(i as int));
            proof {
                lemma_pend_rec_step(lost@, i as int, base);
                assert(fv.subrange(0, fv.len() as int) =~= fv);
                lemma_rec_frames_take(lost@, i as int);
                lemma_rec_frames_le(lost@, i as int + 1);
            }
            proof {
                lemma_lost_rec_fits(b0, bud.n(), lost@.len() as nat, i as nat, cp, rec_frames(lost@), fi,
                    frames@.len() as nat);
            }
            let ghost u0 = bud.n();
            self.lost_record_b(k, frames, Ghost(rest), Tracked(bud));
            proof {
                lemma_lost_rec_done(b0, u0, bud.n(), i as nat, cp, fi, frames@.len() as nat);
                Connection::lemma_rs_kept_trans(*old(self), s2, *self);
            }
            i += 1;
        }
        proof {
            lemma_pend_end(Seq::<SpecFrame>::empty(), lost@, base);
            lemma_pend_kept(s0.pend@, self.pend@, k);
            assert(lost@.take(lost@.len() as int) =~= lost@);
            assert(lost@.subrange(lost@.len() as int, lost@.len() as int) =~= Seq::<SentPacket>::empty());
        }
    }

    /// `fire_pto_b`'s step on one drained record: its frames lost, one at a time (split from it for the rlimit, as
    /// `on_acked_record_b`).
    #[verifier::spinoff_prover]
    pub(super) fn lost_record_b(&mut self, k: PacketKind, frames: &[Frame], Ghost(rest): Ghost<Multiset<PieceKey>>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            pend_of(old(self).pend@, k) == frame_pieces(frames_view(frames@)).add(rest),
            old(bud).n() >= (1 + c_ack_part()) * frames@.len(),
        ensures
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).crypto_same(*old(self)),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, rest),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= (1 + c_ack_part()) * frames@.len(),
    {
        let ghost b0 = bud.n();
        let ghost fv = frames_view(frames@);
        let ghost cp = c_ack_part();
        let mut j: usize = 0;
        proof {
            assert(fv.subrange(0, fv.len() as int) =~= fv);
        }
        while j < frames.len()
            invariant
                self.budgeted() == old(self).budgeted(),
                Connection::rs_kept(*old(self), *self),
                j <= frames@.len(),
                fv == frames_view(frames@),
                self.wf(),
                self.frames_kept_np(*old(self)),
                self.crypto_same(*old(self)),
                self.paths == old(self).paths,
                self.lc == old(self).lc,
                self.clocks_kept(*old(self)),
                pend_of(self.pend@, k) == msum(frame_pieces(fv.subrange(j as int, fv.len() as int)), rest),
                pend_kept_but(old(self).pend@, self.pend@, k),
                cp == c_ack_part(),
                b0 == old(bud).n(),
                b0 >= (1 + cp) * frames@.len(),
                b0 - bud.n() <= (1 + cp) * j,
            decreases frames@.len() - j,
        {
            proof {
                lemma_pend_step(fv, j as int, rest);
                assert(fv[j as int] == frames@[j as int]@);
                lemma_frame_room(b0, bud.n(), cp, j as nat, frames@.len() as nat);
            }
            let ghost u0 = bud.n();
            let ghost c0 = *self;
            tick(Tracked(bud), 1);
            self.on_lost_frame_b(k, &frames[j], Tracked(bud));
            proof {
                lemma_frame_step(b0, u0, bud.n(), cp, j as nat);
                Connection::lemma_rs_kept_trans(*old(self), c0, *self);
            }
            j += 1;
        }
        proof {
            lemma_pend_end(fv, Seq::<SentPacket>::empty(), rest);
            lemma_pend_kept(old(self).pend@, self.pend@, k);
        }
    }

    /// QC6-CUT5: on the budgeted chain the mirrors hold no record (QC6CUT4-R5), so the old PTO path loses none.
    pub(super) proof fn lemma_ptos_none(&self)
        requires
            self.wf(),
            self.budgeted(),
        ensures
            c_ptos(*self) == 0,
            forall|k: PacketKind| #[trigger] self.pto_term(k) is None,
    {
        reveal(parts::wf_pn);
        assert(self.wf_pn());
        let e = Seq::<SentPacket>::empty();
        assert(rec_frames(e) == 0) by {
            reveal_with_fuel(rec_frames, 1);
        }
        assert(self.sent(PacketKind::Initial) == self.sent_i);
        assert(self.sent(PacketKind::Handshake) == self.sent_h);
        assert(self.sent(PacketKind::OneRtt) == self.sent_1);
        assert(self.sent_i.inflight_spec() =~= e);
        assert(self.sent_h.inflight_spec() =~= e);
        assert(self.sent_1.inflight_spec() =~= e);
        assert(c_lost(e) == 0);
        assert forall|k: PacketKind| #[trigger] self.pto_term(k) is None by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// `fire_ptos` on the budget: a no-op on the budgeted chain, whose mirrors hold no record (`lemma_ptos_none`).
    #[verifier::spinoff_prover]
    pub(super) fn fire_ptos_b(&mut self, t: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_ptos(*old(self)),
        ensures
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).idle == old(self).idle,
            final(self).local_tp == old(self).local_tp,
            final(self).peer_tp == old(self).peer_tp,
            final(self).hs_path == old(self).hs_path,
            old(self).recovery.pto_count_spec() <= final(self).recovery.pto_count_spec(),
            // On the budgeted chain no mirror holds a record (`lemma_ptos_none`): nothing fires.
            (forall|k: PacketKind| #[trigger] old(self).pto_term(k) is None) ==> *final(self) == *old(self),
            forall|k: PacketKind| later(#[trigger] final(self).pto_term(k), t),
            final(self).now == old(self).now,
            old(bud).n() - final(bud).n() <= c_ptos(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        let ghost s0 = *self;
        let ghost b0 = bud.n();
        let i = PacketKind::Initial;
        let h = PacketKind::Handshake;
        let o = PacketKind::OneRtt;
        if self.pto_passed(i, t) {
            self.fire_pto_b(i, t, Tracked(bud));
        }
        let ghost s1 = *self;
        proof {
            assert(later(s1.pto_term(i), t));
            assert(b0 - bud.n() <= c_lost(s0.sent(i).inflight_spec()));
            assert(s1.sent(h) == s0.sent(h));
            assert(s1.sent(o) == s0.sent(o));
        }
        if self.pto_passed(h, t) {
            self.fire_pto_b(h, t, Tracked(bud));
        }
        let ghost s2 = *self;
        proof {
            assert(later(s2.pto_term(h), t));
            self.lemma_pto_later(s1, i, t);
            assert(b0 - bud.n() <= c_lost(s0.sent(i).inflight_spec()) + c_lost(s0.sent(h).inflight_spec()));
            assert(s2.sent(o) == s0.sent(o));
        }
        if self.pto_passed(o, t) {
            self.fire_pto_b(o, t, Tracked(bud));
        }
        proof {
            assert(later(self.pto_term(o), t));
            self.lemma_pto_later(s2, i, t);
            self.lemma_pto_later(s2, h, t);
            assert forall|k: PacketKind| later(#[trigger] self.pto_term(k), t) by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
    }

    /// `on_timeout` on the budget: the timers on `rs` at a constant cost (QC6-CUT5).
    pub fn on_timeout_b(&mut self, now: u64, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            // QC6-CUT5: the budgeted chain's timer (the pre-cutover chain's is `on_timeout`).
            old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_timeout(),
        ensures
            Self::on_timeout_ensures(*old(self), *final(self), now, rand),
            old(bud).n() - final(bud).n() <= c_timeout(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2) and the streams' step (G1): kept, or closed with no event.
            crate::api_spec::conn_step::frame_on_timeout(old(self).view_spec(), final(self).view_spec()),
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            // N9: the CIDs issued are `rand`'s.
            conn_issued_by(old(self).view_spec(), final(self).view_spec(), rand_cids(rand@)),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.on_timeout_body_b(now, rand, Tracked(bud));
            proof { Connection::lemma_conn_opened(o_rk, *self); reveal(Connection::moved_timeout); }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_issued_by_fields(o_rk, *self, rand_cids(rand@)); }
        r_rk
    }

    /// Step 3 of `on_timeout_body_b`: the old records' PTOs (`fire_ptos_b`), then the timers on `rs` (`rs_timeout_b`).
    /// Split from `on_timeout_body_b` for the rlimit.
    #[verifier::spinoff_prover]
    fn ptos_rs_b(&mut self, t: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).budgeted(),
            old(self).wf(),
            old(self).lc.phase_spec() is Open,
            old(bud).n() >= c_timeout(),
        ensures
            // The frame (G2): on the budgeted chain only `rs` moves.
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).idle == old(self).idle,
            final(self).local_tp == old(self).local_tp,
            final(self).peer_tp == old(self).peer_tp,
            final(self).hs_path == old(self).hs_path,
            old(self).recovery.pto_count_spec() <= final(self).recovery.pto_count_spec(),
            final(self).pto_grown(*old(self)),
            forall|k: PacketKind| later(#[trigger] final(self).pto_term(k), t),
            forall|k: PacketKind| later(#[trigger] final(self).rs_term(k), t),
            final(self).now == old(self).now,
            old(bud).n() - final(bud).n() <= c_timeout(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        let ghost o = *self;
        proof {
            self.lemma_ptos_none();
        }
        self.fire_ptos_b(t, Tracked(bud));
        let ghost s4 = *self;
        self.rs_timeout_b(t, Tracked(bud));
        proof {
            Connection::lemma_rs_kept_trans(o, s4, *self);
            assert forall|k: PacketKind| later(#[trigger] self.pto_term(k), t) by {
                assert(self.pto_term(k) == s4.pto_term(k));
            }
        }
    }

    /// Steps 3 and 6 of `on_timeout_body_b` on an open connection: the PTOs and the timers on `rs`, then fresh CIDs.
    /// Split from `on_timeout_body_b` for the rlimit.
    #[verifier::spinoff_prover]
    fn timeout_open_b(&mut self, t: u64, rand: &[u8; RAND_LEN], pto0: u64, Ghost(s2): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).budgeted(),
            old(self).wf(),
            old(self).lc.phase_spec() is Open,
            old(bud).n() >= c_timeout(),
            Connection::moved_paths(s2, *old(self)) || *old(self) == s2,
            old(self).frames_kept(s2),
            old(self).clocks_kept(s2),
            s2.lc.phase_spec() is Open ==> later(s2.idle_term(), t),
            old(self).lc == s2.lc || old(self).lc.phase_spec() is Closed,
            pto0 == s2.pto_spec(),
            forall|q: PathId| #[trigger] old(self).paths.has(q) && timed(old(self).paths.path(q)) ==> t < expiry(old(self).paths.path(q), pto0),
        ensures
            Connection::moved_open(*old(self), *final(self)),
            final(self).now == old(self).now,
            final(self).lc == old(self).lc,
            final(self).paths == old(self).paths,
            final(self).pend == old(self).pend,
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            final(self).timers_later(t),
            old(bud).n() - final(bud).n() <= c_timeout(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        proof { reveal(Connection::moved_paths); }
        let ghost s5 = *self;
        self.ptos_rs_b(t, Tracked(bud));
        let ghost s3 = *self;
        self.issue_cids(rand);
        proof {
            reveal(Connection::moved_cids);
            reveal(Connection::moved_open);
            Connection::lemma_rs_kept_trans(s5, s3, *self);
            self.lemma_after_timeout(s3, s2, s5, t, pto0);
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_timeout_body_b(&mut self, now: u64, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            // QC6-CUT5: the budgeted chain's timer (the pre-cutover chain's is `on_timeout`).
            old(self).budgeted(),
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_timeout(),
        ensures
            // The frame (G2).
            Connection::moved_timeout(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).timed_out(*old(self), now),
            final(self).timers_later(now),
            now <= final(self).now_spec(),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            // A constant (QC6-CUT5).
            old(bud).n() - final(bud).n() <= c_timeout(),
            Connection::rs_kept(*old(self), *final(self)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        let ghost o = *self;
        if now > self.now {
            self.now = now;
        }
        let ghost s1 = *self;
        proof { assert(Connection::moved_stamp(o, s1)) by { reveal(Connection::moved_stamp); } }
        let t = self.now;
        let pto0 = self.pto();
        self.timeout_phase(t);
        let ghost s2 = *self;
        // Steps 4 and 5, as `on_timeout_body`.
        if !matches!(self.lc.phase(), Phase::Closed) {
            self.fail_paths(t, pto0);
        }
        let ghost s5 = *self;
        // Steps 3 and 6.
        if matches!(self.lc.phase(), Phase::Open) {
            self.timeout_open_b(t, rand, pto0, Ghost(s2), Tracked(bud));
            proof {
                Connection::lemma_rs_kept_trans(o, s5, *self);
            }
        }
        proof {
            if self.lc.phase_spec() is Closing || self.lc.phase_spec() is Draining {
                assert(self.pto_spec() == pto0);
                assert(s2.lc == self.lc);
            }
            self.lemma_timers_weaken(t, now);
            if !(s5.lc.phase_spec() is Open) {
                assert(Connection::moved_open(s5, *self)) by { reveal(Connection::moved_open); }
            }
            Connection::lemma_timeout_frame(o, s1, s2, s5, *self);
        }
    }
}

} // verus!
