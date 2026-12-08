//! Timers.

use super::*;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

impl Connection {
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

    /// `r` is no later than every deadline `on_timeout` and `poll_transmit` act on, so a shell that
    /// sleeps until `r` misses none. A Closed connection has none: `lc.deadline` is stale there.
    pub open(super) spec fn timers_cover(&self, r: Option<u64>) -> bool {
        match self.lc.phase_spec() {
            Phase::Open => {
                &&& covers(r, self.idle_term())
                &&& forall|k: PacketKind| covers(r, #[trigger] self.ack_term(k))
                &&& forall|k: PacketKind| covers(r, #[trigger] self.pto_term(k))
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
        &&& self.sent_1 == o.sent_1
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

    pub(super) proof fn lemma_pto_spec_grows(&self, o: Connection)
        requires
            self.peer_tp == o.peer_tp,
            o.recovery.pto_count_spec() <= self.recovery.pto_count_spec(),
        ensures
            o.pto_spec() <= self.pto_spec(),
    {
        o.recovery.lemma_pto_grows(self.recovery, PacketKind::OneRtt, o.peer_mad_spec());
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
            s3.lc == s5.lc,
            s3.paths == s5.paths,
            s3.idle == s2.idle,
            s3.local_tp == s2.local_tp,
            s3.peer_tp == s2.peer_tp,
            s2.recovery.pto_count_spec() <= s3.recovery.pto_count_spec(),
            s2.lc.phase_spec() is Open ==> later(s2.idle_term(), t),
            s5.lc == s2.lc || s5.lc.phase_spec() is Closed,
            pto0 == s2.pto_spec(),
            forall|q: PathId| #[trigger] s5.paths.has(q) && timed(s5.paths.path(q)) ==> t < expiry(s5.paths.path(q), pto0),
        ensures
            self.timers_later(t),
    {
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

    /// The earliest deadline of an Open connection.
    #[verifier::spinoff_prover]
    pub(super) fn open_timeout(&self) -> (r: Option<u64>)
        requires
            self.wf(),
            self.lc.phase_spec() is Open,
        ensures
            self.timers_cover(r),
            forall|now: u64| #[trigger] self.timers_later(now) && self.acks_later(now) ==> later(r, now),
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
        let pd = self.paths.deadline(self.pto());
        let m7 = earlier(m6, pd);
        proof {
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
    {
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
            proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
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
                proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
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
        }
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
    // ponytail: only two validated paths are remembered, so after 0→1→2 with both 1 and 2 failing we close although 0 might still work (liveness only); a longer validated history if migration chains matter.
    /// The active path is no longer usable: back to the last validated one, which `Paths::wf` makes
    /// usable. It takes an unused CID if it has lost its own, so `wf_dcids` holds; with none left,
    /// or no such path, the connection closes silently.
    #[verifier::spinoff_prover]
    pub(super) fn fall_back(&mut self)
        requires
            old(self).wf(),
        ensures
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

    /// `fall_back`'s second half (split from it for the rlimit): the validated path `v` becomes the active one.
    #[verifier::spinoff_prover]
    pub(super) fn fall_back_to(&mut self, v: PathId)
        requires
            old(self).wf(),
            old(self).paths.last_validated_spec() == Some(v),
        ensures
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
                self.lc.close_silently();
                let ghost cs = *self;
                self.bury_streams();
                proof {
                    Connection::lemma_streams_conn(cs, *self);
                }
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
                    self.lc.close_silently();
                    let ghost cs = *self;
                    self.bury_streams();
                    proof {
                        Connection::lemma_streams_conn(cs, *self);
                    }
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
            old(self).wf(),
            old(self).settled(),
        ensures
            Self::on_timeout_ensures(*old(self), *final(self), now, rand),
    {
        self.on_timeout_body(now, rand)
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_timeout_body(&mut self, now: u64, rand: &[u8; RAND_LEN])
        requires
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
/// (`on_lost_frame_b`). Interim and output-sensitive (carryover sc-lpq-loss-interim): QC-6's lazy loss removes it.
pub open spec fn c_lost(s: Seq<SentPacket>) -> nat {
    s.len() + (1 + c_ack_part()) * rec_frames(s)
}

/// `on_timeout_b`'s bound: every space's records in flight lost (interim, carryover sc-lpq-loss-interim).
pub open spec fn c_timeout(c: Connection) -> nat {
    c_lost(c.sent(PacketKind::Initial).inflight_spec()) + c_lost(c.sent(PacketKind::Handshake).inflight_spec()) + c_lost(
        c.sent(PacketKind::OneRtt).inflight_spec(),
    )
}

/// Room for record `i`'s frame `j` in `fire_pto_b`: its unit, then its update.
proof fn lemma_lost_room(b0: nat, u: nat, n: nat, i: nat, cp: nat, tot: nat, fi: nat, j: nat, fl: nat)
    requires
        b0 >= n + (1 + cp) * tot,
        b0 - u <= i + 1 + (1 + cp) * (fi + j),
        i < n,
        j < fl,
        fi + fl <= tot,
    ensures
        u >= 1 + cp,
{
    assert((1 + cp) * tot >= (1 + cp) * (fi + j) + (1 + cp)) by (nonlinear_arith)
        requires
            fi + j + 1 <= tot,
    ;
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

/// The count after record `i`'s frame `j`.
proof fn lemma_lost_step(b0: nat, u0: nat, u1: nat, i: nat, cp: nat, fi: nat, j: nat)
    requires
        b0 - u0 <= i + 1 + (1 + cp) * (fi + j),
        u0 - u1 <= 1 + cp,
    ensures
        b0 - u1 <= i + 1 + (1 + cp) * (fi + j + 1),
{
    assert((1 + cp) * (fi + j + 1) == (1 + cp) * (fi + j) + (1 + cp)) by (nonlinear_arith);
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
            // Interim, output-sensitive (carryover sc-lpq-loss-interim).
            old(bud).n() - final(bud).n() <= c_lost(old(self).sent(k).inflight_spec()),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
        let ghost b0 = bud.n();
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
        let ghost s0 = *old(self);
        let ghost s1 = *self;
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
                lost@ == old(self).sent(k).inflight_spec(),
                cp == c_ack_part(),
                b0 == old(bud).n(),
                b0 >= c_lost(lost@),
                b0 - bud.n() <= i + (1 + cp) * rec_frames(lost@.take(i as int)),
            decreases lost@.len() - i,
        {
            proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
            proof {
                lemma_rec_frames_le(lost@, i as int);
                lemma_lost_rec_room(b0, bud.n(), lost@.len() as nat, i as nat, cp, rec_frames(lost@),
                    rec_frames(lost@.take(i as int)));
            }
            tick(Tracked(bud), 1);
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
            let mut j: usize = 0;
            while j < frames.len()
                invariant
                    self.budgeted() == old(self).budgeted(),
                    Connection::rs_kept(*old(self), *self),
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
                    i < lost@.len(),
                    cp == c_ack_part(),
                    b0 >= lost@.len() + (1 + cp) * rec_frames(lost@),
                    fi + frames@.len() <= rec_frames(lost@),
                    b0 - bud.n() <= i + 1 + (1 + cp) * (fi + j),
                decreases frames@.len() - j,
            {
                proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
                proof {
                    lemma_pend_step(fv, j as int, rest);
                    assert(fv[j as int] == frames@[j as int]@);
                    lemma_lost_room(b0, bud.n(), lost@.len() as nat, i as nat, cp, rec_frames(lost@), fi, j as nat,
                        frames@.len() as nat);
                }
                let ghost u0 = bud.n();
                tick(Tracked(bud), 1);
                self.on_lost_frame_b(k, &frames[j], Tracked(bud));
                proof {
                    lemma_lost_step(b0, u0, bud.n(), i as nat, cp, fi, j as nat);
                }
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
            assert(lost@.take(lost@.len() as int) =~= lost@);
        }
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

    /// `fire_ptos` on the budget (interim, carryover sc-lpq-loss-interim).
    #[verifier::spinoff_prover]
    pub(super) fn fire_ptos_b(&mut self, t: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_timeout(*old(self)),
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
            old(bud).n() - final(bud).n() <= c_timeout(*old(self)),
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

    /// `on_timeout` on the budget: the PTOs' losses (interim and output-sensitive, carryover sc-lpq-loss-interim).
    pub fn on_timeout_b(&mut self, now: u64, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_timeout(*old(self)),
        ensures
            Self::on_timeout_ensures(*old(self), *final(self), now, rand),
            old(bud).n() - final(bud).n() <= c_timeout(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.on_timeout_body_b(now, rand, Tracked(bud))
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_timeout_body_b(&mut self, now: u64, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_timeout(*old(self)),
        ensures
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).timed_out(*old(self), now),
            final(self).timers_later(now),
            now <= final(self).now_spec(),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            // Interim, output-sensitive (carryover sc-lpq-loss-interim).
            old(bud).n() - final(bud).n() <= c_timeout(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
    {
        let ghost o = *self;
        if now > self.now {
            self.now = now;
        }
        let t = self.now;
        let pto0 = self.pto();
        self.timeout_phase(t);
        let ghost s2 = *self;
        // Steps 4 and 5, as `on_timeout_body`.
        if !matches!(self.lc.phase(), Phase::Closed) {
            self.fail_paths(t, pto0);
        }
        let ghost s5 = *self;
        proof {
            assert(c_timeout(s5) == c_timeout(o));
        }
        // Step 3: every live space whose PTO passed.
        if matches!(self.lc.phase(), Phase::Open) {
            self.fire_ptos_b(t, Tracked(bud));
            let ghost s3 = *self;
            // Step 6.
            self.issue_cids(rand);
            proof {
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
}

} // verus!
