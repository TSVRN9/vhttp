//! Timers.

use super::*;
use crate::api_spec::ld_run::*;
use crate::api::ld_timer::LdEnv;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_sent::{flying, idle_sent, sent_more};
#[cfg(verus_keep_ghost)]
use crate::api::ld_timer::*;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// Deadline `d` is at or before `t`.
fn due(d: Option<u64>, t: u64) -> (r: bool)
    ensures
        r == !later(d, t),
{
    match d {
        Some(x) => x <= t,
        None => false,
    }
}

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

    /// §8.1's limit lets no probe of space `k` out: the active path, the one a probe goes on, is not validated, and its budget
    /// leaves no byte of frames after `k`'s packet overhead, or no 1200 bytes for an Initial (§14.1). RFC 9002 §6.2.2.1: no
    /// PTO of `k` then. The room is `probe_fits`'s.
    pub open(super) spec fn pto_blocked_spec(&self, k: PacketKind) -> bool {
        &&& !(self.paths.state_spec(self.paths.active_spec()) is Validated)
        &&& !{
            &&& self.room_spec(k, self.left_for_ack() as nat) matches Some(r) && r >= 1
            &&& k is Initial ==> self.left_for_ack() >= MIN_INITIAL_DATAGRAM
        }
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

    /// The handshake's deadline, `hs_deadline` of the accept time, for the connection's life.
    pub open(super) spec fn hs_dl_spec(&self) -> u64 {
        self.hs_dl
    }

    /// When the handshake must have completed; none once it has.
    /// The redraw of a connection ID still owed, if one is armed (`redraw_at`).
    pub(super) open(super) spec fn redraw_term(&self) -> Option<u64> {
        if self.redraw_at < u64::MAX {
            Some(self.redraw_at)
        } else {
            None
        }
    }

    pub(super) open(super) spec fn hs_term(&self) -> Option<u64> {
        if self.complete {
            None
        } else {
            Some(self.hs_dl)
        }
    }

    /// The frame room `room_for` gives a packet of space `k` in `left` bytes.
    pub(super) open(super) spec fn room_spec(&self, k: PacketKind, left: nat) -> Option<nat> {
        let need = self.header_bytes_spec(k) + 4 + AEAD_TAG_LEN + 3;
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

    /// The recovery (`rs`) by its view: SpecConn's `rs` (tools/sc_conn_view.py maps it there), `Some` on every
    /// connection (QC-6b).
    pub open(super) spec fn rs_view(&self) -> Option<crate::api_spec::conn_api::SpecRecovery> {
        Some(self.rs.view())
    }

    /// The history of the recovery: SpecConn's `ld` (tools/sc_conn_view.py maps it there).
    pub open(super) spec fn ld_run(&self) -> crate::api_spec::ld_run::LdRun {
        self.rs.ld()
    }

    /// Both.
    pub open(super) spec fn rec_st(&self) -> RecSt {
        RecSt { v: self.rs.view(), ld: self.rs.ld(), active: self.paths.active_spec() }
    }

    /// What the loss detection timer reads beside `rs` (`LdEnv`): the spaces in use (§6.4: keys not discarded; §6.2.1:
    /// 1-RTT only once the handshake is confirmed, `complete` at a server), §8.1's block, the active path and the peer's
    /// `max_ack_delay`.
    pub open(super) spec fn ld_env(&self) -> crate::api::ld_timer::LdEnv {
        crate::api::ld_timer::LdEnv {
            live: seq![self.live(PacketKind::Initial), self.live(PacketKind::Handshake), self.live(PacketKind::OneRtt)],
            blocked: seq![
                self.pto_blocked_spec(PacketKind::Initial),
                self.pto_blocked_spec(PacketKind::Handshake),
                self.pto_blocked_spec(PacketKind::OneRtt),
            ],
            active: crate::api_spec::evict::path_slot(self.paths.active_spec()),
            mad: self.peer_mad_spec(),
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
    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
    //# An endpoint MUST NOT set its PTO timer for the Application Data packet
    //# number space until the handshake is confirmed.
    /// The loss detection timer of an Open connection (RFC 9002 A.8 `SetLossDetectionTimer`): one timer for all spaces, the
    /// earliest loss time of any, else the earliest PTO.
    pub open(super) spec fn ld_timer(&self) -> Option<u64> {
        match self.rs_view() {
            Some(v) => if self.lc.phase_spec() is Open {
                crate::api::ld_timer::rfc_ld_timer(v, self.ld_env())
            } else {
                None
            },
            None => None,
        }
    }

    /// Space `k`'s part of that timer (`ld_term`; `lemma_ld_terms`: the timer is the earliest part): its loss time; with
    /// no loss time set in any space, its PTO, unless §8.1 lets no probe of `k` out (§6.2.2.1) or the PTO already fired and its
    /// probe is owed (A.9: the probe goes out at the next `poll_transmit`, whose `probes_out` proves it, QC6CUT5-R1).
    pub open(super) spec fn rs_term(&self, k: PacketKind) -> Option<u64> {
        match self.rs_view() {
            Some(v) => if self.lc.phase_spec() is Open {
                crate::api::ld_timer::ld_term(v, self.ld_env(), k)
            } else {
                None
            },
            None => None,
        }
    }

    /// The loss detection timer has a part of space `k`.
    pub open(super) spec fn rec_due(&self, k: PacketKind) -> bool {
        self.rs_term(k) is Some
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
    //# The PTO period is the amount of time that a sender ought to wait for
    //# an acknowledgment of a sent packet.
    /// The deadline of space `k` on `rs` (A.8): its loss time if set, else the PTO period after its last in-flight
    /// send (`last_sent`, A.3's `time_of_last_ack_eliciting_packet`), on the active path's estimator.
    pub open(super) spec fn rec_deadline(&self, k: PacketKind) -> u64 {
        let v = self.rs_view()->0;
        match crate::api::ld_timer::rfc_loss_time(v, self.ld_env(), k) {
            Some(t) => t,
            None => crate::recovery::sat_add(
                v.last_sent[crate::api::recovery::sp(k)],
                crate::api::recovery::pto_period_spec(v, crate::api_spec::evict::path_slot(self.paths.active_spec()), k, self.peer_mad_spec()),
            ),
        }
    }

    /// Space `k` waits for an acknowledgment that a timer must back: Open, the space in use, a record of it in flight in its
    /// store (`space_count` less the backlog's unprocessed records, which acknowledged or lost are out of flight), no probe
    /// of it already owed, and §8.1 lets a probe of it out.
    pub open(super) spec fn rec_waits(&self, k: PacketKind) -> bool {
        &&& self.lc.phase_spec() is Open
        &&& self.rs_view() matches Some(v) && {
            &&& crate::api::recovery::rec_flight(v, k)
            &&& v.probes_owed[crate::api::recovery::sp(k)] == 0
        }
        &&& self.live(k)
        &&& !self.pto_blocked_spec(k)
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
    //# A sender SHOULD restart its PTO timer every time an ack-eliciting
    //# packet is sent or acknowledged, or when Initial or Handshake keys are
    //# discarded (Section 4.9 of [QUIC-TLS]).
    /// QC6-CUT4 liveness (class C7): `r` is no later than the loss detection timer, nor than any space's part of it, and is
    /// armed whenever a space waits for an acknowledgment.
    pub open spec fn rec_armed(&self, r: Option<u64>) -> bool {
        &&& covers(r, self.ld_timer())
        &&& forall|k: PacketKind| #[trigger] self.rec_due(k) ==> r is Some && r->0 <= self.rec_deadline(k)
        &&& forall|k: PacketKind| #[trigger] self.rec_waits(k) ==> r is Some
    }

    /// An Open connection's timers, the recovery's by the one loss detection timer (`ld_timer`), are later than `now`.
    pub open(super) spec fn one_ld_later(&self, now: u64) -> bool {
        &&& later(self.ld_timer(), now)
        &&& later(self.idle_term(), now)
        &&& later(self.hs_term(), now)
        &&& later(self.redraw_term(), now)
        &&& self.acks_later(now)
        &&& forall|q: PathId|
            #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> now < expiry(self.paths.path(q))
    }

    /// The other half: of the recovery, an Open connection's `r` reads the one loss detection timer only. `r` is later than
    /// any `now` that timer and the others (idle, handshake, ACKs, path validations) are later than. So while a loss time
    /// is set in any space, `r` is no space's PTO (§6.2.1's MUST NOT).
    pub open(super) spec fn ld_alone(&self, r: Option<u64>) -> bool {
        self.phase_spec() is Open ==> forall|now: u64| #[trigger] self.one_ld_later(now) ==> later(r, now)
    }

    /// The burst gate's wake-up (RFC 9002 §7.7): while the burst limit leaves an Open connection no room for a packet, a
    /// record is in flight in a live space and `r` is armed no later than its deadline, where `on_timeout` opens a new
    /// allowance. Two exceptions, each with its own event: the client's next bytes (§8.1 lets no probe out), or a probe
    /// owed, which the limit does not gate and the next `poll_transmit` sends.
    pub open spec fn burst_armed(&self, r: Option<u64>) -> bool {
        self.phase_spec() is Open && self.burst_live() && (self.rs_view() matches Some(v) && crate::api::recovery::burst_spent(v))
            ==> exists|k: PacketKind| #[trigger] self.live(k) && crate::api::recovery::rec_flight(self.rs_view()->0, k)
                && ((r is Some && r->0 <= self.rec_deadline(k)) || self.probe_owed_spec(k) || self.pto_blocked_spec(k))
    }

    /// `rec_armed` gives `burst_armed`: records are in flight in live spaces only (`wf_pn`).
    proof fn lemma_burst_armed(&self, r: Option<u64>)
        requires
            self.wf(),
            self.rec_armed(r),
        ensures
            self.burst_armed(r),
    {
        reveal(parts::wf_pn);
        reveal(crate::api::recovery::burst_ok);
        let v = self.rs.view();
        if self.phase_spec() is Open && self.burst_live() && crate::api::recovery::burst_spent(v) {
            let k = choose|k: PacketKind| #[trigger] crate::api::recovery::rec_timed(v, k, self.complete);
            self.rs.lemma_flight_store(k);
            assert(self.live(k)) by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
            let e = self.ld_env();
            lemma_ld_terms(v, e);
            if !self.probe_owed_spec(k) && !self.pto_blocked_spec(k) && !self.rec_due(k) {
                // Another space's loss time holds back `k`'s PTO: that space has a record in flight (`lt_ok`) and its
                // loss time is the timer.
                let (_, j) = rfc_loss_time_and_space(v, e).unwrap();
                assert(rfc_loss_time(v, e, j) is Some);
                assert(self.rec_due(j));
                self.rs.lemma_flight_store(j);
                assert(self.live(j)) by {
                    match j {
                        PacketKind::Initial => {},
                        PacketKind::Handshake => {},
                        PacketKind::OneRtt => {},
                    }
                }
                assert(self.live(j) && crate::api::recovery::rec_flight(v, j));
            }
        }
    }

    /// `r` is no later than every deadline `on_timeout` and `poll_transmit` act on, so a shell that
    /// sleeps until `r` misses none. A Closed connection has none: `lc.deadline` is stale there.
    pub open(super) spec fn timers_cover(&self, r: Option<u64>) -> bool {
        match self.lc.phase_spec() {
            Phase::Open => {
                &&& covers(r, self.idle_term())
                &&& covers(r, self.hs_term())
                &&& covers(r, self.redraw_term())
                &&& forall|k: PacketKind| covers(r, #[trigger] self.ack_term(k))
                &&& forall|k: PacketKind| covers(r, #[trigger] self.rs_term(k))
                &&& forall|q: PathId|
                    #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> covers(
                        r,
                        Some(expiry(self.paths.path(q))),
                    )
            },
            Phase::Closing | Phase::Draining => {
                &&& covers(r, self.lc.deadline_spec())
                &&& forall|q: PathId|
                    #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> covers(
                        r,
                        Some(expiry(self.paths.path(q))),
                    )
            },
            Phase::Closed => r is None,
        }
    }

    /// Every validation's deadline is where it was: what a Closing send leaves.
    pub(super) open(super) spec fn expiries_kept(&self, o: Connection) -> bool {
        &&& self.crypto_same(o)
        &&& self.paths.ids() == o.paths.ids()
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
        &&& self.hs_dl == o.hs_dl
        &&& self.local_tp == o.local_tp
        &&& self.peer_tp == o.peer_tp
        &&& self.hs_path == o.hs_path
        &&& self.rs == o.rs
    }

    /// What a send leaves alone among what the timer terms read, and the Initial CRYPTO stream.
    pub(super) open(super) spec fn tx_fixed(&self, o: Connection) -> bool {
        &&& self.crypto_same(o)
        &&& self.pns_keyed(o)
        &&& self.rx_log == o.rx_log
        &&& self.idle == o.idle
        &&& self.local_tp == o.local_tp
        &&& self.peer_tp == o.peer_tp
        &&& self.hs_path == o.hs_path
        &&& self.redraw_at == o.redraw_at
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.complete == o.complete
        &&& self.paths == o.paths
        &&& self.ids == o.ids
        &&& self.spin == o.spin
        &&& self.lc == o.lc
        &&& self.rs_view() == o.rs_view()
        &&& sents(self.rs.ld().steps) == sents(o.rs.ld().steps)
    }

    /// A send from `o` at `t` left each timer on `rs` as it was, stopped it, or moved it after `t` (a PTO period after
    /// a send at `t`, or saturated).
    pub(super) open(super) spec fn rs_tx_later(&self, o: Connection, t: u64) -> bool {
        forall|k: PacketKind|
            #[trigger] self.rs_term(k) == o.rs_term(k) || self.rs_term(k) is None || t < self.rs_term(k)->0
                || self.rs_term(k) == Some(u64::MAX)
    }

    /// The idle timer moved as the packets sent from `o` to `c` at `t` say (RFC 9000 §10.1).
    pub(super) open(super) spec fn idle_tx(o: Connection, c: Connection, t: u64) -> bool {
        let (a, b) = (sents(o.rs.ld().steps), sents(c.rs.ld().steps));
        &&& a.len() <= b.len()
        &&& idle_sent(o.idle, c.idle, b.len() > a.len(), t)
    }

    /// A send from `o` at `t` moved a timer only to a start at or after `t`, and left the
    /// CRYPTO streams alone (`crypto_same`).
    #[verifier::opaque]
    pub(super) open(super) spec fn tx_timers(&self, o: Connection, t: u64) -> bool {
        &&& self.crypto_same(o)
        &&& self.pns_keyed(o)
        &&& self.rx_log == o.rx_log
        &&& self.lc.phase_spec() is Closed || {
            &&& self.lc.phase_spec() == o.lc.phase_spec()
            &&& self.paths.ids() == o.paths.ids()
            &&& self.local_tp == o.local_tp
            &&& self.peer_tp == o.peer_tp
            &&& self.hs_path == o.hs_path
            &&& self.redraw_at == o.redraw_at
                &&& self.live_i == o.live_i
            &&& self.live_h == o.live_h
            &&& self.complete == o.complete
            &&& Connection::idle_tx(o, *self, t)
            &&& forall|k: PacketKind| #[trigger] o.pto_blocked_spec(k) ==> self.pto_blocked_spec(k)
            &&& self.rs_tx_later(o, t)
            // QC6CUT6-R6: a send moves no RTT estimate, so not the PTO.
            &&& self.pto_spec() == o.pto_spec()
            // RFC 9002 §7.7: a send that spends the burst allowance leaves a record in flight.
            &&& Connection::burst_kept(o, *self)
            &&& forall|q: PathId|
                #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> o.paths.has(q) && (self.paths.path(q).challenge
                    == o.paths.path(q).challenge && timed(o.paths.path(q)) || t < self.paths.path(q).challenge.unwrap().1 || self.paths.path(q).challenge.unwrap().1 == u64::MAX)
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
            assert forall|q: PathId|
                #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies o.paths.has(q) && (self.paths.path(q).challenge
                    == o.paths.path(q).challenge && timed(o.paths.path(q)) || t < self.paths.path(q).challenge.unwrap().1 || self.paths.path(q).challenge.unwrap().1 == u64::MAX) by {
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
            // `pns_same`, of a connection that is not open.
            Connection::tx_frame(o, *self),
            self.rx_log == o.rx_log,
        ensures
            self.tx_timers(o, t),
    {
        reveal(Connection::tx_frame);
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
            *self == (Connection { rs: self.rs, pend: self.pend, idle: self.idle, ..o }),
            Connection::idle_tx(o, *self, now),
            now <= t,
            // A 1-RTT packet sent before the handshake completes leaves the burst allowance room (docs/design/half-rtt.md).
            k is OneRtt ==> o.complete || !crate::api::recovery::burst_spent(self.rs_view()->0),
            crate::api::recovery::rec_step_sent(o.rs_view()->0, self.rs_view()->0, k, pn, t, q, size, true, probe),
            crypt(o.ctx_i, o.ctx_h, o.rs.ld()) ==> crypt(o.ctx_i, o.ctx_h, self.rs.ld()),
        ensures
            self.tx_timers(o, now),
    {
        reveal(Connection::tx_timers);
        reveal(parts::wf_pn);
        assert(o.wf_pn());
        let (v0, v1) = (o.rs_view()->0, self.rs_view()->0);
        // QC6CUT6-R6: a send moves no RTT estimate or backoff.
        assert(v1.rtt == v0.rtt && v1.pto_count == v0.pto_count);
        lemma_pto_max_same(v0, v1, slots(o.paths.ids()), o.peer_mad_spec());
        o.rs.lemma_wf();
        assert(crate::rec_link::store_link(v0, k, crate::sent_store::recs_view(o.rs.store(k).ents())));
        crate::api::recovery::lemma_burst_sent(v0, v1, k, pn, t, q, size, true, probe, o.complete);
        assert(lt_ok(o.rs));
        let e = self.ld_env();
        self.lemma_blocked_less(o);
        o.lemma_blocked_less(*self);
        assert(e.blocked =~= o.ld_env().blocked);
        assert(e == o.ld_env());
        lemma_sent_ld(v0, v1, e, k, now, pn, t, q, size, probe);
        assert forall|j: PacketKind|
            #[trigger] self.rs_term(j) == o.rs_term(j) || self.rs_term(j) is None || now < self.rs_term(j)->0
                || self.rs_term(j) == Some(u64::MAX) by {
            assert(ld_term(v1, e, j) == ld_term(v0, e, j) || ld_term(v1, e, j) is None || now < ld_term(v1, e, j)->0
                || ld_term(v1, e, j) == Some(u64::MAX));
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

    /// A smaller budget on the active path lets no more probes out.
    pub(super) proof fn lemma_blocked_less(&self, o: Connection)
        requires
            self.ids@.client_scid == o.ids@.client_scid,
            ({
                let (a, b) = (self.paths.active_spec(), o.paths.active_spec());
                &&& a == b
                &&& self.paths.path(a).state is Validated ==> o.paths.path(a).state is Validated
                &&& self.paths.path(a).dcid == o.paths.path(a).dcid
                &&& self.paths.path(a).budget <= o.paths.path(a).budget
            }),
        ensures
            forall|k: PacketKind| #[trigger] o.pto_blocked_spec(k) ==> self.pto_blocked_spec(k),
    {
        assert forall|k: PacketKind| #[trigger] o.pto_blocked_spec(k) implies self.pto_blocked_spec(k) by {
            assert(self.header_bytes_spec(k) == o.header_bytes_spec(k));
            assert(self.left_for_ack() <= o.left_for_ack());
        }
    }

    /// The datagram sent from `o` says how the idle timer moved.
    pub(super) proof fn lemma_tx_idle(&self, o: Connection, t: u64, r: Option<OutDatagram>, q: PathId, at: u64)
        requires
            self.tx_timers(o, t),
            !(self.lc.phase_spec() is Closed),
            r matches Some(d) ==> sent_more(sents(o.rs.ld().steps), sents(self.rs.ld().steps), d@.packets, q, at),
            r is None ==> sents(self.rs.ld().steps) == sents(o.rs.ld().steps),
        ensures
            r matches Some(d) ==> idle_sent(o.idle, self.idle, flying(d@.packets).len() > 0, t),
            r is None ==> self.idle == o.idle,
    {
        reveal(Connection::tx_timers);
        reveal(sent_more);
    }

    /// Nothing sent.
    pub(super) proof fn lemma_tx_refl(&self, t: u64)
        requires
            self.wf(),
        ensures
            self.tx_timers(*self, t),
    {
        self.lemma_tx_same(*self, t);
    }

    /// Nothing that a timer reads moved.
    pub(super) proof fn lemma_tx_same(&self, o: Connection, t: u64)
        requires
            self.tx_fixed(o),
        ensures
            self.tx_timers(o, t),
    {
        reveal(Connection::tx_timers);
        self.lemma_blocked_less(o);
    }

    pub(super) proof fn lemma_tx_burst(&self, o: Connection, t: u64)
        requires
            self.tx_timers(o, t),
        ensures
            Connection::burst_kept(o, *self),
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
            o.lemma_pto_spec_pos();
            assert(later(self.idle_term(), now));
            assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), now) by {
                assert(later(o.rs_term(k), now));
            }
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies now < expiry(self.paths.path(q)) by {
                assert(o.paths.has(q));
                if self.paths.path(q).challenge == o.paths.path(q).challenge && timed(o.paths.path(q)) {
                    assert(o.paths.has(q) && timed(o.paths.path(q)));
                    assert(now < expiry(o.paths.path(q)));
                }
            }
        }
    }

    /// Every timer but the ACKs' is later than `now`: what `on_timeout(now, ..)` leaves.
    pub open(super) spec fn timers_later(&self, now: u64) -> bool {
        match self.lc.phase_spec() {
            Phase::Open => {
                &&& later(self.idle_term(), now)
                &&& later(self.hs_term(), now)
                &&& later(self.redraw_term(), now)
                &&& forall|k: PacketKind| later(#[trigger] self.rs_term(k), now)
                &&& forall|q: PathId|
                    #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> now < expiry(
                        self.paths.path(q))
            },
            Phase::Closing | Phase::Draining => {
                &&& later(self.lc.deadline_spec(), now)
                &&& forall|q: PathId|
                    #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> now < expiry(
                        self.paths.path(q))
            },
            Phase::Closed => true,
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
    //# Senders MUST either use pacing or limit such bursts.
    /// The burst allowance after `on_timeout(now, ..)` left the connection Open, exactly: a new one iff the loss detection timer
    /// declared a loss or a PTO by it (`ran_out`), else as it was.
    pub open spec fn burst_timed(&self, o: Connection, now: u64) -> bool {
        self.phase_spec() is Open ==> (self.rs_view() matches Some(w) ==> w.burst_sent == if crate::api_spec::ld_out::ran_out(
            self.ld_run(),
            o.ld_run().steps.len() as int,
        ) {
            0
        } else {
            o.rs_view()->0.burst_sent
        })
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
    //# When a PTO timer expires, the PTO backoff MUST be increased,
    //# resulting in the PTO period being set to twice its current value.
    /// The PTOs `on_timeout(now, ..)` fired from `o` left the connection Open, exactly (A.9, `pto_ran`): one space's, with one
    /// backoff step, when after the loss passes no space had a loss time set and the earliest PTO had expired at the call's
    /// time; else none, the backoff and the probes owed as they were.
    pub open spec fn pto_timed(&self, o: Connection, now: u64) -> bool {
        let t = if now > o.now_spec() { now } else { o.now_spec() };
        self.phase_spec() is Open ==> (self.rs_view() matches Some(w) ==> crate::api::ld_timer::pto_ran(o.rs_view()->0, w, self.ld_env(), t))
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
        &&& self.pns_keyed(o)
        &&& self.rx_log == o.rx_log
        &&& self.lc.phase_spec() is Open ==> o.lc.phase_spec() is Open
        // RFC 9000 §10.1: nor does the idle timer restart.
        &&& self.lc.phase_spec() is Open ==> self.idle == o.idle
        // Nothing received: the STREAM backlog does not grow (D13).
        &&& self.rx_measure() <= o.rx_measure()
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
                routed_g: self.routed_g,
                dirty_g: self.dirty_g,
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
                assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), t) by {
                    assert(self.rs_term(k) == o.rs_term(k));
                    assert(later(o.rs_term(k), t));
                }
            }
        }
    }

    /// Every path `o` had is still here, its amplification trace only extended: the §8.1 counts
    /// of a datagram are never undone by what processing its packets does.
    pub open(super) spec fn amp_grew(&self, o: Connection) -> bool {
        forall|q: PathId| #[trigger] o.paths.has(q) ==> {
            &&& self.paths.has(q)
            &&& o.paths.amp_trace(q).len() <= self.paths.amp_trace(q).len()
            &&& forall|i: int|
                0 <= i < o.paths.amp_trace(q).len() ==> #[trigger] self.paths.amp_trace(q)[i]
                    == o.paths.amp_trace(q)[i]
        }
    }

    /// A validated path stays so (RFC 9000 §8.1): its state is what its history says, and that only goes on.
    pub(super) proof fn lemma_proved_on(o: Connection, c: Connection)
        requires
            o.wf() && c.wf(),
            c.amp_grew(o),
            c.hs_path == o.hs_path,
        ensures
            o.paths.state_spec(o.hs_path) is Validated ==> c.paths.state_spec(c.hs_path) is Validated,
    {
        reveal(parts::wf_parts);
        o.paths.lemma_wf();
        c.paths.lemma_wf();
        let q = o.hs_path;
        assert(o.paths.has(q) && c.paths.has(q));
        if o.paths.state_spec(q) is Validated {
            crate::amp::lemma_valid_grew(o.paths.amp_trace(q), c.paths.amp_trace(q));
        }
    }

    /// What `held::hs_logged`'s steps ask of the handshake's path from `o` to `c`.
    pub(super) proof fn lemma_hs_ready(o: Connection, c: Connection)
        requires
            o.wf() && c.wf() && c.settled(),
            c.amp_grew(o),
            c.hs_path == o.hs_path,
        ensures
            crate::api_spec::crypto_log::hs_proved(c.view_spec()),
            o.view_spec().paths.paths.state_spec(o.view_spec().hs.hs_path) is Validated ==> c.view_spec().paths.paths.state_spec(
                c.view_spec().hs.hs_path,
            ) is Validated,
    {
        Connection::lemma_proved_on(o, c);
        super::bridge::lemma_bridge_recv();
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(c.view_spec(), PacketKind::Handshake);
    }

    /// `lemma_hs_ready` of an operation known by its paths' histories alone.
    pub(super) proof fn lemma_hs_grown(o: Connection, c: Connection)
        requires
            o.wf() && c.wf() && c.settled(),
            c.hs_path == o.hs_path,
            forall|q: PathId| crate::api_spec::path_heard::tr_grew(
                crate::api_spec::path_heard::tr(o.paths, q),
                #[trigger] crate::api_spec::path_heard::tr(c.paths, q),
            ),
        ensures
            crate::api_spec::crypto_log::hs_proved(c.view_spec()),
            o.view_spec().paths.paths.state_spec(o.view_spec().hs.hs_path) is Validated ==> c.view_spec().paths.paths.state_spec(
                c.view_spec().hs.hs_path,
            ) is Validated,
    {
        reveal(parts::wf_parts);
        o.paths.lemma_wf();
        c.paths.lemma_wf();
        let q = o.hs_path;
        assert(o.paths.has(q) && c.paths.has(q));
        assert(crate::api_spec::path_heard::tr_grew(crate::api_spec::path_heard::tr(o.paths, q), crate::api_spec::path_heard::tr(c.paths, q)));
        if o.paths.state_spec(q) is Validated {
            crate::amp::lemma_valid_grew(o.paths.amp_trace(q), c.paths.amp_trace(q));
        }
        super::bridge::lemma_bridge_recv();
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(c.view_spec(), PacketKind::Handshake);
    }

    /// `lemma_hs_grown` of a send (`api_spec::held::hs_logged`'s step).
    pub(super) proof fn lemma_hs_sent(o: Connection, c: Connection, r: Option<crate::datagram::SpecOutDatagram>, now: u64)
        requires
            o.wf() && c.wf() && c.settled(),
            c.hs_path == o.hs_path,
            crate::api_spec::path_heard::paths_sent(o.view_spec().paths.paths, c.view_spec().paths.paths, r, now),
        ensures
            crate::api_spec::crypto_log::hs_proved(c.view_spec()),
            o.view_spec().paths.paths.state_spec(o.view_spec().hs.hs_path) is Validated ==> c.view_spec().paths.paths.state_spec(
                c.view_spec().hs.hs_path,
            ) is Validated,
    {
        reveal(crate::api_spec::path_heard::paths_sent);
        reveal(crate::api_spec::path_heard::tr_same);
        assert(o.view_spec().paths.paths == o.paths && c.view_spec().paths.paths == c.paths);
        Connection::lemma_hs_grown(o, c);
    }

    /// An open connection whose Initial space a Handshake packet ended, and that takes another, validated the path before:
    /// its Handshake space is live, so the handshake is not complete (RFC 9000 §8.1).
    pub(super) proof fn lemma_hs_before(o: Connection)
        requires
            o.wf() && o.settled(),
            o.phase_spec() is Open,
            o.live(PacketKind::Handshake),
            !o.live(PacketKind::Initial),
        ensures
            o.paths.state_spec(o.hs_path) is Validated,
    {
        reveal(parts::wf_parts);
        reveal(crate::crx::crx_ok);
        assert(!o.complete);
    }

    pub(super) proof fn lemma_proved_step(o: Connection, c: Connection)
        requires
            o.wf() && c.wf(),
            crate::api_spec::path_heard::paths_step(o.paths, c.paths, crate::api_spec::path_heard::PathWhy::Timer(o.pto_spec()), c.now, Seq::empty()),
            c.paths.ids() == o.paths.ids(),
            c.hs_path == o.hs_path,
        ensures
            o.paths.state_spec(o.hs_path) is Validated ==> c.paths.state_spec(c.hs_path) is Validated,
    {
        reveal(crate::api_spec::path_heard::paths_step);
        assert forall|q: PathId| #[trigger] o.paths.has(q) implies c.paths.has(q) && crate::api_spec::path_heard::tr_grew(
            o.paths.amp_trace(q),
            c.paths.amp_trace(q),
        ) by {
            assert(o.paths.ever(q) && c.paths.ever(q));
            assert(crate::api_spec::path_heard::tr(c.paths, q) == c.paths.amp_trace(q));
        }
        Connection::lemma_proved_on(o, c);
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

    /// `pto_spec`'s inputs from `o` (QC6CUT6-R6): the peer's max_ack_delay, the paths, each path's RTT estimate on
    /// `rs` as they were. A PTO that fired changes none of them.
    pub(super) open(super) spec fn pto_kept(&self, o: Connection) -> bool {
        &&& self.peer_tp == o.peer_tp
        &&& self.paths.ids() == o.paths.ids()
        &&& match (self.rs_view(), o.rs_view()) {
            (Some(v), Some(w)) => forall|q: PathId| #[trigger] slots(o.paths.ids()).contains(q)
                ==> v.rtt[q].smoothed == w.rtt[q].smoothed && v.rtt[q].var == w.rtt[q].var,
            (None, None) => true,
            _ => false,
        }
    }

    pub(super) proof fn lemma_pto_spec_kept(&self, o: Connection)
        requires
            self.pto_kept(o),
        ensures
            o.pto_spec() == self.pto_spec(),
    {
        lemma_pto_max_same(o.rs.view(), self.rs.view(), slots(o.paths.ids()), o.peer_mad_spec());
    }

    /// A step of the backlog leaves the PTO as it was (RFC 9002 §6.2.1): it keeps the estimate of every path.
    pub(super) proof fn lemma_pumped_pto_spec(&self, o: Connection)
        requires
            o.wf(),
            self.wf(),
            self.paths == o.paths,
            self.peer_tp == o.peer_tp,
            crate::api_spec::ld_heard::pumped(o.rs.ld(), self.rs.ld(), o.peer_mad_spec(), o.phase_spec() is Closed),
        ensures
            self.pto_spec() == o.pto_spec(),
    {
        reveal(parts::wf_pn);
        assert(o.wf_pn() && self.wf_pn());
        o.rs.lemma_wf();
        self.rs.lemma_wf();
        o.rs.lemma_ld_state();
        self.rs.lemma_ld_state();
        crate::api_spec::ld_heard::lemma_pumped_pto(o.rs.ld(), self.rs.ld(), o.peer_mad_spec(), o.phase_spec() is Closed);
        assert forall|q: PathId| #[trigger] slots(o.paths.ids()).contains(q) implies o.rs.view().rtt.contains_key(q) by {
            assert(o.rs.view().cc.contains_key(q));
        }
        o.lemma_pto_spec_kept(*self);
    }

    /// Open after step 6: the terms step 2, `fail_paths` and `fire_ptos` left later than `t` still are.
    pub(super) proof fn lemma_after_timeout(&self, s3: Connection, s2: Connection, s5: Connection, t: u64, pto0: u64)
        requires
            self.lc.phase_spec() is Open,
            self.lc == s3.lc,
            self.frames_kept(s3),
            self.paths == s3.paths,
            self.ids == s3.ids,
            self.clocks_kept(s3),
            forall|k: PacketKind| later(#[trigger] s3.rs_term(k), t),
            s3.lc == s5.lc,
            s3.paths == s5.paths,
            s3.idle == s2.idle,
            s3.hs_term() == s2.hs_term(),
            s3.local_tp == s2.local_tp,
            s3.peer_tp == s2.peer_tp,
            s3.pto_kept(s2),
            s2.lc.phase_spec() is Open ==> later(s2.idle_term(), t) && later(s2.hs_term(), t),
            s5.lc == s2.lc || s5.lc.phase_spec() is Closed,
            pto0 == s2.pto_spec(),
            forall|q: PathId| #[trigger] s5.paths.has(q) && timed(s5.paths.path(q)) ==> t < expiry(s5.paths.path(q)),
            self.redraw_at == u64::MAX || self.redraw_at > t,
        ensures
            self.timers_later(t),
    {
        assert(self.pto_kept(s2));
        self.lemma_pto_spec_kept(s2);
        assert(later(self.idle_term(), t));
        self.lemma_blocked_less(s3);
        s3.lemma_blocked_less(*self);
        assert(self.ld_env().blocked =~= s3.ld_env().blocked);
        assert(self.ld_env() == s3.ld_env());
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
        assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies t < expiry(self.paths.path(q)) by {
            assert(s5.paths.has(q));
            assert(t < expiry(self.paths.path(q)));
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
            assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), now) by {
                assert(later(self.rs_term(k), t));
            }
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies now < expiry(self.paths.path(q)) by {
                assert(t < expiry(self.paths.path(q)));
            }
        } else if !(self.lc.phase_spec() is Closed) {
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies now < expiry(self.paths.path(q)) by {
                assert(t < expiry(self.paths.path(q)));
            }
        }
    }

    /// A deadline that ends the connection has passed at `t`: the idle timeout (§10.1), the handshake's (`hs_dl`) while
    /// it is not complete, or the closing or draining period's end (§10.2).
    pub open(super) spec fn deadline_passed(&self, t: u64) -> bool {
        match self.lc.phase_spec() {
            Phase::Open => (self.idle_term() is Some && t >= self.idle_term()->0) || (!self.complete && t >= self.hs_dl),
            Phase::Closing | Phase::Draining => self.lc.deadline_spec() is Some && t >= self.lc.deadline_spec()->0,
            Phase::Closed => false,
        }
    }

    /// What `on_timeout(now, ..)` guarantees of `self`, from `o`.
    pub open(super) spec fn timed_out(&self, o: Connection, now: u64) -> bool {
        // P15 (§9.3.2, §14.2), in every phase: the active path's challenge expired, so the active path
        // is usable.
        &&& expired(o.paths.path(o.paths.active_spec()), now) ==> usable(
            self.paths.path(self.paths.active_spec()),
        ) || self.lc.phase_spec() is Closed
        // §10.1.
        &&& o.lc.phase_spec() is Open && o.idle_term() is Some && now >= o.idle_term()->0 ==> !(
        self.lc.phase_spec() is Open)
        // An unfinished handshake ends at its deadline, whatever the client sent meanwhile.
        &&& o.lc.phase_spec() is Open && !o.complete && now >= o.hs_dl ==> self.lc.phase_spec() is Closed
        // §10.2.
        &&& (o.lc.phase_spec() is Closing || o.lc.phase_spec() is Draining) && o.lc.deadline_spec() is Some
            && now >= o.lc.deadline_spec()->0 ==> self.lc.phase_spec() is Closed
        // §9.3.2: the active path moves only when its validation failed, to the last validated path (`fallback_home`).
        &&& self.paths.active_spec() != o.paths.active_spec() ==> expired(o.paths.path(o.paths.active_spec()), self.now)
            && crate::api_spec::p10a::fallback_home(self.paths, o.paths, o.peer_cids.entries()) == Some(self.paths.active_spec())
        // §9.3.2, §10.1, §10.2: it closes only at a deadline, or when that validation failed and nothing is left to
        // revert to; and silently, with no CONNECTION_CLOSE.
        &&& self.lc.phase_spec() is Closing ==> o.lc.phase_spec() is Closing && self.closes() == o.closes()
        &&& self.lc.phase_spec() is Draining ==> o.lc.phase_spec() is Draining
        &&& self.lc.phase_spec() is Open ==> self.closes() == o.closes()
        &&& self.lc.phase_spec() is Closed && !(o.lc.phase_spec() is Closed) ==> o.deadline_passed(self.now) || (
            expired(o.paths.path(o.paths.active_spec()), self.now)
            && crate::api_spec::p10a::no_fallback(self.paths, self.peer_cids, self.hs_path)
            && crate::api_spec::p10a::none_before(self.paths, o.paths, o.peer_cids.entries()))
    }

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

    /// A packet of space `k` in `left` bytes has room for a byte of frames.
    pub(super) fn probe_room(&self, k: PacketKind, left: usize) -> (r: bool)
        requires
            self.wf(),
            left <= MAX_DATAGRAM,
        ensures
            r == (self.room_spec(k, left as nat) matches Some(x) && x >= 1),
    {
        match self.room_for(k, left) {
            Some(x) => x >= 1,
            None => false,
        }
    }

    /// `ld_env`'s parts, in exec: the spaces in use, those whose probe §8.1 holds back, the active path and the peer's `max_ack_delay`.
    #[verifier::spinoff_prover]
    fn ld_parts(&self) -> (r: (bool, bool, bool, [bool; 3], PathId, u64))
        requires
            self.wf(),
        ensures
            ld_env_of(r.0, r.1, r.2, r.3, r.4, r.5) == self.ld_env(),
            self.rs.view().rtt.contains_key(r.4),
            self.rs.view().cc.contains_key(r.4),
    {
        proof {
            reveal(parts::wf_parts);
            reveal(parts::wf_pn);
            self.paths.lemma_wf();
            self.rs.lemma_wf();
        }
        let a = self.paths.active();
        proof {
            assert(self.paths.ids().contains(a));
            crate::api_spec::evict::lemma_slots(self.paths.ids());
            assert(self.rs.view().cc.contains_key(path_slot(a)));
        }
        let blocked = if matches!(self.paths.state(a), PathState::Validated) {
            [false, false, false]
        } else {
            let b = self.paths.budget(a);
            let left = if b > MAX_DATAGRAM as u64 { MAX_DATAGRAM } else { b as usize };
            [
                left < MIN_INITIAL_DATAGRAM || !self.probe_room(PacketKind::Initial, left),
                !self.probe_room(PacketKind::Handshake, left),
                !self.probe_room(PacketKind::OneRtt, left),
            ]
        };
        proof {
            assert(blocked@ =~= self.ld_env().blocked);
        }
        (self.is_live(PacketKind::Initial), self.is_live(PacketKind::Handshake), self.is_live(PacketKind::OneRtt), blocked, slot_of(a), self.peer_mad())
    }

    /// The loss detection timer (`ld_timer`), on no budget. O(1).
    pub(super) fn ld_deadline(&self) -> (r: Option<u64>)
        requires
            self.wf(),
            self.lc.phase_spec() is Open,
        ensures
            r == self.ld_timer(),
    {
        let (li, lh, lo, blocked, a, mad) = self.ld_parts();
        proof {
            reveal(parts::wf_pn);
        }
        match ld_next(&self.rs, li, lh, lo, blocked, a, mad) {
            LdNext::Loss(t) => Some(t),
            LdNext::Pto(t, _) => Some(t),
            LdNext::Off => None,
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
            self.ld_alone(r),
    {
        proof { reveal(parts::wf_parts); }
        let mi = self.idle_deadline();
        // The handshake's deadline, before it completes.
        let m0 = earlier(mi, if self.complete { None } else { Some(self.hs_dl) });
        let m1 = earlier(m0, self.ack_deadline_of(PacketKind::Initial));
        let m2 = earlier(m1, self.ack_deadline_of(PacketKind::Handshake));
        let m3 = earlier(m2, self.ack_deadline_of(PacketKind::OneRtt));
        //= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
        //# This timer SHOULD be set as described in Section 6.2.1 of
        //# [QUIC-RECOVERY] and MUST NOT be more aggressive.
        let ld = self.ld_deadline();
        let r8 = earlier(m3, ld);
        let pd = self.paths.deadline();
        let m6 = earlier(r8, pd);
        // A connection ID still owed is drawn again at once.
        let redraw = if self.redraw_at < u64::MAX { Some(self.redraw_at) } else { None };
        let m7 = earlier(m6, redraw);
        proof {
            lemma_covers_chain(m7, m6, r8);
            lemma_covers_chain(m7, r8, m3);
            lemma_covers_chain(m7, r8, ld);
            lemma_ld_terms(self.rs.view(), self.ld_env());
            lemma_covers_chain(m7, m3, m2);
            lemma_covers_chain(m7, m2, m1);
            lemma_covers_chain(m7, m1, m0);
            lemma_covers_chain(m7, m0, mi);
            assert(covers(m7, self.idle_term()));
            assert(covers(m7, self.hs_term()));
            assert(covers(m7, self.redraw_term()));
            assert forall|k: PacketKind| covers(m7, #[trigger] self.ack_term(k)) by {
                match k {
                    PacketKind::Initial => lemma_covers_chain(m7, m1, self.ack_term(k)),
                    PacketKind::Handshake => lemma_covers_chain(m7, m2, self.ack_term(k)),
                    PacketKind::OneRtt => lemma_covers_chain(m7, m3, self.ack_term(k)),
                }
            }
            assert forall|k: PacketKind| covers(m7, #[trigger] self.rs_term(k)) by {
                lemma_covers_chain(m7, ld, self.rs_term(k));
            }
            assert(self.rec_armed(m7)) by {
                assert forall|k: PacketKind| #[trigger] self.rec_due(k) implies m7 is Some && m7->0 <= self.rec_deadline(k) by {
                    assert(covers(m7, self.rs_term(k)));
                }
                assert forall|k: PacketKind| #[trigger] self.rec_waits(k) implies m7 is Some by {
                    self.lemma_waits_timer(k);
                }
            }
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies covers(
                m7,
                Some(expiry(self.paths.path(q))),
            ) by {
                assert(pd is Some);
                assert(pd->0 <= expiry(self.paths.path(q)));
            }
            assert forall|now: u64| #[trigger] self.timers_later(now) && self.acks_later(now) implies later(m7, now) by {
                assert(later(self.ack_term(PacketKind::Initial), now));
                assert(later(self.ack_term(PacketKind::Handshake), now));
                assert(later(self.ack_term(PacketKind::OneRtt), now));
                assert(later(self.rs_term(PacketKind::Initial), now));
                assert(later(self.rs_term(PacketKind::Handshake), now));
                assert(later(self.rs_term(PacketKind::OneRtt), now));
                assert(later(ld, now));
                if let Some(d) = pd {
                    let q = choose|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) && d == expiry(self.paths.path(q));
                    assert(self.paths.has(q) && timed(self.paths.path(q)));
                }
            }
            assert forall|now: u64|
                #[trigger] later(self.ld_timer(), now) && later(self.idle_term(), now) && later(self.hs_term(), now)
                    && later(self.redraw_term(), now) && self.acks_later(now) && (forall|q: PathId|
                    #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> now < expiry(self.paths.path(q)))
                implies later(m7, now) by {
                assert(later(self.rs_term(PacketKind::Initial), now));
                assert(later(self.rs_term(PacketKind::Handshake), now));
                assert(later(self.rs_term(PacketKind::OneRtt), now));
                assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), now) by {
                    match k {
                        PacketKind::Initial => {},
                        PacketKind::Handshake => {},
                        PacketKind::OneRtt => {},
                    }
                }
                assert(self.timers_later(now));
            }
        }
        m7
    }

    /// A space that waits for an acknowledgment has the loss detection timer running: its own PTO, or a loss time.
    proof fn lemma_waits_timer(&self, k: PacketKind)
        requires
            self.rec_waits(k),
        ensures
            self.ld_timer() is Some,
    {
        let (v, e) = (self.rs.view(), self.ld_env());
        lemma_ld_terms(v, e);
        assert(e.live[crate::api::recovery::sp(k)]) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        if rfc_loss_time_and_space(v, e) is None {
            assert(ld_term(v, e, k) is Some);
        }
    }

    /// A timer `on_timeout(t, ..)` acts on is due (every one but the ACKs', which `poll_transmit` serves). O(1): the
    /// deadlines `open_timeout` reads.
    fn timers_due(&self, t: u64) -> (r: bool)
        requires
            self.wf(),
            self.lc.phase_spec() is Open,
        ensures
            r == !self.timers_later(t),
    {
        proof { reveal(parts::wf_parts); }
        let idle = due(self.idle_deadline(), t);
        let hs = !self.complete && self.hs_dl <= t;
        let ld = due(self.ld_deadline(), t);
        let pd = self.paths.deadline();
        proof {
            lemma_ld_terms(self.rs.view(), self.ld_env());
            if !ld {
                assert(later(self.rs_term(PacketKind::Initial), t) && later(self.rs_term(PacketKind::Handshake), t)
                    && later(self.rs_term(PacketKind::OneRtt), t));
                assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), t) by {
                    match k {
                        PacketKind::Initial => {},
                        PacketKind::Handshake => {},
                        PacketKind::OneRtt => {},
                    }
                }
            } else {
                assert(!later(self.rs_term(PacketKind::Initial), t) || !later(self.rs_term(PacketKind::Handshake), t)
                    || !later(self.rs_term(PacketKind::OneRtt), t));
            }
            if let Some(d) = pd {
                let q = choose|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) && d == expiry(self.paths.path(q));
                assert(self.paths.has(q) && timed(self.paths.path(q)));
            }
        }
        let redraw = self.redraw_at < u64::MAX && self.redraw_at <= t;
        idle || hs || ld || due(pd, t) || redraw
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
    //# When ack-eliciting packets in multiple packet number spaces are in
    //# flight, the timer MUST be set to the earlier value of the Initial and
    //# Handshake packet number spaces.
    /// When to call `on_timeout` next. None once Closed, or if no timer runs. The minimum over the loss detection
    /// timer (`ld_timer`: no space's PTO runs beside a loss time) and the others.
    pub fn next_timeout(&self) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            self.timers_cover(r),
            forall|now: u64| #[trigger] self.timers_later(now) && self.acks_later(now) ==> later(r, now),
            self.rec_armed(r),
            self.ld_alone(r),
            self.burst_armed(r),
    {
        let r = match self.lc.phase() {
            Phase::Closed => None,
            Phase::Closing | Phase::Draining => self.close_timeout(),
            Phase::Open => self.open_timeout(),
        };
        proof { self.lemma_burst_armed(r); }
        r
    }

    /// The earliest deadline of a Closing or Draining connection: its own, or a validation's, which
    /// `on_timeout` acts on until Closed (§9.3.2).
    pub(super) fn close_timeout(&self) -> (r: Option<u64>)
        requires
            self.wf(),
            self.lc.phase_spec() is Closing || self.lc.phase_spec() is Draining,
        ensures
            self.timers_cover(r),
            forall|now: u64| #[trigger] self.timers_later(now) && self.acks_later(now) ==> later(r, now),
    {
        proof { reveal(parts::wf_parts); }
        let pd = self.paths.deadline();
        let r = earlier(self.lc.deadline(), pd);
        proof {
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies covers(
                r,
                Some(expiry(self.paths.path(q))),
            ) by {
                assert(pd is Some);
                assert(pd->0 <= expiry(self.paths.path(q)));
            }
            assert forall|now: u64| #[trigger] self.timers_later(now) && self.acks_later(now) implies later(r, now) by {
                if let Some(d) = pd {
                    let q = choose|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) && d == expiry(self.paths.path(q));
                    assert(self.paths.has(q) && timed(self.paths.path(q)));
                }
            }
        }
        r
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
            active_failed == expired(old(self).paths.path(old(self).paths.active_spec()), now),
            forall|q: PathId| (#[trigger] final(self).paths.path(q)).dcid == old(self).paths.path(q).dcid,
            forall|q: PathId|
                #[trigger] final(self).paths.has(q) && timed(final(self).paths.path(q)) ==> now < expiry(
                    final(self).paths.path(q)),
            //= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
            //# If a QUIC endpoint determines that the PMTU between any pair of local
            //# and remote IP addresses cannot support the smallest allowed maximum
            //# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
            //# packets, except for those in PMTU probes or those containing
            //# CONNECTION_CLOSE frames, on the affected path.
            // We determine it here, when the check for 1200 bytes expires: the path is marked, and `transmit`'s P17 then holds of it.
            forall|q: PathId| #[trigger] old(self).paths.has(q) && expired(old(self).paths.path(q), now) && mtu_fail(old(self).paths.path(q))
                ==> final(self).paths.has(q) && final(self).paths.path(q).mtu_failed,
            // RFC 9000 §8.2.4: only an expired validation is abandoned.
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Timer(pto0), now, Seq::empty()),
            Connection::rs_kept(*old(self), *final(self)),
            chals_same(old(self).paths, final(self).paths),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s = *self;
        let a = self.paths.active();
        let mut active_failed = false;
        proof { crate::api_spec::path_heard::lemma_step_same(s.paths, s.paths, crate::api_spec::path_heard::PathWhy::Timer(pto0), now, Seq::empty()); }
        loop
            invariant
                self.wf(),
                crate::api_spec::path_heard::paths_step(s.paths, self.paths, crate::api_spec::path_heard::PathWhy::Timer(pto0), now, Seq::empty()),
                self.frames_kept(s),
                *self == (Connection { paths: self.paths, ..s }),
                chals_same(s.paths, self.paths),
                self.paths.active_spec() == a,
                a == s.paths.active_spec(),
                forall|q: PathId| (#[trigger] self.paths.path(q)).dcid == s.paths.path(q).dcid,
                !active_failed ==> self.paths.path(a) == s.paths.path(a),
                active_failed ==> expired(s.paths.path(a), now),
                forall|q: PathId| #[trigger] s.paths.has(q) ==> self.paths.has(q) && (self.paths.path(q) == s.paths.path(q) || (mtu_fail(
                    s.paths.path(q),
                ) ==> self.paths.path(q).mtu_failed)),
            ensures
                self.wf(),
                crate::api_spec::path_heard::paths_step(s.paths, self.paths, crate::api_spec::path_heard::PathWhy::Timer(pto0), now, Seq::empty()),
                self.frames_kept(s),
                *self == (Connection { paths: self.paths, ..s }),
                chals_same(s.paths, self.paths),
                self.paths.active_spec() == a,
                forall|q: PathId| (#[trigger] self.paths.path(q)).dcid == s.paths.path(q).dcid,
                active_failed == expired(s.paths.path(a), now),
                forall|q: PathId| #[trigger] s.paths.has(q) && expired(s.paths.path(q), now) && mtu_fail(s.paths.path(q))
                    ==> self.paths.has(q) && self.paths.path(q).mtu_failed,
                forall|q: PathId|
                    #[trigger] self.paths.has(q) && timed(self.paths.path(q)) ==> now < expiry(
                        self.paths.path(q)),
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
                        assert forall|q: PathId| #[trigger] s.paths.has(q) && expired(s.paths.path(q), now) && mtu_fail(s.paths.path(q))
                            implies self.paths.has(q) && self.paths.path(q).mtu_failed by {
                            assert(s1.paths.has(q));
                        }
                    }
                    break;
                },
                Some(f) => {
                    proof {
                        let (e, w) = (AmpEv::Expired { now, pto_us: pto0 }, crate::api_spec::path_heard::PathWhy::Timer(pto0));
                        assert(s1.paths.amp_trace(f).push(e).drop_last() =~= s1.paths.amp_trace(f));
                        crate::api_spec::path_heard::lemma_step_one(s1.paths, self.paths, f, e, w, now, Seq::empty());
                        crate::api_spec::path_heard::lemma_step_trans(s.paths, s1.paths, self.paths, w, w, w, now, Seq::empty());
                        self.lemma_path_edit(s1, f);
                        super::tx_spec::lemma_kept_chals(s1.paths, self.paths, f);
                        assert(s1.paths.has(s1.hs_path)) by { reveal(parts::wf_parts); }
                        super::hist::lemma_proof_event(s1.paths, self.paths, f, e, s1.hs_path);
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

    /// What reverting after a failed validation did, read off the state it left: a new active path is the last validated
    /// one (`fallback_home`), and the connection closed only when `no_fallback`.
    pub(super) open(super) spec fn reverted(o: Connection, c: Connection) -> bool {
        &&& c.paths.active_spec() != o.paths.active_spec() ==> crate::api_spec::p10a::fallback_home(
            c.paths,
            o.paths,
            o.peer_cids.entries(),
        ) == Some(c.paths.active_spec())
        &&& c.lc.phase_spec() is Closed && !(o.lc.phase_spec() is Closed) ==> crate::api_spec::p10a::no_fallback(
            c.paths,
            c.peer_cids,
            c.hs_path,
        ) && crate::api_spec::p10a::none_before(c.paths, o.paths, o.peer_cids.entries())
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
    /// The active path is no longer usable: back to the most recently validated path that is
    /// (`fallback_target` over the whole history: after 0→1→2 with 2 and then 1 failing, path 0). It takes an unused CID if it has lost its own, so `wf_dcids` holds; with none left the most recent
    /// that has one is taken instead, and with no such path the connection closes silently.
    #[verifier::spinoff_prover]
    pub(super) fn fall_back(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= crate::cid::c_pc_walk(),
            !old(self).pend@.stranding,
            old(self).wf(),
        ensures
            final(self).peer_cids.retire_unacked_spec() == old(self).peer_cids.retire_unacked_spec(),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk(),
            // The frame (G2).
            Connection::moved_paths(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).frames_kept(*old(self)),
            final(self).lc == old(self).lc || final(self).lc.phase_spec() is Closed,
            // The MUST: back to a usable path; closed only when none has a connection ID to send under.
            final(self).lc == old(self).lc || forall|q: PathId| #[trigger] old(self).paths.has(q) && usable(old(self).paths.path(q))
                ==> old(self).paths.path(q).dcid is None && crate::api_spec::p10a::all_used(old(self).peer_cids.entries()),
            // An ID the last validated path had, or an unused one, takes the connection there.
            { let v = crate::api_spec::p10a::fallback_target(old(self).paths.hist_spec(), old(self).paths); v is Some && (old(self).paths.path(v->0).dcid is Some || !crate::api_spec::p10a::all_used(old(self).peer_cids.entries()))
                ==> Some(final(self).paths.active_spec()) == v && final(self).lc == old(self).lc },
            Connection::reverted(*old(self), *final(self)),
            usable(final(self).paths.path(final(self).paths.active_spec())) || final(self).lc.phase_spec() is Closed,
            final(self).clocks_kept(*old(self)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && timed(final(self).paths.path(q)) ==> timed(old(self).paths.path(q)) && final(self).paths.path(q).challenge == old(self).paths.path(q).challenge,
            crate::api_spec::path_heard::tr_same(old(self).paths, final(self).paths),
            Connection::rs_kept(*old(self), *final(self)),
            chals_same(old(self).paths, final(self).paths),
            Connection::ids_kept(*old(self), *final(self)),
            crate::api_spec::path_heard::chals_held(old(self).paths, final(self).paths),
    {
        proof { reveal(Connection::moved_paths); reveal(Connection::moved_dcid); }
        proof { reveal(parts::wf_dcids); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            self.paths.lemma_fallback();
        }
        let v = match self.paths.last_validated() {
            Some(v) => v,
            None => {
                proof {
                    if !self.closed_spec() {
                        self.lemma_home_ids();
                        crate::api_spec::home_ids::lemma_none_left(self.paths, self.peer_cids.entries(), self.peer_cids.received_cids(), self.hs_path);
                    }
                }
                self.lc.close_silently();
                let ghost cs = *self;
                self.bury_streams();
                proof {
                    Connection::lemma_streams_conn(cs, *self);
                }
                return;
            },
        };
        self.fall_back_to(v, Tracked(bud));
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
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(Connection::moved_paths); reveal(Connection::moved_phase); }
        proof { reveal(parts::wf_dcids); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        self.lc.close_silently();
        let ghost cs = *self;
        self.bury_streams();
        proof {
            Connection::lemma_streams_conn(cs, *self);
        }
    }

    /// `home_ids`, read off the invariant while the connection may send.
    pub(super) proof fn lemma_home_ids(&self)
        requires
            self.wf_hist(),
            !self.closed_spec(),
        ensures
            crate::api_spec::home_ids::home_ids(self.paths, self.peer_cids.entries(), self.peer_cids.received_cids(), self.hs_path),
    {
        reveal(parts::wf_hist);
    }

    /// `fall_back`'s second half (split from it for the rlimit): the validated path `v` becomes the active one, or, with no connection
    /// ID for it, the last validated that has one (docs/rca/2026-12-28-validated-path-robbed.md).
    #[verifier::spinoff_prover]
    pub(super) fn fall_back_to(&mut self, v: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= crate::cid::c_pc_walk(),
            !old(self).pend@.stranding,
            old(self).wf(),
            old(self).paths.last_validated_spec() == Some(v),
        ensures
            final(self).peer_cids.retire_unacked_spec() == old(self).peer_cids.retire_unacked_spec(),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk(),
            // The frame (G2).
            Connection::moved_paths(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).crypto_same(*old(self)),
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).frames_kept(*old(self)),
            final(self).lc == old(self).lc || final(self).lc.phase_spec() is Closed,
            final(self).lc == old(self).lc || forall|q: PathId| #[trigger] old(self).paths.has(q) && usable(old(self).paths.path(q))
                ==> old(self).paths.path(q).dcid is None && crate::api_spec::p10a::all_used(old(self).peer_cids.entries()),
            old(self).paths.path(v).dcid is Some || !crate::api_spec::p10a::all_used(old(self).peer_cids.entries()) ==> final(self).paths.active_spec() == v && final(self).lc == old(self).lc,
            Connection::reverted(*old(self), *final(self)),
            usable(final(self).paths.path(final(self).paths.active_spec())) || final(self).lc.phase_spec() is Closed,
            final(self).clocks_kept(*old(self)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && timed(final(self).paths.path(q)) ==> timed(old(self).paths.path(q)) && final(self).paths.path(q).challenge == old(self).paths.path(q).challenge,
            crate::api_spec::path_heard::tr_same(old(self).paths, final(self).paths),
            Connection::rs_kept(*old(self), *final(self)),
            chals_same(old(self).paths, final(self).paths),
            Connection::ids_kept(*old(self), *final(self)),
            crate::api_spec::path_heard::chals_held(old(self).paths, final(self).paths),
    {
        proof { reveal(Connection::moved_paths); reveal(Connection::moved_dcid); }
        let u = match self.home_of(v, Tracked(bud)) {
            Some(u) => u,
            None => {
                self.close_bury();
                proof { reveal(Connection::moved_phase); }
                return;
            },
        };
        let ghost s1 = *self;
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        self.paths.set_active(u);
        proof {
            Connection::lemma_targets(s1.paths, self.paths, old(self).paths, s1.paths.hist_spec());
            self.lemma_active_set(s1, u);
            assert forall|q: PathId| #[trigger] self.paths.has(q) implies s1.paths.has(q) && self.paths.path(q) == s1.paths.path(q) by {}
            assert(self.paths.has(u) && self.paths.path(u) == s1.paths.path(u));
            assert forall|q: PathId| #[trigger] self.paths.chals(q) == s1.paths.chals(q) by {
                assert(self.paths.ever(q) == s1.paths.ever(q));
                assert(self.paths.path(q) == s1.paths.path(q));
            }
            crate::api_spec::path_heard::lemma_tr_table(s1.paths, self.paths);
            crate::api_spec::path_heard::lemma_tr_trans(old(self).paths, s1.paths, self.paths);
            assert forall|q: PathId| crate::conn::chal_same(#[trigger] crate::conn::known_path(old(self).paths, q), crate::conn::known_path(self.paths, q)) by {
                assert(self.paths.ever(q) == s1.paths.ever(q));
                assert(self.paths.has(q) == s1.paths.has(q));
                if s1.paths.has(q) {
                    assert(self.paths.path(q) == s1.paths.path(q));
                }
                assert(crate::conn::chal_same(crate::conn::known_path(old(self).paths, q), crate::conn::known_path(s1.paths, q)));
            }
        }
    }

    /// Where the connection reverts to, `v` being the last validated path: `v`, given an unused ID if it has none, or the last validated
    /// that has one; or none.
    #[verifier::spinoff_prover]
    fn home_of(&mut self, v: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<PathId>)
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= crate::cid::c_pc_walk(),
            !old(self).pend@.stranding,
            old(self).wf(),
            old(self).paths.last_validated_spec() == Some(v),
        ensures
            final(self).peer_cids.retire_unacked_spec() == old(self).peer_cids.retire_unacked_spec(),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk(),
            Connection::moved_dcid(*old(self), *final(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).clocks_kept(*old(self)),
            forall|q: PathId| #[trigger] final(self).paths.has(q) && timed(final(self).paths.path(q)) ==> timed(old(self).paths.path(q)) && final(self).paths.path(q).challenge == old(self).paths.path(q).challenge,
            crate::api_spec::path_heard::tr_same(old(self).paths, final(self).paths),
            Connection::rs_kept(*old(self), *final(self)),
            chals_same(old(self).paths, final(self).paths),
            crate::api_spec::path_heard::chals_held(old(self).paths, final(self).paths),
            Connection::ids_kept(*old(self), *final(self)),
            r matches Some(u) ==> final(self).paths.has(u) && final(self).paths.path(u).dcid is Some && usable(final(self).paths.path(u))
                && crate::api_spec::p10a::fallback_home(final(self).paths, old(self).paths, old(self).peer_cids.entries()) == Some(u),
            old(self).paths.path(v).dcid is Some || !crate::api_spec::p10a::all_used(old(self).peer_cids.entries()) ==> r == Some(v),
            r is None ==> *final(self) == *old(self) && (forall|q: PathId| #[trigger] old(self).paths.has(q) && usable(old(self).paths.path(q))
                ==> old(self).paths.path(q).dcid is None && crate::api_spec::p10a::all_used(old(self).peer_cids.entries())) && (!old(self).closed_spec()
                ==> crate::api_spec::p10a::no_fallback(old(self).paths, old(self).peer_cids, old(self).hs_path)),
    {
        // `fresh_dcid`'s `peer_used_kept` is never read here; unopened, its quantifier stays out.
        hide(Connection::peer_used_kept);
        proof { reveal(Connection::moved_dcid); }
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
            self.paths.lemma_fallback();
            reveal_with_fuel(crate::api_spec::p10a::homed_target, 1);
        }
        if self.paths.dcid(v).is_some() {
            return Some(v);
        }
        proof {
            self.lemma_weak_of_wf();
        }
        let ghost s0 = *self;
        if self.fresh_dcid(v, Tracked(bud)) {
            proof {
                self.lemma_fresh_wf(s0, v);
                assert(self.paths.wf()) by { reveal(parts::wf_parts); }
                self.paths.lemma_wf();
                self.paths.lemma_fallback();
                assert forall|q: PathId| crate::conn::chal_same(#[trigger] crate::conn::known_path(s0.paths, q), crate::conn::known_path(self.paths, q)) by {
                    if q != v && s0.paths.has(q) {
                        assert(self.paths.path(q) == s0.paths.path(q));
                    }
                }
            }
            return Some(v);
        }
        proof { assert(*self == s0); }
        let r = self.paths.last_homed();
        proof {
            if r is None && !self.closed_spec() {
                self.lemma_home_ids();
                crate::api_spec::home_ids::lemma_none_left(self.paths, self.peer_cids.entries(), self.peer_cids.received_cids(), self.hs_path);
            }
        }
        r
    }

    /// Where the connection may revert to does not depend on the active path.
    proof fn lemma_targets(a: Paths, b: Paths, o: Paths, h: Seq<PathId>)
        requires
            forall|q: PathId| #[trigger] b.has(q) == a.has(q),
            forall|q: PathId| #[trigger] b.path(q) == a.path(q),
        ensures
            crate::api_spec::p10a::homed_target(h, b, o) == crate::api_spec::p10a::homed_target(h, a, o),
            crate::api_spec::p10a::fallback_target(h, b) == crate::api_spec::p10a::fallback_target(h, a),
        decreases h.len(),
    {
        if h.len() > 0 {
            assert(b.has(h.last()) == a.has(h.last()) && b.path(h.last()) == a.path(h.last()));
            Connection::lemma_targets(a, b, o, h.drop_last());
        }
    }

    /// Nor on anything of the table before but who had an ID.
    proof fn lemma_homed_same(h: Seq<PathId>, ps: Paths, o: Paths, m: Paths)
        requires
            forall|q: PathId| (#[trigger] m.path(q)).dcid == o.path(q).dcid,
        ensures
            crate::api_spec::p10a::homed_target(h, ps, m) == crate::api_spec::p10a::homed_target(h, ps, o),
        decreases h.len(),
    {
        if h.len() > 0 {
            assert(m.path(h.last()).dcid == o.path(h.last()).dcid);
            Connection::lemma_homed_same(h.drop_last(), ps, o, m);
        }
    }

    /// Steps 1 and 2: the closing, draining and idle deadlines.
    #[verifier::spinoff_prover]
    pub(super) fn timeout_phase(&mut self, t: u64)
        requires
            old(self).wf(),
        ensures
            final(self).peer_cids.retire_unacked_spec() == old(self).peer_cids.retire_unacked_spec(),
            // An ended connection stays so, with no more left to free (RFC 9000 §10.2).
            Connection::ended_less(*old(self), *final(self)),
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
            // It closes at a deadline only.
            final(self).lc.phase_spec() is Closed && !(old(self).lc.phase_spec() is Closed) ==> old(self).deadline_passed(t),
            final(self).lc.phase_spec() is Open ==> later(final(self).idle_term(), t) && later(final(self).hs_term(), t),
            old(self).lc.phase_spec() is Open && !old(self).complete && t >= old(self).hs_dl ==> final(self).lc.phase_spec() is Closed,
            !(final(self).lc.phase_spec() is Open) ==> final(self).lc.phase_spec() is Closed || later(final(self).lc.deadline_spec(), t),
            (old(self).lc.phase_spec() is Closing || old(self).lc.phase_spec() is Draining) && (old(self).lc.deadline_spec() matches Some(d) && t >= d) ==> final(self).lc.phase_spec() is Closed,
            old(self).lc.phase_spec() is Open && old(self).idle_term() is Some && t >= old(self).idle_term()->0 ==> !(final(self).lc.phase_spec() is Open),
            Connection::rs_kept(*old(self), *final(self)),
    {
        let ghost o_e5 = *self;
        proof { reveal(Connection::moved_phase); reveal(Connection::moved_dcid); }
        // Step 1: the closing and draining deadlines.
        proof { reveal(parts::wf_dcids); }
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
            // The handshake's deadline, which no packet moves.
            let hs_over = !self.complete && t >= self.hs_dl;
            let idle_over = match self.idle_deadline() {
                Some(d) => t >= d,
                None => false,
            };
            if hs_over || idle_over {
                self.close_bury();
            }
        }
        proof {
            Connection::lemma_retired_same(o_e5, *self);
        }
    }

    /// Steps 4 and 5.
    #[verifier::spinoff_prover]
    pub(super) fn fail_paths(&mut self, t: u64, pto0: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= crate::cid::c_pc_walk(),
            !old(self).pend@.stranding,
            old(self).wf(),
        ensures
            final(self).peer_cids.retire_unacked_spec() == old(self).peer_cids.retire_unacked_spec(),
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk(),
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
            Connection::reverted(*old(self), *final(self)),
            // Only the active path's failed validation moves it or closes.
            final(self).paths.active_spec() != old(self).paths.active_spec() || final(self).lc != old(self).lc
                ==> expired(old(self).paths.path(old(self).paths.active_spec()), t),
            expired(old(self).paths.path(old(self).paths.active_spec()), t) ==> usable(
                final(self).paths.path(final(self).paths.active_spec()),
            ) || final(self).lc.phase_spec() is Closed,
            forall|q: PathId|
                #[trigger] final(self).paths.has(q) && timed(final(self).paths.path(q)) ==> t < expiry(
                    final(self).paths.path(q)),
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Timer(pto0), t, Seq::empty()),
            Connection::rs_kept(*old(self), *final(self)),
            // RFC 9000 §14.2 (`expire_paths`): the fall back keeps the marks.
            forall|q: PathId| #[trigger] old(self).paths.has(q) && final(self).paths.has(q) && expired(old(self).paths.path(q), t)
                && mtu_fail(old(self).paths.path(q)) ==> final(self).paths.path(q).mtu_failed,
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
            self.fall_back(Tracked(bud));
        }
        proof { Connection::lemma_homed_same(self.paths.hist_spec(), self.paths, old(self).paths, s4.paths); }
        proof {
            assert forall|q: PathId| #[trigger] old(self).paths.has(q) && self.paths.has(q) && expired(old(self).paths.path(q), t)
                && mtu_fail(old(self).paths.path(q)) implies self.paths.path(q).mtu_failed by {
                assert(s4.paths.has(q) && s4.paths.path(q).mtu_failed);
                reveal(crate::api_spec::path_heard::tr_same);
                s4.paths.lemma_val(q);
                self.paths.lemma_val(q);
                assert(crate::api_spec::path_heard::tr(s4.paths, q) == crate::api_spec::path_heard::tr(self.paths, q));
            }
        }
        proof {
            let w = crate::api_spec::path_heard::PathWhy::Timer(pto0);
            crate::api_spec::path_heard::lemma_step_same(s4.paths, self.paths, w, t, Seq::empty());
            crate::api_spec::path_heard::lemma_step_trans(old(self).paths, s4.paths, self.paths, w, w, w, t, Seq::empty());
        }
        proof {
            assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies t < expiry(self.paths.path(q)) by {
                assert(s4.paths.has(q));
                assert(timed(s4.paths.path(q)));
            }
        }
    }

}

/// `on_timeout_b`'s bound, a constant (rule 7): the timers on `rs` (`c_timeout_rs`), an unused CID for the path fallen
/// back to (`fall_back_to`), and the CIDs issued.
pub open spec fn c_timeout() -> nat {
    c_timeout_rs() + crate::cid::c_pc_walk() + c_issue_cids()
}

/// `rs_timeout_b`'s bound: the new burst allowance and the timer's work on `rs`.
pub open spec fn c_timeout_rs() -> nat {
    crate::api::cost::x_rec(0) + c_rs_timeout()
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

/// A store whose oldest record is below the largest acknowledged: what a loss time is set for (RFC 9002 A.10).
pub open spec fn lt_held(s: crate::sent_store::SentStore) -> bool {
    &&& s.ents().len() > 0
    &&& s.largest_acked_spec() matches Some(l) && s.ents()[0].0 < l
}

/// QC6-CUT5 (wf_pn's tie): no loss time outlives its packet (RFC 9002 A.8: the loss time is that of a record still in
/// flight, below the largest acknowledged), so a space with no record has none.
pub open spec fn lt_ok(r: RecSpaces) -> bool {
    forall|k: PacketKind|
        #![trigger r.store(k)]
        #![trigger r.view().loss_time[crate::api::recovery::sp(k)]]
        r.view().loss_time[crate::api::recovery::sp(k)] is Some ==> lt_held(r.store(k))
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
        assert forall|k2: PacketKind| b.view().loss_time[crate::api::recovery::sp(k2)] is Some implies lt_held(#[trigger] b.store(k2)) by {
            if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
                assert(b.store(k2) == a.store(k2));
                assert(b.view().loss_time[crate::api::recovery::sp(k2)] == a.view().loss_time[crate::api::recovery::sp(k2)]);
                assert(lt_held(a.store(k2)));
            }
        }
    }
}

/// One step more, and whether the timer ran out by it.
proof fn lemma_did_out(o: RecSpaces, r: RecSpaces, act: LdAct, i: int)
    requires
        r.ld_did(o, act),
        0 <= i <= o.ld().steps.len(),
    ensures
        crate::api_spec::ld_out::ran_out(r.ld(), i) == (crate::api_spec::ld_out::ran_out(o.ld(), i) || crate::api_spec::ld_out::runs_out(act)),
{
    reveal(RecSpaces::ld_did);
    crate::api_spec::ld_out::lemma_out_then(o.ld(), act, r.ld_state(), i);
}

proof fn lemma_by_len(o: crate::api_spec::ld_run::LdRun, n: crate::api_spec::ld_run::LdRun, c: LdCause)
    requires
        ld_by(o, n, c),
    ensures
        o.steps.len() <= n.steps.len(),
{
    reveal(ld_by);
    reveal(crate::api_spec::ld_run::LdRun::grew);
}

/// `rs_loss_pass`'s first half: the lost packets leave the store, so the first one left was not lost at `t`.
#[verifier::spinoff_prover]
fn rs_lost_step(r: &mut RecSpaces, k: PacketKind, t: u64, delay: u64, mad: u64, Ghost(e): Ghost<LdEnv>, Tracked(bud): Tracked<&mut Budget>)
    requires
        mad == e.mad,
        old(r).wf(),
        old(r).store(k).largest_acked_spec() is Some,
        old(r).view().loss_time[crate::api::recovery::sp(k)] matches Some(x) && x <= t && x < u64::MAX,
        old(r).view().rtt.contains_key(e.active),
        delay == crate::api::recovery::loss_delay_spec(old(r).view().rtt[e.active]),
        old(bud).n() >= crate::sent_store::c_st_lost() + crate::api::cost::x_rec(0),
    ensures
        crate::api::recovery::files_no_one_rtt(old(r).view(), final(r).view()),
        final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<crate::sent::SentRecord>(),
        final(r).wf(),
        exists|n: int| #[trigger] final(r).ld_did(*old(r), LdAct::Lost { k, now: t, q: e.active, n, mad }),
        crate::recovery::spaces::epochs_kept(old(r).view(), final(r).view()),
        crate::api::recovery::rec_weight(final(r).view()) <= crate::api::recovery::rec_weight(old(r).view()),
        forall|k2: PacketKind| #[trigger] final(r).pieces(k2) == old(r).pieces(k2),
        final(r).clock() == old(r).clock(),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec()
            && final(r).store(k2).next_pn_spec() == old(r).store(k2).next_pn_spec(),
        crate::recovery::spaces::loss_time_of(final(r).store(k), delay) matches Some(x) ==> t < x || x == u64::MAX,
        final(r).view() == (crate::api_spec::conn_api::SpecRecovery { backlog: final(r).view().backlog, ..old(r).view() }),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] final(r).store(k2) == old(r).store(k2),
        // It declared a loss just if a batch joined the backlog.
        crate::api_spec::ld_out::ran_out(final(r).ld(), old(r).ld().steps.len() as int) == (final(r).view().backlog.len() > old(r).view().backlog.len()),
        final(r).view().backlog.len() <= old(r).view().backlog.len() ==> final(r).view().backlog == old(r).view().backlog,
        final(r).view().space_count == old(r).view().space_count,
        super::sizes::ents_sub(old(r).store(k).ents(), final(r).store(k).ents()),
        old(bud).n() - final(bud).n() <= crate::sent_store::c_st_lost() + crate::api::cost::x_rec(0),
{
    let ghost r0 = *r;
    r.on_lost_b(k, t, delay, mad, Ghost(e.active), Tracked(bud));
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
                &&& r.ld_did(r0, LdAct::Lost { k, now: t, q: e.active, n, mad })
                &&& r.store(k).ents() == r0.store(k).ents().skip(n)
                &&& if n > 0 {
                    crate::api::recovery::rec_step_push(r0.view(), r.view(), k, true, crate::sent_store::recs_view(r0.store(k).ents().take(n)), mad)
                } else {
                    r.view() == r0.view()
                }
            };
        lemma_did_out(r0, *r, LdAct::Lost { k, now: t, q: e.active, n, mad }, r0.ld().steps.len() as int);
        crate::api_spec::ld_out::lemma_out_none(r0.ld(), r0.ld().steps.len() as int);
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
        super::sizes::lemma_sub_skip(r0.store(k).ents(), n);
    }
}

/// Two kinds share a space only if they are one.
proof fn lemma_sp_inj(a: PacketKind, b: PacketKind)
    ensures
        crate::api::recovery::sp(a) == crate::api::recovery::sp(b) ==> a == b,
{
}

/// Storing space `k`'s loss time leaves the others', and `lt_ok`.
proof fn lemma_loss_timed(a: RecSpaces, r1: RecSpaces, r: RecSpaces, k: PacketKind, delay: u64)
    requires
        r1.wf(),
        r1.view().loss_time == a.view().loss_time,
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r1.store(k2) == a.store(k2),
        forall|k2: PacketKind| #[trigger] r.store(k2) == r1.store(k2),
        crate::api::recovery::rec_step_loss_time(r1.view(), r.view(), k, crate::recovery::spaces::loss_time_of(r1.store(k), delay)),
    ensures
        r.view().loss_time[crate::api::recovery::sp(k)] == crate::recovery::spaces::loss_time_of(r.store(k), delay),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r.store(k2)
            == a.store(k2) && r.view().loss_time[crate::api::recovery::sp(k2)] == a.view().loss_time[crate::api::recovery::sp(k2)],
        lt_ok(a) ==> lt_ok(r),
{
    r1.lemma_wf();
    assert forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) implies #[trigger] r.store(k2)
        == a.store(k2) && r.view().loss_time[crate::api::recovery::sp(k2)] == a.view().loss_time[crate::api::recovery::sp(k2)] by {
        assert(r.store(k2) == r1.store(k2));
    }
    if lt_ok(a) {
        assert forall|k2: PacketKind| r.view().loss_time[crate::api::recovery::sp(k2)] is Some implies lt_held(#[trigger] r.store(k2)) by {
            if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
                assert(r.store(k2) == a.store(k2));
                assert(lt_held(a.store(k2)));
            } else {
                lemma_sp_inj(k2, k);
                assert(r.store(k) == r1.store(k));
            }
        }
    }
}

/// Space `k`'s loss pass at `t` (A.10 `DetectAndRemoveLostPackets`) once its largest acknowledged is known, then its
/// loss time, which is then none or later than `t` (or saturated): O(log n).
#[verifier::spinoff_prover]
pub(super) fn rs_loss_pass(r: &mut RecSpaces, k: PacketKind, t: u64, delay: u64, mad: u64, Ghost(e): Ghost<LdEnv>, Tracked(bud): Tracked<&mut Budget>)
    requires
        mad == e.mad,
        old(r).wf(),
        old(r).view().loss_time[crate::api::recovery::sp(k)] matches Some(x) && x <= t && x < u64::MAX,
        old(r).view().rtt.contains_key(e.active),
        delay == crate::api::recovery::loss_delay_spec(old(r).view().rtt[e.active]),
        old(bud).n() >= c_rs_loss(),
    ensures
        final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<crate::sent::SentRecord>(),
        final(r).wf(),
        // Every packet it declares lost is one §6.1 declares lost, by the active path's time threshold.
        ld_by(old(r).ld(), final(r).ld(), LdCause::Timer { e, t }),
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
        // Closed teardown: a timeout files no record.
        crate::api::recovery::files_no_one_rtt(old(r).view(), final(r).view()),
        lt_ok(*old(r)) ==> lt_ok(*final(r)),
        super::sizes::rs_sub(*old(r), *final(r)),
        // QC6CUT6-R6: the PTO's inputs (RFC 9002 §6.2.1) are not the loss pass's.
        final(r).view().rtt == old(r).view().rtt,
        final(r).view().pto_count == old(r).view().pto_count,
        final(r).view().last_sent == old(r).view().last_sent,
        final(r).view().probes_owed == old(r).view().probes_owed,
        final(r).view().probe_first == old(r).view().probe_first,
        final(r).view().burst_sent == old(r).view().burst_sent,
        // It declared a loss just if a batch joined the backlog.
        crate::api_spec::ld_out::ran_out(final(r).ld(), old(r).ld().steps.len() as int) == (final(r).view().backlog.len() > old(r).view().backlog.len()),
        final(r).view().backlog.len() <= old(r).view().backlog.len() ==> final(r).view().backlog == old(r).view().backlog,
        final(r).view().space_count == old(r).view().space_count,
        old(bud).n() - final(bud).n() <= c_rs_loss(),
{
    let ghost r00 = *r;
    let ghost c = LdCause::Timer { e, t };
    proof {
        lemma_by_refl(r00.ld(), c);
        crate::api_spec::ld_out::lemma_out_none(r00.ld(), r00.ld().steps.len() as int);
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
    }
    let lost = r.largest_acked_core(k).is_some();
    if lost {
        rs_lost_step(r, k, t, delay, mad, Ghost(e), Tracked(bud));
    } else {
        proof {
            super::sizes::lemma_sub_refl(r00.store(k).ents());
            r.lemma_put_off(k, e.active);
        }
    }
    let ghost r1 = *r;
    let ghost act = if lost { choose|act: LdAct| act is Lost && #[trigger] r1.ld_did(r00, act) && act->Lost_k == k && act->Lost_now == t && act->Lost_q == e.active && act->Lost_mad == mad } else { LdAct::Burst };
    proof {
        if lost {
            let n = choose|n: int| #[trigger] r1.ld_did(r00, LdAct::Lost { k, now: t, q: e.active, n, mad });
            assert(r1.ld_did(r00, LdAct::Lost { k, now: t, q: e.active, n, mad }));
            r1.lemma_did_one(r00, act);
        }
    }
    proof {
        assert forall|k2: PacketKind| #[trigger] r1.store(k2).largest_acked_spec() == r00.store(k2).largest_acked_spec()
            && r1.store(k2).next_pn_spec() == r00.store(k2).next_pn_spec() by {
            lemma_sp_inj(k2, k);
        }
    }
    r.loss_time_b(k, delay, Ghost(e.active), Tracked(bud));
    proof {
        if lost {
            r.lemma_did_passed(r1, r00, act, LdAct::LossTime { k, q: e.active }, c);
        } else {
            r.lemma_did_by(r1, LdAct::LossTime { k, q: e.active }, r00.ld(), c);
        }
        lemma_did_out(r1, *r, LdAct::LossTime { k, q: e.active }, r00.ld().steps.len() as int);
        assert(r.store(k) == r1.store(k));
        lemma_loss_timed(r00, r1, *r, k, delay);
        super::sizes::lemma_rs_sub_step(r00, *r, k);
    }
}

/// `lemma_sent_timers` on the recovery alone: a send recorded at `t >= now` leaves every space's part of the timer as it was,
/// none, or later than `now`.
proof fn lemma_sent_ld(v0: crate::api_spec::conn_api::SpecRecovery, v1: crate::api_spec::conn_api::SpecRecovery, e: LdEnv, k: PacketKind, now: u64, pn: u64, t: u64, q: PathId, size: u64, probe: bool)
    requires
        crate::api::recovery::rec_inv(v0),
        crate::api::recovery::rec_step_sent(v0, v1, k, pn, t, q, size, true, probe),
        now <= t,
    ensures
        forall|j: PacketKind|
            #[trigger] ld_term(v1, e, j) == ld_term(v0, e, j) || ld_term(v1, e, j) is None || now < ld_term(v1, e, j)->0
                || ld_term(v1, e, j) == Some(u64::MAX),
{
    assert(v1.loss_time == v0.loss_time);
    // A send moves no loss time, so no space's PTO is newly held back or let go.
    assert(rfc_loss_time_and_space(v1, e) == rfc_loss_time_and_space(v0, e));
    assert forall|j: PacketKind|
        #[trigger] ld_term(v1, e, j) == ld_term(v0, e, j) || ld_term(v1, e, j) is None || now < ld_term(v1, e, j)->0
            || ld_term(v1, e, j) == Some(u64::MAX) by {
        let x = crate::api::recovery::sp(j);
        if x != crate::api::recovery::sp(k) {
            assert(v1.space_count[x] == v0.space_count[x]);
            assert(v1.probes_owed[x] == v0.probes_owed[x]);
            assert(v1.last_sent[x] == v0.last_sent[x]);
            assert(v1.backlog == v0.backlog && v1.space_gen == v0.space_gen);
            assert(rfc_pto_time(v1, e, j) == rfc_pto_time(v0, e, j));
        } else if rfc_loss_time(v1, e, j) is None {
            assert(j == k) by {
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
            lemma_pto_pos(v1, e.active, k, e.mad);
        }
    }
}

/// `ld_env` from its parts.
pub open spec fn ld_env_of(li: bool, lh: bool, lo: bool, blocked: [bool; 3], a: PathId, mad: u64) -> LdEnv {
    LdEnv { live: seq![li, lh, lo], blocked: blocked@, active: a, mad }
}

/// What the loss detection timer runs to (RFC 9002 A.8): a loss time, or a space's PTO.
enum LdNext {
    Loss(u64),
    Pto(u64, PacketKind),
    Off,
}

/// The earlier of two spaces' times, the first at a tie (`rfc_earlier`).
fn earlier_in(a: Option<(u64, PacketKind)>, t: Option<u64>, k: PacketKind) -> (r: Option<(u64, PacketKind)>)
    ensures
        r == rfc_earlier(a, t, k),
{
    match (a, t) {
        (Some(x), Some(y)) => if y < x.0 { Some((y, k)) } else { a },
        (None, Some(y)) => Some((y, k)),
        (_, None) => a,
    }
}

/// `SetLossDetectionTimer` (A.8) on no budget: every space's loss time first, a PTO only when none is set. O(1).
fn ld_next(r: &RecSpaces, li: bool, lh: bool, lo: bool, blocked: [bool; 3], a: PathId, mad: u64) -> (x: LdNext)
    requires
        r.wf(),
        r.view().rtt.contains_key(a),
    ensures
        ({
            let (v, e) = (r.view(), ld_env_of(li, lh, lo, blocked, a, mad));
            match rfc_loss_time_and_space(v, e) {
                Some(p) => x == LdNext::Loss(p.0),
                None => match rfc_pto_time_and_space(v, e) {
                    Some(p) => x == LdNext::Pto(p.0, p.1),
                    None => x == LdNext::Off,
                },
            }
        }),
{
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    let ti = if li { r.timer_core(i, a, mad) } else { (None, None) };
    let th = if lh { r.timer_core(h, a, mad) } else { (None, None) };
    let to = if lo { r.timer_core(o, a, mad) } else { (None, None) };
    let ghost (v, e) = (r.view(), ld_env_of(li, lh, lo, blocked, a, mad));
    proof {
        assert(ti.0 == rfc_loss_time(v, e, i) && (if blocked[0] { None } else { ti.1 }) == rfc_pto_time(v, e, i));
        assert(th.0 == rfc_loss_time(v, e, h) && (if blocked[1] { None } else { th.1 }) == rfc_pto_time(v, e, h));
        assert(to.0 == rfc_loss_time(v, e, o) && (if blocked[2] { None } else { to.1 }) == rfc_pto_time(v, e, o));
    }
    let loss = earlier_in(earlier_in(earlier_in(None, ti.0, i), th.0, h), to.0, o);
    if let Some((t, _)) = loss {
        return LdNext::Loss(t);
    }
    let pi = if blocked[0] { None } else { ti.1 };
    let ph = if blocked[1] { None } else { th.1 };
    let po = if blocked[2] { None } else { to.1 };
    match earlier_in(earlier_in(earlier_in(None, pi, i), ph, h), po, o) {
        Some((t, k)) => LdNext::Pto(t, k),
        None => LdNext::Off,
    }
}

/// What the loss passes and a PTO both leave of the recovery from `a` to `b`.
pub open spec fn ran_frame(a: RecSpaces, b: RecSpaces) -> bool {
    &&& crate::recovery::spaces::epochs_kept(a.view(), b.view())
    &&& crate::api::recovery::rec_weight(b.view()) <= crate::api::recovery::rec_weight(a.view())
    &&& forall|k2: PacketKind| #[trigger] b.store(k2).next_pn_spec() == a.store(k2).next_pn_spec()
    &&& forall|k2: PacketKind| #[trigger] b.pieces(k2) == a.pieces(k2)
    &&& b.view().space_gen == a.view().space_gen
    &&& b.view().cc.dom() == a.view().cc.dom()
    &&& lt_ok(a) ==> lt_ok(b)
    &&& super::sizes::rs_sub(a, b)
    &&& forall|k2: PacketKind| #[trigger] b.store(k2).largest_acked_spec() == a.store(k2).largest_acked_spec()
    &&& b.view().rtt == a.view().rtt
    &&& a.view().pto_count <= b.view().pto_count
    &&& crate::api_spec::ld_run::ld_quiet(a.ld(), b.ld())
    &&& b.view().last_sent == a.view().last_sent
    &&& b.view().burst_sent == a.view().burst_sent
}

/// `rs_loss_pass` once the space's loss time is reached, else nothing (A.9 looks for losses only in a space whose loss time it is).
#[verifier::spinoff_prover]
fn rs_loss_due(r: &mut RecSpaces, k: PacketKind, t: u64, delay: u64, mad: u64, Ghost(e): Ghost<LdEnv>, Tracked(bud): Tracked<&mut Budget>)
    requires
        mad == e.mad,
        old(r).wf(),
        old(r).view().rtt.contains_key(e.active),
        delay == crate::api::recovery::loss_delay_spec(old(r).view().rtt[e.active]),
        old(bud).n() >= c_rs_loss(),
    ensures
        final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<crate::sent::SentRecord>(),
        final(r).wf(),
        // Every packet it declares lost is one §6.1 declares lost, by the active path's time threshold.
        ld_by(old(r).ld(), final(r).ld(), LdCause::Timer { e, t }),
        crate::recovery::spaces::epochs_kept(old(r).view(), final(r).view()),
        crate::api::recovery::rec_weight(final(r).view()) <= crate::api::recovery::rec_weight(old(r).view()),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).next_pn_spec() == old(r).store(k2).next_pn_spec(),
        forall|k2: PacketKind| #[trigger] final(r).pieces(k2) == old(r).pieces(k2),
        final(r).view().space_gen == old(r).view().space_gen,
        final(r).view().cc.dom() == old(r).view().cc.dom(),
        final(r).clock() == old(r).clock(),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        final(r).view().loss_time[crate::api::recovery::sp(k)] matches Some(x) ==> t < x || x == u64::MAX,
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] final(r).store(k2)
            == old(r).store(k2) && final(r).view().loss_time[crate::api::recovery::sp(k2)] == old(r).view().loss_time[crate::api::recovery::sp(k2)],
        lt_ok(*old(r)) ==> lt_ok(*final(r)),
        super::sizes::rs_sub(*old(r), *final(r)),
        // QC6CUT6-R6: the PTO's inputs (RFC 9002 §6.2.1) are not the loss pass's.
        final(r).view().rtt == old(r).view().rtt,
        final(r).view().pto_count == old(r).view().pto_count,
        final(r).view().last_sent == old(r).view().last_sent,
        final(r).view().probes_owed == old(r).view().probes_owed,
        final(r).view().probe_first == old(r).view().probe_first,
        final(r).view().burst_sent == old(r).view().burst_sent,
        // It declared a loss just if a batch joined the backlog.
        crate::api_spec::ld_out::ran_out(final(r).ld(), old(r).ld().steps.len() as int) == (final(r).view().backlog.len() > old(r).view().backlog.len()),
        final(r).view().backlog.len() <= old(r).view().backlog.len() ==> final(r).view().backlog == old(r).view().backlog,
        final(r).view().space_count == old(r).view().space_count,
        old(bud).n() - final(bud).n() <= c_rs_loss(),
{
    if let Some(x) = r.loss_time_core(k) {
        if x <= t && x < u64::MAX {
            rs_loss_pass(r, k, t, delay, mad, Ghost(e), Tracked(bud));
            return;
        }
    }
    proof {
        lemma_by_refl(r.ld(), LdCause::Timer { e, t });
        crate::api_spec::ld_out::lemma_out_none(r.ld(), r.ld().steps.len() as int);
        super::sizes::lemma_rs_sub_refl(*r);
    }
}

/// The loss pass at `t` (RFC 9002 A.10) of every space whose loss time is reached, on the active path's `delay`: each loss time left is after `t` (or
/// saturated).
fn rs_loss_all(r: &mut RecSpaces, t: u64, delay: u64, mad: u64, Ghost(e): Ghost<LdEnv>, Tracked(bud): Tracked<&mut Budget>)
    requires
        mad == e.mad,
        old(r).wf(),
        old(r).view().rtt.contains_key(e.active),
        delay == crate::api::recovery::loss_delay_spec(old(r).view().rtt[e.active]),
        old(bud).n() >= 3 * c_rs_loss(),
    ensures
        crate::api::recovery::files_no_one_rtt(old(r).view(), final(r).view()),
        final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<crate::sent::SentRecord>(),
        final(r).wf(),
        // Every packet it declares lost is one §6.1 declares lost, by the active path's time threshold.
        ld_by(old(r).ld(), final(r).ld(), LdCause::Timer { e, t }),
        ran_frame(*old(r), *final(r)),
        forall|k2: PacketKind| (#[trigger] final(r).view().loss_time[crate::api::recovery::sp(k2)] matches Some(x) ==> t < x || x == u64::MAX),
        final(r).view().pto_count == old(r).view().pto_count,
        final(r).view().probes_owed == old(r).view().probes_owed,
        final(r).view().probe_first == old(r).view().probe_first,
        // It declared a loss just if a batch joined the backlog.
        crate::api_spec::ld_out::ran_out(final(r).ld(), old(r).ld().steps.len() as int) == (final(r).view().backlog.len() > old(r).view().backlog.len()),
        final(r).view().backlog.len() <= old(r).view().backlog.len() ==> final(r).view().backlog == old(r).view().backlog,
        final(r).view().space_count == old(r).view().space_count,
        old(bud).n() - final(bud).n() <= 3 * c_rs_loss(),
{
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    rs_loss_due(r, i, t, delay, mad, Ghost(e), Tracked(bud));
    let ghost r0 = *r;
    rs_loss_due(r, h, t, delay, mad, Ghost(e), Tracked(bud));
    proof {
        assert(crate::api::recovery::sp(i) != crate::api::recovery::sp(h));
        assert(r.store(i) == r0.store(i));
        assert(r.view().loss_time[crate::api::recovery::sp(i)] == r0.view().loss_time[crate::api::recovery::sp(i)]);
    }
    let ghost r1 = *r;
    rs_loss_due(r, o, t, delay, mad, Ghost(e), Tracked(bud));
    let ghost v = r.view();
    proof {
        // Each pass leaves the others' loss times, so after the three every loss time is none or after `t`.
        assert(crate::api::recovery::sp(i) != crate::api::recovery::sp(o));
        assert(crate::api::recovery::sp(h) != crate::api::recovery::sp(o));
        assert(r.store(i) == r1.store(i));
        assert(r.store(h) == r1.store(h));
        assert forall|k2: PacketKind| (#[trigger] v.loss_time[crate::api::recovery::sp(k2)] matches Some(x) ==> t < x || x == u64::MAX) by {
            match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        lemma_by_trans(old(r).ld(), r0.ld(), r1.ld(), LdCause::Timer { e, t });
        lemma_by_trans(old(r).ld(), r1.ld(), r.ld(), LdCause::Timer { e, t });
        lemma_out_by(old(r).ld(), r0.ld(), r1.ld(), LdCause::Timer { e, t });
        lemma_out_by(old(r).ld(), r1.ld(), r.ld(), LdCause::Timer { e, t });
        super::sizes::lemma_rs_sub_trans(*old(r), r0, r1);
        super::sizes::lemma_rs_sub_trans(*old(r), r1, *r);
    }
}

/// The timer ran out from `a` to `c` just if it did from `a` to `b` or from there.
proof fn lemma_out_by(a: crate::api_spec::ld_run::LdRun, b: crate::api_spec::ld_run::LdRun, c: crate::api_spec::ld_run::LdRun, w: LdCause)
    requires
        ld_by(a, b, w),
        ld_by(b, c, w),
    ensures
        crate::api_spec::ld_out::ran_out(c, a.steps.len() as int) == (crate::api_spec::ld_out::ran_out(b, a.steps.len() as int)
            || crate::api_spec::ld_out::ran_out(c, b.steps.len() as int)),
{
    reveal(ld_by);
    crate::api_spec::ld_out::lemma_out_grew(a, b, c);
}

/// The PTO branch of A.9 at `t`, once the loss passes ran, and whether it fired: O(1).
#[verifier::spinoff_prover]
fn rs_pto_pass(r: &mut RecSpaces, t: u64, li: bool, lh: bool, lo: bool, blocked: [bool; 3], a: PathId, mad: u64, Tracked(bud): Tracked<&mut Budget>) -> (d: bool)
    requires
        lo ==> old(r).view().space_gen[0] > 0 && old(r).view().space_gen[1] > 0,
        old(r).wf(),
        old(r).view().rtt.contains_key(a),
        old(bud).n() >= crate::api::cost::x_rec(0),
    ensures
        crate::api::recovery::files_no_one_rtt(old(r).view(), final(r).view()),
        final(bud).asked() <= old(bud).asked(),
        final(r).wf(),
        ld_by(old(r).ld(), final(r).ld(), LdCause::Timer { e: ld_env_of(li, lh, lo, blocked, a, mad), t }),
        crate::recovery::spaces::epochs_kept(old(r).view(), final(r).view()),
        crate::api::recovery::rec_weight(final(r).view()) <= crate::api::recovery::rec_weight(old(r).view()),
        forall|k2: PacketKind| #[trigger] final(r).store(k2) == old(r).store(k2),
        forall|k2: PacketKind| #[trigger] final(r).pieces(k2) == old(r).pieces(k2),
        final(r).view() == rfc_pto_timeout(old(r).view(), ld_env_of(li, lh, lo, blocked, a, mad), t),
        d == crate::api_spec::ld_out::ran_out(final(r).ld(), old(r).ld().steps.len() as int),
        !d ==> final(r).view() == old(r).view(),
        old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
{
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    let ghost o0 = *r;
    let ghost e = ld_env_of(li, lh, lo, blocked, a, mad);
    let ghost c = LdCause::Timer { e, t };
    proof {
        lemma_by_refl(o0.ld(), c);
        crate::api_spec::ld_out::lemma_out_none(o0.ld(), o0.ld().steps.len() as int);
    }
    let next = ld_next(r, li, lh, lo, blocked, a, mad);
    if let LdNext::Pto(d, k0) = next {
        if d <= t {
            // The timer's space fires, one backoff step; the others with data in flight send a probe beside it (§6.2.4).
            let ps = [li && !r.store_empty_core(i), lh && !r.store_empty_core(h), lo && !r.store_empty_core(o)];
            proof {
                r.lemma_flight_store(i);
                r.lemma_flight_store(h);
                r.lemma_flight_store(o);
                assert(ps@ =~= rfc_probe_spaces(r.view(), ld_env_of(li, lh, lo, blocked, a, mad)));
            }
            r.on_pto_fired_b(k0, ps, Ghost(e), Ghost(t), Tracked(bud));
            proof {
                r.lemma_did_by(o0, LdAct::Pto { e, t }, o0.ld(), c);
                lemma_did_out(o0, *r, LdAct::Pto { e, t }, o0.ld().steps.len() as int);
            }
            return true;
        }
    }
    false
}

/// `rs_pto_pass`'s step keeps `ran_frame`, and leaves the timer later than `t`.
proof fn lemma_pto_pass(a: RecSpaces, b: RecSpaces, e: LdEnv, t: u64)
    requires
        a.wf(),
        b.wf(),
        crate::api_spec::ld_run::ld_quiet(a.ld(), b.ld()),
        crate::recovery::spaces::epochs_kept(a.view(), b.view()),
        crate::api::recovery::rec_weight(b.view()) <= crate::api::recovery::rec_weight(a.view()),
        forall|k2: PacketKind| #[trigger] b.store(k2) == a.store(k2),
        forall|k2: PacketKind| #[trigger] b.pieces(k2) == a.pieces(k2),
        b.view() == rfc_pto_timeout(a.view(), e, t),
        forall|k2: PacketKind| (#[trigger] a.view().loss_time[crate::api::recovery::sp(k2)] matches Some(x) ==> t < x || x == u64::MAX),
    ensures
        ran_frame(a, b),
        b.view().loss_time == a.view().loss_time,
        forall|k: PacketKind| later(#[trigger] ld_term(b.view(), e, k), t),
{
    let v = a.view();
    a.lemma_wf();
    assert forall|k2: PacketKind| later(#[trigger] rfc_loss_time(v, e, k2), t) by {
        assert(v.loss_time[crate::api::recovery::sp(k2)] matches Some(x) ==> t < x || x == u64::MAX);
    }
    lemma_pto_timeout_later(v, e, t);
    super::sizes::lemma_rs_sub_eq(a, b);
}

/// The work of `rs_timeout_b` on the recovery itself, with the spaces' liveness `li`, `lh`, `lo`, those §8.1 holds back, the
/// active path `a` and the peer's `mad`.
fn rs_timeout_r(
    r: &mut RecSpaces,
    t: u64,
    li: bool,
    lh: bool,
    lo: bool,
    blocked: [bool; 3],
    a: PathId,
    mad: u64,
    Tracked(bud): Tracked<&mut Budget>,
) -> (d: bool)
    requires
        lo ==> old(r).view().space_gen[0] > 0 && old(r).view().space_gen[1] > 0,
        old(r).wf(),
        old(r).view().cc.contains_key(a),
        old(r).view().rtt.contains_key(a),
        old(bud).n() >= c_rs_timeout(),
    ensures
        final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<crate::sent::SentRecord>(),
        final(r).wf(),
        ld_by(old(r).ld(), final(r).ld(), LdCause::Timer { e: ld_env_of(li, lh, lo, blocked, a, mad), t }),
        crate::recovery::spaces::epochs_kept(old(r).view(), final(r).view()),
        crate::api::recovery::rec_weight(final(r).view()) <= crate::api::recovery::rec_weight(old(r).view()),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).next_pn_spec() == old(r).store(k2).next_pn_spec(),
        forall|k2: PacketKind| #[trigger] final(r).pieces(k2) == old(r).pieces(k2),
        final(r).view().space_gen == old(r).view().space_gen,
        final(r).view().cc.dom() == old(r).view().cc.dom(),
        forall|k: PacketKind| later(#[trigger] ld_term(final(r).view(), ld_env_of(li, lh, lo, blocked, a, mad), k), t),
        // A.9: a PTO fires exactly when it expired with no loss time set in any space, one per expiry.
        pto_ran(old(r).view(), final(r).view(), ld_env_of(li, lh, lo, blocked, a, mad), t),
        // Closed teardown: a timeout files no record.
        crate::api::recovery::files_no_one_rtt(old(r).view(), final(r).view()),
        lt_ok(*old(r)) ==> lt_ok(*final(r)),
        super::sizes::rs_sub(*old(r), *final(r)),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        // QC6CUT6-R6: a PTO only backs off (§6.2.1); the RTT estimates stay.
        final(r).view().rtt == old(r).view().rtt,
        old(r).view().pto_count <= final(r).view().pto_count,
        final(r).view().burst_sent == old(r).view().burst_sent,
        // Whether it declared a loss or a PTO; if not, what is in flight stays as it was.
        d == crate::api_spec::ld_out::ran_out(final(r).ld(), old(r).ld().steps.len() as int),
        !d ==> final(r).view().backlog == old(r).view().backlog && final(r).view().space_count == old(r).view().space_count,
        old(bud).n() - final(bud).n() <= c_rs_timeout(),
{
    proof {
        crate::api::cost::lemma_rec_cost_values();
    }
    let delay = r.rec().loss_delay(a, Tracked(bud));
    let n0 = r.batches_core();
    rs_loss_all(r, t, delay, mad, Ghost(ld_env_of(li, lh, lo, blocked, a, mad)), Tracked(bud));
    let ghost r1 = *r;
    let n1 = r.batches_core();
    let fired = rs_pto_pass(r, t, li, lh, lo, blocked, a, mad, Tracked(bud));
    proof {
        lemma_by_trans(old(r).ld(), r1.ld(), r.ld(), LdCause::Timer { e: ld_env_of(li, lh, lo, blocked, a, mad), t });
        lemma_out_by(old(r).ld(), r1.ld(), r.ld(), LdCause::Timer { e: ld_env_of(li, lh, lo, blocked, a, mad), t });
        lemma_pto_pass(r1, *r, ld_env_of(li, lh, lo, blocked, a, mad), t);
        let (v0, v, w) = (old(r).view(), r1.view(), r.view());
        assert(crate::api_spec::conn_api::SpecRecovery { pto_count: v0.pto_count, probes_owed: v0.probes_owed, probe_first: v0.probe_first, ..w } == v);
        super::sizes::lemma_rs_sub_trans(*old(r), r1, *r);
        assert forall|k2: PacketKind| #[trigger] r.store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec()
            && r.store(k2).next_pn_spec() == old(r).store(k2).next_pn_spec() by {
            assert(r1.store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec());
            assert(r1.store(k2).next_pn_spec() == old(r).store(k2).next_pn_spec());
        }
    }
    n1 > n0 || fired
}

/// ... and then, if it declared a loss or a PTO, a new burst allowance opens (RFC 9002 §7.7).
#[verifier::spinoff_prover]
fn rs_timeout_new(
    r: &mut RecSpaces,
    t: u64,
    li: bool,
    lh: bool,
    lo: bool,
    blocked: [bool; 3],
    a: PathId,
    mad: u64,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        lo ==> old(r).view().space_gen[0] > 0 && old(r).view().space_gen[1] > 0,
        old(r).wf(),
        old(r).view().cc.contains_key(a),
        old(r).view().rtt.contains_key(a),
        old(bud).n() >= c_timeout_rs(),
    ensures
        final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<crate::sent::SentRecord>(),
        final(r).wf(),
        ld_by(old(r).ld(), final(r).ld(), LdCause::Timer { e: ld_env_of(li, lh, lo, blocked, a, mad), t }),
        crate::recovery::spaces::epochs_kept(old(r).view(), final(r).view()),
        crate::api::recovery::rec_weight(final(r).view()) <= crate::api::recovery::rec_weight(old(r).view()),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).next_pn_spec() == old(r).store(k2).next_pn_spec(),
        forall|k2: PacketKind| #[trigger] final(r).pieces(k2) == old(r).pieces(k2),
        final(r).view().space_gen == old(r).view().space_gen,
        final(r).view().cc.dom() == old(r).view().cc.dom(),
        forall|k: PacketKind| later(#[trigger] ld_term(final(r).view(), ld_env_of(li, lh, lo, blocked, a, mad), k), t),
        pto_ran(old(r).view(), final(r).view(), ld_env_of(li, lh, lo, blocked, a, mad), t),
        // Closed teardown: a timeout files no record.
        crate::api::recovery::files_no_one_rtt(old(r).view(), final(r).view()),
        lt_ok(*old(r)) ==> lt_ok(*final(r)),
        super::sizes::rs_sub(*old(r), *final(r)),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        final(r).view().rtt == old(r).view().rtt,
        old(r).view().pto_count <= final(r).view().pto_count,
        final(r).view().burst_sent == if crate::api_spec::ld_out::ran_out(final(r).ld(), old(r).ld().steps.len() as int) { 0 } else { old(r).view().burst_sent },
        crate::api::recovery::burst_kept(old(r).view(), final(r).view()),
        old(bud).n() - final(bud).n() <= c_timeout_rs(),
{
    let ghost r0 = *r;
    let ghost e = ld_env_of(li, lh, lo, blocked, a, mad);
    let ghost cz = LdCause::Timer { e, t };
    proof { crate::api::cost::lemma_rec_cost_values(); }
    let d = rs_timeout_r(r, t, li, lh, lo, blocked, a, mad, Tracked(bud));
    let ghost r1 = *r;
    if d {
        r.burst_reset_b(Tracked(bud));
        proof {
            r.lemma_did_by(r1, LdAct::Burst, r0.ld(), cz);
            lemma_by_len(r0.ld(), r1.ld(), cz);
            lemma_did_out(r1, *r, LdAct::Burst, r0.ld().steps.len() as int);
            super::sizes::lemma_rs_sub_eq(r1, *r);
            super::sizes::lemma_rs_sub_trans(r0, r1, *r);
            let (v1, w) = (r1.view(), r.view());
            assert(w == crate::api_spec::conn_api::SpecRecovery { burst_sent: 0, ..v1 });
            assert forall|k: PacketKind| later(#[trigger] ld_term(w, e, k), t) by {
                lemma_term_burst(v1, w, e, k);
            }
            let v0 = r0.view();
            let m1 = crate::api_spec::conn_api::SpecRecovery { pto_count: v0.pto_count, probes_owed: v0.probes_owed, probe_first: v0.probe_first, ..v1 };
            let m0 = crate::api_spec::conn_api::SpecRecovery { pto_count: v0.pto_count, probes_owed: v0.probes_owed, probe_first: v0.probe_first, ..w };
            lemma_timeout_burst(m1, m0, e, t);
            assert forall|k2: PacketKind| #[trigger] r.store(k2).next_pn_spec() == r0.store(k2).next_pn_spec() && r.store(k2).largest_acked_spec()
                == r0.store(k2).largest_acked_spec() by {
                assert(r.store(k2) == r1.store(k2));
            }
            assert forall|k2: PacketKind| #[trigger] r.pieces(k2) == r0.pieces(k2) by {
                assert(r.pieces(k2) == r1.pieces(k2));
            }
        }
    } else {
        proof {
            assert forall|k: PacketKind| #[trigger] crate::api::recovery::rec_flight(r0.view(), k) implies crate::api::recovery::rec_flight(r.view(), k) by {
                assert(r.view().space_gen == r0.view().space_gen);
            }
            crate::api::recovery::lemma_burst_flight(r0.view(), r.view());
        }
    }
}

/// The timer reads nothing of the burst allowance.
proof fn lemma_term_burst(v: crate::api_spec::conn_api::SpecRecovery, w: crate::api_spec::conn_api::SpecRecovery, e: LdEnv, k: PacketKind)
    requires
        w == (crate::api_spec::conn_api::SpecRecovery { burst_sent: 0, ..v }),
    ensures
        ld_term(w, e, k) == ld_term(v, e, k),
{
    assert forall|j: PacketKind| #[trigger] crate::api::recovery::rec_flight(w, j) == crate::api::recovery::rec_flight(v, j) by {}
}

proof fn lemma_timeout_burst(v: crate::api_spec::conn_api::SpecRecovery, w: crate::api_spec::conn_api::SpecRecovery, e: LdEnv, t: u64)
    requires
        w == (crate::api_spec::conn_api::SpecRecovery { burst_sent: 0, ..v }),
    ensures
        rfc_pto_timeout(w, e, t) == (crate::api_spec::conn_api::SpecRecovery { burst_sent: 0, ..rfc_pto_timeout(v, e, t) }),
{
    assert forall|j: PacketKind| #[trigger] crate::api::recovery::rec_flight(w, j) == crate::api::recovery::rec_flight(v, j) by {}
}

impl Connection {
    /// RFC 9002 A.9 on `rs` at `t`: every space's loss pass, then, when no loss time is left in any space and the earliest
    /// PTO has expired, that PTO (`pto_ran`: one space's, one backoff step, §6.2.1). After it the loss detection timer is
    /// later than `t`. If it declared a loss or a PTO a new burst allowance opens (RFC 9002 §7.7), and by no other timer.
    #[verifier::spinoff_prover]
    pub(super) fn rs_timeout_b(&mut self, t: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).lc.phase_spec() is Open,
            old(bud).n() >= c_timeout_rs(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<crate::sent::SentRecord>(),
            final(self).wf(),
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).pto_kept(*old(self)),
            forall|k: PacketKind| later(#[trigger] final(self).rs_term(k), t),
            pto_ran(old(self).rs.view(), final(self).rs.view(), final(self).ld_env(), t),
            ld_by(old(self).rs.ld(), final(self).rs.ld(), LdCause::Timer { e: final(self).ld_env(), t }),
            final(self).rs.view().burst_sent == if crate::api_spec::ld_out::ran_out(final(self).rs.ld(), old(self).rs.ld().steps.len() as int) { 0 } else { old(self).rs.view().burst_sent },
            old(bud).n() - final(bud).n() <= c_timeout_rs(),
    {
        let ghost c0 = *self;
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
        }
        let (li, lh, lo, blocked, a, mad) = self.ld_parts();
        let ghost e = self.ld_env();
        rs_timeout_new(&mut self.rs, t, li, lh, lo, blocked, a, mad, Tracked(bud));
        proof {
            super::sizes::lemma_sizes_ok_sub(c0.out_log@, c0.rs, self.rs);
            super::sizes::lemma_rs_sub_empty(c0.rs, self.rs);
            Connection::lemma_rs_conn(c0, *self);
            assert(self.ld_env() == e);
            assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), t) by {
                assert(later(ld_term(self.rs.view(), e, k), t));
            }
        }
    }
}

impl Connection {
    /// The active path has an estimator.
    proof fn lemma_active_rtt(&self)
        requires
            self.wf(),
        ensures
            self.rs.ld().now_state().v.rtt.contains_key(self.ld_env().active),
    {
        reveal(parts::wf_pn);
        reveal(parts::wf_parts);
        self.paths.lemma_wf();
        self.rs.lemma_wf();
        crate::api_spec::evict::lemma_slots(self.paths.ids());
        self.rs.lemma_ld_state();
        assert(self.paths.ids().contains(self.paths.active_spec()));
        assert(self.rs.view().cc.contains_key(path_slot(self.paths.active_spec())));
    }

    /// The history's last state counts the burst that recovery does.
    proof fn lemma_burst_state(&self)
        requires
            self.wf(),
        ensures
            self.rs.ld().now_state().v.burst_sent == self.rs.view().burst_sent,
    {
        reveal(parts::wf_pn);
        self.rs.lemma_wf();
        self.rs.lemma_ld_state();
    }

    /// Where a probe is let out the active path has room.
    proof fn lemma_active_room(&self)
        requires
            self.wf(),
        ensures
            let_out(self.view_spec(), self.ld_env()),
    {
        reveal(parts::wf_parts);
        reveal(let_out);
        self.paths.lemma_wf();
        let a = self.paths.active_spec();
        assert(self.paths.ids().contains(a));
        if exists|i: int| 0 <= i < 3 && !#[trigger] self.ld_env().blocked[i] {
            self.paths.lemma_room_of(a);
            assert(self.view_spec().paths.paths.has(a));
        }
    }

    /// `on_timeout` on the budget: the timers on `rs` at a constant cost (QC6-CUT5).
    pub fn on_timeout_b(&mut self, now: u64, rand: &[u8; RAND_LEN], ids: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_timeout(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * crate::avl::node_bytes::<crate::sent::SentRecord>() + 32 + 2 * crate::ask::m_cid(),
            Self::on_timeout_ensures(*old(self), *final(self), now, rand),
            crate::api_spec::conn_paths::v_armed(final(self).view_spec()),
            ids && final(self).phase_spec() is Open ==> crate::api_spec::conn_paths::v_short_refused(old(self).view_spec(), final(self).view_spec(), rand@),
            old(bud).n() - final(bud).n() <= c_timeout(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_ended_less(old(self).view_spec(), final(self).view_spec()),
            conn_owed_kept(old(self).view_spec(), final(self).view_spec()),
            conn_ld_timed(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2) and the streams' step (G1): kept, or closed with no event.
            crate::api_spec::conn_step::frame_on_timeout(old(self).view_spec(), final(self).view_spec()),
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            // RFC 9000 §8.2.4: a validation abandoned once its time is over; §8.2.1: one started, after a fall back.
            crate::api_spec::conn_paths::conn_paths_timed(old(self).view_spec(), final(self).view_spec()),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            conn_judges_kept(old(self).view_spec(), final(self).view_spec()),
            // N7 (COORD-R3): no path added or removed (a failed one is kept, §8.2.4).
            crate::api_spec::conn_paths::conn_paths_timer(old(self).view_spec(), final(self).view_spec(), rand@),
            // N9: the CIDs issued are `rand`'s.
            conn_issued_by(old(self).view_spec(), final(self).view_spec(), rand_cids(rand@)),
            conn_ids_kept(old(self).view_spec(), final(self).view_spec()),
            // no draw for connection IDs: none is issued
            !ids ==> final(self).view_spec().cids.issued_g == old(self).view_spec().cids.issued_g,
    {
        let ghost o_rk = *self;
        let before = self.paths.active();
        let r_rk = {
            self.on_timeout_body_b(now, rand, ids, Tracked(bud));
            proof { Connection::lemma_conn_opened(o_rk, *self); reveal(Connection::moved_timeout); }
        };
        proof { Connection::lemma_ended_less_view(o_rk, *self); lemma_rs_kept_view(o_rk, *self); Connection::lemma_issued_by_fields(o_rk, *self, rand@); Connection::lemma_ids_fields(o_rk, *self, rand_cids(rand@)); reveal(Connection::moved_timeout); Connection::lemma_op_chals_kept(o_rk, *self, rand@); super::bridge::lemma_bridge_ld_env(); super::bridge::lemma_bridge_now_spec(); super::bridge::lemma_bridge_pto_spec(); self.lemma_active_rtt(); self.lemma_active_room(); self.lemma_burst_state(); o_rk.lemma_burst_state(); }
        let ghost m = *self;
        proof {
            crate::api_spec::conn_paths::lemma_kept_timer(o_rk.view_spec(), m.view_spec(), rand@);
        }
        self.timeout_probe(before, rand);
        proof { Connection::lemma_probed_timeout(o_rk, m, *self, now, rand); }
        r_rk
    }

    /// `fallback_target` reads which paths are usable.
    proof fn lemma_target_same(hist: Seq<PathId>, a: crate::path::Paths, b: crate::path::Paths)
        requires
            a.ids() == b.ids(),
            forall|q: PathId| #[trigger] crate::api_spec::p10a::usable(b, q) == crate::api_spec::p10a::usable(a, q),
        ensures
            crate::api_spec::p10a::fallback_target(hist, b) == crate::api_spec::p10a::fallback_target(hist, a),
        decreases hist.len(),
    {
        if hist.len() > 0 {
            let q = hist.last();
            assert(crate::api_spec::p10a::usable(b, q) == crate::api_spec::p10a::usable(a, q));
            Connection::lemma_target_same(hist.drop_last(), a, b);
        }
    }

    /// `homed_target` reads, of the paths as they are, which are usable.
    proof fn lemma_homed_usable(hist: Seq<PathId>, a: crate::path::Paths, b: crate::path::Paths, o: crate::path::Paths)
        requires
            forall|q: PathId| #[trigger] crate::api_spec::p10a::usable(b, q) == crate::api_spec::p10a::usable(a, q),
        ensures
            crate::api_spec::p10a::homed_target(hist, b, o) == crate::api_spec::p10a::homed_target(hist, a, o),
        decreases hist.len(),
    {
        if hist.len() > 0 {
            let q = hist.last();
            assert(crate::api_spec::p10a::usable(b, q) == crate::api_spec::p10a::usable(a, q));
            Connection::lemma_homed_usable(hist.drop_last(), a, b, o);
        }
    }

    /// What a timeout ensured before its last step (`timeout_probe`), it ensures after: that step starts a challenge and no more.
    #[verifier::spinoff_prover]
    proof fn lemma_probed_timeout(o: Connection, m: Connection, c: Connection, now: u64, rand: &[u8; RAND_LEN])
        requires
            crate::api_spec::conn_paths::v_armed(m.view_spec()),
            Connection::on_timeout_ensures(o, m, now, rand),
            o.wf(),
            o.settled(),
            m.wf(),
            Connection::rs_kept(o, m),
            conn_rec_kept(o.view_spec(), m.view_spec()),
            conn_ended_less(o.view_spec(), m.view_spec()),
            conn_owed_kept(o.view_spec(), m.view_spec()),
            conn_ld_timed(o.view_spec(), m.view_spec()),
            crate::api_spec::conn_step::frame_on_timeout(o.view_spec(), m.view_spec()),
            conn_peer_step(o.view_spec(), m.view_spec()),
            crate::api_spec::conn_paths::conn_paths_timed(o.view_spec(), m.view_spec()),
            conn_hist_step(o.view_spec(), m.view_spec(), ISet::empty(), None),
            conn_turn(o.view_spec(), m.view_spec()),
            conn_judges_kept(o.view_spec(), m.view_spec()),
            conn_paths_kept(o.view_spec(), m.view_spec()),
            conn_issued_by(o.view_spec(), m.view_spec(), rand_cids(rand@)),
            conn_ids_kept(o.view_spec(), m.view_spec()),
            // the last step
            c == (Connection { paths: c.paths, ..m }),
            c.wf(),
            c.settled(),
            c.frames_kept(m),
            c.amp_grew(m),
            c.paths.active_spec() == m.paths.active_spec(),
            c.paths.ids() == m.paths.ids(),
            c.paths.hist_spec() == m.paths.hist_spec(),
            !(m.lc.phase_spec() is Open) ==> c == m,
            c.ld_env() == m.ld_env(),
            c != m ==> c.paths.has(c.paths.active_spec()) && c.paths.path(c.paths.active_spec()).state is Validated,
            forall|q: PathId| #[trigger] c.paths.path(q).dcid == m.paths.path(q).dcid,
            forall|q: PathId| #[trigger] c.paths.path(q).state == m.paths.path(q).state && c.paths.path(q).mtu_failed == m.paths.path(q).mtu_failed
                && (crate::path::timed(c.paths.path(q)) ==> c.paths.path(q) == m.paths.path(q)),
            crate::api_spec::path_heard::paths_step(m.paths, c.paths, crate::api_spec::path_heard::PathWhy::Packet, m.now, rand@),
            crate::api_spec::path_heard::chals_held(m.paths, c.paths),
            crate::conn::chals_from(m.paths, c.paths, rand@, 0, 1),
            crate::api_spec::path_heard::chals_held(m.paths, c.paths),
            forall|q: PathId| #[trigger] c.paths.chals(q) != m.paths.chals(q) ==> q == c.paths.active_spec() && q != o.paths.active_spec(),
            crate::api_spec::path_heard::chals_held(m.paths, c.paths),
        ensures
            crate::api_spec::conn_paths::v_armed(c.view_spec()),
            Connection::on_timeout_ensures(o, c, now, rand),
            Connection::rs_kept(o, c),
            conn_rec_kept(o.view_spec(), c.view_spec()),
            conn_ended_less(o.view_spec(), c.view_spec()),
            conn_owed_kept(o.view_spec(), c.view_spec()),
            conn_ld_timed(o.view_spec(), c.view_spec()),
            crate::api_spec::conn_step::frame_on_timeout(o.view_spec(), c.view_spec()),
            conn_peer_step(o.view_spec(), c.view_spec()),
            crate::api_spec::conn_paths::conn_paths_timed(o.view_spec(), c.view_spec()),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), None),
            conn_turn(o.view_spec(), c.view_spec()),
            conn_judges_kept(o.view_spec(), c.view_spec()),
            crate::api_spec::conn_paths::conn_paths_timer(o.view_spec(), c.view_spec(), rand@),
            conn_issued_by(o.view_spec(), c.view_spec(), rand_cids(rand@)),
            conn_ids_kept(o.view_spec(), c.view_spec()),
    {
        let (x, y, z) = (o.view_spec(), m.view_spec(), c.view_spec());
        let w = crate::api_spec::path_heard::PathWhy::Timer(x.v_pto_spec());
        assert(z == crate::api_spec::conn_view::SpecConn { paths: crate::api_spec::conn_view::SpecPaths { paths: c.paths, ..y.paths }, ..y });
        assert(crate::api_spec::conn_paths::v_armed(z)) by {
            reveal(crate::api_spec::conn_paths::v_armed);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(y);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(z);
        }
        crate::api_spec::path_heard::lemma_step_timed(m.paths, c.paths, x.v_pto_spec(), m.now, rand@, Seq::empty());
        crate::api_spec::path_heard::lemma_step_trans(x.paths.paths, y.paths.paths, z.paths.paths, w, w, w, y.now, Seq::empty());
        assert forall|q: PathId| #[trigger] z.paths.paths.chals(q) != x.paths.paths.chals(q) implies q == z.paths.paths.active_spec() && q
            != x.paths.paths.active_spec() by {
            assert(y.paths.paths.chals(q) == x.paths.paths.chals(q));
        }
        crate::conn::lemma_chals_ext(y.paths.paths, z.paths.paths, x.paths.paths, z.paths.paths, rand@, 1, 1);
        assert forall|q: PathId| #[trigger] crate::api_spec::p10a::usable(c.paths, q) == crate::api_spec::p10a::usable(m.paths, q) by {
            assert(c.paths.path(q).state == m.paths.path(q).state);
            assert(c.paths.has(q) == m.paths.has(q));
        }
        Connection::lemma_target_same(m.paths.hist_spec(), m.paths, c.paths);
        Connection::lemma_homed_usable(m.paths.hist_spec(), m.paths, c.paths, o.paths);
        assert forall|q: PathId| #[trigger] c.paths.has(q) == m.paths.has(q) by {}
        assert(c.view_spec().v_pto_spec() == m.view_spec().v_pto_spec()) by {
            super::bridge::lemma_bridge_pto_spec();
        }
        assert(Connection::rs_kept(o, c)) by {
            assert(c.rs == m.rs && c.rx_log == m.rx_log);
            assert(Connection::burst_kept(m, c));
            assert(c.rec_w() == m.rec_w());
            assert forall|k: PacketKind| #[trigger] c.sent(k).next_pn_spec() == m.sent(k).next_pn_spec() by {}
        }
        assert(c.timed_out(o, now)) by {
            super::bridge::lemma_bridge_timed_out();
            assert(c.view_spec().v_timed_out(o.view_spec(), now) == m.view_spec().v_timed_out(o.view_spec(), now)) by {
                crate::api_spec::conn_vocab::unfold::lemma_unfold_v_timed_out(c.view_spec(), o.view_spec(), now);
                crate::api_spec::conn_vocab::unfold::lemma_unfold_v_timed_out(m.view_spec(), o.view_spec(), now);
                reveal_with_fuel(crate::api_spec::p10a::fallback_target, 1);
                reveal_with_fuel(crate::api_spec::p10a::homed_target, 1);
                if c != m {
                    Connection::lemma_homed_usable(m.paths.hist_spec(), m.paths, c.paths, o.view_spec().paths.paths);
                }
            }
        }
        assert(c.timers_later(now)) by {
            assert(c.pto_spec() == m.pto_spec());
            assert forall|k: PacketKind| #[trigger] c.rs_term(k) == m.rs_term(k) by {}
            assert forall|q: PathId| #[trigger] c.paths.has(q) && crate::path::timed(c.paths.path(q)) implies m.paths.has(q) && c.paths.path(q) == m.paths.path(q) by {
                assert(c.paths.path(q).state == m.paths.path(q).state);
            }
        }
        let (mv, cv) = (m.view_spec(), c.view_spec());
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_close_spec();
        super::bridge::lemma_bridge_closes();
        super::bridge::lemma_bridge_ld_env();
        super::bridge::lemma_bridge_now_spec();
        super::bridge::lemma_bridge_peer_mad_spec();
        super::bridge::lemma_bridge_live();
        super::bridge::lemma_bridge_sent();
        assert(conn_issued_by(o.view_spec(), cv, rand_cids(rand@))) by {
            c.lemma_cids_inv();
            super::bridge::lemma_bridge_out_log();
            Connection::lemma_crypto_step(o, c);
        }
        assert(conn_peer_step(o.view_spec(), cv)) by {
            assert(conn_no_revival(o.view_spec(), mv));
        }
        assert(conn_rec_kept(o.view_spec(), c.view_spec())) by {
            reveal(conn_rec_kept);
            assert(v_rec_measure(cv) <= v_rec_measure(o.view_spec()));
            assert(o.view_spec().v_burst_live() ==> cv.v_burst_live()) by {
                assert(cv.v_live(PacketKind::OneRtt) == mv.v_live(PacketKind::OneRtt));
                assert(mv.v_burst_live() ==> cv.v_burst_live());
            }
            assert((cv.rs is Some) == (o.view_spec().rs is Some));
            assert(crate::api_spec::ld_run::ld_quiet(o.view_spec().ld, cv.ld));
            assert forall|k: PacketKind| #[trigger] cv.v_sent(k).next_pn_spec() == mv.v_sent(k).next_pn_spec() by {
                assert(c.sent(k) == m.sent(k));
            }
            assert(cv.v_tx_pns_same(o.view_spec())) by {
                assert(mv.v_tx_pns_same(o.view_spec()));
                assert forall|k: PacketKind| #[trigger] cv.v_sent(k).next_pn_spec() == o.view_spec().v_sent(k).next_pn_spec() by {
                    assert(cv.v_sent(k).next_pn_spec() == mv.v_sent(k).next_pn_spec());
                }
            }
        }
        assert(conn_ld_timed(o.view_spec(), cv)) by {
            assert(cv.v_ld_env() == mv.v_ld_env());
            reveal(crate::conn::rec_view::let_out);
            if c != m && cv.v_phase_spec() is Open {
                let q = c.paths.active_spec();
                assert(c.paths.wf()) by { reveal(parts::wf_parts); }
                c.paths.lemma_room_of(q);
                assert(cv.paths.paths.has(q));
            }
        }
        Connection::lemma_ended_less_view(o, m);
        assert(conn_ended_less(o.view_spec(), c.view_spec())) by {
            if m.lc.phase_spec() is Open {
                Connection::lemma_ended_less_view(o, c);
                assert(Connection::shut_on(o, m));
                assert(Connection::shut_on(o, c));
            }
        }
        assert(c.crypto_kept(o)) by {
            super::bridge::lemma_bridge_crypto_kept();
        }
        assert(c.burst_timed(o, now)) by {
            super::bridge::lemma_bridge_burst_timed();
        }
        assert(c.pto_timed(o, now)) by {
            super::bridge::lemma_bridge_pto_timed();
        }
        assert(drained_kept(c, o)) by {
            super::bridge::lemma_bridge_drained_kept();
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
    //# However, the endpoint MUST initiate
    //# another path validation with an expanded datagram to verify that the
    //# path supports the required MTU.
    /// The last step of a timeout: a fall back may leave an open connection on a path validated by a short challenge alone, whose packets
    /// all came while it was not active, so that no packet starts its second validation (RFC 9000 §8.2.1). It starts here, from the
    /// first challenge slice of the timer's draw; the count of slices of the datagram before stays.
    #[verifier::spinoff_prover]
    fn timeout_probe(&mut self, before: PathId, rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).frames_kept(*old(self)),
            final(self).amp_grew(*old(self)),
            Connection::rx_calm(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
            final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(self).paths.ids() == old(self).paths.ids(),
            final(self).paths.hist_spec() == old(self).paths.hist_spec(),
            !(old(self).lc.phase_spec() is Open) ==> *final(self) == *old(self),
            final(self).ld_env() == old(self).ld_env(),
            *final(self) != *old(self) ==> final(self).paths.has(final(self).paths.active_spec()) && final(self).paths.path(
                final(self).paths.active_spec(),
            ).state is Validated,
            forall|q: PathId| #[trigger] final(self).paths.path(q).dcid == old(self).paths.path(q).dcid,
            forall|q: PathId| #[trigger] final(self).paths.path(q).state == old(self).paths.path(q).state && final(self).paths.path(q).mtu_failed
                == old(self).paths.path(q).mtu_failed && (crate::path::timed(final(self).paths.path(q)) ==> final(self).paths.path(q)
                == old(self).paths.path(q)),
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Packet, old(self).now, rand@),
            // §8.2.1: the challenge drawn here is owed, not sent
            crate::api_spec::path_heard::chals_held(old(self).paths, final(self).paths),
            crate::conn::chals_from(old(self).paths, final(self).paths, rand@, 0, 1),
            crate::api_spec::path_heard::chals_held(old(self).paths, final(self).paths),
            forall|q: PathId| #[trigger] final(self).paths.chals(q) != old(self).paths.chals(q) ==> q == final(self).paths.active_spec() && q != before,
    {
        proof {
            reveal(parts::wf_parts);
            self.paths.lemma_wf();
        }
        let ghost o = *self;
        let q = self.paths.active();
        if matches!(self.lc.phase(), Phase::Open) && q != before && self.paths.needs_mtu_probe(q) {
            let used = self.chal_used;
            self.chal_used = 0;
            let ghost s0 = *self;
            let now = self.now;
            proof {
                assert(s0.wf()) by { reveal(parts::wf_parts); }
            }
            self.challenge_path(q, now, rand);
            let ghost s1 = *self;
            self.chal_used = used;
            proof {
                assert(self.wf()) by { reveal(parts::wf_parts); }
                assert(crate::conn::chals_from(o.paths, self.paths, rand@, 0, 1)) by {
                    if crate::conn::chals_same(s0.paths, s1.paths) && s1.chal_used == 0 {
                        crate::conn::lemma_chals_kept(o.paths, self.paths, rand@, 0);
                        crate::conn::lemma_chals_ext(o.paths, self.paths, o.paths, self.paths, rand@, 0, 1);
                    } else {
                        crate::conn::lemma_chals_ext(s0.paths, s1.paths, o.paths, self.paths, rand@, s1.chal_used as int, 1);
                    }
                }
                // a path that owes the probe is validated: no PTO of it is blocked, before or after
                assert(o.paths.path(q).state is Validated);
                assert(self.paths.path(q).state is Validated);
                assert(self.ld_env() =~= o.ld_env()) by {
                    assert(self.paths.state_spec(q) == self.paths.path(q).state);
                    assert(o.paths.state_spec(q) == o.paths.path(q).state);
                    assert(self.ld_env().blocked =~= o.ld_env().blocked);
                }
                assert forall|p: PathId| #[trigger] self.paths.path(p).state == o.paths.path(p).state && self.paths.path(p).mtu_failed
                    == o.paths.path(p).mtu_failed && (crate::path::timed(self.paths.path(p)) ==> self.paths.path(p) == o.paths.path(p)) by {
                    if p == q {
                        assert(self.paths.path(q).owed);
                    }
                }
                // the challenge it starts is owed, so it answers nothing yet
                assert(crate::api_spec::path_heard::chals_held(o.paths, self.paths)) by {
                    assert forall|p: PathId| crate::conn::chal_same(#[trigger] crate::conn::known_path(o.paths, p), crate::conn::known_path(self.paths, p)) by {
                        assert(self.paths.has(p) == o.paths.has(p));
                    }
                }
                assert(self.settled() && self.frames_kept(o) && self.amp_grew(o) && Connection::rx_calm(o, *self) && Connection::crx_kept(o, *self));
            }
        } else {
            proof {
                crate::conn::lemma_chals_kept(o.paths, self.paths, rand@, 0);
                crate::conn::lemma_chals_ext(o.paths, self.paths, o.paths, self.paths, rand@, 0, 1);
                assert(crate::api_spec::path_heard::chals_held(o.paths, self.paths));
                crate::api_spec::path_heard::lemma_step_same(o.paths, self.paths, crate::api_spec::path_heard::PathWhy::Packet, self.now, rand@);
                self.lemma_calm_same(self.now, rand@);
            }
        }
    }

    /// Step 3 of `on_timeout_body_b`: the timers on `rs` (`rs_timeout_b`). Split from `on_timeout_body_b` for the rlimit.
    fn ptos_rs_b(&mut self, t: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).lc.phase_spec() is Open,
            old(bud).n() >= c_timeout_rs(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<crate::sent::SentRecord>(),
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
            final(self).pto_kept(*old(self)),
            forall|k: PacketKind| later(#[trigger] final(self).rs_term(k), t),
            final(self).now == old(self).now,
            old(bud).n() - final(bud).n() <= c_timeout_rs(),
            Connection::rs_kept(*old(self), *final(self)),
            ld_by(old(self).rs.ld(), final(self).rs.ld(), LdCause::Timer { e: final(self).ld_env(), t }),
            final(self).rs.view().burst_sent == if crate::api_spec::ld_out::ran_out(final(self).rs.ld(), old(self).rs.ld().steps.len() as int) { 0 } else { old(self).rs.view().burst_sent },
            pto_ran(old(self).rs.view(), final(self).rs.view(), final(self).ld_env(), t),
    {
        self.rs_timeout_b(t, Tracked(bud));
        proof {
            lemma_crypt_ran(self.ctx_i, self.ctx_h, old(self).rs.ld(), self.rs.ld());
        }
    }

    /// Steps 3 and 6 of `on_timeout_body_b` on an open connection: the PTOs and the timers on `rs`, then fresh CIDs.
    /// Split from `on_timeout_body_b` for the rlimit.
    #[verifier::spinoff_prover]
    fn timeout_open_b(&mut self, t: u64, rand: &[u8; RAND_LEN], ids: bool, pto0: u64, Ghost(s2): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).lc.phase_spec() is Open,
            old(self).now == t,
            old(bud).n() >= c_timeout_rs() + c_issue_cids(),
            Connection::moved_paths(s2, *old(self)) || *old(self) == s2,
            old(self).frames_kept(s2),
            old(self).clocks_kept(s2),
            s2.lc.phase_spec() is Open ==> later(s2.idle_term(), t) && later(s2.hs_term(), t),
            old(self).lc == s2.lc || old(self).lc.phase_spec() is Closed,
            pto0 == s2.pto_spec(),
            forall|q: PathId| #[trigger] old(self).paths.has(q) && timed(old(self).paths.path(q)) ==> t < expiry(old(self).paths.path(q)),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<crate::sent::SentRecord>() + 32,
            Connection::moved_open(*old(self), *final(self)),
            final(self).now == old(self).now,
            final(self).lc == old(self).lc,
            final(self).paths == old(self).paths,
            final(self).pend == old(self).pend,
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            final(self).timers_later(t),
            old(bud).n() - final(bud).n() <= c_timeout_rs() + c_issue_cids(),
            Connection::rs_kept(*old(self), *final(self)),
            ld_by(old(self).rs.ld(), final(self).rs.ld(), LdCause::Timer { e: final(self).ld_env(), t }),
            final(self).rs.view().burst_sent == if crate::api_spec::ld_out::ran_out(final(self).rs.ld(), old(self).rs.ld().steps.len() as int) { 0 } else { old(self).rs.view().burst_sent },
            pto_ran(old(self).rs.view(), final(self).rs.view(), final(self).ld_env(), t),
            // N9: the CIDs issued are `rand`'s.
            crate::api_spec::conn_paths::v_armed(final(self).view_spec()),
            ids ==> crate::api_spec::conn_paths::v_short_refused(old(self).view_spec(), final(self).view_spec(), rand@),
            Connection::n9_drawn(*old(self), *final(self), rand@),
            crate::cid::ids_stay(old(self).local_cids, final(self).local_cids),
            crate::api_spec::conn_marks::local_marks(old(self).local_cids, final(self).local_cids),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            // no draw for connection IDs: none is issued
            !ids ==> final(self).issued_g@ == old(self).issued_g@,
    {
        proof { reveal(Connection::moved_paths); }
        let ghost s5 = *self;
        self.ptos_rs_b(t, Tracked(bud));
        let ghost s3 = *self;
        self.issue_cids(rand, ids, Tracked(bud));
        proof {
            reveal(crate::api_spec::conn_paths::v_armed);
            assert(self.now == t);
            reveal(Connection::moved_cids);
            reveal(Connection::moved_open);
            Connection::lemma_rs_kept_trans(s5, s3, *self);
            assert(self.ld_env() == s3.ld_env());
            self.lemma_after_timeout(s3, s2, s5, t, pto0);
        }
    }

    /// `timed_out` over `on_timeout_body_b`'s steps: the clock set (`s1`), the deadlines (`s2`), the paths (`s5`), the rest.
    proof fn lemma_timed_out(o: Connection, s1: Connection, s2: Connection, s5: Connection, c: Connection, now: u64)
        requires
            now <= s1.now,
            s1.paths == o.paths,
            s1.lc == o.lc,
            s1.complete == o.complete,
            s1.hs_dl == o.hs_dl,
            s1.idle_term() == o.idle_term(),
            s1.pto_spec() == o.pto_spec(),
            s2.paths == s1.paths,
            s2.peer_cids.entries() == o.peer_cids.entries(),
            s2.lc == s1.lc || s2.lc.phase_spec() is Closed,
            s2.lc.phase_spec() is Closed && !(s1.lc.phase_spec() is Closed) ==> s1.deadline_passed(s1.now),
            s1.lc.phase_spec() is Open && !s1.complete && s1.now >= s1.hs_dl ==> s2.lc.phase_spec() is Closed,
            (s1.lc.phase_spec() is Closing || s1.lc.phase_spec() is Draining) && (s1.lc.deadline_spec() matches Some(d) && s1.now >= d) ==> s2.lc.phase_spec() is Closed,
            s1.lc.phase_spec() is Open && s1.idle_term() is Some && s1.now >= s1.idle_term()->0 ==> !(s2.lc.phase_spec() is Open),
            s2.lc.phase_spec() is Closed ==> s5.lc == s2.lc && s5.paths == s2.paths,
            !(s2.lc.phase_spec() is Closed) ==> {
                &&& s5.lc == s2.lc || s5.lc.phase_spec() is Closed
                &&& Connection::reverted(s2, s5)
                &&& s5.paths.active_spec() != s2.paths.active_spec() || s5.lc != s2.lc ==> expired(s2.paths.path(s2.paths.active_spec()), s1.now)
                &&& expired(s2.paths.path(s2.paths.active_spec()), s1.now) ==> usable(s5.paths.path(s5.paths.active_spec())) || s5.lc.phase_spec() is Closed
            },
            c.lc == s5.lc,
            c.paths == s5.paths,
            c.peer_cids == s5.peer_cids || s5.lc.phase_spec() is Open,
            c.hs_path == s5.hs_path,
            c.peer_cids.entries() == s5.peer_cids.entries(),
            c.now == s1.now,
        ensures
            c.timed_out(o, now),
    {
    }

    /// A timeout processes no packet.
    proof fn lemma_timeout_pns(o: Connection, c: Connection, now: u64)
        requires
            Connection::moved_timeout(o, c),
            c.timed_out(o, now),
            c.lc.phase_spec() is Open ==> o.lc.phase_spec() is Open,
        ensures
            c.pns_keyed(o),
    {
        reveal(Connection::moved_timeout);
    }

    /// `burst_timed`.
    proof fn lemma_fired_burst(o: Connection, c: Connection, now: u64)
        requires
            c.rs.view().burst_sent == if crate::api_spec::ld_out::ran_out(c.rs.ld(), o.rs.ld().steps.len() as int) { 0 } else { o.rs.view().burst_sent },
        ensures
            c.burst_timed(o, now),
    {
    }

    /// `timeout_fired_b` but for an open connection's steps 3 and 6: the clock, the deadlines and the paths, which is the
    /// whole timeout of a connection that is not Open after them. Returns the state after the deadlines (`s2`). Split for the
    /// rlimit.
    #[verifier::spinoff_prover]
    fn timeout_ends(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (u64, Ghost<Connection>))
        requires
            old(bud).n() >= crate::cid::c_pc_walk(),
            old(self).wf(),
            old(self).settled(),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * m_cid(),
            // An ended connection stays so, with no more left to free (RFC 9000 §10.2).
            Connection::ended_less(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= crate::cid::c_pc_walk(),
            Connection::moved_timeout(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).owed_kept(*old(self)),
            final(self).timed_out(*old(self), now),
            final(self).now == if now > old(self).now { now } else { old(self).now },
            final(self).rs == old(self).rs,
            final(self).lc.phase_spec() is Open ==> old(self).lc.phase_spec() is Open,
            !(final(self).lc.phase_spec() is Open) ==> final(self).timers_later(now),
            final(self).crypto_same(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            // RFC 9000 §8.2.4: an expired validation abandoned, and no other.
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Timer(old(self).pto_spec()), final(self).now, Seq::empty()),
            final(self).paths.ids() == old(self).paths.ids(),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).peer_cids.retire_unacked_spec() == old(self).peer_cids.retire_unacked_spec(),
            final(self).local_cids == old(self).local_cids,
            final(self).redraw_at == old(self).redraw_at,
            // What `timeout_open_b` requires.
            r.0 == r.1@.pto_spec(),
            Connection::moved_paths(r.1@, *final(self)) || *final(self) == r.1@,
            final(self).frames_kept(r.1@),
            final(self).clocks_kept(r.1@),
            r.1@.lc.phase_spec() is Open ==> later(r.1@.idle_term(), final(self).now) && later(r.1@.hs_term(), final(self).now),
            final(self).lc == r.1@.lc || final(self).lc.phase_spec() is Closed,
            final(self).lc.phase_spec() is Open ==> forall|q: PathId| #[trigger] final(self).paths.has(q) && timed(final(self).paths.path(q)) ==>
                final(self).now < expiry(final(self).paths.path(q)),
    {
        let ghost o = *self;
        if now > self.now {
            self.now = now;
        }
        let ghost s1 = *self;
        proof {
            assert(s1.wf()) by { reveal(parts::wf_parts); }
        }
        let t = self.now;
        let pto0 = self.pto();
        self.timeout_phase(t);
        let ghost s2 = *self;
        // Steps 4 and 5, as `on_timeout_body`.
        if !matches!(self.lc.phase(), Phase::Closed) {
            proof { self.lemma_settled_unmarked(); }
            self.fail_paths(t, pto0, Tracked(bud));
        }
        proof {
            Connection::lemma_timeout_ended(o, s1, s2, *self, now, pto0);
        }
        (pto0, Ghost(s2))
    }

    /// What `timeout_ends` leaves, from its two steps' contracts: the clock set (`s1`), `timeout_phase` to `s2`, then
    /// `fail_paths` unless `s2` is Closed. Split from it for the rlimit.
    proof fn lemma_timeout_ended(o: Connection, s1: Connection, s2: Connection, c: Connection, now: u64, pto0: u64)
        requires
            o.wf(),
            o.settled(),
            s1 == (Connection { now: if now > o.now { now } else { o.now }, ..o }),
            s1.wf(),
            pto0 == s1.pto_spec(),
            // `timeout_phase` at `s1.now`.
            s2.peer_cids.retire_unacked_spec() == s1.peer_cids.retire_unacked_spec(),
            Connection::ended_less(s1, s2),
            Connection::n9_kept(s1, s2),
            Connection::moved_phase(s1, s2),
            Connection::streams_opened(s1, s2),
            s2.streams == s1.streams || s2.streams is None,
            s2.wf(),
            s2.out_log() == s1.out_log(),
            s2.frames_kept(s1),
            s2.paths == s1.paths,
            s2.clocks_kept(s1),
            s2.crypto_same(s1),
            s2.lc == s1.lc || s2.lc.phase_spec() is Closed,
            s2.lc.phase_spec() is Closed && !(s1.lc.phase_spec() is Closed) ==> s1.deadline_passed(s1.now),
            s2.lc.phase_spec() is Open ==> later(s2.idle_term(), s1.now) && later(s2.hs_term(), s1.now),
            s1.lc.phase_spec() is Open && !s1.complete && s1.now >= s1.hs_dl ==> s2.lc.phase_spec() is Closed,
            !(s2.lc.phase_spec() is Open) ==> s2.lc.phase_spec() is Closed || later(s2.lc.deadline_spec(), s1.now),
            (s1.lc.phase_spec() is Closing || s1.lc.phase_spec() is Draining) && (s1.lc.deadline_spec() matches Some(d) && s1.now >= d) ==> s2.lc.phase_spec() is Closed,
            s1.lc.phase_spec() is Open && s1.idle_term() is Some && s1.now >= s1.idle_term()->0 ==> !(s2.lc.phase_spec() is Open),
            Connection::rs_kept(s1, s2),
            // `fail_paths`, or nothing.
            s2.lc.phase_spec() is Closed ==> c == s2,
            !(s2.lc.phase_spec() is Closed) ==> {
                &&& c.peer_cids.retire_unacked_spec() == s2.peer_cids.retire_unacked_spec()
                &&& Connection::n9_kept(s2, c)
                &&& Connection::moved_paths(s2, c)
                &&& Connection::streams_opened(s2, c)
                &&& c.streams == s2.streams || c.streams is None
                &&& c.wf()
                &&& c.out_log() == s2.out_log()
                &&& c.frames_kept(s2)
                &&& c.clocks_kept(s2)
                &&& c.crypto_same(s2)
                &&& c.lc == s2.lc || c.lc.phase_spec() is Closed
                &&& Connection::reverted(s2, c)
                &&& c.paths.active_spec() != s2.paths.active_spec() || c.lc != s2.lc ==> expired(s2.paths.path(s2.paths.active_spec()), s1.now)
                &&& expired(s2.paths.path(s2.paths.active_spec()), s1.now) ==> usable(c.paths.path(c.paths.active_spec())) || c.lc.phase_spec() is Closed
                &&& forall|q: PathId| #[trigger] c.paths.has(q) && timed(c.paths.path(q)) ==> s1.now < expiry(c.paths.path(q))
                &&& crate::api_spec::path_heard::paths_step(s2.paths, c.paths, crate::api_spec::path_heard::PathWhy::Timer(pto0), s1.now, Seq::empty())
                &&& Connection::rs_kept(s2, c)
            },
        ensures
            Connection::ended_less(o, c),
            Connection::moved_timeout(o, c),
            Connection::streams_opened(o, c),
            c.streams == o.streams || c.streams is None,
            c.wf(),
            c.settled(),
            c.out_log() == o.out_log(),
            c.owed_kept(o),
            c.timed_out(o, now),
            c.now == if now > o.now { now } else { o.now },
            c.rs == o.rs,
            c.lc.phase_spec() is Open ==> o.lc.phase_spec() is Open,
            !(c.lc.phase_spec() is Open) ==> c.timers_later(now),
            c.crypto_same(o),
            Connection::rs_kept(o, c),
            crate::api_spec::path_heard::paths_step(o.paths, c.paths, crate::api_spec::path_heard::PathWhy::Timer(o.pto_spec()), c.now, Seq::empty()),
            c.paths.ids() == o.paths.ids(),
            Connection::n9_kept(o, c),
            c.peer_cids.retire_unacked_spec() == o.peer_cids.retire_unacked_spec(),
            c.local_cids == o.local_cids,
            c.redraw_at == o.redraw_at,
            pto0 == s2.pto_spec(),
            Connection::moved_paths(s2, c) || c == s2,
            c.frames_kept(s2),
            c.clocks_kept(s2),
            s2.lc.phase_spec() is Open ==> later(s2.idle_term(), c.now) && later(s2.hs_term(), c.now),
            c.lc == s2.lc || c.lc.phase_spec() is Closed,
            c.lc.phase_spec() is Open ==> forall|q: PathId| #[trigger] c.paths.has(q) && timed(c.paths.path(q)) ==> c.now < expiry(c.paths.path(q)),
    {
        let t = s1.now;
        assert(Connection::moved_stamp(o, s1)) by { reveal(Connection::moved_stamp); }
        Connection::lemma_retired_same(o, s1);
        assert(Connection::ended_less(o, s1));
        assert(s2.peer_cids == o.peer_cids) by { reveal(Connection::moved_phase); }
        assert(c.local_cids == o.local_cids && c.redraw_at == o.redraw_at) by { reveal(Connection::moved_stamp); reveal(Connection::moved_phase); reveal(Connection::moved_paths); }
        assert(c.timed_out(o, now)) by { Connection::lemma_timed_out(o, s1, s2, c, c, now); }
        assert(Connection::moved_open(c, c)) by { reveal(Connection::moved_open); }
        Connection::lemma_timeout_frame(o, s1, s2, c, c);
        assert(pto0 == o.pto_spec());
        if c.lc.phase_spec() is Closed && c.paths == o.paths {
            crate::api_spec::path_heard::lemma_step_same(o.paths, o.paths, crate::api_spec::path_heard::PathWhy::Timer(o.pto_spec()), c.now, Seq::empty());
        }
        if !(c.lc.phase_spec() is Open) {
            assert(c.pto_spec() == pto0);
            c.lemma_timers_weaken(t, now);
        }
        Connection::lemma_proved_step(o, c);
    }

    /// An open connection's steps 3 and 6 keep what `timeout_ends` left (`timeout_fired_b`).
    proof fn lemma_opened_after(o: Connection, s5: Connection, c: Connection, now: u64)
        requires
            Connection::moved_timeout(o, s5),
            Connection::moved_open(s5, c),
            Connection::streams_opened(o, s5),
            s5.timed_out(o, now),
        ensures
            Connection::moved_timeout(o, c),
            Connection::streams_opened(o, c),
            c.streams == s5.streams,
            c.paths == s5.paths && c.hs_path == s5.hs_path,
            c.timed_out(o, now),
    {
        reveal(Connection::moved_timeout);
        reveal(Connection::moved_open);
    }

    /// `on_timeout_body_b` when a timer is due: every step of the timeout.
    #[verifier::spinoff_prover]
    fn timeout_fired_b(&mut self, now: u64, rand: &[u8; RAND_LEN], ids: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_timeout(),
            // A timer is due (or the connection is ending).
            old(self).lc.phase_spec() is Open ==> !old(self).timers_later(if now > old(self).now_spec() { now } else { old(self).now_spec() }),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<crate::sent::SentRecord>() + 32 + 2 * m_cid(),
            // An ended connection stays so, with no more left to free (RFC 9000 §10.2).
            Connection::ended_less(*old(self), *final(self)),
            final(self).owed_kept(*old(self)),
            // The frame (G2).
            Connection::moved_timeout(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).timed_out(*old(self), now),
            final(self).timers_later(now),
            final(self).now == clamped(now, old(self).now),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).burst_timed(*old(self), now),
            final(self).pto_timed(*old(self), now),
            // A constant (QC6-CUT5).
            old(bud).n() - final(bud).n() <= c_timeout(),
            ld_by(old(self).rs.ld(), final(self).rs.ld(), LdCause::Timer { e: final(self).ld_env(), t: final(self).now }),
            final(self).rs.view().burst_sent == if crate::api_spec::ld_out::ran_out(final(self).rs.ld(), old(self).rs.ld().steps.len() as int) { 0 } else { old(self).rs.view().burst_sent },
            Connection::rs_kept(*old(self), *final(self)),
            // RFC 9000 §8.2.4: an expired validation abandoned, and no other.
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Timer(old(self).pto_spec()), final(self).now, Seq::empty()),
            final(self).paths.ids() == old(self).paths.ids(),
            // N9: the CIDs issued are `rand`'s.
            crate::api_spec::conn_paths::v_armed(final(self).view_spec()),
            ids && final(self).phase_spec() is Open ==> crate::api_spec::conn_paths::v_short_refused(old(self).view_spec(), final(self).view_spec(), rand@),
            Connection::n9_drawn(*old(self), *final(self), rand@),
            crate::cid::ids_stay(old(self).local_cids, final(self).local_cids),
            crate::api_spec::conn_marks::local_marks(old(self).local_cids, final(self).local_cids),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            // no draw for connection IDs: none is issued
            !ids ==> final(self).issued_g@ == old(self).issued_g@,
    {
        let ghost o = *self;
        let (pto0, Ghost(s2)) = self.timeout_ends(now, Tracked(bud));
        let ghost s5 = *self;
        // Steps 3 and 6.
        if matches!(self.lc.phase(), Phase::Open) {
            let t = self.now;
            self.timeout_open_b(t, rand, ids, pto0, Ghost(s2), Tracked(bud));
            proof {
                Connection::lemma_rs_kept_trans(o, s5, *self);
                Connection::lemma_n9_trans(o, s5, *self, rand@);
                Connection::lemma_opened_after(o, s5, *self, now);
                crate::cid::lemma_stay_same(o.local_cids, s5.local_cids);
                crate::cid::lemma_stay_trans(o.local_cids, s5.local_cids, self.local_cids);
                assert(s5.rs == o.rs);
                self.lemma_timers_weaken(t, now);
            }
        }
        proof {
            reveal(crate::api_spec::conn_paths::v_armed);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(self.view_spec());
            Connection::lemma_timeout_pns(o, *self, now);
            if !(s5.phase_spec() is Open) {
                crate::cid::lemma_stay_same(o.local_cids, s5.local_cids);
            }
            if self.rs == o.rs {
                lemma_by_refl(o.rs.ld(), LdCause::Timer { e: self.ld_env(), t: self.now });
                crate::api_spec::ld_out::lemma_out_none(o.rs.ld(), o.rs.ld().steps.len() as int);
            }
            Connection::lemma_fired_burst(o, *self, now);
        }
    }

    /// `on_timeout_body_b` when nothing is due on an open connection: the clock and fresh CIDs, and no new allowance.
    #[verifier::spinoff_prover]
    fn timeout_quiet(&mut self, now: u64, rand: &[u8; RAND_LEN], ids: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_issue_cids(),
            old(self).wf(),
            old(self).settled(),
            old(self).lc.phase_spec() is Open,
            old(self).timers_later(if now > old(self).now_spec() { now } else { old(self).now_spec() }),
        ensures
            final(bud).asked() <= old(bud).asked() + 32,
            old(bud).n() - final(bud).n() <= c_issue_cids(),
            Connection::ended_less(*old(self), *final(self)),
            final(self).owed_kept(*old(self)),
            // The frame (G2).
            Connection::moved_timeout(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).timed_out(*old(self), now),
            final(self).timers_later(now),
            final(self).now == clamped(now, old(self).now),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).burst_timed(*old(self), now),
            final(self).pto_timed(*old(self), now),
            ld_by(old(self).rs.ld(), final(self).rs.ld(), LdCause::Timer { e: final(self).ld_env(), t: final(self).now }),
            final(self).rs.view().burst_sent == if crate::api_spec::ld_out::ran_out(final(self).rs.ld(), old(self).rs.ld().steps.len() as int) { 0 } else { old(self).rs.view().burst_sent },
            Connection::rs_kept(*old(self), *final(self)),
            // RFC 9000 §8.2.4: an expired validation abandoned, and no other.
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Timer(old(self).pto_spec()), final(self).now, Seq::empty()),
            final(self).paths.ids() == old(self).paths.ids(),
            // N9: the CIDs issued are `rand`'s.
            crate::api_spec::conn_paths::v_armed(final(self).view_spec()),
            ids ==> crate::api_spec::conn_paths::v_short_refused(old(self).view_spec(), final(self).view_spec(), rand@),
            Connection::n9_drawn(*old(self), *final(self), rand@),
            crate::cid::ids_stay(old(self).local_cids, final(self).local_cids),
            crate::api_spec::conn_marks::local_marks(old(self).local_cids, final(self).local_cids),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            // no draw for connection IDs: none is issued
            !ids ==> final(self).issued_g@ == old(self).issued_g@,
    {
        let ghost o = *self;
        if now > self.now {
            self.now = now;
        }
        let ghost s1 = *self;
        self.issue_cids(rand, ids, Tracked(bud));
        proof {
            reveal(crate::api_spec::conn_paths::v_armed);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(s1.view_spec());
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(self.view_spec());
            reveal(Connection::moved_cids);
            reveal(Connection::moved_timeout);
            Connection::lemma_rs_kept_trans(o, s1, *self);
            assert(self.pto_spec() == o.pto_spec());
            assert(self.ld_env() == o.ld_env());
            lemma_by_refl(o.rs.ld(), LdCause::Timer { e: self.ld_env(), t: self.now });
            crate::api_spec::ld_out::lemma_out_none(o.rs.ld(), o.rs.ld().steps.len() as int);
            assert forall|k: PacketKind| #[trigger] self.rs_term(k) == o.rs_term(k) by {}
            assert forall|k: PacketKind| later(#[trigger] ld_term(o.rs.view(), o.ld_env(), k), self.now) by {
                assert(later(o.rs_term(k), self.now));
            }
            crate::api_spec::path_heard::lemma_step_same(o.paths, o.paths, crate::api_spec::path_heard::PathWhy::Timer(o.pto_spec()), self.now, Seq::empty());
            lemma_pto_quiet(o.rs.view(), o.ld_env(), self.now);
            self.lemma_timers_weaken(self.now, now);
            let a = o.paths.active_spec();
            assert(!expired(o.paths.path(a), now)) by {
                reveal(parts::wf_parts);
                o.paths.lemma_wf();
                assert(o.paths.has(a));
            }
        }
    }

    pub(super) fn on_timeout_body_b(&mut self, now: u64, rand: &[u8; RAND_LEN], ids: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_timeout(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * crate::avl::node_bytes::<crate::sent::SentRecord>() + 32 + 2 * crate::ask::m_cid(),
            // An ended connection stays so, with no more left to free (RFC 9000 §10.2).
            Connection::ended_less(*old(self), *final(self)),
            final(self).owed_kept(*old(self)),
            // The frame (G2).
            Connection::moved_timeout(*old(self), *final(self)),
            Connection::streams_opened(*old(self), *final(self)),
            final(self).streams == old(self).streams || final(self).streams is None,
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).timed_out(*old(self), now),
            final(self).timers_later(now),
            final(self).now == clamped(now, old(self).now),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).burst_timed(*old(self), now),
            final(self).pto_timed(*old(self), now),
            // A constant (QC6-CUT5).
            old(bud).n() - final(bud).n() <= c_timeout(),
            ld_by(old(self).rs.ld(), final(self).rs.ld(), LdCause::Timer { e: final(self).ld_env(), t: final(self).now }),
            final(self).rs.view().burst_sent == if crate::api_spec::ld_out::ran_out(final(self).rs.ld(), old(self).rs.ld().steps.len() as int) { 0 } else { old(self).rs.view().burst_sent },
            Connection::rs_kept(*old(self), *final(self)),
            // RFC 9000 §8.2.4: an expired validation abandoned, and no other.
            crate::api_spec::path_heard::paths_step(old(self).paths, final(self).paths, crate::api_spec::path_heard::PathWhy::Timer(old(self).pto_spec()), final(self).now, Seq::empty()),
            final(self).paths.ids() == old(self).paths.ids(),
            // N9: the CIDs issued are `rand`'s.
            crate::api_spec::conn_paths::v_armed(final(self).view_spec()),
            ids && final(self).phase_spec() is Open ==> crate::api_spec::conn_paths::v_short_refused(old(self).view_spec(), final(self).view_spec(), rand@),
            Connection::n9_drawn(*old(self), *final(self), rand@),
            crate::cid::ids_stay(old(self).local_cids, final(self).local_cids),
            crate::api_spec::conn_marks::local_marks(old(self).local_cids, final(self).local_cids),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            // no draw for connection IDs: none is issued
            !ids ==> final(self).issued_g@ == old(self).issued_g@,
    {
        let t = if now > self.now { now } else { self.now };
        if matches!(self.lc.phase(), Phase::Open) && !self.timers_due(t) {
            self.timeout_quiet(now, rand, ids, Tracked(bud));
        } else {
            self.timeout_fired_b(now, rand, ids, Tracked(bud));
        }
    }
}

} // verus!
