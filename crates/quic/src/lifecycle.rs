//! The idle timeout (RFC 9000 §10.1) and the closing and draining states (§10.2). Sans-IO:
//! the shell supplies times in microseconds and datagram sizes; 3d2 gates every send on
//! `Lifecycle::may_send_close`.
use vstd::prelude::*;
use vstd::slice::slice_subrange;

use crate::mem::exact_copy;
use crate::amp::*;
use crate::codes::*;
use crate::frame::*;
use crate::payload::*;
#[allow(unused_imports)]
use wire::varint::*;

verus! {

pub open spec fn spec_ms_to_us(ms: u64) -> u64 {
    if ms > u64::MAX / 1000 {
        u64::MAX
    } else {
        (ms * 1000) as u64
    }
}

/// `3·p`, saturating.
pub open spec fn spec_sat3(p: u64) -> u64 {
    if p > u64::MAX / 3 {
        u64::MAX
    } else {
        (3 * p) as u64
    }
}

pub open spec fn spec_sat_add(a: u64, b: u64) -> u64 {
    if a + b > u64::MAX {
        u64::MAX
    } else {
        (a + b) as u64
    }
}

/// The smaller non-zero value, or 0 when both are 0.
pub open spec fn spec_min_nz(a: u64, b: u64) -> u64 {
    if a == 0 {
        b
    } else if b == 0 {
        a
    } else if a < b {
        a
    } else {
        b
    }
}

/// Milliseconds to microseconds, saturating.
pub fn ms_to_us(ms: u64) -> (r: u64)
    ensures
        r == spec_ms_to_us(ms),
{
    if ms > u64::MAX / 1000 {
        u64::MAX
    } else {
        ms * 1000
    }
}

pub(crate) fn sat3(p: u64) -> (r: u64)
    ensures
        r == spec_sat3(p),
{
    if p > u64::MAX / 3 {
        u64::MAX
    } else {
        3 * p
    }
}

pub(crate) fn sat_add(a: u64, b: u64) -> (r: u64)
    ensures
        r == spec_sat_add(a, b),
{
    if b > u64::MAX - a {
        u64::MAX
    } else {
        a + b
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# To avoid excessively small idle timeout periods, endpoints MUST
//# increase the idle timeout period to be at least three times the
//# current Probe Timeout (PTO).
/// The idle timeout in effect: the smaller non-zero of ours and the peer's
/// `max_idle_timeout`, raised to at least `3·pto_us`; None when neither side has one.
pub fn effective_idle_us(local_ms: u64, peer_ms: Option<u64>, pto_us: u64) -> (r: Option<u64>)
    ensures
        r is None <==> (local_ms == 0 && peer_ms.unwrap_or(0) == 0),
        r matches Some(v) ==> {
            &&& v == spec_max(
                spec_ms_to_us(spec_min_nz(local_ms, peer_ms.unwrap_or(0))),
                spec_sat3(pto_us),
            )
            &&& v >= spec_sat3(pto_us)
            &&& (v == u64::MAX || v >= 3 * pto_us)
        },
{
    let p = match peer_ms {
        Some(x) => x,
        None => 0,
    };
    let m = if local_ms == 0 {
        p
    } else if p == 0 {
        local_ms
    } else if local_ms < p {
        local_ms
    } else {
        p
    };
    if m == 0 {
        None
    } else {
        let a = ms_to_us(m);
        let b = sat3(pto_us);
        Some(if a > b {
            a
        } else {
            b
        })
    }
}

pub open spec fn spec_max(a: u64, b: u64) -> u64 {
    if a > b {
        a
    } else {
        b
    }
}

/// When the idle timeout is measured from (§10.1).
pub struct IdleTimer {
    pub last: u64,
    pub eliciting_since_rx: bool,
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# The closing and draining connection states exist to ensure that
//# connections close cleanly and that delayed or reordered packets are
//# properly discarded.
/// A close that the server need not make: its own shutdown (RFC 9114 §5.2), or an error an RFC only lets it end the connection for, told by
/// the code alone.
pub open spec fn by_choice(app: bool, c: u64) -> bool {
    if app {
        c == h3::codes::H3_NO_ERROR || c == h3::codes::H3_GENERAL_PROTOCOL_ERROR
    } else {
        c == FINAL_SIZE_ERROR || c == INVALID_TOKEN || c == KEY_UPDATE_ERROR || c == AEAD_LIMIT_REACHED
    }
}

/// The end of a closing period that was `d`, when the close is first sent at `s` with the PTO `r`: three PTOs after the send, and no earlier
/// than it was.
pub open spec fn restart_at(d: Option<u64>, s: u64, r: u64) -> u64 {
    spec_max(match d { Some(x) => x, None => 0u64 }, spec_sat_add(s, spec_sat3(r)))
}

/// A call at `now` that sent the first close of a closing period (`n0` closes sent before it, `n1` after), one the server need not make
/// (`ch`), left the period's end three PTOs (`q`) after `now` at least.
pub open spec fn sent_restarted(n0: nat, n1: nat, ch: bool, p: Phase, d: Option<u64>, now: u64, q: u64) -> bool {
    n0 == 0 && n1 > 0 && ch && p is Closing ==> (d matches Some(x) && x >= spec_sat_add(now, spec_sat3(q)))
}

/// `d2` is `d` so restarted, by a send between `t` and `t2` with a PTO between `q2` and `q`.
pub open spec fn restarted(d: Option<u64>, d2: Option<u64>, t: u64, t2: u64, q: u64, q2: u64) -> bool {
    exists|s: u64, r: u64| t <= s <= t2 && q2 <= r <= q && d2 == Some(#[trigger] restart_at(d, s, r))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.2
//# In this case, the draining state
//# ends when the closing state would have ended.
/// The connection's clock and phase never go back, and the closing or draining period has its end fixed when it begins, after that moment
/// (an end past the clock's range stands at `u64::MAX`), at least three times the PTO (`q`, then `q2`) later and no more than that past the
/// clock as the call leaves it (`t2`); once the connection is not open the PTO stays as it is (no packet is heard, so no estimate moves). One thing moves a fixed end: the first send (`n`, the closes sent, goes from 0) of a close that the server need not
/// make (`ch`, `by_choice`), which restarts the period from that send (`restarted`; RFC 9000 §10.2, "at least"). Transitive.
/// A closing connection that drains keeps the end it has (§10.2.2): the end moves on the way only by that restart, which a later drain keeps.
pub open spec fn shut_went(p: Phase, d: Option<u64>, t: u64, q: u64, n: nat, ch: bool, p2: Phase, d2: Option<u64>, t2: u64, q2: u64, n2: nat,
    ch2: bool) -> bool {
    &&& t <= t2
    &&& phase_le(p, p2)
    &&& p2 is Closing || p2 is Draining ==> if p is Open {
        d2 matches Some(x) && (t < x || x == u64::MAX) && x >= spec_sat_add(t, spec_sat3(q2)) && x <= spec_sat_add(t2, spec_sat3(q2))
    } else {
        (p2 != p ==> d2 is Some) && (d2 == d || p is Closing && ch2 && n == 0 && n2 > 0 && restarted(d, d2, t, t2, q, q2))
    }
    &&& (p2 is Closing || p2 is Draining) && !(p is Open) ==> q2 == q
    // Closing and draining keep their count of closes and their kind.
    &&& (p is Closing || p is Draining) && (p2 is Closing || p2 is Draining) ==> n <= n2 && ch == ch2
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# These states SHOULD persist for at least three times the current PTO
//# interval as defined in [QUIC-RECOVERY].
/// The closing or draining period that began in a call at `t2`, with the PTO `q2`, ends later than that, by three times the PTO at least; one that
/// had begun before, with its end at `d`, ends then still (§10.2.2, quoted at `shut_went`).
pub open spec fn shut_now(p: Phase, d: Option<u64>, p2: Phase, d2: Option<u64>, t2: u64, q2: u64) -> bool {
    (p2 is Closing || p2 is Draining) && p2 != p ==> if p is Open {
        d2 matches Some(x) && (t2 < x || x == u64::MAX) && x >= spec_sat_add(t2, spec_sat3(q2))
    } else {
        d2 == d && d2 is Some
    }
}

/// What both refuse: a closing connection that a call which sends no close drains to another end, later or sooner
/// (docs/rca/2026-12-28-reset-moved-the-end.md).
pub proof fn lemma_moved_end_rejects(d: Option<u64>, t: u64, q: u64, n: nat, ch: bool, d2: Option<u64>, t2: u64, q2: u64, ch2: bool)
    requires
        d2 != d,
    ensures
        !shut_went(Phase::Closing, d, t, q, n, ch, Phase::Draining, d2, t2, q2, n, ch2),
        !shut_now(Phase::Closing, d, Phase::Draining, d2, t2, q2),
{
}

/// The idle timer `i` after a datagram at `now`: it restarts if a packet of it was `processed` (RFC 9000 §10.1).
pub open spec fn idle_after(i: IdleTimer, processed: bool, now: u64) -> IdleTimer {
    if processed {
        IdleTimer { last: now, eliciting_since_rx: false }
    } else {
        i
    }
}

impl IdleTimer {
    pub fn new(now: u64) -> (r: IdleTimer)
        ensures
            r.last == now,
            !r.eliciting_since_rx,
    {
        IdleTimer { last: now, eliciting_since_rx: false }
    }

    /// A packet was successfully processed.
    pub fn on_packet_processed(&mut self, now: u64)
        ensures
            final(self).last == now,
            !final(self).eliciting_since_rx,
    {
        self.last = now;
        self.eliciting_since_rx = false;
    }

    /// An ack-eliciting packet was sent: restarts the timer only if none was sent since the
    /// last packet processed.
    pub fn on_eliciting_sent(&mut self, now: u64)
        ensures
            final(self).last == if old(self).eliciting_since_rx {
                old(self).last
            } else {
                now
            },
            final(self).eliciting_since_rx,
    {
        if !self.eliciting_since_rx {
            self.last = now;
        }
        self.eliciting_since_rx = true;
    }

    pub fn deadline(&self, eff: u64) -> (r: u64)
        ensures
            r == spec_sat_add(self.last, eff),
    {
        sat_add(self.last, eff)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# A CONNECTION_CLOSE of type 0x1d MUST be replaced by a
//# CONNECTION_CLOSE of type 0x1c when sending the frame in Initial or
//# Handshake packets.
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# Endpoints MUST clear the value of the
//# Reason Phrase field and SHOULD use the APPLICATION_ERROR code when
//# converting to a CONNECTION_CLOSE of type 0x1c.
/// The CONNECTION_CLOSE to send in a packet of kind `space`.
pub fn close_frame(app: bool, code: u64, reason: &[u8], space: PacketKind) -> (f: Frame)
    requires
        code <= VARINT_MAX,
        reason.len() <= 64,
    ensures
        frame_wf(f@),
        frame_permitted(spec_frame_type(f@), space),
        f matches Frame::ConnectionClose { app: a, error_code: c, frame_type: t, reason: r } && t
            == 0 && if app && space != PacketKind::OneRtt {
            !a && c == APPLICATION_ERROR && r@.len() == 0
        } else {
            a == app && c == code && r@ == reason@
        },
{
    if app && !matches!(space, PacketKind::OneRtt) {
        Frame::ConnectionClose {
            app: false,
            error_code: APPLICATION_ERROR,
            frame_type: 0,
            reason: Vec::new(),
        }
    } else {
        Frame::ConnectionClose {
            app,
            error_code: code,
            frame_type: 0,
            reason: exact_copy(reason),
        }
    }
}

/// The packet spaces a close is sent in, as a sequence.
pub open spec fn spec_close_spaces(i: bool, h: bool, o: bool) -> Seq<PacketKind> {
    (if i {
        seq![PacketKind::Initial]
    } else {
        Seq::empty()
    }) + (if h {
        seq![PacketKind::Handshake]
    } else {
        Seq::empty()
    }) + (if o {
        seq![PacketKind::OneRtt]
    } else {
        Seq::empty()
    })
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# After the handshake is confirmed (see
//# Section 4.1.2 of [QUIC-TLS]), an endpoint MUST send any
//# CONNECTION_CLOSE frames in a 1-RTT packet.
/// The spaces to send a CONNECTION_CLOSE in: 1-RTT only once the handshake is confirmed,
/// otherwise every space whose keys we still hold.
pub fn close_spaces(
    confirmed: bool,
    initial_live: bool,
    handshake_live: bool,
    one_rtt_live: bool,
) -> (r: Vec<PacketKind>)
    ensures
        confirmed ==> r@ == seq![PacketKind::OneRtt],
        !confirmed ==> r@ == spec_close_spaces(initial_live, handshake_live, one_rtt_live),
{
    let mut v = Vec::new();
    if confirmed {
        v.push(PacketKind::OneRtt);
        return v;
    }
    if initial_live {
        v.push(PacketKind::Initial);
    }
    if handshake_live {
        v.push(PacketKind::Handshake);
    }
    if one_rtt_live {
        v.push(PacketKind::OneRtt);
    }
    proof {
        assert(v@ =~= spec_close_spaces(initial_live, handshake_live, one_rtt_live));
    }
    v
}

#[derive(Clone, Copy)]
#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub enum Phase {
    Open,
    Closing,
    Draining,
    Closed,
}

pub open spec fn phase_rank(p: Phase) -> int {
    match p {
        Phase::Open => 0,
        Phase::Closing => 1,
        Phase::Draining => 2,
        Phase::Closed => 3,
    }
}

/// The phase order: Open, Closing, Draining, Closed (and Open before Draining).
pub open spec fn phase_le(a: Phase, b: Phase) -> bool {
    phase_rank(a) <= phase_rank(b)
}

// §11: a stateless reset is for a connection with no state; this one keeps its state, and its
// connection IDs routed, in Closing and Draining (conn/cid_route.rs; shell's `unmatched_ok`).
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# An endpoint SHOULD limit the rate at which it generates packets in
//# the closing state.
/// The most closes a connection sends: past them it drops what still arrives until its closing period ends. It is below
/// the 2^10 packets that `ku_close_at` keeps back of the AEAD's confidentiality limit (RFC 9001 §6.6), so a close under
/// 1-RTT keys never lacks a packet the keys may still protect (docs/rca/2026-12-24-logged-not-sent.md).
pub const CLOSES_MAX: u16 = 1000;

/// The connection's lifecycle. `budget` counts only the closing state's own receives and
/// repeat sends; the first CONNECTION_CLOSE is covered by the connection's budget (3d2).
pub struct Lifecycle {
    phase: Phase,
    deadline: Option<u64>,
    close: Option<(bool, u64, Vec<u8>)>,
    closes: u16,
    owed: bool,
    budget: AmpBudget,
    /// A close that need not be made, told by the frame that gave the reason (`mark_may`).
    may: Option<(bool, u64)>,
}

impl Lifecycle {
    /// What dropping it visits and frees, a term per buffer (no `..`: a new field fails to compile until it has one).
    pub closed spec fn drop_work(&self) -> nat {
        let Lifecycle { phase: _, deadline: _, close: _close, closes: _, owed: _, budget, may: _ } = *self;
        // `close`: the reason phrase.
        1 + budget.drop_work()
    }

    pub proof fn lemma_drop_work(&self)
        ensures
            self.drop_work() == 1,
    {
        self.budget.lemma_drop_work();
    }

    pub closed spec fn phase_spec(&self) -> Phase {
        self.phase
    }

    pub closed spec fn deadline_spec(&self) -> Option<u64> {
        self.deadline
    }

    pub closed spec fn close_spec(&self) -> Option<(bool, u64, Seq<u8>)> {
        match self.close {
            Some((a, c, r)) => Some((a, c, r@)),
            None => None,
        }
    }

    pub open spec fn first_sent_spec(&self) -> bool {
        self.closes_spec() > 0
    }

    /// The closes sent.
    pub closed spec fn closes_spec(&self) -> nat {
        self.closes as nat
    }

    /// A Closing connection that has not sent its close owes it (RFC 9000 §10.2); no more than `CLOSES_MAX` are sent.
    pub proof fn lemma_close_owed(&self)
        requires
            self.wf(),
        ensures
            self.phase_spec() is Closing ==> self.close_spec() is Some,
            self.phase_spec() is Closing ==> self.deadline_spec() is Some,
            self.phase_spec() is Closing && !self.first_sent_spec() ==> self.owed_spec(),
            self.phase_spec() is Open ==> self.closes_spec() == 0,
            self.closes_spec() <= CLOSES_MAX,
    {
    }

    /// The close that was found to be one the server need not make, before it closed (`mark_may`).
    pub closed spec fn may_spec(&self) -> Option<(bool, u64)> {
        self.may
    }

    /// The recorded close is one that the server need not make: by its code, or by what gave the reason.
    pub open spec fn choice_spec(&self) -> bool {
        self.close_spec() matches Some((a, c, _)) && (by_choice(a, c) || self.may_spec() == Some((a, c)))
    }

    /// What is about to close the connection with `code` is one that an RFC only lets it close for, where the code alone does not say so.
    /// Only while Open: a recorded close stays what it is.
    pub fn mark_may(&mut self, app: bool, code: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).may_spec() == if old(self).phase_spec() is Open { Some((app, code)) } else { old(self).may_spec() },
            !(old(self).phase_spec() is Open) ==> *final(self) == *old(self),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).deadline_spec() == old(self).deadline_spec(),
            final(self).close_spec() == old(self).close_spec(),
            final(self).closes_spec() == old(self).closes_spec(),
            final(self).owed_spec() == old(self).owed_spec(),
            final(self).budget_trace() == old(self).budget_trace(),
    {
        if let Phase::Open = self.phase {
            self.may = Some((app, code));
        }
    }

    pub closed spec fn owed_spec(&self) -> bool {
        self.owed
    }

    /// A close is owed, or may still come while the connection is open (RFC 9000 §10.2).
    pub open spec fn close_left(&self) -> bool {
        self.owed_spec() || self.phase_spec() is Open
    }

    pub closed spec fn budget_trace(&self) -> Seq<AmpEv> {
        self.budget.trace()
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.budget.wf()
        &&& amp_ok(self.budget.trace())
        &&& self.phase is Closing ==> self.close is Some && self.deadline is Some
        &&& self.phase is Open ==> self.closes == 0 && self.close is None
        &&& self.phase is Closing && self.closes == 0 ==> self.owed
        &&& self.closes <= CLOSES_MAX
        &&& self.close matches Some((_, c, r)) ==> c <= VARINT_MAX && r@.len() <= 64
    }

    /// An open connection has recorded no close.
    pub proof fn lemma_open_no_close(&self)
        requires
            self.wf(),
        ensures
            self.phase_spec() is Open ==> self.close_spec() is None,
    {
    }

    pub closed spec fn within_budget(&self, n: u64) -> bool {
        n <= self.budget.budget_spec()
    }

    /// The closing state's send decision, as the RFC states it.
    pub closed spec fn may_send_spec(&self, n: u64) -> bool {
        self.phase is Closing && self.owed && (self.closes == 0 || self.closes < CLOSES_MAX && n <= self.budget.budget_spec())
    }

    /// One that may go is of a connection still closing.
    pub proof fn lemma_may_send_closing(&self, n: u64)
        ensures
            self.may_send_spec(n) ==> self.phase_spec() is Closing,
    {
    }

    /// None goes but one that is owed.
    pub proof fn lemma_may_owed(&self, n: u64)
        ensures
            self.may_send_spec(n) ==> self.owed_spec(),
    {
    }

    /// A close that may go may go shorter; and the first may always go.
    pub proof fn lemma_may_send(&self, n: u64, m: u64)
        requires
            self.wf(),
            n <= m,
        ensures
            self.may_send_spec(m) ==> self.may_send_spec(n),
            self.phase_spec() is Closing && self.closes_spec() == 0 ==> self.may_send_spec(n),
    {
    }

    pub fn new() -> (r: Lifecycle)
        ensures
            r.wf(),
            r.phase_spec() == Phase::Open,
            r.closes_spec() == 0,
            r.close_spec() is None,
    {
        Lifecycle {
            phase: Phase::Open,
            deadline: None,
            close: None,
            closes: 0,
            owed: false,
            budget: AmpBudget::new(),
            may: None,
        }
    }

    pub fn phase(&self) -> (r: Phase)
        ensures
            r == self.phase_spec(),
    {
        self.phase
    }

    /// We closed for the AEAD limit (RFC 9001 §6.6).
    pub fn closed_for_aead(&self) -> (r: bool)
        ensures
            r == crate::taken_mark::closed_for_aead(self.close_spec()),
    {
        match &self.close {
            Some((app, code, _)) => !*app && *code == crate::codes::AEAD_LIMIT_REACHED,
            None => false,
        }
    }

    pub fn closed_for_update(&self) -> (r: bool)
        ensures
            r == crate::taken_mark::closed_for_update(self.close_spec()),
    {
        match &self.close {
            Some((app, code, _)) => !*app && *code == crate::codes::KEY_UPDATE_ERROR,
            None => false,
        }
    }

    pub fn deadline(&self) -> (r: Option<u64>)
        ensures
            r == self.deadline_spec(),
    {
        self.deadline
    }

    /// T7: the close's reason phrase, the one buffer the lifecycle owns.
    pub open spec fn heap_bytes(&self) -> nat {
        match self.close_spec() {
            Some((_, _, r)) => r.len(),
            None => 0,
        }
    }

    pub proof fn lemma_heap(&self)
        requires
            self.wf(),
        ensures
            self.heap_bytes() <= 64,
    {
    }

    pub fn close_info(&self) -> (r: &Option<(bool, u64, Vec<u8>)>)
        requires
            self.wf(),
        ensures
            r matches Some((a, c, v)) ==> self.close_spec() == Some((*a, *c, v@)),
            r is None ==> self.close_spec() is None,
            r matches Some((_, c, v)) ==> *c <= VARINT_MAX && v@.len() <= 64,
    {
        &self.close
    }

    /// Enter the closing state with this error; only from Open (the first error wins, §11.1).
    pub fn enter_closing(&mut self, now: u64, pto_us: u64, app: bool, code: u64, reason: &[u8])
        requires
            old(self).wf(),
            code <= VARINT_MAX,
        ensures
            final(self).wf(),
            final(self).may_spec() == old(self).may_spec(),
            phase_le(old(self).phase_spec(), final(self).phase_spec()),
            old(self).phase_spec() is Open ==> {
                &&& final(self).phase_spec() == Phase::Closing
                &&& final(self).deadline_spec() == Some(spec_sat_add(now, spec_sat3(pto_us)))
                &&& final(self).owed_spec()
                &&& !final(self).first_sent_spec()
                &&& final(self).close_spec() matches Some((a, c, r)) && a == app && c == code
                    && r == reason@.take(if reason@.len() > 64 {
                    64int
                } else {
                    reason@.len() as int
                })
            },
            !(old(self).phase_spec() is Open) ==> {
                &&& final(self).phase_spec() == old(self).phase_spec()
                &&& final(self).deadline_spec() == old(self).deadline_spec()
                &&& final(self).close_spec() == old(self).close_spec()
                &&& final(self).owed_spec() == old(self).owed_spec()
                &&& final(self).closes_spec() == old(self).closes_spec()
                &&& final(self).budget_trace() == old(self).budget_trace()
            },
            final(self).closes_spec() == old(self).closes_spec(),
            amp_ok(final(self).budget_trace()),
    {
        if let Phase::Open = self.phase {
            // Reason phrases are cut to 64 bytes.
            let k = if reason.len() > 64 {
                64
            } else {
                reason.len()
            };
            let r = exact_copy(slice_subrange(reason, 0, k));
            self.close = Some((app, code, r));
            self.phase = Phase::Closing;
            self.deadline = Some(sat_add(now, sat3(pto_us)));
            self.owed = true;
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.2
    //# In this case, the draining state
    //# ends when the closing state would have ended.
    /// Enter the draining state (a CONNECTION_CLOSE or a stateless reset was received): from Open for three times the PTO, from Closing until the
    /// end that the closing state had.
    pub fn enter_draining(&mut self, now: u64, pto_us: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).may_spec() == old(self).may_spec(),
            phase_le(old(self).phase_spec(), final(self).phase_spec()),
            old(self).phase_spec() is Open ==> {
                &&& final(self).phase_spec() == Phase::Draining
                &&& final(self).deadline_spec() == Some(spec_sat_add(now, spec_sat3(pto_us)))
            },
            old(self).phase_spec() is Closing ==> {
                &&& final(self).phase_spec() == Phase::Draining
                &&& final(self).deadline_spec() == old(self).deadline_spec()
                &&& final(self).deadline_spec() is Some
            },
            !(old(self).phase_spec() is Open || old(self).phase_spec() is Closing) ==> {
                &&& final(self).phase_spec() == old(self).phase_spec()
                &&& final(self).deadline_spec() == old(self).deadline_spec()
            },
            final(self).close_spec() == old(self).close_spec(),
            final(self).closes_spec() == old(self).closes_spec(),
            amp_ok(final(self).budget_trace()),
    {
        match self.phase {
            Phase::Open => {
                self.phase = Phase::Draining;
                self.deadline = Some(sat_add(now, sat3(pto_us)));
            },
            Phase::Closing => {
                self.phase = Phase::Draining;
            },
            _ => {},
        }
    }

    pub fn close_silently(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).may_spec() == old(self).may_spec(),
            final(self).phase_spec() == Phase::Closed,
            phase_le(old(self).phase_spec(), final(self).phase_spec()),
            final(self).owed_spec() == old(self).owed_spec(),
            final(self).close_spec() == old(self).close_spec(),
            final(self).closes_spec() == old(self).closes_spec(),
            old(self).phase_spec() is Closed ==> *final(self) == *old(self),
    {
        self.phase = Phase::Closed;
    }

    /// A close not yet sent is dropped and the connection ends silently: there is no connection ID to send it with
    /// (`Connection::settle_stranding`).
    pub fn close_unsaid(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).may_spec() == old(self).may_spec(),
            final(self).phase_spec() == Phase::Closed,
            phase_le(old(self).phase_spec(), final(self).phase_spec()),
            final(self).owed_spec() == old(self).owed_spec(),
            final(self).close_spec() is None,
            final(self).closes_spec() == old(self).closes_spec(),
    {
        self.phase = Phase::Closed;
        self.close = None;
    }

    // Byte cap only, one reply per datagram (no doubling reply threshold).
    /// A datagram of `n` bytes arrived while closing: it counts toward the budget and a
    /// close is owed in reply. One read again (`refeed`, `n` 0) was counted and answered when it came.
    pub fn on_recv_closing(&mut self, n: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).may_spec() == old(self).may_spec(),
            final(self).phase_spec() == old(self).phase_spec(),
            phase_le(old(self).phase_spec(), final(self).phase_spec()),
            final(self).close_spec() == old(self).close_spec(),
            final(self).deadline_spec() == old(self).deadline_spec(),
            final(self).closes_spec() == old(self).closes_spec(),
            amp_ok(final(self).budget_trace()),
            n == 0 ==> final(self).owed_spec() == old(self).owed_spec(),
    {
        if let Phase::Closing = self.phase {
            self.budget.on_recv(n);
            if n > 0 {
                self.owed = true;
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
    //# An endpoint in the closing state MUST either discard
    //# packets received from an unvalidated address or limit the cumulative
    //# size of packets it sends to an unvalidated address to three times the
    //# size of packets it receives from that address.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
    //# To avoid being used for an amplification attack,
    //# such endpoints MUST limit the cumulative size of packets it sends to
    //# three times the cumulative size of the packets that are received and
    //# attributed to the connection.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.2
    //# While otherwise identical to the closing state, an
    //# endpoint in the draining state MUST NOT send any packets.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.2
    //# An endpoint
    //# MUST NOT send further packets.
    /// A close of `n` bytes may be sent now: only while Closing, only when owed, and after
    /// the first send within the closing budget.
    pub fn may_send_close(&self, n: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.may_send_spec(n),
            r ==> self.phase_spec() is Closing,
            r && self.first_sent_spec() ==> self.within_budget(n),
            // §10.2: the first close goes whenever the path's own limit lets it.
            self.phase_spec() is Closing && !self.first_sent_spec() ==> r,
    {
        match self.phase {
            Phase::Closing => self.owed && (self.closes == 0 || self.closes < CLOSES_MAX && n <= self.budget.budget()),
            _ => false,
        }
    }

    /// A close of `n` bytes went at `now`, with the PTO `pto_us`. The first of a close that did not have to be made restarts the period
    /// (RFC 9000 §10.2: "at least three times the current PTO"), so that it is not over sooner than that after the client was told.
    pub fn on_close_sent(&mut self, n: u64, now: u64, pto_us: u64)
        requires
            old(self).wf(),
            old(self).may_send_spec(n),
        ensures
            final(self).wf(),
            final(self).may_spec() == old(self).may_spec(),
            final(self).phase_spec() == old(self).phase_spec(),
            phase_le(old(self).phase_spec(), final(self).phase_spec()),
            old(self).owed_spec(),
            !final(self).owed_spec(),
            final(self).closes_spec() == old(self).closes_spec() + 1,
            final(self).close_spec() == old(self).close_spec(),
            final(self).deadline_spec() == if old(self).choice_spec() && !old(self).first_sent_spec() {
                Some(restart_at(old(self).deadline_spec(), now, pto_us))
            } else {
                old(self).deadline_spec()
            },
            amp_ok(final(self).budget_trace()),
            old(self).first_sent_spec() ==> final(self).budget_trace()
                == old(self).budget_trace().push(AmpEv::Sent(n as nat)),
    {
        if self.closes > 0 {
            self.budget.on_sent(n);
        } else if let Some((app, code, _)) = &self.close {
            let choice = if *app {
                *code == h3::codes::H3_NO_ERROR || *code == h3::codes::H3_GENERAL_PROTOCOL_ERROR
            } else {
                *code == FINAL_SIZE_ERROR || *code == INVALID_TOKEN || *code == KEY_UPDATE_ERROR || *code == AEAD_LIMIT_REACHED
            };
            let marked = match self.may {
                Some((a, c)) => a == *app && c == *code,
                None => false,
            };
            if choice || marked {
                let x = sat_add(now, sat3(pto_us));
                self.deadline = match self.deadline {
                    Some(d) if d > x => Some(d),
                    _ => Some(x),
                };
            }
        }
        self.closes = self.closes + 1;
        self.owed = false;
    }

    pub fn on_timeout(&mut self, now: u64)
        requires
            old(self).wf(),
        ensures
            final(self).close_spec() == old(self).close_spec(),
            final(self).closes_spec() == old(self).closes_spec(),
            final(self).wf(),
            final(self).may_spec() == old(self).may_spec(),
            phase_le(old(self).phase_spec(), final(self).phase_spec()),
            (old(self).phase_spec() is Closing || old(self).phase_spec() is Draining)
                && (old(self).deadline_spec() matches Some(d) && now >= d)
                ==> final(self).phase_spec() == Phase::Closed,
            final(self).deadline_spec() == old(self).deadline_spec(),
            *final(self) == *old(self) || final(self).phase_spec() is Closed,
            // Only its own deadline closes it.
            final(self).phase_spec() is Closed && !(old(self).phase_spec() is Closed)
                ==> (old(self).deadline_spec() matches Some(d) && now >= d),
            old(self).phase_spec() is Open ==> final(self).phase_spec() is Open,
    {
        match self.phase {
            Phase::Closing | Phase::Draining => {
                if let Some(d) = self.deadline {
                    if now >= d {
                        self.phase = Phase::Closed;
                    }
                }
            },
            _ => {},
        }
    }
}

} // verus!
