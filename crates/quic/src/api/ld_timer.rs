//! RFC 9002's loss detection timer, transcribed: `SetLossDetectionTimer`, `GetLossTimeAndSpace` and `GetPtoTimeAndSpace`
//! (Appendix A.8) and the PTO branch of `OnLossDetectionTimeout` (A.9). The RFC has ONE such timer for all packet number
//! spaces, so these specs read all three at once; a rule stated here per space would lose the MUST of §6.2.1
//! (docs/rca/2026-12-22-pto-beside-loss-time.md).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::recovery::*;
use crate::api_spec::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]
use crate::conn::{covers, later};
use crate::datagram::PathId;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::recovery::sat_add;

verus! {

/// What the timer reads beside the recovery: the spaces in use (`live`, by `sp`: keys not discarded, §6.4; Application
/// Data only once the handshake is confirmed, §6.2.1), the spaces whose smallest probe the anti-amplification limit does not
/// let out (`blocked`, by `sp`), the slot of the active path (`path_slot`, the recovery's key), whose RTT estimate the PTO
/// uses, and the peer's `max_ack_delay`.
pub struct LdEnv {
    pub live: Seq<bool>,
    pub blocked: Seq<bool>,
    pub active: PathId,
    pub mad: u64,
}

/// `loss_time[k]`, for a space in use. A saturated time (`u64::MAX`) is no time.
pub open spec fn rfc_loss_time(v: SpecRecovery, e: LdEnv, k: PacketKind) -> Option<u64> {
    match v.loss_time[sp(k)] {
        Some(t) => if e.live[sp(k)] && t < u64::MAX { Some(t) } else { None },
        None => None,
    }
}

/// The earlier of a space's time and the earliest of the spaces before it, which wins a tie (A.8's strict `<`).
pub open spec fn rfc_earlier(a: Option<(u64, PacketKind)>, t: Option<u64>, k: PacketKind) -> Option<(u64, PacketKind)> {
    match (a, t) {
        (Some(x), Some(y)) => if y < x.0 { Some((y, k)) } else { a },
        (None, Some(y)) => Some((y, k)),
        (_, None) => a,
    }
}

/// `GetLossTimeAndSpace` (A.8): the earliest loss time of all spaces.
pub open spec fn rfc_loss_time_and_space(v: SpecRecovery, e: LdEnv) -> Option<(u64, PacketKind)> {
    let i = rfc_earlier(None, rfc_loss_time(v, e, PacketKind::Initial), PacketKind::Initial);
    let h = rfc_earlier(i, rfc_loss_time(v, e, PacketKind::Handshake), PacketKind::Handshake);
    rfc_earlier(h, rfc_loss_time(v, e, PacketKind::OneRtt), PacketKind::OneRtt)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO period is the amount of time that a sender ought to wait for
//# an acknowledgment of a sent packet.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2.1
//# If
//# no additional data can be sent, the server's PTO timer MUST NOT be
//# armed until datagrams have been received from the client because
//# packets sent on PTO count against the anti-amplification limit.
/// Space `k`'s PTO deadline in `GetPtoTimeAndSpace` (A.8): the PTO period after its last ack-eliciting send, while the space
/// is in use with such a packet in flight, and the limit lets a probe of it out. A.8 asks only whether the server is at the
/// limit; a budget too small for a probe is the same case, since the PTO would back off and send nothing. One case is ours: a space whose PTO fired and whose probe is still owed has
/// none, since the probe goes out at the next `poll_transmit` (`probes_out`) and restarts it.
pub open spec fn rfc_pto_time(v: SpecRecovery, e: LdEnv, k: PacketKind) -> Option<u64> {
    if e.live[sp(k)] && !e.blocked[sp(k)] && rec_flight(v, k) && v.probes_owed[sp(k)] == 0 {
        Some(sat_add(v.last_sent[sp(k)], pto_period_spec(v, e.active, k, e.mad)))
    } else {
        None
    }
}

/// `GetPtoTimeAndSpace` (A.8): the earliest PTO deadline of all spaces.
pub open spec fn rfc_pto_time_and_space(v: SpecRecovery, e: LdEnv) -> Option<(u64, PacketKind)> {
    let i = rfc_earlier(None, rfc_pto_time(v, e, PacketKind::Initial), PacketKind::Initial);
    let h = rfc_earlier(i, rfc_pto_time(v, e, PacketKind::Handshake), PacketKind::Handshake);
    rfc_earlier(h, rfc_pto_time(v, e, PacketKind::OneRtt), PacketKind::OneRtt)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO timer MUST NOT be set if a timer is set for time threshold
//# loss detection; see Section 6.1.2.
/// `SetLossDetectionTimer` (A.8): the earliest loss time of any space, whatever the anti-amplification limit; with none, the
/// earliest PTO of a space that may send its probe (`rfc_pto_time`).
pub open spec fn rfc_ld_timer(v: SpecRecovery, e: LdEnv) -> Option<u64> {
    match rfc_loss_time_and_space(v, e) {
        Some(x) => Some(x.0),
        None => match rfc_pto_time_and_space(v, e) {
            Some(x) => Some(x.0),
            None => None,
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# In addition to sending data in the packet number space for which the
//# timer expired, the sender SHOULD send ack-eliciting packets from
//# other packet number spaces with in-flight data, coalescing packets if
//# possible.
/// The spaces that owe a probe once a PTO fires: every one in use with data in flight.
pub open spec fn rfc_probe_spaces(v: SpecRecovery, e: LdEnv) -> Seq<bool> {
    seq![
        e.live[0] && rec_flight(v, PacketKind::Initial),
        e.live[1] && rec_flight(v, PacketKind::Handshake),
        e.live[2] && rec_flight(v, PacketKind::OneRtt),
    ]
}

/// The PTO branch of `OnLossDetectionTimeout` (A.9) at `t`, after the loss passes left `v`: when the timer that then runs is a
/// PTO and has expired, that one space's PTO fires, with one backoff step; else nothing does.
pub open spec fn rfc_pto_timeout(v: SpecRecovery, e: LdEnv, t: u64) -> SpecRecovery {
    match rfc_pto_time_and_space(v, e) {
        Some(x) => if rfc_loss_time_and_space(v, e) is None && x.0 <= t {
            rec_pto_fired(v, x.1, rfc_probe_spaces(v, e))
        } else {
            v
        },
        None => v,
    }
}

/// From `v` to `w`, the timer ran at `t` (A.9): `w` is what `rfc_pto_timeout` gives from the state the loss passes left,
/// which is `w` with `v`'s backoff and owed probes. So the backoff and the probes owed move exactly when a PTO expired
/// with no loss time set in any space, by one step, and otherwise stay. The PTO's own inputs are `v`'s.
pub open spec fn pto_ran(v: SpecRecovery, w: SpecRecovery, e: LdEnv, t: u64) -> bool {
    &&& w.rtt == v.rtt
    &&& w.last_sent == v.last_sent
    &&& w == rfc_pto_timeout(
        SpecRecovery { pto_count: v.pto_count, probes_owed: v.probes_owed, probe_first: v.probe_first, ..w },
        e,
        t,
    )
}

/// Space `k`'s part of the one timer: its loss time; with no loss time set in any space, its PTO.
pub open spec fn ld_term(v: SpecRecovery, e: LdEnv, k: PacketKind) -> Option<u64> {
    if rfc_loss_time(v, e, k) is Some {
        rfc_loss_time(v, e, k)
    } else if rfc_loss_time_and_space(v, e) is None {
        rfc_pto_time(v, e, k)
    } else {
        None
    }
}

/// The RFC's one timer is the earliest of the spaces' parts, and no part is a PTO while any space has a loss time set.
pub proof fn lemma_ld_terms(v: SpecRecovery, e: LdEnv)
    ensures
        forall|k: PacketKind| covers(rfc_ld_timer(v, e), #[trigger] ld_term(v, e, k)),
        rfc_ld_timer(v, e) is Some ==> exists|k: PacketKind| #[trigger] ld_term(v, e, k) == rfc_ld_timer(v, e),
        forall|j: PacketKind, k: PacketKind| (#[trigger] rfc_loss_time(v, e, j)) is Some ==> #[trigger] ld_term(v, e, k)
            == rfc_loss_time(v, e, k),
        forall|t: u64| #[trigger] later(rfc_ld_timer(v, e), t) <==> later(ld_term(v, e, PacketKind::Initial), t) && later(
            ld_term(v, e, PacketKind::Handshake),
            t,
        ) && later(ld_term(v, e, PacketKind::OneRtt), t),
{
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    let r = rfc_ld_timer(v, e);
    assert(covers(r, ld_term(v, e, i)) && covers(r, ld_term(v, e, h)) && covers(r, ld_term(v, e, o)));
    assert(r is Some ==> r == ld_term(v, e, i) || r == ld_term(v, e, h) || r == ld_term(v, e, o));
    assert forall|k: PacketKind| covers(r, #[trigger] ld_term(v, e, k)) by {
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
    assert forall|j: PacketKind, k: PacketKind| (#[trigger] rfc_loss_time(v, e, j)) is Some implies #[trigger] ld_term(v, e, k)
        == rfc_loss_time(v, e, k) by {
        match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
}

/// After `rfc_pto_timeout` at `t` the timer runs later than `t`, if every loss time does: a fired PTO leaves a probe owed
/// in every space it covers.
pub proof fn lemma_pto_timeout_later(v: SpecRecovery, e: LdEnv, t: u64)
    requires
        rec_inv(v),
        forall|k: PacketKind| later(#[trigger] rfc_loss_time(v, e, k), t),
    ensures
        forall|k: PacketKind| later(#[trigger] ld_term(rfc_pto_timeout(v, e, t), e, k), t),
{
    let w = rfc_pto_timeout(v, e, t);
    lemma_ld_terms(v, e);
    assert forall|k: PacketKind| later(#[trigger] ld_term(w, e, k), t) by {
        assert(rfc_loss_time(w, e, k) == rfc_loss_time(v, e, k));
        assert(later(rfc_loss_time(v, e, k), t));
        assert(rfc_loss_time_and_space(w, e) == rfc_loss_time_and_space(v, e));
        if w != v {
            assert(bl_count(w, k) == bl_count(v, k));
            assert(rec_flight(w, k) == rec_flight(v, k));
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        } else {
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
    }
}

/// With no timer due, nothing fires.
pub proof fn lemma_pto_quiet(v: SpecRecovery, e: LdEnv, t: u64)
    requires
        forall|k: PacketKind| later(#[trigger] ld_term(v, e, k), t),
    ensures
        pto_ran(v, v, e, t),
{
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    assert(later(ld_term(v, e, i), t) && later(ld_term(v, e, h), t) && later(ld_term(v, e, o), t));
}

/// The bug (docs/rca/2026-12-22-pto-beside-loss-time.md): beside a Handshake loss time at `t`, an Initial PTO due earlier.
/// The specs reject a timer set for that PTO, and a timeout that fires it.
pub proof fn lemma_pto_beside_loss_time_rejects(v: SpecRecovery, e: LdEnv, d: u64, t: u64, others: Seq<bool>)
    requires
        rfc_pto_time(v, e, PacketKind::Initial) == Some(d),
        rfc_loss_time(v, e, PacketKind::Initial) is None,
        rfc_loss_time(v, e, PacketKind::Handshake) == Some(t),
        rfc_loss_time(v, e, PacketKind::OneRtt) is None,
        v.space_gen[0] == 0,
        d < t,
    ensures
        rfc_ld_timer(v, e) == Some(t),
        rfc_ld_timer(v, e) != Some(d),
        pto_ran(v, v, e, d),
        !pto_ran(v, rec_pto_fired(v, PacketKind::Initial, others), e, d),
{
    let w = rec_pto_fired(v, PacketKind::Initial, others);
    // The fired state owes a probe; what the rule gives owes `v`'s none.
    assert(w.probes_owed[0] == 1);
    assert(v.probes_owed[0] == 0);
}

} // verus!
