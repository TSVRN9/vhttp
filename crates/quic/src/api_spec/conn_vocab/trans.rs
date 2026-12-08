//! The connection vocabulary's composition lemmas (Task 23, SC-4): what a caller composing two connection steps needs of
//! the closed bodies above, which it cannot open itself. A child of the vocabulary module, so its proofs see those
//! bodies (as `sat.rs`'s do). Proofs only: nothing here defines vocabulary.
use vstd::prelude::*;

use super::super::conn_view::*;
use super::*;

verus! {

/// `crypto_kept` composes: two steps that each keep the CRYPTO state keep it across both.
pub proof fn lemma_crypto_kept_trans(c: SpecConn, b: SpecConn, a: SpecConn)
    requires
        c.v_crypto_kept(b),
        b.v_crypto_kept(a),
    ensures
        c.v_crypto_kept(a),
{
}

/// `keeps_later` opened: the clock does not go back, and a deadline no timer had passed by `t` stays unpassed.
pub proof fn lemma_keeps_later_timers(c: SpecConn, o: SpecConn, t: u64)
    requires
        c.v_keeps_later(o),
    ensures
        o.v_now_spec() <= c.v_now_spec(),
        t < u64::MAX && t <= o.v_now_spec() && o.v_timers_later(t) ==> c.v_timers_later(t),
{
}

/// `keeps_later` composes: the clock, the timers `o` had later, the CRYPTO state, the phase and the backlog measure carry
/// across two steps that each keep them.
pub proof fn lemma_keeps_later_trans(c: SpecConn, b: SpecConn, a: SpecConn)
    requires
        c.v_keeps_later(b),
        b.v_keeps_later(a),
    ensures
        c.v_keeps_later(a),
{
}

/// A step that keeps `keeps_later` keeps the CRYPTO state in `crypto_kept`'s sense (its own doc: the CRYPTO streams and
/// completion are unchanged, no reopening).
pub proof fn lemma_keeps_later_crypto_kept(c: SpecConn, o: SpecConn)
    requires
        c.v_keeps_later(o),
    ensures
        c.v_crypto_kept(o),
{
}

/// A step that keeps `keeps_later` leaves the 1-RTT liveness alone and every drained CRYPTO level drained (its CRYPTO
/// streams are unchanged).
pub proof fn lemma_keeps_later_live_drained(c: SpecConn, o: SpecConn)
    requires
        c.v_keeps_later(o),
    ensures
        c.v_live(PacketKind::OneRtt) == o.v_live(PacketKind::OneRtt),
        v_drained_kept(c, o),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
{
    assert forall|k: PacketKind| #[trigger] v_crypto_drained(o, k) implies v_crypto_drained(c, k) by {
        assert(c.v_crypto_base_spec(k) == o.v_crypto_base_spec(k));
        assert(c.v_crypto_contiguous_spec(k) == o.v_crypto_contiguous_spec(k));
    }
}

/// `keeps_later` is reflexive.
pub proof fn lemma_keeps_later_refl(c: SpecConn)
    ensures
        c.v_keeps_later(c),
{
    assert forall|t: u64| t < u64::MAX && t <= c.now && #[trigger] c.v_timers_later(t) implies c.v_timers_later(t) by {}
}

} // verus!
