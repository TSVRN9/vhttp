//! The connection vocabulary's composition lemmas (Task 23, SC-4): what a caller composing two connection steps needs of
//! the closed bodies above, which it cannot open itself. A child of the vocabulary module, so its proofs see those
//! bodies (as `sat.rs`'s do). Proofs only, but for FLOOR-R3's room predicate `v_crypto_room`, which `ConnApi::on_datagram`
//! requires and whose lemmas read the closed bodies above.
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

/// A connection with a path has a probe timeout of at least the granularity (RFC 9002 §6.2.1).
pub proof fn lemma_v_pto_pos(c: SpecConn)
    requires
        c.paths.paths.ids().len() > 0,
    ensures
        c.v_pto_spec() > 0,
{
    let mad = c.v_peer_mad_spec();
    let s = crate::api_spec::evict::slots(c.paths.paths.ids());
    crate::conn::lemma_pto_max_ge(c.rs->0, s, mad, 0);
    crate::conn::lemma_pto_period_pos(c.rs->0, s[0], mad);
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

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.5
//# Implementations MUST support buffering at least 4096 bytes of data
//# received in out-of-order CRYPTO frames.
/// Ruling FLOOR-R3: while open, every level has room for `g` more CRYPTO positions within `MAX_CRYPTO_HELD`, so a
/// CRYPTO frame among them is refused only past §7.5's floor (`crypto_stream::lemma_crypto_floor_held`).
/// `ConnApi::on_datagram` requires it for its packets' CRYPTO bytes; `v_crypto_held_ok` gives it for a datagram.
pub open spec fn v_crypto_room(c: SpecConn, g: nat) -> bool {
    c.v_phase_spec() is Open ==> forall|k: PacketKind| #[trigger] c.v_crypto_held(k) + g
        <= crate::crypto_stream::MAX_CRYPTO_HELD
}

/// Less room needed is room.
pub proof fn lemma_v_room_mono(c: SpecConn, g1: nat, g2: nat)
    requires
        v_crypto_room(c, g1),
        g2 <= g1,
    ensures
        v_crypto_room(c, g2),
{
}

/// `v_crypto_held_ok` leaves room for a datagram: `MAX_CRYPTO_HELD` is `MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD`.
pub proof fn lemma_v_room_held_ok(c: SpecConn)
    requires
        v_crypto_held_ok(c),
    ensures
        v_crypto_room(c, crate::aead::MAX_UDP_PAYLOAD as nat),
{
    crate::crypto_stream::lemma_crx_store_bytes();
}

/// A connection holding nothing has room for a datagram.
pub proof fn lemma_v_room_fresh(c: SpecConn, g: nat)
    requires
        c.v_crypto_backlog() == 0,
        g <= crate::aead::MAX_UDP_PAYLOAD,
    ensures
        v_crypto_room(c, g),
{
    crate::crypto_stream::lemma_backlog3(c.crypto.crx_i, c.crypto.crx_h, c.crypto.crx_1);
    crate::crypto_stream::lemma_crx_store_bytes();
    assert forall|k: PacketKind| #[trigger] c.v_crypto_held(k) + g <= crate::crypto_stream::MAX_CRYPTO_HELD by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
}

} // verus!
