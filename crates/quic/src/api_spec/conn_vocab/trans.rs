//! The connection vocabulary's composition lemmas (Task 23, SC-4): what a caller composing two connection steps needs of
//! the closed bodies above, which it cannot open itself. A child of the vocabulary module, so its proofs see those
//! bodies (as `sat.rs`'s do). Proofs only, but for FLOOR-R3's room predicate `v_crypto_room`, which `ConnApi::on_datagram`
//! requires and whose lemmas read the closed bodies above.
use vstd::prelude::*;

use super::super::conn_step::conn_step_poll_cid_updates;
use super::super::conn_view::*;
use super::*;

verus! {

/// `crypto_kept_base` composes, as `crypto_kept` does.
pub proof fn lemma_crypto_kept_base_trans(c: SpecConn, b: SpecConn, a: SpecConn)
    requires
        c.v_crypto_kept_base(b),
        b.v_crypto_kept_base(a),
    ensures
        c.v_crypto_kept_base(a),
{
}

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

/// The CID poll moves no timer: what was later than `t` is, and what was not is not.
pub proof fn lemma_polled_later(a: SpecConn, b: SpecConn, o0: Seq<CidUpdate>, o1: Seq<CidUpdate>, t: u64)
    requires
        conn_step_poll_cid_updates(a, b, o0, o1),
    ensures
        b.v_timers_later(t) == a.v_timers_later(t),
        b.v_acks_later(t) == a.v_acks_later(t),
        b.v_phase_spec() == a.v_phase_spec(),
{
    assert(b.v_pto_spec() == a.v_pto_spec());
    assert(b.v_ld_env() == a.v_ld_env());
    assert(b.v_idle_term() == a.v_idle_term());
    assert(b.v_hs_term() == a.v_hs_term());
    assert forall|k: PacketKind| #![trigger b.v_rs_term(k)] #![trigger a.v_rs_term(k)] b.v_rs_term(k) == a.v_rs_term(k) by {}
    assert forall|k: PacketKind| #![trigger b.v_ack_term(k)] #![trigger a.v_ack_term(k)] b.v_ack_term(k) == a.v_ack_term(k) by {}
}

/// Nor does it give the connection anything to send.
pub proof fn lemma_polled_quiet(a: SpecConn, b: SpecConn, o0: Seq<CidUpdate>, o1: Seq<CidUpdate>)
    requires
        conn_step_poll_cid_updates(a, b, o0, o1),
    ensures
        b.v_probes_out() == a.v_probes_out(),
        b.v_streams_out() == a.v_streams_out(),
        b.v_crypto_out() == a.v_crypto_out(),
        b.v_paths_out() == a.v_paths_out(),
        b.v_close_out() == a.v_close_out(),
        b.v_pn_dry() == a.v_pn_dry(),
        forall|k: PacketKind| #[trigger] b.v_live(k) == a.v_live(k),
        forall|k: PacketKind| #[trigger] b.v_sent(k) == a.v_sent(k),
{
    assert forall|k: PacketKind| #[trigger] b.v_live(k) == a.v_live(k) by {}
    assert forall|k: PacketKind| #[trigger] b.v_sent(k) == a.v_sent(k) by {}
    assert(b.v_left_for_ack() == a.v_left_for_ack());
    assert forall|k: PacketKind| #![trigger b.v_probe_fits(k)] #![trigger a.v_probe_fits(k)] b.v_probe_fits(k) == a.v_probe_fits(k) by {
        assert(b.v_live(k) == a.v_live(k));
        assert(b.v_sent(k) == a.v_sent(k));
        assert(b.tls_out == a.tls_out);
        reveal(SpecConn::v_hs_keyed);
        assert(b.v_hs_keyed() == a.v_hs_keyed());
        assert(b.v_header_bytes_spec(k) == a.v_header_bytes_spec(k));
        assert(b.v_room_spec(k, b.v_left_for_ack() as nat) == a.v_room_spec(k, a.v_left_for_ack() as nat));
    }
    assert forall|k: PacketKind| #![trigger b.v_probe_owed_spec(k)] #![trigger a.v_probe_owed_spec(k)] b.v_probe_owed_spec(k) == a.v_probe_owed_spec(k) by {}
    assert forall|k: PacketKind| #![trigger b.v_crypto_fits(k)] #![trigger a.v_crypto_fits(k)] b.v_crypto_fits(k) == a.v_crypto_fits(k) by {}
    assert forall|k: PacketKind| #![trigger b.v_crypto_due(k)] #![trigger a.v_crypto_due(k)] b.v_crypto_due(k) == a.v_crypto_due(k) by {}
    assert forall|q: PathId| #![trigger b.v_path_owes(q)] #![trigger a.v_path_owes(q)] b.v_path_owes(q) == a.v_path_owes(q) by {}
    assert forall|q: PathId| #![trigger b.v_path_fits(q)] #![trigger a.v_path_fits(q)] b.v_path_fits(q) == a.v_path_fits(q) by {}
    assert(b.v_stream_fits() == a.v_stream_fits());
    assert(b.v_owed_clear() == a.v_owed_clear());
    lemma_pn_dry_out(a);
    lemma_pn_dry_out(b);
    assert(b.v_pn_dry() == a.v_pn_dry()) by {
        assert forall|k: PacketKind| #![trigger b.v_tx_live(k)] #![trigger a.v_tx_live(k)] b.v_tx_live(k) == a.v_tx_live(k) && b.v_no_pn(k) == a.v_no_pn(k) by {
            super::unfold::lemma_unfold_v_tx_live(a, k);
            super::unfold::lemma_unfold_v_tx_live(b, k);
            super::unfold::lemma_unfold_v_no_pn(a, k);
            super::unfold::lemma_unfold_v_no_pn(b, k);
            assert(b.v_sent(k) == a.v_sent(k));
        }
    }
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

pub proof fn lemma_crypto_kept_same(c: SpecConn)
    ensures
        c.v_crypto_kept(c),
{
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

impl SpecConn {
    /// Some space in use can number no packet more: nothing further may be sent (RFC 9000 §12.3).
    pub open spec fn v_pn_dry(&self) -> bool {
        exists|k: PacketKind| #[trigger] self.v_tx_live(k) && self.v_no_pn(k)
    }

    /// No space in use went since `o`, and none heard of a larger acknowledged number.
    pub open spec fn v_tx_frozen(&self, o: SpecConn) -> bool {
        forall|k: PacketKind| (#[trigger] self.v_sent(k)).largest_acked_spec() == o.v_sent(k).largest_acked_spec() && (o.v_tx_live(k)
            ==> self.v_tx_live(k))
    }

    /// The pump's step keeps every packet number space, and the ones in use.
    pub proof fn lemma_backlog_tx(o: SpecConn, n: SpecConn)
        requires
            crate::api_spec::conn_step::conn_step_backlog_step(o, n),
        ensures
            n.v_tx_frozen(o),
            n.v_tx_pns_same(o),
    {
        assert forall|k: PacketKind| (#[trigger] n.v_sent(k)).largest_acked_spec() == o.v_sent(k).largest_acked_spec() && (o.v_tx_live(k)
            ==> n.v_tx_live(k)) by {}
    }

    /// A record processed (`count_record`) keeps them too.
    pub proof fn lemma_counted_tx(o: SpecConn, n: SpecConn)
        requires
            crate::api_spec::conn_record::conn_step_counted(o, n),
        ensures
            n.v_tx_frozen(o),
            n.v_tx_pns_same(o),
    {
        assert forall|k: PacketKind| (#[trigger] n.v_sent(k)).largest_acked_spec() == o.v_sent(k).largest_acked_spec() && (o.v_tx_live(k)
            ==> n.v_tx_live(k)) by {}
    }
}

/// `v_pn_dry` is `v_pn_out`, the generated view of `Connection::pn_out`.
pub proof fn lemma_pn_dry_out(v: SpecConn)
    ensures
        v.v_pn_dry() == v.v_pn_out(),
{
    super::unfold::lemma_unfold_v_pn_out(v);
    if v.v_pn_dry() {
        let k = choose|k: PacketKind| #[trigger] v.v_tx_live(k) && v.v_no_pn(k);
        super::unfold::lemma_unfold_v_no_pn(v, k);
        super::unfold::lemma_unfold_v_pn_spent(v, k);
        assert(v.v_tx_live(k) && v.v_pn_spent(k));
    }
    if v.v_pn_out() {
        let k = choose|k: PacketKind| #[trigger] v.v_tx_live(k) && v.v_pn_spent(k);
        super::unfold::lemma_unfold_v_no_pn(v, k);
        super::unfold::lemma_unfold_v_pn_spent(v, k);
        assert(v.v_tx_live(k) && v.v_no_pn(k));
    }
}

} // verus!
