//! The road of a client whose address is not validated yet (RFC 9000 §8.1): what its path received leaves room for a full datagram
//! (`early_road`). Then nothing but loss recovery holds a packet of the handshake back, and a poll that found nothing more to send left no probe
//! and no CRYPTO data owed that could go. `road.rs` has the same of a validated address.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::road::*;
#[cfg(verus_keep_ghost)]
use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use super::path_heard::tr;
#[cfg(verus_keep_ghost)]
use super::path_run::{path_ran, val_of};
#[cfg(verus_keep_ghost)]
use crate::amp::{recv_sum, sent_sum, validated_in};
use crate::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::{rec_has_backlog, sp, stale_left};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::{SpecRecBatch, SpecRecovery};
#[cfg(verus_keep_ghost)]
use crate::api_spec::evict::path_slot;
use crate::codes::{AEAD_CONF_LIMIT, MAX_CID_LEN};
use crate::codes::MIN_INITIAL_DATAGRAM;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use super::owed::*;
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use crate::conn::rxq_of;
#[cfg(verus_keep_ghost)]
use crate::payload::frames_elicit;

verus! {

/// By its history a path may be sent 1200 bytes more: its address is validated, or three times what came from there leaves them.
pub open spec fn room_by(t: Seq<AmpEv>) -> bool {
    validated_in(t) || sent_sum(t) + MIN_INITIAL_DATAGRAM <= 3 * recv_sum(t) && sent_sum(t) + MIN_INITIAL_DATAGRAM <= u64::MAX
}

/// The path that `v` is on may, and nobody answered a challenge there.
pub open spec fn early_road(v: SpecConn) -> bool {
    let (ps, t) = (v.paths.paths, tr(v.paths.paths, v.paths.paths.active_spec()));
    &&& ps.wf() && ps.has(ps.active_spec())
    &&& room_by(t)
    &&& forall|i: int| 0 <= i < t.len() ==> !(#[trigger] t[i] is Answered)
    &&& v.v_client_scid_spec().len() <= MAX_CID_LEN
}

/// So the path takes a full datagram, with room in a packet of the handshake for a CRYPTO frame.
#[verifier::spinoff_prover]
proof fn lemma_early_left(v: SpecConn, k: PacketKind)
    requires
        early_road(v),
        !(k is OneRtt),
    ensures
        !v.paths.paths.mtu_failed_spec(v.paths.paths.active_spec()),
        v.v_left_for_ack() >= MIN_INITIAL_DATAGRAM,
        v.v_room_spec(k, v.v_left_for_ack() as nat) matches Some(r) && r >= 1100,
{
    let ps = v.paths.paths;
    let p = ps.path(ps.active_spec());
    ps.lemma_wf();
    assert(tr(ps, ps.active_spec()) == p.amp_trace);
    assert(val_of(p) == super::path_run::val_run(p.amp_trace)) by {
        reveal(path_ran);
    }
    lemma_never_small(p.amp_trace);
    assert(val_of(p).mtu_failed == p.mtu_failed);
    if validated_in(p.amp_trace) {
        ps.lemma_budget_valid(ps.active_spec());
    } else {
        crate::path::Paths::lemma_budget_is(&ps, ps.active_spec());
    }
    lemma_unfold_v_left_for_ack(v);
    lemma_unfold_v_client_scid_spec(v);
    lemma_unfold_v_header_bytes_spec(v, k);
    lemma_unfold_v_room_spec(v, k, v.v_left_for_ack() as nat);
}

/// Space `k` of the handshake can seal one packet more.
pub open spec fn may_seal(v: SpecConn, k: PacketKind) -> bool {
    &&& !(k is OneRtt)
    &&& v.v_live(k)
    &&& k is Handshake ==> v.v_hs_keyed()
    &&& v.v_sent(k).next_pn_spec() < AEAD_CONF_LIMIT
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# When a PTO timer expires, a sender MUST send at least one ack-
//# eliciting packet in the packet number space as a probe.
/// A poll that left no probe it could send left none owed.
pub proof fn lemma_early_probe_gone(v: SpecConn, k: PacketKind)
    requires
        early_road(v),
        may_seal(v, k),
        v.v_phase_spec() is Open,
        v.v_probes_out(),
    ensures
        v.rs matches Some(r) ==> r.probes_owed[sp(k)] == 0,
{
    lemma_early_left(v, k);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_probe_fits(v, k);
    lemma_unfold_v_probes_out(v);
    lemma_unfold_v_probe_owed_spec(v, k);
    assert(v.v_probe_fits(k));
}

/// Nor does anything keep that probe's timer from being set.
pub proof fn lemma_early_pto_free(v: SpecConn, k: PacketKind)
    requires
        early_road(v),
        !(k is OneRtt),
    ensures
        !v.v_pto_blocked_spec(k),
{
    lemma_early_left(v, k);
    lemma_unfold_v_pto_blocked_spec(v, k);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# An endpoint MUST acknowledge all ack-eliciting Initial and Handshake
//# packets immediately
/// The ACK timer runs for Initial packet `j` of the log, over since it came.
pub proof fn lemma_early_ack_timed(v: SpecConn, j: int)
    requires
        conn_inv(v),
        acks_tied(v),
        early_road(v),
        may_seal(v, PacketKind::Initial),
        v.v_phase_spec() is Open,
        0 <= j < v.rx_log.len(),
        v.rx_log[j].p.kind is Initial,
        frames_elicit(v.rx_log[j].p.frames),
        !acked_since(v.out_log, v.rx_log[j].sent, PacketKind::Initial, v.rx_log[j].p.pn),
    ensures
        v.v_ack_term(PacketKind::Initial) matches Some(t) && t <= v.rx_log[j].now,
{
    let (x, k) = (v.rx_log[j], PacketKind::Initial);
    assert(v.spaces.recv_i.wf());
    lemma_unfold_v_live(v, k);
    lemma_unfold_v_phase_spec(v);
    assert(ack_owed(v.v_recv(x.p.kind), x)) by {
        reveal(acks_tied);
        assert(rxq_of(v).opens(x.p.kind));
        assert(answered_or_owed(v.out_log, v.v_recv(x.p.kind), x));
    }
    lemma_early_left(v, k);
    lemma_unfold_v_sent(v, k);
    lemma_unfold_v_recv(v, k);
    lemma_unfold_v_ack_fits(v, k);
    v.spaces.recv_i.lemma_full_fits(v.now, v.hs.local_tp.ack_delay_exponent, v.v_room_spec(k, v.v_left_for_ack() as nat)->0 as int);
    lemma_answer_timed(v, j);
}

/// A poll that found nothing more to send left no CRYPTO data of a handshake space that could go: the Initial space's probe,
/// which would go before it, has gone.
pub proof fn lemma_early_crypto_gone(v: SpecConn, k: PacketKind)
    requires
        crate::conn::conn_ld_ok(v),
        may_seal(v, PacketKind::Initial),
        v.v_probes_out(),
        v.rs matches Some(r) && r.space_gen[0] == 0,
        road_ok(v),
        early_road(v),
        !(k is OneRtt),
        v.v_live(k),
        // a Handshake probe owed would go first
        k is Initial ==> may_seal(v, PacketKind::Handshake),
        v.v_phase_spec() is Open,
        v.v_crypto_out(),
        v.rs matches Some(r) && unheld(r, path_slot(v.paths.paths.active_spec())) && r.space_gen[sp(k)] == 0,
    ensures
        !v.v_crypto_due(k),
{
    reveal(road_ok);
    let r = v.rs->0;
    lemma_early_left(v, k);
    lemma_early_probe_gone(v, PacketKind::Initial);
    if k is Initial {
        lemma_early_probe_gone(v, PacketKind::Handshake);
    }
    reveal(crate::conn::conn_ld_ok);
    super::ld_out::lemma_owes_apart(v.ld, v.ld.steps.len() as int);
    reveal(super::ld_out::owes_apart);
    assert(r.probes_owed[0] == 0 && r.probes_owed[2] == 0);
    assert(r.backlog =~= Seq::<SpecRecBatch>::empty());
    assert(stale_left(r) == 0);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_rec_room_ok(v, k);
    lemma_unfold_v_rec_room_for(v, k, v.v_done_due(k));
    lemma_unfold_v_rec_room_for(v, k, false);
    lemma_unfold_v_crypto_fits(v, k);
    lemma_unfold_v_crypto_out(v);
    assert(v.v_crypto_fits(k));
}

} // verus!
