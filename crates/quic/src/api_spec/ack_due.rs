//! An acknowledgement owed in time goes in time (RFC 9000 §13.2.1): on the open road (road.rs) an ACK of every 1-RTT packet remembered fits
//! a datagram, so the ACK timer runs for each ack-eliciting packet that no datagram since has acknowledged.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use super::owed::*;
#[cfg(verus_keep_ghost)]
use super::path_heard::tr;
#[cfg(verus_keep_ghost)]
use super::path_run::val_of;
#[cfg(verus_keep_ghost)]
use super::road::*;
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use crate::conn::rxq_of;
use crate::codes::{AEAD_CONF_LIMIT, MAX_CID_LEN};
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::payload::frames_elicit;

verus! {

/// The ACK fits.
#[verifier::spinoff_prover]
proof fn lemma_ack_fits(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        v.spaces.recv_1.wf(),
        v.spaces.recv_1.eliciting_since_ack() > 0,
    ensures
        v.v_ack_fits(PacketKind::OneRtt),
{
    reveal(road_ok);
    let (ps, k) = (v.paths.paths, PacketKind::OneRtt);
    let p = ps.path(ps.active_spec());
    assert(free_path(p));
    assert(ps.ever(ps.active_spec()) ==> tr(ps, ps.active_spec()) == p.amp_trace);
    lemma_never_small(p.amp_trace);
    assert(val_of(p).mtu_failed == p.mtu_failed);
    lemma_unfold_v_left_for_ack(v);
    lemma_unfold_v_active_dcid_spec(v);
    lemma_unfold_v_header_bytes_spec(v, k);
    lemma_unfold_v_room_spec(v, k, v.v_left_for_ack() as nat);
    lemma_unfold_v_recv(v, k);
    lemma_unfold_v_ack_fits(v, k);
    v.spaces.recv_1.lemma_full_fits(v.now, v.hs.local_tp.ack_delay_exponent, v.v_room_spec(k, v.v_left_for_ack() as nat)->0 as int);
}

/// So the timer runs for packet `j` of the log, and ends no later than `answer_by`.
#[verifier::spinoff_prover]
pub proof fn lemma_ack_timed(v: SpecConn, j: int)
    requires
        conn_inv(v),
        acks_tied(v),
        on_open_road(v),
        v.v_live(PacketKind::OneRtt),
        0 <= j < v.rx_log.len(),
        v.rx_log[j].p.kind is OneRtt,
        frames_elicit(v.rx_log[j].p.frames),
        !acked_since(v.out_log, v.rx_log[j].sent, PacketKind::OneRtt, v.rx_log[j].p.pn),
    ensures
        v.v_ack_term(PacketKind::OneRtt) matches Some(t) && t <= answer_by(v, v.rx_log[j]),
{
    let x = v.rx_log[j];
    assert(road_ok(v) && v.spaces.recv_1.wf());
    assert(ack_owed(v.v_recv(x.p.kind), x)) by {
        reveal(acks_tied);
        assert(rxq_of(v).opens(x.p.kind));
        assert(answered_or_owed(v.out_log, v.v_recv(x.p.kind), x));
    }
    lemma_unfold_v_recv(v, PacketKind::OneRtt);
    lemma_ack_fits(v);
    lemma_answer_timed(v, j);
}

/// So does one of the Handshake space's, before the handshake is complete, once a Handshake packet came.
#[verifier::spinoff_prover]
proof fn lemma_hs_ack_fits(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        v.v_live(PacketKind::Handshake),
        v.v_phase_spec() is Open,
        v.spaces.sent_h.next_pn < AEAD_CONF_LIMIT,
        v.v_client_scid_spec().len() <= MAX_CID_LEN,
        v.spaces.recv_h.wf(),
        v.spaces.recv_h.eliciting_since_ack() > 0,
    ensures
        v.v_ack_fits(PacketKind::Handshake),
{
    reveal(road_ok);
    let (ps, k) = (v.paths.paths, PacketKind::Handshake);
    let p = ps.path(ps.active_spec());
    assert(free_path(p));
    assert(ps.ever(ps.active_spec()) ==> tr(ps, ps.active_spec()) == p.amp_trace);
    lemma_never_small(p.amp_trace);
    assert(val_of(p).mtu_failed == p.mtu_failed);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_live(v, k);
    lemma_unfold_v_client_scid_spec(v);
    lemma_unfold_v_left_for_ack(v);
    lemma_unfold_v_header_bytes_spec(v, k);
    lemma_unfold_v_room_spec(v, k, v.v_left_for_ack() as nat);
    lemma_unfold_v_sent(v, k);
    lemma_unfold_v_recv(v, k);
    lemma_unfold_v_ack_fits(v, k);
    v.spaces.recv_h.lemma_full_fits(v.now, v.hs.local_tp.ack_delay_exponent, v.v_room_spec(k, v.v_left_for_ack() as nat)->0 as int);
}

/// And the timer runs for Handshake packet `j` of the log, over since it came (§13.2.1 has it acknowledged at once).
#[verifier::spinoff_prover]
pub proof fn lemma_hs_ack_timed(v: SpecConn, j: int)
    requires
        conn_inv(v),
        acks_tied(v),
        on_open_road(v),
        v.v_live(PacketKind::Handshake),
        v.v_phase_spec() is Open,
        v.spaces.sent_h.next_pn < AEAD_CONF_LIMIT,
        v.v_client_scid_spec().len() <= MAX_CID_LEN,
        0 <= j < v.rx_log.len(),
        v.rx_log[j].p.kind is Handshake,
        frames_elicit(v.rx_log[j].p.frames),
        !acked_since(v.out_log, v.rx_log[j].sent, PacketKind::Handshake, v.rx_log[j].p.pn),
    ensures
        v.v_ack_term(PacketKind::Handshake) matches Some(t) && t <= v.rx_log[j].now,
{
    let x = v.rx_log[j];
    assert(road_ok(v) && v.spaces.recv_h.wf());
    lemma_unfold_v_live(v, PacketKind::Handshake);
    assert(ack_owed(v.v_recv(x.p.kind), x)) by {
        reveal(acks_tied);
        assert(rxq_of(v).opens(x.p.kind));
        assert(answered_or_owed(v.out_log, v.v_recv(x.p.kind), x));
    }
    lemma_unfold_v_recv(v, PacketKind::Handshake);
    lemma_hs_ack_fits(v);
    lemma_answer_timed(v, j);
}

} // verus!
