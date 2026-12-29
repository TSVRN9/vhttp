//! At most one packet number space can have a packet due (row mm-persist-all). A packet is due only below its space's largest
//! acknowledged number, and only one space has both that and a packet in flight: by the order of the handshake. An ACK frame of a
//! space was read from a packet of that space (`named_told`); a Handshake packet processed ended the Initial space
//! (RFC 9001 §4.9.1), and no 1-RTT packet is processed before the handshake is complete (§5.7), which ends both others.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::conn_vocab::unfold::{lemma_unfold_v_recv, lemma_unfold_v_sent};
#[cfg(verus_keep_ghost)]
use super::ld_told::{lemma_acked_named, names, named_in};
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use crate::conn::conn_ld_ok;
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;

verus! {

/// Space `k` has a packet in flight and a largest acknowledged number, without which none of its packets is due.
pub open spec fn due_able(v: SpecConn, k: PacketKind) -> bool {
    v.ld.now_state().la[sp(k)] is Some && v.ld.now_state().fl[sp(k)].len() > 0
}

/// An open connection's Handshake space has a largest acknowledged number only once the Initial one is given up, and its 1-RTT
/// space only once both others are.
proof fn lemma_acked_later(v: SpecConn)
    requires
        conn_inv(v),
        v.v_phase_spec() is Open,
    ensures
        v.ld.now_state().la[1] is Some ==> !v.live.live_i,
        v.ld.now_state().la[2] is Some ==> !v.live.live_i && !v.live.live_h,
{
    assert(conn_ld_ok(v));
    reveal(conn_ld_ok);
    if v.ld.now_state().la[1] is Some {
        let k = PacketKind::Handshake;
        lemma_unfold_v_sent(v, k);
        let n = v.ld.now_state().la[1]->0;
        lemma_acked_named(v, k, n);
        let j = choose|j: int| 0 <= j < v.rx_log.len() && names(#[trigger] v.rx_log[j], k, n);
        assert(crate::rfc_conn::conn_tied(v));
        crate::api_spec::acks::lemma_got_at(v, j);
        lemma_unfold_v_recv(v, k);
        assert(v.spaces.recv_h.received_pns().contains(v.rx_log[j].p.pn));
        assert(crate::api_spec::crypto_log::initial_ended(v));
    }
    if v.ld.now_state().la[2] is Some {
        let k = PacketKind::OneRtt;
        lemma_unfold_v_sent(v, k);
        let n = v.ld.now_state().la[2]->0;
        lemma_acked_named(v, k, n);
        let j = choose|j: int| 0 <= j < v.rx_log.len() && names(#[trigger] v.rx_log[j], k, n);
        assert(crate::rfc_conn::conn_tied(v));
        reveal(crate::rfc_tokens::rtt_heard);
        assert(v.live.complete);
        assert(v.v_live(PacketKind::OneRtt)) by { crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::OneRtt); }
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::Initial);
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::Handshake);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
// scope: Thus, a client MUST discard Initial keys when it first sends a Handshake packet and: the client's half; this is the server.
/// Of an open connection at most one space has a packet that could be due.
pub proof fn theorem_one_due_space_rfc9001_4_9(v: SpecConn, k1: PacketKind, k2: PacketKind)
    requires
        conn_inv(v),
        v.v_phase_spec() is Open,
        due_able(v, k1),
        due_able(v, k2),
    ensures
        k1 == k2,
{
    lemma_acked_later(v);
    assert(conn_ld_ok(v));
    reveal(conn_ld_ok);
}

} // verus!
