//! Which packet number spaces an open connection gave up, by its log alone (RFC 9001 §4.9): the Handshake space once TLS's handshake was
//! complete, the Initial space then or once a Handshake packet was processed. So the layers above, which know the log and loss
//! recovery's history but not the keys, know which packets can still be acknowledged (RFC 9002 §6.4).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_link::*;
#[cfg(verus_keep_ghost)]
use super::qs_ran::{ack_tp_in, tp_logged};
use super::qs_view::*;
use crate::glue::*;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::tp::{rfc_transport_params, SpecTp};
use tls::flight::Level;
use tls::server::*;

verus! {

/// The log took a Handshake packet.
pub open spec fn hs_got(log: Seq<TlsCall>) -> bool {
    exists|pn: u64| #[trigger] was_got(log, PacketKind::Handshake, pn)
}

/// Loss recovery's history gave up the Initial space and the Handshake space when the log says so, TLS's handshake being in the phase `p`;
/// an alert closed no connection that is open (RFC 9001 §4.8); and no Initial packet was processed after a Handshake one.
pub open spec fn gone_by(r: LdRun, log: Seq<TlsCall>, p: SpecPhase) -> bool {
    let s = r.now_state();
    let done = p is Complete;
    &&& !(p is Failed)
    &&& quic::api_spec::ld_run::ld_ok(r)
    &&& given_up(s, PacketKind::Initial) <==> done || hs_got(log)
    &&& given_up(s, PacketKind::Handshake) <==> done
    &&& initials_early(got_pkts(log))
}

/// `gone_by` of an open connection, by its own log and its own TLS.
#[verifier::opaque]
pub open spec fn gone_told(q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Open ==> gone_by(q.h3s.conn.ld, q.log, q.tls.hs.phase)
}

/// The invariants say it.
#[verifier::spinoff_prover]
pub proof fn lemma_gone(q: SpecQuicServer)
    requires
        conn_inv(q.h3s.conn),
        taken_same(q.h3s.conn, q.log),
        qs_complete_ok(q),
        q.h3s.conn.v_phase_spec() is Open ==> !(q.tls.hs.phase is Failed),
    ensures
        gone_told(q),
{
    reveal(gone_told);
    let c = q.h3s.conn;
    if c.v_phase_spec() is Open {
        assert(initials_early(got_pkts(q.log))) by {
            reveal(taken_same);
        }
        lemma_unfold_v_phase_spec(c);
        lemma_unfold_v_live(c, PacketKind::Initial);
        lemma_unfold_v_live(c, PacketKind::Handshake);
        lemma_unfold_v_live(c, PacketKind::OneRtt);
        lemma_unfold_v_recv(c, PacketKind::Handshake);
        assert(c.live.live_i == (c.ld.now_state().v.space_gen[0] == 0) && c.live.live_h == (c.ld.now_state().v.space_gen[1] == 0)) by {
            reveal(quic::conn::conn_ld_ok);
        }
        assert(c.ld.now_state().v.space_gen.len() == 3 && quic::api_spec::ld_run::ld_ok(c.ld)) by {
            reveal(quic::conn::conn_ld_ok);
            quic::api_spec::ld_last::lemma_sized(c.ld, c.ld.steps.len() as int);
        }
        let s = c.v_recv(PacketKind::Handshake).received_pns();
        assert(hs_got(q.log) == (s != Set::<u64>::empty())) by {
            reveal(taken_same);
            if s != Set::<u64>::empty() {
                assert(!(s =~= Set::<u64>::empty()));
                let pn = choose|pn: u64| #[trigger] s.contains(pn);
                assert(was_got(q.log, PacketKind::Handshake, pn));
            }
            if hs_got(q.log) {
                let pn = choose|pn: u64| #[trigger] was_got(q.log, PacketKind::Handshake, pn);
                assert(s.contains(pn));
            }
        }
    }
}

/// What the loss detection timer reads of an open connection, by its log and its TLS (RFC 9002 §6.2.1): the spaces still in use, the 1-RTT
/// space once the handshake is complete, and the client's max_ack_delay; beside it, the transport parameters it goes by of its own.
#[verifier::opaque]
pub open spec fn timer_told(q: SpecQuicServer) -> bool {
    let c = q.h3s.conn;
    c.v_phase_spec() is Open ==> {
        &&& c.v_live(PacketKind::Initial) == !given_up(c.ld.now_state(), PacketKind::Initial)
        &&& c.v_live(PacketKind::Handshake) == !given_up(c.ld.now_state(), PacketKind::Handshake)
        &&& c.v_live(PacketKind::OneRtt) == (q.tls.hs.phase is Complete)
        &&& c.v_peer_mad_spec() == ack_tp_in(q.log).mad
        // RFC 9000 §18.2: an ACK delay it names is in the units of the ack_delay_exponent TLS sent for it
        &&& rfc_transport_params(q.tls.tp, false) == Ok::<SpecTp, u64>(c.hs.local_tp@)
        // The client's limits are of the parameters TLS has from it (RFC 9000 §7.4).
        &&& c.hs.peer_tp matches Some(p) ==> q.tls.wire.peer_tp matches Some(b) && rfc_transport_params(b, true) == Ok::<SpecTp, u64>(p@)
        // Its recovery is where its history brings it: the PTO is the one the acts give (RFC 9002 §6.2.1).
        &&& c.rs == Some(c.ld.now_state().v)
    }
}

/// An open connection uses a space before 1-RTT until recovery has given it up.
pub proof fn lemma_live_told(q: SpecQuicServer)
    requires
        conn_inv(q.h3s.conn),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        q.h3s.conn.v_live(PacketKind::Initial) == !given_up(q.h3s.conn.ld.now_state(), PacketKind::Initial),
        q.h3s.conn.v_live(PacketKind::Handshake) == !given_up(q.h3s.conn.ld.now_state(), PacketKind::Handshake),
{
    let c = q.h3s.conn;
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_live(c, PacketKind::Initial);
    lemma_unfold_v_live(c, PacketKind::Handshake);
    assert(c.live.live_i == (c.ld.now_state().v.space_gen[0] == 0) && c.live.live_h == (c.ld.now_state().v.space_gen[1] == 0)) by {
        reveal(quic::conn::conn_ld_ok);
    }
}

/// The invariants say it.
#[verifier::spinoff_prover]
pub proof fn lemma_timer_told(q: SpecQuicServer)
    requires
        q.h3s.conn.v_phase_spec() is Open ==> conn_inv(q.h3s.conn),
        qs_complete_ok(q),
        tp_logged(q.h3s.conn, q.log),
        tp_told(q.h3s.conn, q.tls),
    ensures
        timer_told(q),
{
    reveal(timer_told);
    let c = q.h3s.conn;
    if c.v_phase_spec() is Open {
        lemma_unfold_v_phase_spec(c);
        lemma_unfold_v_live(c, PacketKind::Initial);
        lemma_unfold_v_live(c, PacketKind::Handshake);
        lemma_unfold_v_peer_ack_tp_spec(c);
        assert(c.live.live_i == (c.ld.now_state().v.space_gen[0] == 0) && c.live.live_h == (c.ld.now_state().v.space_gen[1] == 0)
            && c.rs == Some(c.ld.now_state().v)) by {
            reveal(quic::conn::conn_ld_ok);
        }
    }
}

} // verus!
