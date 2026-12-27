//! A transmit's steps of loss recovery are a poll's (`ld_run::ld_polled`), also of the one that ended the connection, unless it sent a close.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::rans::*;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::{is_tls, no_rx};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::log_ext;
#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_ran::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[allow(unused_imports)]
use crate::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;
#[allow(unused_imports)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::conn::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use quic::datagram::{PathId, SpecOutDatagram};
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use quic::h3_server_api::SendError;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::route::CidUpdate;
#[allow(unused_imports)]
use quic::tp::TransportParams;

verus! {

/// One `transmit` that sent a datagram other than a close, or that left the connection open.
#[verifier::spinoff_prover]
pub proof fn lemma_polls_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        new.h3s.conn.v_phase_spec() is Open || (p is Some && !quic::conn::only_close(super::recs::last_dgram(new)))
            ==> quic::api_spec::ld_run::ld_polled(old.h3s.conn.ld, new.h3s.conn.ld, old.h3s.conn.v_peer_mad_spec(), p is None),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    super::recs::lemma_polled_last(m.h3s.conn, new.h3s.conn, now, dg);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec(m.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec(old.h3s.conn);
}

/// RFC 9000 §13.3: ... and such a `transmit` sent no stream data again whose acknowledgment the streams were told.
#[verifier::spinoff_prover]
pub proof fn lemma_anew_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
        old.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::rec_at::rec_at(old.h3s.conn, now),
    ensures
        new.h3s.conn.v_phase_spec() is Open || (p is Some && !quic::conn::only_close(super::recs::last_dgram(new)))
            ==> quic::api_spec::ld_reported::sends_anew(new.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int),
{
    let (m, dg) = lemma_polled_from(old, now, new, p, out);
    let c = new.h3s.conn;
    super::recs::lemma_polled_last(m, c, now, dg);
    if m.v_phase_spec() is Open && (dg is Some || c.v_phase_spec() is Open) {
        lemma_anew_polled(m, c, now, dg);
    }
}

/// The connection as the poll finds it.
#[verifier::spinoff_prover]
proof fn lemma_polled_from(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>) -> (r: (SpecConn, Option<SpecOutDatagram>))
    requires
        transmit_step(old, now, new, p, out),
        old.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::rec_at::rec_at(old.h3s.conn, now),
    ensures
        conn_step_poll_transmit(r.0, new.h3s.conn, now, r.1),
        r.0.ld == old.h3s.conn.ld,
        r.0.v_phase_spec() is Open ==> quic::api_spec::rec_at::rec_at(r.0, now),
        p is Some <==> r.1 is Some,
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    lemma_unfold_v_phase_spec(m.h3s.conn);
    lemma_unfold_v_phase_spec(old.h3s.conn);
    (m.h3s.conn, dg)
}

#[verifier::spinoff_prover]
proof fn lemma_anew_polled(m: SpecConn, c: SpecConn, now: u64, dg: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(m, c, now, dg),
        m.v_phase_spec() is Open,
        dg is Some || c.v_phase_spec() is Open,
        quic::api_spec::rec_at::rec_at(m, now),
    ensures
        quic::api_spec::ld_reported::sends_anew(c.ld, m.ld.steps.len() as int),
{
    quic::api_spec::rec_at::lemma_at_poll(m, c, now, dg);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_send_ends(c, m, dg is Some);
    assert(c.v_phase_spec() is Open);
    assert(quic::api_spec::ld_run::ld_polled(m.ld, c.ld, m.v_peer_mad_spec(), dg is None));
    if let Some(d) = dg {
        assert(forall|t: int| m.ld.steps.len() <= t < c.ld.steps.len() ==> !((#[trigger] c.ld.steps[t]).act is Discard)) by {
            reveal(quic::api_spec::ld_run::ld_polled);
        }
        quic::api_spec::ld_reported::lemma_sends_anew(m.ld, c.ld, d, quic::api_spec::evict::path_slot(d.path), now);
    } else {
        quic::api_spec::ld_reported::lemma_none_anew(m.ld, c.ld);
    }
}

} // verus!
