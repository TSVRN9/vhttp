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

} // verus!
