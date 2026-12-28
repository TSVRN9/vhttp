//! The connection IDs of a life's transport parameters (master.rs `tp_ok`, RFC 9000 §7.3): those of the datagram that began it, and after a
//! Retry the ID its token carries.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::handshake::*;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::tp_rest;
use quic::api_spec::p10a::*;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::accepted_ok;
use quictls::api_spec::qs_tp::*;
use quictls::api_spec::qs_view::*;

verus! {

/// The server's own parameters name no connection: each connection's IDs are its own.
pub open spec fn params_plain(cfg: SpecConfig) -> bool {
    cfg.params@.original_destination_connection_id is None
}

/// The server lets a client have `LOCAL_MAX_DATA` bytes under way (1 MiB).
pub open spec fn params_wide(cfg: SpecConfig) -> bool {
    cfg.params@.initial_max_data >= quic::ring::LOCAL_MAX_DATA
}

/// The transport parameters the server is shipped with (RFC 9000 §18.2), before a connection's IDs and reset token are filled in
/// (`tp_rest`): written out in numbers, so that another constant is another statement.
pub open spec fn shipped_tp() -> quic::tp::SpecTp {
    quic::tp::SpecTp {
        max_idle_timeout: 30000,
        max_udp_payload_size: 65527,
        initial_max_data: 0x10_0000,
        initial_max_stream_data_bidi_local: 0,
        initial_max_stream_data_bidi_remote: 0x1_0000,
        initial_max_stream_data_uni: 0x1_0000,
        initial_max_streams_bidi: 100,
        initial_max_streams_uni: 8,
        ack_delay_exponent: 3,
        max_ack_delay: 25,
        disable_active_migration: true,
        active_connection_id_limit: 2,
        original_destination_connection_id: None,
        stateless_reset_token: None,
        initial_source_connection_id: None,
        retry_source_connection_id: None,
    }
}

/// `tp_ok` but for the source ID, for a life of `tp` and `od` that `h[at]` began: the two IDs that are the client's, and that all but
/// the IDs and the reset token is the configuration's.
#[verifier::opaque]
pub open spec fn ids_told(h: Seq<Ev>, cfg: SpecConfig, tp: Seq<u8>, od: Seq<u8>, at: int) -> bool {
    rfc_transport_params(tp, false) matches Ok(t) && {
        &&& params_plain(cfg) ==> match token_in(h, cfg, at) {
            Token::Valid(o) => t.original_destination_connection_id == Some(o) && t.retry_source_connection_id == Some(od),
            _ => t.original_destination_connection_id == Some(od) && t.retry_source_connection_id is None,
        }
        &&& tp_rest(t, cfg.params@)
    }
}

pub proof fn lemma_ids_on(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, tp: Seq<u8>, od: Seq<u8>, at: int)
    requires
        ids_told(h, cfg, tp, od, at),
        h2[at] == h[at],
    ensures
        ids_told(h2, cfg, tp, od, at),
{
    reveal(ids_told);
}

#[verifier::spinoff_prover]
pub proof fn lemma_ids_born(old: SpecServer, h: Seq<Ev>, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, tp: quic::tp::TransportParams,
    q: SpecQuicServer, ev: Seq<quic::h3s_event::AppEvent>, at: int, od: Seq<u8>)
    requires
        accepted_ok(d, 0, now, rnd, tp, Some(q), ev),
        tp_for(tp, old.cfg.params, token_od(old, d, from, now)),
        h[at] == (Ev::Recv { now, from, bytes: d }),
        quictls::cids::initial_od(d) == Some(od),
    ensures
        ids_told(h, old.cfg, q.tls.tp, od, at),
{
    reveal(ids_told);
    lemma_tp_names(d, 0, now, rnd, tp, q, ev);
}

} // verus!
