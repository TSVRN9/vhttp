//! The connection IDs in the transport parameters a connection sends (RFC 9000 §7.3): those `accept` gave it.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_kp::*;
use super::qs_step::*;
use super::qs_view::*;
#[cfg(verus_keep_ghost)]
use crate::cids::{initial_od, lemma_accept_state, tp_token};
#[cfg(verus_keep_ghost)]
use crate::drawn::draws_of;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::tp_rest;
use quic::aead::SpecKeyPair;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_datagram_step;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::handshake::{tp_odcid, tp_retry_scid};
use quic::datagram::PathId;
use quic::tp::{SpecTp, TransportParams};
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[cfg(verus_keep_ghost)]
use crate::cids::{lemma_accept_by, lemma_accept_moved, lemma_accept_passed};

verus! {

/// RFC 9000 §18 reads in the parameters `sent` the IDs of a connection that `accept` made for a datagram to `od`, given `tp`: the ID the
/// client chose first, and after a Retry the one the Retry gave it.
pub open spec fn tp_names(sent: Seq<u8>, tp: TransportParams, od: Seq<u8>) -> bool {
    rfc_transport_params(sent, false) matches Ok(t) && t.original_destination_connection_id == Some(tp_odcid(tp@, od))
        && t.retry_source_connection_id == tp_retry_scid(tp@, od) && tp_rest(t, tp@)
}

/// They name `id` as the connection's own.
pub open spec fn tp_source(sent: Seq<u8>, id: Seq<u8>) -> bool {
    rfc_transport_params(sent, false) matches Ok(t) && t.initial_source_connection_id == Some(id)
}

/// The accepted connection's own parameters, before its first datagram and after it.
proof fn lemma_accept_ids(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn)
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
        initial_od(d) is Some,
    ensures
        c.hs.local_tp@.original_destination_connection_id == Some(tp_odcid(tp@, initial_od(d)->Some_0)),
        c.hs.local_tp@.retry_source_connection_id == tp_retry_scid(tp@, initial_od(d)->Some_0),
        tp_rest(c.hs.local_tp@, tp@),
        c.cids.issued_g.len() > 0,
        c.hs.local_tp@.initial_source_connection_id == Some(c.cids.issued_g[0]),
{
    let x = lemma_accept_by(d, path, now, rand, tp, k, c);
    lemma_accept_moved(d, path, now, rand, tp, k, c, x);
    lemma_accept_passed(d, path, now, rand, tp, k, c, x);
    reveal(accept_datagram_step);
    let c0 = x.c0;
    assert(c.hs.local_tp == c0.hs.local_tp);
}

proof fn lemma_mid_ids(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        accept_datagram_step(d, path, now, r.conn, tp, k, Some(c)),
        initial_od(d) is Some,
        rfc_transport_params(quic::tp::spec_server_tp_bytes(c.hs.local_tp@), false) == Ok::<SpecTp, u64>(c.hs.local_tp@),
{
    reveal(accept_mid_kp);
    reveal(accept_keys_ok);
}

pub proof fn lemma_tp_names(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        initial_od(d) matches Some(od) && tp_names(q.tls.tp, tp, od),
        draws_of(q).len() > 0 && tp_source(q.tls.tp, draws_of(q)[0]),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer| #[trigger]
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_accept_tls(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_mid_ids(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_accept_ids(d, path, now, r.conn, tp, k, c);
    let (k2, c2) = crate::cids::lemma_accept_glue(d, path, now, r, tp, q, ev);
    lemma_accept_ids(d, path, now, r.conn, tp, k2, c2);
}

/// The accepted connection's own parameters name the first ID of its draw as ours.
proof fn lemma_accept_first(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn)
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
    ensures
        c.hs.local_tp@.initial_source_connection_id == Some(rand.subrange(0, 8)),
{
    let x = lemma_accept_by(d, path, now, rand, tp, k, c);
    lemma_accept_moved(d, path, now, rand, tp, k, c, x);
    reveal(accept_datagram_step);
    let c0 = x.c0;
    assert(c.hs.local_tp == c0.hs.local_tp);
}

/// The connection ID that the parameters sent name as ours (RFC 9000 §7.3) is the first the connection issued, and the reset token beside it is that ID's.
pub proof fn lemma_tp_first(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        draws_of(q).len() > 0,
        rfc_transport_params(q.tls.tp, false) matches Ok(t) && t.initial_source_connection_id == Some(draws_of(q)[0]) && tp_token(
            t,
            r.conn.subrange(8, 24),
        ),
{
    lemma_accept_state(d, path, now, r, tp, q, ev);
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer| #[trigger]
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_accept_tls(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_mid_ids(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_accept_first(d, path, now, r.conn, tp, k, c);
}

} // verus!
