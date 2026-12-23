//! The connection IDs of a life's transport parameters (master.rs `tp_ok`, RFC 9000 §7.3): those of the datagram that began it, and after a
//! Retry the ID its token carries.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::handshake::*;
use crate::master::*;
use crate::theorem::*;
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

/// `tp_ok`'s clause on the two IDs that are the client's, for a life of `tp` and `od` that `h[at]` began (no `tp`: an
/// `unheard` life).
#[verifier::opaque]
pub open spec fn ids_told(h: Seq<Ev>, cfg: SpecConfig, tp: Seq<u8>, od: Seq<u8>, at: int) -> bool {
    params_plain(cfg) && tp.len() > 0 ==> (rfc_transport_params(tp, false) matches Ok(t) && match token_in(h, cfg, at) {
        Token::Valid(o) => t.original_destination_connection_id == Some(o) && t.retry_source_connection_id == Some(od),
        _ => t.original_destination_connection_id == Some(od) && t.retry_source_connection_id is None,
    })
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

pub proof fn lemma_ids_unheard(h: Seq<Ev>, cfg: SpecConfig, od: Seq<u8>, at: int)
    ensures
        ids_told(h, cfg, Seq::empty(), od, at),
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
