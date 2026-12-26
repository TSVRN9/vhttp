//! The client's reset tokens that the shell's route table holds for a connection are ones it takes (RFC 9000 §10.3.1): `quic::rfc_resets::tokens_held`
//! after each poll of its updates, kept by the calls between that and the next datagram.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use crate::cids::{lemma_issues_retire, lemma_issues_respond, lemma_issues_transmit};
use quic::api::conn::conn_inv;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
use quic::api_spec::h3s_compose::*;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::rfc_resets::{lemma_held_on, tokens_held};

verus! {

/// `transmit`: one datagram, or none.
#[verifier::spinoff_prover]
pub proof fn lemma_held_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        tokens_held(old.v_conn_spec()),
        transmit_step(old, now, new, p, o),
        conn_inv(new.v_conn_spec()),
    ensures
        tokens_held(new.v_conn_spec()),
{
    lemma_transmit_rx(old, now, new, p, o);
    lemma_issues_transmit(old, now, new, p, o);
    lemma_unfold_v_out_log(old.h3s.conn);
    lemma_unfold_v_out_log(new.h3s.conn);
    lemma_held_on(old.h3s.conn, new.h3s.conn);
}

/// It receives nothing.
#[verifier::spinoff_prover]
proof fn lemma_transmit_rx(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    reveal(h3s_step_transmit);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    assert(i.h3s == old.h3s);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
}

/// The shell's answer to a request.
#[verifier::spinoff_prover]
pub proof fn lemma_held_respond(old: SpecQuicServer, id: u64, resp: h3::message::SpecResponse, fin: bool, new: SpecQuicServer, e: Seq<AppEvent>, x: Result<
    (),
    quic::h3_server_api::SendError,
>)
    requires
        tokens_held(old.v_conn_spec()),
        respond_step(old, id, resp, fin, new, e, x),
        conn_inv(new.v_conn_spec()),
    ensures
        tokens_held(new.v_conn_spec()),
{
    lemma_issues_respond(old, id, resp, fin, new, e, x);
    crate::pkts_run::lemma_other_pkts(old, new);
    lemma_unfold_v_out_log(old.h3s.conn);
    lemma_unfold_v_out_log(new.h3s.conn);
    lemma_held_on(old.h3s.conn, new.h3s.conn);
}

} // verus!
