//! The closing period of a connection whose TLS failed goes by the client's max_ack_delay as TLS read it (RFC 9000 §10.2), also when the
//! parameters and the failure came in one call: quictls keeps them on the connection (`qs_view::failed_heard`).

use vstd::prelude::*;

use crate::gone_tls::{goes_by, lemma_goes_by};
use crate::master::*;
use quic::api_spec::conn_vocab::unfold::*;
use quictls::api_spec::qs_tls::{ran_ok, tls_fold};
use quictls::api_spec::qs_view::SpecQuicServer;
use tls::config::SpecCertChain;

verus! {

/// Once TLS has failed, the connection's max_ack_delay is no less than the one TLS read, or the default where it read none that is lawful.
pub(crate) proof fn lemma_mad_heard(cs: Seq<SpecCertChain>, tp: Seq<u8>, q: SpecQuicServer)
    requires
        quictls::api_spec::qs_view::peer_told(q.h3s.conn, q.tls),
        ran_ok(q.log, q.tls),
        q.tls.cfg == cs && q.tls.tp == tp,
        tls_fold(cs, tp, q.log).2 is Some,
    ensures
        q.h3s.conn.v_peer_mad_spec() >= their_mad(tls_fold(cs, tp, q.log).1),
{
    hide(quic::tp::rfc_transport_params);
    lemma_goes_by(q);
    crate::gone_tls::lemma_answers(cs, tp, q);
    let ev = quictls::api_spec::qs_tls::answers(q.log);
    crate::credit::lemma_params_same(ev);
    assert(q.tls.hs.phase is Failed && q.tls.wire.peer_tp == tls::rfc8446_run::params_in(ev)) by {
        reveal(ran_ok);
    }
    lemma_unfold_v_peer_mad_spec(q.h3s.conn);
}

} // verus!
