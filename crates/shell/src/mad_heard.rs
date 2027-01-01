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

/// Once TLS has failed, the connection's max_ack_delay is the one TLS read, or the default where it read none that is lawful.
pub(crate) proof fn lemma_mad_heard(cs: Seq<SpecCertChain>, tp: Seq<u8>, q: SpecQuicServer)
    requires
        quictls::api_spec::qs_view::peer_told(q.h3s.conn, q.tls),
        ran_ok(q.log, q.tls),
        q.tls.cfg == cs && q.tls.tp == tp,
        tls_fold(cs, tp, q.log).2 is Some,
    ensures
        q.h3s.conn.v_peer_mad_spec() == their_mad(tls_fold(cs, tp, q.log).1),
{
    hide(quic::tp::rfc_transport_params);
    lemma_goes_by(q);
    crate::gone_tls::lemma_answers(cs, tp, q);
    let ev = quictls::api_spec::qs_tls::answers(q.log);
    crate::credit::lemma_params_same(ev);
    assert(q.tls.hs.phase is Failed && q.tls.wire.peer_tp == tls::rfc8446_run::params_in(ev)) by {
        reveal(ran_ok);
    }
    // no lawful value is near an overflow (RFC 9000 §18.2)
    match crate::master::peer_params(ev) {
        Some(b) => quic::tp::theorem_peer_tp_wf(b),
        None => {},
    }
    assert(quic::tp::spec_default_tp().max_ack_delay == 25);
    lemma_unfold_v_peer_mad_spec(q.h3s.conn);
    assert(goes_by(q, ev));
    match q.h3s.conn.hs.peer_tp {
        Some(p) => {
            assert(p@ == crate::master::their_tp(ev));
            assert(p@.max_ack_delay == p.max_ack_delay);
            assert(quic::tp::peer_tp_wf(p@));
            assert(quic::codes::MAX_ACK_DELAY_LIMIT == 16384) by {
                assert(1u64 << 14 == 16384) by (bit_vector);
            }
            assert(p.max_ack_delay < 16384);
            assert(q.h3s.conn.v_peer_mad_spec() == (p.max_ack_delay * 1000) as u64);
        },
        None => {
            assert(q.tls.wire.peer_tp == crate::master::peer_params(ev));
            assert(crate::master::their_tp(ev) == quic::tp::spec_default_tp());
            assert(q.h3s.conn.v_peer_mad_spec() == 25000);
        },
    }
    assert(tls_fold(cs, tp, q.log).1 == ev);
    assert(q.h3s.conn.v_peer_mad_spec() == their_mad(ev));
}

} // verus!
