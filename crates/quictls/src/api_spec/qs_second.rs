//! The second pass of `receive` over its datagram (D13): once TLS completed on it, its 1-RTT packet is opened under the keys TLS just gave. The state
//! there, `s2` of `receive_mid_kp`, is no view that a call returns; `mid_sound` is what the glue's invariant says of it.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::got_pkts;
use super::qs_kp::*;
use super::qs_link::rx_pkts;
use super::qs_opens::keys_given;
use super::qs_tls::ran_ok;
use super::qs_view::*;
use crate::api::qs_inv;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::p4d_pipe::rx_over;

verus! {

/// A connection's own invariants (`QuicServerApi::lemma_wf`), and with them what its log is of.
#[verifier::opaque]
pub open spec fn sound_here(v: SpecQuicServer) -> bool {
    &&& qs_inv(v) && conn_inv(v.v_conn_spec())
    &&& keys_given(v)
    &&& tp_told(v.v_conn_spec(), v.tls)
    &&& tls::rfc8446::rfc8446_server(v.tls.cfg, v.tls.tp, v.tls.wire)
    &&& v.v_conn_spec().v_phase_spec() is Open ==> v_tls_going(v)
    &&& ran_ok(v.log, v.tls)
    &&& rx_pkts(v.v_conn_spec()) == got_pkts(v.log)
}

/// So of the state between the two passes, unless the connection closed there or its keys are past the integrity limit, for which it closes after
/// the second pass (RFC 9001 §6.6).
#[verifier::opaque]
pub open spec fn mid_sound(v: SpecQuicServer) -> bool {
    v.v_conn_spec().v_phase_spec() is Open && !rx_over(v.kp, v.failed_lh) ==> sound_here(v)
}

} // verus!
