//! What `born_told` says of the datagram's step of an accepting call, apart from `born_rtt` for its resource limit.
use vstd::prelude::*;

use quic::aead::SpecKeyPair;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_view::*;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::tp::TransportParams;

verus! {

/// The datagram's step of it, and the state it left.
pub(crate) proof fn lemma_born_state_side(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer,
    ev: Seq<AppEvent>, k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        born_told(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        s1.h3s.conn == c,
        crate::api_spec::tls_broke::born_clean(s1),
        born_logged(s1, d),
        quic::api_spec::pipe_step::accept_datagram_step(d, path, now, r.conn, tp, k, Some(c)),
{
    hide(qs_ensures_tls_step);
    hide(qs_ensures_settle);
    hide(qs_kp_glue);
    hide(crate::api_spec::tls_broke::born_clean);
    hide(born_logged);
    hide(quic::api_spec::pipe_step::accept_datagram_step);
    reveal(born_told);
}

} // verus!
