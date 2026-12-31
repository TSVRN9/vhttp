//! The call that ended an open connection: the client's parameters are as they were, and the timer goes by them, so the closing or draining
//! period that began there (RFC 9000 §10.2) can be read off the log (`shell::gone_lead`).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use super::heard_one::{lemma_kept_receive, tp_kept};
use super::unheard::lemma_call_led;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use crate::shut::call_at;
use quic::conn::conn_ld_ok;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;

verus! {

/// TLS was not called, so the client's transport parameters are as they were.
pub proof fn lemma_lead_kept(old: SpecQuicServer, d: Seq<u8>, path: PathId, t: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, t, r, new, ev),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
        crate::api_spec::tls_broke::unfed(old.log, new.log),
    ensures
        new.h3s.conn.hs.peer_tp == old.h3s.conn.hs.peer_tp,
        conn_ld_ok(old.h3s.conn) && conn_ld_ok(new.h3s.conn),
        crate::api_spec::qs_gone::timer_told(old),
{
    assert(call_at(old, new, t));
    lemma_call_led(old, new, t);
    lemma_kept_receive(old, d, path, t, r, new, ev);
    reveal(tp_kept);
}

} // verus!
