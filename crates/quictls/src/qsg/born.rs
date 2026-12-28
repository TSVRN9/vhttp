//! An accepted connection, open or closed by its first datagram: its loss recovery has sent nothing, so its round trip is the initial one
//! (RFC 9002 §6.2.2), and the closing period that its first datagram began (RFC 9000 §10.2) is made of that.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::recs::lemma_recs_accept;
use crate::api_spec::qs_step::accepted_ok;
use crate::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quic::api_spec::evict::path_slot;
use quic::api_spec::ld_born::lemma_unsent_rtt;
use quic::api_spec::ld_rtt::rtt_like;
use quic::api_spec::ld_run::*;
use quic::api_spec::rec_at::lemma_at_accept;
use quic::api::recovery::rec_init;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::tp::TransportParams;

verus! {

pub proof fn lemma_born_rtt(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        ld_ok(q.h3s.conn.ld),
        q.h3s.conn.ld.first == path_slot(path),
        sents(q.h3s.conn.ld.steps).len() == 0,
        rtt_like(rec_init(path_slot(path)), q.h3s.conn.ld.now_state().v, path_slot(path)),
{
    let c0 = lemma_recs_accept(d, path, now, r, tp, q, ev);
    lemma_at_accept(c0, path, now);
    let (o, n) = (c0.ld, q.h3s.conn.ld);
    assert(ld_ok(o)) by {
        reveal(ld_ok);
    }
    assert(ld_ok(n) && n.first == o.first && sents(n.steps) == sents(o.steps)) by {
        reveal(quic::api_spec::conn_on::conn_on);
        lemma_quiet_sents(o, n);
        reveal(ld_quiet);
        reveal(LdRun::grew);
    }
    lemma_unsent_rtt(n, path_slot(path));
}

} // verus!
