//! A connection that has ended logs nothing more: no packet, no call of TLS, whatever comes in or waits (RFC 9000 §10.2).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api_spec::qs_ensures::qs_ensures_settle;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::rx_logged;
use crate::api_spec::qs_view::*;
use crate::api_spec::tls_broke::*;
use crate::why_known::*;
use quic::h3s_event::AppEvent;
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// `o` has ended, `n` too, and nothing was logged between.
pub open spec fn still(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    !(o.h3s.conn.v_phase_spec() is Open) ==> !(n.h3s.conn.v_phase_spec() is Open) && n.log == o.log
}

proof fn lemma_still_rx(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(o, n, d),
    ensures
        still(o, n),
{
    reveal(rx_logged);
}

proof fn lemma_still_tls(o: SpecQuicServer, n: SpecQuicServer)
    requires
        tls_told(o, n),
    ensures
        still(o, n),
{
    reveal(tls_told);
}

proof fn lemma_still_aside(o: SpecQuicServer, n: SpecQuicServer)
    requires
        aside_told(o, n),
    ensures
        still(o, n),
{
    reveal(aside_told);
}

#[verifier::spinoff_prover]
pub proof fn lemma_receive_still(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        still(old, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_still_rx(old, s1, d);
    lemma_still_tls(s1, s2);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_still_rx(s2, s2b, d);
        lemma_still_tls(s2b, s3);
    }
    lemma_aead_aside(s3, s3c, now);
    lemma_still_aside(s3, s3c);
    let s4 = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_settle_aside(s4, new, ev);
    lemma_still_aside(s4, new);
}

#[verifier::spinoff_prover]
pub proof fn lemma_pump_still(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        still(old, new),
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    lemma_still_tls(old, s2);
    if pump_refeeds(old, s2) {
        lemma_still_rx(s2, s2b, old.stash->Some_0.0);
        lemma_still_tls(s2b, s3);
        lemma_aead_aside(s3, s3c, now);
        lemma_still_aside(s3, s3c);
    }
    lemma_still_aside(s3c, new);
}

} // verus!
