//! What a call of TLS is on: bytes, at a level TLS has not left (RFC 9001 §4.1.3): Initial until TLS gave Handshake secrets,
//! Handshake until the handshake completed.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_tls::*;
use crate::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use tls::api_spec::tls_left_ok;
use tls::api_spec::SpecTls;
use tls::config::SpecCertChain;
#[cfg(verus_keep_ghost)]
use tls::handshake::rfc_next_message;
use tls::flight::{Level, SpecTlsEvent};
use tls::server::*;

verus! {

/// TLS's run over `log` has left level `l`.
#[verifier::opaque]
pub open spec fn level_left(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, l: Level) -> bool {
    let r = tls_fold(cfg, tp, log);
    match l {
        Level::Initial => exists|i: int| 0 <= i < r.1.len() && spec_secrets_level(#[trigger] r.1[i], Level::Handshake),
        Level::Handshake => r.0.phase is Complete,
        Level::OneRtt => false,
    }
}

/// Before the server's flight TLS gives no secrets.
#[verifier::spinoff_prover]
proof fn lemma_no_secrets(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>)
    ensures
        spec_rank(tls_fold(cfg, tp, log).0.phase) >= 2 ==> forall|i: int|
            0 <= i < tls_fold(cfg, tp, log).1.len() ==> !(#[trigger] tls_fold(cfg, tp, log).1[i] is Secrets),
    decreases log.len(),
{
    hide(spec_on_crypto);
    if log.len() > 0 {
        let a = log.drop_last();
        lemma_no_secrets(cfg, tp, a);
        let (s, evs, stop) = tls_fold(cfg, tp, a);
        if let TlsCall::Fed { level, data, rand, .. } = log.last() {
            if stop is None {
                theorem_event_discipline(cfg, tp, s, level, data, rand);
                theorem_secrets_once(cfg, tp, s, level, data, rand);
            }
        }
    }
}

/// TLS's state, from its record: it is still at `l`.
pub proof fn lemma_level_on(log: Seq<TlsCall>, t: SpecTls, l: Level)
    requires
        ran_ok(log, t),
        tls_left_ok(t),
        !(t.wire.out is Alert),
        l is Initial ==> t.wire.hs is None,
        l is Handshake ==> !(t.hs.phase is Complete),
    ensures
        !level_left(t.cfg, t.tp, log, l),
{
    reveal(level_left);
    assert(fold_ok(log, t)) by { reveal(ran_ok) }
    lemma_no_secrets(t.cfg, t.tp, log);
}

/// Nor does the drain of the ClientHello's reader end past the server's flight.
#[verifier::spinoff_prover]
proof fn lemma_drain_hello(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, rand: Seq<u8>, acc: Seq<SpecTlsEvent>)
    requires
        !(s.phase is Complete),
    ensures
        !(spec_drain(cfg, tp, s, Level::Initial, rand, acc).0.phase is Complete),
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    if let Some((l, ty)) = spec_expected(s.phase) {
        if l is Initial {
            let buf = spec_reader(s, Level::Initial);
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, Level::Initial, buf.skip(n as int));
                let m = buf.take(n as int);
                lemma_step_events(cfg, tp, s1, m, rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, rand) {
                    lemma_drain_hello(cfg, tp, s2, rand, acc + evs);
                }
            }
        }
    }
}

/// Bytes at Initial do not complete the handshake.
#[verifier::spinoff_prover]
pub proof fn lemma_initial_goes_on(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, data: Seq<u8>, rand: Seq<u8>)
    requires
        !(s.phase is Complete),
    ensures
        !(spec_on_crypto(cfg, tp, s, Level::Initial, data, rand).0.phase is Complete),
{
    hide(spec_drain);
    if !(s.phase is Failed) {
        lemma_drain_hello(cfg, tp, spec_with_reader(s, Level::Initial, spec_reader(s, Level::Initial) + data), rand, seq![]);
    }
}

} // verus!
