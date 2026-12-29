//! The packets of a datagram kept until the handshake completed (RFC 9001 §5.7): a pump logs no others. They are 1-RTT packets,
//! and TLS's run over the log the pump began with had not completed, nor had it at any entry before (`lemma_done_stays`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_heard::*;
use super::qs_held::*;
use super::qs_tls::*;
use crate::glue::TlsCall;
use quic::payload::PacketKind;
use tls::config::SpecCertChain;
use tls::server::*;

verus! {

/// Entry `e` is of a 1-RTT packet, if of any.
pub open spec fn app_only(e: TlsCall) -> bool {
    match e {
        TlsCall::Got { p, .. } | TlsCall::Bad { p, .. } => p.kind is OneRtt,
        _ => true,
    }
}

/// The packets logged from `a` to `b` are 1-RTT packets.
#[verifier::opaque]
pub open spec fn only_app(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|i: int| a.len() <= i < b.len() ==> app_only(#[trigger] b[i])
}

/// Of the entries from `a` to `b`, a packet taken after a call of TLS is a 1-RTT packet: `receive` hands TLS bytes once the datagram's
/// packets are through, and takes none after but the 1-RTT packet it kept (RFC 9001 §5.7).
#[verifier::opaque]
pub open spec fn fed_then_app(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|i: int, k: int| a.len() <= i < k < b.len() && (#[trigger] b[i]) is Fed && (#[trigger] b[k]) is Got ==> app_only(b[k])
}

/// The handshake is under way: TLS's run over `log` neither completed nor stopped.
pub open spec fn undone(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>) -> bool {
    !done_at(cfg, tp, log) && tls_fold(cfg, tp, log).2 is None
}

/// The packets logged from `a` to `b` are 1-RTT packets, and there are none unless the handshake was under way at `a`.
#[verifier::opaque]
pub open spec fn late(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|i: int| a.len() <= i < b.len() && ((#[trigger] b[i]) is Got || b[i] is Bad) ==> app_only(b[i]) && undone(cfg, tp, a)
}

pub proof fn lemma_app_refl(a: Seq<TlsCall>)
    ensures
        only_app(a, a),
{
    reveal(only_app);
}

pub proof fn lemma_app_trans(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>)
    requires
        only_app(a, b),
        only_app(b, c),
        log_ext(a, b),
        log_ext(b, c),
    ensures
        only_app(a, c),
{
    reveal(only_app);
    reveal(log_ext);
    assert forall|i: int| a.len() <= i < c.len() implies app_only(#[trigger] c[i]) by {
        if i < b.len() {
            assert(c[i] == b[i]);
        }
    }
}

/// `b` to `c` calls TLS alone, so its packets are `a` to `b`'s.
pub proof fn lemma_app_tls(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>, rt: Seq<u8>)
    requires
        only_app(a, b),
        log_by(b, c, None, rt),
    ensures
        only_app(a, c),
{
    reveal(only_app);
    reveal(log_by);
    reveal(log_ext);
    assert forall|i: int| a.len() <= i < c.len() implies app_only(#[trigger] c[i]) by {
        if i < b.len() {
            assert(c[i] == b[i]);
        } else {
            assert(heard(c[i], b.len(), None, rt));
        }
    }
}

/// `a` to `b` calls TLS alone, then `b` to `c` logs 1-RTT packets alone: none if `b == c`, else the handshake was under way at `a`.
pub proof fn lemma_late(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>, rt: Seq<u8>)
    requires
        log_by(a, b, None, rt),
        log_ext(b, c),
        only_app(b, c),
        b == c || undone(cfg, tp, a),
    ensures
        late(cfg, tp, a, c),
{
    reveal(late);
    reveal(only_app);
    reveal(log_by);
    reveal(log_ext);
    assert forall|i: int| a.len() <= i < c.len() && ((#[trigger] c[i]) is Got || c[i] is Bad) implies app_only(c[i]) && undone(cfg, tp, a) by {
        if i < b.len() {
            assert(c[i] == b[i]);
            assert(heard(b[i], a.len(), None, rt));
        }
    }
}

/// Once complete, TLS's run stays so unless it stops: a server's handshake completes once.
pub proof fn lemma_done_stays(cfg: Seq<SpecCertChain>, tp: Seq<u8>, x: Seq<TlsCall>, n: int)
    requires
        0 <= n <= x.len(),
        done_at(cfg, tp, x.take(n)),
        tls_fold(cfg, tp, x).2 is None,
    ensures
        done_at(cfg, tp, x),
    decreases x.len(),
{
    hide(spec_on_crypto);
    if n == x.len() {
        assert(x.take(n) =~= x);
    } else {
        let a = x.drop_last();
        assert(x.take(n) =~= a.take(n));
        lemma_done_stays(cfg, tp, a, n);
        let s = tls_fold(cfg, tp, a).0;
        if let TlsCall::Fed { level, data, rand, .. } = x.last() {
            theorem_event_discipline(cfg, tp, s, level, data, rand);
            lemma_ok_not_failed(cfg, tp, s, level, data, rand);
        }
    }
}

} // verus!
