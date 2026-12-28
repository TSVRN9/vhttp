//! Clause C2 over the lives: TLS's run is RFC 8446's server on what a life read. quictls ensures that a connection's TLS is where the
//! calls of its log bring it (`ran_ok`); a life has the same calls (`told_by`), so `master::tls` of its acts is that state, with the
//! answers it gave.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::heard::*;
use crate::heard_fold::*;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, fold_ok, ran_ok, tls_fold};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use tls::config::SpecCertChain;
use tls::server::SpecPhase;

verus! {

/// The TLS of connection `q` is where the acts of `l` bring RFC 8446's server, it gave the answers that gives, and it has failed if
/// and only if a call was refused.
#[verifier::opaque]
pub open spec fn tls_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer) -> bool {
    let (hs, evs, stop) = tls(h, cfg, l, l.acts);
    &&& hs == q.tls.hs
    &&& evs == answers(q.log)
    &&& stop is Some <==> q.tls.hs.phase is Failed
}

/// The run of TLS over a life's acts is the one over the log it was told.
pub proof fn lemma_tls_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>)
    requires
        told_by(h, cfg.chains, l, log),
    ensures
        tls(h, cfg, l, l.acts) == tls_fold(cfg.chains, l.tp, log),
{
    reveal(told_by);
    lemma_tls_raw(h, cfg, l, l.acts);
    lemma_fold_same(cfg.chains, l.tp, raw(h, l.acts), log);
}

/// A life told of all a connection's log has its TLS.
pub proof fn lemma_tls_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        told_by(h, cfg.chains, l, q.log),
        q.tls.cfg == cfg.chains,
        q.tls.tp == l.tp,
        ran_ok(q.log, q.tls),
    ensures
        tls_at(h, cfg, l, q),
{
    reveal(tls_at);
    reveal(ran_ok);
    lemma_tls_told(h, cfg, l, q.log);
}

/// And so has another told of the same log, in a longer history.
pub proof fn lemma_tls_at_on(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, q: SpecQuicServer)
    requires
        tls_at(h, cfg, l, q),
        told_by(h, cfg.chains, l, q.log),
        told_by(h2, cfg.chains, m, q.log),
        m.tp == l.tp,
    ensures
        tls_at(h2, cfg, m, q),
{
    reveal(tls_at);
    lemma_tls_told(h, cfg, l, q.log);
    lemma_tls_told(h2, cfg, m, q.log);
}

} // verus!
