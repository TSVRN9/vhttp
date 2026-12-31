//! `TLS` holds the client's transport parameters only past its ClientHello phases (`lemma_hello_order`, over the log of calls).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::inv::past_hello;
use super::hello::{lemma_hello_order, no_params};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_tls::{answers, ran_ok, tls_fold};
use crate::glue::TlsCall;
use tls::config::SpecCertChain;
use tls::flight::SpecTlsEvent;
#[cfg(verus_keep_ghost)]
use tls::rfc8446_run::{lemma_params_cat, params_in};
use tls::api_spec::SpecTls;

verus! {

/// Events with no parameters leave none in.
proof fn lemma_none_in(evs: Seq<SpecTlsEvent>)
    requires
        no_params(evs, 0),
    ensures
        params_in(evs) is None,
    decreases evs.len(),
{
    if evs.len() > 0 {
        assert(!(evs[evs.len() - 1] is PeerParams));
        assert(no_params(evs.drop_last(), 0)) by {
            assert forall|i: int| 0 <= i < evs.drop_last().len() implies !(#[trigger] evs.drop_last()[i] is PeerParams) by {
                assert(evs.drop_last()[i] == evs[i]);
            }
        }
        lemma_none_in(evs.drop_last());
    }
}

/// While no call was refused and `TLS` is in a ClientHello phase, its events gave no parameters.
proof fn lemma_fold_unheard(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>)
    requires
        tls_fold(cfg, tp, log).2 is None,
        !past_hello(tls_fold(cfg, tp, log).0.phase),
    ensures
        params_in(tls_fold(cfg, tp, log).1) is None,
    decreases log.len(),
{
    hide(tls::server::spec_on_crypto);
    if log.len() > 0 {
        let (s, evs, stop) = tls_fold(cfg, tp, log.drop_last());
        match log.last() {
            TlsCall::Fed { level, data, rand, .. } if stop is None => {
                lemma_hello_order(cfg, tp, s, level, data, rand);
                let (s2, r) = tls::server::spec_on_crypto(cfg, tp, s, level, data, rand);
                let e = r->Ok_0;
                assert(r is Ok);
                lemma_fold_unheard(cfg, tp, log.drop_last());
                lemma_none_in(e);
                lemma_params_cat(evs, e);
            },
            _ => {
                lemma_fold_unheard(cfg, tp, log.drop_last());
            },
        }
    }
}

/// ... of `TLS` where its calls brought it.
pub proof fn lemma_unheard_params(log: Seq<TlsCall>, t: SpecTls)
    requires
        ran_ok(log, t),
        !(t.hs.phase is Failed),
        !past_hello(t.hs.phase),
    ensures
        t.wire.peer_tp is None,
{
    reveal(ran_ok);
    lemma_fold_unheard(t.cfg, t.tp, log);
}

} // verus!
