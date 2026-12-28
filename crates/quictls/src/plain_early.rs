//! Until the handshake is complete the client's packets give no stream up (RFC 9000 §12.4, RFC 9001 §5.7): a RESET_STREAM and a
//! STOP_SENDING come in 1-RTT packets only, and none is taken before. So a connection whose HTTP/3 has not started has neither in its log.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_late::lemma_done_stays;
use crate::api_spec::qs_taken::got_frames;
use crate::api_spec::qs_tls::*;
use crate::glue::TlsCall;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::permitted::*;
use tls::api_spec::SpecTls;
use tls::config::SpecCertChain;
use tls::server::*;

verus! {

/// No packet of the log has a RESET_STREAM or a STOP_SENDING.
#[verifier::opaque]
pub open spec fn kept_on(log: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < got_frames(log, 0).len() ==> !quic::permitted::gives_up(#[trigger] got_frames(log, 0)[i])
}

/// A packet taken before the handshake was complete.
proof fn lemma_got_early(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, n: int)
    requires
        acts_ok(cfg, tp, log),
        0 <= n < log.len(),
        log[n] is Got,
        !done_at(cfg, tp, log.take(n)),
    ensures
        forall|i: int| 0 <= i < log[n]->Got_p.frames.len() ==> !gives_up(#[trigger] log[n]->Got_p.frames[i]),
{
    hide(tls_fold);
    reveal(acts_ok);
    let a = log.take(n);
    assert(may_follow(cfg, tp, a, log[n]));
    if let TlsCall::Got { d, off, gen, seen, p } = log[n] {
        reveal(got_ok);
        let key = choose|key: quic::aead::SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, seen, p, key) && (removed(a, d, off, seen, p.kind, key)
            matches Ok((Some(q), _)) && q == p);
        reveal(may_take);
        lemma_unprotected_permitted(d, off, p.kind, key, largest_got(a.take(seen as int), p.kind));
        lemma_early_keeps(p.frames, p.kind);
    }
}

/// The first `n` entries of a log over which the handshake did not complete.
proof fn lemma_kept_upto(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, n: int)
    requires
        acts_ok(cfg, tp, log),
        0 <= n <= log.len(),
        forall|m: int| 0 <= m <= log.len() ==> !done_at(cfg, tp, #[trigger] log.take(m)),
    ensures
        forall|i: int| 0 <= i < got_frames(log.take(n), 0).len() ==> !gives_up(#[trigger] got_frames(log.take(n), 0)[i]),
    decreases n,
{
    let a = log.take(n);
    if n > 0 {
        lemma_kept_upto(cfg, tp, log, n - 1);
        assert(a.drop_last() =~= log.take(n - 1));
        assert(a.last() == log[n - 1]);
        if log[n - 1] is Got {
            lemma_got_early(cfg, tp, log, n - 1);
        }
        let (g, x) = (got_frames(log.take(n - 1), 0), got_frames(a, 0));
        assert forall|i: int| 0 <= i < x.len() implies !gives_up(#[trigger] x[i]) by {
            if i < g.len() {
                assert(x[i] == g[i]);
            } else if log[n - 1] is Got {
                assert(x[i] == log[n - 1]->Got_p.frames[i - g.len()]);
            }
        }
    }
}

/// The log of a connection whose TLS has neither completed nor failed.
#[verifier::spinoff_prover]
/// A run that is neither complete nor failed was not complete at any point of its log.
#[verifier::spinoff_prover]
proof fn lemma_never_done(t: SpecTls, log: Seq<TlsCall>)
    requires
        ran_ok(log, t),
        !(t.hs.phase is Complete),
        !(t.hs.phase is Failed),
    ensures
        forall|m: int| 0 <= m <= log.len() ==> !done_at(t.cfg, t.tp, #[trigger] log.take(m)),
{
    hide(tls_fold);
    reveal(ran_ok);
    assert(fold_ok(log, t));
    assert forall|m: int| 0 <= m <= log.len() implies !done_at(t.cfg, t.tp, #[trigger] log.take(m)) by {
        if done_at(t.cfg, t.tp, log.take(m)) {
            lemma_done_stays(t.cfg, t.tp, log, m);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_kept_on(t: SpecTls, log: Seq<TlsCall>)
    requires
        ran_ok(log, t),
        acts_ok(t.cfg, t.tp, log),
        !(t.hs.phase is Complete),
        !(t.hs.phase is Failed),
    ensures
        kept_on(log),
{
    hide(tls_fold);
    lemma_never_done(t, log);
    lemma_kept_upto(t.cfg, t.tp, log, log.len() as int);
    assert(log.take(log.len() as int) =~= log);
    reveal(kept_on);
}

} // verus!
