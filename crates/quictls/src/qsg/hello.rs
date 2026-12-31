//! TLS's order of the client's transport parameters and the handshake's end, from its open specs (`spec_step`,
//! `spec_drain`, `spec_flight`): the call that leaves the ClientHello phases gives `PeerParams`, and no call made in
//! those phases gives `Complete`. `tls_call` reads it as `events_ok`'s last two clauses.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::inv::past_hello;
use tls::config::SpecCertChain;
use tls::client_hello::SpecClientHello;
#[cfg(verus_keep_ghost)]
use tls::client_hello::rfc_client_hello;
#[cfg(verus_keep_ghost)]
use tls::flight::spec_flight;
#[cfg(verus_keep_ghost)]
use crypto::{hmac::spec_hmac_sha256, p256::{spec_p256_ecdh, spec_p256_public_key}, sha256::spec_sha256};
#[cfg(verus_keep_ghost)]
use tls::hkdf_label::spec_hkdf_expand_label;
#[cfg(verus_keep_ghost)]
use tls::schedule::{spec_finished_key, spec_handshake_secret, spec_master_secret, spec_message_hash};
#[cfg(verus_keep_ghost)]
use tls::server_msgs::{
    spec_certificate_bytes, spec_certificate_verify_bytes, spec_encrypted_extensions_bytes, spec_finished_bytes,
    spec_hello_retry_request_bytes, spec_server_hello_bytes,
};
#[cfg(verus_keep_ghost)]
use tls::sign::spec_cv_signature;
use tls::flight::{Level, SpecTlsEvent};
#[cfg(verus_keep_ghost)]
use tls::handshake::rfc_next_message;
#[cfg(verus_keep_ghost)]
use tls::negotiate::{rfc_negotiate, Choice};
use tls::server::SpecServerHs;
#[cfg(verus_keep_ghost)]
use tls::server::{
    lemma_drain_off, lemma_step_events, lemma_step_facts, spec_secrets_level, spec_drain, spec_expected, spec_on_crypto, spec_reader, spec_step, spec_with_reader,
};

verus! {

/// `evs` from index `a` on gives the parameters.
pub open spec fn gives_params(evs: Seq<SpecTlsEvent>, a: int) -> bool {
    exists|i: int| a <= i < evs.len() && #[trigger] evs[i] is PeerParams
}

/// `evs` from index `a` on gives the Handshake keys.
pub open spec fn gives_keys(evs: Seq<SpecTlsEvent>, a: int) -> bool {
    exists|i: int| a <= i < evs.len() && #[trigger] spec_secrets_level(evs[i], Level::Handshake)
}

/// `evs` from index `a` on gives the 1-RTT keys.
pub open spec fn gives_app(evs: Seq<SpecTlsEvent>, a: int) -> bool {
    exists|i: int| a <= i < evs.len() && #[trigger] spec_secrets_level(evs[i], Level::OneRtt)
}

/// `evs` from index `a` on does not complete the handshake.
pub open spec fn no_complete(evs: Seq<SpecTlsEvent>, a: int) -> bool {
    forall|i: int| a <= i < evs.len() ==> !(#[trigger] evs[i] is Complete)
}

/// `evs` from index `a` on gives no parameters.
pub open spec fn no_params(evs: Seq<SpecTlsEvent>, a: int) -> bool {
    forall|i: int| a <= i < evs.len() ==> !(#[trigger] evs[i] is PeerParams)
}

/// The server's flight begins with the parameters and holds no `Complete`.
#[verifier::spinoff_prover]
proof fn lemma_flight_hello(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    scheme: u16,
    share: nat,
    rand: Seq<u8>,
)
    ensures
        spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand) matches Ok(f) ==> f.events.len() == 5
            && f.events[0] is PeerParams && spec_secrets_level(f.events[2], Level::Handshake) && spec_secrets_level(f.events[4], Level::OneRtt) && no_complete(f.events, 0),
{
    hide(spec_sha256);
    hide(spec_hkdf_expand_label);
    hide(spec_hmac_sha256);
    hide(spec_finished_key);
    hide(spec_handshake_secret);
    hide(spec_master_secret);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    hide(spec_cv_signature);
    hide(spec_server_hello_bytes);
    reveal(spec_flight);
}

/// One message in a ClientHello phase: no `Complete`, and the parameters if it leaves them.
proof fn lemma_step_hello(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, rand: Seq<u8>)
    requires
        s.phase is Start || s.phase is HrrSent,
    ensures
        spec_step(cfg, tp, s, m, rand) matches Ok((s2, evs)) ==> no_complete(evs, 0) && (past_hello(s2.phase)
            ==> gives_params(evs, 0) && gives_keys(evs, 0) && gives_app(evs, 0)) && (!past_hello(s2.phase) ==> no_params(evs, 0)),
{
    if let Ok((s2, evs)) = spec_step(cfg, tp, s, m, rand) {
        let ch = rfc_client_hello(m.skip(4))->Ok_0;
        let hrr = s.phase is HrrSent;
        let t0 = if hrr {
            s.transcript + m
        } else {
            m
        };
        if let Ok(Choice::Proceed { chain, scheme, share }) = rfc_negotiate(ch, cfg, hrr) {
            lemma_flight_hello(cfg, tp, t0, ch, chain as nat, scheme, share as nat, rand);
            assert(evs[0] is PeerParams);
            assert(spec_secrets_level(evs[2], Level::Handshake));
            assert(spec_secrets_level(evs[4], Level::OneRtt));
        }
    }
}

/// The drain from a ClientHello phase, after `acc`.
#[verifier::spinoff_prover]
proof fn lemma_drain_hello(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
)
    requires
        s.phase is Start || s.phase is HrrSent,
    ensures
        spec_drain(cfg, tp, s, level, rand, acc) matches (s2, Ok(evs)) ==> {
            &&& acc.len() <= evs.len()
            &&& !(s2.phase is Complete)
            &&& no_complete(evs, acc.len() as int)
            &&& past_hello(s2.phase) ==> gives_params(evs, acc.len() as int) && gives_keys(evs, acc.len() as int) && gives_app(evs, acc.len() as int)
            &&& !past_hello(s2.phase) ==> no_params(evs, acc.len() as int)
        },
    decreases tls::server::spec_rank(s.phase),
{
    hide(spec_step);
    if let Some((l, ty)) = spec_expected(s.phase) {
        let buf = spec_reader(s, level);
        if l == level {
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, level, buf.skip(n as int));
                let m = buf.take(n as int);
                lemma_step_facts(cfg, tp, s1, m, rand);
                lemma_step_hello(cfg, tp, s1, m, rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, rand) {
                    let acc2 = acc + evs;
                    assert forall|i: int| acc.len() <= i < acc2.len() implies !(#[trigger] acc2[i] is Complete) by {
                        assert(acc2[i] == evs[i - acc.len()]);
                    }
                    if past_hello(s2.phase) {
                        // TLS now expects Handshake bytes, none at this level.
                        lemma_drain_off(cfg, tp, s2, level, rand, acc2);
                        let i = choose|i: int| 0 <= i < evs.len() && #[trigger] evs[i] is PeerParams;
                        assert(acc2[acc.len() + i] is PeerParams);
                        let j = choose|j: int| 0 <= j < evs.len() && #[trigger] spec_secrets_level(evs[j], Level::Handshake);
                        assert(spec_secrets_level(acc2[acc.len() + j], Level::Handshake));
                        let k = choose|k: int| 0 <= k < evs.len() && #[trigger] spec_secrets_level(evs[k], Level::OneRtt);
                        assert(spec_secrets_level(acc2[acc.len() + k], Level::OneRtt));
                    } else {
                        lemma_drain_acc(cfg, tp, s2, level, rand, acc2);
                        lemma_drain_hello(cfg, tp, s2, level, rand, acc2);
                        if let (s3, Ok(all)) = spec_drain(cfg, tp, s2, level, rand, acc2) {
                            assert forall|i: int| acc.len() <= i < all.len() implies !(#[trigger] all[i] is Complete) by {
                                if i < acc2.len() {
                                    assert(all[i] == acc2[i]);
                                }
                            }
                            if !past_hello(s3.phase) {
                                assert(!past_hello(s2.phase));
                                assert forall|i: int| acc.len() <= i < all.len() implies !(#[trigger] all[i] is PeerParams) by {
                                    if i < acc2.len() {
                                        assert(all[i] == acc2[i] && acc2[i] == evs[i - acc.len()]);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// The drain only appends to `acc`.
proof fn lemma_drain_acc(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
)
    ensures
        spec_drain(cfg, tp, s, level, rand, acc) matches (s2, Ok(evs)) ==> acc.len() <= evs.len() && forall|i: int|
            0 <= i < acc.len() ==> #[trigger] evs[i] == acc[i],
    decreases tls::server::spec_rank(s.phase),
{
    hide(spec_step);
    if let Some((l, ty)) = spec_expected(s.phase) {
        let buf = spec_reader(s, level);
        if l == level {
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, level, buf.skip(n as int));
                let m = buf.take(n as int);
                lemma_step_facts(cfg, tp, s1, m, rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, rand) {
                    lemma_drain_acc(cfg, tp, s2, level, rand, acc + evs);
                    if let (s3, Ok(all)) = spec_drain(cfg, tp, s2, level, rand, acc + evs) {
                        assert forall|i: int| 0 <= i < acc.len() implies #[trigger] all[i] == acc[i] by {
                            assert(all[i] == (acc + evs)[i]);
                        }
                    }
                }
            }
        }
    }
}

/// The client's Finished: TLS is complete and gives `Complete` alone.
proof fn lemma_step_finished(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, rand: Seq<u8>)
    requires
        s.phase is WaitFinished,
    ensures
        spec_step(cfg, tp, s, m, rand) matches Ok((s2, evs)) ==> s2.phase is Complete && evs == seq![SpecTlsEvent::Complete],
{
}

/// The drain from the wait for the client's Finished, or after it: TLS is then complete if and only if it was, or a
/// `Complete` was given.
proof fn lemma_drain_finished(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, level: Level, rand: Seq<u8>)
    requires
        past_hello(s.phase),
    ensures
        spec_drain(cfg, tp, s, level, rand, seq![]) matches (s2, Ok(evs)) ==> (s2.phase is Complete <==> s.phase is Complete
            || !no_complete(evs, 0)),
{
    hide(spec_step);
    if let Some((l, ty)) = spec_expected(s.phase) {
        let buf = spec_reader(s, level);
        if l == level {
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, level, buf.skip(n as int));
                let m = buf.take(n as int);
                lemma_step_facts(cfg, tp, s1, m, rand);
                lemma_step_finished(cfg, tp, s1, m, rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, rand) {
                    lemma_drain_off(cfg, tp, s2, level, rand, Seq::<SpecTlsEvent>::empty() + evs);
                    assert(Seq::<SpecTlsEvent>::empty() + evs =~= evs);
                    assert(evs[0] is Complete);
                }
            }
        }
    }
}

/// A call past the ClientHello phases: Initial's reader stays, `Complete` completes, and a complete handshake reads no more.
proof fn lemma_drain_past(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        past_hello(s.phase),
    ensures
        ({
            let (s2, res) = spec_on_crypto(cfg, tp, s, l, data, rand);
            res matches Ok(evs) ==> {
                &&& s2.initial == s.initial
                &&& s.phase is WaitFinished && s2.phase is Complete ==> exists|i: int| #![trigger evs[i]]
                    0 <= i < evs.len() && evs[i] is Complete
                &&& s.phase is Complete ==> s2.handshake == s.handshake
                &&& past_hello(s2.phase)
            }
        }),
{
    hide(spec_step);
    let z = Seq::<u8>::empty();
    let s0 = spec_with_reader(s, l, spec_reader(s, l) + data);
    if data.len() == 0 {
        assert(spec_reader(s, l) + data =~= spec_reader(s, l));
    }
    let at = match spec_expected(s.phase) {
        Some((lv, _)) => lv == l,
        None => false,
    };
    if at {
        let ty = spec_expected(s.phase)->Some_0.1;
        let buf = spec_reader(s0, l);
        if let Ok(Some(n)) = rfc_next_message(buf, ty) {
            let s1 = spec_with_reader(s0, l, buf.skip(n as int));
            let m = buf.take(n as int);
            lemma_step_facts(cfg, tp, s1, m, rand);
            lemma_step_events(cfg, tp, s1, m, rand);
            if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, rand) {
                let acc = seq![] + evs;
                assert(evs[0] is Complete);
                assert(acc[0] is Complete);
                lemma_drain_off(cfg, tp, s2, l, rand, acc);
                assert(spec_drain(cfg, tp, s0, l, rand, seq![]) == (s2, Ok::<Seq<SpecTlsEvent>, u64>(acc)));
            }
        }
    } else {
        lemma_drain_off(cfg, tp, s0, l, rand, seq![]);
        if data.len() == 0 {
            assert(s0 == s);
        }
    }
    let (r2, res) = spec_on_crypto(cfg, tp, s, l, data, rand);
    if let Ok(evs) = res {
        assert(data.len() > 0 ==> at);
        assert((r2, res) == spec_drain(cfg, tp, s0, l, rand, seq![]));
        assert(r2.initial == s.initial);
        assert(s.phase is WaitFinished && r2.phase is Complete ==> exists|i: int| #![trigger evs[i]]
            0 <= i < evs.len() && evs[i] is Complete);
    }
}

/// A call that succeeds: `Complete` only if it began past the ClientHello phases, and the parameters if it left them.
pub proof fn lemma_hello_order(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, l: Level, data: Seq<u8>, rand: Seq<u8>)
    ensures
        ({
            let (s2, res) = spec_on_crypto(cfg, tp, s, l, data, rand);
            res matches Ok(evs) ==> {
                &&& !past_hello(s.phase) ==> no_complete(evs, 0)
                &&& !past_hello(s.phase) && past_hello(s2.phase) ==> gives_params(evs, 0) && gives_keys(evs, 0) && gives_app(evs, 0)
                &&& past_hello(s.phase) ==> s2.initial == s.initial
                &&& s.phase is WaitFinished && s2.phase is Complete ==> exists|i: int| #![trigger evs[i]]
                    0 <= i < evs.len() && evs[i] is Complete
                &&& s.phase is Complete ==> s2.handshake == s.handshake
                &&& s2.phase is Complete <==> s.phase is Complete || !no_complete(evs, 0)
                &&& past_hello(s.phase) ==> past_hello(s2.phase)
                &&& !past_hello(s.phase) && !past_hello(s2.phase) ==> no_params(evs, 0)
            }
        }),
{
    hide(spec_drain);
    if s.phase is Start || s.phase is HrrSent {
        lemma_drain_hello(cfg, tp, spec_with_reader(s, l, spec_reader(s, l) + data), l, rand, seq![]);
    } else if past_hello(s.phase) {
        lemma_drain_finished(cfg, tp, spec_with_reader(s, l, spec_reader(s, l) + data), l, rand);
        lemma_drain_past(cfg, tp, s, l, data, rand);
    }
}

} // verus!
