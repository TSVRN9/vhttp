//! The bytes one `on_crypto` call asks to send (`TlsApi::on_crypto`'s `tls_send_bytes` clause, QS-G's cost
//! composition): every flight, the one after a HelloRetryRequest included, answers a ClientHello, which arrives at
//! Initial, so a call at Initial sends at most a HelloRetryRequest and one flight (`TLS_SEND_MAX`), and a call at
//! Handshake (the client Finished) or 1-RTT sends nothing. Spec only.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api::*;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::config::*;
#[allow(unused_imports)]
use crate::flight::*;
#[allow(unused_imports)]
use crate::flight_s::*;
#[allow(unused_imports)]
use crate::negotiate::*;
#[allow(unused_imports)]
use crate::server::*;
#[allow(unused_imports)]
use crate::handshake::*;
#[allow(unused_imports)]
use crate::client_hello::*;
#[allow(unused_imports)]
use crate::schedule::*;
#[allow(unused_imports)]
use crate::server_msgs::*;

verus! {

/// What the configuration and our parameters must meet: `ServerHandshake::wf`'s, as `lemma_send_cfg` states them.
pub open spec fn send_cfg_ok(cfg: Seq<SpecCertChain>, tp: Seq<u8>) -> bool {
    &&& cfg.len() <= MAX_CHAINS
    &&& forall|i: int| 0 <= i < cfg.len() ==> chain_wf(#[trigger] cfg[i]) && chain_capped(cfg[i].der)
    &&& tp.len() <= 1024
}

/// The bytes a phase may still send: a HelloRetryRequest and a flight from Start, a flight from HrrSent, none after.
pub open spec fn send_pot(p: SpecPhase) -> nat {
    match p {
        SpecPhase::Start => TLS_SEND_MAX as nat,
        SpecPhase::HrrSent => FLIGHT_SEND_MAX as nat,
        _ => 0,
    }
}

/// `TLS_SEND_MAX` is a HelloRetryRequest and a flight.
proof fn lemma_send_max()
    ensures
        TLS_SEND_MAX == HRR_LEN + FLIGHT_SEND_MAX,
{
}

/// One step's sends fit what its phase may still send.
#[verifier::spinoff_prover]
proof fn lemma_step_send(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, rand: Seq<u8>)
    requires
        send_cfg_ok(cfg, tp),
        rand.len() == TLS_RAND_LEN,
    ensures
        spec_step(cfg, tp, s, m, rand) matches Ok((s2, evs)) ==> tls_send_bytes(evs) + send_pot(s2.phase)
            <= send_pot(s.phase),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(spec_message_hash);
    hide(spec_hello_retry_request_bytes);
    lemma_send_max();
    if let Ok((s2, evs)) = spec_step(cfg, tp, s, m, rand) {
        let ch = rfc_client_hello(m.skip(4))->Ok_0;
        if s.phase is WaitFinished {
            reveal_with_fuel(tls_send_bytes, 2);
            assert(evs.drop_last() =~= Seq::<SpecTlsEvent>::empty());
        } else {
            crate::hs_exec::lemma_ch_sid(m.skip(4));
            assert(ch.legacy_session_id =~= Seq::<u8>::empty());
            let h = s.phase is HrrSent;
            let t0 = if h { s.transcript + m } else { m };
            theorem_proceed_chain(ch, cfg, h);
            if s2.phase is HrrSent {
                lemma_hrr_bytes_len();
                reveal_with_fuel(tls_send_bytes, 2);
                assert(evs.drop_last() =~= Seq::<SpecTlsEvent>::empty());
            } else if let Ok(Choice::Proceed { chain, scheme, share }) = rfc_negotiate(ch, cfg, h) {
                lemma_flight_send(cfg, tp, t0, ch, chain as nat, scheme, share as nat, rand);
            }
        }
    }
}

/// The drain's sends after `acc` fit what its phase may still send, less what its end phase may still send; a failed
/// drain ends where nothing more is sent.
#[verifier::spinoff_prover]
proof fn lemma_drain_send(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
)
    requires
        send_cfg_ok(cfg, tp),
        rand.len() == TLS_RAND_LEN,
    ensures
        spec_drain(cfg, tp, s, level, rand, acc) matches (s2, Ok(all)) ==> tls_send_bytes(all) + send_pot(s2.phase)
            <= tls_send_bytes(acc) + send_pot(s.phase),
        spec_drain(cfg, tp, s, level, rand, acc) matches (s2, Err(_)) ==> send_pot(s2.phase) == 0,
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    if let Some((l, ty)) = spec_expected(s.phase) {
        if l == level {
            let buf = spec_reader(s, level);
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, level, buf.skip(n as int));
                let mm = buf.take(n as int);
                lemma_step_facts(cfg, tp, s1, mm, rand);
                lemma_step_send(cfg, tp, s1, mm, rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, mm, rand) {
                    lemma_drain_send(cfg, tp, s2, level, rand, acc + evs);
                    lemma_tls_send_bytes_add(acc, evs);
                }
            }
        }
    }
}

/// `TlsApi::on_crypto`'s send bound: at most `TLS_SEND_MAX` bytes for a call at Initial, none otherwise.
pub proof fn theorem_send_bound(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        send_cfg_ok(cfg, tp),
        rand.len() == TLS_RAND_LEN,
    ensures
        spec_on_crypto(cfg, tp, s, level, data, rand).1 matches Ok(evs) ==> tls_send_bytes(evs) <= if level
            is Initial {
            TLS_SEND_MAX as nat
        } else {
            0
        },
{
    hide(spec_step);
    if !(s.phase is Failed) && !(data.len() > 0 && !(spec_expected(s.phase) matches Some((l, _)) && l == level)) {
        let s0 = spec_with_reader(s, level, spec_reader(s, level) + data);
        reveal_with_fuel(tls_send_bytes, 1);
        lemma_drain_send(cfg, tp, s0, level, rand, seq![]);
        if !(spec_expected(s0.phase) matches Some((l, _)) && l == level) {
            assert(spec_drain(cfg, tp, s0, level, rand, seq![]).1 == Ok::<Seq<SpecTlsEvent>, u64>(seq![]));
        }
    }
}

/// `TlsApi::on_crypto`'s send potential (carryover cat-C15-crypto-write, part (i)): a call's sends plus what its end
/// phase may still send fit what its start phase may still send, so over a connection TLS sends at most
/// `send_pot(Start)` = `TLS_SEND_MAX` bytes in all; a failed call ends where nothing more is sent.
pub proof fn theorem_send_pot(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        send_cfg_ok(cfg, tp),
        rand.len() == TLS_RAND_LEN,
    ensures
        spec_on_crypto(cfg, tp, s, level, data, rand) matches (s2, Ok(evs)) ==> tls_send_bytes(evs) + send_pot(
            s2.phase,
        ) <= send_pot(s.phase),
        spec_on_crypto(cfg, tp, s, level, data, rand) matches (s2, Err(_)) ==> send_pot(s2.phase) == 0,
{
    hide(spec_step);
    if !(s.phase is Failed) && !(data.len() > 0 && !(spec_expected(s.phase) matches Some((l, _)) && l == level)) {
        let s0 = spec_with_reader(s, level, spec_reader(s, level) + data);
        reveal_with_fuel(tls_send_bytes, 1);
        lemma_drain_send(cfg, tp, s0, level, rand, seq![]);
    }
}

/// A step's `PeerParams` fit (`theorem_peer_params`, `client_hello::lemma_ch_tp_len`).
proof fn lemma_step_params(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, rand: Seq<u8>)
    ensures
        spec_step(cfg, tp, s, m, rand) matches Ok((_, evs)) ==> tls_params_fit(evs),
{
    hide(spec_step);
    theorem_peer_params(cfg, tp, s, m, rand);
    lemma_ch_tp_len(m.skip(4));
}

/// The drain's events fit when `acc`'s do.
#[verifier::spinoff_prover]
proof fn lemma_drain_params(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
)
    requires
        tls_params_fit(acc),
    ensures
        spec_drain(cfg, tp, s, level, rand, acc) matches (_, Ok(all)) ==> tls_params_fit(all),
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    if let Some((l, ty)) = spec_expected(s.phase) {
        if l == level {
            let buf = spec_reader(s, level);
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, level, buf.skip(n as int));
                let mm = buf.take(n as int);
                lemma_step_facts(cfg, tp, s1, mm, rand);
                lemma_step_params(cfg, tp, s1, mm, rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, mm, rand) {
                    let a2 = acc + evs;
                    assert forall|i: int| 0 <= i < a2.len() && (#[trigger] a2[i]) is PeerParams implies a2[
                        i
                    ]->PeerParams_0.len() <= 0xffff by {
                        if i < acc.len() {
                            assert(a2[i] == acc[i]);
                        } else {
                            assert(a2[i] == evs[i - acc.len()]);
                        }
                    }
                    lemma_drain_params(cfg, tp, s2, level, rand, a2);
                }
            }
        }
    }
}

/// `TlsApi::on_crypto`'s `PeerParams` bound: every one is at most 0xffff bytes.
pub proof fn theorem_params_fit(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    ensures
        spec_on_crypto(cfg, tp, s, level, data, rand).1 matches Ok(evs) ==> tls_params_fit(evs),
{
    hide(spec_step);
    if !(s.phase is Failed) && !(data.len() > 0 && !(spec_expected(s.phase) matches Some((l, _)) && l == level)) {
        let s0 = spec_with_reader(s, level, spec_reader(s, level) + data);
        lemma_drain_params(cfg, tp, s0, level, rand, seq![]);
    }
}

} // verus!
