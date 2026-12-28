//! RFC 9001 §6.5 with RFC 9002 §6.2.1: the time that a packet under the newer 1-RTT keys gives the older ones is at least three times
//! `least_pto` of the connection's log, the timer's granularity and the client's max_ack_delay. The client's transport parameters are there
//! when 1-RTT keys open a packet, and TLS answers with no others later (`lemma_least_stays`), so it is that of every later log too.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api::qs_inv;
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_held::log_ext;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_ran::{ack_tp_in, tp_in};
use crate::api_spec::qs_second::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::rx_logged;
use crate::api_spec::qs_tls::*;
use crate::api_spec::qs_view::*;
use crate::glue::TlsCall;
use crate::olds_held::*;
use crate::qsg::hello::lemma_hello_order;
use crate::qsg::inv::past_hello;
use quic::api::conn::conn_inv;
use quic::api::recovery::K_GRANULARITY_US;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec;
use quic::api_spec::p4d::*;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::pipe_step::{largest3, opens_1rtt};
use quic::api_spec::walk_held::lemma_pto_floor;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::pipeline::rx_keys;
use tls::config::SpecCertChain;
use tls::flight::SpecTlsEvent;
use tls::rfc8446_run::{lemma_params_cat, params_in};
use tls::server::{spec_on_crypto, spec_rank, theorem_event_discipline};

verus! {

// ---- the client's parameters ---------------------------------------------------------------------------------------------

proof fn lemma_params_none(evs: Seq<SpecTlsEvent>)
    ensures
        params_in(evs) is Some <==> exists|i: int| 0 <= i < evs.len() && #[trigger] evs[i] is PeerParams,
    decreases evs.len(),
{
    if evs.len() > 0 {
        let p = evs.drop_last();
        lemma_params_none(p);
        assert(forall|i: int| 0 <= i < p.len() ==> #[trigger] evs[i] == p[i]);
        if params_in(evs) is Some && !(evs.last() is PeerParams) {
            let i = choose|i: int| 0 <= i < p.len() && #[trigger] p[i] is PeerParams;
            assert(evs[i] is PeerParams);
        }
        if exists|i: int| 0 <= i < evs.len() && #[trigger] evs[i] is PeerParams {
            let i = choose|i: int| 0 <= i < evs.len() && #[trigger] evs[i] is PeerParams;
            if i < p.len() {
                assert(p[i] is PeerParams);
            }
        }
    }
}

/// One call of TLS.
#[verifier::spinoff_prover]
proof fn lemma_params_call(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>)
    requires
        log.len() > 0,
    ensures
        ({
            let (a, b) = (tls_fold(cfg, tp, log.drop_last()), tls_fold(cfg, tp, log));
            &&& spec_rank(b.0.phase) <= spec_rank(a.0.phase)
            &&& spec_rank(a.0.phase) <= 1 ==> params_in(b.1) == params_in(a.1)
            &&& params_in(b.1) is Some && params_in(a.1) is None ==> spec_rank(b.0.phase) <= 1
            &&& past_hello(b.0.phase) && !past_hello(a.0.phase) ==> params_in(b.1) is Some
        }),
{
    hide(spec_on_crypto);
    let (s, evs, stop) = tls_fold(cfg, tp, log.drop_last());
    if let TlsCall::Fed { level, data, rand, .. } = log.last() {
        if stop is None {
            theorem_event_discipline(cfg, tp, s, level, data, rand);
            lemma_hello_order(cfg, tp, s, level, data, rand);
            tls::whole::theorem_err_failed(cfg, tp, s, level, data, rand);
            if let (n, Ok(e)) = spec_on_crypto(cfg, tp, s, level, data, rand) {
                lemma_params_cat(evs, e);
                lemma_params_none(e);
            }
        }
    }
}

/// Parameters given leave TLS past the hellos, and past them they are given.
proof fn lemma_params_phase(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>)
    ensures
        params_in(tls_fold(cfg, tp, log).1) is Some ==> spec_rank(tls_fold(cfg, tp, log).0.phase) <= 1,
        past_hello(tls_fold(cfg, tp, log).0.phase) ==> params_in(tls_fold(cfg, tp, log).1) is Some,
    decreases log.len(),
{
    hide(spec_on_crypto);
    if log.len() > 0 {
        lemma_params_phase(cfg, tp, log.drop_last());
        lemma_params_call(cfg, tp, log);
    }
}

/// They are given once.
proof fn lemma_params_stay(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, n: int)
    requires
        0 <= n <= log.len(),
        params_in(tls_fold(cfg, tp, log.take(n)).1) is Some,
    ensures
        params_in(tls_fold(cfg, tp, log).1) == params_in(tls_fold(cfg, tp, log.take(n)).1),
    decreases log.len(),
{
    hide(tls_fold);
    if n < log.len() {
        let a = log.drop_last();
        assert(a.take(n) =~= log.take(n));
        lemma_params_stay(cfg, tp, a, n);
        lemma_params_phase(cfg, tp, a);
        lemma_params_call(cfg, tp, log);
    } else {
        assert(log.take(n) =~= log);
    }
}

/// So the log that goes on from `a` has the same least probe timeout.
#[verifier::spinoff_prover]
pub proof fn lemma_least_stays(a: Seq<TlsCall>, q: SpecQuicServer)
    requires
        params_known(a),
        log_ext(a, q.log),
        ran_ok(q.log, q.tls),
    ensures
        params_known(q.log),
        least_pto(q.log) == least_pto(a),
{
    hide(tls_fold);
    hide(quic::tp::rfc_transport_params);
    let (cfg, tp, n) = (q.tls.cfg, q.tls.tp, a.len() as int);
    reveal(log_ext);
    assert(q.log.take(n) =~= a);
    assert(q.log.take(q.log.len() as int) =~= q.log);
    assert(tls_fold(cfg, tp, q.log.take(n)).1 == answers(a) && tls_fold(cfg, tp, q.log).1 == answers(q.log)) by {
        reveal(ran_ok);
        reveal(answered);
        assert(tls_fold(cfg, tp, q.log.take(q.log.len() as int)).1 == answers(q.log.take(q.log.len() as int)));
    }
    lemma_params_stay(cfg, tp, q.log, n);
    reveal(ack_tp_in);
}

/// A handshake that is complete has them.
pub proof fn lemma_known(v: SpecQuicServer)
    requires
        ran_ok(v.log, v.tls),
        v.tls.hs.phase is Complete,
    ensures
        params_known(v.log),
{
    hide(tls_fold);
    lemma_params_phase(v.tls.cfg, v.tls.tp, v.log);
    reveal(ran_ok);
}

/// A connection that opens 1-RTT packets.
#[verifier::spinoff_prover]
pub proof fn lemma_well(v: SpecQuicServer)
    requires
        conn_inv(v.h3s.conn),
        qs_complete_ok(v),
        tp_told(v.h3s.conn, v.tls),
        tls::rfc8446::rfc8446_server(v.tls.cfg, v.tls.tp, v.tls.wire),
        v_tls_going(v),
        ran_ok(v.log, v.tls),
        opens_1rtt(v.h3s.conn),
    ensures
        timed_well(v),
{
    hide(tls_fold);
    hide(quic::tp::rfc_transport_params);
    lemma_known(v);
    assert(v.tls.wire.peer_tp == params_in(answers(v.log))) by {
        reveal(ran_ok);
    }
    crate::qsg::logrx::lemma_params_secrets(v.tls.cfg, v.tls.tp, v.tls.wire);
    lemma_unfold_v_peer_mad_spec(v.h3s.conn);
    reveal(ack_tp_in);
    lemma_pto_floor(v.h3s.conn);
}

// ---- the steps -----------------------------------------------------------------------------------------------------------

/// The key phase as it was, or gone, or just begun.
pub open spec fn olds_idle(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>) -> bool {
    b matches Some(y) ==> b == a || first_phase(y)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint SHOULD
//# retain old keys for some time after unprotecting a packet sent using
//# the new keys.
/// From the key phase `a` to `b` at the time `now` nothing was opened, or what was timed the older keys by the parameters in `log` at least.
#[verifier::opaque]
pub open spec fn olds_least(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, now: u64, log: Seq<TlsCall>) -> bool {
    olds_idle(a, b) || params_known(log) && olds_held(a, b, now, least_pto(log))
}

proof fn lemma_idle_held(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, now: u64, w: u64)
    requires
        olds_idle(a, b),
    ensures
        olds_held(a, b, now, w),
{
    if b == a {
        lemma_olds_same(a, b, now, w);
    } else if let Some(y) = b {
        lemma_olds_same(b, b, now, w);
        reveal(olds_held);
        assert(quic::api_spec::walk_held::held_on(y, y, now, w));
    } else {
        reveal(olds_held);
    }
}

/// What the shell keeps of it: the bound, with the parameters known unless no packet was the first of its phase.
pub proof fn lemma_least_held(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, now: u64, log: Seq<TlsCall>)
    requires
        olds_least(a, b, now, log),
    ensures
        olds_held(a, b, now, least_pto(log)),
        params_known(log) || first_kept(a, b),
{
    reveal(olds_least);
    if olds_idle(a, b) {
        lemma_idle_held(a, b, now, least_pto(log));
    }
}

proof fn lemma_glue_idle(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_kp_glue(a, b),
    ensures
        olds_idle(a.kp, b.kp),
{
    if a.kp is None && b.kp is Some {
        assert(first_phase(b.kp->Some_0));
    }
}

/// Idle steps on both sides.
#[verifier::spinoff_prover]
proof fn lemma_least_between(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, c: Option<SpecKeyPhase>, d: Option<SpecKeyPhase>, now: u64, log: Seq<TlsCall>)
    requires
        olds_idle(a, b),
        olds_least(b, c, now, log),
        olds_idle(c, d),
    ensures
        olds_least(a, d, now, log),
{
    reveal(olds_least);
    if !olds_idle(b, c) {
        let w = least_pto(log);
        lemma_idle_held(a, b, now, w);
        lemma_idle_held(c, d, now, w);
        lemma_olds_trans(a, b, c, now, w);
        lemma_olds_trans(a, c, d, now, w);
    }
}

/// Without 1-RTT keys to open with, or past the integrity limit, a datagram moves no key phase.
#[verifier::spinoff_prover]
proof fn lemma_receive_none(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, p: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, p, now, rand, b.h3s, b.kp, b.failed_lh),
        a.keys.len() == 3,
        !opens_1rtt(a.h3s.conn),
    ensures
        b.kp == a.kp,
{
    hide(open_from_kp);
    hide(pipe_receive_rx);
    reveal(h3s_step_receive_kp);
    let c = a.h3s.conn;
    lemma_walk_same(d, 0, rx_keys(a.keys, false), a.kp, a.failed_lh, largest3(c), qs_nn(a), now, c.v_pto_spec());
}

/// The datagram given again.
#[verifier::spinoff_prover]
proof fn lemma_refed_least(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, p: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, p, now, rand, b.h3s, b.kp, b.failed_lh),
        opens_1rtt(a.h3s.conn) && !rx_over(a.kp, a.failed_lh) ==> timed_well(a),
    ensures
        olds_least(a.kp, b.kp, now, a.log),
{
    hide(rfc_unprotect_kp);
    reveal(olds_least);
    if opens_1rtt(a.h3s.conn) && !rx_over(a.kp, a.failed_lh) {
        lemma_olds_refed(a, b, d, p, now, rand, least_pto(a.log));
    } else {
        reveal(h3s_step_refeed_kp);
    }
}

proof fn lemma_mid_well(v: SpecQuicServer)
    requires
        mid_sound(v),
    ensures
        opens_1rtt(v.h3s.conn) && !rx_over(v.kp, v.failed_lh) ==> timed_well(v),
{
    if opens_1rtt(v.h3s.conn) && !rx_over(v.kp, v.failed_lh) {
        reveal(mid_sound);
        reveal(sound_here);
        lemma_well(v);
    }
}

/// What came before and after a refeed.
#[verifier::spinoff_prover]
proof fn lemma_refed_between(old: Option<SpecKeyPhase>, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer, new: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        olds_idle(old, s2.kp),
        olds_least(s2.kp, s2b.kp, now, s2.log),
        rx_logged(s2, s2b, d),
        qs_kp_glue(s2b, s3),
        qs_aead_close(s3, s3c, now),
        qs_kp_glue(s3c, new),
        ran_ok(new.log, new.tls),
    ensures
        olds_least(old, new.kp, now, new.log),
{
    lemma_glue_idle(s2b, s3);
    lemma_glue_idle(s3c, new);
    assert(s3c.kp == s3.kp && s3c.log == s3.log);
    assert(olds_idle(s2b.kp, new.kp));
    lemma_least_between(old, s2.kp, s2b.kp, new.kp, now, s2.log);
    assert(log_ext(s2.log, new.log)) by {
        reveal(rx_logged);
        reveal(crate::api_spec::qs_taken::rx_ext);
        crate::api_spec::qs_held::lemma_ext_trans(s2.log, s2b.log, s3.log);
        crate::api_spec::qs_held::lemma_ext_trans(s2.log, s3.log, new.log);
    }
    reveal(olds_least);
    if params_known(s2.log) {
        lemma_least_stays(s2.log, new);
    }
}

/// `receive` of a connection that opens 1-RTT packets.
#[verifier::spinoff_prover]
proof fn lemma_receive_open(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        ran_ok(new.log, new.tls),
        log_ext(old.log, new.log),
        old.h3s.conn.v_live(PacketKind::OneRtt),
        timed_well(old),
    ensures
        olds_least(old.kp, new.kp, now, new.log),
{
    lemma_olds_receive(old, d, path, now, r, new, ev);
    lemma_olds_less(old.kp, new.kp, now, old.h3s.conn.v_pto_spec(), least_pto(old.log));
    lemma_least_stays(old.log, new);
    reveal(olds_least);
}

/// ... and of one that opened none when the datagram came.
#[verifier::spinoff_prover]
proof fn lemma_receive_shut(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s: (SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s.0, s.1, s.2, s.3, s.4),
        ran_ok(new.log, new.tls),
        old.keys.len() == 3,
        !opens_1rtt(old.h3s.conn),
    ensures
        olds_least(old.kp, new.kp, now, new.log),
{
    hide(receive_mid_kp);
    hide(qs_kp_glue);
    hide(qs_aead_close);
    hide(qs_nn);
    hide(least_pto);
    hide(params_known);
    let (s1, s2, s2b, s3, s3c) = s;
    let refed = lemma_receive_steps(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_none(old, s1, d, path, now, r.conn);
    lemma_glue_idle(s1, s2);
    if refed {
        lemma_mid_well(s2);
        lemma_refed_least(s2, s2b, d, path, now, r.refeed);
        lemma_refed_between(old.kp, s2, s2b, s3, s3c, new, d, now);
    } else {
        lemma_unrefed(old.kp, s3, s3c, new, now);
    }
}

/// Without a refeed the steps are idle.
proof fn lemma_unrefed(a: Option<SpecKeyPhase>, s3: SpecQuicServer, s3c: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        olds_idle(a, s3.kp),
        qs_aead_close(s3, s3c, now),
        qs_kp_glue(s3c, new),
    ensures
        olds_least(a, new.kp, now, new.log),
{
    lemma_glue_idle(s3c, new);
    assert(s3c.kp == s3.kp);
    reveal(olds_least);
}

/// `receive`.
#[verifier::spinoff_prover]
pub proof fn lemma_least_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        old.keys.len() == 3,
        opens_1rtt(old.h3s.conn) ==> timed_well(old),
    ensures
        olds_least(old.kp, new.kp, now, new.log),
{
    hide(receive_mid_kp);
    assert(ran_ok(new.log, new.tls) && log_ext(old.log, new.log)) by {
        reveal(receive_step);
        reveal(crate::api_spec::qs_heard::log_by);
    }
    if opens_1rtt(old.h3s.conn) {
        lemma_receive_open(old, d, path, now, r, new, ev);
    } else {
        let s = lemma_receive_at(old, d, path, now, r, new, ev);
        lemma_receive_shut(old, d, path, now, r, new, ev, s);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_pump_least(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer,
    s: (SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        pump_mid_kp(old, now, r, new, s.0, s.1, s.2, s.3),
        ran_ok(new.log, new.tls),
    ensures
        olds_least(old.kp, new.kp, now, new.log),
{
    hide(pump_mid_kp);
    hide(qs_kp_glue);
    hide(qs_aead_close);
    hide(qs_nn);
    hide(least_pto);
    hide(params_known);
    let (s2, s2b, s3, s3c) = s;
    let refed = lemma_pump_steps(old, now, r, new, s2, s2b, s3, s3c);
    lemma_glue_idle(old, s2);
    if refed {
        let d = old.stash->Some_0.0;
        lemma_refed_least(s2, s2b, d, old.stash->Some_0.1, now, r.refeed);
        lemma_refed_between(old.kp, s2, s2b, s3, s3c, new, d, now);
    } else {
        lemma_glue_idle(s3c, new);
        reveal(olds_least);
    }
}

/// `pump_backlog`.
#[verifier::spinoff_prover]
pub proof fn lemma_least_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        olds_least(old.kp, new.kp, now, new.log),
{
    hide(pump_mid_kp);
    assert(ran_ok(new.log, new.tls)) by {
        reveal(pump_step);
    }
    let s = lemma_pump_at(old, now, r, new, ev, p);
    lemma_pump_least(old, now, r, new, s);
}

} // verus!
