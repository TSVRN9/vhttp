//! D1 for TLS and for refused packets (docs/master-theorem.md): what a connection's log says they closed it for (`tls_broke`,
//! `refused_in`) is a violation in the acts of the life whose log it is (`broken`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fed::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::master::handshake::*;
use crate::master::*;
use crate::theorem::*;
use quic::codes::*;
use quic::payload::PacketKind;
use quic::reassembly::{lemma_received_push, rfc_received};
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_ensures::v_report_code;
use quictls::api_spec::qs_fed::level_left;
use quictls::api_spec::qs_tls::*;
use quictls::api_spec::tls_broke::*;
use quictls::glue::{level_kind, TlsCall};
use quictls::why_known::refused_in;
use tls::client_hello::rfc_ch_fields;
use tls::codes::ALERT_UNEXPECTED_MESSAGE;
use tls::config::SpecCertChain;
use tls::flight::{Level, SpecTlsEvent};
use tls::handshake::rfc_next_message;
use tls::rfc8446_run::params_in;
use tls::rfc_scope::*;
use tls::server::*;

verus! {

// ---- TLS's codes are QUIC's --------------------------------------------------------------------------------------------

/// One message's alerts are converted codes, 0x0100 to 0x01ff.
#[verifier::spinoff_prover]
proof fn lemma_msg_small(cfg: Seq<SpecCertChain>, s: SpecServerHs, m: Seq<u8>, rand: Seq<u8>, e: u64)
    requires
        rfc_server_msg_abort(cfg, s, m, rand, e),
    ensures
        e <= 0x1ff,
{
    hide(rfc_ch_fields);
}

/// The bytes buffered are refused with a small code, or for those after their first message.
#[verifier::spinoff_prover]
proof fn lemma_bytes_first(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, level: Level, rand: Seq<u8>, e: u64) -> (n: SpecServerHs)
    requires
        rfc_server_bytes_abort(cfg, tp, s, level, rand, e),
    ensures
        e <= 0x1ff || rfc_server_bytes_abort(cfg, tp, n, level, rand, e) && spec_rank(n.phase) < spec_rank(s.phase),
{
    hide(spec_step);
    hide(rfc_server_msg_abort);
    let (l, ty) = rfc_tls13_server_awaits(s.phase)->0;
    let buf = spec_reader(s, level);
    if e <= 0x1ff {
        s
    } else {
        let n = rfc_next_message(buf, ty)->Ok_0->0;
        let s1 = spec_with_reader(s, level, buf.skip(n as int));
        let m = buf.take(n as int);
        if rfc_server_msg_abort(cfg, s1, m, rand, e) {
            lemma_msg_small(cfg, s1, m, rand, e);
        }
        lemma_step_facts(cfg, tp, s1, m, rand);
        spec_step(cfg, tp, s1, m, rand)->Ok_0.0
    }
}

proof fn lemma_bytes_small(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, level: Level, rand: Seq<u8>, e: u64)
    requires
        rfc_server_bytes_abort(cfg, tp, s, level, rand, e),
    ensures
        e <= 0x1ff,
    decreases spec_rank(s.phase),
{
    hide(rfc_server_bytes_abort);
    let n = lemma_bytes_first(cfg, tp, s, level, rand, e);
    if e > 0x1ff {
        lemma_bytes_small(cfg, tp, n, level, rand, e);
    }
}

/// A run of TLS that has not stopped has not failed, and one that has stopped, with a code of QUIC's.
proof fn lemma_stop_small(cfg: Seq<SpecCertChain>, tp: Seq<u8>, x: Seq<TlsCall>)
    ensures
        ({
            let (s, _, stop) = tls_fold(cfg, tp, x);
            &&& stop is None ==> !(s.phase is Failed)
            &&& stop matches Some(e) ==> e <= 0x1ff
        }),
    decreases x.len(),
{
    hide(spec_on_crypto);
    if x.len() > 0 {
        let a = x.drop_last();
        lemma_stop_small(cfg, tp, a);
        let (s, _, stop) = tls_fold(cfg, tp, a);
        if let TlsCall::Fed { level, data, rand, .. } = x.last() {
            if stop is None {
                lemma_ok_not_failed(cfg, tp, s, level, data, rand);
                theorem_tls_err_in_scope(cfg, tp, s, level, data, rand);
                if let Err(e) = spec_on_crypto(cfg, tp, s, level, data, rand).1 {
                    reveal(rfc_server_abort);
                    if !(e == ALERT_UNEXPECTED_MESSAGE) {
                        lemma_bytes_small(cfg, tp, spec_with_reader(s, level, spec_reader(s, level) + data), level, rand, e);
                    }
                }
            }
        }
    }
}

// ---- bytes left behind -------------------------------------------------------------------------------------------------

/// An offset received is in a chunk.
pub proof fn lemma_in_chunk(x: Seq<(nat, Seq<u8>)>, p: nat) -> (i: int)
    requires
        rfc_received(x).contains_key(p),
    ensures
        0 <= i < x.len() && x[i].0 <= p < x[i].0 + x[i].1.len(),
    decreases x.len(),
{
    let q = x.drop_last();
    lemma_received_push(q, x.last().0, x.last().1);
    assert(q.push(x.last()) =~= x);
    if x.last().0 <= p < x.last().0 + x.last().1.len() {
        x.len() - 1
    } else {
        lemma_in_chunk(q, p)
    }
}

/// An event with a level's secrets is found.
proof fn lemma_secrets_some(ev: Seq<SpecTlsEvent>, lv: Level, i: int)
    requires
        0 <= i < ev.len(),
        spec_secrets_level(ev[i], lv),
    ensures
        secrets(ev, lv) is Some,
    decreases ev.len(),
{
    if i < ev.len() - 1 {
        lemma_secrets_some(ev.drop_last(), lv, i);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_left_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>, lv: Level)
    requires
        norm(raw(h, a)) == norm(y),
        lv is Initial || lv is Handshake,
        left_unread(cfg.chains, l.tp, y, lv),
    ensures
        left_behind(h, cfg, l, a),
{
    hide(spec_on_crypto);
    reveal(level_left);
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), y);
    let (x, k) = (raw(h, a), kind_at(lv));
    let ev = tls(h, cfg, l, a).1;
    if lv is Initial {
        let i = choose|i: int| 0 <= i < ev.len() && spec_secrets_level(#[trigger] ev[i], Level::Handshake);
        lemma_secrets_some(ev, Level::Handshake, i);
    }
    if spec_reader(tls_fold(cfg.chains, l.tp, y).0, lv).len() == 0 {
        lemma_crypto_norm(x, k);
        lemma_crypto_norm(y, k);
        lemma_read_norm(x, lv);
        lemma_read_norm(y, lv);
        lemma_crypto_raw(h, a, k);
        lemma_read_raw(h, a, lv);
        let n = read_of(y, lv).len();
        let p = choose|p: nat| p >= n && #[trigger] rfc_received(got_crypto(y, k)).contains_key(p);
        let i = lemma_in_chunk(got_crypto(y, k), p);
        assert(crypto_past(h, a, k, n));
    }
}

// ---- the parameters ----------------------------------------------------------------------------------------------------

pub proof fn lemma_params_are(ev: Seq<SpecTlsEvent>)
    ensures
        peer_params(ev) == params_in(ev),
    decreases ev.len(),
{
    if ev.len() > 0 {
        lemma_params_are(ev.drop_last());
    }
}

/// The Source Connection ID of the first packet, in the log and in the acts.
pub proof fn lemma_scid_first(h: Seq<Ev>, a: Seq<Act>, y: Seq<TlsCall>)
    requires
        norm(raw(h, a)) == norm(y),
        y.len() > 1,
        y[0] is Born,
        kept(y[1]),
        y[1] is Got || y[1] is Bad,
        a.len() > 0,
        kept(raw1(h, a[0])),
    ensures
        first_scid(a) == scid_of(y),
{
    let x = raw(h, a);
    assert(y.take(1).drop_last() =~= Seq::empty());
    assert(!kept(y[0]));
    lemma_norm_here(y, 1);
    lemma_norm_len(x);
    lemma_norm_len(y);
    assert(y.take(1).last() == y[0]);
    assert(count(y.take(1).drop_last()) == 0);
    assert(count(y.take(1)) == 0);
    assert(x[0] == raw1(h, a[0]));
    lemma_norm_here(x, 0);
}

// ---- both ----------------------------------------------------------------------------------------------------------------

/// What TLS broke in the log is broken in the acts.
#[verifier::spinoff_prover]
pub proof fn lemma_tls_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>, c: u64)
    requires
        norm(raw(h, a)) == norm(y),
        first_scid(a) == scid_of(y),
        tls_broke(cfg.chains, l.tp, y, scid_of(y), c),
    ensures
        broken(h, cfg, l, a, false, c),
{
    hide(spec_on_crypto);
    reveal(tls_broke);
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), y);
    lemma_params_are(tls(h, cfg, l, a).1);
    if tls_fold(cfg.chains, l.tp, y).2 matches Some(e) && c == v_report_code(e) {
        lemma_stop_small(cfg.chains, l.tp, y);
    } else if left_unread(cfg.chains, l.tp, y, Level::Initial) && c == PROTOCOL_VIOLATION {
        lemma_left_judged(h, cfg, l, a, y, Level::Initial);
    } else if left_unread(cfg.chains, l.tp, y, Level::Handshake) && c == PROTOCOL_VIOLATION {
        lemma_left_judged(h, cfg, l, a, y, Level::Handshake);
    }
}

/// A packet the log refused is one the acts refused.
#[verifier::spinoff_prover]
pub proof fn lemma_refused_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>, c: u64)
    requires
        norm(raw(h, a)) == norm(y),
        refused_in(y, c),
        c != KEY_UPDATE_ERROR,
    ensures
        broken(h, cfg, l, a, false, c),
{
    hide(tls);
    let i = choose|i: int| 0 <= i < y.len() && (#[trigger] y[i] matches TlsCall::Bad { code: x, .. } && x == c);
    let m = lemma_twin(y, raw(h, a), i);
    assert(raw(h, a)[m] == raw1(h, a[m]));
    assert(a[m] matches Act::Refused { code, .. } && code == c);
}

} // verus!
