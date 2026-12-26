//! What the packets entered in the log made loss recovery do (RFC 9002 A.7, master clauses B7 and B8): over one datagram its
//! history takes the ACK frames of exactly the packets entered, in their order, each under the client's transport
//! parameters as TLS had answered with them when the datagram was taken up.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_taken::*;
use super::qs_tls::*;
use crate::glue::TlsCall;
use quic::api::recovery::AckTp;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::renewed;
use quic::datagram::SpecPlain;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::spec_ms_to_us;
use quic::payload::PacketKind;
use quic::tp::SpecTp;
#[cfg(verus_keep_ghost)]
use quic::tp::{rfc_transport_params, spec_default_tp};
use tls::config::SpecCertChain;
#[cfg(verus_keep_ghost)]
use tls::rfc8446_run::params_in;

verus! {

/// The client's transport parameters by the log: those TLS answered with, or RFC 9000 §18.2's defaults before.
pub open spec fn tp_in(log: Seq<TlsCall>) -> SpecTp {
    match params_in(answers(log)) {
        Some(b) => match rfc_transport_params(b, true) {
            Ok(t) => t,
            Err(_) => spec_default_tp(),
        },
        None => spec_default_tp(),
    }
}

/// What an ACK Delay is read by after the log `log`: the client's ack_delay_exponent and max_ack_delay.
#[verifier::opaque]
pub open spec fn ack_tp_in(log: Seq<TlsCall>) -> AckTp {
    AckTp { mad: spec_ms_to_us(tp_in(log).max_ack_delay), exp: tp_in(log).ack_delay_exponent }
}

/// A packet was entered in the log between `a` and `b`.
#[verifier::opaque]
pub open spec fn got_new(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    exists|i: int| a.len() <= i < b.len() && (#[trigger] b[i]) is Got
}

/// Entry `e`, after the log `b`, took loss recovery's history from `o` to `n`: a packet taken did its frames' steps, at the
/// datagram's time `now`; no other entry did any but those no frame decides.
pub open spec fn entry_ran(o: LdRun, n: LdRun, b: Seq<TlsCall>, e: TlsCall, now: u64) -> bool {
    match e {
        TlsCall::Got { p, seen, .. } => ld_frames(o, n, of_kind(p.kind, p.frames), now, ack_tp_in(b.take(seen as int))),
        _ => ld_idle(o, n),
    }
}

/// The entries of `b` from the `i`th on took the history from `o` to `n`.
#[verifier::opaque]
pub open spec fn log_ran(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64) -> bool
    decreases b.len(),
{
    if b.len() <= i {
        ld_idle(o, n)
    } else {
        exists|m: LdRun| log_ran(o, m, b.drop_last(), i, now) && #[trigger] entry_ran(m, n, b.drop_last(), b.last(), now)
    }
}

/// The call that took the log from `a` to `b` left the connection `c` open: its history went on from `o` by those entries.
pub open spec fn conn_ran(o: LdRun, c: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    c.v_phase_spec() is Open ==> log_ran(o, c.ld, b, a.len(), c.v_now_spec()) && (c.rs is Some && got_new(a, b) ==> renewed(
        c.ld,
        o.steps.len() as int,
    )) && (c.rs is Some && !got_new(a, b) ==> !renewed(c.ld, o.steps.len() as int))
}

/// The history goes on by a log's entries.
pub proof fn lemma_ran_grew(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
    ensures
        n.grew(o),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        quic::api_spec::ld_after::lemma_idle_grew(o, n);
    } else {
        let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), i, now) && #[trigger] entry_ran(m, n, b.drop_last(), b.last(), now);
        lemma_ran_grew(o, m, b.drop_last(), i, now);
        match b.last() {
            TlsCall::Got { p, seen, .. } => quic::api_spec::ld_after::lemma_frames_grew(m, n, of_kind(p.kind, p.frames), now, ack_tp_in(
                b.drop_last().take(seen as int),
            )),
            _ => quic::api_spec::ld_after::lemma_idle_grew(m, n),
        }
        quic::api_spec::ld_run::lemma_grew_trans(o, m, n);
    }
}

/// The connection reads ACK Delays by the parameters of its log.
pub open spec fn tp_logged(c: SpecConn, log: Seq<TlsCall>) -> bool {
    c.v_phase_spec() is Open ==> c.v_peer_ack_tp_spec() == ack_tp_in(log)
}

/// No entry.
pub proof fn lemma_ran_none(o: LdRun, n: LdRun, b: Seq<TlsCall>, now: u64)
    requires
        ld_idle(o, n),
    ensures
        log_ran(o, n, b, b.len(), now),
        !got_new(b, b),
{
    reveal(got_new);
    reveal(log_ran);
}

/// Steps of no frame at either end.
pub proof fn lemma_ran_idle(o: LdRun, a: LdRun, m: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        ld_idle(o, a),
        log_ran(a, m, b, i, now),
        ld_idle(m, n),
    ensures
        log_ran(o, n, b, i, now),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_idle_cat(o, a, m);
        lemma_idle_cat(o, m, n);
    } else {
        let (c, e) = (b.drop_last(), b.last());
        let x = choose|x: LdRun| log_ran(a, x, c, i, now) && #[trigger] entry_ran(x, m, c, e, now);
        lemma_idle_refl(x);
        lemma_ran_idle(o, a, x, x, c, i, now);
        match e {
            TlsCall::Got { p, seen, .. } => {
                lemma_frames_idle(x, m, n, of_kind(p.kind, p.frames), now, ack_tp_in(c.take(seen as int)));
            },
            _ => {
                lemma_idle_cat(x, m, n);
            },
        }
        assert(entry_ran(x, n, c, e, now));
    }
}

/// The entries up to `b`, then those after it.
pub proof fn lemma_ran_cat(o: LdRun, m: LdRun, n: LdRun, b: Seq<TlsCall>, c: Seq<TlsCall>, i: nat, now: u64)
    requires
        i <= b.len() <= c.len(),
        c.take(b.len() as int) == b,
        log_ran(o, m, b, i, now),
        log_ran(m, n, c, b.len(), now),
    ensures
        log_ran(o, n, c, i, now),
    decreases c.len(),
{
    if c.len() == b.len() {
        assert(c =~= b);
        assert(ld_idle(m, n)) by {
            reveal(log_ran);
        }
        lemma_idle_refl(o);
        lemma_ran_idle(o, o, m, n, b, i, now);
    } else {
        reveal_with_fuel(log_ran, 1);
        let x = choose|x: LdRun| log_ran(m, x, c.drop_last(), b.len(), now) && #[trigger] entry_ran(x, n, c.drop_last(), c.last(), now);
        assert(c.drop_last().take(b.len() as int) =~= b);
        lemma_ran_cat(o, m, x, b, c.drop_last(), i, now);
    }
}

/// One datagram's packets, entered after the log `a` (`got_run`).
pub proof fn lemma_ran_gots(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>, o: LdRun,
    n: LdRun, now: u64)
    requires
        ld_frames(o, n, taken_kinds(ps, took), now, ack_tp_in(a)),
    ensures
        log_ran(o, n, got_run(top, cfg, tp, a, d, gn, ps, took), a.len(), now),
        got_run(top, cfg, tp, a, d, gn, ps, took).len() >= a.len(),
        got_run(top, cfg, tp, a, d, gn, ps, took).take(a.len() as int) == a,
    decreases took.len(),
{
    if took.len() == 0 {
        assert(a.take(a.len() as int) =~= a);
        assert(ld_idle(o, n)) by {
            reveal(ld_frames);
        }
        lemma_ran_none(o, n, a, now);
    } else {
        let (t, p) = (took.drop_last(), ps[took.len() - 1]);
        let g = got_run(top, cfg, tp, a, d, gn, ps, t);
        if took.last() {
            let m = lemma_frames_split(o, n, taken_kinds(ps, t), of_kind(p.kind, p.frames), now, ack_tp_in(a));
            lemma_ran_gots(top, cfg, tp, a, d, gn, ps, t, o, m, now);
            let e = got_entry(top, cfg, tp, a, d, gn, p);
            let b = g.push(e);
            assert(b.drop_last() =~= g);
            assert(b.take(a.len() as int) =~= g.take(a.len() as int));
            assert(b.last() == e && b.drop_last() == g);
            assert(entry_ran(m, n, g, e, now)) by {
                assert(g.take(a.len() as int) == a);
            }
            assert(entry_ran(m, n, b.drop_last(), b.last(), now));
            assert(log_ran(o, n, b, a.len(), now)) by {
                reveal_with_fuel(log_ran, 1);
            }
        } else {
            lemma_ran_gots(top, cfg, tp, a, d, gn, ps, t, o, n, now);
        }
    }
}

/// Over the entries of a log no PTO expires, and the backoff is reset by ACKs just when they acknowledge a packet in flight.
pub proof fn lemma_ran_paired(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        ld_ok(n),
        log_ran(o, n, b, i, now),
    ensures
        paired(o, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_paired_idle(o, n);
    } else {
        let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), i, now) && #[trigger] entry_ran(m, n, b.drop_last(), b.last(), now);
        match b.last() {
            TlsCall::Got { p, seen, .. } => {
                let xs = of_kind(p.kind, p.frames);
                let tp = ack_tp_in(b.drop_last().take(seen as int));
                quic::api_spec::ld_after::lemma_frames_grew(m, n, xs, now, tp);
                quic::api_spec::ld_run::lemma_grew_refl(m);
                quic::api_spec::ld_after::lemma_before(m, m, n);
                lemma_paired_frames(m, n, xs, now, tp);
            },
            _ => {
                quic::api_spec::ld_after::lemma_idle_grew(m, n);
                quic::api_spec::ld_run::lemma_grew_refl(m);
                quic::api_spec::ld_after::lemma_before(m, m, n);
                lemma_paired_idle(m, n);
            },
        }
        lemma_ran_paired(o, m, b.drop_last(), i, now);
        lemma_paired_trans(o, m, n);
    }
}

} // verus!
