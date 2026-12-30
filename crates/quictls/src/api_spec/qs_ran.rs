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

/// Entry `e`, after the log `b`, was the last packet taken: it did the steps of its frames, or of the first few of them, as it may have ended the
/// connection.
pub open spec fn entry_cut(o: LdRun, n: LdRun, b: Seq<TlsCall>, e: TlsCall, now: u64) -> bool {
    match e {
        TlsCall::Got { p, seen, .. } => ld_upto(o, n, of_kind(p.kind, p.frames), now, ack_tp_in(b.take(seen as int))),
        _ => false,
    }
}

/// No entry of `b` from the `i`th on is a packet taken.
pub open spec fn none_got(b: Seq<TlsCall>, i: int) -> bool {
    forall|k: int| i <= k < b.len() ==> !((#[trigger] b[k]) is Got)
}

/// The history after a last entry `j` that was cut, or after them all.
pub open spec fn cut_at(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64, j: int, m: LdRun) -> bool {
    &&& i <= j <= b.len()
    &&& log_ran(o, m, b.take(j), i, now)
    &&& if j == b.len() { ld_idle(m, n) } else { entry_cut(m, n, b.take(j), b[j], now) && none_got(b, j + 1) }
}

/// The entries of `b` from the `i`th on took the history from `o` to `n`, the last packet among them perhaps with the first few of its frames
/// alone: so of a call that ended the connection.
#[verifier::opaque]
pub open spec fn log_cut(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64) -> bool {
    exists|j: int, m: LdRun| #[trigger] cut_at(o, n, b, i, now, j, m)
}

/// The call that took the log from `a` to `b` ended the connection `o`, which then is `c`: its history went on by those entries.
#[verifier::opaque]
pub open spec fn conn_cut(o: SpecConn, c: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    o.v_phase_spec() is Open && !(c.v_phase_spec() is Open) ==> log_cut(o.ld, c.ld, b, a.len(), c.v_now_spec())
}

/// All of them with all their frames.
pub proof fn lemma_cut_ran(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        i <= b.len(),
        log_ran(o, n, b, i, now),
    ensures
        log_cut(o, n, b, i, now),
{
    assert(b.take(b.len() as int) =~= b);
    lemma_idle_refl(n);
    assert(cut_at(o, n, b, i, now, b.len() as int, n));
    reveal(log_cut);
}

/// Steps of no frame after them, and entries that are no packets taken.
pub proof fn lemma_cut_tail(o: LdRun, m: LdRun, n: LdRun, b: Seq<TlsCall>, c: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_cut(o, m, b, i, now),
        ld_idle(m, n),
        b.len() <= c.len(),
        c.take(b.len() as int) == b,
        none_got(c, b.len() as int),
    ensures
        log_cut(o, n, c, i, now),
{
    reveal(log_cut);
    let (j, x) = choose|j: int, x: LdRun| #[trigger] cut_at(o, m, b, i, now, j, x);
    if j < b.len() {
        assert(c.take(j) =~= b.take(j) && c[j] == b[j]);
        assert(none_got(c, j + 1)) by {
            assert forall|k: int| j + 1 <= k < c.len() implies !((#[trigger] c[k]) is Got) by {
                if k < b.len() {
                    assert(c[k] == b[k]);
                }
            }
        }
        if let TlsCall::Got { p, seen, .. } = b[j] {
            lemma_idle_refl(x);
            lemma_upto_idle(x, x, m, n, of_kind(p.kind, p.frames), now, ack_tp_in(b.take(j).take(seen as int)));
        }
        assert(cut_at(o, n, c, i, now, j, x));
    } else {
        assert(b.take(j) =~= b);
        lemma_idle_cat(x, m, n);
        lemma_idle_refl(o);
        lemma_ran_idle(o, o, x, n, b, i, now);
        lemma_ran_gotless(o, n, b, c, i, now);
        lemma_cut_ran(o, n, c, i, now);
    }
}

/// Entries that are no packets taken take no step.
pub proof fn lemma_ran_gotless(o: LdRun, n: LdRun, b: Seq<TlsCall>, c: Seq<TlsCall>, i: nat, now: u64)
    requires
        i <= b.len() <= c.len(),
        log_ran(o, n, b, i, now),
        c.take(b.len() as int) == b,
        none_got(c, b.len() as int),
    ensures
        log_ran(o, n, c, i, now),
    decreases c.len(),
{
    if b.len() == c.len() {
        assert(b =~= c);
    } else {
        let d = c.drop_last();
        assert(d.take(b.len() as int) =~= b);
        assert(none_got(d, b.len() as int)) by {
            assert forall|k: int| b.len() <= k < d.len() implies !((#[trigger] d[k]) is Got) by {
                assert(d[k] == c[k]);
            }
        }
        lemma_ran_gotless(o, n, b, d, i, now);
        lemma_idle_refl(n);
        assert(!(c[c.len() - 1] is Got));
        assert(entry_ran(n, n, d, c.last(), now));
        reveal_with_fuel(log_ran, 1);
    }
}

/// The entries up to `b` in full, then those after it.
pub proof fn lemma_cut_cat(o: LdRun, m: LdRun, n: LdRun, b: Seq<TlsCall>, c: Seq<TlsCall>, i: nat, now: u64)
    requires
        i <= b.len() <= c.len(),
        c.take(b.len() as int) == b,
        log_ran(o, m, b, i, now),
        log_cut(m, n, c, b.len(), now),
    ensures
        log_cut(o, n, c, i, now),
{
    reveal(log_cut);
    let (j, x) = choose|j: int, x: LdRun| #[trigger] cut_at(m, n, c, b.len(), now, j, x);
    assert(c.take(j).take(b.len() as int) =~= b);
    lemma_ran_cat(o, m, x, b, c.take(j), i, now);
    assert(cut_at(o, n, c, i, now, j, x));
}

/// One datagram's packets, entered after the log `a`, up to the one that ended the connection.
pub proof fn lemma_cut_gots(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>, o: LdRun,
    n: LdRun, now: u64)
    requires
        kinds_upto(o, n, ps, took, now, ack_tp_in(a)),
    ensures
        log_cut(o, n, got_run(top, cfg, tp, a, d, offs, gn, ps, took), a.len(), now),
    decreases took.len(),
{
    reveal_with_fuel(kinds_upto, 1);
    if took.len() == 0 {
        lemma_ran_none(o, n, a, now);
        lemma_cut_ran(o, n, a, a.len(), now);
    } else {
        let (t, p) = (took.drop_last(), ps[took.len() - 1]);
        let g = got_run(top, cfg, tp, a, d, offs, gn, ps, t);
        if took.last() {
            let m = choose|m: LdRun| #[trigger] ld_frames(o, m, taken_kinds(ps, t), now, ack_tp_in(a)) && ld_upto(m, n, of_kind(p.kind, p.frames), now, ack_tp_in(a));
            lemma_ran_gots(top, cfg, tp, a, d, offs, gn, ps, t, o, m, now);
            let e = got_entry(top, cfg, tp, a, d, offs[took.len() - 1], gn, p);
            let b = g.push(e);
            let j = g.len() as int;
            assert(b.take(j) =~= g && b[j] == e);
            assert(entry_cut(m, n, g, e, now)) by {
                assert(g.take(a.len() as int) == a);
            }
            assert(cut_at(o, n, b, a.len(), now, j, m));
            reveal(log_cut);
        } else {
            lemma_cut_gots(top, cfg, tp, a, d, offs, gn, ps, t, o, n, now);
        }
    }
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
pub proof fn lemma_ran_gots(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>, o: LdRun,
    n: LdRun, now: u64)
    requires
        ld_frames(o, n, taken_kinds(ps, took), now, ack_tp_in(a)),
    ensures
        log_ran(o, n, got_run(top, cfg, tp, a, d, offs, gn, ps, took), a.len(), now),
        got_run(top, cfg, tp, a, d, offs, gn, ps, took).len() >= a.len(),
        got_run(top, cfg, tp, a, d, offs, gn, ps, took).take(a.len() as int) == a,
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
        let g = got_run(top, cfg, tp, a, d, offs, gn, ps, t);
        if took.last() {
            let m = lemma_frames_split(o, n, taken_kinds(ps, t), of_kind(p.kind, p.frames), now, ack_tp_in(a));
            lemma_ran_gots(top, cfg, tp, a, d, offs, gn, ps, t, o, m, now);
            let e = got_entry(top, cfg, tp, a, d, offs[took.len() - 1], gn, p);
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
            lemma_ran_gots(top, cfg, tp, a, d, offs, gn, ps, t, o, n, now);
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
