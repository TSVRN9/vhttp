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
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_resp::{dgram_chain, dgram_moved, gap, lemma_end_before, lemma_end_ld, lemma_gap_cat, lemma_gap_path_cat, gap_path, pkt_end, pkt_moved, taken_facts};
use quic::datagram::PathId;
use quic::path::Paths;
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

// ---- recovery and the path table together (row mm-rec-paths) ---------------------------------------------------------------

/// Nothing but steps no frame decides, none of them starting a path, the table kept; or a gap.
pub open spec fn may_gap(o: LdRun, n: LdRun, a: Paths, t: Paths, hs: PathId, path: PathId) -> bool {
    (t == a && ld_idle(o, n) && gap_path(o, n, a, a, path)) || gap(o, n, a, t, hs, path)
}

/// Entry `e`, after the log `b`, took loss recovery's history from `o` to `n` and the path table from `a` to `t`, one packet at a
/// time (`ld_resp::pkt_end`): a packet taken on `path`, or a gap. `hs` is the handshake's path.
pub open spec fn entry_moved(o: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, e: TlsCall, now: u64, hs: PathId, path: PathId) -> bool {
    match e {
        TlsCall::Got { p, seen, .. } => pkt_end(o, n, a, t, hs, path, p, true, now, ack_tp_in(b.take(seen as int))),
        _ => may_gap(o, n, a, t, hs, path),
    }
}

/// The entries of `b` from the `i`th on, one after another.
#[verifier::opaque]
pub open spec fn log_ents(o: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId) -> bool
    decreases b.len(),
{
    if b.len() <= i {
        n == o && t == a
    } else {
        exists|m: LdRun, q: Paths| log_ents(o, m, a, q, b.drop_last(), i, now, hs, path) && #[trigger] entry_moved(m, n, q, t, b.drop_last(), b.last(), now, hs, path)
    }
}

/// The entries of `b` from the `i`th on took recovery and the path table from `(o, a)` to `(n, t)`, and a gap may end them.
#[verifier::opaque]
pub open spec fn log_moved(o: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId) -> bool {
    exists|m: LdRun, q: Paths| #[trigger] log_ents(o, m, a, q, b, i, now, hs, path) && may_gap(m, n, q, t, hs, path)
}

/// The call that took the log from `a` to `b`, its datagram received on `path`, left the connection `c` open: recovery and the
/// path table went on from `o`'s by those entries.
pub open spec fn conn_moved(o: SpecConn, c: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>, path: PathId) -> bool {
    c.v_phase_spec() is Open ==> log_moved(o.ld, c.ld, o.paths.paths, c.paths.paths, b, a.len(), c.v_now_spec(), o.hs.hs_path, path)
}

/// No entry.
pub proof fn lemma_moved_none(o: LdRun, a: Paths, b: Seq<TlsCall>, now: u64, hs: PathId, path: PathId)
    ensures
        log_moved(o, o, a, a, b, b.len(), now, hs, path),
{
    reveal(log_ents);
    reveal(log_moved);
    lemma_idle_refl(o);
    assert(log_ents(o, o, a, a, b, b.len(), now, hs, path));
    assert(may_gap(o, o, a, a, hs, path));
}

/// Two gaps are one.
pub proof fn lemma_may_cat(o: LdRun, m: LdRun, n: LdRun, a: Paths, q: Paths, t: Paths, hs: PathId, path: PathId)
    requires
        may_gap(o, m, a, q, hs, path),
        may_gap(m, n, q, t, hs, path),
    ensures
        may_gap(o, n, a, t, hs, path),
{
    lemma_idle_cat(o, m, n);
    if gap(o, m, a, q, hs, path) && gap(m, n, q, t, hs, path) {
        lemma_gap_cat(o, m, n, a, q, t, hs, path);
    } else {
        lemma_gap_path_cat(o, m, n, a, q, t, path);
    }
}

/// A gap after them.
pub proof fn lemma_moved_gap(o: LdRun, m: LdRun, n: LdRun, a: Paths, q: Paths, t: Paths, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId)
    requires
        log_moved(o, m, a, q, b, i, now, hs, path),
        may_gap(m, n, q, t, hs, path),
    ensures
        log_moved(o, n, a, t, b, i, now, hs, path),
{
    reveal(log_moved);
    let (x, y) = choose|x: LdRun, y: Paths| #[trigger] log_ents(o, x, a, y, b, i, now, hs, path) && may_gap(x, m, y, q, hs, path);
    lemma_may_cat(x, m, n, y, q, t, hs, path);
}

/// A gap before an entry is one with it.
proof fn lemma_entry_before(o: LdRun, m: LdRun, n: LdRun, a: Paths, q: Paths, t: Paths, b: Seq<TlsCall>, e: TlsCall, now: u64, hs: PathId, path: PathId)
    requires
        may_gap(o, m, a, q, hs, path),
        entry_moved(m, n, q, t, b, e, now, hs, path),
    ensures
        entry_moved(o, n, a, t, b, e, now, hs, path),
{
    match e {
        TlsCall::Got { p, seen, .. } => {
            let tp = ack_tp_in(b.take(seen as int));
            if gap(o, m, a, q, hs, path) {
                lemma_end_before(o, m, n, a, q, t, hs, path, p, true, now, tp);
            } else {
                reveal(pkt_end);
                let (x, y) = choose|x: LdRun, y: Paths| gap(m, x, q, y, hs, path) && #[trigger] pkt_moved(x, n, y, t, hs, path, p.kind, p.frames, now, tp) && taken_facts(t, hs, path, p);
                lemma_idle_cat(o, m, x);
                lemma_gap_path_cat(o, m, x, a, a, y, path);
                assert(gap(o, x, a, y, hs, path));
            }
        },
        _ => lemma_may_cat(o, m, n, a, q, t, hs, path),
    }
}

/// One more entry.
pub proof fn lemma_moved_push(o: LdRun, m: LdRun, n: LdRun, a: Paths, q: Paths, t: Paths, b: Seq<TlsCall>, e: TlsCall, i: nat, now: u64, hs: PathId, path: PathId)
    requires
        i <= b.len(),
        log_moved(o, m, a, q, b, i, now, hs, path),
        entry_moved(m, n, q, t, b, e, now, hs, path),
    ensures
        log_moved(o, n, a, t, b.push(e), i, now, hs, path),
{
    reveal(log_moved);
    let (x, y) = choose|x: LdRun, y: Paths| #[trigger] log_ents(o, x, a, y, b, i, now, hs, path) && may_gap(x, m, y, q, hs, path);
    lemma_entry_before(x, m, n, y, q, t, b, e, now, hs, path);
    let c = b.push(e);
    assert(c.drop_last() =~= b && c.last() == e);
    assert(entry_moved(x, n, y, t, c.drop_last(), c.last(), now, hs, path));
    assert(log_ents(o, n, a, t, c, i, now, hs, path)) by {
        reveal_with_fuel(log_ents, 1);
    }
    lemma_idle_refl(n);
    assert(may_gap(n, n, t, t, hs, path));
}

/// Entries of TLS's alone after them, and steps no frame decides.
pub proof fn lemma_moved_tls(o: LdRun, m: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, c: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId)
    requires
        i <= b.len() <= c.len(),
        c.take(b.len() as int) == b,
        forall|j: int| b.len() <= j < c.len() ==> !((#[trigger] c[j]) is Got),
        log_moved(o, m, a, t, b, i, now, hs, path),
        ld_idle(m, n),
        gap_path(m, n, t, t, path),
    ensures
        log_moved(o, n, a, t, c, i, now, hs, path),
    decreases c.len(),
{
    if c.len() == b.len() {
        assert(c =~= b);
        lemma_moved_gap(o, m, n, a, t, t, c, i, now, hs, path);
    } else {
        let d = c.drop_last();
        assert(d.take(b.len() as int) =~= b);
        assert forall|j: int| b.len() <= j < d.len() implies !((#[trigger] d[j]) is Got) by {
            assert(d[j] == c[j]);
        }
        lemma_moved_tls(o, m, n, a, t, b, d, i, now, hs, path);
        lemma_idle_refl(n);
        assert(!(c[c.len() - 1] is Got));
        assert(entry_moved(n, n, t, t, d, c.last(), now, hs, path));
        lemma_moved_push(o, n, n, a, t, t, d, c.last(), i, now, hs, path);
        assert(d.push(c.last()) =~= c);
    }
}

/// The entries up to `b`, then those after it.
pub proof fn lemma_moved_cat(o: LdRun, m: LdRun, n: LdRun, a: Paths, q: Paths, t: Paths, b: Seq<TlsCall>, c: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId)
    requires
        i <= b.len() <= c.len(),
        c.take(b.len() as int) == b,
        log_moved(o, m, a, q, b, i, now, hs, path),
        log_moved(m, n, q, t, c, b.len(), now, hs, path),
    ensures
        log_moved(o, n, a, t, c, i, now, hs, path),
    decreases c.len(),
{
    reveal(log_moved);
    let (x, y) = choose|x: LdRun, y: Paths| #[trigger] log_ents(m, x, q, y, c, b.len(), now, hs, path) && may_gap(x, n, y, t, hs, path);
    reveal_with_fuel(log_ents, 1);
    if c.len() == b.len() {
        assert(c =~= b);
        lemma_moved_gap(o, m, n, a, q, t, c, i, now, hs, path);
    } else {
        let d = c.drop_last();
        let (u, v) = choose|u: LdRun, v: Paths| log_ents(m, u, q, v, d, b.len(), now, hs, path) && #[trigger] entry_moved(u, x, v, y, d, c.last(), now, hs, path);
        assert(d.take(b.len() as int) =~= b);
        lemma_idle_refl(u);
        assert(may_gap(u, u, v, v, hs, path));
        assert(log_moved(m, u, q, v, d, b.len(), now, hs, path));
        lemma_moved_cat(o, m, u, a, q, v, b, d, i, now, hs, path);
        lemma_moved_push(o, u, x, a, v, y, d, c.last(), i, now, hs, path);
        assert(d.push(c.last()) =~= c);
        lemma_moved_gap(o, x, n, a, y, t, c, i, now, hs, path);
    }
}

/// The entries took loss recovery's history where `log_ran` says.
pub proof fn lemma_moved_ran(o: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId)
    requires
        log_moved(o, n, a, t, b, i, now, hs, path),
    ensures
        log_ran(o, n, b, i, now),
{
    reveal(log_moved);
    let (m, q) = choose|m: LdRun, q: Paths| #[trigger] log_ents(o, m, a, q, b, i, now, hs, path) && may_gap(m, n, q, t, hs, path);
    assert(ld_idle(m, n));
    lemma_ents_ran(o, m, a, q, b, i, now, hs, path);
    lemma_idle_refl(o);
    lemma_idle_refl(m);
    lemma_ran_idle(o, o, m, n, b, i, now);
}

proof fn lemma_ents_ran(o: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId)
    requires
        log_ents(o, n, a, t, b, i, now, hs, path),
    ensures
        log_ran(o, n, b, i, now),
    decreases b.len(),
{
    reveal_with_fuel(log_ents, 1);
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_idle_refl(o);
    } else {
        let c = b.drop_last();
        let (m, q) = choose|m: LdRun, q: Paths| log_ents(o, m, a, q, c, i, now, hs, path) && #[trigger] entry_moved(m, n, q, t, c, b.last(), now, hs, path);
        lemma_ents_ran(o, m, a, q, c, i, now, hs, path);
        match b.last() {
            TlsCall::Got { p, seen, .. } => {
                let x = lemma_end_ld(m, n, q, t, hs, path, p, now, ack_tp_in(c.take(seen as int)));
                lemma_idle_refl(o);
                lemma_ran_idle(o, o, m, x, c, i, now);
                assert(entry_ran(x, n, c, b.last(), now));
            },
            _ => {
                assert(ld_idle(m, n));
                assert(entry_ran(m, n, c, b.last(), now));
            },
        }
    }
}

/// One datagram's packets, entered after the log `al` (`lemma_ran_gots`), with the path table.
pub proof fn lemma_moved_gots(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, al: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>,
    o: LdRun, n: LdRun, a: Paths, t: Paths, now: u64, hs: PathId, path: PathId)
    requires
        dgram_moved(o, n, a, t, hs, path, ps, took, now, ack_tp_in(al)),
    ensures
        log_moved(o, n, a, t, got_run(top, cfg, tp, al, d, offs, gn, ps, took), al.len(), now, hs, path),
{
    reveal(dgram_moved);
    let (m, q) = choose|m: LdRun, q: Paths| #[trigger] dgram_chain(o, m, a, q, hs, path, ps, took, now, ack_tp_in(al)) && gap(m, n, q, t, hs, path);
    lemma_chain_gots(top, cfg, tp, al, d, offs, gn, ps, took, o, m, a, q, now, hs, path);
    lemma_moved_gap(o, m, n, a, q, t, got_run(top, cfg, tp, al, d, offs, gn, ps, took), al.len(), now, hs, path);
}

proof fn lemma_chain_gots(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, al: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>,
    o: LdRun, n: LdRun, a: Paths, t: Paths, now: u64, hs: PathId, path: PathId)
    requires
        dgram_chain(o, n, a, t, hs, path, ps, took, now, ack_tp_in(al)),
    ensures
        log_moved(o, n, a, t, got_run(top, cfg, tp, al, d, offs, gn, ps, took), al.len(), now, hs, path),
        got_run(top, cfg, tp, al, d, offs, gn, ps, took).len() >= al.len(),
        got_run(top, cfg, tp, al, d, offs, gn, ps, took).take(al.len() as int) == al,
    decreases took.len(),
{
    reveal_with_fuel(dgram_chain, 1);
    if took.len() == 0 {
        assert(al.take(al.len() as int) =~= al);
        lemma_moved_none(o, a, al, now, hs, path);
    } else {
        let (s, p) = (took.drop_last(), ps[took.len() - 1]);
        let g = got_run(top, cfg, tp, al, d, offs, gn, ps, s);
        let (m, q) = choose|m: LdRun, q: Paths| dgram_chain(o, m, a, q, hs, path, ps, s, now, ack_tp_in(al)) && #[trigger] pkt_end(m, n, q, t, hs, path, p, took.last(), now, ack_tp_in(al));
        lemma_chain_gots(top, cfg, tp, al, d, offs, gn, ps, s, o, m, a, q, now, hs, path);
        if took.last() {
            let e = got_entry(top, cfg, tp, al, d, offs[took.len() - 1], gn, p);
            assert(g.take(al.len() as int) == al);
            assert(entry_moved(m, n, q, t, g, e, now, hs, path));
            lemma_moved_push(o, m, n, a, q, t, g, e, al.len(), now, hs, path);
            assert(g.push(e).take(al.len() as int) =~= g.take(al.len() as int));
        } else {
            assert(gap(m, n, q, t, hs, path)) by {
                reveal(pkt_end);
            }
            lemma_moved_gap(o, m, n, a, q, t, g, al.len(), now, hs, path);
        }
    }
}

/// A datagram of which nothing was processed, by any parameters: no entry, and at most a gap.
pub proof fn lemma_moved_dropped(o: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp)
    requires
        dgram_moved(o, n, a, t, hs, path, ps, took, now, tp),
        !took.contains(true),
    ensures
        log_moved(o, n, a, t, b, b.len(), now, hs, path),
{
    reveal(dgram_moved);
    let (m, q) = choose|m: LdRun, q: Paths| #[trigger] dgram_chain(o, m, a, q, hs, path, ps, took, now, tp) && gap(m, n, q, t, hs, path);
    lemma_chain_dropped(o, m, a, q, b, hs, path, ps, took, now, tp);
    lemma_moved_gap(o, m, n, a, q, t, b, b.len(), now, hs, path);
}

proof fn lemma_chain_dropped(o: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp)
    requires
        dgram_chain(o, n, a, t, hs, path, ps, took, now, tp),
        !took.contains(true),
    ensures
        log_moved(o, n, a, t, b, b.len(), now, hs, path),
    decreases took.len(),
{
    reveal_with_fuel(dgram_chain, 1);
    if took.len() == 0 {
        lemma_moved_none(o, a, b, now, hs, path);
    } else {
        let (s, i) = (took.drop_last(), took.len() - 1);
        let (m, q) = choose|m: LdRun, q: Paths| dgram_chain(o, m, a, q, hs, path, ps, s, now, tp) && #[trigger] pkt_end(m, n, q, t, hs, path, ps[i], took.last(), now, tp);
        assert(!took.last()) by {
            assert(took.contains(took[i]));
        }
        assert(!s.contains(true)) by {
            if s.contains(true) {
                let j = choose|j: int| 0 <= j < s.len() && s[j] == true;
                assert(took[j] == true);
            }
        }
        lemma_chain_dropped(o, m, a, q, b, hs, path, ps, s, now, tp);
        assert(gap(m, n, q, t, hs, path)) by {
            reveal(pkt_end);
        }
        lemma_moved_gap(o, m, n, a, q, t, b, b.len(), now, hs, path);
    }
}

/// An entry that took both took loss recovery's history as `entry_ran` says.
pub proof fn lemma_entry_moved_ran(o: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, e: TlsCall, now: u64, hs: PathId, path: PathId)
    requires
        entry_moved(o, n, a, t, b, e, now, hs, path),
    ensures
        entry_ran(o, n, b, e, now),
{
    if let TlsCall::Got { p, seen, .. } = e {
        let tp = ack_tp_in(b.take(seen as int));
        let x = lemma_end_ld(o, n, a, t, hs, path, p, now, tp);
        let none = Seq::<(PacketKind, SpecFrame)>::empty();
        let fs = of_kind(p.kind, p.frames);
        lemma_frames_nil(o, x, none, now, tp);
        lemma_frames_cat(o, x, n, none, fs, now, tp);
        assert(none + fs =~= fs);
    }
}

/// The states the entries passed through (`log_moved`): `ts[k]`, recovery's history and the path table before entry `i + k`; a gap
/// after the last of them ends at `(n, t)`. Each history is one `log_ran` allows where it stands.
pub proof fn lemma_moved_states(o: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId) -> (ts: Seq<(LdRun, Paths)>)
    requires
        i <= b.len(),
        log_moved(o, n, a, t, b, i, now, hs, path),
    ensures
        ts.len() == b.len() - i + 1,
        ts[0] == (o, a),
        may_gap(ts.last().0, n, ts.last().1, t, hs, path),
        forall|k: int| 0 <= k < b.len() - i ==> entry_moved(ts[k].0, (#[trigger] ts[k + 1]).0, ts[k].1, ts[k + 1].1, b.take(i + k), b[i + k], now, hs, path),
        forall|k: int| 0 <= k < b.len() - i ==> entry_ran(ts[k].0, (#[trigger] ts[k + 1]).0, b.take(i + k), b[i + k], now),
        forall|k: int| 0 <= k < ts.len() ==> log_ran(o, (#[trigger] ts[k]).0, b.take(i + k), i, now),
{
    reveal(log_moved);
    let (m, q) = choose|m: LdRun, q: Paths| #[trigger] log_ents(o, m, a, q, b, i, now, hs, path) && may_gap(m, n, q, t, hs, path);
    let ts = lemma_ents_states(o, m, a, q, b, i, now, hs, path);
    assert forall|k: int| 0 <= k < b.len() - i implies entry_ran(ts[k].0, (#[trigger] ts[k + 1]).0, b.take(i + k), b[i + k], now) by {
        lemma_entry_moved_ran(ts[k].0, ts[k + 1].0, ts[k].1, ts[k + 1].1, b.take(i + k), b[i + k], now, hs, path);
    }
    ts
}

proof fn lemma_ents_states(o: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId) -> (ts: Seq<(LdRun, Paths)>)
    requires
        i <= b.len(),
        log_ents(o, n, a, t, b, i, now, hs, path),
    ensures
        ts.len() == b.len() - i + 1,
        ts[0] == (o, a),
        ts.last() == (n, t),
        forall|k: int| 0 <= k < b.len() - i ==> entry_moved(ts[k].0, (#[trigger] ts[k + 1]).0, ts[k].1, ts[k + 1].1, b.take(i + k), b[i + k], now, hs, path),
        forall|k: int| 0 <= k < ts.len() ==> log_ran(o, (#[trigger] ts[k]).0, b.take(i + k), i, now),
    decreases b.len(),
{
    reveal_with_fuel(log_ents, 1);
    lemma_ents_ran(o, n, a, t, b, i, now, hs, path);
    if b.len() == i {
        assert(b.take(i as int) =~= b);
        seq![(o, a)]
    } else {
        let c = b.drop_last();
        let (m, q) = choose|m: LdRun, q: Paths| log_ents(o, m, a, q, c, i, now, hs, path) && #[trigger] entry_moved(m, n, q, t, c, b.last(), now, hs, path);
        let r = lemma_ents_states(o, m, a, q, c, i, now, hs, path);
        let ts = r.push((n, t));
        assert forall|k: int| 0 <= k < b.len() - i implies entry_moved(ts[k].0, (#[trigger] ts[k + 1]).0, ts[k].1, ts[k + 1].1, b.take(i + k), b[i + k], now, hs, path) by {
            if k + 1 < r.len() {
                assert(ts[k + 1] == r[k + 1] && ts[k] == r[k]);
                assert(c.take(i + k) =~= b.take(i + k) && c[i + k] == b[i + k]);
                assert(entry_moved(r[k].0, r[k + 1].0, r[k].1, r[k + 1].1, c.take(i + k), c[i + k], now, hs, path));
            } else {
                assert(ts[k] == r.last() && ts[k + 1] == (n, t));
                assert(b.take(i + k) =~= c);
            }
        }
        assert forall|k: int| 0 <= k < ts.len() implies log_ran(o, (#[trigger] ts[k]).0, b.take(i + k), i, now) by {
            if k < r.len() {
                assert(ts[k] == r[k]);
                assert(c.take(i + k) =~= b.take(i + k));
            } else {
                assert(b.take(i + k) =~= b);
            }
        }
        ts
    }
}

} // verus!
