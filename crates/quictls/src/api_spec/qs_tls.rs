//! What the connection's TLS log says of the whole handshake (RFC 8446, RFC 9001 §4): the CRYPTO bytes TLS was given are the
//! client's streams as its CRYPTO frames carried them, what TLS answered is the RFC's handshake on those streams
//! (`tls::whole::hs_whole`), whatever pieces they came in, and what the connection queued to send and the keys it installed
//! are those answers, each at its own level.
//!
//! `told` is part of `qs_inv`, so a caller of `QuicServerApi` has it of every connection between any two calls.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::qs_held::*;
use crate::api_spec::qs_view::*;
use crate::glue::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::reassembly::{frames_grown, lemma_carries_next, rfc_carries, rfc_prefix, rfc_received};
#[allow(unused_imports)]
use tls::config::SpecCertChain;
use tls::api_spec::SpecTls;
use tls::flight::{Level, SpecTlsEvent};
#[cfg(verus_keep_ghost)]
use tls::rfc8446_run::{lemma_params_cat, lemma_wire_params, params_in};
#[cfg(verus_keep_ghost)]
use tls::rfc8446::{wire_events, wire_rx};
use tls::rfc8446::SpecHsWire;
use tls::server::*;
use tls::whole::*;

verus! {

/// The bytes TLS was given at level `l`, in order.
pub open spec fn read_of(log: Seq<TlsCall>, l: Level) -> Seq<u8>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        read_of(log.drop_last(), l) + match log.last() {
            TlsCall::Fed { level, data, .. } if level == l => data,
            _ => Seq::empty(),
        }
    }
}

/// Everything TLS answered, in order: a refused call answers nothing (its alert closes the connection).
pub open spec fn answers(log: Seq<TlsCall>) -> Seq<SpecTlsEvent>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        answers(log.drop_last()) + match log.last() {
            TlsCall::Fed { out: Some(evs), .. } => evs,
            _ => Seq::empty(),
        }
    }
}

/// The bytes the events send at level `k`: their `Send` events' data there, in order.
pub open spec fn tls_sent(dv: Seq<SpecTlsEvent>, k: PacketKind) -> Seq<u8>
    decreases dv.len(),
{
    if dv.len() == 0 {
        Seq::empty()
    } else {
        tls_sent(dv.drop_last(), k) + match dv.last() {
            SpecTlsEvent::Send { level, data } if level_kind(level) == k => data,
            _ => Seq::empty(),
        }
    }
}

/// A TLS run the log records: the first `n` calls, none refused, leave TLS at `s` under the draw `rand`.
pub struct TlsRun {
    pub n: nat,
    pub s: SpecServerHs,
    pub rand: Seq<u8>,
}

/// The answers are the RFC's handshake on the client's streams. While TLS has not failed, on all of them, and `s` is its
/// state; once it has, on what it had before the call it refused.
pub open spec fn ran_by(log: Seq<TlsCall>, t: SpecTls, r: TlsRun) -> bool {
    &&& r.n <= log.len()
    &&& hs_ran(
        t.cfg,
        t.tp,
        r.s,
        read_of(log.take(r.n as int), Level::Initial),
        read_of(log.take(r.n as int), Level::Handshake),
        r.rand,
        answers(log),
    )
    &&& !(t.hs.phase is Failed) ==> r.s == t.hs && r.n == log.len()
}

/// RFC 8446's server run over the logged calls, each with its bytes and its own draw: the state, all it answered, and the
/// alert that stopped it, if one did.
pub open spec fn tls_fold(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>) -> (
    SpecServerHs,
    Seq<SpecTlsEvent>,
    Option<u64>,
)
    decreases log.len(),
{
    if log.len() == 0 {
        (hs_start(), Seq::empty(), None)
    } else {
        let (s, evs, stop) = tls_fold(cfg, tp, log.drop_last());
        match log.last() {
            TlsCall::Fed { level, data, rand, .. } if stop is None => match spec_on_crypto(cfg, tp, s, level, data, rand) {
                (n, Ok(e)) => (n, evs + e, None),
                (n, Err(c)) => (n, evs, Some(c)),
            },
            _ => (s, evs, stop),
        }
    }
}

/// TLS is where the calls bring it, and answered what they give.
pub open spec fn fold_ok(log: Seq<TlsCall>, t: SpecTls) -> bool {
    let (s, evs, stop) = tls_fold(t.cfg, t.tp, log);
    s == t.hs && evs == answers(log) && (stop is Some) == (s.phase is Failed)
}

/// The client's transport parameters on TLS's record are those it answered with, and there are none until it did.
pub open spec fn params_ok(log: Seq<TlsCall>, t: SpecTls) -> bool {
    t.wire.peer_tp == params_in(answers(log))
}

/// At each entry, not only the last, TLS had answered with what the calls up to there give.
#[verifier::opaque]
pub open spec fn answered(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i <= log.len() ==> tls_fold(cfg, tp, #[trigger] log.take(i)).1 == answers(log.take(i))
}

#[verifier::opaque]
pub open spec fn ran_ok(log: Seq<TlsCall>, t: SpecTls) -> bool {
    &&& exists|r: TlsRun| #[trigger] ran_by(log, t, r)
    &&& fold_ok(log, t)
    &&& params_ok(log, t)
    &&& answered(t.cfg, t.tp, log)
    &&& record_ok(answers(log), t)
    // The 1-RTT bytes it was given, until a call is refused: the connection's read offset there is their count (`qsg_rx_ok`).
    &&& t.wire.out is Alert || t.wire.rx_1 == read_of(log, Level::OneRtt)
}

/// TLS's record of what it sent is the messages it answered with, at each level (`v_tls_sent` ties the CRYPTO frames to the record),
/// and it holds an alert only if a call was refused.
pub open spec fn record_ok(evs: Seq<SpecTlsEvent>, t: SpecTls) -> bool {
    &&& t.wire.tx_i == tls_sent(evs, PacketKind::Initial)
    &&& t.wire.tx_h == tls_sent(evs, PacketKind::Handshake)
    &&& t.wire.out is Alert ==> t.hs.phase is Failed
}

/// The record grows by the messages of the events answered.
proof fn lemma_wire_sent(w: SpecHsWire, evs: Seq<SpecTlsEvent>)
    ensures
        wire_events(w, evs).tx_i == w.tx_i + tls_sent(evs, PacketKind::Initial),
        wire_events(w, evs).tx_h == w.tx_h + tls_sent(evs, PacketKind::Handshake),
        wire_events(w, evs).out is Alert ==> w.out is Alert,
    decreases evs.len(),
{
    if evs.len() == 0 {
        assert(w.tx_i + tls_sent(evs, PacketKind::Initial) =~= w.tx_i);
        assert(w.tx_h + tls_sent(evs, PacketKind::Handshake) =~= w.tx_h);
    } else {
        let v = wire_events(w, evs.drop_last());
        lemma_wire_sent(w, evs.drop_last());
        assert(wire_events(w, evs).tx_i =~= w.tx_i + tls_sent(evs, PacketKind::Initial));
        assert(wire_events(w, evs).tx_h =~= w.tx_h + tls_sent(evs, PacketKind::Handshake));
    }
}

/// `record_ok` over a call.
#[verifier::spinoff_prover]
proof fn lemma_record_fed(evs: Seq<SpecTlsEvent>, t: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        record_ok(evs, t),
    ensures
        record_ok(evs + (match spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand).1 {
            Ok(e) => e,
            Err(_) => Seq::empty(),
        }), tls::api_spec::tls_next(t, l, data, rand)),
{
    hide(spec_drain);
    hide(spec_step);
    let (n, res) = spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand);
    match res {
        Ok(e) => {
            lemma_ok_not_failed(t.cfg, t.tp, t.hs, l, data, rand);
            lemma_wire_sent(wire_rx(t.wire, l, data, rand), e);
            lemma_sent_cat(evs, e, PacketKind::Initial);
            lemma_sent_cat(evs, e, PacketKind::Handshake);
        },
        Err(_) => {
            lemma_refused_failed(t, l, data, rand);
            assert(evs + Seq::<SpecTlsEvent>::empty() =~= evs);
        },
    }
}

/// The 1-RTT bytes on the record, over a call.
proof fn lemma_one_fed(t: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    ensures
        ({
            let w = tls::api_spec::tls_next(t, l, data, rand).wire;
            w.out is Alert || !(t.wire.out is Alert) && w.rx_1 == if l is OneRtt { t.wire.rx_1 + data } else { t.wire.rx_1 }
        }),
{
    hide(spec_on_crypto);
    if !(t.wire.out is Alert) {
        tls::rfc8446_run::lemma_next_rx(t, l, data, rand);
    }
}

proof fn lemma_answered_none(cfg: Seq<SpecCertChain>, tp: Seq<u8>)
    ensures
        answered(cfg, tp, Seq::empty()),
{
    reveal(answered);
    assert forall|i: int| 0 <= i <= 0 implies tls_fold(cfg, tp, #[trigger] Seq::<TlsCall>::empty().take(i)).1 == answers(Seq::<TlsCall>::empty().take(i)) by {
        assert(Seq::<TlsCall>::empty().take(i).len() == 0);
    }
}

proof fn lemma_answered_push(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, e: TlsCall)
    requires
        answered(cfg, tp, log),
        tls_fold(cfg, tp, log.push(e)).1 == answers(log.push(e)),
    ensures
        answered(cfg, tp, log.push(e)),
{
    reveal(answered);
    let b = log.push(e);
    assert forall|i: int| 0 <= i <= b.len() implies tls_fold(cfg, tp, #[trigger] b.take(i)).1 == answers(b.take(i)) by {
        if i <= log.len() {
            assert(b.take(i) =~= log.take(i));
        } else {
            assert(b.take(i) =~= b);
        }
    }
}

/// What TLS had answered with after the first `i` entries.
pub proof fn lemma_answered_at(log: Seq<TlsCall>, t: SpecTls, i: int)
    requires
        ran_ok(log, t),
        0 <= i <= log.len(),
    ensures
        tls_fold(t.cfg, t.tp, log.take(i)).1 == answers(log.take(i)),
{
    reveal(ran_ok);
    reveal(answered);
}

/// The bytes TLS was given are the client's CRYPTO streams, from their first byte: at their offsets in the CRYPTO frames that
/// arrived at that level. While open, all that was read (`fed_i`, `fed_h`); `gl`, `gap`: read at `gl` and not yet given.
#[verifier::opaque]
pub open spec fn arrived_ok(c: SpecConn, log: Seq<TlsCall>, fed_i: u64, fed_h: u64, gl: Level, gap: Seq<u8>) -> bool {
    &&& rfc_carries(
        c.v_crypto_frames(PacketKind::Initial),
        read_of(log, Level::Initial) + if gl is Initial { gap } else { Seq::empty() },
    )
    &&& rfc_carries(
        c.v_crypto_frames(PacketKind::Handshake),
        read_of(log, Level::Handshake) + if gl is Handshake { gap } else { Seq::empty() },
    )
    // TLS refuses any byte here (RFC 9001 §8.3), and the byte it refuses is the client's.
    &&& rfc_carries(
        c.v_crypto_frames(PacketKind::OneRtt),
        read_of(log, Level::OneRtt) + if gl is OneRtt { gap } else { Seq::empty() },
    )
    &&& c.v_phase_spec() is Open ==> {
        &&& fed_i == read_of(log, Level::Initial).len() + if gl is Initial { gap.len() } else { 0 }
        &&& fed_h == read_of(log, Level::Handshake).len() + if gl is Handshake { gap.len() } else { 0 }
    }
}

/// Of the events `evs`: at each level the connection queued their bytes from the first on, and all of them while it is open
/// and the level live. A closed connection queues nothing more, and a discarded level has no keys left (RFC 9001 §4.9).
#[verifier::opaque]
pub open spec fn wrote_ok(c: SpecConn, evs: Seq<SpecTlsEvent>) -> bool {
    forall|k: PacketKind| !(k is OneRtt) ==> {
        &&& (#[trigger] c.v_crypto_written_spec(k)).is_prefix_of(tls_sent(evs, k))
        &&& c.v_phase_spec() is Open && c.v_live(k) ==> c.v_crypto_written_spec(k) == tls_sent(evs, k)
    }
}

/// Every key installed is from secrets TLS answered with, at its level.
#[verifier::opaque]
pub open spec fn installs_told(log: Seq<TlsCall>, evs: Seq<SpecTlsEvent>) -> bool {
    forall|i: int, l: Level| #[trigger] installs(log, i, l) ==> evs.contains(
        SpecTlsEvent::Secrets { level: l, client: log[i]->client, server: log[i]->server },
    )
}

/// The handshake is complete at the connection, so 1-RTT packets are opened (RFC 9001 §5.7), only once TLS answered
/// `Complete`: it verified the client's Finished.
#[verifier::opaque]
pub open spec fn done_told(c: SpecConn, evs: Seq<SpecTlsEvent>) -> bool {
    c.v_live(PacketKind::OneRtt) ==> evs.contains(SpecTlsEvent::Complete)
}

/// The other way: once `Complete` was carried out the connection has its handshake behind it for good, also where TLS refused a message
/// since: the Handshake keys do not come back (RFC 9001 §4.9.2).
#[verifier::opaque]
pub open spec fn done_stays(c: SpecConn, evs: Seq<SpecTlsEvent>) -> bool {
    evs.contains(SpecTlsEvent::Complete) ==> c.v_live(PacketKind::OneRtt)
}

/// `told`, with the last answers after the first `m` events not yet carried out, and `gap` read at `gl` and not yet given
/// to TLS.
pub open spec fn told_upto(v: SpecQuicServer, gl: Level, gap: Seq<u8>, m: int) -> bool {
    &&& 0 <= m <= answers(v.log).len()
    &&& ran_ok(v.log, v.tls)
    &&& arrived_ok(v.h3s.conn, v.log, v.fed_i, v.fed_h, gl, gap)
    &&& wrote_ok(v.h3s.conn, answers(v.log).take(m))
    &&& installs_told(v.log, answers(v.log))
    &&& done_told(v.h3s.conn, answers(v.log))
    &&& done_stays(v.h3s.conn, answers(v.log).take(m))
}

/// The connection's handshake is the RFC's on the bytes the client sent.
pub open spec fn told(v: SpecQuicServer) -> bool {
    told_upto(v, Level::Initial, Seq::empty(), answers(v.log).len() as int)
}

/// TLS's last answers are `dv`, and the first `i` of them carried out.
pub open spec fn told_at(v: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int) -> bool {
    let m = answers(v.log).len() - dv.len();
    &&& m >= 0
    &&& forall|j: int| 0 <= j < dv.len() ==> answers(v.log)[m + j] == #[trigger] dv[j]
    &&& told_upto(v, Level::Initial, Seq::empty(), m + i)
}

/// The event at `i` carried out.
pub proof fn lemma_told_next(o: SpecQuicServer, n: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int)
    requires
        told_at(o, dv, i),
        n.log == o.log,
        told_upto(n, Level::Initial, Seq::empty(), answers(o.log).len() - dv.len() + i + 1),
    ensures
        told_at(n, dv, i + 1),
{
    hide(told_upto);
    assert(answers(o.log).len() - dv.len() + i + 1 == answers(o.log).len() - dv.len() + (i + 1));
}

/// All of them carried out.
pub proof fn lemma_told_end(v: SpecQuicServer, dv: Seq<SpecTlsEvent>)
    requires
        told_at(v, dv, dv.len() as int),
    ensures
        told(v),
{
}

/// The `Secrets` event at `i` carried out: its keys installed.
pub proof fn lemma_told_install(o: SpecQuicServer, n: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int, l: Level,
    client: Seq<u8>, server: Seq<u8>)
    requires
        told_at(o, dv, i),
        0 <= i < dv.len(),
        dv[i] == (SpecTlsEvent::Secrets { level: l, client, server }),
        n.log == o.log.push(TlsCall::Installed { level: l, client, server }),
        n.tls == o.tls,
        n.fed_i == o.fed_i,
        n.fed_h == o.fed_h,
        n.h3s.conn == o.h3s.conn,
    ensures
        told_at(n, dv, i + 1),
{
    let m = answers(o.log).len() - dv.len();
    assert(answers(o.log)[m + i] == dv[i]);
    let e = TlsCall::Installed { level: l, client, server };
    lemma_told_logged(o.log, e, o.tls);
    lemma_told_entry(o, n, e, Level::Initial, Seq::empty(), m + i);
    lemma_told_other(n, m + i);
}

/// The `Secrets` event at `i` is among what TLS's run over the log gave.
pub proof fn lemma_told_gave(v: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int, l: Level, client: Seq<u8>, server: Seq<u8>)
    requires
        told_at(v, dv, i),
        0 <= i < dv.len(),
        dv[i] == (SpecTlsEvent::Secrets { level: l, client, server }),
    ensures
        super::qs_acts::gave(v.tls.cfg, v.tls.tp, v.log, l, client, server),
{
    reveal(super::qs_acts::gave);
    reveal(ran_ok);
    let m = answers(v.log).len() - dv.len();
    assert(answers(v.log)[m + i] == dv[i]);
}

/// A key change is logged, and nothing else moves.
pub proof fn lemma_told_change(o: SpecQuicServer, n: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int, lower: Level)
    requires
        told_at(o, dv, i),
        n == (SpecQuicServer { log: o.log.push(TlsCall::KeyChange { lower, unread: 0 }), ..o }),
    ensures
        told_at(n, dv, i),
{
    lemma_told_log(o, n, dv, i, TlsCall::KeyChange { lower, unread: 0 });
}

/// An entry that is neither a call of TLS nor an install changes nothing of what TLS told.
pub proof fn lemma_told_log(o: SpecQuicServer, n: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int, e: TlsCall)
    requires
        told_at(o, dv, i),
        e is KeyChange || e is Sent,
        n == (SpecQuicServer { log: o.log.push(e), ..o }),
    ensures
        told_at(n, dv, i),
{
    lemma_told_logged(o.log, e, o.tls);
    lemma_told_entry(o, n, e, Level::Initial, Seq::empty(), answers(o.log).len() - dv.len() + i);
}

/// No byte read and not given: at any level.
pub proof fn lemma_gap_none(v: SpecQuicServer, l: Level, gap: Seq<u8>, m: int)
    requires
        told_upto(v, l, gap, m),
        gap.len() == 0,
    ensures
        told_upto(v, Level::Initial, Seq::empty(), m),
{
    reveal(arrived_ok);
    assert(gap =~= Seq::<u8>::empty());
}

// ---- the log grows ---------------------------------------------------------------------------------------------------

pub proof fn lemma_sent_cat(a: Seq<SpecTlsEvent>, b: Seq<SpecTlsEvent>, k: PacketKind)
    ensures
        tls_sent(a + b, k) == tls_sent(a, k) + tls_sent(b, k),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(tls_sent(a, k) + tls_sent(b, k) =~= tls_sent(a, k));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_sent_cat(a, b.drop_last(), k);
        let x = match b.last() {
            SpecTlsEvent::Send { level, data } if level_kind(level) == k => data,
            _ => Seq::empty(),
        };
        assert(tls_sent(a, k) + tls_sent(b.drop_last(), k) + x =~= tls_sent(a, k) + (tls_sent(b.drop_last(), k) + x));
    }
}

/// ... and the log still tells TLS's state.
#[verifier::spinoff_prover]
proof fn lemma_logged_ran(log: Seq<TlsCall>, e: TlsCall, t: SpecTls)
    requires
        !(e is Fed),
        ran_ok(log, t),
        answers(log.push(e)) == answers(log),
        forall|l: Level| #[trigger] read_of(log.push(e), l) == read_of(log, l),
    ensures
        ran_ok(log.push(e), t),
{
    let b = log.push(e);
    assert(b.drop_last() =~= log);
    reveal(ran_ok);
    assert(fold_ok(b, t));
    lemma_answered_push(t.cfg, t.tp, log, e);
    let r = choose|r: TlsRun| #[trigger] ran_by(log, t, r);
    assert(b.take(r.n as int) =~= log.take(r.n as int));
    if t.hs.phase is Failed {
        assert(ran_by(b, t, r));
    } else {
        assert(b.take(b.len() as int) =~= b);
        assert(log.take(log.len() as int) =~= log);
        assert(ran_by(b, t, TlsRun { n: b.len(), ..r }));
    }
}

/// An entry that is no call.
pub proof fn lemma_told_logged(log: Seq<TlsCall>, e: TlsCall, t: SpecTls)
    requires
        !(e is Fed),
    ensures
        forall|l: Level| #[trigger] read_of(log.push(e), l) == read_of(log, l),
        answers(log.push(e)) == answers(log),
        ran_ok(log, t) ==> ran_ok(log.push(e), t),
{
    let b = log.push(e);
    assert(b.drop_last() =~= log);
    assert forall|l: Level| #[trigger] read_of(b, l) == read_of(log, l) by {
        assert(read_of(log, l) + Seq::<u8>::empty() =~= read_of(log, l));
    }
    assert(answers(log) + Seq::<SpecTlsEvent>::empty() =~= answers(log));
    if ran_ok(log, t) {
        lemma_logged_ran(log, e, t);
    }
}

/// `fold_ok` over a call. A call after a refusal is refused again, and changes nothing.
#[verifier::spinoff_prover]
proof fn lemma_fold_fed(log: Seq<TlsCall>, t: SpecTls, l: Level, cur: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        fold_ok(log, t),
        data.len() > 0,
    ensures
        ({
            let (n, res) = spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand);
            fold_ok(log.push(fed_entry(l, cur, data, rand, res)), SpecTls { hs: n, ..t })
        }),
{
    hide(spec_drain);
    hide(spec_step);
    let (n, res) = spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand);
    let b = log.push(fed_entry(l, cur, data, rand, res));
    assert(b.drop_last() =~= log);
    match res {
        Ok(_) => lemma_ok_not_failed(t.cfg, t.tp, t.hs, l, data, rand),
        Err(_) => {
            lemma_refused_failed(t, l, data, rand);
            assert(answers(log) + Seq::<SpecTlsEvent>::empty() =~= answers(log));
        },
    }
}

/// `params_ok` over a call.
#[verifier::spinoff_prover]
proof fn lemma_params_fed(log: Seq<TlsCall>, t: SpecTls, l: Level, cur: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        params_ok(log, t),
        !(t.wire.out is Alert),
    ensures
        ({
            let (_, res) = spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand);
            params_ok(log.push(fed_entry(l, cur, data, rand, res)), tls::api_spec::tls_next(t, l, data, rand))
        }),
{
    hide(spec_drain);
    hide(spec_step);
    let (_, res) = spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand);
    let b = log.push(fed_entry(l, cur, data, rand, res));
    assert(b.drop_last() =~= log);
    match res {
        Ok(evs) => {
            lemma_ok_not_failed(t.cfg, t.tp, t.hs, l, data, rand);
            lemma_params_cat(answers(log), evs);
            lemma_wire_params(tls::rfc8446::wire_rx(t.wire, l, data, rand), evs);
        },
        Err(_) => {
            assert(answers(log) + Seq::<SpecTlsEvent>::empty() =~= answers(log));
        },
    }
}

/// The call that gives TLS `data` at `l`, answered as TLS answers.
pub proof fn lemma_ran_fed(log: Seq<TlsCall>, t: SpecTls, l: Level, cur: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        ran_ok(log, t),
        !(t.wire.out is Alert),
        data.len() > 0,
    ensures
        ({
            let (n, res) = spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand);
            let e = fed_entry(l, cur, data, rand, res);
            let b = log.push(e);
            &&& ran_ok(b, tls::api_spec::tls_next(t, l, data, rand))
            &&& forall|k: Level| #[trigger] read_of(b, k) == read_of(log, k) + (if k == l { data } else { Seq::empty() })
            &&& answers(b) == answers(log) + (match res {
                Ok(evs) => evs,
                Err(_) => Seq::empty(),
            })
        }),
{
    hide(spec_drain);
    hide(spec_step);
    hide(hs_whole);
    let (n, res) = spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand);
    let e = fed_entry(l, cur, data, rand, res);
    let b = log.push(e);
    let t1 = tls::api_spec::tls_next(t, l, data, rand);
    assert(b.drop_last() =~= log);
    assert(b.take(b.len() as int) =~= b);
    assert(log.take(log.len() as int) =~= log);
    reveal(ran_ok);
    lemma_fold_fed(log, t, l, cur, data, rand);
    lemma_params_fed(log, t, l, cur, data, rand);
    lemma_record_fed(answers(log), t, l, data, rand);
    lemma_one_fed(t, l, data, rand);
    assert(read_of(log, Level::OneRtt) + Seq::<u8>::empty() =~= read_of(log, Level::OneRtt));
    lemma_answered_push(t.cfg, t.tp, log, e);
    let r = choose|r: TlsRun| #[trigger] ran_by(log, t, r);
    match res {
        Ok(evs) => {
            assert(!(t.hs.phase is Failed));
            assert(!(l is OneRtt));
            let (ci, ch) = (read_of(log, Level::Initial), read_of(log, Level::Handshake));
            theorem_hs_whole_step(t.cfg, t.tp, t.hs, ci, ch, r.rand, answers(log), l, data, rand);
            assert(ci + Seq::<u8>::empty() =~= ci && ch + Seq::<u8>::empty() =~= ch);
            assert(ran_by(b, t1, TlsRun { n: b.len(), s: n, rand: hs_draw(t.hs, r.rand, rand) }));
        },
        Err(c) => {
            assert(answers(log) + Seq::<SpecTlsEvent>::empty() =~= answers(log));
            lemma_refused_failed(t, l, data, rand);
            assert(b.take(r.n as int) =~= log.take(r.n as int));
            assert(ran_by(b, t1, r));
        },
    }
}

/// The log's entry of a call answered with `res`.
pub open spec fn fed_entry(l: Level, cur: Level, data: Seq<u8>, rand: Seq<u8>, res: Result<Seq<SpecTlsEvent>, u64>) -> TlsCall {
    TlsCall::Fed {
        level: l,
        current: cur,
        data,
        rand,
        out: match res {
            Ok(evs) => Some(evs),
            Err(_) => None,
        },
    }
}

/// A refused call leaves TLS failed.
proof fn lemma_refused_failed(t: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand).1 is Err,
    ensures
        spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand).0.phase is Failed,
{
    theorem_err_failed(t.cfg, t.tp, t.hs, l, data, rand);
}

// ---- the connection moves ---------------------------------------------------------------------------------------------

/// More frames arrive: what TLS was given stays the start of the streams.
pub proof fn lemma_arrived_kept(o: SpecConn, c: SpecConn, log: Seq<TlsCall>, fi: u64, fh: u64, gl: Level, gap: Seq<u8>)
    requires
        arrived_ok(o, log, fi, fh, gl, gap),
        c.v_frames_kept_in(o),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
    ensures
        arrived_ok(c, log, fi, fh, gl, gap),
{
    reveal(arrived_ok);
    lemma_frames_kept(c, o, PacketKind::Initial);
    lemma_frames_kept(c, o, PacketKind::Handshake);
    lemma_frames_kept(c, o, PacketKind::OneRtt);
    let e = Seq::<u8>::empty();
    let si = read_of(log, Level::Initial) + if gl is Initial { gap } else { e };
    let sh = read_of(log, Level::Handshake) + if gl is Handshake { gap } else { e };
    lemma_carries_grown(o.v_crypto_frames(PacketKind::Initial), c.v_crypto_frames(PacketKind::Initial), si);
    lemma_carries_grown(o.v_crypto_frames(PacketKind::Handshake), c.v_crypto_frames(PacketKind::Handshake), sh);
    let s1 = read_of(log, Level::OneRtt) + if gl is OneRtt { gap } else { e };
    lemma_carries_grown(o.v_crypto_frames(PacketKind::OneRtt), c.v_crypto_frames(PacketKind::OneRtt), s1);
}

proof fn lemma_carries_grown(o: Seq<(nat, Seq<u8>)>, n: Seq<(nat, Seq<u8>)>, s: Seq<u8>)
    requires
        rfc_carries(o, s),
        frames_grown(o, n),
    ensures
        rfc_carries(n, s),
{
    let e = Seq::<u8>::empty();
    assert(rfc_prefix(rfc_received(o), s.len()).subrange(s.len() as int, s.len() as int) =~= e);
    lemma_carries_next(o, n, s, e);
}

/// `v_frames_kept_in` at a level.
pub proof fn lemma_frames_kept(c: SpecConn, o: SpecConn, k: PacketKind)
    requires
        c.v_frames_kept_in(o),
    ensures
        frames_grown(o.v_crypto_frames(k), c.v_crypto_frames(k)),
{
    unfold::lemma_unfold_v_frames_kept_in(c, o);
    unfold::lemma_unfold_v_crypto_frames(c, k);
    unfold::lemma_unfold_v_crypto_frames(o, k);
    unfold::lemma_unfold_v_crx_spec(c, k);
    unfold::lemma_unfold_v_crx_spec(o, k);
}

/// Nothing queued, and no level live again.
pub proof fn lemma_wrote_kept(o: SpecConn, c: SpecConn, evs: Seq<SpecTlsEvent>)
    requires
        wrote_ok(o, evs),
        c.v_written_same(o),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.v_live(PacketKind::Initial) ==> o.v_live(PacketKind::Initial),
        c.v_live(PacketKind::Handshake) ==> o.v_live(PacketKind::Handshake),
    ensures
        wrote_ok(c, evs),
{
    reveal(wrote_ok);
    unfold::lemma_unfold_v_written_same(c, o);
    assert forall|k: PacketKind| !(k is OneRtt) implies {
        &&& (#[trigger] c.v_crypto_written_spec(k)).is_prefix_of(tls_sent(evs, k))
        &&& c.v_phase_spec() is Open && c.v_live(k) ==> c.v_crypto_written_spec(k) == tls_sent(evs, k)
    } by {
        unfold::lemma_unfold_v_crypto_written_spec(c, k);
        unfold::lemma_unfold_v_crypto_written_spec(o, k);
        assert(o.v_crypto_written_spec(k).is_prefix_of(tls_sent(evs, k)));
    }
}

/// `told_upto` over a step of the connection that keeps its CRYPTO state (`v_crypto_kept_bg`'s clauses) and nothing else of
/// the glue that `told` reads.
pub proof fn lemma_told_kept(o: SpecQuicServer, n: SpecQuicServer, gl: Level, gap: Seq<u8>, m: int)
    requires
        told_upto(o, gl, gap, m),
        n.log == o.log,
        n.tls == o.tls,
        n.fed_i == o.fed_i,
        n.fed_h == o.fed_h,
        n.h3s.conn.v_frames_kept_in(o.h3s.conn),
        n.h3s.conn.v_written_same(o.h3s.conn),
        n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open,
        n.h3s.conn.v_live(PacketKind::Initial) ==> o.h3s.conn.v_live(PacketKind::Initial),
        n.h3s.conn.v_live(PacketKind::Handshake) ==> o.h3s.conn.v_live(PacketKind::Handshake),
        n.h3s.conn.v_live(PacketKind::OneRtt) ==> o.h3s.conn.v_live(PacketKind::OneRtt) || answers(o.log).contains(SpecTlsEvent::Complete),
        o.h3s.conn.v_live(PacketKind::OneRtt) ==> n.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        told_upto(n, gl, gap, m),
{
    reveal(done_told);
    reveal(done_stays);
    lemma_arrived_kept(o.h3s.conn, n.h3s.conn, o.log, o.fed_i, o.fed_h, gl, gap);
    lemma_wrote_kept(o.h3s.conn, n.h3s.conn, answers(o.log).take(m));
}

/// Another entry, which is no call; an install only of secrets TLS answered with.
pub proof fn lemma_told_entry(o: SpecQuicServer, n: SpecQuicServer, e: TlsCall, gl: Level, gap: Seq<u8>, m: int)
    requires
        told_upto(o, gl, gap, m),
        !(e is Fed),
        n.log == o.log.push(e),
        n.tls == o.tls,
        n.fed_i == o.fed_i,
        n.fed_h == o.fed_h,
        n.h3s.conn == o.h3s.conn,
        e matches TlsCall::Installed { level, client, server } ==> answers(o.log).contains(
            SpecTlsEvent::Secrets { level, client, server },
        ),
    ensures
        told_upto(n, gl, gap, m),
{
    lemma_told_logged(o.log, e, o.tls);
    reveal(arrived_ok);
    reveal(installs_told);
    let evs = answers(o.log);
    assert(answers(n.log) =~= evs);
    assert forall|i: int, l: Level| #[trigger] installs(n.log, i, l) implies evs.contains(
        SpecTlsEvent::Secrets { level: l, client: n.log[i]->client, server: n.log[i]->server },
    ) by {
        if i < o.log.len() {
            assert(n.log[i] == o.log[i]);
            assert(installs(o.log, i, l));
        }
    }
}

/// The `Send` event `m` queued.
pub proof fn lemma_told_sent(o: SpecQuicServer, n: SpecQuicServer, l: Level, data: Seq<u8>, m: int)
    requires
        told_upto(o, Level::Initial, Seq::empty(), m),
        m < answers(o.log).len(),
        answers(o.log)[m] == (SpecTlsEvent::Send { level: l, data }),
        n.log == o.log,
        n.tls == o.tls,
        n.fed_i == o.fed_i,
        n.fed_h == o.fed_h,
        n.h3s.conn.v_frames_kept_in(o.h3s.conn),
        n.h3s.conn.v_phase_spec() is Open,
        o.h3s.conn.v_phase_spec() is Open,
        n.h3s.conn.live == o.h3s.conn.live,
        n.h3s.conn.v_crypto_written_spec(level_kind(l)) == if o.h3s.conn.v_live(level_kind(l)) {
            o.h3s.conn.v_crypto_written_spec(level_kind(l)) + data
        } else {
            o.h3s.conn.v_crypto_written_spec(level_kind(l))
        },
        forall|j: PacketKind| j != level_kind(l) ==> #[trigger] n.h3s.conn.v_crypto_written_spec(j)
            == o.h3s.conn.v_crypto_written_spec(j),
    ensures
        told_upto(n, Level::Initial, Seq::empty(), m + 1),
{
    let evs = answers(o.log);
    let (c, b) = (n.h3s.conn, o.h3s.conn);
    assert(done_told(c, evs) && done_stays(c, evs.take(m + 1))) by {
        reveal(done_told);
        reveal(done_stays);
        unfold::lemma_unfold_v_live(c, PacketKind::OneRtt);
        unfold::lemma_unfold_v_live(b, PacketKind::OneRtt);
        lemma_done_next(evs, m);
    }
    lemma_arrived_kept(b, c, o.log, o.fed_i, o.fed_h, Level::Initial, Seq::empty());
    assert(evs.take(m + 1).drop_last() =~= evs.take(m));
    assert(evs.take(m + 1).last() == evs[m]);
    reveal(wrote_ok);
    assert forall|k: PacketKind| !(k is OneRtt) implies {
        &&& (#[trigger] c.v_crypto_written_spec(k)).is_prefix_of(tls_sent(evs.take(m + 1), k))
        &&& c.v_phase_spec() is Open && c.v_live(k) ==> c.v_crypto_written_spec(k) == tls_sent(evs.take(m + 1), k)
    } by {
        unfold::lemma_unfold_v_live(c, k);
        unfold::lemma_unfold_v_live(b, k);
        let (w, s) = (b.v_crypto_written_spec(k), tls_sent(evs.take(m), k));
        assert(w.is_prefix_of(s));
        assert(s + Seq::<u8>::empty() =~= s);
        lemma_prefix_more(w, s, data);
    }
}

proof fn lemma_prefix_more(a: Seq<u8>, b: Seq<u8>, d: Seq<u8>)
    requires
        a.is_prefix_of(b),
    ensures
        a.is_prefix_of(b + d),
{
    assert((b + d).subrange(0, a.len() as int) =~= b.subrange(0, a.len() as int));
}

/// `Complete` is among the events up to `m` only if it was before, or is the last.
proof fn lemma_done_next(evs: Seq<SpecTlsEvent>, m: int)
    requires
        0 <= m < evs.len(),
    ensures
        evs.take(m + 1).contains(SpecTlsEvent::Complete) ==> evs.take(m).contains(SpecTlsEvent::Complete) || evs[m] is Complete,
{
    let (a, b) = (evs.take(m), evs.take(m + 1));
    if b.contains(SpecTlsEvent::Complete) {
        let j = choose|j: int| 0 <= j < b.len() && b[j] == SpecTlsEvent::Complete;
        if j < m {
            assert(a[j] == b[j]);
        }
    }
}

/// Event `m` carried out, and it sent nothing.
pub proof fn lemma_told_other(v: SpecQuicServer, m: int)
    requires
        told_upto(v, Level::Initial, Seq::empty(), m),
        m < answers(v.log).len(),
        !(answers(v.log)[m] is Send),
        answers(v.log)[m] is Complete ==> v.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        told_upto(v, Level::Initial, Seq::empty(), m + 1),
{
    let evs = answers(v.log);
    assert(done_stays(v.h3s.conn, evs.take(m + 1))) by {
        reveal(done_stays);
        lemma_done_next(evs, m);
    }
    assert(evs.take(m + 1).drop_last() =~= evs.take(m));
    assert(evs.take(m + 1).last() == evs[m]);
    reveal(wrote_ok);
    assert forall|k: PacketKind| tls_sent(evs.take(m + 1), k) == #[trigger] tls_sent(evs.take(m), k) by {
        assert(tls_sent(evs.take(m), k) + Seq::<u8>::empty() =~= tls_sent(evs.take(m), k));
    }
}

/// A connection no longer open carries out no more.
pub proof fn lemma_told_stop(v: SpecQuicServer, m: int)
    requires
        told_upto(v, Level::Initial, Seq::empty(), m),
        !(v.h3s.conn.v_phase_spec() is Open),
        v.h3s.conn.v_live(PacketKind::OneRtt) || forall|j: int| m <= j < answers(v.log).len() ==> !(#[trigger] answers(v.log)[j] is Complete),
    ensures
        told(v),
{
    let evs = answers(v.log);
    assert(done_stays(v.h3s.conn, evs)) by {
        reveal(done_stays);
        if evs.contains(SpecTlsEvent::Complete) && !v.h3s.conn.v_live(PacketKind::OneRtt) {
            let j = choose|j: int| 0 <= j < evs.len() && evs[j] == SpecTlsEvent::Complete;
            assert(answers(v.log)[j] is Complete);
            assert(evs.take(m)[j] == evs[j]);
        }
    }
    assert(evs.take(evs.len() as int) =~= evs);
    assert(evs =~= evs.take(m) + evs.skip(m));
    reveal(wrote_ok);
    let c = v.h3s.conn;
    assert forall|k: PacketKind| !(k is OneRtt) implies (#[trigger] c.v_crypto_written_spec(k)).is_prefix_of(tls_sent(evs, k)) by {
        lemma_sent_cat(evs.take(m), evs.skip(m), k);
        lemma_prefix_more(c.v_crypto_written_spec(k), tls_sent(evs.take(m), k), tls_sent(evs.skip(m), k));
    }
}

/// The bytes `data` read at `l`, not yet given to TLS.
pub proof fn lemma_told_read(o: SpecQuicServer, n: SpecQuicServer, l: Level, data: Seq<u8>)
    requires
        told(o),
        n.log == o.log,
        n.tls == o.tls,
        n.v_fed_spec(Level::Initial) == o.v_fed_spec(Level::Initial) + (if l is Initial { data.len() } else { 0 }),
        n.v_fed_spec(Level::Handshake) == o.v_fed_spec(Level::Handshake) + (if l is Handshake { data.len() } else { 0 }),
        n.h3s.conn.v_frames_kept_in(o.h3s.conn),
        n.h3s.conn.v_written_same(o.h3s.conn),
        n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open,
        n.h3s.conn.v_live(PacketKind::Initial) ==> o.h3s.conn.v_live(PacketKind::Initial),
        n.h3s.conn.v_live(PacketKind::Handshake) ==> o.h3s.conn.v_live(PacketKind::Handshake),
        n.h3s.conn.v_live(PacketKind::OneRtt) == o.h3s.conn.v_live(PacketKind::OneRtt),
        data.len() > 0 ==> o.h3s.conn.v_phase_spec() is Open,
        // The read begins where the last one ended.
        data.len() > 0 && !(l is OneRtt) ==> o.h3s.conn.v_crypto_base_spec(level_kind(l)) == o.v_fed_spec(l),
        data.len() > 0 && l is OneRtt ==> o.h3s.conn.v_crypto_base_spec(level_kind(l)) == read_of(o.log, l).len(),
        data == v_crypto_read_bytes(o.h3s.conn, level_kind(l), data.len()),
        forall|p: nat| o.h3s.conn.v_crypto_base_spec(level_kind(l)) <= p < o.h3s.conn.v_crypto_base_spec(level_kind(l))
            + data.len() ==> #[trigger] o.h3s.conn.v_crypto_received(level_kind(l), p),
    ensures
        told_upto(n, l, data, answers(n.log).len() as int),
{
    let (c, b) = (n.h3s.conn, o.h3s.conn);
    lemma_wrote_kept(b, c, answers(o.log).take(answers(o.log).len() as int));
    lemma_arrived_kept(b, c, o.log, o.fed_i, o.fed_h, Level::Initial, Seq::empty());
    reveal(arrived_ok);
    reveal(done_told);
    reveal(done_stays);
    let e = Seq::<u8>::empty();
    let (ri, rh) = (read_of(o.log, Level::Initial), read_of(o.log, Level::Handshake));
    assert(ri + e =~= ri && rh + e =~= rh);
    assert(read_of(o.log, Level::OneRtt) + e =~= read_of(o.log, Level::OneRtt));
    if data.len() == 0 {
        assert(data =~= e);
    } else {
        let k = level_kind(l);
        let s = read_of(o.log, l);
        lemma_frames_kept(c, b, k);
        unfold::lemma_unfold_v_crypto_frames(b, k);
        unfold::lemma_unfold_v_crx_spec(b, k);
        unfold::lemma_unfold_v_crypto_base_spec(b, k);
        assert forall|p: nat| s.len() <= p < s.len() + data.len() implies #[trigger] rfc_received(
            b.v_crypto_frames(k),
        ).contains_key(p) by {
            assert(b.v_crypto_received(k, p));
            unfold::lemma_unfold_v_crypto_received(b, k, p);
            b.v_crx_spec(k).lemma_received(p);
        }
        lemma_carries_next(b.v_crypto_frames(k), c.v_crypto_frames(k), s, data);
    }
}

/// TLS given the bytes read, its answer not carried out yet.
pub proof fn lemma_told_fed(o: SpecQuicServer, n: SpecQuicServer, l: Level, cur: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        told_upto(o, l, data, answers(o.log).len() as int),
        !(o.tls.wire.out is Alert),
        data.len() > 0,
        n == (SpecQuicServer {
            tls: tls::api_spec::tls_next(o.tls, l, data, rand),
            log: o.log.push(fed_entry(l, cur, data, rand, spec_on_crypto(o.tls.cfg, o.tls.tp, o.tls.hs, l, data, rand).1)),
            ..o
        }),
    ensures
        told_at(n, match spec_on_crypto(o.tls.cfg, o.tls.tp, o.tls.hs, l, data, rand).1 {
            Ok(evs) => evs,
            Err(_) => Seq::empty(),
        }, 0),
{
    hide(spec_on_crypto);
    lemma_ran_fed(o.log, o.tls, l, cur, data, rand);
    let (a, b) = (answers(o.log), answers(n.log));
    assert(b.take(a.len() as int) =~= a.take(a.len() as int));
    assert(done_stays(n.h3s.conn, b.take(a.len() as int)));
    assert(done_told(n.h3s.conn, b)) by {
        reveal(done_told);
        if a.contains(SpecTlsEvent::Complete) {
            let j = choose|j: int| 0 <= j < a.len() && a[j] == SpecTlsEvent::Complete;
            assert(b[j] == a[j]);
        }
    }
    reveal(arrived_ok);
    let e = Seq::<u8>::empty();
    assert(forall|k: Level| #[trigger] read_of(n.log, k) + e =~= read_of(n.log, k));
    reveal(installs_told);
    assert forall|i: int, k: Level| #[trigger] installs(n.log, i, k) implies b.contains(
        SpecTlsEvent::Secrets { level: k, client: n.log[i]->client, server: n.log[i]->server },
    ) by {
        assert(i < o.log.len());
        assert(n.log[i] == o.log[i]);
        assert(installs(o.log, i, k));
        let x = SpecTlsEvent::Secrets { level: k, client: o.log[i]->client, server: o.log[i]->server };
        let j = choose|j: int| 0 <= j < a.len() && a[j] == x;
        assert(b[j] == x);
    }
}

/// Before the first byte.
pub proof fn lemma_told_start(v: SpecQuicServer)
    requires
        v.log == Seq::<TlsCall>::empty(),
        v.tls.hs == hs_start(),
        v.tls.wire.peer_tp is None,
        v.tls.wire == tls::rfc8446::wire_start(),
        v.fed_i == 0,
        v.fed_h == 0,
        v.h3s.conn.v_crypto_written_spec(PacketKind::Initial) == Seq::<u8>::empty(),
        v.h3s.conn.v_crypto_written_spec(PacketKind::Handshake) == Seq::<u8>::empty(),
        !v.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        told(v),
{
    hide(hs_ran);
    reveal(done_told);
    reveal(done_stays);
    let e = Seq::<SpecTlsEvent>::empty();
    assert(answers(v.log) =~= e && e.take(0) =~= e);
    assert(tls_fold(v.tls.cfg, v.tls.tp, v.log) == (hs_start(), e, None::<u64>));
    lemma_hs_whole_none(v.tls.cfg, v.tls.tp, Seq::empty());
    reveal(ran_ok);
    lemma_answered_none(v.tls.cfg, v.tls.tp);
    assert(v.log.take(0) =~= v.log);
    assert(ran_by(v.log, v.tls, TlsRun { n: 0, s: hs_start(), rand: Seq::empty() }));
    reveal(arrived_ok);
    reveal(wrote_ok);
    reveal(installs_told);
}

/// TLS just started, run by the empty log.
pub proof fn lemma_ran_start(t: SpecTls)
    requires
        t.hs == hs_start(),
        t.wire.peer_tp is None,
        t.wire == tls::rfc8446::wire_start(),
    ensures
        ran_ok(Seq::empty(), t),
{
    hide(hs_ran);
    let e = Seq::<SpecTlsEvent>::empty();
    let log = Seq::<TlsCall>::empty();
    assert(answers(log) =~= e && e.take(0) =~= e);
    assert(tls_fold(t.cfg, t.tp, log) == (hs_start(), e, None::<u64>));
    lemma_hs_whole_none(t.cfg, t.tp, Seq::empty());
    reveal(ran_ok);
    lemma_answered_none(t.cfg, t.tp);
    assert(log.take(0) =~= log);
    assert(ran_by(log, t, TlsRun { n: 0, s: hs_start(), rand: Seq::empty() }));
}

} // verus!
