//! What arrived for TLS reaches it within two pumps, whatever else arrives (docs/master-theorem.md, E6). The bytes that wait are at one level,
//! a buffer of them at most (`all_waits`), and every pump of an open connection hands over `B_PUMP` of them or all there are.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_ate::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_heard::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_tls::*;
use crate::api_spec::qs_view::*;
use crate::api_spec::qs_kp::{qs_aead_close, qs_kp_glue};
use crate::glue::*;
use quic::api_spec::conn_step::conn_step_backlog_step;
use quic::api_spec::conn_vocab::*;
use quic::conn::B_PUMP;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::reassembly::{frames_grown, lemma_contiguous_mono, lemma_received_grown, rfc_contiguous, rfc_received};
use tls::api_spec::{tls_next, SpecTls};
use tls::flight::Level;

verus! {

/// Byte `n` of level `l` arrived, in order.
pub open spec fn got_to(log: Seq<TlsCall>, l: Level, n: nat) -> bool {
    n < rfc_contiguous(rfc_received(got_crypto(log, level_kind(l))))
}

/// TLS's record only grows.
pub open spec fn rx_grew(a: SpecTls, b: SpecTls) -> bool {
    forall|l: Level| rx_len(a, l) <= #[trigger] rx_len(b, l)
}

/// A call of TLS that did not end the handshake put its bytes in the record.
#[verifier::spinoff_prover]
proof fn lemma_next_len(t: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    ensures
        rx_grew(t, tls_next(t, l, data, rand)),
        !(t.wire.out is Alert) ==> rx_len(tls_next(t, l, data, rand), l) == rx_len(t, l) + data.len(),
{
    let r = tls::server::spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand).1;
    let w = tls::rfc8446::wire_rx(t.wire, l, data, rand);
    if let Ok(evs) = r {
        lemma_events_rx(w, evs);
    }
}

/// The events of a flight are no bytes read.
proof fn lemma_events_rx(w: tls::rfc8446::SpecHsWire, evs: Seq<tls::flight::SpecTlsEvent>)
    ensures
        ({
            let n = tls::rfc8446::wire_events(w, evs);
            n.rx_i == w.rx_i && n.rx_h == w.rx_h && n.rx_1 == w.rx_1
        }),
    decreases evs.len(),
{
    if evs.len() > 0 {
        lemma_events_rx(w, evs.drop_last());
    }
}

/// What a feed of an open connection says of TLS and the bytes read.
#[verifier::spinoff_prover]
proof fn lemma_feed_tls(v1: SpecQuicServer, v2: SpecQuicServer, l: Level, now: u64, r: SpecRand, was: bool, max: nat, ok: bool, w: SpecQuicServer, wb: Seq<u8>)
    requires
        qs_ensures_feed(v1, v2, l, now, r, was, max, ok, w, wb),
        v1.h3s.conn.v_phase_spec() is Open,
    ensures
        v2.tls == (if wb.len() == 0 {
            v1.tls
        } else {
            tls_next(v1.tls, l, wb, r.tls)
        }),
        wb.len() == v_crypto_read_len(v1.h3s.conn, level_kind(l), max as u64),
{
    hide(tls_next);
    hide(v_fed_kept);
    hide(allowed_qs_feed_err);
    hide(v_crypto_read_len);
}

/// `pump_backlog` feeds the level that waits.
#[verifier::spinoff_prover]
proof fn lemma_level_fed(v1: SpecQuicServer, m: Level, l: Level)
    requires
        feeds_at(v1, l),
        pump_level(v1, m),
        v1.h3s.conn.v_crypto_base_spec(level_kind(l)) < v1.h3s.conn.v_crypto_contiguous_spec(level_kind(l)),
    ensures
        m == l,
{
}

/// A pump of an open connection for which bytes wait feeds their level.
#[verifier::spinoff_prover]
proof fn lemma_feed_there(v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand, l: Level) -> (f: (bool, SpecQuicServer, Seq<u8>))
    requires
        feeds_at(v1, l),
        v1.h3s.conn.v_crypto_base_spec(level_kind(l)) < v1.h3s.conn.v_crypto_contiguous_spec(level_kind(l)),
        v1.v_crypto_pending_spec(),
        v1.h3s.conn.v_phase_spec() is Open,
        pump_feed(v1, v2, now, r),
    ensures
        qs_ensures_feed(v1, v2, l, now, r, v1.h3s.conn.v_live(PacketKind::OneRtt), B_PUMP as nat, f.0, f.1, f.2),
{
    hide(qs_ensures_feed);
    hide(feeds_at);
    hide(pump_level);
    reveal(pump_feed);
    let was = v1.h3s.conn.v_live(PacketKind::OneRtt);
    let (m, ok, w, wb) = choose|m: Level, ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(v1, v2, m, now, r, was, B_PUMP as nat, ok, w, wb) && pump_level(v1, m);
    lemma_level_fed(v1, m, l);
    (ok, w, wb)
}

/// The feed of a pump of an open connection for which bytes wait: one was made, and TLS read `wb`.
#[verifier::spinoff_prover]
proof fn lemma_feed_made(v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand, l: Level) -> (wb: Seq<u8>)
    requires
        feeds_at(v1, l),
        v1.h3s.conn.v_crypto_base_spec(level_kind(l)) < v1.h3s.conn.v_crypto_contiguous_spec(level_kind(l)),
        v1.v_crypto_pending_spec(),
        v1.h3s.conn.v_phase_spec() is Open,
        pump_feed(v1, v2, now, r),
    ensures
        v2.tls == (if wb.len() == 0 {
            v1.tls
        } else {
            tls_next(v1.tls, l, wb, r.tls)
        }),
        wb.len() == v_crypto_read_len(v1.h3s.conn, level_kind(l), B_PUMP),
{
    hide(tls_next);
    hide(qs_ensures_feed);
    hide(feeds_at);
    hide(v_crypto_read_len);
    let (ok, w, wb) = lemma_feed_there(v1, v2, now, r, l);
    lemma_feed_tls(v1, v2, l, now, r, v1.h3s.conn.v_live(PacketKind::OneRtt), B_PUMP as nat, ok, w, wb);
    wb
}

/// A feed's read at the level that waits: byte `n` is read, or `B_PUMP` nearer.
#[verifier::spinoff_prover]
proof fn lemma_fed_len(v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand, l: Level, n: nat)
    requires
        feeds_at(v1, l),
        v1.h3s.conn.v_crypto_base_spec(level_kind(l)) == rx_len(v1.tls, l),
        rx_len(v1.tls, l) <= n < v1.h3s.conn.v_crypto_contiguous_spec(level_kind(l)),
        v1.v_crypto_pending_spec(),
        v1.h3s.conn.v_phase_spec() is Open,
        !(v1.tls.wire.out is Alert),
        pump_feed(v1, v2, now, r),
    ensures
        rx_len(v2.tls, l) > n || rx_len(v2.tls, l) >= rx_len(v1.tls, l) + B_PUMP,
        rx_grew(v1.tls, v2.tls),
{
    hide(tls_next);
    let wb = lemma_feed_made(v1, v2, now, r, l);
    lemma_next_len(v1.tls, l, wb, r.tls);
}

/// The feed's part: byte `n`, which waits, is read or `B_PUMP` nearer.
#[verifier::spinoff_prover]
proof fn lemma_given_feed(v0: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand, l: Level, n: nat)
    requires
        waits_at(v0, l),
        rx_len(v0.tls, l) <= n,
        got_to(v0.log, l, n),
        v0.h3s.conn.v_phase_spec() is Open,
        !(v0.tls.wire.out is Alert),
        conn_step_backlog_step(v0.h3s.conn, v1.h3s.conn),
        v1.tls == v0.tls,
        v1.level == v0.level,
        pump_feed(v1, v2, now, r),
    ensures
        rx_len(v2.tls, l) > n || rx_len(v2.tls, l) >= rx_len(v0.tls, l) + B_PUMP,
        rx_grew(v0.tls, v2.tls),
{
    let (c0, c1, k) = (v0.h3s.conn, v1.h3s.conn, level_kind(l));
    assert(c1.v_crypto_contiguous_spec(k) == c0.v_crypto_contiguous_spec(k));
    assert(c1.v_crypto_base_spec(k) == c0.v_crypto_base_spec(k));
    assert(c1.v_live(PacketKind::OneRtt) == c0.v_live(PacketKind::OneRtt));
    assert(v1.v_crypto_pending_spec());
    lemma_fed_len(v1, v2, now, r, l, n);
}

/// What follows the feed takes nothing back.
#[verifier::spinoff_prover]
proof fn lemma_given_rest(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_refeed(v2, v3, now, r),
    ensures
        rx_grew(v2.tls, v3.tls),
{
    if v3 != (SpecQuicServer { stash: v3.stash, ..v2 }) {
        reveal(pump_refeed);
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
        lemma_next_len(s2b.tls, Level::OneRtt, wb, r.tls);
    }
}

/// The bytes that wait are a buffer at most.
pub proof fn lemma_given_few(v: SpecQuicServer, l: Level, n: nat)
    requires
        all_waits(v),
        v.h3s.conn.v_phase_spec() is Open,
        got_to(v.log, l, n),
    ensures
        n < read_of(v.log, l).len() + 2 * B_PUMP,
{
    reveal(all_waits);
    assert(waits_ok(v, l));
}

/// A pump through its steps' states, by TLS's record.
#[verifier::spinoff_prover]
proof fn lemma_given_mid(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer,
    v2: SpecQuicServer, v3: SpecQuicServer, l: Level, n: nat)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
        waits_at(old, l),
        old.h3s.conn.v_phase_spec() is Open,
        !(old.tls.wire.out is Alert),
        got_to(old.log, l, n),
        rx_len(old.tls, l) <= n,
    ensures
        rx_len(new.tls, l) > n || rx_len(new.tls, l) >= rx_len(old.tls, l) + B_PUMP,
{
    hide(waits_at);
    hide(got_to);
    hide(qs_kp_glue);
    hide(conn_step_backlog_step);
    lemma_given_feed(old, v1, v2, now, r, l, n);
    lemma_given_rest(v2, v3, now, r);
    assert(rx_len(v2.tls, l) <= rx_len(v3.tls, l));
}

/// A pump's log goes on.
#[verifier::spinoff_prover]
proof fn lemma_pump_log(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        log_ext(old.log, new.log),
{
    hide(pump_mid);
    hide(qs_ensures_pump_backlog);
    reveal(pump_step);
    reveal(log_by);
}

/// Its steps' states.
#[verifier::spinoff_prover]
proof fn lemma_pump_parts(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    -> (v: (SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        pump_step(old, now, r, new, ev, prog),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        old.h3s.conn.v_phase_spec() is Open,
        pump_mid(old, now, r, new, ev, v.0, v.1, v.2),
{
    hide(pump_mid);
    hide(qs_ensures_pump_backlog);
    hide(crate::api_spec::qs_kp::pump_mid_kp);
    hide(pump_chals);
    reveal(pump_step);
    let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
        pump_mid(old, now, r, new, ev, v1, v2, v3);
    (v1, v2, v3)
}

/// **A pump**: byte `n`, which arrived in order before it, is read after it, or `B_PUMP` bytes nearer.
#[verifier::spinoff_prover]
pub proof fn lemma_given_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat),
    l: Level, n: nat)
    requires
        pump_step(old, now, r, new, ev, prog),
        all_waits(old),
        all_waits(new),
        new.h3s.conn.v_phase_spec() is Open,
        got_to(old.log, l, n),
        read_of(new.log, l).len() <= n,
    ensures
        read_of(new.log, l).len() >= read_of(old.log, l).len() + B_PUMP,
{
    hide(waits_at);
    hide(pump_mid);
    lemma_pump_log(old, now, r, new, ev, prog);
    let (v1, v2, v3) = lemma_pump_parts(old, now, r, new, ev, prog);
    reveal(all_waits);
    assert(waits_ok(old, l) && waits_ok(new, l));
    lemma_log_reads(old.log, new.log, l);
    lemma_given_mid(old, now, r, new, ev, v1, v2, v3, l, n);
}

/// A log only grows, and what it says TLS read with it, and what arrived.
pub proof fn lemma_log_reads(a: Seq<TlsCall>, b: Seq<TlsCall>, l: Level)
    requires
        log_ext(a, b),
    ensures
        read_of(a, l).len() <= read_of(b, l).len(),
        forall|n: nat| #[trigger] got_to(a, l, n) ==> got_to(b, l, n),
    decreases b.len(),
{
    reveal(log_ext);
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(log_ext(a, c));
        lemma_log_reads(a, c, l);
        let (x, y) = (got_crypto(c, level_kind(l)), got_crypto(b, level_kind(l)));
        assert(frames_grown(x, y));
        lemma_received_grown(x, y);
        lemma_contiguous_mono(rfc_received(x), rfc_received(y));
    }
}

} // verus!
