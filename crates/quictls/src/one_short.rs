//! Of the packets that one `receive` enters in the log only the last can be a 1-RTT one (RFC 9000 §12.2; row mm-rec-paths): a
//! walk opens nothing behind a short header's packet, no pass of the first reading opens one before 1-RTT is live (RFC 9001 §5.7),
//! and the second reading, after TLS completed, enters 1-RTT packets alone.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api_spec::qs_acts::{got_pkts, lemma_got_push};
use crate::api_spec::qs_held::log_ext;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_late::{app_only, only_app};
use crate::api_spec::qs_ensures::{qs_ensures_feed, qs_ensures_refeed, qs_ensures_settle, qs_ensures_tls_step};
use crate::api_spec::qs_link::{pkts_told, rx_pkts};
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::{rx_ext, rx_logged};
use crate::api_spec::qs_view::*;
use crate::glue::TlsCall;
use crate::qsg::logrx::lemma_pass_facts;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_crypto_kept, lemma_unfold_v_dgram_in, lemma_unfold_v_live};
use quic::api_spec::p4d::SpecKeyPhase;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::passes::*;
use quic::api_spec::pipe_step::{pass_cx, pipe_mid};
use quic::datagram::{PathId, SpecPlain};
use quic::protect::SpecRx;
use quic::payload::PacketKind;
use quic::rfc_conn::{marked_pkts, rx_time};
use quic::api_spec::conn_view::RxPkt;

verus! {

/// Of the entries of `log` from the `n`th on, a 1-RTT packet taken has no packet taken behind it.
#[verifier::opaque]
pub open spec fn short_at_end(log: Seq<TlsCall>, n: int) -> bool {
    forall|j: int, k: int| n <= j < k < log.len() && (#[trigger] log[j]) is Got && (#[trigger] log[k]) is Got ==> !(log[j]->Got_p.kind is OneRtt)
}

/// Of the packets from the `n`th on only the last may be a 1-RTT one.
#[verifier::opaque]
pub closed spec fn short_from(ps: Seq<SpecPlain>, n: int) -> bool {
    forall|i: int| n <= i < ps.len() - 1 ==> !((#[trigger] ps[i]).kind is OneRtt)
}

/// ... none of them is.
#[verifier::opaque]
spec fn none_from(ps: Seq<SpecPlain>, n: int) -> bool {
    forall|i: int| n <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt)
}

/// The packets recorded from `o` to `n`: only the last may be a 1-RTT one, and none unless 1-RTT was live.
#[verifier::opaque]
spec fn recorded(o: Seq<RxPkt>, n: Seq<RxPkt>, live: bool) -> bool {
    &&& o.is_prefix_of(n)
    &&& forall|i: int| o.len() <= i < n.len() - 1 ==> !((#[trigger] n[i]).p.kind is OneRtt)
    &&& !live ==> forall|i: int| o.len() <= i < n.len() ==> !((#[trigger] n[i]).p.kind is OneRtt)
}

proof fn lemma_marked_from(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() <= ps.len(),
    ensures
        forall|i: int| 0 <= i < marked_pkts(path, now, sent, ps, took).len() ==> exists|j: int| 0 <= j < took.len() && #[trigger] took[j]
            && (#[trigger] marked_pkts(path, now, sent, ps, took)[i]).p == ps[j],
    decreases took.len(),
{
    if took.len() > 0 {
        let t = took.drop_last();
        lemma_marked_from(path, now, sent, ps, t);
        let (a, m) = (marked_pkts(path, now, sent, ps, t), marked_pkts(path, now, sent, ps, took));
        assert forall|i: int| 0 <= i < m.len() implies exists|j: int| 0 <= j < took.len() && #[trigger] took[j] && (#[trigger] m[i]).p == ps[j] by {
            if i < a.len() {
                assert(m[i] == a[i]);
                let j = choose|j: int| 0 <= j < t.len() && #[trigger] t[j] && a[i].p == ps[j];
                assert(took[j]);
            } else {
                assert(took[took.len() - 1]);
            }
        }
    }
}

/// ... of a list whose last alone may be a 1-RTT one.
proof fn lemma_marked_short(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() <= ps.len(),
        short_last(ps),
    ensures
        forall|i: int| 0 <= i < marked_pkts(path, now, sent, ps, took).len() - 1 ==> !((#[trigger] marked_pkts(path, now, sent, ps, took)[i]).p.kind is OneRtt),
    decreases took.len(),
{
    if took.len() > 0 {
        let t = took.drop_last();
        lemma_marked_short(path, now, sent, ps, t);
        lemma_marked_from(path, now, sent, ps, t);
        let (a, m) = (marked_pkts(path, now, sent, ps, t), marked_pkts(path, now, sent, ps, took));
        assert forall|i: int| 0 <= i < m.len() - 1 implies !((#[trigger] m[i]).p.kind is OneRtt) by {
            assert(m[i] == a[i]);
            let j = choose|j: int| 0 <= j < t.len() && #[trigger] t[j] && a[i].p == ps[j];
            assert(j < ps.len() - 1);
        }
    }
}

/// One pass records so (RFC 9000 §12.2; RFC 9001 §5.7).
#[verifier::spinoff_prover]
proof fn lemma_pass_recorded(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
        short_last(ps),
    ensures
        recorded(a.rx_log, b.rx_log, a.v_live(PacketKind::OneRtt)),
        b.v_live(PacketKind::OneRtt) == a.v_live(PacketKind::OneRtt),
        !quic::conn::has_short(ps) ==> forall|i: int| a.rx_log.len() <= i < b.rx_log.len() ==> !((#[trigger] b.rx_log[i]).p.kind is OneRtt),
{
    reveal(recorded);
    let took = lemma_pass_facts(a, b, path, len, ps, e, now, rand, first);
    lemma_unfold_v_dgram_in(b, a, ps, took, e);
    lemma_unfold_v_live(a, PacketKind::OneRtt);
    lemma_unfold_v_live(b, PacketKind::OneRtt);
    let (t, s) = (rx_time(a, now), a.out_log.len());
    let m = marked_pkts(path, t, s, ps, took);
    lemma_marked_from(path, t, s, ps, took);
    lemma_marked_short(path, t, s, ps, took);
    assert(b.rx_log.take(a.rx_log.len() as int) =~= a.rx_log);
    assert forall|i: int| a.rx_log.len() <= i < b.rx_log.len() implies b.rx_log[i] == m[i - a.rx_log.len()] && ((#[trigger] b.rx_log[i]).p.kind is OneRtt
        ==> a.v_live(PacketKind::OneRtt) && quic::conn::has_short(ps)) by {
        let k = i - a.rx_log.len();
        let j = choose|j: int| 0 <= j < took.len() && #[trigger] took[j] && m[k].p == ps[j];
        assert(a.v_live(ps[j].kind));
    }
    assert forall|i: int| a.rx_log.len() <= i < b.rx_log.len() - 1 implies !((#[trigger] b.rx_log[i]).p.kind is OneRtt) by {
        assert(b.rx_log[i] == m[i - a.rx_log.len()]);
    }
}

/// So do the further passes: behind a 1-RTT packet none runs.
#[verifier::spinoff_prover]
proof fn lemma_passes_recorded(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
    ensures
        recorded(m.rx_log, n.rx_log, m.v_live(PacketKind::OneRtt)),
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(conn_step_pass);
    reveal(recorded);
    if !pass_due(w, m, off, kp, f) {
        assert(n.rx_log.take(m.rx_log.len() as int) =~= m.rx_log);
    } else {
        let r = open_next_kp(w, off, kp, f);
        if r.0.len() == 0 && r.1 is None {
            lemma_passes_recorded(w, m, r.4, r.2, r.3, n, kp1, f1);
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            assert(short_last(r.0));
            lemma_pass_recorded(m, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
            lemma_next_short(w, off, kp, f);
            if quic::conn::has_short(r.0) {
                lemma_passes_ended(w, b, r.4, r.2, r.3, n, kp1, f1);
            } else {
                lemma_passes_recorded(w, b, r.4, r.2, r.3, n, kp1, f1);
                assert(n.rx_log.take(m.rx_log.len() as int) =~= b.rx_log.take(m.rx_log.len() as int));
                assert forall|i: int| m.rx_log.len() <= i < b.rx_log.len() implies !((#[trigger] n.rx_log[i]).p.kind is OneRtt) by {
                    assert(n.rx_log.take(b.rx_log.len() as int)[i] == b.rx_log[i]);
                }
                assert forall|i: int| m.rx_log.len() <= i < n.rx_log.len() - 1 implies !((#[trigger] n.rx_log[i]).p.kind is OneRtt) by {}
            }
        }
    }
}

/// The pipeline's reading of a datagram: its first pass, the further ones, the reset tail.
#[verifier::spinoff_prover]
proof fn lemma_mid_recorded(w: PassCx, c0: SpecConn, x: SpecRx, kp: Option<SpecKeyPhase>, f: nat, m: SpecConn, c1: SpecConn, c2: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        pipe_mid(w, c0, x, kp, f, m, c1, c2, kp1, f1),
        short_last(x.packets),
        x.end < w.d.len() ==> !quic::conn::has_short(x.packets),
    ensures
        recorded(c0.rx_log, c2.rx_log, c0.v_live(PacketKind::OneRtt)),
{
    hide(passes);
    hide(conn_step_pass);
    hide(quic::conn::has_short);
    hide(short_last);
    hide(conn_step_on_reset_candidate);
    let len = w.d.len() as usize;
    assert(conn_step_on_datagram(c0, m, w.path, len, x.packets, x.error, w.now, w.rand));
    assert(conn_step_pass(c0, m, w.path, len, x.packets, x.error, w.now, w.rand, true));
    lemma_pass_recorded(c0, m, w.path, len, x.packets, x.error, w.now, w.rand, true);
    assert(passes(w, m, x.end, kp, f, c1, kp1, f1));
    lemma_passes_recorded(w, m, x.end, kp, f, c1, kp1, f1);
    if quic::conn::has_short(x.packets) {
        lemma_passes_ended(w, m, x.end, kp, f, c1, kp1, f1);
    }
    assert(c2.rx_log == c1.rx_log) by {
        if x.reset_tail is Some {
            reveal(conn_step_on_reset_candidate);
            lemma_unfold_v_crypto_kept(c2, c1);
        }
    }
    lemma_recorded_then(c0.rx_log, m.rx_log, c1.rx_log, c0.v_live(PacketKind::OneRtt), quic::conn::has_short(x.packets));
}

/// What the walk opened for it.
#[verifier::spinoff_prover]
proof fn lemma_rx_short(c0: SpecConn, keys: Seq<Option<quic::aead::SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: quic::aead::SpecKeyPair, d: Seq<u8>,
    path: PathId, now: u64, rand: Seq<u8>)
    ensures
        ({
            let x = rx_of_kp(c0, keys, kp, f, nn, d, now).0;
            &&& short_last(x.packets)
            &&& x.end < d.len() ==> !quic::conn::has_short(x.packets)
        }),
{
    hide(rfc_open_datagram_kp);
    let w = pass_cx(c0, keys, nn, d, path, now, rand);
    lemma_first_short_last(w, kp, f);
    lemma_first_short(w, kp, f);
}

/// The states between the reading's passes.
#[verifier::spinoff_prover]
proof fn lemma_pipe_states(w: PassCx, c0: SpecConn, x: SpecRx, kp: Option<SpecKeyPhase>, f: nat, c2: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    -> (st: (SpecConn, SpecConn))
    requires
        pipe_receive_rx(w, c0, x, kp, f, c2, kp1, f1),
    ensures
        pipe_mid(w, c0, x, kp, f, st.0, st.1, c2, kp1, f1),
{
    hide(pipe_mid);
    choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, x, kp, f, m, c1, c2, kp1, f1)
}

#[verifier::spinoff_prover]
proof fn lemma_first_recorded(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
    ensures
        recorded(a.h3s.conn.rx_log, b.h3s.conn.rx_log, a.h3s.conn.v_live(PacketKind::OneRtt)),
{
    hide(pipe_mid);
    hide(pipe_receive_rx);
    hide(rx_of_kp);
    hide(pass_cx);
    reveal(h3s_step_receive_kp);
    let (c0, c2) = (a.h3s.conn, b.h3s.conn);
    let x = rx_of_kp(c0, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
    let w = pass_cx(c0, a.keys, qs_nn(a), d, path, now, rand);
    let (m, c1) = lemma_pipe_states(w, c0, x.0, x.1, x.2, c2, b.kp, b.failed_lh);
    assert(w.d == d) by {
        reveal(pass_cx);
    }
    lemma_rx_short(c0, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand);
    lemma_mid_recorded(w, c0, x.0, x.1, x.2, m, c1, c2, b.kp, b.failed_lh);
}

/// Two stretches, the second empty after a 1-RTT packet, the first with none otherwise.
proof fn lemma_recorded_then(o: Seq<RxPkt>, m: Seq<RxPkt>, n: Seq<RxPkt>, live: bool, short: bool)
    requires
        recorded(o, m, live),
        recorded(m, n, live),
        short ==> n == m,
        !short ==> forall|i: int| o.len() <= i < m.len() ==> !((#[trigger] m[i]).p.kind is OneRtt),
    ensures
        recorded(o, n, live),
{
    reveal(recorded);
    if !short {
        assert(n.take(o.len() as int) =~= m.take(o.len() as int));
        assert forall|i: int| o.len() <= i < m.len() implies #[trigger] n[i] == m[i] by {
            assert(n.take(m.len() as int)[i] == m[i]);
        }
        assert forall|i: int| o.len() <= i < n.len() - 1 implies !((#[trigger] n[i]).p.kind is OneRtt) by {
            if i < m.len() {
                assert(n[i] == m[i]);
            }
        }
        if !live {
            assert forall|i: int| o.len() <= i < n.len() implies !((#[trigger] n[i]).p.kind is OneRtt) by {
                if i < m.len() {
                    assert(n[i] == m[i]);
                }
            }
        }
    }
}

/// The second reading.
#[verifier::spinoff_prover]
proof fn lemma_again_recorded(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
    ensures
        recorded(a.h3s.conn.rx_log, b.h3s.conn.rx_log, a.h3s.conn.v_live(PacketKind::OneRtt)),
{
    hide(rfc_open_datagram_kp);
    hide(conn_step_pass);
    reveal(h3s_step_refeed_kp);
    let (c, n) = (a.h3s.conn, b.h3s.conn);
    if n.rx_log == c.rx_log {
        reveal(recorded);
        assert(n.rx_log.take(c.rx_log.len() as int) =~= c.rx_log);
    } else {
        let keys = seq![None, None, a.keys[2]];
        let o = rx_of_kp(c, keys, a.kp, a.failed_lh, qs_nn(a), d, now);
        let len = quic::api_spec::pipe_step::again_len(c, path, d);
        assert(conn_step_on_datagram(c, n, path, len, o.0.packets, o.0.error, now, rand));
        lemma_first_short_last(pass_cx(c, keys, qs_nn(a), d, path, now, rand), a.kp, a.failed_lh);
        lemma_pass_recorded(c, n, path, len, o.0.packets, o.0.error, now, rand, true);
    }
}

/// TLS's entries are no packets, and a log that grew keeps those it had.
proof fn lemma_pkts_prefix(log: Seq<TlsCall>, m: int)
    requires
        0 <= m <= log.len(),
    ensures
        got_pkts(log.take(m)).is_prefix_of(got_pkts(log)),
    decreases log.len(),
{
    if m == log.len() {
        assert(log.take(m) =~= log);
        assert(got_pkts(log).take(got_pkts(log).len() as int) =~= got_pkts(log));
    } else {
        let c = log.drop_last();
        assert(c.take(m) =~= log.take(m));
        lemma_pkts_prefix(c, m);
        assert(c.push(log.last()) =~= log);
        lemma_got_push(c, log.last());
        let (p, q) = (got_pkts(log.take(m)), got_pkts(c));
        assert(got_pkts(log).take(p.len() as int) =~= q.take(p.len() as int));
    }
}

/// The `j`th entry's packet is where `got_pkts` of the entries before it ends.
proof fn lemma_pkt_of_entry(log: Seq<TlsCall>, j: int)
    requires
        0 <= j < log.len(),
        log[j] is Got,
    ensures
        got_pkts(log.take(j + 1)) == got_pkts(log.take(j)).push(log[j]->Got_p),
        got_pkts(log.take(j)).len() < got_pkts(log).len(),
        got_pkts(log)[got_pkts(log.take(j)).len() as int] == log[j]->Got_p,
{
    assert(log.take(j + 1) =~= log.take(j).push(log[j]));
    lemma_got_push(log.take(j), log[j]);
    lemma_pkts_prefix(log, j + 1);
    let (p, q) = (got_pkts(log.take(j + 1)), got_pkts(log));
    let i = got_pkts(log.take(j)).len() as int;
    assert(q.take(p.len() as int)[i] == p[i]);
}

/// From the packets to the entries.
pub proof fn lemma_short_entries(log: Seq<TlsCall>, n: int)
    requires
        0 <= n <= log.len(),
        short_from(got_pkts(log), got_pkts(log.take(n)).len() as int),
    ensures
        short_at_end(log, n),
{
    reveal(short_at_end);
    reveal(short_from);
    assert forall|j: int, k: int| n <= j < k < log.len() && (#[trigger] log[j]) is Got && (#[trigger] log[k]) is Got implies !(log[j]->Got_p.kind is OneRtt) by {
        lemma_pkt_of_entry(log, j);
        lemma_pkt_of_entry(log, k);
        assert(log.take(j).take(n) =~= log.take(n));
        lemma_pkts_prefix(log.take(j), n);
        assert(log.take(k).take(j + 1) =~= log.take(j + 1));
        lemma_pkts_prefix(log.take(k), j + 1);
    }
}

/// The entries of 1-RTT packets alone give 1-RTT packets alone.
proof fn lemma_app_pkts(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
        only_app(a, b),
    ensures
        got_pkts(a).is_prefix_of(got_pkts(b)),
        forall|i: int| got_pkts(a).len() <= i < got_pkts(b).len() ==> (#[trigger] got_pkts(b)[i]).kind is OneRtt,
    decreases b.len(),
{
    reveal(log_ext);
    if b.len() == a.len() {
        assert(a =~= b);
        assert(got_pkts(b).take(got_pkts(a).len() as int) =~= got_pkts(a));
    } else {
        let c = b.drop_last();
        assert(log_ext(a, c)) by {
            assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert(only_app(a, c)) by {
            reveal(only_app);
            assert forall|i: int| a.len() <= i < c.len() implies app_only(#[trigger] c[i]) by {
                assert(c[i] == b[i]);
            }
        }
        lemma_app_pkts(a, c);
        assert(app_only(b[b.len() - 1])) by {
            reveal(only_app);
        }
        assert(c.push(b.last()) =~= b);
        lemma_got_push(c, b.last());
        assert(got_pkts(b).take(got_pkts(a).len() as int) =~= got_pkts(c).take(got_pkts(a).len() as int));
    }
}

/// The record of the second state is the log's, and grew as `recorded` says.
proof fn lemma_logged_recorded(a: SpecQuicServer, b: SpecQuicServer)
    requires
        pkts_told(a),
        pkts_told(b),
        recorded(a.h3s.conn.rx_log, b.h3s.conn.rx_log, a.h3s.conn.v_live(PacketKind::OneRtt)),
    ensures
        got_pkts(a.log).is_prefix_of(got_pkts(b.log)),
        short_from(got_pkts(b.log), got_pkts(a.log).len() as int),
        !a.h3s.conn.v_live(PacketKind::OneRtt) ==> none_from(got_pkts(b.log), got_pkts(a.log).len() as int),
{
    reveal(short_from);
    reveal(none_from);
    reveal(recorded);
    reveal(pkts_told);
    let (x, y) = (a.h3s.conn.rx_log, b.h3s.conn.rx_log);
    assert(got_pkts(a.log) == x.map_values(|r: RxPkt| r.p));
    assert(got_pkts(b.log) == y.map_values(|r: RxPkt| r.p));
    assert(got_pkts(b.log).take(got_pkts(a.log).len() as int) =~= got_pkts(a.log)) by {
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] y[i] == x[i] by {
            assert(y.take(x.len() as int)[i] == x[i]);
        }
    }
    assert forall|i: int| got_pkts(a.log).len() <= i < got_pkts(b.log).len() implies #[trigger] got_pkts(b.log)[i] == y[i].p by {}
}

pub proof fn lemma_logged_ext(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(o, n, d),
    ensures
        log_ext(o.log, n.log),
{
    reveal(rx_logged);
    reveal(rx_ext);
}

#[verifier::spinoff_prover]
pub proof fn lemma_mid_short(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer)
    requires
        pkts_told(old),
        pkts_told(s1),
        pkts_told(s2),
        pkts_told(s2b),
        got_pkts(s2.log) == got_pkts(s1.log),
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> {
            &&& h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh)
            &&& log_ext(s2.log, s2b.log)
            &&& only_app(s2.log, s2b.log)
        },
        !(!old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)) ==> s2b == s2,
    ensures
        short_from(got_pkts(s2b.log), got_pkts(old.log).len() as int),
{
    hide(got_pkts);
    lemma_first_recorded(old, s1, d, path, now, r.conn);
    lemma_logged_recorded(old, s1);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_again_recorded(s2, s2b, d, path, now, r.refeed);
        lemma_logged_recorded(s2, s2b);
        lemma_app_pkts(s2.log, s2b.log);
        lemma_join_short(got_pkts(s1.log), got_pkts(s2b.log), got_pkts(old.log).len() as int);
    }
}

/// None in the first stretch, and of the second, all 1-RTT ones, only the last may be one: then of both.
proof fn lemma_join_short(b: Seq<SpecPlain>, c: Seq<SpecPlain>, n: int)
    requires
        b.is_prefix_of(c),
        0 <= n <= b.len(),
        none_from(b, n),
        short_from(c, b.len() as int),
    ensures
        short_from(c, n),
{
    reveal(short_from);
    reveal(none_from);
    assert forall|i: int| n <= i < c.len() - 1 implies !((#[trigger] c[i]).kind is OneRtt) by {
        if i < b.len() {
            assert(c.take(b.len() as int)[i] == b[i]);
        }
    }
}

/// So of the second reading alone, a pump's (RFC 9000 §12.2: a 1-RTT packet is a datagram's last).
#[verifier::spinoff_prover]
pub proof fn lemma_refeed_short(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        pkts_told(a),
        pkts_told(b),
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
    ensures
        short_from(got_pkts(b.log), got_pkts(a.log).len() as int),
{
    hide(got_pkts);
    lemma_again_recorded(a, b, d, path, now, rand);
    lemma_logged_recorded(a, b);
}

/// No packet, so none before the last.
pub proof fn lemma_none_short(ps: Seq<SpecPlain>)
    ensures
        short_from(ps, ps.len() as int),
{
    reveal(short_from);
}

} // verus!
