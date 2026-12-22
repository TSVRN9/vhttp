//! The log over one datagram: the packets the pipeline processed are entered in it, and the one that closed the connection
//! (`lemma_rx_log`). The entries are no TLS calls and install nothing, so what the glue knows of the log stays
//! (`lemma_quiet_core`, `lemma_quiet_held`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::inv::*;
use super::kp::*;
use super::*;
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_gen::*;
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_link::*;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_tls::*;
use crate::api_spec::qs_view::*;
use crate::glue::*;
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::opened::*;
use quic::api_spec::p4d::*;
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{largest3, pipe_mid};
#[cfg(verus_keep_ghost)]
use quic::conn::{carries_also, lemma_received_cat, packet_refused, taken_crypto, took_pn};
use quic::datagram::{PathId, SpecPlain};
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::pipeline::rx_keys;
#[cfg(verus_keep_ghost)]
use quic::reassembly::rfc_received;
use tls::flight::Level;

verus! {

/// `b` is `a` and then packets of `d`, taken or refused.
#[verifier::opaque]
pub open spec fn rx_ext(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>) -> bool {
    &&& log_ext(a, b)
    &&& forall|i: int| a.len() <= i < b.len() ==> rx_from(#[trigger] b[i], d)
}

/// Entry `e` is a packet of `d`, taken or refused.
pub open spec fn rx_from(e: TlsCall, d: Seq<u8>) -> bool {
    ||| got_from(e, d)
    ||| e matches TlsCall::Bad { d: x, .. } && x == d
}

/// Entry `e` is why a connection that had sent `sent` closed with `code`: a packet's frames, or the packet itself.
pub open spec fn closes_for(sent: Seq<quic::datagram::SpecOutDatagram>, e: TlsCall, code: u64) -> bool {
    ||| e matches TlsCall::Got { p, .. } && packet_refused(sent, p, code)
    ||| e matches TlsCall::Bad { code: x, .. } && x == code
}

/// The log over the datagram `d`, from `o` to `n`: entries of `d` only, and if the datagram closed the connection, the reason.
#[verifier::opaque]
pub open spec fn rx_logged(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>) -> bool {
    &&& rx_ext(o.log, n.log, d)
    &&& o.h3s.conn.v_phase_spec() is Open && n.h3s.conn.v_phase_spec() is Closing ==> (n.h3s.conn.v_close_spec() matches Some((app, c, _)) && !app
        && reason_in(o.h3s.conn.v_out_log(), o.log, n.log, c))
}

/// One entry of a packet keeps what the glue knows.
proof fn lemma_quiet_one(o: SpecQuicServer, n: SpecQuicServer, e: TlsCall)
    requires
        e is Got || e is Bad,
        n == (SpecQuicServer { log: o.log.push(e), ..o }),
    ensures
        qsg_core_ok(o) ==> qsg_core_ok(n),
        kp_held(o) ==> kp_held(n),
{
    lemma_other_kept(o.log, e, o.keys, o.tls.cfg, o.tls.tp);
    if gen_ok(o.log, o.kp, o.sec) {
        lemma_gen_ext(o.log, n.log, o.kp, o.sec);
    }
    lemma_told_logged(o.log, e, o.tls);
    if qsg_core_ok(o) {
        lemma_told_entry(o, n, e, Level::Initial, Seq::empty(), answers(o.log).len() as int);
        reveal(qsg_log_ok);
        assert forall|i: int| 0 <= i < n.log.len() && i < o.log.len() implies #[trigger] n.log[i] == o.log[i] by {}
    }
}

/// The datagram's entries keep what the glue knows.
pub proof fn lemma_quiet(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        rx_ext(o.log, n.log, d),
        n == (SpecQuicServer { log: n.log, ..o }),
    ensures
        qsg_core_ok(o) ==> qsg_core_ok(n),
        kp_held(o) ==> kp_held(n),
    decreases n.log.len(),
{
    hide(qsg_core_ok);
    hide(kp_held);
    reveal(rx_ext);
    reveal(log_ext);
    if n.log.len() == o.log.len() {
        assert(n.log =~= o.log);
    } else {
        let b = n.log.drop_last();
        let m = SpecQuicServer { log: b, ..o };
        assert(rx_ext(o.log, b, d)) by {
            assert forall|i: int| o.log.len() <= i < b.len() implies rx_from(#[trigger] b[i], d) by {
                assert(b[i] == n.log[i]);
            }
        }
        lemma_quiet(o, m, d);
        assert(rx_from(n.log[n.log.len() - 1], d));
        assert(b.push(n.log.last()) =~= n.log);
        lemma_quiet_one(m, n, n.log.last());
    }
}

/// What the pipeline's `on_datagram` gave of the packets it processed (`v_dgram_in`, `v_dgram_took`).
proof fn lemma_rx_took(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>) -> (took: Seq<bool>)
    requires
        conn_step_on_datagram(c0, c1, path, len, ps, e, now, rand),
    ensures
        took.len() == ps.len(),
        c1.v_dgram_in(c0, ps, took, e),
        c1.v_phase_spec() is Open ==> c1.v_dgram_took(c0, path, ps, took),
{
    choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] c1.v_dgram_in(c0, ps, took, e) && (c1.v_phase_spec() is Open
        ==> c1.v_dgram_took(c0, path, ps, took))
}

/// The packets processed, entered.
#[verifier::spinoff_prover]
proof fn lemma_enter_gots(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    c1: SpecConn, took: Seq<bool>) -> (b: Seq<TlsCall>)
    requires
        rx_ready(v),
        link_ok(v),
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        took.len() == ps.len(),
        c1.v_dgram_in(v.h3s.conn, ps, took, e),
    ensures
        b == got_run(v.tls.cfg, v.tls.tp, v.log, d, ps, took),
        acts_ok(v.tls.cfg, v.tls.tp, b),
        gots_of(v.log, b, d),
        forall|k: PacketKind, pn: u64| #[trigger] was_got(b, k, pn) <==> was_got(v.log, k, pn) || took_pn(ps, took, k, pn),
        forall|k: PacketKind| #[trigger] got_crypto(b, k) == got_crypto(v.log, k) + taken_crypto(ps, took, k),
{
    let c0 = v.h3s.conn;
    lemma_unfold_v_dgram_in(c1, c0, ps, took, e);
    assert(v.log.len() > 0) by {
        reveal(acts_ok);
    }
    assert forall|i: int| 0 <= i < took.len() && #[trigger] took[i] implies takes(v.tls.cfg, v.tls.tp, v.log, d, ps[i]) && !was_got(v.log,
        ps[i].kind, ps[i].pn) by {
        assert(opened_in(d, ks, v.kp, largest3(c0), ps[i])) by {
            reveal(walk_ok);
        }
        lemma_takes(v, ks, d, ps[i]);
    }
    lemma_took_run(v.tls.cfg, v.tls.tp, v.log, d, ps, took);
    got_run(v.tls.cfg, v.tls.tp, v.log, d, ps, took)
}

proof fn lemma_gots_rx(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>)
    requires
        gots_of(a, b, d),
    ensures
        rx_ext(a, b, d),
{
    reveal(gots_of);
    reveal(rx_ext);
}

proof fn lemma_rx_push(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>, e: TlsCall)
    requires
        rx_ext(a, b, d),
        rx_from(e, d),
    ensures
        rx_ext(a, b.push(e), d),
{
    reveal(rx_ext);
    lemma_ext_push(b, e);
    lemma_ext_trans(a, b, b.push(e));
    let c = b.push(e);
    assert forall|i: int| a.len() <= i < c.len() implies rx_from(#[trigger] c[i], d) by {
        if i < b.len() {
            assert(c[i] == b[i]);
        }
    }
}

/// The connection holds the packets it held and those `took` marks: the log, extended by them, is still the connection's.
#[verifier::spinoff_prover]
proof fn lemma_taken_step(c0: SpecConn, c1: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>,
    e: Option<(u64, SpecPlain)>)
    requires
        taken_same(c0, a),
        c0.v_phase_spec() is Open,
        c1.v_dgram_in(c0, ps, took, e),
        c1.v_phase_spec() is Open ==> c1.v_dgram_took(c0, path, ps, took),
        forall|k: PacketKind, pn: u64| #[trigger] was_got(b, k, pn) <==> was_got(a, k, pn) || took_pn(ps, took, k, pn),
        forall|k: PacketKind| #[trigger] got_crypto(b, k) == got_crypto(a, k) + taken_crypto(ps, took, k),
    ensures
        taken_same(c1, b),
{
    hide(took_pn);
    reveal(taken_same);
    if c1.v_phase_spec() is Open {
        lemma_unfold_v_dgram_in(c1, c0, ps, took, e);
        lemma_unfold_v_dgram_took(c1, c0, path, ps, took);
        assert forall|k: PacketKind, pn: u64| #[trigger] was_got(b, k, pn) <==> c1.v_recv(k).received_pns().contains(pn) by {
            assert(was_got(a, k, pn) <==> c0.v_recv(k).received_pns().contains(pn));
        }
        assert forall|k: PacketKind| rfc_received(#[trigger] c1.v_crypto_frames(k)) == rfc_received(got_crypto(b, k)) by {
            assert(carries_also(c0.v_crypto_frames(k), c1.v_crypto_frames(k), taken_crypto(ps, took, k)));
            lemma_received_cat(c0.v_crypto_frames(k), got_crypto(a, k), taken_crypto(ps, took, k));
        }
    }
}

/// `sent` and the log's new entries give the reason a connection closed.
pub open spec fn reason_in(sent: Seq<quic::datagram::SpecOutDatagram>, a: Seq<TlsCall>, b: Seq<TlsCall>, code: u64) -> bool {
    exists|i: int| a.len() <= i < b.len() && closes_for(sent, #[trigger] b[i], code)
}

/// A packet marked is an entry of the run.
proof fn lemma_run_has(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, i: int)
    requires
        0 <= i < took.len(),
        took[i],
    ensures
        ({
            let b = got_run(cfg, tp, a, d, ps, took);
            exists|j: int| a.len() <= j < b.len() && (#[trigger] b[j] matches TlsCall::Got { p, .. } && p == ps[i])
        }),
        got_run(cfg, tp, a, d, ps, took).len() >= a.len(),
    decreases took.len(),
{
    hide(got_ok);
    let t = took.drop_last();
    let c = got_run(cfg, tp, a, d, ps, t);
    let b = got_run(cfg, tp, a, d, ps, took);
    if i == took.len() - 1 {
        lemma_run_len(cfg, tp, a, d, ps, t);
        assert(b[c.len() as int] matches TlsCall::Got { p, .. } && p == ps[i]);
    } else {
        assert(t[i]);
        lemma_run_has(cfg, tp, a, d, ps, t, i);
        let j = choose|j: int| a.len() <= j < c.len() && (#[trigger] c[j] matches TlsCall::Got { p, .. } && p == ps[i]);
        assert(b[j] == c[j]);
    }
}

proof fn lemma_run_len(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>)
    ensures
        got_run(cfg, tp, a, d, ps, took).len() >= a.len(),
    decreases took.len(),
{
    hide(got_ok);
    if took.len() > 0 {
        lemma_run_len(cfg, tp, a, d, ps, took.drop_last());
    }
}

/// The log over one datagram given to `on_datagram`: the packets it processed, then, if that is why it closed, the one refused.
#[verifier::spinoff_prover]
pub proof fn lemma_rx_log(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    c1: SpecConn, path: PathId, len: usize, now: u64, rand: Seq<u8>) -> (b: Seq<TlsCall>)
    requires
        rx_ready(v),
        link_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        conn_step_on_datagram(v.h3s.conn, c1, path, len, ps, e, now, rand),
    ensures
        acts_ok(v.tls.cfg, v.tls.tp, b),
        odcid_of(b) == odcid_of(v.log),
        rx_ext(v.log, b, d),
        taken_same(c1, b),
        c1.v_phase_spec() is Closing ==> (c1.v_close_spec() matches Some((app, c, _)) && !app && reason_in(v.h3s.conn.v_out_log(), v.log, b, c)),
{
    hide(conn_step_on_datagram);
    hide(got_run);
    hide(rx_from);
    let (cfg, tp, a, c0) = (v.tls.cfg, v.tls.tp, v.log, v.h3s.conn);
    let took = lemma_rx_took(c0, c1, path, len, ps, e, now, rand);
    let g = lemma_enter_gots(v, ks, d, ps, e, c1, took);
    lemma_gots_rx(a, g, d);
    assert(a.len() > 0) by {
        reveal(acts_ok);
    }
    assert(odcid_of(g) == odcid_of(a)) by {
        reveal(gots_of);
        reveal(log_ext);
        assert(g[0] == a[0]);
    }
    lemma_taken_step(c0, c1, a, g, path, ps, took, e);
    if c1.v_phase_spec() is Closing {
        lemma_unfold_v_dgram_in(c1, c0, ps, took, e);
        let code = c1.v_close_spec()->Some_0.1;
        lemma_unfold_v_closed_for(c1, c0, ps, took, e, code);
        if exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && packet_refused(c0.v_out_log(), ps[i], code) {
            let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && packet_refused(c0.v_out_log(), ps[i], code);
            lemma_run_has(cfg, tp, a, d, ps, took, i);
            let j = choose|j: int| a.len() <= j < g.len() && (#[trigger] g[j] matches TlsCall::Got { p, .. } && p == ps[i]);
            assert(closes_for(c0.v_out_log(), g[j], code));
            g
        } else {
            let h = e->Some_0.1;
            lemma_unfold_v_refused_new(c1, c0, ps, took, h);
            assert(refused_in(d, ks, v.kp, largest3(c0), code, h)) by {
                reveal(walk_ok);
            }
            lemma_refuses(v, ks, d, code, h);
            assert(!was_got(g, h.kind, h.pn)) by {
                if took_pn(ps, took, h.kind, h.pn) {
                    let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind == h.kind && ps[i].pn == h.pn;
                    assert(took[i]);
                }
            }
            lemma_bad_later(cfg, tp, a, g, d, code, h);
            let x = bad_entry(cfg, tp, a, d, code, h);
            assert(rx_from(x, d)) by {
                reveal(rx_from);
            }
            lemma_acts_push(cfg, tp, g, x);
            lemma_rx_push(a, g, d, x);
            let b = g.push(x);
            assert(taken_same(c1, b)) by {
                reveal(taken_same);
            }
            assert(a.len() <= g.len()) by {
                reveal(rx_ext);
                reveal(log_ext);
            }
            assert(closes_for(c0.v_out_log(), b[g.len() as int], code));
            b
        }
    } else {
        g
    }
}

} // verus!
