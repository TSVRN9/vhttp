//! The log over one datagram: the packets the pipeline processed are entered in it, and the one that closed the connection
//! (`lemma_rx_log`). The entries are no TLS calls and install nothing, so what the glue knows of the log stays
//! (`lemma_quiet_core`, `lemma_quiet_held`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::inv::*;
use super::kp::*;
use super::*;
use crate::api_spec::qs_acts::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_drops::rx_placed;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_met::walk_offs;
#[cfg(verus_keep_ghost)]
use quic::api_spec::walk_order::{placed, walk_placed};
use crate::api_spec::qs_gen::*;
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_late::*;
use crate::api_spec::qs_link::*;
use crate::api_spec::qs_rest::*;
use crate::api_spec::qs_ran::*;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_tls::*;
use crate::api_spec::qs_view::*;
use crate::api_spec::qs_walk::*;
use crate::glue::*;
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::{conn_rx_run, lemma_rx_run_op, lemma_rx_run_quiet, lemma_rx_run_refl, lemma_rx_run_took, lemma_rx_run_trans};
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::opened::*;
use quic::api_spec::p4d::*;
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::walk_gen::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{largest3, largest_ok, pipe_mid};
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::conn::{carries_also, lemma_received_cat, packet_refused, taken_crypto, took_pn};
use quic::datagram::{PathId, SpecPlain};
use quic::tp::TransportParams;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::pipeline::rx_keys;
#[cfg(verus_keep_ghost)]
use quic::reassembly::rfc_received;
use tls::flight::Level;

verus! {

/// One entry of a packet keeps what the glue knows.
pub proof fn lemma_quiet_one(o: SpecQuicServer, n: SpecQuicServer, e: TlsCall)
    requires
        e is Got || e is Bad || e is Born,
        n == (SpecQuicServer { log: o.log.push(e), ..o }),
    ensures
        qsg_core_ok(o) ==> qsg_core_ok(n),
        kp_held(o) ==> kp_held(n),
{
    lemma_other_kept(o.log, e, o.keys, o.tls.cfg, o.tls.tp);
    if gen_ok(o.log, o.kp, o.sec) {
        lemma_gen_ext(o.log, n.log, o.kp, o.sec);
    }
    if kp_held(o) {
        crate::api_spec::qs_keyed::lemma_keyed_log(o, n);
    }
    lemma_told_logged(o.log, e, o.tls);
    if qsg_core_ok(o) {
        lemma_push_other(o.log, e);
        reveal(crate::api_spec::qs_keyed::wrote_ok);
        lemma_told_entry(o, n, e, Level::Initial, Seq::empty(), answers(o.log).len() as int);
        lemma_new_data_push(o.log, o.tls, n.tls, e);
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
    reveal(rx_ext);
    reveal(log_ext);
    if n.log.len() == o.log.len() {
        assert(n.log =~= o.log);
    } else {
        let b = n.log.drop_last();
        let m = SpecQuicServer { log: b, ..o };
        assert(rx_ext(o.log, b, d)) by {
            assert forall|i: int| o.log.len() <= i < b.len() implies rx_from(#[trigger] b[i], d) && seen_from(b[i], o.log.len()) by {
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
pub proof fn lemma_rx_took(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>) -> (took: Seq<bool>)
    requires
        conn_step_on_datagram(c0, c1, path, len, ps, e, now, rand),
    ensures
        took.len() == ps.len(),
        c1.v_dgram_in(c0, ps, took, e),
        c1.v_phase_spec() is Open ==> c1.v_dgram_took(c0, path, ps, took),
        quic::rfc_conn::conn_took_logged(c0, c1, path, len, now, ps, e, took),
        quic::conn::conn_marked(c0, c1, path, len, ps, e, took),
        c1.rx_log == c0.rx_log + quic::rfc_conn::marked_pkts(path, quic::rfc_conn::rx_time(c0, now), c0.out_log.len(), ps, took),
        c0.v_phase_spec() is Open && c1.v_phase_spec() is Closing && ps.len() > 0 ==> quic::rfc_conn::closed_why_of(c0, c1, len, ps, e, took),
        c0.v_phase_spec() is Open && c1.v_phase_spec() is Closing && ps.len() == 0 ==> quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(c1), c1.rx_log, c1.out_log)
            && quic::rfc_conn::none_closes(c1.rx_log),
{
    reveal(quic::rfc_conn::conn_closed_why);
    reveal(quic::rfc_conn::conn_took_logged);
    choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] c1.v_dgram_in(c0, ps, took, e) && (c1.v_phase_spec() is Open
        ==> c1.v_dgram_took(c0, path, ps, took)) && quic::rfc_conn::conn_took_logged(c0, c1, path, len, now, ps, e, took)
}

/// The first packet that `on_datagram` was given is the next entry of the log, if the gate passes it: taken, or, the error handed
/// over when no packet opened, refused.
#[verifier::opaque]
pub open spec fn enters_first(c0: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    &&& ps.len() > 0 && c0.v_has_path(path) && c0.v_gate_spec(path, len, ps[0]) ==> b.len() > a.len() && (b[a.len() as int] matches TlsCall::Got {
        p,
        ..
    } && p == ps[0])
    &&& ps.len() == 0 && c0.v_has_path(path) && (e matches Some((_, h)) && c0.v_gate_spec(path, len, h)) ==> b.len() > a.len() && (b[a.len() as int]
        matches TlsCall::Bad { p, code, .. } && e == Some((code, p)))
}

/// The run's first entry is its first packet's, if that was taken.
proof fn lemma_run_first(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() > 0 && took[0],
    ensures
        ({
            let b = got_run(top, cfg, tp, a, d, offs, gn, ps, took);
            b.len() > a.len() && (b[a.len() as int] matches TlsCall::Got { p, .. } && p == ps[0])
        }),
    decreases took.len(),
{
    let t = took.drop_last();
    if t.len() > 0 {
        assert(t[0]);
        lemma_run_first(top, cfg, tp, a, d, offs, gn, ps, t);
        let c = got_run(top, cfg, tp, a, d, offs, gn, ps, t);
        assert(got_run(top, cfg, tp, a, d, offs, gn, ps, took)[a.len() as int] == c[a.len() as int]);
    } else {
        assert(got_run(top, cfg, tp, a, d, offs, gn, ps, t) == a);
        assert(took.last() == took[0]);
    }
}

/// `ks` are 1-RTT keys, and no other's.
pub open spec fn app_alone(ks: Seq<Option<SpecKeyPair>>) -> bool {
    ks[0] is None && ks[1] is None
}

/// The entries of 1-RTT packets.
proof fn lemma_run_app(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> ps[i].kind is OneRtt,
    ensures
        only_app(a, got_run(top, cfg, tp, a, d, offs, gn, ps, took)),
        got_run(top, cfg, tp, a, d, offs, gn, ps, took).len() >= a.len(),
    decreases took.len(),
{
    reveal(only_app);
    if took.len() > 0 {
        let t = took.drop_last();
        assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] implies ps[i].kind is OneRtt by {
            assert(took[i]);
        }
        lemma_run_app(top, cfg, tp, a, d, offs, gn, ps, t);
        assert(took.last() == took[took.len() - 1]);
    }
}

/// Each entry that `b` adds to `a` is a packet of `ps` that `took` marks, taken from `d`; a 1-RTT one under the keys of number `gn`.
#[verifier::opaque]
spec fn run_pkts(d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>, a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|i: int| a.len() <= i < b.len() ==> (#[trigger] b[i] matches TlsCall::Got { d: x, gen, p, .. } && x == d && gen_is(gn, gen, p) && exists|j: int|
        0 <= j < took.len() && #[trigger] took[j] && ps[j] == p)
}

proof fn lemma_run_pkts_of(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> takes(top, cfg, tp, a, d, offs[i], gn, ps[i]),
    ensures
        run_pkts(d, gn, ps, took, a, got_run(top, cfg, tp, a, d, offs, gn, ps, took)),
    decreases took.len(),
{
    reveal(run_pkts);
    if took.len() > 0 {
        let t = took.drop_last();
        let (b, c) = (got_run(top, cfg, tp, a, d, offs, gn, ps, took), got_run(top, cfg, tp, a, d, offs, gn, ps, t));
        assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] implies takes(top, cfg, tp, a, d, offs[i], gn, ps[i]) by {
            assert(took[i]);
        }
        lemma_run_pkts_of(top, cfg, tp, a, d, offs, gn, ps, t);
        assert forall|i: int| a.len() <= i < b.len() implies (#[trigger] b[i] matches TlsCall::Got { d: x, gen, p, .. } && x == d && gen_is(gn, gen, p)
            && exists|j: int| 0 <= j < took.len() && #[trigger] took[j] && ps[j] == p) by {
            if i < c.len() {
                assert(b[i] == c[i]);
                let j = choose|j: int| 0 <= j < t.len() && #[trigger] t[j] && ps[j] == b[i]->Got_p;
                assert(took[j]);
            } else {
                let j = took.len() - 1;
                assert(took[j]);
                reveal(takes);
            }
        }
    }
}

/// The packets processed, entered.
#[verifier::spinoff_prover]
proof fn lemma_enter_gots(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, offs: Seq<nat>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    c1: SpecConn, took: Seq<bool>, kp2: Option<SpecKeyPhase>) -> (b: Seq<TlsCall>)
    requires
        rx_ready(v),
        link_ok(v),
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        opened_by(d, ks, v.kp, largest3(v.h3s.conn), kp2, ps),
        // where each opens
        opens_each(d, ks, v.kp, largest3(v.h3s.conn), ps, offs),
        took.len() == ps.len(),
        c1.v_dgram_in(v.h3s.conn, ps, took, e),
    ensures
        b == got_run(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took),
        gens_by(v.log, b, top_gen(kp2)),
        acts_ok(v.tls.cfg, v.tls.tp, b),
        gots_of(v.log, b, d),
        got_places(b) == got_places(v.log) + marked_off(offs, took),
        forall|k: PacketKind, pn: u64| #[trigger] was_got(b, k, pn) <==> was_got(v.log, k, pn) || took_pn(ps, took, k, pn),
        forall|k: PacketKind| #[trigger] got_crypto(b, k) == got_crypto(v.log, k) + taken_crypto(ps, took, k),
        app_alone(ks) ==> only_app(v.log, b),
        run_pkts(d, dgram_gen(v, d), ps, took, v.log, b),
{
    let (c0, top) = (v.h3s.conn, top_gen(kp2));
    lemma_unfold_v_dgram_in(c1, c0, ps, took, e);
    assert(v.log.len() > 0) by {
        reveal(acts_ok);
    }
    assert forall|i: int| 0 <= i < took.len() && #[trigger] took[i] implies takes(top, v.tls.cfg, v.tls.tp, v.log, d, offs[i], dgram_gen(v, d), ps[i]) && !was_got(v.log,
        ps[i].kind, ps[i].pn) by {
        assert(opened_to(d, ks, v.kp, largest3(c0), kp2, ps[i])) by {
            reveal(opened_by);
        }
        assert(opened_at(d, offs[i], ks, v.kp, largest3(c0), ps[i])) by {
            reveal(opens_each);
        }
        lemma_takes(v, ks, d, offs[i], ps[i], kp2);
    }
    lemma_took_run(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took);
    lemma_run_pkts_of(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took);
    lemma_run_gens(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took);
    if app_alone(ks) {
        assert forall|i: int| 0 <= i < took.len() && #[trigger] took[i] implies ps[i].kind is OneRtt by {
            assert(opened_in(d, ks, v.kp, largest3(c0), ps[i])) by {
                reveal(walk_ok);
            }
        }
        lemma_run_app(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took);
    }
    got_run(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took)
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

/// One refused is not taken.
proof fn lemma_gens_bad(a: Seq<TlsCall>, b: Seq<TlsCall>, e: TlsCall, top: nat)
    requires
        gens_by(a, b, top),
        !(e is Got),
    ensures
        gens_by(a, b.push(e), top),
{
    reveal(gens_by);
    let c = b.push(e);
    assert forall|i: int| a.len() <= i < c.len() implies gen_by(#[trigger] c[i], top) by {
        if i < b.len() {
            assert(c[i] == b[i]);
        }
    }
}

proof fn lemma_gens_refl(a: Seq<TlsCall>, top: nat)
    ensures
        gens_by(a, a, top),
{
    reveal(gens_by);
}

proof fn lemma_rx_push(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>, e: TlsCall)
    requires
        rx_ext(a, b, d),
        rx_from(e, d),
        seen_from(e, a.len()),
    ensures
        rx_ext(a, b.push(e), d),
{
    reveal(rx_ext);
    lemma_ext_push(b, e);
    lemma_ext_trans(a, b, b.push(e));
    let c = b.push(e);
    assert forall|i: int| a.len() <= i < c.len() implies rx_from(#[trigger] c[i], d) && seen_from(c[i], a.len()) by {
        if i < b.len() {
            assert(c[i] == b[i]);
        }
    }
}

/// The packets marked are those the run enters.
proof fn lemma_run_pkts(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>,
    path: PathId, now: u64, sent: nat, l: Seq<RxPkt>)
    requires
        l.map_values(|x: RxPkt| x.p) == got_pkts(a),
    ensures
        (l + quic::rfc_conn::marked_pkts(path, now, sent, ps, took)).map_values(|x: RxPkt| x.p) == got_pkts(got_run(top, cfg, tp, a, d, offs, gn, ps, took)),
    decreases took.len(),
{
    let f = |x: RxPkt| x.p;
    let m = quic::rfc_conn::marked_pkts(path, now, sent, ps, took);
    let b = got_run(top, cfg, tp, a, d, offs, gn, ps, took);
    if took.len() == 0 {
        assert(l + m =~= l);
    } else {
        let t = took.drop_last();
        let (m0, b0) = (quic::rfc_conn::marked_pkts(path, now, sent, ps, t), got_run(top, cfg, tp, a, d, offs, gn, ps, t));
        lemma_run_pkts(top, cfg, tp, a, d, offs, gn, ps, t, path, now, sent, l);
        if took.last() {
            let x = RxPkt { path, now, sent, p: ps[took.len() - 1] };
            lemma_got_push(b0, got_entry(top, cfg, tp, a, d, offs[took.len() - 1], gn, x.p));
            assert(l + m =~= (l + m0).push(x));
            assert((l + m).map_values(f) =~= (l + m0).map_values(f).push(x.p));
        }
    }
}

/// A log that took no Handshake packet has none among its packets.
proof fn lemma_no_hs(a: Seq<TlsCall>)
    requires
        forall|pn: u64| !#[trigger] was_got(a, PacketKind::Handshake, pn),
    ensures
        forall|i: int| 0 <= i < got_pkts(a).len() ==> !((#[trigger] got_pkts(a)[i]).kind is Handshake),
    decreases a.len(),
{
    reveal(was_got);
    if a.len() > 0 {
        let t = a.drop_last();
        assert forall|pn: u64| !#[trigger] was_got(t, PacketKind::Handshake, pn) by {
            if was_got(t, PacketKind::Handshake, pn) {
                let i = choose|i: int| 0 <= i < t.len() && got_is(#[trigger] t[i], PacketKind::Handshake, pn);
                assert(got_is(a[i], PacketKind::Handshake, pn));
                assert(was_got(a, PacketKind::Handshake, pn));
            }
        }
        lemma_no_hs(t);
        if let TlsCall::Got { p, .. } = a.last() {
            if p.kind is Handshake {
                assert(got_is(a[a.len() - 1], PacketKind::Handshake, p.pn));
                assert(was_got(a, PacketKind::Handshake, p.pn));
            }
        }
    }
}

/// Of the packets a run enters after a log with no Handshake packet, only the last may be one, if of those marked only the last is.
proof fn lemma_run_hs(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        forall|i: int| 0 <= i < got_pkts(a).len() ==> !((#[trigger] got_pkts(a)[i]).kind is Handshake),
        forall|i: int, j: int| 0 <= i < j < took.len() && #[trigger] took[i] && #[trigger] took[j] ==> !(ps[i].kind is Handshake),
    ensures
        ({
            let l = got_pkts(got_run(top, cfg, tp, a, d, offs, gn, ps, took));
            &&& hs_final(l)
            &&& (forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> !(ps[i].kind is Handshake)) ==> forall|i: int|
                0 <= i < l.len() ==> !((#[trigger] l[i]).kind is Handshake)
        }),
    decreases took.len(),
{
    if took.len() > 0 {
        let t = took.drop_last();
        let n = took.len() - 1;
        assert forall|i: int, j: int| 0 <= i < j < t.len() && #[trigger] t[i] && #[trigger] t[j] implies !(ps[i].kind is Handshake) by {
            assert(took[i] && took[j]);
        }
        lemma_run_hs(top, cfg, tp, a, d, offs, gn, ps, t);
        if took[n] {
            assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] implies !(ps[i].kind is Handshake) by {
                assert(took[i]);
            }
            lemma_got_push(got_run(top, cfg, tp, a, d, offs, gn, ps, t), got_entry(top, cfg, tp, a, d, offs[n as int], gn, ps[n]));
        } else {
            assert((forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> !(ps[i].kind is Handshake)) ==> (forall|i: int|
                0 <= i < t.len() && #[trigger] t[i] ==> !(ps[i].kind is Handshake))) by {
                assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] implies took[i] by {}
            }
        }
    }
}

/// A datagram's packets, entered: an Initial comes after no Handshake packet, of its datagram or an earlier one.
#[verifier::spinoff_prover]
proof fn lemma_run_early(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        initials_early(got_pkts(a)),
        quic::conn::initials_first(ps, took),
        (exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Initial) ==> forall|i: int|
            0 <= i < got_pkts(a).len() ==> !((#[trigger] got_pkts(a)[i]).kind is Handshake),
    ensures
        ({
            let l = got_pkts(got_run(top, cfg, tp, a, d, offs, gn, ps, took));
            &&& initials_early(l)
            &&& forall|j: int| 0 <= j < l.len() && (#[trigger] l[j]).kind is Handshake ==> (exists|i: int|
                0 <= i < got_pkts(a).len() && (#[trigger] got_pkts(a)[i]).kind is Handshake) || exists|i: int|
                0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake
        }),
    decreases took.len(),
{
    if took.len() > 0 {
        let (t, n) = (took.drop_last(), took.len() - 1);
        assert forall|i: int, j: int| 0 <= i < j < t.len() && #[trigger] t[i] && #[trigger] t[j] && ps[i].kind is Handshake implies !(ps[j].kind is Initial) by {
            assert(took[i] && took[j]);
        }
        if exists|i: int| 0 <= i < t.len() && #[trigger] t[i] && ps[i].kind is Initial {
            let i = choose|i: int| 0 <= i < t.len() && #[trigger] t[i] && ps[i].kind is Initial;
            assert(took[i]);
        }
        lemma_run_early(top, cfg, tp, a, d, offs, gn, ps, t);
        let b = got_run(top, cfg, tp, a, d, offs, gn, ps, t);
        let (m, l) = (got_pkts(b), got_pkts(got_run(top, cfg, tp, a, d, offs, gn, ps, took)));
        if took[n] {
            lemma_got_push(b, got_entry(top, cfg, tp, a, d, offs[n as int], gn, ps[n]));
            assert(l == m.push(ps[n]));
        }
        assert forall|j: int| 0 <= j < l.len() && (#[trigger] l[j]).kind is Handshake implies (exists|i: int|
            0 <= i < got_pkts(a).len() && (#[trigger] got_pkts(a)[i]).kind is Handshake) || exists|i: int|
            0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake by {
            if j < m.len() {
                assert(m[j] == l[j]);
                if !(exists|i: int| 0 <= i < got_pkts(a).len() && (#[trigger] got_pkts(a)[i]).kind is Handshake) {
                    let i = choose|i: int| 0 <= i < t.len() && #[trigger] t[i] && ps[i].kind is Handshake;
                    assert(took[i]);
                }
            } else {
                assert(took[n]);
            }
        }
        reveal(initials_early);
        assert forall|i: int, j: int| 0 <= i < j < l.len() && (#[trigger] l[i]).kind is Handshake implies !((#[trigger] l[j]).kind is Initial) by {
            assert(m[i] == l[i]);
            if j < m.len() {
                assert(m[j] == l[j]);
            } else if ps[n].kind is Initial {
                assert(took[n]);
                let q = choose|q: int| 0 <= q < t.len() && #[trigger] t[q] && ps[q].kind is Handshake;
                assert(took[q]);
            }
        }
    }
}

/// ... of a datagram given to a connection whose log is `a`.
#[verifier::spinoff_prover]
proof fn lemma_step_early(top: nat, v: SpecQuicServer, c1: SpecConn, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, d: Seq<u8>, offs: Seq<nat>, gn: nat, path: PathId, len: usize,
    ps: Seq<SpecPlain>, took: Seq<bool>, e: Option<(u64, SpecPlain)>)
    requires
        rx_ready(v),
        c1.v_dgram_in(v.h3s.conn, ps, took, e),
        quic::conn::conn_marked(v.h3s.conn, c1, path, len, ps, e, took),
    ensures
        initials_early(got_pkts(got_run(top, cfg, tp, v.log, d, offs, gn, ps, took))),
{
    let (c0, a, h) = (v.h3s.conn, v.log, PacketKind::Handshake);
    quic::conn::lemma_marked_initials(c0, c1, path, len, ps, e, took);
    lemma_unfold_v_dgram_in(c1, c0, ps, took, e);
    reveal(rx_ready);
    reveal(taken_same);
    if exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Initial {
        assert(c0.v_live(PacketKind::Initial));
        assert forall|pn: u64| !#[trigger] was_got(a, h, pn) by {
            assert(!c0.v_recv(h).received_pns().contains(pn));
        }
        lemma_no_hs(a);
    }
    lemma_run_early(top, cfg, tp, a, d, offs, gn, ps, took);
}

/// A connection that after the datagram holds no Handshake packet processed none, but for the one that ended it.
#[verifier::spinoff_prover]
proof fn lemma_step_hs(top: nat, c0: SpecConn, c1: SpecConn, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>,
    gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>, e: Option<(u64, SpecPlain)>)
    requires
        taken_same(c0, a),
        c0.v_phase_spec() is Open,
        c1.v_dgram_in(c0, ps, took, e),
        c1.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty(),
    ensures
        hs_final(got_pkts(got_run(top, cfg, tp, a, d, offs, gn, ps, took))),
{
    reveal(taken_same);
    lemma_unfold_v_dgram_in(c1, c0, ps, took, e);
    let h = PacketKind::Handshake;
    assert forall|pn: u64| !#[trigger] was_got(a, h, pn) by {
        if was_got(a, h, pn) {
            assert(c0.v_recv(h).received_pns().contains(pn));
            assert(c1.v_recv(h).received_pns().contains(pn));
        }
    }
    lemma_no_hs(a);
    assert forall|i: int, j: int| 0 <= i < j < took.len() && #[trigger] took[i] && #[trigger] took[j] implies !(ps[i].kind is Handshake) by {
        assert(c1.v_recv(ps[i].kind).received_pns().contains(ps[i].pn));
    }
    lemma_run_hs(top, cfg, tp, a, d, offs, gn, ps, took);
}

/// The connection holds the packets it held and those `took` marks: the log, extended by them, is still the connection's.
#[verifier::spinoff_prover]
proof fn lemma_taken_step(c0: SpecConn, c1: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>,
    e: Option<(u64, SpecPlain)>)
    requires
        taken_same(c0, a),
        none_refused(a) ==> none_refused(b),
        odcid_of(b) == odcid_of(a),
        c0.v_phase_spec() is Open,
        c1.v_dgram_in(c0, ps, took, e),
        c1.v_phase_spec() is Open ==> c1.v_dgram_took(c0, path, ps, took),
        c1.v_live(PacketKind::Handshake) ==> c0.v_live(PacketKind::Handshake),
        rx_pkts(c1) == got_pkts(b),
        c1.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty() ==> hs_final(got_pkts(b)),
        initials_early(got_pkts(b)),
        forall|k: PacketKind, pn: u64| #[trigger] was_got(b, k, pn) <==> was_got(a, k, pn) || took_pn(ps, took, k, pn),
        forall|k: PacketKind| #[trigger] got_crypto(b, k) == got_crypto(a, k) + taken_crypto(ps, took, k),
    ensures
        taken_same(c1, b),
{
    hide(took_pn);
    reveal(taken_same);
    lemma_none_said(c1, b);
    lemma_unfold_v_dgram_in(c1, c0, ps, took, e);
    assert forall|k: PacketKind, pn: u64| #[trigger] c1.v_recv(k).received_pns().contains(pn) implies was_got(b, k, pn) by {
        if c0.v_recv(k).received_pns().contains(pn) {
            assert(was_got(a, k, pn));
        }
    }
    if c1.v_live(PacketKind::Initial) {
        assert forall|pn: u64| !#[trigger] was_got(b, PacketKind::Handshake, pn) by {
            assert(!was_got(a, PacketKind::Handshake, pn));
            if took_pn(ps, took, PacketKind::Handshake, pn) {
                reveal(took_pn);
                assert(quic::conn::took_hs(ps, took));
            }
        }
    }
    assert(initial_taken(c1, b)) by {
        let h = PacketKind::Handshake;
        if c1.v_live(h) && !c1.v_live(PacketKind::Initial) {
            if c0.v_live(PacketKind::Initial) {
                assert(quic::conn::took_hs(ps, took));
                let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake;
                assert(took_pn(ps, took, h, ps[i].pn)) by {
                    reveal(took_pn);
                }
                assert(was_got(b, h, ps[i].pn));
            } else {
                let pn = choose|pn: u64| #[trigger] was_got(a, h, pn);
                assert(was_got(b, h, pn));
            }
        }
    }
    if c1.v_phase_spec() is Open {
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

/// The packets taken are no refusals.
proof fn lemma_gots_none(a: Seq<TlsCall>, g: Seq<TlsCall>, d: Seq<u8>)
    requires
        gots_of(a, g, d),
    ensures
        none_refused(a) ==> none_refused(g),
{
    reveal(none_refused);
    reveal(gots_of);
    reveal(log_ext);
    if none_refused(a) {
        assert forall|i: int| 0 <= i < g.len() implies !(#[trigger] g[i] is Bad) by {
            if i < a.len() {
                assert(g[i] == a[i]);
            }
        }
    }
}

/// A packet marked is an entry of the run.
proof fn lemma_run_has(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>, i: int)
    requires
        0 <= i < took.len(),
        took[i],
    ensures
        ({
            let b = got_run(top, cfg, tp, a, d, offs, gn, ps, took);
            exists|j: int| a.len() <= j < b.len() && (#[trigger] b[j] matches TlsCall::Got { p, .. } && p == ps[i])
        }),
        got_run(top, cfg, tp, a, d, offs, gn, ps, took).len() >= a.len(),
    decreases took.len(),
{
    let t = took.drop_last();
    let c = got_run(top, cfg, tp, a, d, offs, gn, ps, t);
    let b = got_run(top, cfg, tp, a, d, offs, gn, ps, took);
    if i == took.len() - 1 {
        lemma_run_len(top, cfg, tp, a, d, offs, gn, ps, t);
        assert(b[c.len() as int] matches TlsCall::Got { p, .. } && p == ps[i]);
    } else {
        assert(t[i]);
        lemma_run_has(top, cfg, tp, a, d, offs, gn, ps, t, i);
        let j = choose|j: int| a.len() <= j < c.len() && (#[trigger] c[j] matches TlsCall::Got { p, .. } && p == ps[i]);
        assert(b[j] == c[j]);
    }
}

/// A packet entered was marked.
proof fn lemma_run_took(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>) -> (z: int)
    requires
        got_new(a, got_run(top, cfg, tp, a, d, offs, gn, ps, took)),
    ensures
        0 <= z < took.len() && took[z],
    decreases took.len(),
{
    reveal(got_new);
    if took.len() > 0 && !took.last() {
        let t = took.drop_last();
        let z = lemma_run_took(top, cfg, tp, a, d, offs, gn, ps, t);
        assert(took[z] == t[z]);
        z
    } else {
        took.len() - 1
    }
}

/// ... and with none entered none was.
proof fn lemma_run_none(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        !got_new(a, got_run(top, cfg, tp, a, d, offs, gn, ps, took)),
    ensures
        forall|z: int| 0 <= z < took.len() ==> !#[trigger] took[z],
    decreases took.len(),
{
    if took.len() > 0 {
        let t = took.drop_last();
        let (b, c) = (got_run(top, cfg, tp, a, d, offs, gn, ps, t), got_run(top, cfg, tp, a, d, offs, gn, ps, took));
        lemma_run_len(top, cfg, tp, a, d, offs, gn, ps, t);
        assert(!took.last() && !got_new(a, b)) by {
            reveal(got_new);
            if took.last() {
                assert(c[b.len() as int] is Got);
            }
        }
        lemma_run_none(top, cfg, tp, a, d, offs, gn, ps, t);
        assert forall|z: int| 0 <= z < took.len() implies !#[trigger] took[z] by {
            if z < t.len() {
                assert(t[z] == took[z]);
            }
        }
    }
}

proof fn lemma_run_len(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    ensures
        got_run(top, cfg, tp, a, d, offs, gn, ps, took).len() >= a.len(),
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_run_len(top, cfg, tp, a, d, offs, gn, ps, took.drop_last());
    }
}

/// The entry of the packet a datagram was refused for, after those it processed (`g`): the log the connection's close is for.
#[verifier::spinoff_prover]
proof fn lemma_rx_refused(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    c1: SpecConn, took: Seq<bool>, g: Seq<TlsCall>, code: u64) -> (b: Seq<TlsCall>)
    requires
        rx_ready(v),
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        v.log.len() > 0,
        none_refused(g),
        acts_ok(v.tls.cfg, v.tls.tp, g),
        gots_of(v.log, g, d),
        rx_ext(v.log, g, d),
        odcid_of(g) == odcid_of(v.log),
        taken_same(c1, g),
        forall|k: PacketKind, pn: u64| #[trigger] was_got(g, k, pn) <==> was_got(v.log, k, pn) || took_pn(ps, took, k, pn),
        c1.v_phase_spec() is Closing,
        rx_pkts(c1) == got_pkts(g),
        c1.v_close_spec() matches Some((app, c, _)) && !app && c == code,
        judged_clean(c1),
        e is Some && c1.v_refused_new(v.h3s.conn, ps, took, e->Some_0.1),
        quic::conn::initial_first(ps, took, e->Some_0.1),
        quic::rfc_conn::none_closes(c1.rx_log),
        e->Some_0.0 == code,
    ensures
        acts_ok(v.tls.cfg, v.tls.tp, b),
        odcid_of(b) == odcid_of(v.log),
        rx_ext(v.log, b, d),
        taken_same(c1, b),
        reason_in(v.h3s.conn.v_out_log(), v.log, b, code),
        b == g.push(b.last()) && (b.last() matches TlsCall::Bad { p, code: x, .. } && p == e->Some_0.1 && x == code),
        app_alone(ks) && only_app(v.log, g) ==> only_app(v.log, b),
        pkt_of(b.last()) matches Some((x, gen, p)) && x == d && gen_is(dgram_gen(v, d), gen, p),
{
    hide(rx_from);
    let gn = dgram_gen(v, d);
    let (cfg, tp, a, c0) = (v.tls.cfg, v.tls.tp, v.log, v.h3s.conn);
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
    assert(h.kind is Initial ==> forall|pn: u64| !#[trigger] was_got(g, PacketKind::Handshake, pn)) by {
        reveal(taken_same);
    }
    lemma_bad_later(cfg, tp, a, g, d, gn, code, h);
    let x = bad_entry(cfg, tp, a, d, gn, code, h);
    assert(rx_from(x, d) && seen_from(x, a.len())) by {
        reveal(rx_from);
    }
    assert(pkt_of(x) matches Some((y, gen, p)) && y == d && gen_is(gn, gen, p)) by {
        reveal(refuses);
    }
    lemma_acts_push(cfg, tp, g, x);
    lemma_rx_push(a, g, d, x);
    lemma_got_push(g, x);
    let b = g.push(x);
    assert(h.kind is Initial ==> !hs_among(g)) by {
        reveal(rx_ready);
        reveal(taken_same);
        if h.kind is Initial && hs_among(g) {
            let pn = choose|pn: u64| #[trigger] was_got(g, PacketKind::Handshake, pn);
            assert(!was_got(a, PacketKind::Handshake, pn));
            reveal(took_pn);
        }
    }
    assert(taken_same(c1, b)) by {
        reveal(taken_same);
        reveal(rx_ext);
        reveal(log_ext);
        lemma_got_push(g, x);
        lemma_initial_push(c1, g, x);
        lemma_unclosed_rx(c1);
        lemma_said_push(c1, g, x);
    }
    assert(a.len() <= g.len()) by {
        reveal(rx_ext);
        reveal(log_ext);
    }
    assert(closes_for(c0.v_out_log(), b[g.len() as int], code));
    if app_alone(ks) && only_app(a, g) {
        reveal(only_app);
        assert(h.kind is OneRtt);
        assert forall|i: int| a.len() <= i < g.len() implies g[i] == #[trigger] b[i] by {}
    }
    b
}

/// Each entry that `b` adds to `a` is a packet of `ps` or the refused one (`e`), and came to `c` (`came_to`); a 1-RTT one under the
/// keys of number `gn`.
#[verifier::opaque]
pub open spec fn enters(c: SpecConn, d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|i: int| a.len() <= i < b.len() ==> entered(c, d, gn, ps, e, #[trigger] b[i])
}

pub open spec fn entered(c: SpecConn, d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, x: TlsCall) -> bool {
    &&& pkt_of(x) matches Some((y, gen, p)) && y == d && gen_is(gn, gen, p) && came_to(c, d, p)
    &&& x matches TlsCall::Got { p, .. } ==> exists|j: int| 0 <= j < ps.len() && #[trigger] ps[j] == p
    &&& x matches TlsCall::Bad { p, code, .. } ==> e matches Some((c0, h)) && h == p && c0 == code
}

/// `on_datagram` keeps the client's first connection IDs.
proof fn lemma_step_ids(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(c0, c1, path, len, ps, e, now, rand),
    ensures
        c1.hs.ids == c0.hs.ids,
        c1.v_odcid_spec() == c0.v_odcid_spec(),
{
    lemma_unfold_v_odcid_spec(c0);
    lemma_unfold_v_odcid_spec(c1);
}

/// The packets processed came to the connection.
#[verifier::spinoff_prover]
proof fn lemma_enters_gots(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, now: u64, rand: Seq<u8>, d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, took: Seq<bool>, a: Seq<TlsCall>, g: Seq<TlsCall>)
    requires
        conn_step_on_datagram(c0, c1, path, len, ps, e, now, rand),
        took.len() == ps.len(),
        c1.v_dgram_in(c0, ps, took, e),
        quic::conn::conn_marked(c0, c1, path, len, ps, e, took),
        run_pkts(d, gn, ps, took, a, g),
    ensures
        len == d.len() || len == 0 ==> enters(c1, d, gn, ps, e, a, g),
{
    hide(conn_step_on_datagram);
    lemma_step_ids(c0, c1, path, len, ps, e, now, rand);
    lemma_unfold_v_dgram_in(c1, c0, ps, took, e);
    reveal(run_pkts);
    reveal(enters);
    reveal(quic::conn::conn_marked);
    if len == d.len() || len == 0 {
        assert forall|i: int| a.len() <= i < g.len() implies entered(c1, d, gn, ps, e, #[trigger] g[i]) by {
            let j = choose|j: int| 0 <= j < took.len() && #[trigger] took[j] && ps[j] == g[i]->Got_p;
            assert(quic::conn::first_fits(c0, len, ps[j]));
        }
    }
}

/// And so did the one refused.
#[verifier::spinoff_prover]
proof fn lemma_enters_bad(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, now: u64, rand: Seq<u8>, d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, took: Seq<bool>, a: Seq<TlsCall>, g: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        conn_step_on_datagram(c0, c1, path, len, ps, e, now, rand),
        quic::conn::conn_marked(c0, c1, path, len, ps, e, took),
        c0.v_phase_spec() is Open,
        c1.v_phase_spec() is Closing,
        e is Some && c1.v_refused_new(c0, ps, took, e->Some_0.1) && quic::conn::first_fits(c0, len, e->Some_0.1),
        b == g.push(b.last()),
        b.last() matches TlsCall::Bad { p, code, .. } && p == e->Some_0.1 && code == e->Some_0.0,
        pkt_of(b.last()) matches Some((x, gen, p)) && x == d && gen_is(gn, gen, p),
        len == d.len() || len == 0 ==> enters(c1, d, gn, ps, e, a, g),
    ensures
        len == d.len() || len == 0 ==> enters(c1, d, gn, ps, e, a, b),
{
    hide(conn_step_on_datagram);
    lemma_step_ids(c0, c1, path, len, ps, e, now, rand);
    lemma_unfold_v_refused_new(c1, c0, ps, took, e->Some_0.1);
    reveal(enters);
    reveal(quic::conn::conn_marked);
    if len == d.len() || len == 0 {
        assert forall|i: int| a.len() <= i < b.len() implies entered(c1, d, gn, ps, e, #[trigger] b[i]) by {
            if i < g.len() {
                assert(b[i] == g[i]);
            } else {
                assert(b[i] == b.last());
                assert(quic::conn::first_fits(c0, len, e->Some_0.1));
            }
        }
    }
}

/// What the walk says of the key phase's record: its 1-RTT packets are numbered below those opened before with newer keys, and
/// recorded once handed over.
#[verifier::opaque]
pub open spec fn walk_rests(o: Option<SpecKeyPhase>, n: Option<SpecKeyPhase>, gn: nat, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>) -> bool {
    &&& forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt ==> (o matches Some(k) && rx_below(k.rx, gn, ps[i].pn)) && (n matches Some(k)
        && k.rx.contains((ps[i].pn, gn)))
    &&& e matches Some((_, h)) ==> h.kind is OneRtt ==> (o matches Some(k) && rx_below(k.rx, gn, h.pn))
    &&& e matches Some((c, h)) ==> c == quic::codes::KEY_UPDATE_ERROR ==> h.kind is OneRtt && (o matches Some(k) && early_of(k, gn, h.pn))
}

/// The walk stopped at a packet with KEY_UPDATE_ERROR: by the key phase it began with.
#[verifier::spinoff_prover]
proof fn lemma_walk_early(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, lg: Seq<Option<u64>>, h: SpecPlain)
    requires
        kp_inv(k),
        refused_in(d, ks, Some(k), lg, quic::codes::KEY_UPDATE_ERROR, h),
    ensures
        h.kind is OneRtt,
        early_of(k, short_gen(k, d, lg[2]), h.pn),
{
    hide(quic::protect::rfc_unprotect);
    hide(short_gen);
    hide(kp_bit);
    hide(kp_pn);
    hide(packet_at);
    let c = quic::codes::KEY_UPDATE_ERROR;
    let off = choose|off: nat| refused_at(d, off, ks, Some(k), lg, c, h);
    let l = lg[quic::conn::space_idx(h.kind)];
    let key = keys_at(ks, Some(k), d, off, h.kind, l);
    quic::protect::lemma_unprotect_wf(d.skip(off as int), Seq::new(3, |i: int| if i == quic::conn::space_idx(h.kind) { Some(key) } else { None }), Seq::new(3, |i: int| l));
    lemma_short_gen(d, off, ks, k, lg, c, h);
    let sel = sel_at(k, d, off, lg[2]);
    assert(kp_refused(k, sel, h.pn));
    if kp_late(k, sel, h.pn) {
        lemma_late_rx(k, sel, h.pn);
    }
}

/// A packet too late is one after a packet of older keys numbered above it.
#[verifier::spinoff_prover]
proof fn lemma_late_rx(k: SpecKeyPhase, sel: KeySel, pn: u64)
    requires
        kp_inv(k),
        kp_late(k, sel, pn),
        sel is Prev ==> k.prev_rx is Some,
    ensures
        exists|z: (u64, nat)| #[trigger] k.rx.contains(z) && z.1 < gen_sel(k.gen, sel) && z.0 > pn,
{
    reveal(kp_history);
    reveal(top_of);
    let g = gen_sel(k.gen, sel);
    let t = match sel {
        KeySel::Cur => k.top_prev,
        KeySel::Next => k.top,
        KeySel::Prev => k.top_older,
    };
    assert(top_of(k.rx, t, g as int));
    let i = choose|i: int| 0 <= i < k.rx.len() && (#[trigger] k.rx[i]).1 < g && k.rx[i].0 == t;
    assert(k.rx.contains(k.rx[i]));
}

/// The entries' numbers against the key phase, from the walk's.
#[verifier::spinoff_prover]
proof fn lemma_rests(o: Option<SpecKeyPhase>, n: Option<SpecKeyPhase>, c: SpecConn, d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        walk_rests(o, n, gn, ps, e),
        enters(c, d, gn, ps, e, a, b),
    ensures
        rest_logged(o, n, c, a, b),
{
    hide(rx_below);
    hide(came_to);
    reveal(walk_rests);
    reveal(enters);
    reveal(rest_logged);
    assert forall|i: int| a.len() <= i < b.len() implies rest_entry(o, n, c, gn, #[trigger] b[i]) by {
        assert(entered(c, d, gn, ps, e, b[i]));
        if let TlsCall::Got { p, .. } = b[i] {
            let j = choose|j: int| 0 <= j < ps.len() && #[trigger] ps[j] == p;
        }
    }
    assert(rest_new(o, n, c, gn, a, b));
}

/// The walk under the keys held.
#[verifier::spinoff_prover]
proof fn lemma_walk_rests(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, nn: SpecKeyPair, d: Seq<u8>, now: u64, pto: u64)
    requires
        kp_ok(v),
        v.keys.len() == 3,
        keys_from(v, ks),
    ensures
        ({
            let r = rfc_open_datagram_kp(d, ks, v.kp, v.failed_lh, largest3(v.h3s.conn), nn, now, pto);
            walk_rests(v.kp, r.1, dgram_gen(v, d), r.0.packets, r.0.error)
        }),
{
    hide(rfc_open_datagram_kp);
    hide(short_gen);
    hide(rx_below);
    let lg = largest3(v.h3s.conn);
    let r = rfc_open_datagram_kp(d, ks, v.kp, v.failed_lh, lg, nn, now, pto);
    lemma_walk_opened(d, ks, v.kp, v.failed_lh, lg, nn, now, pto);
    reveal(walk_rests);
    assert(v.kp is Some <==> v.keys[2] is Some) by {
        reveal(kp_ok);
    }
    if let Some(k) = v.kp {
        assert(kp_inv(k)) by {
            reveal(kp_ok);
        }
        lemma_walk_rises(d, ks, k, lg, r.0.packets, r.0.error);
        if let Some((c, h)) = r.0.error {
            if c == quic::codes::KEY_UPDATE_ERROR {
                assert(refused_in(d, ks, Some(k), lg, c, h)) by {
                    reveal(walk_ok);
                }
                lemma_walk_early(d, ks, k, lg, h);
            }
        }
        lemma_walk_rx(d, ks, k, v.failed_lh, lg, nn, now, pto);
        reveal(rx_has);
    } else {
        lemma_walk_no_app(d, ks, lg, r.0.packets, r.0.error);
        lemma_walk_wf(d, ks, None, lg, r.0.packets, r.0.error);
    }
}

/// No 1-RTT keys, no 1-RTT packet.
proof fn lemma_walk_no_app(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
    requires
        walk_ok(d, ks, None, lg, ps, e),
        ks.len() == 3 && ks[2] is None,
    ensures
        forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt),
        e matches Some((_, h)) ==> !(h.kind is OneRtt),
{
    hide(unprotected_at);
    reveal(walk_ok);
    assert forall|i: int| 0 <= i < ps.len() implies !((#[trigger] ps[i]).kind is OneRtt) by {
        assert(opened_in(d, ks, None, lg, ps[i]));
    }
}

/// Loss recovery took the ACK frames of the packets entered.
#[verifier::spinoff_prover]
proof fn lemma_dgram_ran(top: nat, v: SpecQuicServer, c1: SpecConn, d: Seq<u8>, offs: Seq<nat>, path: PathId, len: usize, ps: Seq<SpecPlain>, took: Seq<bool>,
    e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        tp_logged(v.h3s.conn, v.log),
        v.h3s.conn.v_phase_spec() is Open,
        conn_step_on_datagram(v.h3s.conn, c1, path, len, ps, e, now, rand),
        c1.v_phase_spec() is Open ==> c1.v_dgram_took(v.h3s.conn, path, ps, took),
        quic::rfc_conn::conn_took_logged(v.h3s.conn, c1, path, len, now, ps, e, took),
    ensures
        conn_ran(v.h3s.conn.ld, c1, v.log, got_run(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took)),
        conn_cut(v.h3s.conn, c1, v.log, got_run(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took)),
{
    lemma_dgram_cut(top, v, c1, d, offs, path, len, ps, took, e, now, rand);
    let c0 = v.h3s.conn;
    if c1.v_phase_spec() is Open {
        assert(c1.v_peer_ack_tp_spec() == c0.v_peer_ack_tp_spec()) by {
            lemma_unfold_v_peer_ack_tp_spec(c0);
            lemma_unfold_v_peer_ack_tp_spec(c1);
            lemma_unfold_v_peer_mad_spec(c0);
            lemma_unfold_v_peer_mad_spec(c1);
        }
        lemma_unfold_v_dgram_took(c1, c0, path, ps, took);
        lemma_unfold_v_now_spec(c1);
        lemma_ran_gots(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took, c0.ld, c1.ld, c1.v_now_spec());
        let b = got_run(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took);
        if c1.rs is Some && got_new(v.log, b) {
            quic::api_spec::ld_marks::lemma_rs_datagram(c0, c1, path, len, ps, e, now, rand);
            let z = lemma_run_took(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took);
            quic::api_spec::ld_marks::lemma_renewed_datagram(c0, c1, path, len, ps, e, now, rand, took, z);
        } else if c1.rs is Some {
            quic::api_spec::ld_marks::lemma_rs_datagram(c0, c1, path, len, ps, e, now, rand);
            lemma_run_none(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took);
            quic::api_spec::ld_marks::lemma_unrenewed_datagram(c0, c1, path, len, ps, e, now, rand, took);
        }
    }
}

/// ... and of the packet that ended the connection, the first few.
#[verifier::spinoff_prover]
proof fn lemma_dgram_cut(top: nat, v: SpecQuicServer, c1: SpecConn, d: Seq<u8>, offs: Seq<nat>, path: PathId, len: usize, ps: Seq<SpecPlain>, took: Seq<bool>,
    e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        tp_logged(v.h3s.conn, v.log),
        v.h3s.conn.v_phase_spec() is Open,
        conn_step_on_datagram(v.h3s.conn, c1, path, len, ps, e, now, rand),
        quic::rfc_conn::conn_took_logged(v.h3s.conn, c1, path, len, now, ps, e, took),
    ensures
        conn_cut(v.h3s.conn, c1, v.log, got_run(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took)),
{
    let c0 = v.h3s.conn;
    assert(c1.v_peer_ack_tp_spec() == c0.v_peer_ack_tp_spec()) by {
        lemma_unfold_v_peer_ack_tp_spec(c0);
        lemma_unfold_v_peer_ack_tp_spec(c1);
        lemma_unfold_v_peer_mad_spec(c0);
        lemma_unfold_v_peer_mad_spec(c1);
    }
    lemma_unfold_v_now_spec(c1);
    reveal(quic::rfc_conn::conn_took_logged);
    lemma_cut_gots(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took, c0.ld, c1.ld, c1.v_now_spec());
    reveal(conn_cut);
}

/// The packet refused, entered last.
proof fn lemma_conn_cut_bad(o: SpecConn, c: SpecConn, a: Seq<TlsCall>, g: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        conn_cut(o, c, a, g),
        b == g.push(b.last()),
        b.last() is Bad,
    ensures
        conn_cut(o, c, a, b),
{
    assert(b.take(g.len() as int) =~= g);
    reveal(conn_cut);
    if o.v_phase_spec() is Open && !(c.v_phase_spec() is Open) {
        quic::api_spec::ld_frames::lemma_idle_refl(c.ld);
        assert(none_got(b, g.len() as int)) by {
            assert(b[b.len() - 1] == b.last());
        }
        lemma_cut_tail(o.ld, c.ld, c.ld, g, b, a.len(), c.v_now_spec());
    }
}

/// No entry since the log `a`, and no step a frame made.
proof fn lemma_conn_cut_none(o: SpecConn, c: SpecConn, a: Seq<TlsCall>)
    requires
        quic::api_spec::ld_frames::ld_idle(o.ld, c.ld),
    ensures
        conn_cut(o, c, a, a),
{
    lemma_ran_none(o.ld, c.ld, a, c.v_now_spec());
    lemma_cut_ran(o.ld, c.ld, a, a.len(), c.v_now_spec());
    reveal(conn_cut);
}

/// An open connection reads ACK Delays by what TLS answered: it was given the client's transport parameters with the
/// secrets of its flight (RFC 9001 §8.2).
#[verifier::spinoff_prover]
pub proof fn lemma_tp_logged(v: SpecQuicServer)
    requires
        qsg_core_ok(v),
        ran_ok(v.log, v.tls),
        tls::rfc8446::rfc8446_server(v.tls.cfg, v.tls.tp, v.tls.wire),
        tls::api_spec::tls_left_ok(v.tls),
    ensures
        tp_logged(v.h3s.conn, v.log),
{
    let c = v.h3s.conn;
    if c.v_phase_spec() is Open {
        lemma_params_given(v);
        lemma_unfold_v_peer_ack_tp_spec(c);
        lemma_unfold_v_peer_mad_spec(c);
        assert(v.tls.wire.peer_tp == tls::rfc8446_run::params_in(answers(v.log))) by {
            reveal(ran_ok);
        }
        reveal(ack_tp_in);
    }
}

/// The client's parameters go on TLS's record with the handshake secrets.
#[verifier::spinoff_prover]
proof fn lemma_params_secrets(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, w: tls::rfc8446::SpecHsWire)
    requires
        tls::rfc8446::rfc8446_server(cfg, tp, w),
        w.peer_tp is Some,
    ensures
        w.hs is Some,
{
    reveal(tls::rfc8446::rfc8446_server);
    reveal(tls::rfc8446::rfc_flight_sent);
}

proof fn lemma_params_given(v: SpecQuicServer)
    requires
        qsg_core_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        tls::rfc8446::rfc8446_server(v.tls.cfg, v.tls.tp, v.tls.wire),
        tls::api_spec::tls_left_ok(v.tls),
    ensures
        v.tls.wire.peer_tp is Some <==> v.h3s.conn.hs.peer_tp is Some,
        tp_told(v.h3s.conn, v.tls),
{
    reveal(super::out::qsg_tp_ok);
    if v.tls.wire.peer_tp is Some {
        assert(!(v.tls.wire.out is Alert)) by {
            reveal(qsg_known_ok);
        }
        lemma_params_secrets(v.tls.cfg, v.tls.tp, v.tls.wire);
        reveal(qsg_known_ok);
        reveal(super::out::qsg_out_open);
        lemma_unfold_v_peer_tp_known_spec(v.h3s.conn);
    }
}

/// A datagram closes the connection without a reason phrase.
#[verifier::spinoff_prover]
proof fn lemma_dgram_wordless(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(c0, c1, path, len, ps, e, now, rand),
        c0.v_phase_spec() is Open,
        c1.v_phase_spec() is Closing,
    ensures
        c1.v_close_spec() matches Some((_, _, w)) && w.len() == 0,
{
    reveal(conn_step_on_datagram);
}

/// What the connection processed over the datagram is what its log took.
#[verifier::spinoff_prover]
proof fn lemma_rx_same(top: nat, v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, offs: Seq<nat>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, c1: SpecConn, path: PathId,
    len: usize, now: u64, rand: Seq<u8>, took: Seq<bool>, g: Seq<TlsCall>)
    requires
        rx_ready(v),
        v.h3s.conn.v_phase_spec() is Open,
        conn_step_on_datagram(v.h3s.conn, c1, path, len, ps, e, now, rand),
        took.len() == ps.len(),
        c1.v_dgram_in(v.h3s.conn, ps, took, e),
        c1.v_phase_spec() is Open ==> c1.v_dgram_took(v.h3s.conn, path, ps, took),
        quic::conn::conn_marked(v.h3s.conn, c1, path, len, ps, e, took),
        c1.rx_log == v.h3s.conn.rx_log + quic::rfc_conn::marked_pkts(path, quic::rfc_conn::rx_time(v.h3s.conn, now), v.h3s.conn.out_log.len(), ps, took),
        g == got_run(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took),
        gots_of(v.log, g, d),
        odcid_of(g) == odcid_of(v.log),
        forall|k: PacketKind, pn: u64| #[trigger] was_got(g, k, pn) <==> was_got(v.log, k, pn) || took_pn(ps, took, k, pn),
        forall|k: PacketKind| #[trigger] got_crypto(g, k) == got_crypto(v.log, k) + taken_crypto(ps, took, k),
    ensures
        rx_pkts(c1) == got_pkts(g),
        taken_same(c1, g),
{
    hide(conn_step_on_datagram);
    hide(got_run);
    let gn = dgram_gen(v, d);
    let (cfg, tp, a, c0) = (v.tls.cfg, v.tls.tp, v.log, v.h3s.conn);
    lemma_gots_kept(v, c1, d, offs, ps, took, path, g, top, now);
    lemma_gots_none(a, g, d);
    assert(link_ok(v)) by {
        reveal(rx_ready);
    }
    if c1.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty() {
        lemma_step_hs(top, c0, c1, cfg, tp, a, d, offs, gn, ps, took, e);
    }
    lemma_step_early(top, v, c1, cfg, tp, d, offs, dgram_gen(v, d), path, len, ps, took, e);
    lemma_hs_stays(c0, c1, path, len, ps, e, now, rand);
    lemma_taken_step(c0, c1, a, g, path, ps, took, e);
}

/// The datagram's first packet leads its entries, or the one refused will (`lemma_rx_bad`).
#[verifier::spinoff_prover]
proof fn lemma_rx_first(v: SpecQuicServer, d: Seq<u8>, offs: Seq<nat>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, c1: SpecConn, path: PathId,
    len: usize, now: u64, rand: Seq<u8>, top: nat, took: Seq<bool>, g: Seq<TlsCall>)
    requires
        v.h3s.conn.v_phase_spec() is Open,
        conn_step_on_datagram(v.h3s.conn, c1, path, len, ps, e, now, rand),
        took.len() == ps.len(),
        quic::conn::conn_marked(v.h3s.conn, c1, path, len, ps, e, took),
        g == got_run(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took),
    ensures
        ps.len() > 0 || !(c1.v_phase_spec() is Closing) ==> enters_first(v.h3s.conn, path, len, ps, e, v.log, g),
        ps.len() == 0 ==> g == v.log,
{
    hide(conn_step_on_datagram);
    hide(got_run);
    let gn = dgram_gen(v, d);
    let (cfg, tp, a, c0) = (v.tls.cfg, v.tls.tp, v.log, v.h3s.conn);
    reveal(enters_first);
    if ps.len() > 0 && c0.v_has_path(path) && c0.v_gate_spec(path, len, ps[0]) {
        quic::conn::lemma_first_marked(c0, c1, path, len, ps, e, took);
        lemma_run_first(top, cfg, tp, a, d, offs, gn, ps, took);
    }
    if ps.len() == 0 {
        assert(g == a) by {
            reveal(got_run);
        }
        assert(c0.v_has_path(path) && (e matches Some((_, h)) && c0.v_gate_spec(path, len, h)) ==> c1.v_phase_spec() is Closing) by {
            reveal(conn_step_on_datagram);
        }
    }
}

/// A frame of a packet taken is why the datagram closed the connection: that packet's entry gives the reason.
#[verifier::spinoff_prover]
proof fn lemma_rx_framed(v: SpecQuicServer, d: Seq<u8>, offs: Seq<nat>, ps: Seq<SpecPlain>, c1: SpecConn, top: nat, took: Seq<bool>, g: Seq<TlsCall>, code: u64)
    requires
        took.len() == ps.len(),
        g == got_run(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took),
        quic::rfc_conn::frame_ended(c1),
        exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && packet_refused(v.h3s.conn.v_out_log(), ps[i], code),
    ensures
        reason_in(v.h3s.conn.v_out_log(), v.log, g, code),
        closed_told(c1, v.log, g, code),
{
    let gn = dgram_gen(v, d);
    let (cfg, tp, a, c0) = (v.tls.cfg, v.tls.tp, v.log, v.h3s.conn);
    reveal(closed_told);
    let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && packet_refused(c0.v_out_log(), ps[i], code);
    lemma_run_has(top, cfg, tp, a, d, offs, gn, ps, took, i);
    let j = choose|j: int| a.len() <= j < g.len() && (#[trigger] g[j] matches TlsCall::Got { p, .. } && p == ps[i]);
    assert(closes_for(c0.v_out_log(), g[j], code));
}

/// Packets change nothing of how the log began.
proof fn lemma_gots_odcid(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, g: Seq<TlsCall>, d: Seq<u8>)
    requires
        acts_ok(cfg, tp, a),
        gots_of(a, g, d),
    ensures
        a.len() > 0,
        odcid_of(g) == odcid_of(a),
{
    assert(a.len() > 0) by {
        reveal(acts_ok);
    }
    reveal(gots_of);
    reveal(log_ext);
    assert(g[0] == a[0]);
}

/// `lemma_rx_log` where the packet refused is why the datagram closed the connection: its entry comes last.
#[verifier::spinoff_prover]
proof fn lemma_rx_bad(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, offs: Seq<nat>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, c1: SpecConn, path: PathId,
    len: usize, now: u64, rand: Seq<u8>, kp2: Option<SpecKeyPhase>, took: Seq<bool>, g: Seq<TlsCall>) -> (b: Seq<TlsCall>)
    requires
        rx_ready(v),
        link_ok(v),
        v.log.len() > 0,
        v.h3s.conn.v_phase_spec() is Open,
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        conn_step_on_datagram(v.h3s.conn, c1, path, len, ps, e, now, rand),
        took.len() == ps.len(),
        c1.v_dgram_in(v.h3s.conn, ps, took, e),
        quic::conn::conn_marked(v.h3s.conn, c1, path, len, ps, e, took),
        g == got_run(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took),
        gens_by(v.log, g, top_gen(kp2)),
        acts_ok(v.tls.cfg, v.tls.tp, g),
        gots_of(v.log, g, d),
        rx_ext(v.log, g, d),
        odcid_of(g) == odcid_of(v.log),
        rx_pkts(c1) == got_pkts(g),
        taken_same(c1, g),
        app_alone(ks) ==> only_app(v.log, g),
        run_pkts(d, dgram_gen(v, d), ps, took, v.log, g),
        enters_first(v.h3s.conn, path, len, ps, e, v.log, g) || ps.len() == 0 && g == v.log,
        forall|k: PacketKind, pn: u64| #[trigger] was_got(g, k, pn) <==> was_got(v.log, k, pn) || took_pn(ps, took, k, pn),
        c1.v_phase_spec() is Closing,
        c1.v_close_spec() matches Some((app, c, w)) && !app && w.len() == 0,
        none_refused(g),
        quic::conn::first_fits(v.h3s.conn, len, e->Some_0.1),
        quic::conn::initial_first(ps, took, e->Some_0.1),
        quic::rfc_conn::none_closes(c1.rx_log),
        judged_clean(c1),
        e is Some && c1.v_refused_new(v.h3s.conn, ps, took, e->Some_0.1) && e->Some_0.0 == c1.v_close_spec()->Some_0.1,
        conn_cut(v.h3s.conn, c1, v.log, g),
    ensures
        conn_ran(v.h3s.conn.ld, c1, v.log, b),
        conn_cut(v.h3s.conn, c1, v.log, b),
        acts_ok(v.tls.cfg, v.tls.tp, b),
        odcid_of(b) == odcid_of(v.log),
        rx_ext(v.log, b, d),
        taken_same(c1, b),
        reason_in(v.h3s.conn.v_out_log(), v.log, b, c1.v_close_spec()->Some_0.1) && closed_told(c1, v.log, b, c1.v_close_spec()->Some_0.1),
        app_alone(ks) ==> only_app(v.log, b),
        conn_rx_run(v.h3s.conn, c1, got_frames(b, v.log.len() as int)),
        enters_first(v.h3s.conn, path, len, ps, e, v.log, b),
        len == d.len() || len == 0 ==> enters(c1, d, dgram_gen(v, d), ps, e, v.log, b),
        gens_by(v.log, b, top_gen(kp2)),
        got_places(b) == got_places(g),
{
    hide(conn_step_on_datagram);
    hide(got_run);
    hide(conn_ran);
    let gn = dgram_gen(v, d);
    let (a, c0, top) = (v.log, v.h3s.conn, top_gen(kp2));
    let code = c1.v_close_spec()->Some_0.1;
    reveal(closed_told);
    reveal(enters_first);
    assert(e is Some && c1.v_refused_new(c0, ps, took, e->Some_0.1) && e->Some_0.0 == code);
    let b = lemma_cut_refused(v, ks, d, ps, e, c1, took, g, code, path, len, now, rand, top);
    assert(conn_ran(c0.ld, c1, a, b)) by {
        reveal(conn_ran);
    }
    assert(conn_rx_run(c0, c1, got_frames(b, a.len() as int))) by {
        reveal(conn_rx_run);
    }
    b
}

/// The frames of the packets processed, in the connection and in the log.
#[verifier::spinoff_prover]
proof fn lemma_rx_frames(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, c0: SpecConn, c1: SpecConn, d: Seq<u8>, offs: Seq<nat>, gn: nat, path: PathId, len: usize,
    ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>, took: Seq<bool>)
    requires
        conn_step_on_datagram(c0, c1, path, len, ps, e, now, rand),
        c1.v_phase_spec() is Open ==> c1.v_dgram_took(c0, path, ps, took),
    ensures
        conn_rx_run(c0, c1, got_frames(got_run(top, cfg, tp, a, d, offs, gn, ps, took), a.len() as int)),
{
    hide(conn_step_on_datagram);
    lemma_rx_run_took(c0, c1, path, len, ps, e, now, rand, took);
    lemma_run_frames(top, cfg, tp, a, d, offs, gn, ps, took);
}

/// Why the connection closed in that call: a packet it processed, or the one refused.
#[verifier::spinoff_prover]
proof fn lemma_shut_why(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>, took: Seq<bool>)
    requires
        conn_step_on_datagram(c0, c1, path, len, ps, e, now, rand),
        c0.v_phase_spec() is Open,
        c1.v_phase_spec() is Closing,
        c1.v_dgram_in(c0, ps, took, e),
        quic::conn::conn_marked(c0, c1, path, len, ps, e, took),
        ps.len() == 0 ==> quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(c1), c1.rx_log, c1.out_log) && quic::rfc_conn::none_closes(c1.rx_log),
        ps.len() > 0 ==> quic::rfc_conn::closed_why_of(c0, c1, len, ps, e, took),
    ensures
        c1.v_close_spec() matches Some((app, c, w)) && !app && w.len() == 0,
        ({
            let code = c1.v_close_spec()->Some_0.1;
            ||| quic::rfc_conn::frame_ended(c1) && exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && packet_refused(c0.v_out_log(), ps[i], code)
            ||| quic::conn::first_fits(c0, len, e->Some_0.1) && quic::conn::initial_first(ps, took, e->Some_0.1) && quic::rfc_conn::none_closes(c1.rx_log) && e is Some && c1.v_refused_new(c0, ps, took, e->Some_0.1) && e->Some_0.0 == code
                && judged_clean(c1)
        }),
{
    hide(conn_step_on_datagram);
    lemma_dgram_wordless(c0, c1, path, len, ps, e, now, rand);
    lemma_unfold_v_dgram_in(c1, c0, ps, took, e);
    lemma_unfold_v_closed_for(c1, c0, ps, took, e, c1.v_close_spec()->Some_0.1);
    reveal(quic::conn::conn_marked);
    reveal(judged_clean);
}

/// The run's log keeps the original connection ID, and its packets are the connection's.
#[verifier::spinoff_prover]
proof fn lemma_gots_kept(v: SpecQuicServer, c1: SpecConn, d: Seq<u8>, offs: Seq<nat>, ps: Seq<SpecPlain>, took: Seq<bool>, path: PathId,
    g: Seq<TlsCall>, top: nat, now: u64)
    requires
        rx_ready(v),
        g == got_run(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took),
        gots_of(v.log, g, d),
        c1.rx_log == v.h3s.conn.rx_log + quic::rfc_conn::marked_pkts(path, quic::rfc_conn::rx_time(v.h3s.conn, now), v.h3s.conn.out_log.len(), ps, took),
    ensures
        odcid_of(g) == odcid_of(v.log),
        rx_pkts(c1) == got_pkts(g),
{
    let c0 = v.h3s.conn;
    assert(v.log.len() > 0) by {
        reveal(rx_ready);
        reveal(acts_ok);
    }
    assert(odcid_of(g) == odcid_of(v.log)) by {
        reveal(gots_of);
        reveal(log_ext);
        assert(g[0] == v.log[0]);
    }
    assert(rx_pkts(c1) == got_pkts(g)) by {
        reveal(rx_ready);
        reveal(taken_same);
        lemma_run_pkts(top, v.tls.cfg, v.tls.tp, v.log, d, offs, dgram_gen(v, d), ps, took, path, quic::rfc_conn::rx_time(c0, now), c0.out_log.len(), c0.rx_log);
    }
}

/// `g`, and the packet the datagram was refused for.
#[verifier::spinoff_prover]
proof fn lemma_cut_refused(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    c1: SpecConn, took: Seq<bool>, g: Seq<TlsCall>, code: u64, path: PathId, len: usize, now: u64, rand: Seq<u8>, top: nat) -> (b: Seq<TlsCall>)
    requires
        rx_ready(v),
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        v.log.len() > 0,
        acts_ok(v.tls.cfg, v.tls.tp, g),
        gots_of(v.log, g, d),
        rx_ext(v.log, g, d),
        odcid_of(g) == odcid_of(v.log),
        taken_same(c1, g),
        forall|k: PacketKind, pn: u64| #[trigger] was_got(g, k, pn) <==> was_got(v.log, k, pn) || took_pn(ps, took, k, pn),
        v.h3s.conn.v_phase_spec() is Open,
        c1.v_phase_spec() is Closing,
        rx_pkts(c1) == got_pkts(g),
        c1.v_close_spec() matches Some((app, c, _)) && !app && c == code,
        judged_clean(c1),
        e is Some && c1.v_refused_new(v.h3s.conn, ps, took, e->Some_0.1),
        e->Some_0.0 == code,
        quic::conn::first_fits(v.h3s.conn, len, e->Some_0.1),
        conn_step_on_datagram(v.h3s.conn, c1, path, len, ps, e, now, rand),
        took.len() == ps.len(),
        c1.v_dgram_in(v.h3s.conn, ps, took, e),
        quic::conn::conn_marked(v.h3s.conn, c1, path, len, ps, e, took),
        run_pkts(d, dgram_gen(v, d), ps, took, v.log, g),
        gens_by(v.log, g, top),
        conn_cut(v.h3s.conn, c1, v.log, g),
        none_refused(g),
        quic::conn::initial_first(ps, took, e->Some_0.1),
        quic::rfc_conn::none_closes(c1.rx_log),
    ensures
        acts_ok(v.tls.cfg, v.tls.tp, b),
        odcid_of(b) == odcid_of(v.log),
        rx_ext(v.log, b, d),
        taken_same(c1, b),
        reason_in(v.h3s.conn.v_out_log(), v.log, b, code),
        b == g.push(b.last()) && (b.last() matches TlsCall::Bad { p, code: x, .. } && p == e->Some_0.1 && x == code),
        app_alone(ks) && only_app(v.log, g) ==> only_app(v.log, b),
        pkt_of(b.last()) matches Some((x, gen, p)) && x == d && gen_is(dgram_gen(v, d), gen, p),
        got_places(b) == got_places(g),
        b[g.len() as int] == b.last(),
        g.len() >= v.log.len(),
        gens_by(v.log, b, top),
        conn_cut(v.h3s.conn, c1, v.log, b),
        len == d.len() || len == 0 ==> enters(c1, d, dgram_gen(v, d), ps, e, v.log, b),
{
    let (c0, a, gn) = (v.h3s.conn, v.log, dgram_gen(v, d));
    let b = lemma_rx_refused(v, ks, d, ps, e, c1, took, g, code);
    assert(got_places(b) == got_places(g)) by {
        assert(b =~= g.push(b.last()));
        lemma_got_push(g, b.last());
    }
    assert(b[g.len() as int] == b.last());
    assert(g.len() >= a.len()) by {
        reveal(rx_ext);
        reveal(log_ext);
    }
    lemma_gens_bad(a, g, b.last(), top);
    lemma_conn_cut_bad(c0, c1, a, g, b);
    lemma_enters_gots(c0, c1, path, len, now, rand, d, gn, ps, e, took, a, g);
    lemma_enters_bad(c0, c1, path, len, now, rand, d, gn, ps, e, took, a, g, b);
    b
}

/// A datagram opens no space again.
proof fn lemma_hs_stays(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>)
    requires
        conn_step_on_datagram(c0, c1, path, len, ps, e, now, rand),
    ensures
        c1.v_live(PacketKind::Handshake) ==> c0.v_live(PacketKind::Handshake),
{
    assert(c1.v_live(PacketKind::Handshake) ==> c0.v_live(PacketKind::Handshake)) by {
        reveal(conn_step_on_datagram);
        let g = quic::crypto_count::plains_crypto(ps);
        lemma_unfold_v_crypto_kept_g(c1, c0, g);
        lemma_kept_told(c1, c0, None, g);
    }
}

/// The log over one datagram given to `on_datagram`: the packets it processed, then, if that is why it closed, the one refused.
#[verifier::spinoff_prover]
pub proof fn lemma_rx_log(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, offs: Seq<nat>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    c1: SpecConn, path: PathId, len: usize, now: u64, rand: Seq<u8>, kp2: Option<SpecKeyPhase>) -> (b: Seq<TlsCall>)
    requires
        rx_ready(v),
        link_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        opened_by(d, ks, v.kp, largest3(v.h3s.conn), kp2, ps),
        conn_step_on_datagram(v.h3s.conn, c1, path, len, ps, e, now, rand),
        tp_logged(v.h3s.conn, v.log),
        opens_each(d, ks, v.kp, largest3(v.h3s.conn), ps, offs),
    ensures
        placed_told(v.h3s.conn, c1, path, len, now, ps, e, offs, v.log, b),
        conn_ran(v.h3s.conn.ld, c1, v.log, b),
        conn_cut(v.h3s.conn, c1, v.log, b),
        acts_ok(v.tls.cfg, v.tls.tp, b),
        odcid_of(b) == odcid_of(v.log),
        rx_ext(v.log, b, d),
        taken_same(c1, b),
        c1.v_phase_spec() is Closing ==> (c1.v_close_spec() matches Some((app, c, w)) && !app && w.len() == 0 && reason_in(v.h3s.conn.v_out_log(), v.log, b, c)
            && closed_told(c1, v.log, b, c)),
        app_alone(ks) ==> only_app(v.log, b),
        conn_rx_run(v.h3s.conn, c1, got_frames(b, v.log.len() as int)),
        enters_first(v.h3s.conn, path, len, ps, e, v.log, b),
        len == d.len() || len == 0 ==> enters(c1, d, dgram_gen(v, d), ps, e, v.log, b),
        gens_by(v.log, b, top_gen(kp2)),
        c1.v_client_scid_spec() == v.h3s.conn.v_client_scid_spec(),
{
    hide(conn_step_on_datagram);
    hide(got_run);
    hide(conn_ran);
    let gn = dgram_gen(v, d);
    let (cfg, tp, a, c0, top) = (v.tls.cfg, v.tls.tp, v.log, v.h3s.conn, top_gen(kp2));
    let took = lemma_rx_took(c0, c1, path, len, ps, e, now, rand);
    let g = lemma_enter_gots(v, ks, d, offs, ps, e, c1, took, kp2);
    reveal(placed_told);
    lemma_unfold_v_dgram_in(c1, c0, ps, took, e);
    lemma_gots_rx(a, g, d);
    lemma_gots_odcid(cfg, tp, a, g, d);
    lemma_rx_same(top, v, ks, d, offs, ps, e, c1, path, len, now, rand, took, g);
    lemma_gots_none(a, g, d);
    lemma_dgram_ran(top, v, c1, d, offs, path, len, ps, took, e, now, rand);
    lemma_rx_frames(top, cfg, tp, a, c0, c1, d, offs, gn, path, len, ps, e, now, rand, took);
    lemma_rx_first(v, d, offs, ps, e, c1, path, len, now, rand, top, took, g);
    if c1.v_phase_spec() is Closing {
        let code = c1.v_close_spec()->Some_0.1;
        lemma_shut_why(c0, c1, path, len, ps, e, now, rand, took);
        if quic::rfc_conn::frame_ended(c1) && exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && packet_refused(c0.v_out_log(), ps[i], code) {
            lemma_rx_framed(v, d, offs, ps, c1, top, took, g, code);
            lemma_enters_gots(c0, c1, path, len, now, rand, d, gn, ps, e, took, a, g);
            g
        } else {
            assert(none_refused(g)) by {
                reveal(taken_same);
            }
            lemma_rx_bad(v, ks, d, offs, ps, e, c1, path, len, now, rand, kp2, took, g)
        }
    } else {
        lemma_enters_gots(c0, c1, path, len, now, rand, d, gn, ps, e, took, a, g);
        g
    }
}

/// The state the pipeline opens a datagram in, open: `lemma_takes`' premises.
proof fn lemma_rx_ready(v: SpecQuicServer)
    requires
        kp_ok(v),
        qsg_core_ok(v),
        conn_inv(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open,
        v.keys.len() == 3,
    ensures
        rx_ready(v),
{
    reveal(rx_ready);
    reveal(qsg_done_ok);
}

/// Without 1-RTT keys to open with, the key phase stays: so for a connection that is over (`opens_1rtt`).
proof fn lemma_shut_led(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, kp2: Option<SpecKeyPhase>)
    requires
        walked(d, ks, v.kp, largest3(v.h3s.conn), kp2),
        ks[2] is None,
    ensures
        kp_led(v.kp, kp2, v.log, d),
{
    reveal(walked);
}

/// `lemma_dgram_log` of a connection that had ended: its log stands.
#[verifier::spinoff_prover]
proof fn lemma_dgram_shut(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    c1: SpecConn, path: PathId, len: usize, now: u64, rand: Seq<u8>, kp2: Option<SpecKeyPhase>)
    requires
        kp_ok(v),
        qsg_core_ok(v),
        conn_inv(v.h3s.conn),
        v.keys.len() == 3,
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        opened_by(d, ks, v.kp, largest3(v.h3s.conn), kp2, ps),
        walked(d, ks, v.kp, largest3(v.h3s.conn), kp2),
        conn_step_on_datagram(v.h3s.conn, c1, path, len, ps, e, now, rand),
        ks[2] is Some ==> v.h3s.conn.v_phase_spec() is Open,
        tp_logged(v.h3s.conn, v.log),
        !(v.h3s.conn.v_phase_spec() is Open),
    ensures
        logs(v, kp2, c1, v.log, d),
        only_app(v.log, v.log),
        enters(c1, d, dgram_gen(v, d), ps, e, v.log, v.log),
{
    hide(conn_step_on_datagram);
    assert(!(c1.v_phase_spec() is Open) && c1.rx_log == v.h3s.conn.rx_log) by {
        reveal(conn_step_on_datagram);
        lemma_unfold_v_crypto_kept(c1, v.h3s.conn);
        let g = quic::crypto_count::plains_crypto(ps);
        lemma_unfold_v_crypto_kept_g(c1, v.h3s.conn, g);
        lemma_kept_told(c1, v.h3s.conn, None, g);
    }
    assert(c1.v_live(PacketKind::Initial) ==> v.h3s.conn.v_live(PacketKind::Initial)) by {
        reveal(conn_step_on_datagram);
        let g = quic::crypto_count::plains_crypto(ps);
        lemma_unfold_v_crypto_kept_g(c1, v.h3s.conn, g);
        lemma_kept_told(c1, v.h3s.conn, None, g);
    }
    assert(c1.v_keyed_same(v.h3s.conn)) by {
        reveal(conn_step_on_datagram);
        lemma_kept_elim(c1, v.h3s.conn);
    }
    let took = lemma_rx_took(v.h3s.conn, c1, path, len, ps, e, now, rand);
    lemma_unfold_v_dgram_in(c1, v.h3s.conn, ps, took, e);
    lemma_shut_led(v, ks, d, kp2);
    assert(c1.v_close_spec() == v.h3s.conn.v_close_spec()) by {
        reveal(conn_step_on_datagram);
        reveal(quic::rfc_conn::conn_ends_last);
    }
    assert(judged_clean(v.h3s.conn) ==> judged_clean(c1)) by {
        reveal(conn_step_on_datagram);
        lemma_kept_elim(c1, v.h3s.conn);
        assert(c1.v_pns_same(v.h3s.conn) && c1.v_out_log() == v.h3s.conn.v_out_log());
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_pns_same(c1, v.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_client_scid_spec(c1);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_client_scid_spec(v.h3s.conn);
        lemma_judged_on(c1, v.h3s.conn);
    }
    lemma_logs_none(v, kp2, c1, d);
    lemma_app_refl(v.log);
    reveal(enters);
}

/// `on_datagram` on packets the walk opened under `ks`: the log of the connection `c1` it leaves.
#[verifier::spinoff_prover]
proof fn lemma_dgram_log(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, offs: Seq<nat>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    c1: SpecConn, path: PathId, len: usize, now: u64, rand: Seq<u8>, kp2: Option<SpecKeyPhase>) -> (b: Seq<TlsCall>)
    requires
        kp_ok(v),
        qsg_core_ok(v),
        conn_inv(v.h3s.conn),
        v.keys.len() == 3,
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        opened_by(d, ks, v.kp, largest3(v.h3s.conn), kp2, ps),
        walked(d, ks, v.kp, largest3(v.h3s.conn), kp2),
        conn_step_on_datagram(v.h3s.conn, c1, path, len, ps, e, now, rand),
        ks[2] is Some ==> v.h3s.conn.v_phase_spec() is Open,
        tp_logged(v.h3s.conn, v.log),
        opens_each(d, ks, v.kp, largest3(v.h3s.conn), ps, offs),
    ensures
        logs(v, kp2, c1, b, d),
        app_alone(ks) ==> only_app(v.log, b),
        len == d.len() || len == 0 ==> enters(c1, d, dgram_gen(v, d), ps, e, v.log, b),
        v.h3s.conn.v_phase_spec() is Open ==> placed_told(v.h3s.conn, c1, path, len, now, ps, e, offs, v.log, b),
{
    hide(conn_step_on_datagram);
    hide(qsg_core_ok);
    hide(kp_held);
    if v.h3s.conn.v_phase_spec() is Open {
        lemma_rx_ready(v);
        let b = lemma_rx_log(v, ks, d, offs, ps, e, c1, path, len, now, rand, kp2);
        lemma_led(v, ks, d, kp2);
        reveal(logs);
        lemma_led_ext(v, kp2, b, d);
        b
    } else {
        lemma_dgram_shut(v, ks, d, ps, e, c1, path, len, now, rand, kp2);
        v.log
    }
}

/// `b` is the log of `v` after the datagram `d` left its connection at `c` and its key phase at `kp`.
#[verifier::opaque]
pub open spec fn logs(v: SpecQuicServer, kp: Option<SpecKeyPhase>, c: SpecConn, b: Seq<TlsCall>, d: Seq<u8>) -> bool {
    &&& acts_ok(v.tls.cfg, v.tls.tp, b)
    &&& odcid_of(b) == odcid_of(v.log)
    &&& rx_ext(v.log, b, d)
    &&& gens_by(v.log, b, top_gen(kp))
    &&& c.v_phase_spec() is Open ==> v.h3s.conn.v_phase_spec() is Open
    &&& kp_led(v.kp, kp, b, d)
    &&& conn_rx_run(v.h3s.conn, c, got_frames(b, v.log.len() as int))
    &&& taken_same(c, b)
    &&& c.v_client_scid_spec() == v.h3s.conn.v_client_scid_spec()
    &&& !(v.h3s.conn.v_phase_spec() is Open) ==> b == v.log
    &&& conn_ran(v.h3s.conn.ld, c, v.log, b)
    &&& conn_cut(v.h3s.conn, c, v.log, b)
    &&& v.h3s.conn.v_phase_spec() is Open && c.v_phase_spec() is Closing ==> (c.v_close_spec() matches Some((app, x, w)) && !app && w.len() == 0
        && reason_in(v.h3s.conn.v_out_log(), v.log, b, x) && closed_told(c, v.log, b, x))
}

/// `kp_led` in the log that the datagram's packets left.
proof fn lemma_led_ext(v: SpecQuicServer, kp: Option<SpecKeyPhase>, b: Seq<TlsCall>, d: Seq<u8>)
    requires
        kp_led(v.kp, kp, v.log, d),
        rx_ext(v.log, b, d),
    ensures
        kp_led(v.kp, kp, b, d),
{
    reveal(rx_ext);
    if let (Some(x), Some(y)) = (v.kp, kp) {
        if !kp_same(x, y) {
            lemma_began_ext(v.log, b, d, y.gen);
        }
        if y.rx != x.rx {
            lemma_came_ext(v.log, b, d, y.rx.last().1, y.rx.last().0);
        }
    }
}

/// Nothing processed.
proof fn lemma_logs_none(v: SpecQuicServer, kp: Option<SpecKeyPhase>, c: SpecConn, d: Seq<u8>)
    requires
        link_ok(v),
        c == v.h3s.conn || !(c.v_phase_spec() is Open),
        c == v.h3s.conn || !(v.h3s.conn.v_phase_spec() is Open),
        c.v_live(PacketKind::Initial) ==> v.h3s.conn.v_live(PacketKind::Initial),
        c == v.h3s.conn || c.v_keyed_same(v.h3s.conn),
        c.v_close_spec() == v.h3s.conn.v_close_spec(),
        c != v.h3s.conn ==> (judged_clean(v.h3s.conn) ==> judged_clean(c)),
        kp_led(v.kp, kp, v.log, d),
        c.v_odcid_spec() == v.h3s.conn.v_odcid_spec(),
        c.v_client_scid_spec() == v.h3s.conn.v_client_scid_spec(),
        c.rx_log == v.h3s.conn.rx_log,
        c.v_odcid_spec() == v.h3s.conn.v_odcid_spec(),
        forall|k: PacketKind, pn: u64| #[trigger] c.v_recv(k).received_pns().contains(pn) <==> v.h3s.conn.v_recv(k).received_pns().contains(pn),
    ensures
        logs(v, kp, c, v.log, d),
{
    lemma_gens_refl(v.log, top_gen(kp));
    reveal(logs);
    reveal(taken_same);
    lemma_said_kept(c, v.h3s.conn, v.log);
    if c != v.h3s.conn {
        lemma_initial_kept(c, v.h3s.conn, v.log);
    }
    if c.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty() {
        assert(v.h3s.conn.v_recv(PacketKind::Handshake).received_pns() =~= Set::<u64>::empty()) by {
            assert forall|pn: u64| !#[trigger] v.h3s.conn.v_recv(PacketKind::Handshake).received_pns().contains(pn) by {
                assert(!c.v_recv(PacketKind::Handshake).received_pns().contains(pn));
            }
        }
    }
    lemma_gots_refl(v.log, d);
    lemma_gots_rx(v.log, v.log, d);
    quic::api_spec::ld_frames::lemma_idle_refl(c.ld);
    lemma_ran_none(c.ld, c.ld, v.log, c.v_now_spec());
    quic::api_spec::ld_marks::lemma_unrenewed_none(c.ld, c.ld.steps.len() as int);
    reveal(conn_cut);
    lemma_rx_run_refl(c);
    if c != v.h3s.conn {
        reveal(conn_rx_run);
    }
}

proof fn lemma_conn_cut_reset(o: SpecConn, c1: SpecConn, c2: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>, t: Seq<u8>, now: u64)
    requires
        conn_cut(o, c1, a, b),
        conn_ran(o.ld, c1, a, b),
        a.len() <= b.len(),
        conn_step_on_reset_candidate(c1, c2, t, now),
        now <= c1.v_now_spec(),
    ensures
        conn_cut(o, c2, a, b),
{
    reveal(conn_cut);
    lemma_unfold_v_now_spec(c1);
    lemma_unfold_v_now_spec(c2);
    assert(c2.ld == c1.ld && c2.v_now_spec() == c1.v_now_spec());
    if c1.v_phase_spec() is Open {
        lemma_cut_ran(o.ld, c1.ld, b, a.len(), c1.v_now_spec());
    }
}

/// The reset tail processes nothing.
proof fn lemma_logs_reset(v: SpecQuicServer, kp: Option<SpecKeyPhase>, c1: SpecConn, c2: SpecConn, b: Seq<TlsCall>, d: Seq<u8>, t: Seq<u8>, now: u64)
    requires
        logs(v, kp, c1, b, d),
        conn_step_on_reset_candidate(c1, c2, t, now),
        now <= c1.v_now_spec(),
    ensures
        logs(v, kp, c2, b, d),
{
    reveal(logs);
    lemma_kept_elim(c2, c1);
    lemma_unfold_v_pns_same(c2, c1);
    lemma_unfold_v_client_scid_spec(c2);
    lemma_unfold_v_client_scid_spec(c1);
    assert(c2.v_out_log() == c1.v_out_log()) by {
        reveal(conn_step_on_reset_candidate);
    }
    lemma_taken_kept(c2, c1, b);
    assert(conn_ran(v.h3s.conn.ld, c2, v.log, b));
    assert(v.log.len() <= b.len()) by {
        reveal(rx_ext);
        reveal(log_ext);
    }
    lemma_conn_cut_reset(v.h3s.conn, c1, c2, v.log, b, t, now);
    lemma_rx_run_op(c1, c2, None, None, None);
    let fs = got_frames(b, v.log.len() as int);
    lemma_rx_run_trans(v.h3s.conn, c1, c2, fs, Seq::empty());
    assert(fs + Seq::<quic::frame::SpecFrame>::empty() =~= fs);
    if c2.v_phase_spec() is Closing {
        reveal(closed_told);
        if quic::rfc_conn::frame_ended(c1) {
            quic::rfc_conn::lemma_frame_ended_kept(c1, c2);
        }
    }
}

/// Nor does it change whose the connection is.
proof fn lemma_rest_reset(o: Option<SpecKeyPhase>, n: Option<SpecKeyPhase>, c1: SpecConn, c2: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>, t: Seq<u8>, now: u64)
    requires
        rest_logged(o, n, c1, a, b),
        conn_step_on_reset_candidate(c1, c2, t, now),
    ensures
        rest_logged(o, n, c2, a, b),
{
    lemma_unfold_v_odcid_spec(c1);
    lemma_unfold_v_odcid_spec(c2);
    reveal(rest_logged);
    let gn = choose|gn: nat| #[trigger] rest_new(o, n, c1, gn, a, b);
    assert forall|i: int| a.len() <= i < b.len() implies rest_entry(o, n, c2, gn, #[trigger] b[i]) by {
        assert(rest_entry(o, n, c1, gn, b[i]));
    }
    assert(rest_new(o, n, c2, gn, a, b));
}

/// `keys_from` of what `receive` opens with, and `refeed`.
proof fn lemma_keys_from(v: SpecQuicServer)
    requires
        v.keys.len() == 3,
    ensures
        keys_from(v, rx_keys(v.keys, quic::api_spec::pipe_step::opens_1rtt(v.h3s.conn))),
        keys_from(v, rx_keys(seq![None, None, v.keys[2]], quic::api_spec::pipe_step::opens_1rtt(v.h3s.conn))),
{
}

/// Packet `i` of `ps` opens at `offs[i]` of `d`.
#[verifier::opaque]
pub open spec fn opens_each(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, ps: Seq<SpecPlain>,
    offs: Seq<nat>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> opened_at(d, #[trigger] offs[i], ks, kp, largest, ps[i])
}

/// Some places at which packets that opened do.
proof fn lemma_some_offs(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, kp2: Option<SpecKeyPhase>,
    ps: Seq<SpecPlain>) -> (offs: Seq<nat>)
    requires
        opened_by(d, ks, kp, largest, kp2, ps),
    ensures
        opens_each(d, ks, kp, largest, ps, offs),
{
    hide(opened_at);
    reveal(opened_by);
    reveal(opens_each);
    let offs = Seq::new(ps.len(), |i: int| choose|off: nat| #[trigger] opened_at(d, off, ks, kp, largest, ps[i]));
    assert forall|i: int| 0 <= i < ps.len() implies opened_at(d, #[trigger] offs[i], ks, kp, largest, ps[i]) by {
        assert(opened_to(d, ks, kp, largest, kp2, ps[i]));
        let off = choose|off: nat| opened_under(d, off, ks, kp, largest, kp2, ps[i]);
        assert(opened_at(d, off, ks, kp, largest, ps[i]));
    }
    offs
}

/// The walk's places are some.
proof fn lemma_walk_each(v: SpecQuicServer, d: Seq<u8>, now: u64) -> (offs: Seq<nat>)
    requires
        v.keys.len() == 3,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        offs == walk_offs(v, d, now),
        opens_each(d, rx_keys(v.keys, quic::api_spec::pipe_step::opens_1rtt(v.h3s.conn)), v.kp, largest3(v.h3s.conn), crate::api_spec::qs_drops::opened_by(v, d, now), offs),
{
    hide(opened_at);
    let (offs, stop) = crate::api_spec::qs_met::lemma_walked(v, d, now);
    reveal(crate::api_spec::qs_met::walked);
    reveal(walk_placed);
    reveal(placed);
    reveal(opens_each);
    offs
}

/// The log after `receive`'s pipeline.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_log(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer)
    -> (b: Seq<TlsCall>)
    requires
        kp_ok(v),
        qsg_core_ok(v),
        conn_inv(v.h3s.conn),
        v.keys.len() == 3,
        h3s_step_receive_kp(v.h3s, v.keys, v.kp, v.failed_lh, nn, d, path, now, rand, m.h3s, m.kp, m.failed_lh),
        tp_logged(v.h3s.conn, v.log),
        nn == qs_nn(v),
    ensures
        logs(v, m.kp, m.h3s.conn, b, d),
        rest_logged(v.kp, m.kp, m.h3s.conn, v.log, b),
        rx_placed(v, SpecQuicServer { log: b, ..m }, d, path, now, rand),
{
    hide(rfc_open_datagram_kp);
    reveal(h3s_step_receive_kp);
    let (c0, c2) = (v.h3s.conn, m.h3s.conn);
    let ks = rx_keys(v.keys, quic::api_spec::pipe_step::opens_1rtt(c0));
    let rx = rx_of_kp(c0, v.keys, v.kp, v.failed_lh, nn, d, now).0;
    let c1 = choose|c1: SpecConn| #[trigger] pipe_mid(c0, rx, d, path, now, rand, c1, c2);
    lemma_keys_from(v);
    lemma_walk_opened(d, ks, v.kp, v.failed_lh, largest3(c0), nn, now, c0.v_pto_spec());
    lemma_walked(d, ks, v.kp, v.failed_lh, largest3(c0), nn, now, c0.v_pto_spec());
    // the walk's own places; a datagram longer than there is one has none known, and any at which its packets open will do
    let offs = if d.len() <= quic::aead::MAX_UDP_PAYLOAD {
        lemma_walk_each(v, d, now)
    } else {
        lemma_some_offs(d, ks, v.kp, largest3(c0), m.kp, rx.packets)
    };
    let b = lemma_dgram_log(v, ks, d, offs, rx.packets, rx.error, c1, path, d.len() as usize, now, rand, m.kp);
    assert(rx_placed(v, SpecQuicServer { log: b, ..m }, d, path, now, rand)) by {
        reveal(rx_placed);
        if c0.v_phase_spec() is Open && d.len() <= quic::aead::MAX_UDP_PAYLOAD {
            assert(pipe_mid(c0, rx, d, path, now, rand, c1, c2));
            assert(placed_told(c0, c1, path, d.len() as usize, now, rx.packets, rx.error, walk_offs(v, d, now), v.log, b));
        }
    }
    lemma_walk_rests(v, ks, nn, d, now, c0.v_pto_spec());
    lemma_rests(v.kp, m.kp, c1, d, dgram_gen(v, d), rx.packets, rx.error, v.log, b);
    if let Some(t) = rx.reset_tail {
        lemma_logs_reset(v, m.kp, c1, c2, b, d, t, now);
        lemma_rest_reset(v.kp, m.kp, c1, c2, v.log, b, t, now);
    }
    b
}

/// A refeed that did something is `on_datagram` on the packets the walk opened under the 1-RTT keys alone.
#[verifier::spinoff_prover]
proof fn lemma_refeed_walk(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer)
    -> (r: (Seq<SpecPlain>, Option<(u64, SpecPlain)>))
    requires
        v.keys.len() == 3,
        h3s_step_refeed_kp(v.h3s, v.keys, v.kp, v.failed_lh, nn, d, path, now, rand, m.h3s, m.kp, m.failed_lh),
        m.h3s.conn != v.h3s.conn,
    ensures
        walk_ok(d, refeed_keys(v), v.kp, largest3(v.h3s.conn), r.0, r.1),
        opened_by(d, refeed_keys(v), v.kp, largest3(v.h3s.conn), m.kp, r.0),
        conn_step_on_datagram(v.h3s.conn, m.h3s.conn, path, quic::api_spec::pipe_step::again_len(v.h3s.conn, path, d), r.0, r.1, now, rand),
        kp_ok(v) ==> walk_rests(v.kp, m.kp, dgram_gen(v, d), r.0, r.1),
{
    reveal(h3s_step_refeed_kp);
    let c0 = v.h3s.conn;
    let rx = rx_of_kp(c0, seq![None, None, v.keys[2]], v.kp, v.failed_lh, nn, d, now).0;
    lemma_walk_opened(d, refeed_keys(v), v.kp, v.failed_lh, largest3(c0), nn, now, c0.v_pto_spec());
    lemma_walked(d, refeed_keys(v), v.kp, v.failed_lh, largest3(c0), nn, now, c0.v_pto_spec());
    if kp_ok(v) {
        lemma_refeed_rests(v, nn, d, now, m.kp);
    }
    (rx.packets, rx.error)
}

/// The walk of a refeed.
#[verifier::spinoff_prover]
proof fn lemma_refeed_rests(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, now: u64, kp: Option<SpecKeyPhase>)
    requires
        v.keys.len() == 3,
        kp_ok(v),
        kp == rx_of_kp(v.h3s.conn, seq![None, None, v.keys[2]], v.kp, v.failed_lh, nn, d, now).1,
    ensures
        ({
            let rx = rx_of_kp(v.h3s.conn, seq![None, None, v.keys[2]], v.kp, v.failed_lh, nn, d, now).0;
            walk_rests(v.kp, kp, dgram_gen(v, d), rx.packets, rx.error)
        }),
{
    hide(rfc_open_datagram_kp);
    hide(kp_ok);
    lemma_refeed_keys(v);
    lemma_walk_rests(v, refeed_keys(v), nn, d, now, v.h3s.conn.v_pto_spec());
}

proof fn lemma_refeed_keys(v: SpecQuicServer)
    requires
        v.keys.len() == 3,
    ensures
        keys_from(v, refeed_keys(v)),
        app_alone(refeed_keys(v)),
        refeed_keys(v)[2] is Some ==> v.h3s.conn.v_phase_spec() is Open,
{
}

/// What a refeed did to the key phase.
#[verifier::spinoff_prover]
proof fn lemma_refeed_walked(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer)
    requires
        v.keys.len() == 3,
        h3s_step_refeed_kp(v.h3s, v.keys, v.kp, v.failed_lh, nn, d, path, now, rand, m.h3s, m.kp, m.failed_lh),
    ensures
        walked(d, refeed_keys(v), v.kp, largest3(v.h3s.conn), m.kp),
{
    hide(conn_step_on_datagram);
    hide(rfc_open_datagram_kp);
    reveal(h3s_step_refeed_kp);
    let c0 = v.h3s.conn;
    if m.kp == v.kp {
        reveal(walked);
    } else {
        lemma_walked(d, refeed_keys(v), v.kp, v.failed_lh, largest3(c0), nn, now, c0.v_pto_spec());
    }
}

/// The keys a refeed opens under.
spec fn refeed_keys(v: SpecQuicServer) -> Seq<Option<SpecKeyPair>> {
    rx_keys(seq![None, None, v.keys[2]], quic::api_spec::pipe_step::opens_1rtt(v.h3s.conn))
}

/// `lemma_refeed_log` when the refeed left the connection as it was.
#[verifier::spinoff_prover]
proof fn lemma_refeed_still(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer)
    requires
        kp_ok(v),
        qsg_core_ok(v),
        conn_inv(v.h3s.conn),
        v.keys.len() == 3,
        h3s_step_refeed_kp(v.h3s, v.keys, v.kp, v.failed_lh, nn, d, path, now, rand, m.h3s, m.kp, m.failed_lh),
        tp_logged(v.h3s.conn, v.log),
        m.h3s.conn == v.h3s.conn,
    ensures
        logs(v, m.kp, m.h3s.conn, v.log, d),
        only_app(v.log, v.log),
        rest_logged(v.kp, m.kp, m.h3s.conn, v.log, v.log),
{
    hide(qsg_core_ok);
    hide(conn_inv);
    hide(kp_ok);
    hide(keys_from);
    hide(refeed_keys);
    let n = m.h3s.conn;
    lemma_refeed_walked(v, nn, d, path, now, rand, m);
    lemma_keys_from(v);
    lemma_refeed_keys(v);
    if n.v_phase_spec() is Open {
        lemma_rx_ready(v);
        lemma_led(v, refeed_keys(v), d, m.kp);
    } else {
        lemma_shut_led(v, refeed_keys(v), d, m.kp);
    }
    assert(link_ok(v)) by {
        reveal(kp_ok);
    }
    lemma_logs_none(v, m.kp, n, d);
    lemma_app_refl(v.log);
    lemma_rest_none(v.kp, m.kp, n, v.log);
}

/// The log after the refeed's.
#[verifier::spinoff_prover]
pub proof fn lemma_refeed_log(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer)
    -> (b: Seq<TlsCall>)
    requires
        kp_ok(v),
        qsg_core_ok(v),
        conn_inv(v.h3s.conn),
        v.keys.len() == 3,
        h3s_step_refeed_kp(v.h3s, v.keys, v.kp, v.failed_lh, nn, d, path, now, rand, m.h3s, m.kp, m.failed_lh),
        tp_logged(v.h3s.conn, v.log),
    ensures
        logs(v, m.kp, m.h3s.conn, b, d),
        only_app(v.log, b),
        rest_logged(v.kp, m.kp, m.h3s.conn, v.log, b),
        m.h3s.conn == v.h3s.conn ==> b == v.log,
{
    hide(conn_step_on_datagram);
    hide(qsg_core_ok);
    hide(conn_inv);
    hide(kp_ok);
    hide(keys_from);
    hide(refeed_keys);
    let (c0, n) = (v.h3s.conn, m.h3s.conn);
    lemma_refeed_walked(v, nn, d, path, now, rand, m);
    lemma_keys_from(v);
    lemma_refeed_keys(v);
    if n == c0 {
        lemma_refeed_still(v, nn, d, path, now, rand, m);
        v.log
    } else {
        let (ps, e) = lemma_refeed_walk(v, nn, d, path, now, rand, m);
        let offs = lemma_some_offs(d, refeed_keys(v), v.kp, largest3(c0), m.kp, ps);
        quic::api_spec::pipe_step::lemma_again_len(c0, path, d);
        let b = lemma_dgram_log(v, refeed_keys(v), d, offs, ps, e, n, path, quic::api_spec::pipe_step::again_len(c0, path, d), now, rand, m.kp);
        lemma_rests(v.kp, m.kp, n, d, dgram_gen(v, d), ps, e, v.log, b);
        b
    }
}

/// An open connection's records of packet numbers are its logs'.
proof fn lemma_recs(c: SpecConn)
    requires
        conn_inv(c),
    ensures
        c.v_phase_spec() is Open ==> quic::api_spec::refusals::rec_tied(c) && quic::api_spec::refusals::recs_plain(c),
{
}

/// The key phase's own record says so.
#[verifier::spinoff_prover]
proof fn lemma_low(m: SpecQuicServer)
    requires
        kp_held(m),
    ensures
        kp_low(m.kp),
{
    if let Some(k) = m.kp {
        assert(kp_inv(k));
        reveal(kp_history);
    }
}

/// The pipeline's step from `v` to `m`, its log then `b`: what the glue carries on from, `n`.
#[verifier::spinoff_prover]
pub proof fn lemma_logged(v: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        logs(v, m.kp, m.h3s.conn, n.log, d),
        rest_logged(v.kp, m.kp, m.h3s.conn, v.log, n.log),
        link_ok(v),
        m.log == v.log,
        m.tls == v.tls,
        m.keys == v.keys,
        n == (SpecQuicServer { log: n.log, ..m }),
        qsg_core_ok(m),
        kp_held(m),
        conn_inv(v.h3s.conn),
        v.keys.len() == 3,
    ensures
        qsg_core_ok(n),
        kp_ok(n),
        rx_logged(v, n, d),
{
    reveal(logs);
    lemma_low(m);
    assert(recs_told(v, n)) by {
        lemma_recs(v.h3s.conn);
        reveal(taken_same);
        reveal(recs_told);
    }
    reveal(rx_logged);
    assert(pkts_told(n)) by {
        reveal(pkts_told);
        reveal(taken_same);
    }
    lemma_quiet(m, n, d);
}

/// The server around the connection `c0` just accepted, before its datagram's packets.
pub open spec fn born(n: SpecQuicServer, c0: SpecConn, od: Seq<u8>) -> SpecQuicServer {
    SpecQuicServer {
        h3s: SpecH3Server { conn: c0, ..n.h3s },
        log: seq![TlsCall::Born { odcid: od }],
        ..n
    }
}

/// It is ready for the datagram.
proof fn lemma_born_ready(v: SpecQuicServer, n: SpecQuicServer, c0: SpecConn, od: Seq<u8>, first: SpecPlain, len: usize, path: PathId,
    now: u64, rand: Seq<u8>, tp: TransportParams)
    requires
        v == born(n, c0, od),
        first.dcid == od,
        conn_step_accept(first, len, path, now, rand, tp, Some(c0)),
        n.keys.len() == 3 && n.keys[1] is None && n.keys[2] is None,
        n.keys[0] == Some(crate::keys::rfc_initial_keys(od)),
        n.kp is None && n.sec is None,
        n.tls.hs == tls::whole::hs_start(),
        n.tls.wire.peer_tp is None,
        n.tls.wire == tls::rfc8446::wire_start(),
    ensures
        rx_ready(v),
        largest3(c0) == seq![None::<u64>, None, None],
{
    hide(crate::keys::rfc_initial_keys);
    let e = TlsCall::Born { odcid: od };
    let none = Seq::<TlsCall>::empty();
    let o = SpecQuicServer { log: none, ..v };
    assert(none.push(e) =~= v.log);
    lemma_held_start(v.keys, v.tls.cfg, v.tls.tp);
    lemma_other_kept(none, e, v.keys, v.tls.cfg, v.tls.tp);
    crate::api_spec::qs_tls::lemma_ran_start(v.tls);
    lemma_told_logged(none, e, v.tls);
    lemma_acts_born(v.tls.cfg, v.tls.tp, od);
    assert(gen_ok(v.log, v.kp, v.sec)) by {
        reveal(gen_ok);
    }
    assert(taken_same(c0, v.log)) by {
        reveal(none_refused);
        reveal(taken_same);
        reveal(initials_early);
        reveal(was_got);
        assert forall|k: PacketKind| #[trigger] c0.v_crypto_frames(k) == got_crypto(v.log, k) by {
            reveal_with_fuel(got_crypto, 2);
            assert(got_crypto(v.log, k) =~= Seq::empty());
        }
        reveal_with_fuel(got_pkts, 2);
        assert(rx_pkts(c0) =~= got_pkts(v.log));
        // the Initial space it was accepted in
        lemma_unfold_v_live(c0, PacketKind::Initial);
        lemma_none_said(c0, v.log);
    }
    assert(largest_ok(c0)) by {
        reveal(largest_ok);
    }
    assert(largest3(c0) =~= seq![None::<u64>, None, None]);
    reveal(rx_ready);
}

/// `r.0` is the connection just accepted for the packet `r.1`, and the packets `r.2` and the error `r.3`, `d` opened under the
/// Initial keys of `k`, took it to `c`.
#[verifier::opaque]
spec fn accept_run(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    r: (SpecConn, SpecPlain, Seq<SpecPlain>, Option<(u64, SpecPlain)>)) -> bool {
    &&& conn_step_accept(r.1, d.len() as usize, path, now, rand, tp, Some(r.0))
    &&& conn_step_on_datagram(r.0, c, path, d.len() as usize, r.2, r.3, now, rand)
    &&& walk_ok(d, rx_keys(k, false), None, seq![None::<u64>, None, None], r.2, r.3)
    &&& opened_by(d, rx_keys(k, false), None, seq![None::<u64>, None, None], None, r.2)
    &&& r.2 == quic::protect::rfc_open_datagram(d, rx_keys(k, false), seq![None::<u64>, None, None]).packets
    &&& r.3 == quic::protect::rfc_open_datagram(d, rx_keys(k, false), seq![None::<u64>, None, None]).error
    // the packet accepted for is the first given
    &&& r.2.len() > 0 && r.1 == r.2[0] || r.2.len() == 0 && (r.3 matches Some((_, h)) && r.1 == h)
    &&& crate::cids::initial_od(d) == Some(r.1.dcid)
}

/// The connection `c` the client's datagram `d` opened under the keys `k`: `r.0` when just accepted for the packet `r.1`, and
/// `d`'s packets, opened as the walk opens them, given it.
#[verifier::spinoff_prover]
proof fn lemma_accept_walk(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams)
    -> (r: (SpecConn, SpecPlain, Seq<SpecPlain>, Option<(u64, SpecPlain)>))
    requires
        quic::api_spec::pipe_step::accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        k.len() == 3,
    ensures
        accept_run(k, c, d, path, now, rand, tp, r),
{
    hide(conn_step_on_datagram);
    hide(conn_step_accept);
    hide(quic::protect::rfc_open_datagram);
    hide(rfc_open_datagram_kp);
    hide(quic::header::rfc_long_header);
    hide(quic::conn::conn_accept_cids);
    reveal(accept_run);
    reveal(quic::api_spec::pipe_step::accept_datagram_step);
    let c0 = choose|c0: SpecConn| #[trigger] quic::api_spec::pipe_step::accept_mid(d, path, now, rand, tp, k, c0, c);
    let ks = rx_keys(k, false);
    let none3 = seq![None::<u64>, None, None];
    let rx = quic::protect::rfc_open_datagram(d, ks, none3);
    let nn = k[0]->Some_0;
    lemma_open_datagram_kp_none(d, ks, 0, none3, nn, 0, 0);
    lemma_walk_opened(d, ks, None, 0, none3, nn, 0, 0);
    lemma_walked(d, ks, None, 0, none3, nn, 0, 0);
    (c0, if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 }, rx.packets, rx.error)
}

/// What the packets' log `b` over `born` says of the server `n` with that log.
#[verifier::spinoff_prover]
proof fn lemma_born_logged(n: SpecQuicServer, c0: SpecConn, od: Seq<u8>, d: Seq<u8>, b: Seq<TlsCall>)
    requires
        crate::cids::initial_od(d) == Some(od),
        n.keys[0] == Some(crate::keys::rfc_initial_keys(od)),
        acts_ok(n.tls.cfg, n.tls.tp, b),
        odcid_of(b) == od,
        rx_ext(seq![TlsCall::Born { odcid: od }], b, d),
        first_entry(b, od),
        rest_logged(None, None, n.h3s.conn, seq![TlsCall::Born { odcid: od }], b),
        streams_took_log(n.h3s.conn, b),
        born_walked(n.h3s.conn, b, d),
        n.h3s.conn.v_client_scid_spec() == scid_of(b),
        taken_same(n.h3s.conn, b),
        c0.ld.steps.len() == 0,
        conn_ran(c0.ld, n.h3s.conn, seq![TlsCall::Born { odcid: od }], b),
        c0.v_phase_spec() is Open,
        conn_cut(c0, n.h3s.conn, seq![TlsCall::Born { odcid: od }], b),
        n.h3s.conn.v_phase_spec() is Closing ==> (n.h3s.conn.v_close_spec() matches Some((app, c, w)) && !app && w.len() == 0 && reason_in(Seq::empty(),
            seq![TlsCall::Born { odcid: od }], b, c) && closed_told(n.h3s.conn, seq![TlsCall::Born { odcid: od }], b, c)),
    ensures
        link_ok(SpecQuicServer { log: b, ..n }),
        born_logged(SpecQuicServer { log: b, ..n }, d),
{
    assert(pkts_told(SpecQuicServer { log: b, ..n })) by {
        reveal(pkts_told);
        reveal(taken_same);
    }
    reveal(born_logged);
    reveal(conn_cut);
    assert(c0.ld == LdRun { first: c0.ld.first, steps: Seq::empty() }) by {
        assert(c0.ld.steps =~= Seq::empty());
    }
}

/// No parameters of the client's yet.
proof fn lemma_born_tp(c: SpecConn, od: Seq<u8>)
    requires
        c.hs.peer_tp is None,
    ensures
        tp_logged(c, seq![TlsCall::Born { odcid: od }]),
{
    let l = seq![TlsCall::Born { odcid: od }];
    lemma_unfold_v_peer_ack_tp_spec(c);
    lemma_unfold_v_peer_mad_spec(c);
    reveal(ack_tp_in);
    reveal_with_fuel(answers, 2);
    assert(l.drop_last().len() == 0);
    assert(answers(l) =~= Seq::empty());
}

/// `lemma_born_ready` of `accept_run`.
#[verifier::spinoff_prover]
proof fn lemma_run_ready(n: SpecQuicServer, od: Seq<u8>, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    r: (SpecConn, SpecPlain, Seq<SpecPlain>, Option<(u64, SpecPlain)>))
    requires
        accept_run(n.keys, n.h3s.conn, d, path, now, rand, tp, r),
        crate::cids::initial_od(d) == Some(od),
        n.keys.len() == 3 && n.keys[1] is None && n.keys[2] is None,
        n.keys[0] == Some(crate::keys::rfc_initial_keys(od)),
        n.kp is None && n.sec is None,
        n.tls.hs == tls::whole::hs_start(),
        n.tls.wire.peer_tp is None,
        n.tls.wire == tls::rfc8446::wire_start(),
    ensures
        rx_ready(born(n, r.0, od)),
        tp_logged(r.0, born(n, r.0, od).log),
        r.0.ld.steps.len() == 0,
        largest3(r.0) == seq![None::<u64>, None, None],
        crate::cids::initial_od(d) == Some(r.1.dcid),
        r.0.v_out_log() == Seq::<quic::datagram::SpecOutDatagram>::empty(),
{
    hide(crate::keys::rfc_initial_keys);
    reveal(accept_run);
    lemma_born_ready(born(n, r.0, od), n, r.0, od, r.1, d.len() as usize, path, now, rand, tp);
    lemma_unfold_v_peer_tp_known_spec(r.0);
    lemma_born_tp(r.0, od);
}

/// A connection just accepted has no streams, so they took the frames of all that was logged since.
#[verifier::spinoff_prover]
proof fn lemma_accept_streams(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    r: (SpecConn, SpecPlain, Seq<SpecPlain>, Option<(u64, SpecPlain)>), od: Seq<u8>, b: Seq<TlsCall>)
    requires
        accept_run(k, c, d, path, now, rand, tp, r),
        rx_ext(seq![TlsCall::Born { odcid: od }], b, d),
        conn_rx_run(r.0, c, got_frames(b, 1)),
    ensures
        streams_took_log(c, b),
{
    assert(r.0.streams.streams is None) by {
        reveal(accept_run);
        lemma_unfold_v_streams_view(r.0);
    }
    let a = seq![TlsCall::Born { odcid: od }];
    assert(crate::api_spec::qs_held::log_ext(a, b)) by {
        reveal(rx_ext);
    }
    lemma_got_frames_none(a, 0);
    lemma_got_frames_cat(a, b, 0);
    assert(Seq::<quic::frame::SpecFrame>::empty() + got_frames(b, 1) =~= got_frames(b, 1));
    reveal(streams_took_log);
}

/// The walk's places of the first datagram.
#[verifier::spinoff_prover]
proof fn lemma_born_each(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>) -> (offs: Seq<nat>)
    requires
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        ks == born_keys(d),
        ps == quic::protect::rfc_open_datagram(d, ks, seq![None::<u64>, None, None]).packets,
        e == quic::protect::rfc_open_datagram(d, ks, seq![None::<u64>, None, None]).error,
    ensures
        ps == born_rx(d).packets && e == born_rx(d).error,
        offs == born_offs(d),
        opens_each(d, ks, None, seq![None::<u64>, None, None], ps, offs),
{
    hide(opened_at);
    hide(quic::protect::rfc_open_datagram);
    lemma_born_walk(d);
    reveal(born_rx);
    assert(born_largest() =~= seq![None::<u64>, None, None]);
    reveal(walk_placed);
    reveal(placed);
    reveal(opens_each);
    born_offs(d)
}

/// What the accepting call logged, at those places.
#[verifier::spinoff_prover]
proof fn lemma_run_placed(c0: SpecConn, f: SpecPlain, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, a: Seq<TlsCall>,
    b: Seq<TlsCall>)
    requires
        conn_step_accept(f, d.len() as usize, path, now, rand, tp, Some(c0)),
        conn_step_on_datagram(c0, c, path, d.len() as usize, born_rx(d).packets, born_rx(d).error, now, rand),
        born_rx(d).packets.len() > 0 && f == born_rx(d).packets[0] || born_rx(d).packets.len() == 0 && (born_rx(d).error matches Some((_, h)) && f == h),
        crate::cids::initial_od(d) == Some(f.dcid),
        placed_told(c0, c, path, d.len() as usize, now, born_rx(d).packets, born_rx(d).error, born_offs(d), a, b),
        got_places(a) == Seq::<nat>::empty(),
    ensures
        born_walked(c, b, d),
{
    reveal(placed_told);
    let took = choose|took: Seq<bool>| #[trigger] quic::rfc_conn::conn_took_logged(c0, c, path, d.len() as usize, now, born_rx(d).packets, born_rx(d).error, took)
        && got_places(b) == got_places(a) + marked_off(born_offs(d), took);
    assert(got_places(b) =~= marked_off(born_offs(d), took));
    assert(born_took(c0, c, b, d, f, path, now, rand, tp, took)) by {
        reveal(born_took);
    }
    reveal(born_walked);
}

/// `lemma_rx_log` of `accept_run`, from the glue `v` around the connection just accepted.
#[verifier::spinoff_prover]
proof fn lemma_run_log(v: SpecQuicServer, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    r: (SpecConn, SpecPlain, Seq<SpecPlain>, Option<(u64, SpecPlain)>)) -> (b: Seq<TlsCall>)
    requires
        accept_run(v.keys, c, d, path, now, rand, tp, r),
        v.h3s.conn == r.0,
        v.keys.len() == 3 && v.keys[2] is None,
        v.kp is None,
        rx_ready(v),
        largest3(r.0) == seq![None::<u64>, None, None],
        v.log.len() == 1,
        got_places(v.log) == Seq::<nat>::empty(),
        rx_keys(v.keys, false) == born_keys(d),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        tp_logged(r.0, v.log),
    ensures
        born_walked(c, b, d),
        conn_ran(r.0.ld, c, v.log, b),
        r.0.v_phase_spec() is Open,
        conn_cut(r.0, c, v.log, b),
        acts_ok(v.tls.cfg, v.tls.tp, b),
        odcid_of(b) == odcid_of(v.log),
        rx_ext(v.log, b, d),
        first_entry(b, r.1.dcid),
        rest_logged(None, None, c, v.log, b),
        scid_of(b) == r.1.scid && c.v_client_scid_spec() == r.1.scid,
        conn_rx_run(r.0, c, got_frames(b, 1)),
        taken_same(c, b),
        c.v_phase_spec() is Closing ==> (c.v_close_spec() matches Some((app, x, w)) && !app && w.len() == 0 && reason_in(r.0.v_out_log(), v.log, b, x)
            && closed_told(c, v.log, b, x)),
{
    reveal(accept_run);
    assert(link_ok(v) && v.h3s.conn.v_phase_spec() is Open) by {
        reveal(rx_ready);
    }
    quic::api_spec::opened::lemma_walk_wf(d, rx_keys(v.keys, false), None, seq![None::<u64>, None, None], r.2, r.3);
    quic::api_spec::pipe_step::lemma_first_passes(r.1, d.len() as usize, path, now, rand, tp, r.0);
    let offs = lemma_born_each(d, rx_keys(v.keys, false), r.2, r.3);
    let b = lemma_rx_log(v, rx_keys(v.keys, false), d, offs, r.2, r.3, c, path, d.len() as usize, now, rand, None);
    lemma_run_placed(r.0, r.1, c, d, path, now, rand, tp, v.log, b);
    reveal(first_entry);
    reveal(enters_first);
    assert(walk_rests(None, None, dgram_gen(v, d), r.2, r.3)) by {
        reveal(walk_rests);
        lemma_walk_no_app(d, rx_keys(v.keys, false), seq![None::<u64>, None, None], r.2, r.3);
    }
    lemma_rests(None, None, c, d, dgram_gen(v, d), r.2, r.3, v.log, b);
    b
}

/// The log of the connection `c` the client's datagram `d` opened: `n` is the glue around it but for its log.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_log(n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams) -> (b: Seq<TlsCall>)
    requires
        crate::api_spec::qs_step::accept_keys_ok(d, n.keys),
        quic::api_spec::pipe_step::accept_datagram_step(d, path, now, rand, tp, n.keys, Some(n.h3s.conn)),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        n.keys.len() == 3 && n.keys[1] is None && n.keys[2] is None,
        n.kp is None && n.sec is None,
        n.tls.hs == tls::whole::hs_start(),
        n.tls.wire.peer_tp is None,
        n.tls.wire == tls::rfc8446::wire_start(),
    ensures
        link_ok(SpecQuicServer { log: b, ..n }),
        born_logged(SpecQuicServer { log: b, ..n }, d),
{
    hide(crate::keys::rfc_initial_keys);
    hide(link_ok);
    let c = n.h3s.conn;
    let r = lemma_accept_walk(n.keys, c, d, path, now, rand, tp);
    let od = crate::cids::initial_od(d)->Some_0;
    assert(crate::cids::initial_od(d) == Some(od) && n.keys[0] == Some(crate::keys::rfc_initial_keys(od))) by {
        reveal(crate::api_spec::qs_step::accept_keys_ok);
    }
    lemma_run_ready(n, od, d, path, now, rand, tp, r);
    lemma_acts_born(n.tls.cfg, n.tls.tp, od);
    assert(rx_keys(born(n, r.0, od).keys, false) =~= born_keys(d)) by {
        reveal(born_keys);
    }
    assert(got_places(born(n, r.0, od).log) =~= Seq::<nat>::empty()) by {
        reveal_with_fuel(got_places, 2);
    }
    let b = lemma_run_log(born(n, r.0, od), c, d, path, now, rand, tp, r);
    lemma_accept_streams(n.keys, c, d, path, now, rand, tp, r, od, b);
    lemma_born_logged(n, r.0, od, d, b);
    b
}

/// No packet entered, and no close.
pub proof fn lemma_logged_refl(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        n.log == o.log,
        n.kp == o.kp,
        n.h3s.conn.rx_log == o.h3s.conn.rx_log,
        n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open,
        o.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::ld_frames::ld_idle(o.h3s.conn.ld, n.h3s.conn.ld),
        n.h3s.conn.v_phase_spec() is Open ==> !quic::api_spec::ld_marks::renewed(n.h3s.conn.ld, o.h3s.conn.ld.steps.len() as int),
        !(o.h3s.conn.v_phase_spec() is Open && n.h3s.conn.v_phase_spec() is Closing),
        conn_rx_run(o.h3s.conn, n.h3s.conn, Seq::empty()),
        n.h3s.conn.v_client_scid_spec() == o.h3s.conn.v_client_scid_spec(),
        o.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::refusals::rec_tied(o.h3s.conn) && quic::api_spec::refusals::recs_plain(o.h3s.conn),
        o.keys.len() == 3,
        rx_pkts(o.h3s.conn) == got_pkts(o.log),
        rx_pkts(n.h3s.conn) == got_pkts(n.log),
    ensures
        rx_logged(o, n, d),
{
    lemma_rest_none(o.kp, n.kp, n.h3s.conn, o.log);
    if n.h3s.conn.v_phase_spec() is Open {
        lemma_ran_none(o.h3s.conn.ld, n.h3s.conn.ld, o.log, n.h3s.conn.v_now_spec());
    }
    if o.h3s.conn.v_phase_spec() is Open {
        lemma_conn_cut_none(o.h3s.conn, n.h3s.conn, o.log);
    } else {
        reveal(conn_cut);
    }
    lemma_ext_refl(o.log);
    lemma_gens_refl(o.log, top_gen(n.kp));
    reveal(pkts_told);
    reveal(rx_ext);
    reveal(rx_logged);
    reveal(recs_told);
}

/// The datagram's entries extend the log, and install nothing.
pub proof fn lemma_rx_ext(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(o, n, d),
    ensures
        rx_ext(o.log, n.log, d),
        log_ext(o.log, n.log),
        gens_by(o.log, n.log, top_gen(n.kp)),
{
    reveal(rx_logged);
    reveal(rx_ext);
}

} // verus!
