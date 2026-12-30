//! The log over one datagram: the packets the pipeline processed are entered in it, and the one that closed the connection
//! (`lemma_receive_log`, `lemma_accept_log`), over `on_datagram`'s pass and those behind it (`api_spec::passes`). The entries are no TLS calls and install nothing, so what the glue knows of the log stays
//! (`lemma_quiet_core`, `lemma_quiet_held`).
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_drops::{placed_mid, rx_placed};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_taken::{born_all, born_cx, born_keys, born_largest, born_rx, born_took, born_walked, marked_off};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::got_places;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes_flat::{first_places, flat_marks, lemma_first_places, lemma_listed_is, lemma_listed_same, lemma_pipe_told, listed_offs, marks_of, marks_ok, next_state,
    offs_from, pipe_marks, pipe_told, in_turns};
#[cfg(verus_keep_ghost)]
use quic::api_spec::walk_order::{placed, walk_placed};
use vstd::prelude::*;

use super::inv::*;
use super::kp::*;
use super::*;
use crate::api_spec::qs_acts::*;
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
use quic::api_spec::ld_frames::ld_idle;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::opened::*;
use quic::api_spec::p4d::*;
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::walk_gen::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{accept_cx, largest3, largest_ok, pass_cx, pipe_mid};
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{first_ok, lemma_first_none, lemma_first_pass, lemma_next_opened, lemma_open_next, lemma_pass_moved, lemma_passes_ended,
    lemma_passes_keep, lemma_passes_none, open_next_kp, pass_at, pass_due, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{kinds_upto, ld_frames, taken_kinds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::{lemma_renewed_on, renewed};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdAct;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::did_one;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::conn::{has_short, taken_frames, lemma_rx_rec_steps_unfold, rx_rec_chain, rx_rec_ev_ok, RecSt, RxRecEv};
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::gen_sel;
#[cfg(verus_keep_ghost)]
use quic::walk_own::*;
#[cfg(verus_keep_ghost)]
use quic::header::*;
#[cfg(verus_keep_ghost)]
use quic::protect::*;
use quic::aead::MAX_UDP_PAYLOAD;
#[cfg(verus_keep_ghost)]
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use crate::cids::{accept_by, accept_rx, lemma_accept_by, lemma_pass_cids, AcceptPath};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::recv_stream::SpecStreamEvent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::{conn_rx, conn_read, conn_read_ok, conn_rst, rx_run_one, still_one};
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
        took == marks_of(c0, c1, path, len, now, ps, e),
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
    let t0 = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] c1.v_dgram_in(c0, ps, took, e) && (c1.v_phase_spec() is Open
        ==> c1.v_dgram_took(c0, path, ps, took)) && quic::rfc_conn::conn_took_logged(c0, c1, path, len, now, ps, e, took);
    assert(marks_ok(c0, c1, path, len, now, ps, e, t0));
    marks_of(c0, c1, path, len, now, ps, e)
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

/// Each entry that `b` adds to `a` is a packet of `ps` that `took` marks, taken from `d`; a 1-RTT one under the keys of number `gn`.
#[verifier::opaque]
spec fn run_pkts(d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>, a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|i: int| a.len() <= i < b.len() ==> (#[trigger] b[i] matches TlsCall::Got { d: x, gen, p, .. } && x == d && gen_is(gn, gen, p) && exists|j: int|
        0 <= j < took.len() && #[trigger] took[j] && ps[j] == p)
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
proof fn lemma_step_early(top: nat, c0: SpecConn, a: Seq<TlsCall>, c1: SpecConn, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, d: Seq<u8>, offs: Seq<nat>, gn: nat,
    path: PathId, len: usize, ps: Seq<SpecPlain>, took: Seq<bool>, e: Option<(u64, SpecPlain)>)
    requires
        taken_same(c0, a),
        c0.v_phase_spec() is Open,
        c1.v_dgram_in(c0, ps, took, e),
        quic::conn::conn_marked(c0, c1, path, len, ps, e, took),
    ensures
        initials_early(got_pkts(got_run(top, cfg, tp, a, d, offs, gn, ps, took))),
{
    let h = PacketKind::Handshake;
    quic::conn::lemma_marked_initials(c0, c1, path, len, ps, e, took);
    lemma_unfold_v_dgram_in(c1, c0, ps, took, e);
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
proof fn lemma_rx_refused(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, h: SpecPlain, c1: SpecConn, g: Seq<TlsCall>, code: u64)
    -> (b: Seq<TlsCall>)
    requires
        rx_ready(v),
        keys_from(v, ks),
        refused_in(d, ks, v.kp, largest3(v.h3s.conn), code, h),
        v.h3s.conn.v_live(h.kind),
        !v.h3s.conn.v_recv(h.kind).received_pns().contains(h.pn),
        h.kind is Initial ==> c1.v_live(h.kind),
        v.log.len() > 0,
        none_refused(g),
        acts_ok(v.tls.cfg, v.tls.tp, g),
        gots_of(v.log, g, d),
        rx_ext(v.log, g, d),
        odcid_of(g) == odcid_of(v.log),
        taken_same(c1, g),
        !was_got(g, h.kind, h.pn),
        c1.v_phase_spec() is Closing,
        rx_pkts(c1) == got_pkts(g),
        c1.v_close_spec() matches Some((app, c, _)) && !app && c == code,
        judged_clean(c1),
        quic::rfc_conn::none_closes(c1.rx_log),
    ensures
        acts_ok(v.tls.cfg, v.tls.tp, b),
        odcid_of(b) == odcid_of(v.log),
        rx_ext(v.log, b, d),
        taken_same(c1, b),
        reason_in(v.h3s.conn.v_out_log(), v.log, b, code),
        b == g.push(b.last()) && (b.last() matches TlsCall::Bad { p, code: x, .. } && p == h && x == code),
        app_alone(ks) && only_app(v.log, g) ==> only_app(v.log, b),
        pkt_of(b.last()) matches Some((x, gen, p)) && x == d && gen_is(dgram_gen(v, d), gen, p),
{
    hide(quic::api_spec::opened::refused_at);
    hide(rx_from);
    let gn = dgram_gen(v, d);
    let (cfg, tp, a, c0) = (v.tls.cfg, v.tls.tp, v.log, v.h3s.conn);
    lemma_refuses(v, ks, d, code, h);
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
        assert(h.kind is OneRtt) by {
            reveal(quic::api_spec::opened::refused_at);
        }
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

/// The packets processed came to the connection.
#[verifier::spinoff_prover]
proof fn lemma_enters_gots(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, took: Seq<bool>, a: Seq<TlsCall>, g: Seq<TlsCall>)
    requires
        c1.hs == c0.hs,
        took.len() == ps.len(),
        c1.v_dgram_in(c0, ps, took, e),
        quic::conn::conn_marked(c0, c1, path, len, ps, e, took),
        run_pkts(d, gn, ps, took, a, g),
    ensures
        len == d.len() || len == 0 ==> enters(c1, d, gn, ps, e, a, g),
{
    lemma_unfold_v_odcid_spec(c0);
    lemma_unfold_v_odcid_spec(c1);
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
proof fn lemma_enters_bad(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, took: Seq<bool>, a: Seq<TlsCall>, g: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        c1.hs == c0.hs,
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
    lemma_unfold_v_odcid_spec(c0);
    lemma_unfold_v_odcid_spec(c1);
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
        rest_new(o, n, c, gn, a, b),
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

// ---- One pass over the datagram, the first or a further one (`api_spec::passes`).

/// What one pass, the first too, says of its packets and of the connection `b` it leaves.
#[verifier::spinoff_prover]
pub proof fn lemma_pass_facts(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>, first: bool) -> (took: Seq<bool>)
    requires
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
    ensures
        took.len() == ps.len(),
        took == marks_of(a, b, path, len, now, ps, e),
        b.v_dgram_in(a, ps, took, e),
        b.v_phase_spec() is Open ==> b.v_dgram_took(a, path, ps, took),
        quic::conn::conn_marked(a, b, path, len, ps, e, took),
        b.rx_log == a.rx_log + quic::rfc_conn::marked_pkts(path, quic::rfc_conn::rx_time(a, now), a.out_log.len(), ps, took),
        a.v_phase_spec() is Open && b.v_phase_spec() is Closing && ps.len() > 0 ==> quic::rfc_conn::closed_why_of(a, b, len, ps, e, took),
        a.v_phase_spec() is Open && b.v_phase_spec() is Closing && ps.len() == 0 ==> quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(b), b.rx_log,
            b.out_log) && quic::rfc_conn::none_closes(b.rx_log),
        kinds_upto(a.ld, b.ld, ps, took, b.v_now_spec(), a.v_peer_ack_tp_spec()),
        b.v_now_spec() == quic::api_spec::ld_run::clamped(now, a.v_now_spec()),
        a.v_phase_spec() is Open && b.v_phase_spec() is Closing ==> (b.v_close_spec() matches Some((_, _, w)) && w.len() == 0),
        (b.rs is Some) == (a.rs is Some),
        b.hs == a.hs,
        b.live.complete == a.live.complete,
        b.v_out_log() == a.v_out_log(),
        b.v_peer_ack_tp_spec() == a.v_peer_ack_tp_spec(),
        b.v_live(PacketKind::Initial) ==> a.v_live(PacketKind::Initial),
        b.v_live(PacketKind::Handshake) ==> a.v_live(PacketKind::Handshake),
        forall|x: Seq<u8>| #[trigger] a.cids.issued_g.contains(x) ==> b.cids.issued_g.contains(x),
{
    lemma_pass_moved(a, b, path, len, ps, e, now, rand, first);
    lemma_pass_cids(a, b, path, len, ps, e, now, rand, first);
    assert forall|x: Seq<u8>| #[trigger] a.cids.issued_g.contains(x) implies b.cids.issued_g.contains(x) by {
        if !quic::conn::cids_kept(a, b) {
            let i = choose|i: int| 0 <= i < a.cids.issued_g.len() && a.cids.issued_g[i] == x;
            assert(b.cids.issued_g[i] == x);
        }
    }
    let g = quic::crypto_count::plains_crypto(ps);
    lemma_unfold_v_crypto_kept_g(b, a, g);
    lemma_kept_told(b, a, None, g);
    lemma_unfold_v_peer_ack_tp_spec(a);
    lemma_unfold_v_peer_ack_tp_spec(b);
    lemma_unfold_v_peer_mad_spec(a);
    lemma_unfold_v_peer_mad_spec(b);
    lemma_unfold_v_now_spec(b);
    let (w, req) = (b.v_rx_paths(a, len as nat, rand), b.v_rx_rec_req(a, path));
    lemma_rx_rec_steps_unfold(a.rs, b.rs, a.ld, b.ld, path, ps, b.v_now_spec(), a.v_peer_ack_tp_spec(), req, quic::conn::paths_in(w, first));
    reveal(quic::rfc_conn::conn_closed_why);
    reveal(quic::rfc_conn::conn_took_logged);
    let t0 = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] b.v_dgram_in(a, ps, took, e) && (b.v_phase_spec() is Open
        ==> b.v_dgram_took(a, path, ps, took)) && quic::rfc_conn::conn_took_logged(a, b, path, len, now, ps, e, took);
    assert(marks_ok(a, b, path, len, now, ps, e, t0));
    marks_of(a, b, path, len, now, ps, e)
}

/// One event of loss recovery takes its history on (quic's `lemma_ev_grew`).
proof fn lemma_ev_on(o: RecSt, n: RecSt, e: RxRecEv, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId)
    requires
        rx_rec_ev_ok(o, n, e, path, packets, now, tp, at),
    ensures
        n.ld.grew(o.ld),
        e is Burst ==> renewed(n.ld, o.ld.steps.len() as int),
{
    match e {
        RxRecEv::AddPath(q) => {
            let s = quic::api_spec::evict::path_slot(q);
            if did_one(o.ld, n.ld, LdAct::Path { q: s }) {
                quic::api_spec::ld_heard::lemma_heard_one_grew(o.ld, n.ld, LdAct::Path { q: s });
            } else {
                quic::api_spec::ld_heard::lemma_heard_one_grew(o.ld, n.ld, LdAct::Reset { q: s });
            }
        },
        RxRecEv::DiscardInitial(i) => quic::api_spec::ld_heard::lemma_heard_one_grew(o.ld, n.ld, LdAct::Discard { k: PacketKind::Initial }),
        RxRecEv::Ack(i, j) => {
            let f = quic::conn::rx_frame(packets, i, j)->0;
            quic::api_spec::ld_after::lemma_frame_grew(o.ld, n.ld, (packets[i as int].kind, f), now, tp);
        },
        RxRecEv::Challenge(i, j) => quic::api_spec::ld_run::lemma_grew_refl(o.ld),
        RxRecEv::Moved(i, j) => quic::api_spec::ld_run::lemma_grew_refl(o.ld),
        RxRecEv::Validated(q, i, j) => quic::api_spec::ld_heard::lemma_heard_one_grew(o.ld, n.ld, LdAct::Reset {
            q: quic::api_spec::evict::path_slot(q),
        }),
        RxRecEv::Burst(i) => {
            quic::api_spec::ld_heard::lemma_heard_one_grew(o.ld, n.ld, LdAct::Burst);
            reveal(renewed);
            assert(n.ld.steps[o.ld.steps.len() as int].act is Burst);
        },
    }
}

proof fn lemma_evs_on(t: Seq<RecSt>, evs: Seq<RxRecEv>, x: int, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId, y: int)
    requires
        t.len() == evs.len() + 1,
        0 <= x <= evs.len(),
        forall|x: int| 0 <= x < evs.len() ==> rx_rec_ev_ok(t[x], t[x + 1], #[trigger] evs[x], path, packets, now, tp, at),
        0 <= y < evs.len() && evs[y] is Burst,
    ensures
        t[x].ld.grew(t[0].ld),
        y < x ==> renewed(t[x].ld, t[0].ld.steps.len() as int),
    decreases x,
{
    hide(rx_rec_ev_ok);
    if x > 0 {
        lemma_evs_on(t, evs, x - 1, path, packets, now, tp, at, y);
        assert(rx_rec_ev_ok(t[x - 1], t[x - 1 + 1], evs[x - 1], path, packets, now, tp, at));
        lemma_ev_on(t[x - 1], t[x], evs[x - 1], path, packets, now, tp, at);
        quic::api_spec::ld_run::lemma_grew_trans(t[0].ld, t[x - 1].ld, t[x].ld);
        let l = t[0].ld.steps.len() as int;
        assert(l <= t[x - 1].ld.steps.len()) by {
            reveal(LdRun::grew);
        }
        quic::api_spec::ld_run::lemma_grew_refl(t[x].ld);
        if y == x - 1 {
            lemma_renewed_on(t[x].ld, t[x].ld, t[x - 1].ld.steps.len() as int, l);
        } else if y < x - 1 {
            lemma_renewed_on(t[x - 1].ld, t[x].ld, l, l);
        }
    } else {
        quic::api_spec::ld_run::lemma_grew_refl(t[0].ld);
    }
}

/// A pass with a packet processed gives a new allowance.
#[verifier::spinoff_prover]
proof fn lemma_pass_renewed(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, first: bool, took: Seq<bool>, z: int)
    requires
        a.rs is Some,
        b.rs is Some,
        conn_step_pass(a, b, path, len, packets, error, now, rand, first),
        b.v_dgram_took(a, path, packets, took),
        0 <= z < took.len() && took[z],
    ensures
        renewed(b.ld, a.ld.steps.len() as int),
{
    let (w, req) = (b.v_rx_paths(a, len as nat, rand), b.v_rx_rec_req(a, path));
    let (t0, tp) = (b.v_now_spec(), a.v_peer_ack_tp_spec());
    let qs = quic::conn::paths_in(w, first);
    lemma_rx_rec_steps_unfold(a.rs, b.rs, a.ld, b.ld, path, packets, t0, tp, req, qs);
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: a.rs->0, ld: a.ld, active: qs.a.active_spec() }, RecSt { v: b.rs->0, ld: b.ld, active: qs.b.active_spec() },
        evs, t, path, packets, t0, tp, qs.a.active_spec(), req) && quic::conn::rx_paths_ok(qs, evs, path, packets, t0, tp);
    let (k, pn) = (packets[z].kind, packets[z].pn);
    assert((req.recorded)((k, pn))) by {
        lemma_unfold_v_rx_rec_req(b, a, path);
        lemma_unfold_v_dgram_took(b, a, path, packets, took);
        assert(took_pn(packets, took, k, pn));
    }
    let i = choose|i: int| 0 <= i < packets.len() && (#[trigger] packets[i]).kind == k && packets[i].pn == pn && evs.contains(RxRecEv::Burst(i as nat));
    let y = choose|y: int| 0 <= y < evs.len() && evs[y] == RxRecEv::Burst(i as nat);
    lemma_evs_on(t, evs, evs.len() as int, path, packets, t0, tp, qs.a.active_spec(), y);
}

/// Events pushed behind those held leave what was read (quic's `lemma_read_pushed`).
proof fn lemma_pushed_read(o: SpecConn, c: SpecConn, n: Seq<SpecStreamEvent>, x: u64)
    requires
        conn_rx(c, x).events == conn_rx(o, x).events + quic::streams::rx_of(n, x),
        quic::recv_stream::event_views(c.streams.events) == quic::recv_stream::event_views(o.streams.events) + n,
    ensures
        still_one(o, c, x),
{
    quic::h3s_g1::lemma_rx_of_add(quic::recv_stream::event_views(o.streams.events), n, x);
    if conn_read_ok(o, x) {
        assert(conn_read(c, x) =~= conn_read(o, x));
    }
}

/// A pass takes the frames of the packets it processed (quic's `lemma_rx_run_took`, for any pass).
#[verifier::spinoff_prover]
proof fn lemma_rx_run_pass(o: SpecConn, c: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>, first: bool, took: Seq<bool>)
    requires
        conn_step_pass(o, c, path, len, ps, error, now, rand, first),
        c.v_phase_spec() is Open ==> c.v_dgram_took(o, path, ps, took),
    ensures
        conn_rx_run(o, c, taken_frames(ps, took)),
{
    reveal(conn_rx_run);
    reveal(quic::streams::peer_step);
    reveal(quic::streams::rx_took);
    if c.v_phase_spec() is Open {
        lemma_unfold_v_dgram_took(c, o, path, ps, took);
        let fs = taken_frames(ps, took);
        let n = quic::streams::ev_pushed(o.streams.events, c.streams.events);
        assert(quic::streams::streams_took(o.streams.streams, c.streams.streams, fs));
        assert forall|x: u64| #[trigger] rx_run_one(o, c, fs, x) by {
            match (o.streams.streams, c.streams.streams) {
                (Some(s0), Some(s1)) => {
                    assert(quic::streams::peer_rx(s0, s1, n));
                    assert(quic::streams::part_took(s0.rx_spec(x), s1.rx_spec(x), fs, x));
                    assert(quic::streams::reset_took(s0.reset_rec(x), s1.reset_rec(x), fs, x));
                    assert(quic::streams::end_took(s0.send_ended(x), s1.send_ended(x), fs, x));
                },
                _ => {
                    assert(n =~= Seq::<SpecStreamEvent>::empty());
                    assert(quic::streams::rx_of(n, x) =~= Seq::<SpecStreamEvent>::empty());
                    assert(conn_rx(o, x).events + quic::streams::rx_of(n, x) =~= conn_rx(o, x).events);
                    quic::streams::lemma_chunks_none(fs, x);
                    assert(conn_rx(o, x).ins + quic::streams::chunks_in(fs, x) =~= conn_rx(o, x).ins);
                },
            }
            lemma_pushed_read(o, c, n, x);
        }
    }
}

// ---- The marks of two lists of packets, one after the other.

proof fn lemma_marks_prefix(a: Seq<SpecPlain>, b: Seq<SpecPlain>, s: Seq<bool>)
    requires
        s.len() <= a.len(),
    ensures
        taken_frames(a + b, s) == taken_frames(a, s),
        forall|k: PacketKind| #[trigger] taken_crypto(a + b, s, k) == taken_crypto(a, s, k),
        taken_kinds(a + b, s) == taken_kinds(a, s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_marks_prefix(a, b, s.drop_last());
        assert((a + b)[s.len() - 1] == a[s.len() - 1]);
        assert forall|k: PacketKind| #[trigger] taken_crypto(a + b, s, k) == taken_crypto(a, s, k) by {
            assert(taken_crypto(a + b, s.drop_last(), k) == taken_crypto(a, s.drop_last(), k));
        }
    }
}

proof fn lemma_marks_cat(a: Seq<SpecPlain>, s: Seq<bool>, b: Seq<SpecPlain>, t: Seq<bool>)
    requires
        s.len() == a.len(),
        t.len() <= b.len(),
    ensures
        taken_frames(a + b, s + t) == taken_frames(a, s) + taken_frames(b, t),
        forall|k: PacketKind| #[trigger] taken_crypto(a + b, s + t, k) == taken_crypto(a, s, k) + taken_crypto(b, t, k),
        taken_kinds(a + b, s + t) == taken_kinds(a, s) + taken_kinds(b, t),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(s + t =~= s);
        lemma_marks_prefix(a, b, s);
        assert(taken_frames(a, s) + taken_frames(b, t) =~= taken_frames(a, s));
        assert(taken_kinds(a, s) + taken_kinds(b, t) =~= taken_kinds(a, s));
        assert forall|k: PacketKind| #[trigger] taken_crypto(a + b, s + t, k) == taken_crypto(a, s, k) + taken_crypto(b, t, k) by {
            assert(taken_crypto(a, s, k) + taken_crypto(b, t, k) =~= taken_crypto(a, s, k));
        }
    } else {
        let n = t.len() - 1;
        let t0 = t.drop_last();
        lemma_marks_cat(a, s, b, t0);
        assert((s + t).drop_last() =~= s + t0);
        assert((a + b)[s.len() + n] == b[n]);
        assert((s + t)[s.len() + n] == t[n]);
        if t[n] {
            assert((taken_frames(a, s) + taken_frames(b, t0)) + b[n].frames =~= taken_frames(a, s) + (taken_frames(b, t0) + b[n].frames));
            let x = quic::api_spec::ld_frames::of_kind(b[n].kind, b[n].frames);
            assert((taken_kinds(a, s) + taken_kinds(b, t0)) + x =~= taken_kinds(a, s) + (taken_kinds(b, t0) + x));
        }
        assert forall|k: PacketKind| #[trigger] taken_crypto(a + b, s + t, k) == taken_crypto(a, s, k) + taken_crypto(b, t, k) by {
            assert(taken_crypto(a + b, s + t0, k) == taken_crypto(a, s, k) + taken_crypto(b, t0, k));
            let x = quic::conn::crypto_chunks(b[n].frames);
            assert((taken_crypto(a, s, k) + taken_crypto(b, t0, k)) + x =~= taken_crypto(a, s, k) + (taken_crypto(b, t0, k) + x));
        }
    }
}

proof fn lemma_took_pn_cat(a: Seq<SpecPlain>, s: Seq<bool>, b: Seq<SpecPlain>, t: Seq<bool>)
    requires
        s.len() == a.len(),
        t.len() == b.len(),
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] took_pn(a + b, s + t, k, pn) <==> took_pn(a, s, k, pn) || took_pn(b, t, k, pn),
{
    assert forall|k: PacketKind, pn: u64| #[trigger] took_pn(a + b, s + t, k, pn) <==> took_pn(a, s, k, pn) || took_pn(b, t, k, pn) by {
        if took_pn(a + b, s + t, k, pn) {
            let i = choose|i: int| 0 <= i < (s + t).len() && #[trigger] (s + t)[i] && (a + b)[i].kind == k && (a + b)[i].pn == pn;
            if i < s.len() {
                assert(s[i] && a[i] == (a + b)[i]);
            } else {
                assert(t[i - s.len()] && b[i - s.len()] == (a + b)[i]);
            }
        }
        if took_pn(a, s, k, pn) {
            let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i] && a[i].kind == k && a[i].pn == pn;
            assert((s + t)[i] && (a + b)[i] == a[i]);
        }
        if took_pn(b, t, k, pn) {
            let i = choose|i: int| 0 <= i < t.len() && #[trigger] t[i] && b[i].kind == k && b[i].pn == pn;
            assert((s + t)[s.len() + i] && (a + b)[s.len() + i] == b[i]);
        }
    }
}

/// What loss recovery took of the passes before, in full, then of this one.
#[verifier::spinoff_prover]
proof fn lemma_kinds_cat(o: LdRun, m: LdRun, n: LdRun, a: Seq<SpecPlain>, s: Seq<bool>, b: Seq<SpecPlain>, t: Seq<bool>, now: u64, tp: AckTp)
    requires
        s.len() == a.len(),
        t.len() <= b.len(),
        ld_frames(o, m, taken_kinds(a, s), now, tp),
        kinds_upto(m, n, b, t, now, tp),
    ensures
        kinds_upto(o, n, a + b, s + t, now, tp),
    decreases t.len(),
{
    reveal_with_fuel(kinds_upto, 2);
    if t.len() == 0 {
        assert(s + t =~= s);
        lemma_marks_prefix(a, b, s);
        assert(ld_idle(m, n)) by {
            reveal(kinds_upto);
        }
        quic::api_spec::ld_frames::lemma_frames_idle(o, m, n, taken_kinds(a, s), now, tp);
        assert(taken_kinds(a + b, s + t) == taken_kinds(a, s));
        quic::api_spec::ld_frames::lemma_kinds_all(o, n, a + b, s + t, now, tp);
        assert(kinds_upto(o, n, a + b, s + t, now, tp));
    } else {
        let k = t.len() - 1;
        let t0 = t.drop_last();
        assert((s + t).drop_last() =~= s + t0);
        assert((a + b)[s.len() + k] == b[k]);
        assert((s + t).last() == t.last());
        if t.last() {
            let m2 = choose|m2: LdRun| #[trigger] ld_frames(m, m2, taken_kinds(b, t0), now, tp) && quic::api_spec::ld_frames::ld_upto(m2, n,
                quic::api_spec::ld_frames::of_kind(b[k].kind, b[k].frames), now, tp);
            quic::api_spec::ld_frames::lemma_frames_cat(o, m, m2, taken_kinds(a, s), taken_kinds(b, t0), now, tp);
            lemma_marks_cat(a, s, b, t0);
            quic::api_spec::ld_frames::lemma_kinds_next(o, m2, n, a + b, s + t0, true, now, tp);
            assert((s + t0).push(true) =~= s + t);
        } else {
            assert(kinds_upto(m, n, b, t0, now, tp));
            lemma_kinds_cat(o, m, n, a, s, b, t0, now, tp);
            assert(kinds_upto(o, n, a + b, s + t, now, tp));
        }
    }
}

proof fn lemma_run_front(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, x: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, o2: Seq<nat>, gn: nat, a: Seq<SpecPlain>,
    b: Seq<SpecPlain>, s: Seq<bool>)
    requires
        s.len() <= a.len(),
        a.len() == offs.len(),
    ensures
        got_run(top, cfg, tp, x, d, offs + o2, gn, a + b, s) == got_run(top, cfg, tp, x, d, offs, gn, a, s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_run_front(top, cfg, tp, x, d, offs, o2, gn, a, b, s.drop_last());
        assert((a + b)[s.len() - 1] == a[s.len() - 1]);
        assert((offs + o2)[s.len() - 1] == offs[s.len() - 1]);
    }
}

/// `y` goes on from `x` by packets of `ps` that `took` marks, taken from `d`, the same as `z` does.
spec fn run_on(d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>, x: Seq<TlsCall>, y: Seq<TlsCall>, z: Seq<TlsCall>) -> bool {
    &&& x.len() <= y.len() == z.len()
    &&& forall|i: int| 0 <= i < x.len() ==> #[trigger] y[i] == x[i]
    &&& forall|i: int| x.len() <= i < y.len() ==> (#[trigger] y[i] matches TlsCall::Got { d: v, gen, p, .. } && v == d && gen_is(gn, gen, p)
        && (z[i] matches TlsCall::Got { p: q, .. } && q == p) && exists|j: int| 0 <= j < took.len() && #[trigger] took[j] && ps[j] == p)
}

/// One list of packets then another: the entries of the second are those a run of its own would make after the first's, but for when
/// the datagram was taken up.
#[verifier::spinoff_prover]
proof fn lemma_run_cat(top: nat, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, base: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, o2: Seq<nat>, gn: nat, a: Seq<SpecPlain>,
    s: Seq<bool>, b: Seq<SpecPlain>, t: Seq<bool>)
    requires
        s.len() == a.len(),
        offs.len() == a.len(),
        o2.len() == b.len(),
        t.len() <= b.len(),
        forall|i: int| 0 <= i < t.len() && #[trigger] t[i] ==> takes(top, cfg, tp, base, d, o2[i], gn, b[i]),
    ensures
        ({
            let x = got_run(top, cfg, tp, base, d, offs, gn, a, s);
            let y = got_run(top, cfg, tp, base, d, offs + o2, gn, a + b, s + t);
            let z = got_run(top, cfg, tp, x, d, o2, gn, b, t);
            run_on(d, gn, b, t, x, y, z) && got_pkts(y) == got_pkts(z)
        }),
    decreases t.len(),
{
    let x = got_run(top, cfg, tp, base, d, offs, gn, a, s);
    if t.len() == 0 {
        assert(s + t =~= s);
        lemma_run_front(top, cfg, tp, base, d, offs, o2, gn, a, b, s);
    } else {
        let n = t.len() - 1;
        let t0 = t.drop_last();
        assert forall|i: int| 0 <= i < t0.len() && #[trigger] t0[i] implies takes(top, cfg, tp, base, d, o2[i], gn, b[i]) by {
            assert(t[i]);
        }
        lemma_run_cat(top, cfg, tp, base, d, offs, o2, gn, a, s, b, t0);
        assert((s + t).drop_last() =~= s + t0);
        assert((a + b)[s.len() + n] == b[n]);
        assert((offs + o2)[s.len() + n] == o2[n]);
        assert((s + t).last() == t[n]);
        let y0 = got_run(top, cfg, tp, base, d, offs + o2, gn, a + b, s + t0);
        let z0 = got_run(top, cfg, tp, x, d, o2, gn, b, t0);
        let y = got_run(top, cfg, tp, base, d, offs + o2, gn, a + b, s + t);
        let z = got_run(top, cfg, tp, x, d, o2, gn, b, t);
        if t[n] {
            let e = got_entry(top, cfg, tp, base, d, o2[n], gn, b[n]);
            let f = got_entry(top, cfg, tp, x, d, o2[n], gn, b[n]);
            assert(e matches TlsCall::Got { d: v, gen, p, .. } && v == d && p == b[n] && gen_is(gn, gen, p)) by {
                assert(t[n]);
                reveal(takes);
            }
            assert(y == y0.push(e) && z == z0.push(f));
            lemma_got_push(y0, e);
            lemma_got_push(z0, f);
            assert(run_on(d, gn, b, t, x, y, z)) by {
                assert forall|i: int| 0 <= i < x.len() implies #[trigger] y[i] == x[i] by {
                    assert(y0[i] == x[i]);
                }
                assert forall|i: int| x.len() <= i < y.len() implies (#[trigger] y[i] matches TlsCall::Got { d: v, gen, p, .. } && v == d
                    && gen_is(gn, gen, p) && (z[i] matches TlsCall::Got { p: q, .. } && q == p) && exists|j: int| 0 <= j < t.len()
                    && #[trigger] t[j] && b[j] == p) by {
                    if i < y0.len() {
                        assert(y[i] == y0[i] && z[i] == z0[i]);
                        let j = choose|j: int| 0 <= j < t0.len() && #[trigger] t0[j] && b[j] == y0[i]->Got_p;
                        assert(t[j]);
                    } else {
                        assert(t[n]);
                    }
                }
            }
        } else {
            assert(y == y0 && z == z0);
            assert forall|i: int| x.len() <= i < y.len() implies exists|j: int| 0 <= j < t.len() && #[trigger] t[j] && b[j] == (#[trigger] y[i])->Got_p by {
                assert(y0[i] is Got);
                let j = choose|j: int| 0 <= j < t0.len() && #[trigger] t0[j] && b[j] == y0[i]->Got_p;
                assert(t[j]);
            }
        }
    }
}

// ---- The passes, as one list judged in turn.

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
        offs.len() == ps.len(),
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

/// The places a walk was placed at are where its packets open.
#[verifier::spinoff_prover]
proof fn lemma_placed_each(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, over: bool, offs: Seq<nat>, stop: nat)
    requires
        walk_placed(d, ks, kp, largest, ps, e, over, offs, stop),
    ensures
        opens_each(d, ks, kp, largest, ps, offs),
        offs.len() == ps.len(),
{
    hide(opened_at);
    reveal(walk_placed);
    reveal(placed);
    reveal(opens_each);
}

/// The log so far, and the packets given to the connection with those it processed.
ghost struct Tally {
    g: Seq<TlsCall>,
    offs: Seq<nat>,
    ps: Seq<SpecPlain>,
    took: Seq<bool>,
}

/// While the connection `c` is open: the log is the run of the packets it processed, and loss recovery took their frames, at the
/// datagram's time `t`.
spec fn open_acc(v: SpecQuicServer, d: Seq<u8>, kp2: Option<SpecKeyPhase>, t: u64, c: SpecConn, x: Tally) -> bool {
    let (c0, top, gn) = (v.h3s.conn, top_gen(kp2), dgram_gen(v, d));
    &&& x.took.len() == x.ps.len()
    &&& x.offs.len() == x.ps.len()
    &&& x.g == got_run(top, v.tls.cfg, v.tls.tp, v.log, d, x.offs, gn, x.ps, x.took)
    &&& forall|i: int| 0 <= i < x.took.len() && #[trigger] x.took[i] ==> takes(top, v.tls.cfg, v.tls.tp, v.log, d, x.offs[i], gn, x.ps[i]) && !was_got(v.log,
        x.ps[i].kind, x.ps[i].pn)
    &&& forall|i: int, j: int| 0 <= i < j < x.took.len() && #[trigger] x.took[i] && #[trigger] x.took[j] ==> !(x.ps[i].kind == x.ps[j].kind
        && x.ps[i].pn == x.ps[j].pn)
    &&& ld_frames(c0.ld, c.ld, taken_kinds(x.ps, x.took), t, ack_tp_in(v.log))
    &&& c.v_peer_ack_tp_spec() == ack_tp_in(v.log)
    &&& c.v_now_spec() == t || c.v_now_spec() == c0.v_now_spec()
    &&& c.v_live(PacketKind::Initial) ==> c0.v_live(PacketKind::Initial)
    &&& c.v_live(PacketKind::Handshake) ==> c0.v_live(PacketKind::Handshake)
    &&& c.live.complete == c0.live.complete
    &&& (c.rs is Some) == (c0.rs is Some)
    &&& c.rs is Some && got_new(v.log, x.g) ==> renewed(c.ld, c0.ld.steps.len() as int)
    &&& c.rs is Some && !got_new(v.log, x.g) ==> !renewed(c.ld, c0.ld.steps.len() as int)
}

/// The places of one list then another.
proof fn lemma_places_cat(a: Seq<nat>, b: Seq<nat>, u: Seq<bool>, v: Seq<bool>)
    requires
        a.len() == u.len(),
        v.len() <= b.len(),
    ensures
        marked_off(a + b, u + v) == marked_off(a, u) + marked_off(b, v),
    decreases v.len(),
{
    if v.len() == 0 {
        assert(u + v =~= u);
        lemma_places_front(a, b, u);
        assert(marked_off(a, u) + Seq::<nat>::empty() =~= marked_off(a, u));
    } else {
        let w = v.drop_last();
        lemma_places_cat(a, b, u, w);
        assert((u + v).drop_last() =~= u + w);
        assert((u + v).last() == v.last());
        assert((a + b)[(u + v).len() - 1] == b[v.len() - 1]);
        if v.last() {
            assert(marked_off(a, u) + marked_off(b, w).push(b[v.len() - 1]) =~= (marked_off(a, u) + marked_off(b, w)).push(b[v.len() - 1]));
        }
    }
}

proof fn lemma_places_front(a: Seq<nat>, b: Seq<nat>, u: Seq<bool>)
    requires
        u.len() <= a.len(),
    ensures
        marked_off(a + b, u) == marked_off(a, u),
    decreases u.len(),
{
    if u.len() > 0 {
        lemma_places_front(a, b, u.drop_last());
        assert((a + b)[u.len() - 1] == a[u.len() - 1]);
    }
}

/// What holds of the connection `c` after some of the passes over `d`, whose key phase will be `kp2`, with the log `x.g`.
#[verifier::opaque]
spec fn acc(v: SpecQuicServer, d: Seq<u8>, kp2: Option<SpecKeyPhase>, t: u64, c: SpecConn, x: Tally) -> bool {
    let c0 = v.h3s.conn;
    &&& acts_ok(v.tls.cfg, v.tls.tp, x.g)
    // each entry for a packet processed names its place
    &&& x.offs.len() == x.took.len()
    &&& got_places(x.g) == got_places(v.log) + marked_off(x.offs, x.took)
    &&& odcid_of(x.g) == odcid_of(v.log)
    &&& rx_ext(v.log, x.g, d)
    &&& gens_by(v.log, x.g, top_gen(kp2))
    &&& taken_same(c, x.g)
    &&& conn_rx_run(c0, c, got_frames(x.g, v.log.len() as int))
    &&& c.hs == c0.hs
    &&& c.v_out_log() == c0.v_out_log()
    &&& conn_ran(c0.ld, c, v.log, x.g)
    &&& conn_cut(c0, c, v.log, x.g)
    &&& c.v_phase_spec() is Closing ==> (c.v_close_spec() matches Some((app, y, w)) && !app && w.len() == 0 && reason_in(c0.v_out_log(), v.log, x.g, y)
        && closed_told(c, v.log, x.g, y))
    &&& rest_new(v.kp, kp2, c, dgram_gen(v, d), v.log, x.g)
    &&& c.v_phase_spec() is Open ==> open_acc(v, d, kp2, t, c, x)
}

/// Recovery and the path table went on from the connection's by the packets of the passes so far, on `path` (`ld_resp::dgram_moved`).
spec fn acc_moved(v: SpecQuicServer, path: PathId, t: u64, c: SpecConn, x: Tally) -> bool {
    let c0 = v.h3s.conn;
    c.v_phase_spec() is Open ==> quic::api_spec::ld_resp::dgram_moved(c0.ld, c.ld, c0.paths.paths, c.paths.paths, c0.hs.hs_path, path, x.ps, x.took, t,
        ack_tp_in(v.log))
}

/// Before the first pass.
#[verifier::spinoff_prover]
proof fn lemma_acc_start(v: SpecQuicServer, d: Seq<u8>, kp2: Option<SpecKeyPhase>, t: u64)
    requires
        rx_ready(v),
        tp_logged(v.h3s.conn, v.log),
    ensures
        acc(v, d, kp2, t, v.h3s.conn, (Tally { g: v.log, offs: Seq::empty(), ps: Seq::empty(), took: Seq::empty() })),
{
    let c0 = v.h3s.conn;
    assert(link_ok(v) && c0.v_phase_spec() is Open) by {
        reveal(rx_ready);
    }
    lemma_gens_refl(v.log, top_gen(kp2));
    lemma_gots_refl(v.log, d);
    lemma_gots_rx(v.log, v.log, d);
    lemma_rx_run_refl(c0);
    lemma_got_frames_none(v.log, v.log.len() as int);
    quic::api_spec::ld_frames::lemma_idle_refl(c0.ld);
    lemma_ran_none(c0.ld, c0.ld, v.log, c0.v_now_spec());
    quic::api_spec::ld_frames::lemma_frames_nil(c0.ld, c0.ld, Seq::empty(), t, ack_tp_in(v.log));
    reveal(conn_cut);
    quic::api_spec::ld_marks::lemma_unrenewed_none(c0.ld, c0.ld.steps.len() as int);
    assert(got_places(v.log) + marked_off(Seq::<nat>::empty(), Seq::<bool>::empty()) =~= got_places(v.log));
    reveal(acc);
}

proof fn lemma_seq_assoc<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    ensures
        a + (b + c) == (a + b) + c,
{
    assert(a + (b + c) =~= (a + b) + c);
}

/// No number is taken twice across the passes before and this one.
proof fn lemma_pass_distinct(x: Tally, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        x.took.len() == x.ps.len(),
        took.len() == ps.len(),
        forall|i: int, j: int| 0 <= i < j < x.took.len() && #[trigger] x.took[i] && #[trigger] x.took[j] ==> !(x.ps[i].kind == x.ps[j].kind
            && x.ps[i].pn == x.ps[j].pn),
        forall|i: int, j: int| 0 <= i < j < took.len() && #[trigger] took[i] && #[trigger] took[j] ==> !(ps[i].kind == ps[j].kind && ps[i].pn == ps[j].pn),
        forall|k: PacketKind, pn: u64| #[trigger] took_pn(x.ps, x.took, k, pn) ==> was_got(x.g, k, pn),
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> !was_got(x.g, ps[i].kind, ps[i].pn),
    ensures
        forall|i: int, j: int| 0 <= i < j < (x.took + took).len() && #[trigger] (x.took + took)[i] && #[trigger] (x.took + took)[j] ==> !((x.ps + ps)[i].kind
            == (x.ps + ps)[j].kind && (x.ps + ps)[i].pn == (x.ps + ps)[j].pn),
{
    let (yt, yp) = (x.took + took, x.ps + ps);
    assert forall|i: int, j: int| 0 <= i < j < yt.len() && #[trigger] yt[i] && #[trigger] yt[j] implies !(yp[i].kind == yp[j].kind && yp[i].pn == yp[j].pn) by {
        let n = x.took.len() as int;
        if j < n {
            assert(yt[i] == x.took[i] && yp[i] == x.ps[i] && yt[j] == x.took[j] && yp[j] == x.ps[j]);
        } else if i >= n {
            assert(yt[i] == took[i - n] && yp[i] == ps[i - n] && yt[j] == took[j - n] && yp[j] == ps[j - n]);
        } else {
            assert(yt[i] == x.took[i] && yp[i] == x.ps[i] && yt[j] == took[j - n] && yp[j] == ps[j - n]);
            assert(took_pn(x.ps, x.took, x.ps[i].kind, x.ps[i].pn));
        }
    }
}

/// What a pass processed is taken for the first time, by the accepting walk's test.
#[verifier::spinoff_prover]
proof fn lemma_pass_takes(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, kp2: Option<SpecKeyPhase>, a: SpecConn, b: SpecConn, x: Tally,
    poffs: Seq<nat>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        rx_ready(v),
        link_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        v.log.len() > 0,
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        opened_by(d, ks, v.kp, largest3(v.h3s.conn), kp2, ps),
        opens_each(d, ks, v.kp, largest3(v.h3s.conn), ps, poffs),
        a.v_phase_spec() is Open,
        taken_same(a, x.g),
        a.v_live(PacketKind::Initial) ==> v.h3s.conn.v_live(PacketKind::Initial),
        a.v_live(PacketKind::Handshake) ==> v.h3s.conn.v_live(PacketKind::Handshake),
        a.live.complete == v.h3s.conn.live.complete,
        log_ext(v.log, x.g),
        took.len() == ps.len(),
        poffs.len() == ps.len(),
        b.v_dgram_in(a, ps, took, e),
    ensures
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> takes(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, poffs[i], dgram_gen(v, d), ps[i])
            && !was_got(v.log, ps[i].kind, ps[i].pn) && !was_got(x.g, ps[i].kind, ps[i].pn),
{
    lemma_unfold_v_dgram_in(b, a, ps, took, e);
    assert forall|i: int| 0 <= i < took.len() && #[trigger] took[i] implies takes(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, poffs[i], dgram_gen(v, d), ps[i])
        && !was_got(v.log, ps[i].kind, ps[i].pn) && !was_got(x.g, ps[i].kind, ps[i].pn) by {
        assert(opened_to(d, ks, v.kp, largest3(v.h3s.conn), kp2, ps[i])) by {
            reveal(opened_by);
        }
        assert(opened_at(d, poffs[i], ks, v.kp, largest3(v.h3s.conn), ps[i])) by {
            reveal(opens_each);
        }
        lemma_pass_take(v, ks, d, kp2, a, x.g, poffs[i], ps[i]);
    }
}

/// An open connection's log has no packet its records have not.
proof fn lemma_log_without(c: SpecConn, log: Seq<TlsCall>, k: PacketKind, pn: u64)
    requires
        taken_same(c, log),
        c.v_phase_spec() is Open,
        !c.v_recv(k).received_pns().contains(pn),
    ensures
        !was_got(log, k, pn),
{
    reveal(taken_same);
}

/// And its records have none its log has not.
proof fn lemma_recv_without(c: SpecConn, log: Seq<TlsCall>, k: PacketKind, pn: u64)
    requires
        taken_same(c, log),
        !was_got(log, k, pn),
    ensures
        !c.v_recv(k).received_pns().contains(pn),
{
    reveal(taken_same);
}

/// `lemma_pass_takes` for one packet (by itself: the walk's quantifiers are out of scope).
#[verifier::spinoff_prover]
proof fn lemma_pass_take(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, kp2: Option<SpecKeyPhase>, a: SpecConn, g: Seq<TlsCall>, off: nat,
    p: SpecPlain)
    requires
        rx_ready(v),
        link_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        keys_from(v, ks),
        opened_to(d, ks, v.kp, largest3(v.h3s.conn), kp2, p),
        opened_at(d, off, ks, v.kp, largest3(v.h3s.conn), p),
        a.v_phase_spec() is Open,
        taken_same(a, g),
        a.v_live(p.kind),
        !a.v_recv(p.kind).received_pns().contains(p.pn),
        a.v_live(PacketKind::Initial) ==> v.h3s.conn.v_live(PacketKind::Initial),
        a.v_live(PacketKind::Handshake) ==> v.h3s.conn.v_live(PacketKind::Handshake),
        a.live.complete == v.h3s.conn.live.complete,
        log_ext(v.log, g),
    ensures
        takes(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, off, dgram_gen(v, d), p),
        !was_got(v.log, p.kind, p.pn),
        !was_got(g, p.kind, p.pn),
{
    let c0 = v.h3s.conn;
    lemma_log_without(a, g, p.kind, p.pn);
    if was_got(v.log, p.kind, p.pn) {
        lemma_got_ext(v.log, g, p.kind, p.pn);
    }
    assert(taken_same(c0, v.log));
    lemma_recv_without(c0, v.log, p.kind, p.pn);
    lemma_live_kept(c0, a, p.kind);
    lemma_takes(v, ks, d, off, p, kp2);
}

/// The packets a pass processed, entered behind those of the passes before.
#[verifier::spinoff_prover]
proof fn lemma_pass_run(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, kp2: Option<SpecKeyPhase>, t: u64, a: SpecConn, b: SpecConn,
    x: Tally, poffs: Seq<nat>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>) -> (y: Tally)
    requires
        rx_ready(v),
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        opened_by(d, ks, v.kp, largest3(v.h3s.conn), kp2, ps),
        open_acc(v, d, kp2, t, a, x),
        taken_same(a, x.g),
        a.v_phase_spec() is Open,
        took.len() == ps.len(),
        poffs.len() == ps.len(),
        opens_each(d, ks, v.kp, largest3(v.h3s.conn), ps, poffs),
        b.v_dgram_in(a, ps, took, e),
    ensures
        y.ps == x.ps + ps,
        y.took == x.took + took,
        y.offs == x.offs + poffs,
        y.offs.len() == y.ps.len(),
        got_places(y.g) == got_places(x.g) + marked_off(poffs, took),
        y.took.len() == y.ps.len(),
        y.g == got_run(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, y.offs, dgram_gen(v, d), y.ps, y.took),
        forall|i: int| 0 <= i < y.took.len() && #[trigger] y.took[i] ==> takes(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, y.offs[i], dgram_gen(v, d), y.ps[i])
            && !was_got(v.log, y.ps[i].kind, y.ps[i].pn),
        forall|i: int, j: int| 0 <= i < j < y.took.len() && #[trigger] y.took[i] && #[trigger] y.took[j] ==> !(y.ps[i].kind == y.ps[j].kind
            && y.ps[i].pn == y.ps[j].pn),
        acts_ok(v.tls.cfg, v.tls.tp, y.g),
        gots_of(v.log, y.g, d),
        forall|k: PacketKind, pn: u64| #[trigger] was_got(y.g, k, pn) <==> was_got(x.g, k, pn) || took_pn(ps, took, k, pn),
        forall|k: PacketKind| #[trigger] got_crypto(y.g, k) == got_crypto(x.g, k) + taken_crypto(ps, took, k),
        got_pkts(y.g) == got_pkts(got_run(top_gen(kp2), v.tls.cfg, v.tls.tp, x.g, d, poffs, dgram_gen(v, d), ps, took)),
        got_frames(y.g, v.log.len() as int) == got_frames(x.g, v.log.len() as int) + taken_frames(ps, took),
        v.log.len() <= x.g.len(),
        log_ext(x.g, y.g),
        gens_by(v.log, y.g, top_gen(kp2)),
        run_pkts(d, dgram_gen(v, d), ps, took, x.g, y.g),
        app_alone(ks) ==> only_app(x.g, y.g),
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> exists|j: int| x.g.len() <= j < y.g.len() && (#[trigger] y.g[j] matches TlsCall::Got {
            p,
            ..
        } && p == ps[i]),
        took.len() > 0 && took[0] ==> y.g.len() > x.g.len() && (y.g[x.g.len() as int] matches TlsCall::Got { p, .. } && p == ps[0]),
        ps.len() == 0 ==> y.g == x.g,
{
    hide(got_entry);
    let (c0, top, gn) = (v.h3s.conn, top_gen(kp2), dgram_gen(v, d));
    let (cfg, tp) = (v.tls.cfg, v.tls.tp);
    assert(link_ok(v) && c0.v_phase_spec() is Open) by {
        reveal(rx_ready);
    }
    assert(v.log.len() > 0) by {
        reveal(acts_ok);
    }
    lemma_unfold_v_dgram_in(b, a, ps, took, e);
    lemma_took_run(top, cfg, tp, v.log, d, x.offs, gn, x.ps, x.took);
    assert(log_ext(v.log, x.g)) by {
        reveal(gots_of);
    }
    lemma_pass_takes(v, ks, d, kp2, a, b, x, poffs, ps, e, took);
    let y = Tally { g: got_run(top, cfg, tp, v.log, d, x.offs + poffs, gn, x.ps + ps, x.took + took), offs: x.offs + poffs, ps: x.ps + ps,
        took: x.took + took };
    assert forall|i: int| 0 <= i < y.took.len() && #[trigger] y.took[i] implies takes(top, cfg, tp, v.log, d, y.offs[i], gn, y.ps[i]) && !was_got(v.log,
        y.ps[i].kind, y.ps[i].pn) by {
        if i < x.took.len() {
            assert(y.took[i] == x.took[i] && y.ps[i] == x.ps[i] && y.offs[i] == x.offs[i]);
        } else {
            assert(y.took[i] == took[i - x.took.len()] && y.ps[i] == ps[i - x.took.len()] && y.offs[i] == poffs[i - x.took.len()]);
        }
    }
    lemma_pass_distinct(x, ps, took);
    lemma_took_run(top, cfg, tp, v.log, d, y.offs, gn, y.ps, y.took);
    lemma_places_cat(x.offs, poffs, x.took, took);
    assert(got_places(y.g) =~= got_places(x.g) + marked_off(poffs, took));
    lemma_took_pn_cat(x.ps, x.took, ps, took);
    lemma_marks_cat(x.ps, x.took, ps, took);
    lemma_run_gens(top, cfg, tp, v.log, d, y.offs, gn, y.ps, y.took);
    lemma_run_frames(top, cfg, tp, v.log, d, y.offs, gn, y.ps, y.took);
    lemma_run_frames(top, cfg, tp, v.log, d, x.offs, gn, x.ps, x.took);
    assert forall|k: PacketKind| #[trigger] got_crypto(y.g, k) == got_crypto(x.g, k) + taken_crypto(ps, took, k) by {
        assert(got_crypto(y.g, k) == got_crypto(v.log, k) + taken_crypto(y.ps, y.took, k));
        assert(got_crypto(x.g, k) == got_crypto(v.log, k) + taken_crypto(x.ps, x.took, k));
        lemma_seq_assoc(got_crypto(v.log, k), taken_crypto(x.ps, x.took, k), taken_crypto(ps, took, k));
    }
    lemma_pass_entries(v, ks, d, kp2, x, poffs, ps, e, took);
    y
}

proof fn lemma_got_ext(a: Seq<TlsCall>, b: Seq<TlsCall>, k: PacketKind, pn: u64)
    requires
        was_got(a, k, pn),
        log_ext(a, b),
    ensures
        was_got(b, k, pn),
{
    reveal(was_got);
    reveal(log_ext);
    let i = choose|i: int| 0 <= i < a.len() && got_is(#[trigger] a[i], k, pn);
    assert(b[i] == a[i]);
    assert(got_is(b[i], k, pn));
}

proof fn lemma_live_kept(c0: SpecConn, a: SpecConn, k: PacketKind)
    requires
        a.v_live(k),
        a.v_live(PacketKind::Initial) ==> c0.v_live(PacketKind::Initial),
        a.v_live(PacketKind::Handshake) ==> c0.v_live(PacketKind::Handshake),
        a.live.complete == c0.live.complete,
    ensures
        c0.v_live(k),
{
    lemma_unfold_v_live(c0, k);
    lemma_unfold_v_live(a, k);
}

/// The entries a pass adds.
#[verifier::spinoff_prover]
proof fn lemma_pass_entries(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, kp2: Option<SpecKeyPhase>, x: Tally, poffs: Seq<nat>, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        x.took.len() == x.ps.len(),
        x.offs.len() == x.ps.len(),
        poffs.len() == ps.len(),
        x.g == got_run(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, x.offs, dgram_gen(v, d), x.ps, x.took),
        took.len() == ps.len(),
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> takes(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, poffs[i], dgram_gen(v, d), ps[i]),
    ensures
        ({
            let y = got_run(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, x.offs + poffs, dgram_gen(v, d), x.ps + ps, x.took + took);
            &&& got_pkts(y) == got_pkts(got_run(top_gen(kp2), v.tls.cfg, v.tls.tp, x.g, d, poffs, dgram_gen(v, d), ps, took))
            &&& log_ext(x.g, y)
            &&& v.log.len() <= x.g.len()
            &&& run_pkts(d, dgram_gen(v, d), ps, took, x.g, y)
            &&& app_alone(ks) ==> only_app(x.g, y)
            &&& forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> exists|j: int| x.g.len() <= j < y.len() && (#[trigger] y[j]
                matches TlsCall::Got { p, .. } && p == ps[i])
            &&& took.len() > 0 && took[0] ==> y.len() > x.g.len() && (y[x.g.len() as int] matches TlsCall::Got { p, .. } && p == ps[0])
            &&& ps.len() == 0 ==> y == x.g
        }),
{
    hide(got_entry);
    let (top, gn, cfg, tp) = (top_gen(kp2), dgram_gen(v, d), v.tls.cfg, v.tls.tp);
    let y = got_run(top, cfg, tp, v.log, d, x.offs + poffs, gn, x.ps + ps, x.took + took);
    let z = got_run(top, cfg, tp, x.g, d, poffs, gn, ps, took);
    lemma_run_cat(top, cfg, tp, v.log, d, x.offs, poffs, gn, x.ps, x.took, ps, took);
    lemma_run_len(top, cfg, tp, v.log, d, x.offs, gn, x.ps, x.took);
    assert(log_ext(x.g, y)) by {
        reveal(log_ext);
        assert(y.take(x.g.len() as int) =~= x.g);
    }
    assert(run_pkts(d, gn, ps, took, x.g, y)) by {
        reveal(run_pkts);
    }
    if app_alone(ks) {
        assert(only_app(x.g, y)) by {
            reveal(only_app);
            assert forall|i: int| x.g.len() <= i < y.len() implies app_only(#[trigger] y[i]) by {
                assert(y[i] is Got);
                let j = choose|j: int| 0 <= j < took.len() && #[trigger] took[j] && ps[j] == y[i]->Got_p;
                assert(opened_in(d, ks, v.kp, largest3(v.h3s.conn), ps[j])) by {
                    reveal(walk_ok);
                }
            }
        }
    }
    assert forall|i: int| 0 <= i < took.len() && #[trigger] took[i] implies exists|j: int| x.g.len() <= j < y.len() && (#[trigger] y[j]
        matches TlsCall::Got { p, .. } && p == ps[i]) by {
        lemma_run_has(top, cfg, tp, x.g, d, poffs, gn, ps, took, i);
        let j = choose|j: int| x.g.len() <= j < z.len() && (#[trigger] z[j] matches TlsCall::Got { p, .. } && p == ps[i]);
        assert(y[j] is Got);
    }
    if took.len() > 0 && took[0] {
        lemma_run_first(top, cfg, tp, x.g, d, poffs, gn, ps, took);
        assert(y[x.g.len() as int] is Got);
    }
    if ps.len() == 0 {
        assert(x.ps + ps =~= x.ps);
        assert(x.took + took =~= x.took);
        assert(x.offs + poffs =~= x.offs);
    }
}

/// The connection is still the log's.
#[verifier::spinoff_prover]
proof fn lemma_pass_taken(v: SpecQuicServer, d: Seq<u8>, kp2: Option<SpecKeyPhase>, a: SpecConn, b: SpecConn, x: Seq<TlsCall>, y: Seq<TlsCall>,
    path: PathId, len: usize, now: u64, offs: Seq<nat>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        taken_same(a, x),
        a.v_phase_spec() is Open,
        b.v_dgram_in(a, ps, took, e),
        b.v_phase_spec() is Open ==> b.v_dgram_took(a, path, ps, took),
        b.v_live(PacketKind::Handshake) ==> a.v_live(PacketKind::Handshake),
        quic::conn::conn_marked(a, b, path, len, ps, e, took),
        b.rx_log == a.rx_log + quic::rfc_conn::marked_pkts(path, quic::rfc_conn::rx_time(a, now), a.out_log.len(), ps, took),
        odcid_of(y) == odcid_of(x),
        run_pkts(d, dgram_gen(v, d), ps, took, x, y),
        log_ext(x, y),
        forall|k: PacketKind, pn: u64| #[trigger] was_got(y, k, pn) <==> was_got(x, k, pn) || took_pn(ps, took, k, pn),
        forall|k: PacketKind| #[trigger] got_crypto(y, k) == got_crypto(x, k) + taken_crypto(ps, took, k),
        got_pkts(y) == got_pkts(got_run(top_gen(kp2), v.tls.cfg, v.tls.tp, x, d, offs, dgram_gen(v, d), ps, took)),
    ensures
        taken_same(b, y),
        rx_pkts(b) == got_pkts(y),
{
    let (top, gn, cfg, tp) = (top_gen(kp2), dgram_gen(v, d), v.tls.cfg, v.tls.tp);
    assert(rx_pkts(b) == got_pkts(y)) by {
        reveal(taken_same);
        lemma_run_pkts(top, cfg, tp, x, d, offs, gn, ps, took, path, quic::rfc_conn::rx_time(a, now), a.out_log.len(), a.rx_log);
    }
    assert(none_refused(x) ==> none_refused(y)) by {
        reveal(none_refused);
        reveal(run_pkts);
        reveal(log_ext);
        if none_refused(x) {
            assert forall|i: int| 0 <= i < y.len() implies !(#[trigger] y[i] is Bad) by {
                if i < x.len() {
                    assert(y[i] == x[i]);
                }
            }
        }
    }
    if b.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty() {
        lemma_step_hs(top, a, b, cfg, tp, x, d, offs, gn, ps, took, e);
    }
    lemma_step_early(top, a, x, b, cfg, tp, d, offs, gn, path, len, ps, took, e);
    lemma_taken_step(a, b, x, y, path, ps, took, e);
}

/// Loss recovery took the ACK frames of the packets entered, this pass's too.
#[verifier::spinoff_prover]
proof fn lemma_pass_ld(v: SpecQuicServer, d: Seq<u8>, kp2: Option<SpecKeyPhase>, t: u64, a: SpecConn, b: SpecConn, x: Tally, y: Tally, path: PathId,
    len: usize, now: u64, rand: Seq<u8>, first: bool, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        v.h3s.conn.v_phase_spec() is Open,
        open_acc(v, d, kp2, t, a, x),
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
        took.len() == ps.len(),
        y.ps == x.ps + ps,
        y.took == x.took + took,
        y.offs.len() == y.ps.len(),
        y.g == got_run(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, y.offs, dgram_gen(v, d), y.ps, y.took),
        log_ext(x.g, y.g),
        v.log.len() <= x.g.len(),
        run_pkts(d, dgram_gen(v, d), ps, took, x.g, y.g),
        b.v_now_spec() == t,
        b.v_peer_ack_tp_spec() == ack_tp_in(v.log),
        (b.rs is Some) == (a.rs is Some),
        kinds_upto(a.ld, b.ld, ps, took, t, ack_tp_in(v.log)),
        b.v_phase_spec() is Open ==> b.v_dgram_took(a, path, ps, took),
    ensures
        conn_ran(v.h3s.conn.ld, b, v.log, y.g),
        conn_cut(v.h3s.conn, b, v.log, y.g),
        b.v_phase_spec() is Open ==> ld_frames(v.h3s.conn.ld, b.ld, taken_kinds(y.ps, y.took), t, ack_tp_in(v.log)),
        b.v_phase_spec() is Open && b.rs is Some && got_new(v.log, y.g) ==> renewed(b.ld, v.h3s.conn.ld.steps.len() as int),
        b.v_phase_spec() is Open && b.rs is Some && !got_new(v.log, y.g) ==> !renewed(b.ld, v.h3s.conn.ld.steps.len() as int),
{
    let (c0, top, gn, cfg, tp) = (v.h3s.conn, top_gen(kp2), dgram_gen(v, d), v.tls.cfg, v.tls.tp);
    let atp = ack_tp_in(v.log);
    lemma_kinds_cat(c0.ld, a.ld, b.ld, x.ps, x.took, ps, took, t, atp);
    lemma_cut_gots(top, cfg, tp, v.log, d, y.offs, gn, y.ps, y.took, c0.ld, b.ld, t);
    assert(conn_cut(c0, b, v.log, y.g)) by {
        reveal(conn_cut);
    }
    if b.v_phase_spec() is Open {
        lemma_unfold_v_dgram_took(b, a, path, ps, took);
        lemma_unfold_v_now_spec(b);
        quic::api_spec::ld_frames::lemma_frames_cat(c0.ld, a.ld, b.ld, taken_kinds(x.ps, x.took), taken_kinds(ps, took), t, atp);
        lemma_marks_cat(x.ps, x.took, ps, took);
        lemma_ran_gots(top, cfg, tp, v.log, d, y.offs, gn, y.ps, y.took, c0.ld, b.ld, t);
        if b.rs is Some && !got_new(v.log, y.g) {
            let l = c0.ld.steps.len() as int;
            assert(!got_new(v.log, x.g)) by {
                reveal(got_new);
                reveal(log_ext);
                if got_new(v.log, x.g) {
                    let i = choose|i: int| v.log.len() <= i < x.g.len() && (#[trigger] x.g[i]) is Got;
                    assert(y.g[i] == x.g[i]);
                }
            }
            assert forall|z: int| 0 <= z < took.len() implies !#[trigger] took[z] by {
                if took[z] {
                    let i = x.took.len() + z;
                    assert(y.took[i] && y.ps[i] == ps[z]);
                    lemma_run_has(top, cfg, tp, v.log, d, y.offs, gn, y.ps, y.took, i);
                    reveal(got_new);
                }
            }
            lemma_pass_moved(a, b, path, len, ps, e, now, rand, first);
            quic::api_spec::ld_marks::lemma_unrenewed_pass(a, b, path, len, ps, e, now, rand, first, took);
            quic::api_spec::ld_after::lemma_frames_grew(a.ld, b.ld, taken_kinds(ps, took), t, atp);
            quic::api_spec::ld_marks::lemma_unrenewed_cat(a.ld, b.ld, l);
        }
        if b.rs is Some && got_new(v.log, y.g) {
            quic::api_spec::ld_after::lemma_frames_grew(c0.ld, a.ld, taken_kinds(x.ps, x.took), t, atp);
            quic::api_spec::ld_after::lemma_frames_grew(a.ld, b.ld, taken_kinds(ps, took), t, atp);
            assert(c0.ld.steps.len() <= a.ld.steps.len()) by {
                reveal(LdRun::grew);
            }
            let l = c0.ld.steps.len() as int;
            if got_new(v.log, x.g) {
                lemma_renewed_on(a.ld, b.ld, l, l);
            } else {
                assert(y.g.len() > x.g.len() && y.g[x.g.len() as int] is Got) by {
                    reveal(got_new);
                    reveal(log_ext);
                    reveal(run_pkts);
                    let i = choose|i: int| v.log.len() <= i < y.g.len() && (#[trigger] y.g[i]) is Got;
                    if i < x.g.len() {
                        assert(y.g[i] == x.g[i]);
                    }
                }
                assert(exists|z: int| 0 <= z < took.len() && #[trigger] took[z]) by {
                    reveal(run_pkts);
                    assert(y.g[x.g.len() as int] is Got);
                }
                let z = choose|z: int| 0 <= z < took.len() && #[trigger] took[z];
                lemma_pass_renewed(a, b, path, len, ps, e, now, rand, first, took, z);
                quic::api_spec::ld_run::lemma_grew_refl(b.ld);
                lemma_renewed_on(b.ld, b.ld, a.ld.steps.len() as int, l);
            }
        }
    }
}

/// The entries of the passes before came to the connection as it is now.
#[verifier::spinoff_prover]
proof fn lemma_rest_later(o: Option<SpecKeyPhase>, n: Option<SpecKeyPhase>, a: SpecConn, b: SpecConn, gn: nat, l: Seq<TlsCall>, g: Seq<TlsCall>)
    requires
        rest_new(o, n, a, gn, l, g),
        b.hs == a.hs,
        forall|x: Seq<u8>| #[trigger] a.cids.issued_g.contains(x) ==> b.cids.issued_g.contains(x),
    ensures
        rest_new(o, n, b, gn, l, g),
{
    lemma_unfold_v_odcid_spec(a);
    lemma_unfold_v_odcid_spec(b);
    assert forall|i: int| l.len() <= i < g.len() implies rest_entry(o, n, b, gn, #[trigger] g[i]) by {
        assert(rest_entry(o, n, a, gn, g[i]));
    }
}

/// The connection closed by no frame of a packet processed: the packet in error, entered.
#[verifier::spinoff_prover]
proof fn lemma_pass_refused(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, kp2: Option<SpecKeyPhase>, a: SpecConn, b: SpecConn,
    x: Seq<TlsCall>, y: Seq<TlsCall>, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>, code: u64)
    -> (g: Seq<TlsCall>)
    requires
        rx_ready(v),
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        a.v_phase_spec() is Open,
        a.v_live(PacketKind::Initial) ==> v.h3s.conn.v_live(PacketKind::Initial),
        a.v_live(PacketKind::Handshake) ==> v.h3s.conn.v_live(PacketKind::Handshake),
        a.live.complete == v.h3s.conn.live.complete,
        a.v_out_log() == v.h3s.conn.v_out_log(),
        a.hs == v.h3s.conn.hs,
        taken_same(a, x),
        b.hs == a.hs,
        b.v_phase_spec() is Closing,
        b.v_close_spec() matches Some((app, c, _)) && !app && c == code,
        e matches Some((c, h)) && c == code && b.v_refused_new(a, ps, took, h),
        took.len() == ps.len(),
        quic::conn::conn_marked(a, b, path, len, ps, e, took),
        e matches Some((_, h)) && quic::conn::first_fits(a, len, h),
        judged_clean(b),
        none_refused(y),
        quic::rfc_conn::none_closes(b.rx_log),
        acts_ok(v.tls.cfg, v.tls.tp, y),
        gots_of(v.log, y, d),
        e matches Some((c, h)) && refused_in(d, ks, v.kp, largest3(v.h3s.conn), c, h) && v.h3s.conn.v_live(h.kind)
            && !v.h3s.conn.v_recv(h.kind).received_pns().contains(h.pn) && !was_got(y, h.kind, h.pn),
        v.log.len() <= x.len(),
        log_ext(x, y),
        taken_same(b, y),
        rx_pkts(b) == got_pkts(y),
        gens_by(v.log, y, top_gen(kp2)),
        conn_cut(v.h3s.conn, b, v.log, y),
        app_alone(ks) && only_app(v.log, x) ==> only_app(v.log, y),
        rx_ext(v.log, y, d),
        odcid_of(y) == odcid_of(v.log),
        enters(b, d, dgram_gen(v, d), ps, e, x, y),
        len == d.len() || len == 0,
    ensures
        acts_ok(v.tls.cfg, v.tls.tp, g),
        odcid_of(g) == odcid_of(v.log),
        rx_ext(v.log, g, d),
        gens_by(v.log, g, top_gen(kp2)),
        taken_same(b, g),
        conn_cut(v.h3s.conn, b, v.log, g),
        log_ext(y, g),
        g.len() == y.len() + 1,
        g[y.len() as int] matches TlsCall::Bad { p, code: c, .. } && e == Some((c, p)),
        got_frames(g, v.log.len() as int) == got_frames(y, v.log.len() as int),
        got_places(g) == got_places(y),
        enters(b, d, dgram_gen(v, d), ps, e, x, g),
        app_alone(ks) && only_app(v.log, x) ==> only_app(v.log, g),
        reason_in(v.h3s.conn.v_out_log(), v.log, g, code),
        closed_told(b, v.log, g, code),
{
    hide(quic::api_spec::opened::refused_at);
    let (c0, top, gn) = (v.h3s.conn, top_gen(kp2), dgram_gen(v, d));
    let h = e->Some_0.1;
    assert(v.log.len() > 0) by {
        reveal(acts_ok);
        reveal(rx_ready);
    }
    assert(y.len() >= x.len()) by {
        reveal(log_ext);
    }
    lemma_unfold_v_refused_new(b, a, ps, took, h);
    let g = lemma_rx_refused(v, ks, d, h, b, y, code);
    assert(g[y.len() as int] == g.last());
    assert(g.drop_last() =~= y);
    assert(got_places(g) == got_places(y)) by {
        assert(g =~= y.push(g.last()));
        lemma_got_push(y, g.last());
    }
    assert(got_frames(y, v.log.len() as int) + Seq::<quic::frame::SpecFrame>::empty() =~= got_frames(y, v.log.len() as int));
    lemma_gens_bad(v.log, y, g.last(), top);
    lemma_conn_cut_bad(c0, b, v.log, y, g);
    lemma_ext_push(y, g.last());
    lemma_enters_bad(a, b, path, len, d, gn, ps, e, took, x, y, g);
    reveal(closed_told);
    g
}

/// The end of a pass: the packet refused, entered, if that is why the connection closed.
#[verifier::spinoff_prover]
proof fn lemma_pass_end(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, kp2: Option<SpecKeyPhase>, a: SpecConn, b: SpecConn,
    x: Seq<TlsCall>, y: Seq<TlsCall>, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>) -> (g: Seq<TlsCall>)
    requires
        rx_ready(v),
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        a.v_phase_spec() is Open,
        a.v_live(PacketKind::Initial) ==> v.h3s.conn.v_live(PacketKind::Initial),
        a.v_live(PacketKind::Handshake) ==> v.h3s.conn.v_live(PacketKind::Handshake),
        a.live.complete == v.h3s.conn.live.complete,
        a.v_out_log() == v.h3s.conn.v_out_log(),
        a.hs == v.h3s.conn.hs,
        taken_same(a, x),
        b.hs == a.hs,
        b.v_dgram_in(a, ps, took, e),
        took.len() == ps.len(),
        b.v_phase_spec() is Closing ==> (b.v_close_spec() matches Some((_, _, w)) && w.len() == 0),
        quic::conn::conn_marked(a, b, path, len, ps, e, took),
        a.v_phase_spec() is Open && b.v_phase_spec() is Closing && ps.len() > 0 ==> quic::rfc_conn::closed_why_of(a, b, len, ps, e, took),
        a.v_phase_spec() is Open && b.v_phase_spec() is Closing && ps.len() == 0 ==> quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(b), b.rx_log,
            b.out_log) && quic::rfc_conn::none_closes(b.rx_log),
        acts_ok(v.tls.cfg, v.tls.tp, y),
        gots_of(v.log, y, d),
        forall|k: PacketKind, pn: u64| #[trigger] was_got(y, k, pn) <==> was_got(x, k, pn) || took_pn(ps, took, k, pn),
        v.log.len() <= x.len(),
        rx_ext(v.log, x, d),
        log_ext(x, y),
        taken_same(b, y),
        rx_pkts(b) == got_pkts(y),
        gens_by(v.log, y, top_gen(kp2)),
        conn_cut(v.h3s.conn, b, v.log, y),
        run_pkts(d, dgram_gen(v, d), ps, took, x, y),
        app_alone(ks) && only_app(v.log, x) ==> only_app(v.log, y),
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> exists|j: int| x.len() <= j < y.len() && (#[trigger] y[j] matches TlsCall::Got {
            p,
            ..
        } && p == ps[i]),
        ps.len() == 0 ==> y == x,
        len == d.len() || len == 0,
    ensures
        acts_ok(v.tls.cfg, v.tls.tp, g),
        odcid_of(g) == odcid_of(v.log),
        rx_ext(v.log, g, d),
        gens_by(v.log, g, top_gen(kp2)),
        taken_same(b, g),
        conn_cut(v.h3s.conn, b, v.log, g),
        log_ext(y, g),
        got_places(g) == got_places(y),
        b.v_phase_spec() is Open ==> g == y,
        got_frames(g, v.log.len() as int) == got_frames(y, v.log.len() as int) || !(b.v_phase_spec() is Open),
        enters(b, d, dgram_gen(v, d), ps, e, x, g),
        app_alone(ks) && only_app(v.log, x) ==> only_app(v.log, g),
        b.v_phase_spec() is Closing ==> (b.v_close_spec() matches Some((app, c, w)) && !app && w.len() == 0 && reason_in(v.h3s.conn.v_out_log(), v.log, g, c)
            && closed_told(b, v.log, g, c)),
        ps.len() == 0 && b.v_phase_spec() is Closing ==> g.len() > x.len() && (g[x.len() as int] matches TlsCall::Bad { p, code, .. } && e == Some(
            (code, p))),
{
    hide(quic::api_spec::opened::refused_at);
    let (c0, top, gn) = (v.h3s.conn, top_gen(kp2), dgram_gen(v, d));
    lemma_gots_rx(v.log, y, d);
    assert(odcid_of(y) == odcid_of(v.log)) by {
        reveal(gots_of);
        reveal(log_ext);
        assert(v.log.len() > 0) by {
            reveal(acts_ok);
            reveal(rx_ready);
        }
        assert(y[0] == v.log[0]);
    }
    assert(y.len() >= x.len()) by {
        reveal(log_ext);
    }
    lemma_ext_refl(y);
    lemma_enters_gots(a, b, path, len, d, gn, ps, e, took, x, y);
    if b.v_phase_spec() is Closing {
        lemma_unfold_v_dgram_in(b, a, ps, took, e);
        let code = b.v_close_spec()->Some_0.1;
        lemma_unfold_v_closed_for(b, a, ps, took, e, code);
        reveal(closed_told);
        if lemma_by_frame(a, b, path, len, ps, e, took, code) {
            let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && packet_refused(a.v_out_log(), ps[i], code);
            let j = choose|j: int| x.len() <= j < y.len() && (#[trigger] y[j] matches TlsCall::Got { p, .. } && p == ps[i]);
            assert(closes_for(c0.v_out_log(), y[j], code));
            y
        } else {
            lemma_pass_unmet(v, ks, d, a, b, x, y, ps, e, took);
            assert(none_refused(y)) by {
                reveal(taken_same);
                reveal(run_pkts);
                reveal(log_ext);
                reveal(none_refused);
                assert forall|i: int| 0 <= i < y.len() implies !(#[trigger] y[i] is Bad) by {
                    if i < x.len() {
                        assert(y[i] == x[i]);
                    }
                }
            }
            lemma_pass_refused(v, ks, d, kp2, a, b, x, y, path, len, ps, e, took, code)
        }
    } else {
        y
    }
}

/// The packet refused was taken by no pass, and is of a space the datagram found.
#[verifier::spinoff_prover]
proof fn lemma_pass_unmet(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, a: SpecConn, b: SpecConn, x: Seq<TlsCall>, y: Seq<TlsCall>,
    ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        rx_ready(v),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        a.v_phase_spec() is Open,
        a.v_live(PacketKind::Initial) ==> v.h3s.conn.v_live(PacketKind::Initial),
        a.v_live(PacketKind::Handshake) ==> v.h3s.conn.v_live(PacketKind::Handshake),
        a.live.complete == v.h3s.conn.live.complete,
        taken_same(a, x),
        forall|k: PacketKind, pn: u64| #[trigger] was_got(y, k, pn) <==> was_got(x, k, pn) || took_pn(ps, took, k, pn),
        v.log.len() <= x.len(),
        rx_ext(v.log, x, d) || log_ext(v.log, x),
        e is Some && b.v_refused_new(a, ps, took, e->Some_0.1),
    ensures
        refused_in(d, ks, v.kp, largest3(v.h3s.conn), e->Some_0.0, e->Some_0.1),
        v.h3s.conn.v_live(e->Some_0.1.kind),
        !v.h3s.conn.v_recv(e->Some_0.1.kind).received_pns().contains(e->Some_0.1.pn),
        !was_got(y, e->Some_0.1.kind, e->Some_0.1.pn),
{
    let c0 = v.h3s.conn;
    let h = e->Some_0.1;
    lemma_unfold_v_refused_new(b, a, ps, took, h);
    assert(refused_in(d, ks, v.kp, largest3(c0), e->Some_0.0, h)) by {
        reveal(walk_ok);
    }
    lemma_live_kept(c0, a, h.kind);
    assert(!was_got(x, h.kind, h.pn)) by {
        reveal(taken_same);
    }
    assert(!was_got(y, h.kind, h.pn)) by {
        if took_pn(ps, took, h.kind, h.pn) {
            let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind == h.kind && ps[i].pn == h.pn;
            assert(took[i]);
        }
    }
    assert(!c0.v_recv(h.kind).received_pns().contains(h.pn)) by {
        assert(taken_same(c0, v.log) && c0.v_phase_spec() is Open) by {
            reveal(rx_ready);
        }
        assert(!was_got(v.log, h.kind, h.pn)) by {
            if was_got(v.log, h.kind, h.pn) {
                reveal(rx_ext);
                lemma_got_ext(v.log, x, h.kind, h.pn);
            }
        }
        reveal(taken_same);
    }
}

/// One pass, the first or a further one, from `a` to `b`.
#[verifier::spinoff_prover]
proof fn lemma_acc_pass(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, kp2: Option<SpecKeyPhase>, t: u64, a: SpecConn, b: SpecConn,
    x: Tally, path: PathId, len: usize, now: u64, rand: Seq<u8>, first: bool, poffs: Seq<nat>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>) -> (y: Tally)
    requires
        rx_ready(v),
        keys_from(v, ks),
        tp_logged(v.h3s.conn, v.log),
        acc(v, d, kp2, t, a, x),
        acc_moved(v, path, t, a, x) || a == v.h3s.conn && x.ps.len() == 0 && x.took.len() == 0,
        a.v_phase_spec() is Open,
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
        t == quic::api_spec::ld_run::clamped(now, v.h3s.conn.v_now_spec()),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        opened_by(d, ks, v.kp, largest3(v.h3s.conn), kp2, ps),
        walk_rests(v.kp, kp2, dgram_gen(v, d), ps, e),
        len == d.len() || len == 0,
        poffs.len() == ps.len(),
        opens_each(d, ks, v.kp, largest3(v.h3s.conn), ps, poffs),
    ensures
        acc(v, d, kp2, t, b, y),
        acc_moved(v, path, t, b, y),
        b.v_now_spec() == t,
        y.offs == x.offs + poffs,
        y.took == x.took + marks_of(a, b, path, len, now, ps, e),
        log_ext(x.g, y.g),
        enters_first(a, path, len, ps, e, x.g, y.g),
        enters(b, d, dgram_gen(v, d), ps, e, x.g, y.g),
        app_alone(ks) && only_app(v.log, x.g) ==> only_app(v.log, y.g),
{
    hide(conn_step_pass);
    let (c0, gn) = (v.h3s.conn, dgram_gen(v, d));
    assert(c0.v_phase_spec() is Open) by {
        reveal(rx_ready);
    }
    reveal(acc);
    let took = lemma_pass_facts(a, b, path, len, ps, e, now, rand, first);
    assert(b.v_now_spec() == t);
    let z = lemma_pass_run(v, ks, d, kp2, t, a, b, x, poffs, ps, e, took);
    assert(odcid_of(z.g) == odcid_of(x.g)) by {
        reveal(gots_of);
        reveal(log_ext);
        assert(v.log.len() > 0) by {
            reveal(rx_ready);
            reveal(acts_ok);
        }
        assert(z.g.take(v.log.len() as int)[0] == z.g[0]);
    }
    lemma_pass_taken(v, d, kp2, a, b, x.g, z.g, path, len, now, poffs, ps, e, took);
    lemma_pass_ld(v, d, kp2, t, a, b, x, z, path, len, now, rand, first, ps, e, took);
    lemma_rx_run_pass(a, b, path, len, ps, e, now, rand, first, took);
    lemma_rx_run_trans(c0, a, b, got_frames(x.g, v.log.len() as int), taken_frames(ps, took));
    if app_alone(ks) && only_app(v.log, x.g) {
        lemma_app_cat(v.log, x.g, z.g);
    }
    let g = lemma_pass_end(v, ks, d, kp2, a, b, x.g, z.g, path, len, ps, e, took);
    let y = Tally { g, ..z };
    lemma_ext_trans(x.g, z.g, g);
    assert(b.v_phase_spec() is Open ==> open_acc(v, d, kp2, t, b, y));
    if b.v_phase_spec() is Open {
        lemma_unfold_v_dgram_took(b, a, path, ps, took);
        lemma_unfold_v_now_spec(b);
        assert(y.ps == x.ps + ps && y.took == x.took + took);
        if a == c0 && x.ps.len() == 0 && x.took.len() == 0 {
            assert(x.ps + ps =~= ps && x.took + took =~= took);
        } else {
            quic::api_spec::ld_resp::lemma_dgram_cat(c0.ld, a.ld, b.ld, c0.paths.paths, a.paths.paths, b.paths.paths, c0.hs.hs_path, path, x.ps, x.took, ps,
                took, t, ack_tp_in(v.log));
        }
    }
    assert(acts_ok(v.tls.cfg, v.tls.tp, g));
    lemma_places_cat(x.offs, poffs, x.took, took);
    assert(got_places(g) =~= got_places(v.log) + marked_off(y.offs, y.took));
    assert(odcid_of(g) == odcid_of(v.log));
    assert(rx_ext(v.log, g, d));
    assert(gens_by(v.log, g, top_gen(kp2)));
    assert(taken_same(b, g));
    assert(b.v_phase_spec() is Open ==> g == z.g);
    assert(got_frames(z.g, v.log.len() as int) == got_frames(x.g, v.log.len() as int) + taken_frames(ps, took));
    assert(conn_rx_run(c0, b, got_frames(x.g, v.log.len() as int) + taken_frames(ps, took)));
    assert(conn_rx_run(c0, b, got_frames(g, v.log.len() as int))) by {
        reveal(conn_rx_run);
    }
    assert(b.hs == c0.hs);
    assert(b.v_out_log() == c0.v_out_log());
    assert(conn_ran(c0.ld, b, v.log, g));
    assert(conn_cut(c0, b, v.log, g));
    assert(b.v_phase_spec() is Closing ==> (b.v_close_spec() matches Some((app, yy, _)) && !app && reason_in(c0.v_out_log(), v.log, g, yy)
        && closed_told(b, v.log, g, yy)));
    lemma_rest_later(v.kp, kp2, a, b, gn, v.log, x.g);
    lemma_rests(v.kp, kp2, b, d, gn, ps, e, x.g, g);
    assert(rest_new(v.kp, kp2, b, gn, v.log, g)) by {
        reveal(log_ext);
        assert forall|i: int| v.log.len() <= i < g.len() implies rest_entry(v.kp, kp2, b, gn, #[trigger] g[i]) by {
            if i < x.g.len() {
                assert(g[i] == x.g[i]);
            }
        }
    }
    assert(enters_first(a, path, len, ps, e, x.g, g)) by {
        reveal(enters_first);
        if ps.len() > 0 && a.v_has_path(path) && a.v_gate_spec(path, len, ps[0]) {
            quic::conn::lemma_first_marked(a, b, path, len, ps, e, took);
            reveal(log_ext);
            assert(g[x.g.len() as int] == z.g[x.g.len() as int]);
        }
        if ps.len() == 0 && a.v_has_path(path) && (e matches Some((_, h)) && a.v_gate_spec(path, len, h)) {
            assert(b.v_phase_spec() is Closing) by {
                reveal(conn_step_pass);
            }
        }
    }
    y
}

proof fn lemma_app_cat(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>)
    requires
        only_app(a, b),
        only_app(b, c),
        a.len() <= b.len(),
        log_ext(b, c),
    ensures
        only_app(a, c),
{
    reveal(only_app);
    reveal(log_ext);
    assert forall|i: int| a.len() <= i < c.len() implies app_only(#[trigger] c[i]) by {
        if i < b.len() {
            assert(c[i] == b[i]);
        }
    }
}

/// After the last pass: the datagram's log.
#[verifier::spinoff_prover]
proof fn lemma_acc_logs(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, kp2: Option<SpecKeyPhase>, t: u64, c: SpecConn, x: Tally, path: PathId)
    requires
        rx_ready(v),
        keys_from(v, ks),
        walked(d, ks, v.kp, largest3(v.h3s.conn), kp2),
        acc(v, d, kp2, t, c, x),
        acc_moved(v, path, t, c, x),
        c.v_now_spec() == t,
    ensures
        logs(v, kp2, c, x.g, d),
        conn_moved(v.h3s.conn, c, v.log, x.g, path),
        rest_logged(v.kp, kp2, c, v.log, x.g),
{
    assert(v.h3s.conn.v_phase_spec() is Open) by {
        reveal(rx_ready);
    }
    reveal(acc);
    lemma_led(v, ks, d, kp2);
    lemma_led_ext(v, kp2, x.g, d);
    lemma_unfold_v_client_scid_spec(c);
    lemma_unfold_v_client_scid_spec(v.h3s.conn);
    reveal(logs);
    reveal(rest_logged);
    if c.v_phase_spec() is Open {
        let c0 = v.h3s.conn;
        lemma_moved_gots(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, x.offs, dgram_gen(v, d), x.ps, x.took, c0.ld, c.ld, c0.paths.paths, c.paths.paths, t,
            c0.hs.hs_path, path);
    }
}

/// Which packet the connection's close names: a frame of one taken, unless the error did with no frame processed
/// ending the connection before it.
proof fn lemma_by_frame(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>, code: u64) -> (frame: bool)
    requires
        took.len() == ps.len(),
        c0.v_phase_spec() is Open,
        c1.v_phase_spec() is Closing,
        c1.v_close_spec() matches Some((_, c, _)) && c == code,
        c1.v_closed_for(c0, ps, took, e, code),
        quic::conn::conn_marked(c0, c1, path, len, ps, e, took),
        ps.len() > 0 ==> quic::rfc_conn::closed_why_of(c0, c1, len, ps, e, took),
        ps.len() == 0 ==> quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(c1), c1.rx_log, c1.out_log) && quic::rfc_conn::none_closes(c1.rx_log),
    ensures
        frame ==> quic::rfc_conn::frame_ended(c1) && exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && packet_refused(c0.v_out_log(), ps[i], code),
        !frame ==> e is Some && c1.v_refused_new(c0, ps, took, e->Some_0.1) && e->Some_0.0 == code && quic::conn::first_fits(c0, len, e->Some_0.1)
            && judged_clean(c1) && quic::rfc_conn::none_closes(c1.rx_log),
{
    lemma_unfold_v_closed_for(c1, c0, ps, took, e, code);
    if ps.len() > 0 && !(quic::conn::ended_by(c1, quic::conn::error_code_v(e)) && c1.v_refused_new(c0, ps, took, (e->0).1)
        && quic::conn::first_fits(c0, len, (e->0).1) && quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(c1), c1.rx_log, c1.out_log)) {
        assert(quic::rfc_conn::frame_ended(c1) && quic::conn::closed_by_taken(c0, c1, ps, took));
        true
    } else {
        assert(e is Some && c1.v_refused_new(c0, ps, took, e->Some_0.1) && e->Some_0.0 == code);
        assert(quic::conn::first_fits(c0, len, e->Some_0.1)) by {
            reveal(quic::conn::conn_marked);
        }
        assert(judged_clean(c1)) by {
            reveal(judged_clean);
        }
        false
    }
}

/// The log over one datagram given to `on_datagram` alone: the packets it processed, then, if that is why it closed, the one refused.
#[verifier::spinoff_prover]
proof fn lemma_rx_log(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    c1: SpecConn, path: PathId, len: usize, now: u64, rand: Seq<u8>, kp2: Option<SpecKeyPhase>, offs: Seq<nat>) -> (b: Seq<TlsCall>)
    requires
        rx_ready(v),
        keys_from(v, ks),
        walk_ok(d, ks, v.kp, largest3(v.h3s.conn), ps, e),
        opened_by(d, ks, v.kp, largest3(v.h3s.conn), kp2, ps),
        walked(d, ks, v.kp, largest3(v.h3s.conn), kp2),
        walk_rests(v.kp, kp2, dgram_gen(v, d), ps, e),
        conn_step_on_datagram(v.h3s.conn, c1, path, len, ps, e, now, rand),
        tp_logged(v.h3s.conn, v.log),
        len == d.len() || len == 0,
        offs.len() == ps.len(),
        opens_each(d, ks, v.kp, largest3(v.h3s.conn), ps, offs),
    ensures
        logs(v, kp2, c1, b, d),
        conn_moved(v.h3s.conn, c1, v.log, b, path),
        rest_logged(v.kp, kp2, c1, v.log, b),
        app_alone(ks) ==> only_app(v.log, b),
        enters(c1, d, dgram_gen(v, d), ps, e, v.log, b),
{
    hide(conn_step_pass);
    let c0 = v.h3s.conn;
    assert(c0.v_phase_spec() is Open) by {
        reveal(rx_ready);
    }
    let t = quic::api_spec::ld_run::clamped(now, c0.v_now_spec());
    lemma_acc_start(v, d, kp2, t);
    lemma_app_refl(v.log);
    let y = lemma_acc_pass(v, ks, d, kp2, t, c0, c1, Tally { g: v.log, offs: Seq::empty(), ps: Seq::empty(), took: Seq::empty() }, path, len, now, rand, true, offs, ps, e);
    lemma_acc_logs(v, ks, d, kp2, t, c1, y, path);
    y.g
}

// ---- The passes behind the first.

/// A step of one packet at `off`, taken or not (quic's `lemma_step_rx`): a 1-RTT packet handed over is recorded.
#[verifier::spinoff_prover]
proof fn lemma_one_noted(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let u = rfc_unprotect_kp(d.skip(off as int), keys, Some(k), f, largest, nn, now, pto);
            &&& u.0 matches Ok((Some(p), n)) ==> p.kind is OneRtt ==> (u.1 matches Some(k2) && k2.rx.contains((p.pn, short_gen(k, d, largest[2]))))
        }),
{
    hide(rfc_open);
    hide(kp_bit);
    hide(kp_pn);
    hide(key_sel);
    hide(packet_at);
    let b = d.skip(off as int);
    let u = rfc_unprotect_kp(b, keys, Some(k), f, largest, nn, now, pto);
    lemma_header_bounds(b);
    if let Ok((Some(p), n)) = u.0 {
        if p.kind is OneRtt {
            assert(short_at(d, off));
            lemma_short_once(d, off, choose|x: nat| short_at(d, x));
            let r = u.1->Some_0.rx;
            assert(r[r.len() - 1] == (p.pn, short_gen(k, d, largest[2])));
        }
    }
}

/// What one packet does to the key phase (`qs_walk`'s step of the walk, from any offset).
#[verifier::spinoff_prover]
proof fn lemma_one_turned(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
            &&& walked(d, keys, kp, largest, u.1)
            &&& u.0 matches Ok((Some(p), _)) ==> opened_under(d, off, keys, kp, largest, u.1, p)
        }),
{
    hide(rfc_open);
    hide(kp_bit);
    hide(kp_pn);
    hide(nth_off);
    reveal(walked);
    let b = d.skip(off as int);
    let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
    lemma_header_bounds(b);
    if let (Some(x), Some(y)) = (kp, u.1) {
        if !kp_same(x, y) {
            assert(kp_turned(x, y));
            assert(turns(d, off, keys, x, largest));
        }
        assert(noted(d, keys, x, largest, y.rx)) by {
            if y.rx != x.rx {
                assert(x.rx.push(y.rx.last()) =~= y.rx);
                assert(notes_at(d, off, keys, x, largest, y.rx));
            }
        }
    }
    assert(walked(d, keys, kp, largest, u.1));
    if let Ok((Some(p), n)) = u.0 {
        assert(opened_at(d, off, keys, kp, largest, p));
        assert(opened_under(d, off, keys, kp, largest, u.1, p));
    }
}

/// What a further pass is handed is what the walk says of a packet.
#[verifier::spinoff_prover]
proof fn lemma_pkt_walk(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, w: PassCx, off: nat, f: nat)
    requires
        rx_ready(v),
        keys_from(v, ks),
        w.keys == ks,
        w.largest == largest3(v.h3s.conn),
        packet_at(w.d, off),
        w.d.len() <= MAX_UDP_PAYLOAD,
        ks.len() == 3,
        w.largest.len() == 3,
    ensures
        ({
            let r = open_next_kp(w, off, v.kp, f);
            &&& walked(w.d, ks, v.kp, w.largest, r.2)
            &&& opened_by(w.d, ks, v.kp, w.largest, r.2, r.0)
            &&& walk_ok(w.d, ks, v.kp, w.largest, r.0, r.1)
            &&& walk_rests(v.kp, r.2, dgram_gen(v, w.d), r.0, r.1)
        }),
{
    hide(rfc_unprotect_kp);
    hide(short_gen);
    hide(rx_below);
    hide(packet_at);
    let (d, lg) = (w.d, w.largest);
    let r = open_next_kp(w, off, v.kp, f);
    let u = rfc_unprotect_kp(d.skip(off as int), ks, v.kp, f, lg, w.nn, w.now, w.pto);
    lemma_next_opened(w, off, v.kp, f);
    lemma_one_turned(d, off, ks, v.kp, f, lg, w.nn, w.now, w.pto);
    assert(r.2 == u.1);
    assert(r.0.len() > 0 ==> r.0.len() == 1 && (u.0 matches Ok((Some(p), _)) && p == r.0[0]));
    assert(opened_by(d, ks, v.kp, lg, r.2, r.0)) by {
        reveal(opened_by);
        assert forall|i: int| 0 <= i < r.0.len() implies opened_to(d, ks, v.kp, lg, r.2, #[trigger] r.0[i]) by {
            assert(i == 0);
            assert(opened_under(d, off, ks, v.kp, lg, r.2, r.0[0]));
        }
    }
    assert(v.kp is Some <==> v.keys[2] is Some) by {
        reveal(rx_ready);
    }
    reveal(walk_rests);
    if let Some(k) = v.kp {
        assert(kp_inv(k)) by {
            reveal(rx_ready);
        }
        lemma_walk_rises(d, ks, k, lg, r.0, r.1);
        if let Some((c, h)) = r.1 {
            if c == quic::codes::KEY_UPDATE_ERROR {
                assert(refused_in(d, ks, Some(k), lg, c, h)) by {
                    reveal(walk_ok);
                }
                lemma_walk_early(d, ks, k, lg, h);
            }
        }
        lemma_one_noted(d, off, ks, k, f, lg, w.nn, w.now, w.pto);
    } else {
        lemma_walk_no_app(d, ks, lg, r.0, r.1);
        lemma_walk_wf(d, ks, None, lg, r.0, r.1);
    }
}

/// Without a 1-RTT packet among them, the walk's facts say nothing of where the key phase went.
proof fn lemma_walk_on(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, o: Option<SpecKeyPhase>, lg: Seq<Option<u64>>, n: Option<SpecKeyPhase>,
    n2: Option<SpecKeyPhase>, gn: nat, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
    requires
        !has_short(ps),
        opened_by(d, ks, o, lg, n, ps),
        walk_rests(o, n, gn, ps, e),
    ensures
        opened_by(d, ks, o, lg, n2, ps),
        walk_rests(o, n2, gn, ps, e),
{
    assert forall|i: int| 0 <= i < ps.len() implies !((#[trigger] ps[i]).kind is OneRtt) by {}
    assert(opened_by(d, ks, o, lg, n2, ps)) by {
        reveal(opened_by);
        assert forall|i: int| 0 <= i < ps.len() implies opened_to(d, ks, o, lg, n2, #[trigger] ps[i]) by {
            assert(opened_to(d, ks, o, lg, n, ps[i]));
            let off = choose|off: nat| opened_under(d, off, ks, o, lg, n, ps[i]);
            assert(opened_under(d, off, ks, o, lg, n2, ps[i]));
        }
    }
    reveal(walk_rests);
}

/// One pass's places, and then those of the passes behind it.
proof fn lemma_pass_places(off: nat, here: Seq<nat>, rest: Seq<bool>, xo: Seq<nat>, xt: Seq<bool>, n: nat, tk: Seq<bool>, yo: Seq<nat>, yt: Seq<bool>,
    zo: Seq<nat>, zt: Seq<bool>, offs: Seq<nat>, marks: Seq<bool>)
    requires
        xo.len() == xt.len(),
        n <= 1,
        tk.len() == n,
        rest.len() <= here.len(),
        yo == xo + if n > 0 { seq![off] } else { Seq::<nat>::empty() },
        yt == xt + tk,
        marked_off(zo, zt) == marked_off(yo, yt) + marked_off(here, rest),
        offs == seq![off] + here,
        marks == seq![n > 0 && tk[0]] + rest,
    ensures
        marked_off(zo, zt) == marked_off(xo, xt) + marked_off(offs, marks),
        marks.len() <= offs.len(),
{
    let mk = n > 0 && tk[0];
    let poffs = if n > 0 { seq![off] } else { Seq::<nat>::empty() };
    lemma_places_cat(seq![off], here, seq![mk], rest);
    lemma_places_cat(xo, poffs, xt, tk);
    assert(marked_off(seq![off], seq![mk]) == marked_off(poffs, tk)) by {
        assert(seq![mk].drop_last() =~= Seq::<bool>::empty());
        reveal_with_fuel(marked_off, 2);
        if n > 0 {
            assert(tk =~= seq![mk]);
        } else {
            assert(tk =~= Seq::<bool>::empty());
        }
    }
    assert(marked_off(zo, zt) =~= marked_off(xo, xt) + marked_off(seq![off] + here, seq![mk] + rest));
}

proof fn lemma_acc_places(v: SpecQuicServer, d: Seq<u8>, kp2: Option<SpecKeyPhase>, t: u64, c: SpecConn, x: Tally)
    requires
        acc(v, d, kp2, t, c, x),
    ensures
        got_places(x.g) == got_places(v.log) + marked_off(x.offs, x.took),
{
    reveal(acc);
}

/// The places `lemma_walk_log`'s entries name are the listed ones that `pipe_marks` marks.
#[verifier::spinoff_prover]
proof fn lemma_walk_named(v: SpecQuicServer, d: Seq<u8>, kp2: Option<SpecKeyPhase>, t: u64, w: PassCx, rx: quic::protect::SpecRx, m: SpecConn,
    c: SpecConn, kp1: Option<SpecKeyPhase>, f: nat, f1: nat, foffs: Seq<nat>, stop: nat, y: Tally)
    requires
        acc(v, d, kp2, t, c, y),
        d == w.d,
        foffs.len() == rx.packets.len(),
        ({
            let tk = marks_of(v.h3s.conn, m, w.path, w.d.len() as usize, w.now, rx.packets, rx.error);
            let fm = flat_marks(w, m, rx.end, kp1, f, c, kp2, f1);
            &&& tk.len() == rx.packets.len()
            &&& fm.len() <= offs_from(w, rx.end, kp1, f).len()
            &&& marked_off(y.offs, y.took) == marked_off(foffs, tk) + marked_off(offs_from(w, rx.end, kp1, f), fm)
        }),
    ensures
        got_places(y.g) == got_places(v.log) + marked_off((if rx.error is Some { foffs.push(stop) } else { foffs }) + (if rx.end < w.d.len() {
            offs_from(w, rx.end, kp1, f)
        } else {
            Seq::empty()
        }), pipe_marks(w, v.h3s.conn, m, c, rx, kp1, f, kp2, f1)),
{
    hide(marks_of);
    hide(flat_marks);
    hide(marked_off);
    hide(offs_from);
    let (c0, e) = (v.h3s.conn, rx.error);
    let tk = marks_of(c0, m, w.path, w.d.len() as usize, w.now, rx.packets, e);
    let fm = flat_marks(w, m, rx.end, kp1, f, c, kp2, f1);
    let beyond = offs_from(w, rx.end, kp1, f);
    lemma_beyond_end(w, m, c, rx.end, kp1, f, kp2, f1);
    assert(pipe_marks(w, c0, m, c, rx, kp1, f, kp2, f1) == tk + (if e is Some { seq![false] } else { Seq::empty() }) + fm) by {
        reveal(pipe_marks);
    }
    lemma_walk_places(foffs, stop, tk, e is Some, beyond, fm, y.offs, y.took);
    lemma_acc_places(v, d, kp2, t, c, y);
}

/// No passes, no places and no marks, behind a datagram's end.
proof fn lemma_beyond_end(w: PassCx, m: SpecConn, c: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, kp2: Option<SpecKeyPhase>, f1: nat)
    ensures
        off >= w.d.len() ==> offs_from(w, off, kp, f).len() == 0 && flat_marks(w, m, off, kp, f, c, kp2, f1).len() == 0,
{
    reveal_with_fuel(offs_from, 2);
    reveal_with_fuel(flat_marks, 2);
}

/// The first pass's places, a header's in error, and those of the passes behind: what the log's entries name.
proof fn lemma_walk_places(foffs: Seq<nat>, stop: nat, tk: Seq<bool>, err: bool, beyond: Seq<nat>, fm: Seq<bool>, yo: Seq<nat>, yt: Seq<bool>)
    requires
        foffs.len() == tk.len(),
        fm.len() <= beyond.len(),
        marked_off(yo, yt) == marked_off(foffs, tk) + marked_off(beyond, fm),
    ensures
        marked_off(yo, yt) == marked_off((if err { foffs.push(stop) } else { foffs }) + beyond, tk + (if err { seq![false] } else { Seq::empty() }) + fm),
{
    let head = if err { foffs.push(stop) } else { foffs };
    let mk = tk + (if err { seq![false] } else { Seq::empty() });
    assert(marked_off(head, mk) == marked_off(foffs, tk)) by {
        if err {
            lemma_places_cat(foffs, seq![stop], tk, seq![false]);
            assert(foffs + seq![stop] =~= foffs.push(stop));
            assert(seq![false].drop_last() =~= Seq::<bool>::empty());
            reveal_with_fuel(marked_off, 2);
            assert(marked_off(foffs, tk) + Seq::<nat>::empty() =~= marked_off(foffs, tk));
        } else {
            assert(mk =~= tk);
        }
    }
    lemma_places_cat(head, beyond, mk, fm);
}

proof fn lemma_acc_len(v: SpecQuicServer, d: Seq<u8>, kp2: Option<SpecKeyPhase>, t: u64, c: SpecConn, x: Tally)
    requires
        acc(v, d, kp2, t, c, x),
    ensures
        x.offs.len() == x.took.len(),
{
    reveal(acc);
}

/// The passes from `off` on, to the last: the log goes on by theirs.
#[verifier::spinoff_prover]
proof fn lemma_acc_passes(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, w: PassCx, kp2: Option<SpecKeyPhase>, t: u64, m: SpecConn, off: nat,
    kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, f1: nat, x: Tally) -> (y: Tally)
    requires
        rx_ready(v),
        keys_from(v, ks),
        tp_logged(v.h3s.conn, v.log),
        w.keys == ks,
        w.largest == largest3(v.h3s.conn),
        ks.len() == 3,
        w.largest.len() == 3,
        t == quic::api_spec::ld_run::clamped(w.now, v.h3s.conn.v_now_spec()),
        acc(v, w.d, kp2, t, m, x),
        acc_moved(v, w.path, t, m, x),
        m.v_now_spec() == t,
        passes(w, m, off, kp, f, n, kp2, f1),
        walked(w.d, ks, v.kp, w.largest, kp),
        off < w.d.len() ==> packet_at(w.d, off) && w.d.len() <= MAX_UDP_PAYLOAD && kp == v.kp,
    ensures
        acc(v, w.d, kp2, t, n, y),
        acc_moved(v, w.path, t, n, y),
        n.v_now_spec() == t,
        log_ext(x.g, y.g),
        flat_marks(w, m, off, kp, f, n, kp2, f1).len() <= offs_from(w, off, kp, f).len(),
        marked_off(y.offs, y.took) == marked_off(x.offs, x.took) + marked_off(offs_from(w, off, kp, f), flat_marks(w, m, off, kp, f, n, kp2, f1)),
        walked(w.d, ks, v.kp, w.largest, kp2),
    decreases w.d.len() - off,
{
    hide(opens_each);
    let d = w.d;
    if !pass_due(w, m, off, kp, f) {
        lemma_ext_refl(x.g);
        assert(marked_off(offs_from(w, off, kp, f), Seq::<bool>::empty()) =~= Seq::<nat>::empty()) by {
            reveal(marked_off);
        }
        assert(marked_off(x.offs, x.took) + Seq::<nat>::empty() =~= marked_off(x.offs, x.took));
        x
    } else {
        lemma_open_next(w, off, kp, f);
        lemma_pkt_walk(v, ks, w, off, f);
        let r = open_next_kp(w, off, kp, f);
        if has_short(r.0) {
            assert forall|b: SpecConn| #[trigger] passes(w, b, r.4, r.2, r.3, n, kp2, f1) implies kp2 == r.2 by {
                lemma_passes_ended(w, b, r.4, r.2, r.3, n, kp2, f1);
            }
        }
        if r.0.len() == 0 && r.1 is None {
            lemma_acc_passes(v, ks, w, kp2, t, m, r.4, r.2, r.3, n, f1, x)
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp2, f1);
            if has_short(r.0) {
                assert(kp2 == r.2);
            } else {
                lemma_walk_on(d, ks, v.kp, w.largest, r.2, kp2, dgram_gen(v, d), r.0, r.1);
            }
            assert(b == next_state(w, m, off, kp, f, n, kp2, f1));
            let poffs = if r.0.len() > 0 { seq![off] } else { Seq::<nat>::empty() };
            assert(opens_each(d, ks, v.kp, w.largest, r.0, poffs)) by {
                lemma_next_opened(w, off, kp, f);
                reveal(opens_each);
            }
            let y = lemma_acc_pass(v, ks, d, kp2, t, m, b, x, w.path, d.len() as usize, w.now, w.rand, false, poffs, r.0, r.1);
            let z = lemma_acc_passes(v, ks, w, kp2, t, b, r.4, r.2, r.3, n, f1, y);
            lemma_ext_trans(x.g, y.g, z.g);
            let tk = marks_of(m, b, w.path, d.len() as usize, w.now, r.0, r.1);
            assert(tk.len() == r.0.len()) by {
                let _ = lemma_pass_facts(m, b, w.path, d.len() as usize, r.0, r.1, w.now, w.rand, false);
            }
            let rest = flat_marks(w, b, r.4, r.2, r.3, n, kp2, f1);
            assert(flat_marks(w, m, off, kp, f, n, kp2, f1) == seq![r.0.len() > 0 && tk[0]] + rest);
            assert(offs_from(w, off, kp, f) == seq![off] + offs_from(w, r.4, r.2, r.3));
            lemma_acc_len(v, w.d, kp2, t, m, x);
            lemma_pass_places(off, offs_from(w, r.4, r.2, r.3), rest, x.offs, x.took, r.0.len(), tk, y.offs, y.took, z.offs, z.took,
                offs_from(w, off, kp, f), flat_marks(w, m, off, kp, f, n, kp2, f1));
            z
        }
    }
}

/// What the walk over the datagram of `w`, under the keys `ks`, says of its packets `rx`, and of the key phase `kp1` after it.
#[verifier::opaque]
spec fn walk_said(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, w: PassCx, rx: quic::protect::SpecRx, kp1: Option<SpecKeyPhase>) -> bool {
    &&& w.keys == ks && ks.len() == 3
    &&& w.largest == largest3(v.h3s.conn) && w.largest.len() == 3
    &&& walk_ok(w.d, ks, v.kp, w.largest, rx.packets, rx.error)
    &&& opened_by(w.d, ks, v.kp, w.largest, kp1, rx.packets)
    &&& walked(w.d, ks, v.kp, w.largest, kp1)
    &&& walk_rests(v.kp, kp1, dgram_gen(v, w.d), rx.packets, rx.error)
    &&& first_ok(w.d, rx)
    &&& rx.end < w.d.len() ==> kp1 == v.kp
}

/// The first pass's ledger and those of the passes behind, for `lemma_walk_log`.
#[verifier::spinoff_prover]
proof fn lemma_walk_tally(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, w: PassCx, rx: quic::protect::SpecRx, m: SpecConn, c: SpecConn,
    kp1: Option<SpecKeyPhase>, f: nat, kp2: Option<SpecKeyPhase>, f1: nat, foffs: Seq<nat>, stop: nat) -> (y: Tally)
    requires
        rx_ready(v),
        keys_from(v, ks),
        tp_logged(v.h3s.conn, v.log),
        walk_said(v, ks, w, rx, kp1),
        w.d.len() <= usize::MAX,
        conn_step_on_datagram(v.h3s.conn, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand),
        passes(w, m, rx.end, kp1, f, c, kp2, f1),
        // where the first pass's packets lie
        foffs.len() == rx.packets.len(),
        opens_each(w.d, ks, v.kp, largest3(v.h3s.conn), rx.packets, foffs),
    ensures
        ({
            let tk = marks_of(v.h3s.conn, m, w.path, w.d.len() as usize, w.now, rx.packets, rx.error);
            let fm = flat_marks(w, m, rx.end, kp1, f, c, kp2, f1);
            &&& walked(w.d, ks, v.kp, largest3(v.h3s.conn), kp2)
            &&& acc(v, w.d, kp2, quic::api_spec::ld_run::clamped(w.now, v.h3s.conn.v_now_spec()), c, y)
            &&& acc_moved(v, w.path, quic::api_spec::ld_run::clamped(w.now, v.h3s.conn.v_now_spec()), c, y)
            &&& c.v_now_spec() == quic::api_spec::ld_run::clamped(w.now, v.h3s.conn.v_now_spec())
            &&& enters_first(v.h3s.conn, w.path, w.d.len() as usize, rx.packets, rx.error, v.log, y.g)
            &&& tk.len() == rx.packets.len()
            &&& fm.len() <= offs_from(w, rx.end, kp1, f).len()
            &&& marked_off(y.offs, y.took) == marked_off(foffs, tk) + marked_off(offs_from(w, rx.end, kp1, f), fm)
        }),
{
    reveal(walk_said);
    let (c0, d) = (v.h3s.conn, w.d);
    let (ps, e, len) = (rx.packets, rx.error, d.len() as usize);
    assert(c0.v_phase_spec() is Open) by {
        reveal(rx_ready);
    }
    if rx.end >= d.len() {
        lemma_passes_ended(w, m, rx.end, kp1, f, c, kp2, f1);
    } else {
        lemma_walk_on(d, ks, v.kp, w.largest, kp1, kp2, dgram_gen(v, d), ps, e);
    }
    let t = quic::api_spec::ld_run::clamped(w.now, c0.v_now_spec());
    lemma_acc_start(v, d, kp2, t);
    let x = lemma_acc_pass(v, ks, d, kp2, t, c0, m, Tally { g: v.log, offs: Seq::empty(), ps: Seq::empty(), took: Seq::empty() }, w.path, len, w.now, w.rand, true,
        foffs, ps, e);
    let y = lemma_acc_passes(v, ks, w, kp2, t, m, rx.end, kp1, f, c, f1, x);
    lemma_first_ext(c0, w.path, len, ps, e, v.log, x.g, y.g);
    let tk = marks_of(c0, m, w.path, len, w.now, ps, e);
    assert(tk.len() == ps.len()) by {
        let _ = lemma_pass_facts(c0, m, w.path, len, ps, e, w.now, w.rand, true);
    }
    assert(x.offs =~= foffs && x.took =~= tk);
    y
}

/// The log over a whole datagram: `on_datagram`'s pass over the walk's packets `rx`, from the open connection to `m`, then the passes
/// behind them, to `c`.
#[verifier::spinoff_prover]
proof fn lemma_walk_log(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, w: PassCx, rx: quic::protect::SpecRx, m: SpecConn, c: SpecConn,
    kp1: Option<SpecKeyPhase>, f: nat, kp2: Option<SpecKeyPhase>, f1: nat, foffs: Seq<nat>, stop: nat) -> (b: Seq<TlsCall>)
    requires
        rx_ready(v),
        keys_from(v, ks),
        tp_logged(v.h3s.conn, v.log),
        walk_said(v, ks, w, rx, kp1),
        w.d.len() <= usize::MAX,
        conn_step_on_datagram(v.h3s.conn, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand),
        passes(w, m, rx.end, kp1, f, c, kp2, f1),
        // where the first pass's packets lie
        foffs.len() == rx.packets.len(),
        opens_each(w.d, ks, v.kp, largest3(v.h3s.conn), rx.packets, foffs),
    ensures
        got_places(b) == got_places(v.log) + marked_off((if rx.error is Some { foffs.push(stop) } else { foffs }) + (if rx.end < w.d.len() {
            offs_from(w, rx.end, kp1, f)
        } else {
            Seq::empty()
        }), pipe_marks(w, v.h3s.conn, m, c, rx, kp1, f, kp2, f1)),
        logs(v, kp2, c, b, w.d),
        conn_moved(v.h3s.conn, c, v.log, b, w.path),
        rest_logged(v.kp, kp2, c, v.log, b),
        enters_first(v.h3s.conn, w.path, w.d.len() as usize, rx.packets, rx.error, v.log, b),
{
    hide(conn_step_pass);
    hide(passes);
    hide(marks_of);
    hide(flat_marks);
    hide(pipe_marks);
    hide(marked_off);
    hide(offs_from);
    reveal(walk_said);
    let y = lemma_walk_tally(v, ks, w, rx, m, c, kp1, f, kp2, f1, foffs, stop);
    let t = quic::api_spec::ld_run::clamped(w.now, v.h3s.conn.v_now_spec());
    lemma_acc_logs(v, ks, w.d, kp2, t, c, y, w.path);
    lemma_walk_named(v, w.d, kp2, t, w, rx, m, c, kp1, f, f1, foffs, stop, y);
    y.g
}

proof fn lemma_first_ext(c0: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, a: Seq<TlsCall>, b: Seq<TlsCall>,
    c: Seq<TlsCall>)
    requires
        enters_first(c0, path, len, ps, e, a, b),
        log_ext(b, c),
    ensures
        enters_first(c0, path, len, ps, e, a, c),
{
    reveal(enters_first);
    reveal(log_ext);
    if b.len() > a.len() {
        assert(c[a.len() as int] == b[a.len() as int]);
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
proof fn lemma_dgram_log(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    c1: SpecConn, path: PathId, len: usize, now: u64, rand: Seq<u8>, kp2: Option<SpecKeyPhase>, offs: Seq<nat>) -> (b: Seq<TlsCall>)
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
        walk_rests(v.kp, kp2, dgram_gen(v, d), ps, e),
        len == d.len() || len == 0,
        offs.len() == ps.len(),
        opens_each(d, ks, v.kp, largest3(v.h3s.conn), ps, offs),
    ensures
        logs(v, kp2, c1, b, d),
        conn_moved(v.h3s.conn, c1, v.log, b, path),
        rest_logged(v.kp, kp2, c1, v.log, b),
        app_alone(ks) ==> only_app(v.log, b),
        enters(c1, d, dgram_gen(v, d), ps, e, v.log, b),
{
    hide(conn_step_on_datagram);
    hide(qsg_core_ok);
    hide(kp_held);
    if v.h3s.conn.v_phase_spec() is Open {
        lemma_rx_ready(v);
        lemma_rx_log(v, ks, d, ps, e, c1, path, len, now, rand, kp2, offs)
    } else {
        lemma_dgram_shut(v, ks, d, ps, e, c1, path, len, now, rand, kp2);
        lemma_rest_none(v.kp, kp2, c1, v.log);
        reveal(logs);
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

/// A stateless reset's candidate leaves recovery and the paths.
pub proof fn lemma_moved_reset(o: SpecConn, c1: SpecConn, c2: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>, path: PathId, t: Seq<u8>, now: u64)
    requires
        conn_moved(o, c1, a, b, path),
        conn_step_on_reset_candidate(c1, c2, t, now),
        now <= c1.v_now_spec(),
    ensures
        conn_moved(o, c2, a, b, path),
{
    lemma_unfold_v_now_spec(c1);
    lemma_unfold_v_now_spec(c2);
    assert(c2.ld == c1.ld && c2.paths == c1.paths && c2.v_now_spec() == c1.v_now_spec());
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

/// The middle states of `receive`'s pipeline: `mid` after `on_datagram`'s pass, `c1` after those behind it, then the reset tail.
#[verifier::opaque]
spec fn received_by(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer,
    mid: SpecConn, c1: SpecConn) -> bool {
    let o = rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, nn, d, now);
    let w = pass_cx(v.h3s.conn, v.keys, nn, d, path, now, rand);
    &&& d.len() <= usize::MAX
    &&& conn_step_on_datagram(v.h3s.conn, mid, path, d.len() as usize, o.0.packets, o.0.error, now, rand)
    &&& passes(w, mid, o.0.end, o.1, o.2, c1, m.kp, m.failed_lh)
    &&& match o.0.reset_tail {
        Some(t) => conn_step_on_reset_candidate(c1, m.h3s.conn, t, now),
        None => m.h3s.conn == c1,
    }
    &&& pipe_mid(w, v.h3s.conn, o.0, o.1, o.2, mid, c1, m.h3s.conn, m.kp, m.failed_lh)
}

#[verifier::spinoff_prover]
proof fn lemma_receive_parts(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer)
    -> (r: (SpecConn, SpecConn))
    requires
        h3s_step_receive_kp(v.h3s, v.keys, v.kp, v.failed_lh, nn, d, path, now, rand, m.h3s, m.kp, m.failed_lh),
    ensures
        received_by(v, nn, d, path, now, rand, m, r.0, r.1),
{
    reveal(h3s_step_receive_kp);
    reveal(received_by);
    let c0 = v.h3s.conn;
    let o = rx_of_kp(c0, v.keys, v.kp, v.failed_lh, nn, d, now);
    let w = pass_cx(c0, v.keys, nn, d, path, now, rand);
    choose|mid: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, o.0, o.1, o.2, mid, c1, m.h3s.conn, m.kp, m.failed_lh)
}

pub proof fn lemma_pass_cx_at(c0: SpecConn, keys: Seq<Option<SpecKeyPair>>, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    ensures
        ({
            let w = pass_cx(c0, keys, nn, d, path, now, rand);
            &&& w.d == d && w.path == path && w.now == now && w.rand == rand && w.nn == nn && w.pto == c0.v_pto_spec()
            &&& w.keys == rx_keys(keys, quic::api_spec::pipe_step::opens_1rtt(c0))
            &&& w.largest == largest3(c0)
        }),
{
}

/// The passes leave the connection's time at the datagram's or later.
#[verifier::spinoff_prover]
proof fn lemma_passes_now(c0: SpecConn, w: PassCx, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, m: SpecConn, off: nat,
    kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, ps, e, w.now, w.rand),
        passes(w, m, off, kp, f, n, kp1, f1),
    ensures
        w.now <= n.v_now_spec(),
{
    hide(passes);
    hide(pass_at);
    hide(rfc_unprotect_kp);
    let _ = lemma_pass_facts(c0, m, w.path, w.d.len() as usize, ps, e, w.now, w.rand, true);
    let inv = |x: SpecConn| w.now <= x.v_now_spec();
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        reveal(pass_at);
        let r = open_next_kp(w, z, k, g);
        let _ = lemma_pass_facts(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// The passes of a datagram of which nothing was processed: no entry, and at most a gap.
#[verifier::spinoff_prover]
pub proof fn lemma_passes_dropped(c0: SpecConn, w: PassCx, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, m: SpecConn, off: nat,
    kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat, a: Seq<TlsCall>)
    requires
        c0.v_phase_spec() is Open,
        conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, ps, e, w.now, w.rand),
        passes(w, m, off, kp, f, n, kp1, f1),
        n.rx_log == c0.rx_log,
    ensures
        conn_moved(c0, n, a, a, w.path),
        w.now <= n.v_now_spec(),
{
    hide(passes);
    hide(pass_at);
    hide(rfc_unprotect_kp);
    lemma_passes_now(c0, w, ps, e, m, off, kp, f, n, kp1, f1);
    let t = quic::api_spec::ld_run::clamped(w.now, c0.v_now_spec());
    let inv = |x: SpecConn| c0.rx_log.len() <= x.rx_log.len() && x.hs == c0.hs && x.v_now_spec() == t && (x.rx_log.len() == c0.rx_log.len()
        && x.v_phase_spec() is Open ==> log_moved(c0.ld, x.ld, c0.paths.paths, x.paths.paths, a, a.len(), t, c0.hs.hs_path, w.path));
    lemma_moved_none(c0.ld, c0.paths.paths, a, t, c0.hs.hs_path, w.path);
    let took = lemma_pass_facts(c0, m, w.path, w.d.len() as usize, ps, e, w.now, w.rand, true);
    if m.rx_log.len() == c0.rx_log.len() {
        lemma_pass_dropped(c0, c0, m, w.path, w.d.len() as usize, ps, e, w.now, w.rand, took, a, t);
    }
    assert forall|x: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, y: SpecConn| inv(x) && #[trigger] pass_at(w, x, z, k, g, y) implies inv(y) by {
        reveal(pass_at);
        let r = open_next_kp(w, z, k, g);
        let took2 = lemma_pass_facts(x, y, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
        if y.rx_log.len() == c0.rx_log.len() {
            lemma_pass_dropped(c0, x, y, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, took2, a, t);
        }
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// ... and the stateless reset's candidate behind them.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_dropped(c0: SpecConn, w: PassCx, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, m: SpecConn, off: nat,
    kp: Option<SpecKeyPhase>, f: nat, c1: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat, tail: Option<Seq<u8>>, c2: SpecConn, a: Seq<TlsCall>)
    requires
        c0.v_phase_spec() is Open,
        conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, ps, e, w.now, w.rand),
        passes(w, m, off, kp, f, c1, kp1, f1),
        match tail {
            Some(t) => conn_step_on_reset_candidate(c1, c2, t, w.now),
            None => c2 == c1,
        },
        c2.rx_log == c0.rx_log,
    ensures
        conn_moved(c0, c2, a, a, w.path),
{
    hide(conn_step_on_datagram);
    hide(passes);
    hide(conn_moved);
    if let Some(t) = tail {
        crate::api_spec::qs_drops::lemma_tail_quiet(c1, c2, t, w.now);
    }
    lemma_passes_dropped(c0, w, ps, e, m, off, kp, f, c1, kp1, f1, a);
    if let Some(t) = tail {
        lemma_moved_reset(c0, c1, c2, a, a, w.path, t, w.now);
    }
}

/// A connection not open owes nothing of the entries.
proof fn lemma_moved_shut(o: SpecConn, c: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>, path: PathId)
    requires
        !(c.v_phase_spec() is Open),
    ensures
        conn_moved(o, c, a, b, path),
{
}

/// One pass, from `x` to `y`, that logged no packet.
proof fn lemma_pass_dropped(c0: SpecConn, x: SpecConn, y: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, took: Seq<bool>, a: Seq<TlsCall>, t: u64)
    requires
        x.v_phase_spec() is Open,
        x.hs == c0.hs,
        log_moved(c0.ld, x.ld, c0.paths.paths, x.paths.paths, a, a.len(), t, c0.hs.hs_path, path),
        y.v_now_spec() == t,
        took.len() == ps.len(),
        y.v_phase_spec() is Open ==> y.v_dgram_took(x, path, ps, took),
        y.rx_log == x.rx_log + quic::rfc_conn::marked_pkts(path, quic::rfc_conn::rx_time(x, now), x.out_log.len(), ps, took),
        y.rx_log.len() == c0.rx_log.len(),
        c0.rx_log.len() <= x.rx_log.len(),
    ensures
        y.v_phase_spec() is Open ==> log_moved(c0.ld, y.ld, c0.paths.paths, y.paths.paths, a, a.len(), t, c0.hs.hs_path, path),
{
    if y.v_phase_spec() is Open {
        quic::rfc_conn::lemma_marked_some(path, quic::rfc_conn::rx_time(x, now), x.out_log.len(), ps, took);
        assert(!took.contains(true));
        lemma_unfold_v_dgram_took(y, x, path, ps, took);
        lemma_unfold_v_now_spec(y);
        lemma_moved_dropped(x.ld, y.ld, x.paths.paths, y.paths.paths, a, c0.hs.hs_path, path, ps, took, y.v_now_spec(), y.v_peer_ack_tp_spec());
        assert(a.take(a.len() as int) =~= a);
        lemma_moved_cat(c0.ld, x.ld, y.ld, c0.paths.paths, x.paths.paths, y.paths.paths, a, a, a.len(), y.v_now_spec(), c0.hs.hs_path, path);
    }
}

/// What `receive`'s walk over the datagram says of its packets.
#[verifier::spinoff_prover]
proof fn lemma_receive_walk(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        kp_ok(v),
        qsg_core_ok(v),
        conn_inv(v.h3s.conn),
        v.keys.len() == 3,
    ensures
        ({
            let o = rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, nn, d, now);
            let w = pass_cx(v.h3s.conn, v.keys, nn, d, path, now, rand);
            &&& w.d == d && w.path == path && w.now == now && w.rand == rand
            &&& w.keys.len() == 3 && w.largest.len() == 3
            &&& w.largest == largest3(v.h3s.conn)
            &&& keys_from(v, w.keys)
            &&& w.keys[2] is Some ==> v.h3s.conn.v_phase_spec() is Open
            &&& walk_ok(d, w.keys, v.kp, w.largest, o.0.packets, o.0.error)
            &&& opened_by(d, w.keys, v.kp, w.largest, o.1, o.0.packets)
            &&& walked(d, w.keys, v.kp, w.largest, o.1)
            &&& walk_said(v, w.keys, w, o.0, o.1)
        }),
{
    hide(qsg_core_ok);
    hide(kp_ok);
    hide(conn_inv);
    let c0 = v.h3s.conn;
    let ks = rx_keys(v.keys, quic::api_spec::pipe_step::opens_1rtt(c0));
    let w = pass_cx(c0, v.keys, nn, d, path, now, rand);
    lemma_keys_from(v);
    lemma_walk_opened(d, ks, v.kp, v.failed_lh, largest3(c0), nn, now, c0.v_pto_spec());
    lemma_walked(d, ks, v.kp, v.failed_lh, largest3(c0), nn, now, c0.v_pto_spec());
    lemma_walk_rests(v, ks, nn, d, now, c0.v_pto_spec());
    lemma_first_pass(w, v.kp, v.failed_lh);
    reveal(walk_said);
}

/// `received_by`, but for the reset tail.
#[verifier::spinoff_prover]
proof fn lemma_received_passes(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer,
    mid: SpecConn, c1: SpecConn)
    requires
        received_by(v, nn, d, path, now, rand, m, mid, c1),
    ensures
        d.len() <= usize::MAX,
        ({
            let o = rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, nn, d, now);
            let w = pass_cx(v.h3s.conn, v.keys, nn, d, path, now, rand);
            &&& conn_step_on_datagram(v.h3s.conn, mid, path, d.len() as usize, o.0.packets, o.0.error, now, rand)
            &&& passes(w, mid, o.0.end, o.1, o.2, c1, m.kp, m.failed_lh)
        }),
{
    reveal(received_by);
}

/// The places that `receive`'s first pass is logged at: the walk's own; a datagram longer than there is one has none known, and any at
/// which its packets open will do.
#[verifier::spinoff_prover]
proof fn lemma_receive_places(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>) -> (r: (Seq<nat>, nat))
    requires
        kp_ok(v),
        qsg_core_ok(v),
        conn_inv(v.h3s.conn),
        v.keys.len() == 3,
    ensures
        ({
            let o = rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, nn, d, now);
            let w = pass_cx(v.h3s.conn, v.keys, nn, d, path, now, rand);
            &&& r.0.len() == o.0.packets.len()
            &&& opens_each(d, w.keys, v.kp, largest3(v.h3s.conn), o.0.packets, r.0)
            &&& d.len() <= quic::aead::MAX_UDP_PAYLOAD ==> listed_offs(w, v.kp, v.failed_lh) == (if o.0.error is Some { r.0.push(r.1) } else { r.0 })
                + (if o.0.end < d.len() { offs_from(w, o.0.end, o.1, o.2) } else { Seq::empty() })
        }),
{
    hide(qsg_core_ok);
    hide(kp_ok);
    hide(conn_inv);
    hide(listed_offs);
    hide(offs_from);
    hide(first_places);
    let o = rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, nn, d, now);
    let w = pass_cx(v.h3s.conn, v.keys, nn, d, path, now, rand);
    lemma_receive_walk(v, nn, d, path, now, rand);
    lemma_pass_cx_at(v.h3s.conn, v.keys, nn, d, path, now, rand);
    if d.len() <= quic::aead::MAX_UDP_PAYLOAD {
        lemma_first_places(w, v.kp, v.failed_lh);
        let p = first_places(w, v.kp, o.0, rx_over(o.1, o.2));
        lemma_placed_each(d, w.keys, v.kp, w.largest, o.0.packets, o.0.error, rx_over(o.1, o.2), p.0, p.1);
        lemma_listed_is(w, v.kp, v.failed_lh, o.0, o.1, o.2);
        p
    } else {
        (lemma_some_offs(d, w.keys, v.kp, w.largest, o.1, o.0.packets), 0nat)
    }
}

/// `lemma_receive_log` of an open connection, up to the reset tail.
#[verifier::spinoff_prover]
proof fn lemma_receive_open(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer,
    mid: SpecConn, c1: SpecConn) -> (b: Seq<TlsCall>)
    requires
        kp_ok(v),
        qsg_core_ok(v),
        conn_inv(v.h3s.conn),
        v.keys.len() == 3,
        d.len() <= usize::MAX,
        ({
            let o = rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, nn, d, now);
            let w = pass_cx(v.h3s.conn, v.keys, nn, d, path, now, rand);
            &&& conn_step_on_datagram(v.h3s.conn, mid, path, d.len() as usize, o.0.packets, o.0.error, now, rand)
            &&& passes(w, mid, o.0.end, o.1, o.2, c1, m.kp, m.failed_lh)
        }),
        v.h3s.conn.v_phase_spec() is Open,
        tp_logged(v.h3s.conn, v.log),
    ensures
        logs(v, m.kp, c1, b, d),
        conn_moved(v.h3s.conn, c1, v.log, b, path),
        rest_logged(v.kp, m.kp, c1, v.log, b),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD ==> ({
            let o = rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, nn, d, now);
            let w = pass_cx(v.h3s.conn, v.keys, nn, d, path, now, rand);
            got_places(b) == got_places(v.log) + marked_off(listed_offs(w, v.kp, v.failed_lh), pipe_marks(w, v.h3s.conn, mid, c1, o.0, o.1, o.2, m.kp,
                m.failed_lh))
        }),
{
    let o = rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, nn, d, now);
    let w = pass_cx(v.h3s.conn, v.keys, nn, d, path, now, rand);
    lemma_receive_walk(v, nn, d, path, now, rand);
    lemma_rx_ready(v);
    lemma_pass_cx_at(v.h3s.conn, v.keys, nn, d, path, now, rand);
    let (foffs, stop) = lemma_receive_places(v, nn, d, path, now, rand);
    lemma_walk_log(v, w.keys, w, o.0, mid, c1, o.1, o.2, m.kp, m.failed_lh, foffs, stop)
}

/// ... and of one not open.
#[verifier::spinoff_prover]
proof fn lemma_receive_shut(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer,
    mid: SpecConn, c1: SpecConn) -> (b: Seq<TlsCall>)
    requires
        kp_ok(v),
        qsg_core_ok(v),
        conn_inv(v.h3s.conn),
        v.keys.len() == 3,
        received_by(v, nn, d, path, now, rand, m, mid, c1),
        !(v.h3s.conn.v_phase_spec() is Open),
        tp_logged(v.h3s.conn, v.log),
    ensures
        logs(v, m.kp, c1, b, d),
        conn_moved(v.h3s.conn, c1, v.log, b, path),
        rest_logged(v.kp, m.kp, c1, v.log, b),
{
    hide(rx_of_kp);
    hide(pass_cx);
    hide(conn_step_on_datagram);
    hide(passes);
    hide(qsg_core_ok);
    hide(kp_ok);
    hide(conn_inv);
    hide(conn_step_on_reset_candidate);
    hide(conn_moved);
    reveal(received_by);
    let c0 = v.h3s.conn;
    let o = rx_of_kp(c0, v.keys, v.kp, v.failed_lh, nn, d, now);
    let rx = o.0;
    let w = pass_cx(c0, v.keys, nn, d, path, now, rand);
    lemma_receive_walk(v, nn, d, path, now, rand);
    let ks = w.keys;
    lemma_dgram_shut(v, ks, d, rx.packets, rx.error, mid, path, d.len() as usize, now, rand, o.1);
    assert(!(mid.v_phase_spec() is Open)) by {
        reveal(logs);
    }
    lemma_passes_ended(w, mid, rx.end, o.1, o.2, c1, m.kp, m.failed_lh);
    lemma_rest_none(v.kp, m.kp, c1, v.log);
    lemma_moved_shut(c0, c1, v.log, v.log, path);
    v.log
}

/// What the log says of the connection stays over the reset tail of the datagram.
#[verifier::spinoff_prover]
proof fn lemma_receive_tail(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer,
    mid: SpecConn, c1: SpecConn, b: Seq<TlsCall>)
    requires
        received_by(v, nn, d, path, now, rand, m, mid, c1),
        logs(v, m.kp, c1, b, d),
        conn_moved(v.h3s.conn, c1, v.log, b, path),
        rest_logged(v.kp, m.kp, c1, v.log, b),
    ensures
        logs(v, m.kp, m.h3s.conn, b, d),
        conn_moved(v.h3s.conn, m.h3s.conn, v.log, b, path),
        rest_logged(v.kp, m.kp, m.h3s.conn, v.log, b),
{
    hide(rfc_open_datagram_kp);
    hide(pass_cx);
    hide(conn_step_on_datagram);
    hide(passes);
    hide(conn_step_on_reset_candidate);
    reveal(received_by);
    let c0 = v.h3s.conn;
    let o = rx_of_kp(c0, v.keys, v.kp, v.failed_lh, nn, d, now);
    let w = pass_cx(c0, v.keys, nn, d, path, now, rand);
    lemma_pass_cx_at(c0, v.keys, nn, d, path, now, rand);
    if let Some(t) = o.0.reset_tail {
        lemma_passes_now(c0, w, o.0.packets, o.0.error, mid, o.0.end, o.1, o.2, c1, m.kp, m.failed_lh);
        lemma_logs_reset(v, m.kp, c1, m.h3s.conn, b, d, t, now);
        lemma_moved_reset(v.h3s.conn, c1, m.h3s.conn, v.log, b, path, t, now);
        lemma_rest_reset(v.kp, m.kp, c1, m.h3s.conn, v.log, b, t, now);
    }
}

/// The token drains a connection that closed for an error: what the log says of the close stays.
proof fn lemma_drain_reset(v: SpecQuicServer, kp: Option<SpecKeyPhase>, c1: SpecConn, c2: SpecConn, b: Seq<TlsCall>, d: Seq<u8>, t: Seq<u8>, now: u64)
    requires
        v.h3s.conn.v_phase_spec() is Open,
        logs(v, kp, c1, b, d),
        conn_step_on_reset_candidate(c1, c2, t, now),
        crate::resets::drained_by(v.h3s.conn, c1, None),
        c1.v_phase_spec() is Open ==> c1.v_close_spec() is None,
    ensures
        drain_told(v, c2, b),
{
    if c2.v_phase_spec() is Draining && c2.v_close_spec() is Some && !crate::resets::peer_closed(v.h3s.conn, c2) {
        assert(c2.rx_log == c1.rx_log && c2.v_close_spec() == c1.v_close_spec() && quic::lifecycle::phase_le(c1.v_phase_spec(), c2.v_phase_spec())) by {
            reveal(conn_step_on_reset_candidate);
        }
        assert(!crate::resets::peer_closed(v.h3s.conn, c1));
        assert(c1.v_phase_spec() is Closing);
        reveal(logs);
        reveal(closed_told);
        if quic::rfc_conn::frame_ended(c1) {
            quic::rfc_conn::lemma_frame_ended_kept(c1, c2);
        }
    }
}

/// An open connection's datagram left it drained of what it was told before (apart for the rlimit).
proof fn lemma_receive_unpended(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer,
    mid: SpecConn, c1: SpecConn)
    requires
        received_by(v, nn, d, path, now, rand, m, mid, c1),
    ensures
        v.h3s.conn.v_phase_spec() is Open ==> crate::resets::drained_by(v.h3s.conn, c1, None) && (c1.v_phase_spec() is Open ==> c1.v_close_spec()
            is None),
{
    hide(rfc_open_datagram_kp);
    hide(pass_cx);
    hide(conn_step_on_datagram);
    hide(passes);
    hide(conn_step_on_reset_candidate);
    reveal(received_by);
    let c0 = v.h3s.conn;
    let o = rx_of_kp(c0, v.keys, v.kp, v.failed_lh, nn, d, now);
    let w = pass_cx(c0, v.keys, nn, d, path, now, rand);
    lemma_pass_cx_at(c0, v.keys, nn, d, path, now, rand);
    if c0.v_phase_spec() is Open {
        crate::resets::lemma_passes_unpended(w, c0, mid, path, d.len() as usize, o.0, now, rand, o.0.end, o.1, o.2, c1, m.kp, m.failed_lh);
    }
}

/// A datagram with no token at its end drains an open connection only by the peer's CONNECTION_CLOSE.
proof fn lemma_drained_told(v: SpecQuicServer, c: SpecConn, b: Seq<TlsCall>)
    requires
        v.h3s.conn.v_phase_spec() is Open,
        crate::resets::drained_by(v.h3s.conn, c, None),
    ensures
        drain_told(v, c, b),
{
}

/// What the token drained of an open connection the log says too (apart from `lemma_receive_tail` for the rlimit).
proof fn lemma_receive_drain(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer,
    mid: SpecConn, c1: SpecConn, b: Seq<TlsCall>)
    requires
        received_by(v, nn, d, path, now, rand, m, mid, c1),
        logs(v, m.kp, c1, b, d),
    ensures
        drain_told(v, m.h3s.conn, b),
{
    hide(rfc_open_datagram_kp);
    hide(pass_cx);
    hide(conn_step_on_datagram);
    hide(passes);
    hide(conn_step_on_reset_candidate);
    hide(crate::resets::drained_by);
    hide(drain_told);
    hide(rx_of_kp);
    reveal(received_by);
    let c0 = v.h3s.conn;
    let o = rx_of_kp(c0, v.keys, v.kp, v.failed_lh, nn, d, now);
    let w = pass_cx(c0, v.keys, nn, d, path, now, rand);
    lemma_receive_unpended(v, nn, d, path, now, rand, m, mid, c1);
    lemma_pass_cx_at(c0, v.keys, nn, d, path, now, rand);
    if c0.v_phase_spec() is Open {
        if let Some(t) = o.0.reset_tail {
            lemma_passes_now(c0, w, o.0.packets, o.0.error, mid, o.0.end, o.1, o.2, c1, m.kp, m.failed_lh);
            lemma_drain_reset(v, m.kp, c1, m.h3s.conn, b, d, t, now);
        } else {
            lemma_drained_told(v, c1, b);
        }
    }
    if !(c0.v_phase_spec() is Open) {
        reveal(drain_told);
    }
}

/// `rx_placed` of the log whose entries are at the places the datagram lists.
#[verifier::spinoff_prover]
proof fn lemma_receive_placed(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer,
    mid: SpecConn, c1: SpecConn, b: Seq<TlsCall>)
    requires
        received_by(v, nn, d, path, now, rand, m, mid, c1),
        nn == qs_nn(v),
        v.h3s.conn.v_phase_spec() is Open && d.len() <= quic::aead::MAX_UDP_PAYLOAD ==> ({
            let o = rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, nn, d, now);
            let w = pass_cx(v.h3s.conn, v.keys, nn, d, path, now, rand);
            got_places(b) == got_places(v.log) + marked_off(listed_offs(w, v.kp, v.failed_lh), pipe_marks(w, v.h3s.conn, mid, c1, o.0, o.1, o.2, m.kp,
                m.failed_lh))
        }),
    ensures
        rx_placed(v, SpecQuicServer { log: b, ..m }, d, path, now, rand),
{
    hide(rfc_open_datagram_kp);
    hide(listed_offs);
    hide(pipe_marks);
    hide(marked_off);
    hide(pass_cx);
    hide(crate::api_spec::qs_drops::cx_of);
    hide(pipe_mid);
    hide(passes);
    hide(conn_step_on_datagram);
    if v.h3s.conn.v_phase_spec() is Open && d.len() <= quic::aead::MAX_UDP_PAYLOAD {
        let n = SpecQuicServer { log: b, ..m };
        lemma_placed_mid(v, nn, d, path, now, rand, m, mid, c1, b);
        lemma_rx_placed_by(v, n, d, path, now, rand, mid, c1, m.kp, m.failed_lh);
    } else {
        reveal(rx_placed);
    }
}

proof fn lemma_rx_placed_by(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecConn, c1: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        placed_mid(o, n, d, path, now, rand, m, c1, kp1, f1),
    ensures
        rx_placed(o, n, d, path, now, rand),
{
    reveal(rx_placed);
}

#[verifier::spinoff_prover]
proof fn lemma_placed_mid(v: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer,
    mid: SpecConn, c1: SpecConn, b: Seq<TlsCall>)
    requires
        received_by(v, nn, d, path, now, rand, m, mid, c1),
        nn == qs_nn(v),
        ({
            let o = rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, nn, d, now);
            let w = pass_cx(v.h3s.conn, v.keys, nn, d, path, now, rand);
            got_places(b) == got_places(v.log) + marked_off(listed_offs(w, v.kp, v.failed_lh), pipe_marks(w, v.h3s.conn, mid, c1, o.0, o.1, o.2, m.kp,
                m.failed_lh))
        }),
    ensures
        placed_mid(v, SpecQuicServer { log: b, ..m }, d, path, now, rand, mid, c1, m.kp, m.failed_lh),
{
    reveal(received_by);
    lemma_cx_listed(v, d, path, now, rand);
}

proof fn lemma_cx_listed(v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    ensures
        crate::api_spec::qs_met::walk_offs(v, d, now) == listed_offs(pass_cx(v.h3s.conn, v.keys, qs_nn(v), d, path, now, rand), v.kp, v.failed_lh),
{
    hide(listed_offs);
    lemma_listed_same(crate::api_spec::qs_drops::cx_of(v, d, now), pass_cx(v.h3s.conn, v.keys, qs_nn(v), d, path, now, rand), v.kp, v.failed_lh);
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
        rx_placed(v, SpecQuicServer { log: b, ..m }, d, path, now, rand),
        logs(v, m.kp, m.h3s.conn, b, d),
        drain_told(v, m.h3s.conn, b),
        conn_moved(v.h3s.conn, m.h3s.conn, v.log, b, path),
        rest_logged(v.kp, m.kp, m.h3s.conn, v.log, b),
{
    hide(qsg_core_ok);
    hide(kp_ok);
    hide(conn_inv);
    let (mid, c1) = lemma_receive_parts(v, nn, d, path, now, rand, m);
    let b = if v.h3s.conn.v_phase_spec() is Open {
        lemma_received_passes(v, nn, d, path, now, rand, m, mid, c1);
        lemma_receive_open(v, nn, d, path, now, rand, m, mid, c1)
    } else {
        lemma_receive_shut(v, nn, d, path, now, rand, m, mid, c1)
    };
    lemma_receive_drain(v, nn, d, path, now, rand, m, mid, c1, b);
    lemma_receive_tail(v, nn, d, path, now, rand, m, mid, c1, b);
    lemma_receive_placed(v, nn, d, path, now, rand, m, mid, c1, b);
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
        r.0.len() + (if r.1 is Some { 1int } else { 0int }) <= 1,
{
    reveal(h3s_step_refeed_kp);
    let c0 = v.h3s.conn;
    let rx = rx_of_kp(c0, seq![None, None, v.keys[2]], v.kp, v.failed_lh, nn, d, now).0;
    lemma_walk_opened(d, refeed_keys(v), v.kp, v.failed_lh, largest3(c0), nn, now, c0.v_pto_spec());
    lemma_walked(d, refeed_keys(v), v.kp, v.failed_lh, largest3(c0), nn, now, c0.v_pto_spec());
    if kp_ok(v) {
        lemma_refeed_rests(v, nn, d, now, m.kp);
    }
    assert(rx.packets.len() + (if rx.error is Some { 1int } else { 0int }) <= 1) by {
        lemma_app_one(d, 0, refeed_keys(v), v.kp, v.failed_lh, largest3(c0), nn, now, c0.v_pto_spec());
    }
    (rx.packets, rx.error)
}

/// Under 1-RTT keys alone a walk comes to one packet at most: a long header's are passed over, and a short header's is the rest of
/// the datagram (RFC 9000 §12.2).
#[verifier::spinoff_prover]
proof fn lemma_app_one(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        keys.len() == 3,
        keys[0] is None,
        keys[1] is None,
    ensures
        ({
            let r = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
            r.0.len() + (if r.1 is Some { 1int } else { 0int }) <= 1
        }),
    decreases d.len() - off,
{
    hide(rfc_open);
    hide(rfc_open_1rtt);
    hide(kp_rx_next);
    if off < d.len() {
        let b = d.skip(off as int);
        let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
        let s = walk_step(b, u.0);
        if off + s.1 < d.len() && s.1 > 0 {
            lemma_app_one(d, off + s.1, keys, u.1, u.2, largest, nn, now, pto);
        } else {
            assert(open_from_kp(d, off + s.1, keys, u.1, u.2, largest, nn, now, pto).0.len() == 0);
        }
    }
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
        conn_moved(v.h3s.conn, m.h3s.conn, v.log, b, path),
        only_app(v.log, b),
        rest_logged(v.kp, m.kp, m.h3s.conn, v.log, b),
        m.h3s.conn == v.h3s.conn ==> b == v.log,
        one_got(v.log, b),
{
    let (c0, n) = (v.h3s.conn, m.h3s.conn);
    lemma_refeed_walked(v, nn, d, path, now, rand, m);
    lemma_keys_from(v);
    lemma_refeed_keys(v);
    if n == c0 {
        lemma_refeed_still(v, nn, d, path, now, rand, m);
        assert(one_got(v.log, v.log)) by {
            reveal(one_got);
        }
        lemma_moved_none(c0.ld, c0.paths.paths, v.log, c0.v_now_spec(), c0.hs.hs_path, path);
        v.log
    } else {
        let (ps, e) = lemma_refeed_walk(v, nn, d, path, now, rand, m);
        let offs = lemma_some_offs(d, refeed_keys(v), v.kp, largest3(v.h3s.conn), m.kp, ps);
        quic::api_spec::pipe_step::lemma_again_len(v.h3s.conn, path, d);
        let b = lemma_dgram_log(v, refeed_keys(v), d, ps, e, n, path, quic::api_spec::pipe_step::again_len(v.h3s.conn, path, d), now, rand, m.kp, offs);
        lemma_one_entry(v, m.kp, n, b, d, dgram_gen(v, d), ps, e);
        b
    }
}

/// One packet at most came of the datagram, and its number is taken once (RFC 9000 §12.3).
#[verifier::spinoff_prover]
proof fn lemma_one_entry(v: SpecQuicServer, kp: Option<SpecKeyPhase>, c: SpecConn, b: Seq<TlsCall>, d: Seq<u8>, gn: nat, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>)
    requires
        logs(v, kp, c, b, d),
        enters(c, d, gn, ps, e, v.log, b),
        ps.len() + (if e is Some { 1int } else { 0int }) <= 1,
    ensures
        one_got(v.log, b),
{
    reveal(logs);
    reveal(rx_ext);
    reveal(log_ext);
    reveal(enters);
    reveal(one_got);
    assert forall|k: int, i: int| v.log.len() <= k < i < b.len() && (#[trigger] b[i]) is Got implies !((#[trigger] b[k]) is Got || b[k] is Bad) by {
        assert(entered(c, d, gn, ps, e, b[i]));
        assert(entered(c, d, gn, ps, e, b[k]));
        if b[k] is Got {
            let p = b[i]->Got_p;
            assert(b[k]->Got_p == p);
            assert(may_follow(v.tls.cfg, v.tls.tp, b.take(i), b[i])) by {
                reveal(acts_ok);
            }
            assert(!was_got(b.take(i), p.kind, p.pn)) by {
                reveal(got_ok);
                reveal(may_take);
            }
            assert(got_is(b.take(i)[k], p.kind, p.pn));
            reveal(was_got);
        }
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
        drain_told(v, m.h3s.conn, n.log),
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

/// The accepting datagram `d`, opened under the Initial keys of `k`, took the connection `x.c0`, just accepted for the packet `p`, to
/// `c` (`cids::accept_by`).
#[verifier::opaque]
spec fn accept_run(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    x: AcceptPath, p: SpecPlain) -> bool {
    let rx = accept_rx(d, k);
    &&& accept_by(d, path, now, rand, tp, k, c, x)
    &&& conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(x.c0))
    &&& accept_said(k, d)
    // the packet accepted for is the first given
    &&& rx.packets.len() > 0 && p == rx.packets[0] || rx.packets.len() == 0 && (rx.error matches Some((_, h)) && p == h)
    &&& crate::cids::initial_od(d) == Some(p.dcid)
}

/// What the walk under the keys `ks` says of the packets of `d`.
#[verifier::opaque]
spec fn said_of(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>) -> bool {
    let none3 = seq![None::<u64>, None, None];
    let rx = quic::protect::rfc_open_datagram(d, ks, none3);
    &&& walk_ok(d, ks, None, none3, rx.packets, rx.error)
    &&& opened_by(d, ks, None, none3, None, rx.packets)
    &&& walked(d, ks, None, none3, None)
    &&& first_ok(d, rx)
}

/// The walk establishes `said_of`. The keys are a parameter: with `rx_keys` in scope the simplest facts of them use up the budget.
#[verifier::spinoff_prover]
proof fn lemma_said_of(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, nn: SpecKeyPair)
    requires
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        ks.len() == 3,
    ensures
        said_of(d, ks),
{
    hide(quic::protect::rfc_open_datagram);
    hide(quic::api_spec::p4d_pipe::rfc_open_datagram_kp);
    let none3 = seq![None::<u64>, None, None];
    lemma_open_datagram_kp_none(d, ks, 0, none3, nn, 0, 0);
    lemma_walk_opened(d, ks, None, 0, none3, nn, 0, 0);
    lemma_walked(d, ks, None, 0, none3, nn, 0, 0);
    lemma_first_none(d, ks, none3);
    reveal(said_of);
}

/// What the walk under the Initial keys alone says of the packets of `d`.
#[verifier::opaque]
spec fn accept_said(k: Seq<Option<SpecKeyPair>>, d: Seq<u8>) -> bool {
    said_of(d, rx_keys(k, false))
}

/// The walk establishes `accept_said`.
#[verifier::spinoff_prover]
proof fn lemma_accept_opened(k: Seq<Option<SpecKeyPair>>, d: Seq<u8>)
    requires
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        k.len() == 3,
    ensures
        accept_said(k, d),
{
    hide(rx_keys);
    let ks = rx_keys(k, false);
    assert(ks.len() == 3) by {
        reveal(rx_keys);
    }
    lemma_said_of(d, ks, k[0]->Some_0);
    reveal(accept_said);
}

/// The packet the connection of `accept_by` was accepted for: the first one the walk gives.
#[verifier::spinoff_prover]
proof fn lemma_accept_first(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn,
    x: AcceptPath) -> (p: SpecPlain)
    requires
        accept_by(d, path, now, rand, tp, k, c, x),
    ensures
        conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(x.c0)),
        accept_rx(d, k).packets.len() > 0 && p == accept_rx(d, k).packets[0]
            || accept_rx(d, k).packets.len() == 0 && (accept_rx(d, k).error matches Some((_, h)) && p == h),
        crate::cids::initial_od(d) == Some(p.dcid),
{
    hide(conn_step_on_datagram);
    hide(conn_step_accept);
    hide(passes);
    hide(conn_inv);
    hide(quic::conn::conn_accept_cids);
    hide(quic::protect::rfc_open_datagram);
    let rx = accept_rx(d, k);
    if rx.packets.len() > 0 {
        rx.packets[0]
    } else {
        rx.error->Some_0.1
    }
}

/// The connection `c` the client's datagram `d` opened under the keys `k`: just accepted for a packet, and given `d`'s packets, opened
/// as the walk opens them.
#[verifier::spinoff_prover]
proof fn lemma_accept_walk(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams)
    -> (r: (AcceptPath, SpecPlain))
    requires
        quic::api_spec::pipe_step::accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        k.len() == 3,
    ensures
        accept_run(k, c, d, path, now, rand, tp, r.0, r.1),
{
    hide(accept_by);
    hide(accept_rx);
    hide(conn_step_accept);
    let x = lemma_accept_by(d, path, now, rand, tp, k, c);
    let p = lemma_accept_first(d, path, now, rand, tp, k, c, x);
    lemma_accept_opened(k, d);
    reveal(accept_run);
    (x, p)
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

/// `accept_run`: the packet accepted for.
#[verifier::spinoff_prover]
proof fn lemma_run_accepted(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    x: AcceptPath, p: SpecPlain)
    requires
        accept_run(k, c, d, path, now, rand, tp, x, p),
    ensures
        conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(x.c0)),
        crate::cids::initial_od(d) == Some(p.dcid),
{
    hide(conn_step_on_datagram);
    hide(conn_step_accept);
    hide(passes);
    hide(conn_inv);
    reveal(accept_run);
}

/// `lemma_born_ready` of `accept_run`.
#[verifier::spinoff_prover]
proof fn lemma_run_ready(n: SpecQuicServer, od: Seq<u8>, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    x: AcceptPath, p: SpecPlain)
    requires
        accept_run(n.keys, n.h3s.conn, d, path, now, rand, tp, x, p),
        crate::cids::initial_od(d) == Some(od),
        n.keys.len() == 3 && n.keys[1] is None && n.keys[2] is None,
        n.keys[0] == Some(crate::keys::rfc_initial_keys(od)),
        n.kp is None && n.sec is None,
        n.tls.hs == tls::whole::hs_start(),
        n.tls.wire.peer_tp is None,
        n.tls.wire == tls::rfc8446::wire_start(),
    ensures
        rx_ready(born(n, x.c0, od)),
        tp_logged(x.c0, born(n, x.c0, od).log),
        x.c0.ld.steps.len() == 0,
        x.c0.v_phase_spec() is Open,
        largest3(x.c0) == seq![None::<u64>, None, None],
        crate::cids::initial_od(d) == Some(p.dcid),
        x.c0.v_out_log() == Seq::<quic::datagram::SpecOutDatagram>::empty(),
{
    hide(crate::keys::rfc_initial_keys);
    lemma_run_accepted(n.keys, n.h3s.conn, d, path, now, rand, tp, x, p);
    lemma_born_ready(born(n, x.c0, od), n, x.c0, od, p, d.len() as usize, path, now, rand, tp);
    lemma_unfold_v_peer_tp_known_spec(x.c0);
    lemma_born_tp(x.c0, od);
}

/// A connection just accepted has no streams, so they took the frames of all that was logged since.
#[verifier::spinoff_prover]
proof fn lemma_accept_streams(c0: SpecConn, c: SpecConn, d: Seq<u8>, od: Seq<u8>, b: Seq<TlsCall>)
    requires
        c0.streams.streams is None,
        rx_ext(seq![TlsCall::Born { odcid: od }], b, d),
        conn_rx_run(c0, c, got_frames(b, 1)),
    ensures
        streams_took_log(c, b),
{
    let a = seq![TlsCall::Born { odcid: od }];
    assert(crate::api_spec::qs_held::log_ext(a, b)) by {
        reveal(rx_ext);
    }
    lemma_got_frames_none(a, 0);
    lemma_got_frames_cat(a, b, 0);
    assert(Seq::<quic::frame::SpecFrame>::empty() + got_frames(b, 1) =~= got_frames(b, 1));
    reveal(streams_took_log);
}

/// What a connection just accepted for `p` holds.
proof fn lemma_accepted(p: SpecPlain, len: usize, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, c0: SpecConn)
    requires
        conn_step_accept(p, len, path, now, rand, tp, Some(c0)),
    ensures
        c0.v_phase_spec() is Open,
        c0.streams.streams is None,
        c0.v_client_scid_spec() == p.scid,
        p.kind is Initial,
{
    lemma_unfold_v_streams_view(c0);
}

/// The pass and the passes behind it that `accept_by` took.
#[verifier::spinoff_prover]
proof fn lemma_accept_took(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn,
    x: AcceptPath)
    requires
        accept_by(d, path, now, rand, tp, k, c, x),
    ensures
        conn_step_on_datagram(x.c0, x.m, path, d.len() as usize, accept_rx(d, k).packets, accept_rx(d, k).error, now, rand),
        passes(accept_cx(d, path, now, rand, k, x.nn), x.m, accept_rx(d, k).end, None, accept_failed(d, k), c, x.kp, x.f),
        conn_inv(x.m),
{
    hide(accept_rx);
    hide(accept_cx);
    hide(quic::api_spec::pipe_step::accept_mid);
    hide(conn_step_on_datagram);
    hide(passes);
    hide(conn_inv);
}

/// What `accept_said` says of `accept_rx`, and the inputs of the passes behind it, with no 1-RTT keys held.
#[verifier::spinoff_prover]
proof fn lemma_accept_gated(k: Seq<Option<SpecKeyPair>>, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, nn: SpecKeyPair)
    requires
        accept_said(k, d),
        k.len() == 3 && k[2] is None,
    ensures
        ({
            let none3 = seq![None::<u64>, None, None];
            let rx = accept_rx(d, k);
            let w = accept_cx(d, path, now, rand, k, nn);
            &&& rx == rfc_open_datagram(d, k, none3)
            &&& walk_ok(d, k, None, none3, rx.packets, rx.error)
            &&& opened_by(d, k, None, none3, None, rx.packets)
            &&& walked(d, k, None, none3, None)
            &&& first_ok(d, rx)
            &&& w.d == d && w.path == path && w.now == now && w.rand == rand && w.keys == k && w.largest == none3
        }),
{
    reveal(accept_said);
    reveal(said_of);
    reveal(accept_rx);
    assert(rx_keys(k, false) =~= k);
}

/// The walk over the accepting datagram `d` under the keys `ks`, its packets `rx`: `on_datagram`'s pass took the connection from `c0`
/// to `m`, and the passes behind it, with the inputs `w`, to `c`. No key phase, before or after.
#[verifier::opaque]
spec fn run_walked(c0: SpecConn, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, rx: quic::protect::SpecRx,
    w: PassCx, m: SpecConn, c: SpecConn, failed: nat, f: nat) -> bool {
    let none3 = seq![None::<u64>, None, None];
    &&& walk_ok(d, ks, None, none3, rx.packets, rx.error)
    &&& opened_by(d, ks, None, none3, None, rx.packets)
    &&& walked(d, ks, None, none3, None)
    &&& first_ok(d, rx)
    &&& w.d == d && w.path == path && w.now == now && w.rand == rand && w.keys == ks && w.largest == none3
    &&& conn_step_on_datagram(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand)
    &&& passes(w, m, rx.end, None, failed, c, None, f)
}

/// ... and what the walk's inputs are.
#[verifier::opaque]
spec fn run_inputs(ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, rx: quic::protect::SpecRx, w: PassCx, m: SpecConn,
    failed: nat) -> bool {
    &&& conn_inv(m)
    &&& w == accept_cx(d, path, now, rand, ks, ks[0]->Some_0)
    &&& rx == rfc_open_datagram(d, ks, seq![None, None, None])
    &&& failed == accept_failed(d, ks)
}

/// ... its walk and what it was given (split from `lemma_run_opened` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_run_told(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    x: AcceptPath)
    requires
        accept_by(d, path, now, rand, tp, k, c, x),
        accept_said(k, d),
        k.len() == 3 && k[2] is None,
        k[0] is Some,
    ensures
        run_walked(x.c0, k, d, path, now, rand, accept_rx(d, k), accept_cx(d, path, now, rand, k, k[0]->Some_0), x.m, c, accept_failed(d, k),
            x.f),
        run_inputs(k, d, path, now, rand, accept_rx(d, k), accept_cx(d, path, now, rand, k, k[0]->Some_0), x.m, accept_failed(d, k)),
        conn_step_on_datagram(x.c0, x.m, path, d.len() as usize, accept_rx(d, k).packets, accept_rx(d, k).error, now, rand),
{
    hide(accept_by);
    hide(accept_rx);
    hide(accept_cx);
    hide(conn_step_on_datagram);
    hide(passes);
    hide(rfc_open_datagram);
    let rx = accept_rx(d, k);
    let wx = accept_cx(d, path, now, rand, k, x.nn);
    let w = accept_cx(d, path, now, rand, k, k[0]->Some_0);
    let failed = accept_failed(d, k);
    lemma_accept_took(d, path, now, rand, tp, k, c, x);
    lemma_accept_gated(k, d, path, now, rand, k[0]->Some_0);
    assert(w == (PassCx { nn: w.nn, pto: w.pto, ..wx })) by {
        reveal(accept_cx);
    }
    lemma_passes_none(wx, w, x.m, rx.end, failed, c, x.kp, x.f);
    assert(run_walked(x.c0, k, d, path, now, rand, rx, w, x.m, c, failed, x.f)) by {
        reveal(run_walked);
    }
    assert(run_inputs(k, d, path, now, rand, rx, w, x.m, failed)) by {
        reveal(run_inputs);
    }
}

/// `accept_run`, over the keys as they are.
#[verifier::spinoff_prover]
proof fn lemma_run_opened(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    x: AcceptPath, p: SpecPlain) -> (r: (quic::protect::SpecRx, PassCx, nat))
    requires
        accept_run(k, c, d, path, now, rand, tp, x, p),
        k.len() == 3 && k[2] is None,
        k[0] is Some,
    ensures
        run_walked(x.c0, k, d, path, now, rand, r.0, r.1, x.m, c, r.2, x.f),
        run_inputs(k, d, path, now, rand, r.0, r.1, x.m, r.2),
        conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(x.c0)),
        r.0.packets.len() > 0 && p == r.0.packets[0] || r.0.packets.len() == 0 && (r.0.error matches Some((_, h)) && p == h),
{
    reveal(accept_run);
    let rx = accept_rx(d, k);
    let w = accept_cx(d, path, now, rand, k, k[0]->Some_0);
    let failed = accept_failed(d, k);
    lemma_run_told(k, c, d, path, now, rand, tp, x);
    (rx, w, failed)
}

/// `lemma_run_log`, from the log `b` that `lemma_walk_log` gave.
#[verifier::spinoff_prover]
proof fn lemma_run_concluded(v: SpecQuicServer, c0: SpecConn, c: SpecConn, d: Seq<u8>, b: Seq<TlsCall>, path: PathId, p: SpecPlain,
    ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, gn: nat)
    requires
        p.kind is Initial,
        walk_rests(None, None, gn, ps, e),
        logs(v, None, c, b, d),
        rest_logged(None, None, c, v.log, b),
        enters_first(c0, path, d.len() as usize, ps, e, v.log, b),
        v.h3s.conn == c0,
        v.log.len() == 1,
        c0.v_phase_spec() is Open,
        c0.v_has_path(path),
        c0.v_gate_spec(path, d.len() as usize, p),
        c0.v_client_scid_spec() == p.scid,
        ps.len() > 0 && p == ps[0] || ps.len() == 0 && (e matches Some((_, h)) && p == h),
    ensures
        conn_ran(c0.ld, c, v.log, b),
        conn_cut(c0, c, v.log, b),
        acts_ok(v.tls.cfg, v.tls.tp, b),
        odcid_of(b) == odcid_of(v.log),
        rx_ext(v.log, b, d),
        first_entry(b, p.dcid),
        scid_of(b) == p.scid && c.v_client_scid_spec() == p.scid,
        conn_rx_run(c0, c, got_frames(b, 1)),
        taken_same(c, b),
        c.v_phase_spec() is Closing ==> (c.v_close_spec() matches Some((app, y, wr)) && !app && wr.len() == 0 && reason_in(c0.v_out_log(), v.log, b, y)
            && closed_told(c, v.log, b, y)),
{
    reveal(logs);
    reveal(first_entry);
    reveal(enters_first);
    reveal(walk_rests);
}

/// `born_walked`, from what `born_took` asks.
#[verifier::spinoff_prover]
proof fn lemma_born_close(c0: SpecConn, c: SpecConn, b: Seq<TlsCall>, d: Seq<u8>, p: SpecPlain, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    took: Seq<bool>)
    requires
        born_rx(d).packets.len() > 0 || born_rx(d).error is Some,
        born_all(d, path, now, rand).len() > 0 && p == born_all(d, path, now, rand)[0].0,
        conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(c0)),
        crate::cids::initial_od(d) == Some(p.dcid),
        c.v_client_scid_spec() == c0.v_client_scid_spec(),
        pipe_told(c0, c, path, d.len() as usize, quic::rfc_conn::rx_time(c0, now), born_all(d, path, now, rand), took),
        c.v_phase_spec() is Open ==> took.len() == born_all(d, path, now, rand).len(),
        got_places(b) == marked_off(listed_offs(born_cx(d, path, now, rand), None, 0), took),
    ensures
        born_walked(c, b, d),
{
    hide(conn_step_accept);
    hide(pipe_told);
    hide(listed_offs);
    hide(born_all);
    hide(marked_off);
    assert(born_took(c0, c, b, d, p, path, now, rand, tp, took)) by {
        reveal(born_took);
    }
    reveal(born_walked);
}

/// The accepting call's passes over `d`, by one name: what is made of them must not unfold them.
#[verifier::opaque]
spec fn born_ran(c0: SpecConn, m: SpecConn, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, p: SpecPlain,
    f1: nat) -> bool {
    &&& crate::cids::initial_od(d) is Some
    &&& d.len() <= quic::aead::MAX_UDP_PAYLOAD
    &&& conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(c0))
    &&& ({
        let k = born_keys(d);
        let w = born_cx(d, path, now, rand);
        let rx = rfc_open_datagram(d, k, seq![None, None, None]);
        let failed = accept_failed(d, k);
        &&& rx.packets.len() > 0 && p == rx.packets[0] || rx.packets.len() == 0 && (rx.error matches Some((_, h)) && p == h)
        &&& conn_step_on_datagram(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand)
        &&& passes(w, m, rx.end, None, failed, c, None, f1)
        &&& conn_inv(m)
    })
}

/// The first packet of the list, of the datagram that began the connection.
#[verifier::spinoff_prover]
proof fn lemma_born_first(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, p: SpecPlain)
    requires
        ({
            let rx = rfc_open_datagram(d, born_keys(d), seq![None, None, None]);
            rx.packets.len() > 0 && p == rx.packets[0] || rx.packets.len() == 0 && (rx.error matches Some((_, h)) && p == h)
        }),
    ensures
        ({
            let w = born_cx(d, path, now, rand);
            let rx = rfc_open_datagram(d, born_keys(d), seq![None, None, None]);
            &&& born_rx(d) == rx
            &&& born_all(d, path, now, rand) == in_turns(w, rx, None, accept_failed(d, born_keys(d)))
            &&& born_all(d, path, now, rand).len() > 0 && p == born_all(d, path, now, rand)[0].0
        }),
{
    let rx = rfc_open_datagram(d, born_keys(d), seq![None, None, None]);
    assert(born_rx(d) == rx) by {
        reveal(born_rx);
        assert(born_largest() =~= seq![None::<u64>, None, None]);
    }
    let all = born_all(d, path, now, rand);
    assert(all.len() > 0 && p == all[0].0) by {
        reveal(in_turns);
    }
}

/// What `born_took` asks of the passes: the connection was told the list of `d`.
/// What the accepting call's passes are made of, as `lemma_pipe_told` asks it.
#[verifier::spinoff_prover]
proof fn lemma_born_passes(c0: SpecConn, m: SpecConn, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    p: SpecPlain, f1: nat)
    requires
        born_ran(c0, m, c, d, path, now, rand, tp, p, f1),
    ensures
        ({
            let k = born_keys(d);
            let w = born_cx(d, path, now, rand);
            let rx = rfc_open_datagram(d, k, seq![None, None, None]);
            let failed = accept_failed(d, k);
            &&& rx.packets.len() > 0 && p == rx.packets[0] || rx.packets.len() == 0 && (rx.error matches Some((_, h)) && p == h)
            &&& conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand)
            &&& conn_inv(m)
            &&& passes(w, m, rx.end, None, failed, c, None, f1)
            &&& c0.v_phase_spec() is Open
            &&& quic::api_spec::refusals::rec_tied(c0)
            &&& quic::api_spec::refusals::recs_plain(c0)
            &&& quic::api_spec::opened::walk_ok(w.d, w.keys, None, w.largest, rx.packets, rx.error)
            &&& quic::api_spec::passes::first_ok(w.d, rx)
            &&& rx.end < w.d.len() ==> rx.end > 0
            &&& w.keys.len() == 3
            &&& w.largest.len() == 3
            &&& c.v_client_scid_spec() == c0.v_client_scid_spec()
            &&& !quic::api_spec::passes_flat::all_over(w, rx.end, None, failed)
        }),
{
    hide(conn_inv);
    hide(conn_step_on_datagram);
    hide(conn_step_accept);
    hide(passes);
    hide(rfc_open_datagram);
    reveal(born_ran);
    let k = born_keys(d);
    let w = born_cx(d, path, now, rand);
    lemma_born_keys_shape(d);
    assert(rx_keys(k, false) =~= k);
    assert(crate::api_spec::qs_first::none3() =~= seq![None::<u64>, None, None]);
    let rx = rfc_open_datagram(d, k, seq![None, None, None]);
    let failed = accept_failed(d, k);
    crate::api_spec::qs_first::lemma_first_rx(w, k);
    crate::api_spec::qs_first::lemma_first_conn(p, d.len() as usize, path, now, rand, tp, c0);
    crate::api_spec::qs_first::lemma_first_scid(w, c0, m, c, rx.end, failed, None, f1);
}

#[verifier::spinoff_prover]
proof fn lemma_born_told(c0: SpecConn, m: SpecConn, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    p: SpecPlain, f1: nat) -> (took: Seq<bool>)
    requires
        born_ran(c0, m, c, d, path, now, rand, tp, p, f1),
    ensures
        ({
            let w = born_cx(d, path, now, rand);
            let rx = rfc_open_datagram(d, born_keys(d), seq![None, None, None]);
            let failed = accept_failed(d, born_keys(d));
            &&& born_rx(d) == rx
            &&& born_all(d, path, now, rand).len() > 0 && p == born_all(d, path, now, rand)[0].0
            &&& c.v_client_scid_spec() == c0.v_client_scid_spec()
            &&& pipe_told(c0, c, path, d.len() as usize, quic::rfc_conn::rx_time(c0, now), born_all(d, path, now, rand), took)
            &&& c.v_phase_spec() is Open ==> took.len() == born_all(d, path, now, rand).len()
            &&& took == pipe_marks(w, c0, m, c, rx, None, failed, None, f1)
        }),
{
    hide(quic::api_spec::passes_flat::pipe_told);
    hide(quic::api_spec::passes_flat::pipe_marks);
    hide(quic::api_spec::passes_flat::in_turns);
    hide(born_all);
    hide(conn_inv);
    hide(conn_step_on_datagram);
    hide(passes);
    hide(rfc_open_datagram);
    let w = born_cx(d, path, now, rand);
    let rx = rfc_open_datagram(d, born_keys(d), seq![None, None, None]);
    let failed = accept_failed(d, born_keys(d));
    lemma_born_passes(c0, m, c, d, path, now, rand, tp, p, f1);
    lemma_born_first(d, path, now, rand, p);
    lemma_pipe_told(w, c0, m, c, rx, None, None, failed, None, f1)
}

/// What `born_walked` says of the accepting call, from the passes over its datagram and the places the log `b` names.
#[verifier::spinoff_prover]
proof fn lemma_born_walked_by(c0: SpecConn, m: SpecConn, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    p: SpecPlain, f1: nat, b: Seq<TlsCall>)
    requires
        born_ran(c0, m, c, d, path, now, rand, tp, p, f1),
        crate::cids::initial_od(d) == Some(p.dcid),
        got_places(b) == marked_off(listed_offs(born_cx(d, path, now, rand), None, 0), pipe_marks(born_cx(d, path, now, rand), c0, m, c,
            rfc_open_datagram(d, born_keys(d), seq![None, None, None]), None, accept_failed(d, born_keys(d)), None, f1)),
    ensures
        born_walked(c, b, d),
{
    hide(listed_offs);
    hide(pipe_marks);
    let took = lemma_born_told(c0, m, c, d, path, now, rand, tp, p, f1);
    assert(born_rx(d).packets.len() > 0 || born_rx(d).error is Some && d.len() <= quic::aead::MAX_UDP_PAYLOAD && conn_step_accept(p,
        d.len() as usize, path, now, rand, tp, Some(c0))) by {
        reveal(born_ran);
    }
    assert(conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(c0))) by {
        reveal(born_ran);
    }
    lemma_born_close(c0, c, b, d, p, path, now, rand, tp, took);
}

/// The places of the accepting datagram's first pass, and what it lists.
#[verifier::spinoff_prover]
proof fn lemma_entry_places(d: Seq<u8>, w: PassCx, ks: Seq<Option<SpecKeyPair>>, rx: quic::protect::SpecRx, failed: nat) -> (q: (Seq<nat>, nat))
    requires
        ks.len() == 3 && ks[1] is None && ks[2] is None && ks[0] is Some,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        w.d == d,
        w.keys == ks,
        w.largest == seq![None::<u64>, None, None],
        w == accept_cx(d, w.path, w.now, w.rand, ks, ks[0]->Some_0),
        rx == rfc_open_datagram(d, ks, seq![None, None, None]),
        failed == accept_failed(d, ks),
    ensures
        q.0.len() == rx.packets.len(),
        opens_each(d, ks, None, w.largest, rx.packets, q.0),
        listed_offs(w, None, 0) == (if rx.error is Some { q.0.push(q.1) } else { q.0 }) + (if rx.end < w.d.len() {
            offs_from(w, rx.end, None, failed)
        } else {
            Seq::empty()
        }),
{
    hide(listed_offs);
    hide(offs_from);
    hide(first_places);
    hide(rfc_open_datagram);
    assert(crate::api_spec::qs_first::none3() =~= seq![None::<u64>, None, None]);
    assert(rx_keys(ks, false) =~= ks);
    crate::api_spec::qs_first::lemma_first_rx(w, ks);
    lemma_first_places(w, None, 0);
    let q = first_places(w, None, rx, rx_over(None::<SpecKeyPhase>, failed));
    lemma_placed_each(d, ks, None, w.largest, rx.packets, rx.error, rx_over(None::<SpecKeyPhase>, failed), q.0, q.1);
    lemma_listed_is(w, None, 0, rx, None, failed);
    q
}

/// The walk's log of the accepting datagram, and the places its entries name.
#[verifier::spinoff_prover]
proof fn lemma_run_entries(v: SpecQuicServer, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, x: AcceptPath,
    rx: quic::protect::SpecRx, w: PassCx, failed: nat) -> (r: (Seq<TlsCall>, (Seq<nat>, nat)))
    requires
        rx_ready(v),
        keys_from(v, v.keys),
        tp_logged(v.h3s.conn, v.log),
        walk_said(v, v.keys, w, rx, None),
        v.h3s.conn == x.c0,
        v.keys == born_keys(d),
        run_walked(x.c0, v.keys, d, path, now, rand, rx, w, x.m, c, failed, x.f),
        run_inputs(v.keys, d, path, now, rand, rx, w, x.m, failed),
        v.kp is None,
        v.log.len() == 1,
        largest3(x.c0) == seq![None::<u64>, None, None],
        got_places(v.log) == Seq::<nat>::empty(),
        crate::cids::initial_od(d) is Some,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        logs(v, None, c, r.0, d),
        rest_logged(None, None, c, v.log, r.0),
        enters_first(v.h3s.conn, path, d.len() as usize, rx.packets, rx.error, v.log, r.0),
        got_places(r.0) == marked_off(listed_offs(w, None, 0), pipe_marks(w, x.c0, x.m, c, rx, None, failed, None, x.f)),
{
    let ks = v.keys;
    lemma_run_facts(x.c0, x.m, c, d, path, now, rand, x.f, rx, w, failed, ks);
    lemma_born_keys_shape(d);
    let q = lemma_entry_places(d, w, ks, rx, failed);
    assert(largest3(x.c0) == w.largest);
    assert(v.h3s.conn == x.c0 && w.d == d && w.path == path && w.now == now && w.rand == rand);
    let b = lemma_walk_listed(v, ks, w, rx, x.m, c, failed, x.f, q.0, q.1);
    (b, q)
}

/// `lemma_walk_log` from the log with no places yet: the entries are at the places listed.
#[verifier::spinoff_prover]
proof fn lemma_walk_listed(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, w: PassCx, rx: quic::protect::SpecRx, m: SpecConn, c: SpecConn,
    failed: nat, f1: nat, foffs: Seq<nat>, stop: nat) -> (b: Seq<TlsCall>)
    requires
        rx_ready(v),
        keys_from(v, ks),
        tp_logged(v.h3s.conn, v.log),
        walk_said(v, ks, w, rx, None),
        v.kp is None,
        w.d.len() <= usize::MAX,
        conn_step_on_datagram(v.h3s.conn, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand),
        passes(w, m, rx.end, None, failed, c, None, f1),
        foffs.len() == rx.packets.len(),
        opens_each(w.d, ks, None, largest3(v.h3s.conn), rx.packets, foffs),
        got_places(v.log) == Seq::<nat>::empty(),
        listed_offs(w, None, 0) == (if rx.error is Some { foffs.push(stop) } else { foffs }) + (if rx.end < w.d.len() {
            offs_from(w, rx.end, None, failed)
        } else {
            Seq::empty()
        }),
    ensures
        logs(v, None, c, b, w.d),
        rest_logged(None, None, c, v.log, b),
        enters_first(v.h3s.conn, w.path, w.d.len() as usize, rx.packets, rx.error, v.log, b),
        got_places(b) == marked_off(listed_offs(w, None, 0), pipe_marks(w, v.h3s.conn, m, c, rx, None, failed, None, f1)),
{
    hide(passes);
    hide(conn_step_on_datagram);
    hide(pipe_marks);
    hide(offs_from);
    hide(marked_off);
    hide(listed_offs);
    let b = lemma_walk_log(v, ks, w, rx, m, c, None, failed, None, f1, foffs, stop);
    assert(got_places(b) =~= marked_off(listed_offs(w, None, 0), pipe_marks(w, v.h3s.conn, m, c, rx, None, failed, None, f1)));
    b
}

proof fn lemma_born_keys_shape(d: Seq<u8>)
    requires
        crate::cids::initial_od(d) is Some,
    ensures
        born_keys(d).len() == 3 && born_keys(d)[1] is None && born_keys(d)[2] is None && born_keys(d)[0] is Some,
{
    hide(crate::keys::rfc_initial_keys);
    reveal(born_keys);
}

/// The walk's opaque facts, spelled out.
#[verifier::spinoff_prover]
proof fn lemma_run_facts(c0: SpecConn, m: SpecConn, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, f1: nat,
    rx: quic::protect::SpecRx, w: PassCx, failed: nat, ks: Seq<Option<SpecKeyPair>>)
    requires
        run_walked(c0, ks, d, path, now, rand, rx, w, m, c, failed, f1),
        run_inputs(ks, d, path, now, rand, rx, w, m, failed),
    ensures
        w == accept_cx(d, path, now, rand, ks, ks[0]->Some_0),
        rx == rfc_open_datagram(d, ks, seq![None, None, None]),
        failed == accept_failed(d, ks),
        w.d == d && w.path == path && w.now == now && w.rand == rand && w.keys == ks && w.largest == seq![None::<u64>, None, None],
        conn_step_on_datagram(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand),
        passes(w, m, rx.end, None, failed, c, None, f1),
        conn_inv(m),
{
    hide(passes);
    hide(conn_step_on_datagram);
    reveal(run_walked);
    reveal(run_inputs);
}

/// `born_walked` of the accepting call, from the walk's opaque facts.
#[verifier::spinoff_prover]
proof fn lemma_run_born(c0: SpecConn, m: SpecConn, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    p: SpecPlain, f1: nat, rx: quic::protect::SpecRx, w: PassCx, failed: nat, b: Seq<TlsCall>)
    requires
        run_walked(c0, born_keys(d), d, path, now, rand, rx, w, m, c, failed, f1),
        run_inputs(born_keys(d), d, path, now, rand, rx, w, m, failed),
        crate::cids::initial_od(d) is Some,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(c0)),
        crate::cids::initial_od(d) == Some(p.dcid),
        rx.packets.len() > 0 && p == rx.packets[0] || rx.packets.len() == 0 && (rx.error matches Some((_, h)) && p == h),
        got_places(b) == marked_off(listed_offs(w, None, 0), pipe_marks(w, c0, m, c, rx, None, failed, None, f1)),
    ensures
        born_walked(c, b, d),
{
    hide(passes);
    hide(rfc_open_datagram);
    hide(pipe_marks);
    hide(listed_offs);
    hide(marked_off);
    reveal(run_walked);
    reveal(run_inputs);
    assert(w == born_cx(d, path, now, rand)) by {
        reveal(born_cx);
    }
    assert(born_ran(c0, m, c, d, path, now, rand, tp, p, f1)) by {
        reveal(born_ran);
    }
    lemma_born_walked_by(c0, m, c, d, path, now, rand, tp, p, f1, b);
}

/// The packet `p` the connection `c0` was accepted for passes its gate.
#[verifier::spinoff_prover]
proof fn lemma_run_gate(c0: SpecConn, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    p: SpecPlain, rx: quic::protect::SpecRx, w: PassCx, m: SpecConn, c: SpecConn, failed: nat, f: nat)
    requires
        run_walked(c0, ks, d, path, now, rand, rx, w, m, c, failed, f),
        conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(c0)),
        rx.packets.len() > 0 && p == rx.packets[0] || rx.packets.len() == 0 && (rx.error matches Some((_, h)) && p == h),
        ks.len() == 3,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        c0.v_phase_spec() is Open,
        c0.streams.streams is None,
        c0.v_client_scid_spec() == p.scid,
        p.kind is Initial,
        c0.v_has_path(path),
        c0.v_gate_spec(path, d.len() as usize, p),
{
    hide(conn_step_on_datagram);
    hide(conn_step_accept);
    hide(passes);
    reveal(run_walked);
    lemma_accepted(p, d.len() as usize, path, now, rand, tp, c0);
    lemma_walk_wf(d, ks, None, seq![None::<u64>, None, None], rx.packets, rx.error);
    quic::api_spec::pipe_step::lemma_first_passes(p, d.len() as usize, path, now, rand, tp, c0);
}

/// Without 1-RTT keys the walk's packets leave no key phase to rest.
#[verifier::spinoff_prover]
proof fn lemma_no_app_rests(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>, gn: nat, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>)
    requires
        walk_ok(d, ks, None, lg, ps, e),
        ks.len() == 3 && ks[2] is None,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        walk_rests(None, None, gn, ps, e),
{
    lemma_walk_wf(d, ks, None, lg, ps, e);
    reveal(walk_rests);
    lemma_walk_no_app(d, ks, lg, ps, e);
}

/// What `lemma_walk_log` asks of the walk over the accepting datagram.
#[verifier::spinoff_prover]
proof fn lemma_run_said(v: SpecQuicServer, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, rx: quic::protect::SpecRx,
    w: PassCx, m: SpecConn, failed: nat, f: nat)
    requires
        run_walked(v.h3s.conn, v.keys, d, path, now, rand, rx, w, m, c, failed, f),
        v.keys.len() == 3 && v.keys[2] is None,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        v.kp is None,
        largest3(v.h3s.conn) == seq![None::<u64>, None, None],
    ensures
        w.d == d && w.path == path && w.now == now && w.rand == rand,
        walk_rests(None, None, dgram_gen(v, d), rx.packets, rx.error),
        walk_said(v, v.keys, w, rx, None),
        conn_step_on_datagram(v.h3s.conn, m, path, d.len() as usize, rx.packets, rx.error, now, rand),
        passes(w, m, rx.end, None, failed, c, None, f),
{
    hide(conn_step_on_datagram);
    hide(passes);
    reveal(run_walked);
    let ks = v.keys;
    let none3 = seq![None::<u64>, None, None];
    lemma_no_app_rests(d, ks, none3, dgram_gen(v, d), rx.packets, rx.error);
    assert(walk_said(v, ks, w, rx, None)) by {
        reveal(walk_said);
    }
}

/// `lemma_run_log`, from what the walk said.
#[verifier::spinoff_prover]
proof fn lemma_run_walked_log(v: SpecQuicServer, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    x: AcceptPath, p: SpecPlain, rx: quic::protect::SpecRx, w: PassCx, failed: nat) -> (b: Seq<TlsCall>)
    requires
        run_walked(x.c0, v.keys, d, path, now, rand, rx, w, x.m, c, failed, x.f),
        run_inputs(v.keys, d, path, now, rand, rx, w, x.m, failed),
        conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(x.c0)),
        rx.packets.len() > 0 && p == rx.packets[0] || rx.packets.len() == 0 && (rx.error matches Some((_, h)) && p == h),
        v.h3s.conn == x.c0,
        v.keys.len() == 3 && v.keys[2] is None,
        v.kp is None,
        rx_ready(v),
        largest3(x.c0) == seq![None::<u64>, None, None],
        v.log.len() == 1,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        tp_logged(x.c0, v.log),
        // the connection is the datagram's, newborn
        v.keys == born_keys(d),
        got_places(v.log) == Seq::<nat>::empty(),
        crate::cids::initial_od(d) == Some(p.dcid),
    ensures
        born_walked(c, b, d),
        conn_ran(x.c0.ld, c, v.log, b),
        x.c0.v_phase_spec() is Open,
        x.c0.streams.streams is None,
        conn_cut(x.c0, c, v.log, b),
        acts_ok(v.tls.cfg, v.tls.tp, b),
        odcid_of(b) == odcid_of(v.log),
        rx_ext(v.log, b, d),
        first_entry(b, p.dcid),
        rest_logged(None, None, c, v.log, b),
        scid_of(b) == p.scid && c.v_client_scid_spec() == p.scid,
        conn_rx_run(x.c0, c, got_frames(b, 1)),
        taken_same(c, b),
        c.v_phase_spec() is Closing ==> (c.v_close_spec() matches Some((app, y, w)) && !app && w.len() == 0 && reason_in(x.c0.v_out_log(), v.log, b, y)
            && closed_told(c, v.log, b, y)),
{
    lemma_run_gate(x.c0, v.keys, d, path, now, rand, tp, p, rx, w, x.m, c, failed, x.f);
    lemma_run_said(v, c, d, path, now, rand, rx, w, x.m, failed, x.f);
    let ks = v.keys;
    assert(walk_said(v, ks, w, rx, None) && keys_from(v, ks));
    let (b, q) = lemma_run_entries(v, c, d, path, now, rand, x, rx, w, failed);
    lemma_run_born(x.c0, x.m, c, d, path, now, rand, tp, p, x.f, rx, w, failed, b);
    lemma_run_concluded(v, x.c0, c, d, b, path, p, rx.packets, rx.error, dgram_gen(v, d));
    b
}

/// A new connection holds its Initial keys (by itself: the key derivation is large in a caller's context).
proof fn lemma_born_initial(d: Seq<u8>)
    ensures
        born_keys(d)[0] is Some,
{
    reveal(born_keys);
}

/// The log of `accept_run`, from the glue `v` around the connection just accepted.
#[verifier::spinoff_prover]
proof fn lemma_run_log(v: SpecQuicServer, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    x: AcceptPath, p: SpecPlain) -> (b: Seq<TlsCall>)
    requires
        accept_run(v.keys, c, d, path, now, rand, tp, x, p),
        v.h3s.conn == x.c0,
        v.keys.len() == 3 && v.keys[2] is None,
        v.kp is None,
        rx_ready(v),
        largest3(x.c0) == seq![None::<u64>, None, None],
        v.log.len() == 1,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        tp_logged(x.c0, v.log),
        v.keys == born_keys(d),
        got_places(v.log) == Seq::<nat>::empty(),
        crate::cids::initial_od(d) == Some(p.dcid),
    ensures
        born_walked(c, b, d),
        conn_ran(x.c0.ld, c, v.log, b),
        x.c0.v_phase_spec() is Open,
        x.c0.streams.streams is None,
        conn_cut(x.c0, c, v.log, b),
        acts_ok(v.tls.cfg, v.tls.tp, b),
        odcid_of(b) == odcid_of(v.log),
        rx_ext(v.log, b, d),
        first_entry(b, p.dcid),
        rest_logged(None, None, c, v.log, b),
        scid_of(b) == p.scid && c.v_client_scid_spec() == p.scid,
        conn_rx_run(x.c0, c, got_frames(b, 1)),
        taken_same(c, b),
        c.v_phase_spec() is Closing ==> (c.v_close_spec() matches Some((app, y, w)) && !app && w.len() == 0 && reason_in(x.c0.v_out_log(), v.log, b, y)
            && closed_told(c, v.log, b, y)),
{
    lemma_born_initial(d);
    let (rx, w, failed) = lemma_run_opened(v.keys, c, d, path, now, rand, tp, x, p);
    lemma_run_walked_log(v, c, d, path, now, rand, tp, x, p, rx, w, failed)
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
    let (x, p) = lemma_accept_walk(n.keys, c, d, path, now, rand, tp);
    let od = crate::cids::initial_od(d)->Some_0;
    assert(crate::cids::initial_od(d) == Some(od) && n.keys[0] == Some(crate::keys::rfc_initial_keys(od))) by {
        reveal(crate::api_spec::qs_step::accept_keys_ok);
    }
    lemma_run_ready(n, od, d, path, now, rand, tp, x, p);
    lemma_acts_born(n.tls.cfg, n.tls.tp, od);
    assert(born(n, x.c0, od).keys =~= born_keys(d)) by {
        reveal(born_keys);
    }
    assert(got_places(born(n, x.c0, od).log) =~= Seq::<nat>::empty()) by {
        reveal_with_fuel(got_places, 2);
    }
    assert(crate::cids::initial_od(d) == Some(p.dcid)) by {
        lemma_run_accepted(n.keys, c, d, path, now, rand, tp, x, p);
    }
    let b = lemma_run_log(born(n, x.c0, od), c, d, path, now, rand, tp, x, p);
    lemma_accept_streams(x.c0, c, d, od, b);
    lemma_born_logged(n, x.c0, od, d, b);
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
        o.h3s.conn.v_phase_spec() is Open && n.h3s.conn.v_phase_spec() is Draining ==> n.h3s.conn.v_close_spec() is None,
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
