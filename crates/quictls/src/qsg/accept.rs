//! `accept` (legacy `accept_b` over `S` and `T`): the client Initial's DCID gives the Initial keys, `accept_datagram`
//! makes the connection (`H3ServerApi::accept`), TLS starts on the connection's own transport parameters, TLS's
//! first step runs on the datagram's CRYPTO bytes, then `settle`.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_order::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_keyed::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_taken::*;
use super::logrx::*;
#[allow(unused_imports)]
use quic::api::p4d::{H3sKpApi};
#[cfg(verus_keep_ghost)]
use quic::api::p4d::opt_kp_wf;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[allow(unused_imports)]
use super::kp::*;

use super::apply::*;
use super::cost::*;
use super::events::*;
use super::feed::*;
use super::inv::*;
use super::pipe::*;
#[cfg(verus_keep_ghost)]
use super::receive::lemma_settle_mono;
use super::settle::*;
use super::tls_step::*;
use super::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::SpecRand;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_rand, x_qs_accept, x_qs_bytes};
use crate::keys::initial_keys_b;
#[cfg(verus_keep_ghost)]
use crate::keys::x_initial_keys;
use crate::glue::{Rand, TlsCall, MAX_FEED};
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use core::marker::PhantomData;
use quic::aead::{KeyPair, SpecKeyPair, MAX_UDP_PAYLOAD};
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_events::lemma_events_on_datagram;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_accept;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::*;
use quic::codes::MAX_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::crypto_count::{lemma_open_datagram_crypto, lemma_open_datagram_load};
use quic::crypto_stream::MAX_CRYPTO_BUFFER;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::header::initial_dcid;
#[cfg(verus_keep_ghost)]
use quic::pipeline::rx_keys;
#[cfg(verus_keep_ghost)]
use quic::api_spec::crypto_log::SpecTlsOut;
#[cfg(verus_keep_ghost)]
use quic::tp::{rfc_transport_params, SpecTp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::open_kinds::lemma_open_datagram_kinds;
#[cfg(verus_keep_ghost)]
use quic::protect::rfc_open_datagram;
#[cfg(verus_keep_ghost)]
use quic::recv_stream::event_views;
use quic::tp::{serialize_server_params_c, TransportParams, MAX_SERVER_TP_LEN};
#[cfg(verus_keep_ghost)]
use quic::tp::x_tp_ser;
use tls::config::ServerConfig;
use tls::flight::Level;
use tls::hs_exec::EV_CAP;
use tls::api::TLS_SEND_MAX;
use quic::h3_server_api::*;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;
#[cfg(verus_keep_ghost)]
use crate::keys::A_INITIAL;
#[cfg(verus_keep_ghost)]
use crate::cids::{accept_rx, lemma_accept_by};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_keyed::hs_none_kept;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_open_next, open_next_kp, pass_at, pass_due, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_pass;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::open_kinds::kinds_keyed;
#[cfg(verus_keep_ghost)]
use quic::streams::ev_pushed;
#[cfg(verus_keep_ghost)]
use quic::header::rfc_header;
#[cfg(verus_keep_ghost)]
use quic::protect::rfc_open;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::lemma_pass_moved;

verus! {

/// What the passes over the accepting datagram up to `off` took into the fresh connection `o`, which made `m`: CRYPTO positions and
/// events at most `off`'s bytes, and with no Handshake keys nothing of that space nor the handshake's completion.
pub open spec fn read_upto(m: SpecConn, o: SpecConn, off: nat, keys: Seq<Option<SpecKeyPair>>) -> bool {
    &&& m.v_crypto_kept_g(o, off)
    &&& m.live.complete == o.live.complete
    &&& ev_load(m) <= off
    &&& keys[1] is None ==> quiet_kept(m, o) && hs_none_kept(m, o)
}

/// `v_crypto_kept_g` composes, the growths adding up.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_g_add(c2: SpecConn, c1: SpecConn, c0: SpecConn, g1: nat, g2: nat)
    requires
        c1.v_crypto_kept_g(c0, g1),
        c2.v_crypto_kept_g(c1, g2),
    ensures
        c2.v_crypto_kept_g(c0, g1 + g2),
{
    lemma_kept_g_mono(c1, c0, g1, g1);
    lemma_unfold_v_tp_same(c2, c0);
    lemma_unfold_v_tp_same(c2, c1);
    lemma_unfold_v_tp_same(c1, c0);
    lemma_unfold_v_crypto_kept_g(c2, c1, g2);
    lemma_unfold_v_crypto_kept_bg(c2, c1, None, g2);
    lemma_unfold_v_crypto_recv_kept(c2, c1, None, g2);
    lemma_unfold_v_crypto_kept_g(c1, c0, g1);
    lemma_unfold_v_crypto_kept_bg(c1, c0, None, g1);
    lemma_unfold_v_crypto_recv_kept(c1, c0, None, g1);
    lemma_unfold_v_crypto_kept_g(c2, c0, g1 + g2);
    lemma_unfold_v_crypto_kept_bg(c2, c0, None, g1 + g2);
    lemma_unfold_v_crypto_recv_kept(c2, c0, None, g1 + g2);
    lemma_unfold_v_written_same(c2, c1);
    lemma_unfold_v_written_same(c1, c0);
    lemma_unfold_v_written_same(c2, c0);
    lemma_unfold_v_frames_kept_in(c2, c1);
    lemma_unfold_v_frames_kept_in(c1, c0);
    lemma_unfold_v_frames_kept_in(c2, c0);
    lemma_unfold_v_frames_same(c2, c1);
    lemma_unfold_v_frames_same(c1, c0);
    lemma_unfold_v_frames_same(c2, c0);
    let (a, b, c) = (c0.crypto, c1.crypto, c2.crypto);
    quic::reassembly::lemma_grown_trans(a.crx_i.history(), b.crx_i.history(), c.crx_i.history());
    quic::reassembly::lemma_grown_trans(a.crx_h.history(), b.crx_h.history(), c.crx_h.history());
    quic::reassembly::lemma_grown_trans(a.crx_1.history(), b.crx_1.history(), c.crx_1.history());
}

/// The quiet facts across one more step, which did not reopen the connection.
proof fn lemma_quiet_add(c2: SpecConn, c1: SpecConn, c0: SpecConn, g: nat)
    requires
        quiet_kept(c1, c0),
        hs_none_kept(c1, c0),
        quiet_kept(c2, c1),
        hs_none_kept(c2, c1),
        c2.v_crypto_kept_g(c1, g),
    ensures
        quiet_kept(c2, c0),
        hs_none_kept(c2, c0),
{
    lemma_unfold_v_crypto_kept_g(c2, c1, g);
    lemma_unfold_v_crypto_kept_bg(c2, c1, None, g);
    lemma_unfold_v_crypto_recv_kept(c2, c1, None, g);
    lemma_unfold_v_phase_spec(c1);
    lemma_unfold_v_phase_spec(c2);
    lemma_unfold_v_live(c1, PacketKind::Initial);
    lemma_unfold_v_live(c2, PacketKind::Initial);
    lemma_unfold_v_live(c1, PacketKind::Handshake);
    lemma_unfold_v_live(c2, PacketKind::Handshake);
}

/// What one pass over a datagram takes into the connection.
#[verifier::spinoff_prover]
proof fn lemma_pass_took(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<quic::datagram::SpecPlain>,
    error: Option<(u64, quic::datagram::SpecPlain)>, now: u64, rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(a, b, path, len, ps, error, now, rand, first),
    ensures
        b.v_crypto_kept_g(a, quic::crypto_count::plains_crypto(ps)),
        ev_load(b) <= ev_load(a) + quic::crypto_count::plains_load(ps),
        b.live.complete == a.live.complete,
        b.v_live(PacketKind::OneRtt) == a.v_live(PacketKind::OneRtt),
        quic::api_spec::crypto_log::hs_moved_by(a, b, ps),
{
    lemma_pass_moved(a, b, path, len, ps, error, now, rand, first);
    lemma_unfold_v_live(a, PacketKind::OneRtt);
    lemma_unfold_v_live(b, PacketKind::OneRtt);
    lemma_unfold_v_events_spec(a);
    lemma_unfold_v_events_spec(b);
    quic::streams::lemma_events_load_cat(event_views(a.streams.events), ev_pushed(a.streams.events, b.streams.events));
}

/// `on_datagram`'s pass, up to the first packet in error.
#[verifier::spinoff_prover]
proof fn lemma_accept_first_pass(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, o: SpecConn, m: SpecConn)
    requires
        quic::api_spec::conn_step::conn_step_on_datagram(o, m, path, d.len() as usize, accept_rx(d, keys).packets, accept_rx(d, keys).error,
            now, rand),
        keys.len() == 3,
        d.len() <= MAX_UDP_PAYLOAD,
        ev_load(o) == 0,
    ensures
        accept_rx(d, keys).end <= d.len(),
        read_upto(m, o, accept_rx(d, keys).end, rx_keys(keys, false)),
{
    hide(rfc_open_datagram);
    hide(conn_step_pass);
    let ks = rx_keys(keys, false);
    let none3 = seq![None::<u64>, None, None];
    let rx = accept_rx(d, keys);
    quic::api_spec::passes::lemma_first_none(d, ks, none3);
    lemma_pass_took(o, m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    lemma_kept_g_mono(m, o, quic::crypto_count::plains_crypto(rx.packets), rx.end);
    if ks[1] is None {
        lemma_open_datagram_kinds(d, ks, none3);
        lemma_quiet_moved(m, o, rx.packets, ks);
    }
}

/// One further pass: the packet at `off`, or its error.
#[verifier::spinoff_prover]
proof fn lemma_accept_pass(o: SpecConn, w: PassCx, a: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, b: SpecConn)
    requires
        pass_at(w, a, off, kp, f, b),
        read_upto(a, o, off, w.keys),
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        read_upto(b, o, open_next_kp(w, off, kp, f).4, w.keys),
{
    hide(open_next_kp);
    hide(conn_inv);
    hide(conn_step_pass);
    lemma_open_next(w, off, kp, f);
    lemma_next_kinds(w, off, kp, f);
    let r = open_next_kp(w, off, kp, f);
    let g = quic::crypto_count::plains_crypto(r.0);
    let took = (r.4 - off) as nat;
    lemma_pass_took(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    lemma_kept_g_mono(b, a, g, took);
    lemma_kept_g_add(b, a, o, off, took);
    if w.keys[1] is None {
        lemma_quiet_moved(b, a, r.0, w.keys);
        lemma_quiet_add(b, a, o, took);
    }
}

/// A packet `rfc_unprotect_kp` opens is of a space with a key.
#[verifier::spinoff_prover]
proof fn lemma_unprotect_keyed(b: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    ensures
        rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).0 matches Ok((Some(p), _)) ==> keys[quic::conn::space_idx(p.kind)] is Some,
{
}

/// The packet of a further pass is of a space with a key.
#[verifier::spinoff_prover]
proof fn lemma_next_kinds(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    ensures
        kinds_keyed(open_next_kp(w, off, kp, f).0, w.keys),
{
    hide(rfc_unprotect_kp);
    lemma_unprotect_keyed(w.d.skip(off as int), w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
}

/// The passes behind the first, to the datagram's end.
#[verifier::spinoff_prover]
proof fn lemma_accept_read(o: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        read_upto(m, o, off, w.keys),
        off <= w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        read_upto(n, o, w.d.len(), w.keys),
    decreases w.d.len() - off,
{
    hide(open_next_kp);
    hide(conn_step_pass);
    hide(conn_inv);
    if !pass_due(w, m, off, kp, f) {
        lemma_kept_g_mono(m, o, off, w.d.len());
    } else {
        lemma_open_next(w, off, kp, f);
        let r = open_next_kp(w, off, kp, f);
        if r.0.len() == 0 && r.1 is None {
            lemma_kept_g_mono(m, o, off, r.4);
            lemma_accept_read(o, w, m, r.4, r.2, r.3, n, kp1, f1);
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            lemma_accept_pass(o, w, m, off, kp, f, b);
            lemma_accept_read(o, w, b, r.4, r.2, r.3, n, kp1, f1);
        }
    }
}

/// `accept_datagram`'s step (`accept_datagram_step`): a datagram within a UDP payload (some packet or error opened),
/// a fresh connection (no transport parameters, nothing read, no CRYPTO position, no event) that took the datagram's
/// CRYPTO frames and events, each at most its bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_pipe(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    tp: TransportParams,
    keys: Seq<Option<SpecKeyPair>>,
    c: SpecConn,
)
    requires
        accept_datagram_step(d, path, now, rand, tp, keys, Some(c)),
        keys.len() == 3,
    ensures
        d.len() <= MAX_UDP_PAYLOAD,
        forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= d.len(),
        forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= d.len(),
        ev_load(c) <= d.len(),
        c.v_crypto_written_spec(PacketKind::Initial) == Seq::<u8>::empty(),
        c.v_crypto_written_spec(PacketKind::Handshake) == Seq::<u8>::empty(),
        !c.v_live(PacketKind::OneRtt),
        !c.v_peer_tp_known_spec(),
        c.v_phase_spec() is Open ==> c.v_crypto_base_spec(PacketKind::OneRtt) == 0,
        c.v_tls_left_spec() >= quic::send_stream::CRYPTO_SEND_CAP,
        c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial) == 0,
        c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake)
            == 0,
        c.v_tls_out() == SpecTlsOut::none(c.v_tls_out().key),
        keys.len() == 3 && keys[1] is None && c.v_phase_spec() is Open ==> hs_quiet(c),
        keys.len() == 3 && keys[1] is None && sends(c) ==> c.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty(),
        keys.len() == 3 && keys[1] is None && sends(c) && c.v_live(PacketKind::Handshake) ==> c.v_live(PacketKind::Initial),
{
    // The header and packet parses stay atoms: the lemmas below state what this proof uses of them.
    hide(rfc_open_datagram);
    hide(quic::header::rfc_long_header);
    hide(quic::api_spec::conn_step::conn_step_on_datagram);
    hide(passes);
    hide(conn_inv);
    reveal(accept_datagram_step);
    let x = lemma_accept_by(d, path, now, rand, tp, keys, c);
    let c0 = x.c0;
    let ks = rx_keys(keys, false);
    let none3 = seq![None::<u64>, None, None];
    let rx = rfc_open_datagram(d, ks, none3);
    lemma_open_datagram_crypto(d, ks, none3);
    lemma_open_datagram_load(d, ks, none3);
    let p = if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 };
    reveal(conn_step_accept);
    assert(conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(c0)));
    lemma_fresh_zero(c0);
    lemma_accept_first_pass(d, path, now, rand, keys, c0, x.m);
    let w = accept_cx(d, path, now, rand, keys, x.nn);
    assert(w.keys =~= ks);
    lemma_accept_read(c0, w, x.m, rx.end, None, accept_failed(d, keys), c, x.kp, x.f);
    lemma_kept_g_elim(c, c0, d.len());
    lemma_unfold_v_crypto_kept_g(c, c0, d.len());
    lemma_unfold_v_crypto_kept_bg(c, c0, None, d.len());
    lemma_unfold_v_written_same(c, c0);
    lemma_unfold_v_live(c, PacketKind::OneRtt);
    lemma_unfold_v_live(c0, PacketKind::OneRtt);
    assert forall|k: PacketKind| c.v_crypto_written_spec(k) == #[trigger] c0.v_crypto_written_spec(k) by {
        lemma_unfold_v_crypto_written_spec(c, k);
        lemma_unfold_v_crypto_written_spec(c0, k);
    }
    assert(c0.v_crypto_written_spec(PacketKind::Initial) == Seq::<u8>::empty());
    assert(c0.v_crypto_written_spec(PacketKind::Handshake) == Seq::<u8>::empty());
    super::rx::lemma_rx_kept_g(c, c0, d.len());
    lemma_unfold_v_tls_out(c0);
    if keys.len() == 3 && keys[1] is None {
        lemma_unfold_v_recv(c0, PacketKind::Handshake);
        lemma_unfold_v_live(c0, PacketKind::Initial);
    }
}

/// A fresh connection (no backlog, no event) holds and loads no CRYPTO byte and no event byte.
#[verifier::spinoff_prover]
pub proof fn lemma_fresh_zero(c0: SpecConn)
    requires
        c0.v_crypto_backlog() == 0,
        c0.v_events_spec().len() == 0,
    ensures
        forall|k: PacketKind| #[trigger] c0.v_crypto_held(k) == 0,
        forall|k: PacketKind| #[trigger] c0.v_crypto_load(k) == 0,
        ev_load(c0) == 0,
{
    lemma_unfold_v_events_spec(c0);
    assert(event_views(c0.v_events_spec()) =~= Seq::<quic::recv_stream::SpecStreamEvent>::empty());
    lemma_unfold_v_crypto_backlog(c0);
    quic::crypto_stream::lemma_backlog3(c0.crypto.crx_i, c0.crypto.crx_h, c0.crypto.crx_1);
    assert forall|k: PacketKind| #[trigger] c0.v_crypto_held(k) == 0 by {
        lemma_unfold_v_crypto_held(c0, k);
        lemma_unfold_v_crx_spec(c0, k);
    }
    assert forall|k: PacketKind| #[trigger] c0.v_crypto_load(k) == 0 by {
        lemma_unfold_v_crypto_load(c0, k);
        lemma_unfold_v_crx_spec(c0, k);
        c0.v_crx_spec(k).lemma_load();
    }
}

/// The glue's state around a fresh connection (`accept_fresh`) keeps `qsg_core_ok`.
pub proof fn lemma_fresh_core(v: SpecQuicServer)
    requires
        v.level is Initial,
        v.init_end == 0,
        v.fed_i == 0,
        v.fed_h == 0,
        v.stash is None,
        v.log == Seq::<TlsCall>::empty(),
        !v.h3s.conn.v_peer_tp_known_spec(),
        v.h3s.conn.v_tls_left_spec() >= quic::send_stream::CRYPTO_SEND_CAP,
        !v.h3s.conn.v_live(PacketKind::OneRtt),
        v.tls.hs == tls::whole::hs_start(),
        v.h3s.conn.v_crypto_written_spec(PacketKind::Initial) == Seq::<u8>::empty(),
        v.h3s.conn.v_crypto_written_spec(PacketKind::Handshake) == Seq::<u8>::empty(),
        v.tls.hs.phase is Start,
        v.tls.wire == tls::rfc8446::wire_start(),
        rfc_transport_params(v.tls.tp, false) == Ok::<SpecTp, u64>(v.h3s.conn.hs.local_tp@),
        v.h3s.conn.v_tls_out() == SpecTlsOut::none(v.h3s.conn.v_tls_out().key),
        v.h3s.conn.v_phase_spec() is Open ==> hs_quiet(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open ==> v.h3s.conn.v_crypto_base_spec(PacketKind::OneRtt) == 0,
        v.h3s.conn.v_phase_spec() is Open && v.h3s.conn.v_live(PacketKind::Initial) ==> v.h3s.conn.v_crypto_base_spec(
            PacketKind::Initial,
        ) == 0,
        v.h3s.conn.v_phase_spec() is Open && v.h3s.conn.v_live(PacketKind::Handshake)
            ==> v.h3s.conn.v_crypto_base_spec(PacketKind::Handshake) == 0,
    ensures
        qsg_core_ok(v),
        ended_ok(v),
        ended_hs(v),
{
    crate::api_spec::qs_tls::lemma_told_start(v);
    reveal(ended_ok);
    reveal(ended_hs);
    reveal(qsg_log_ok);
    reveal(unkeyed_ok);
    reveal(installed);
    reveal(qsg_new_data_ok);
    reveal(qsg_init_ok);
    reveal(qsg_fed_ok);
    reveal(qsg_phase_ok);
    reveal(qsg_send_ok);
    reveal(qsg_known_ok);
    reveal(qsg_done_ok);
    reveal(super::rx::qsg_rx_ok);
    reveal(super::out::qsg_out_ok);
    reveal(super::out::qsg_out_open);
    reveal(super::out::qsg_tp_ok);
    reveal(crate::api_spec::qs_keyed::wrote_ok);
    lemma_unfold_v_peer_tp_known_spec(v.h3s.conn);
}

/// `accept`'s charge past the connection: its parameters' getter and encoding, TLS's start, TLS's first step and
/// `settle`.
pub open spec fn x_accept_run(d: nat) -> nat {
    x_fresh() + x_tls_step(d) + x_settle(d)
}

/// `fresh_server`'s part of it.
pub open spec fn x_fresh() -> nat {
    k_h3s() + (MAX_SERVER_TP_LEN + 1) as nat + x_tp_ser() + tls::api::x_tls_new(MAX_SERVER_TP_LEN as nat)
}

/// `accept`'s ledger (ruling QSG-R2): the connection (`x_h3s_accept`) and the rest, or a refusal's empty events.
pub proof fn lemma_ledger_accept(d: nat)
    requires
        d <= MAX_UDP_PAYLOAD,
    ensures
        x_initial_keys(MAX_CID_LEN as nat) + x_h3s_accept(d) + quic::protect::x_open_datagram(d) + x_accept_run(d) + 1
            + (d + 24) <= x_qs_accept(d),
{
    lemma_cost_floor(0, d, 0);
    lemma_h3s_cost_values();
    lemma_qs_cost_values();
    tls::api::lemma_tls_cost_values();
    assert(tls::hs_exec::EV_CAP == 6);
    assert(tls::api::c_tls_byte() * (d + 1) == 0x200 * d + 0x200);
    assert(tls::api::c_tls_byte() * (MAX_SERVER_TP_LEN as nat + 1) == 0x200 * 197);
    assert(u_ev() == 0x30_0000 + 3 * k_h3s() + 0x2000);
    assert(x_apply(EV_CAP as nat, TLS_SEND_MAX as nat) == 0x107b719000);
    assert(x_apply(EV_CAP as nat, 0) == 0xbd19000);
    assert(x_feed(Level::Initial, d) == 0x1089c8b3c8 + 0x100800 * d);
    assert(x_feed(Level::Handshake, d) == 0x1a28b3c8 + 0x100800 * d);
    assert((d + 1) * k_h3s() == 0x819000 * d + 0x819000);
    assert(x_settle(d) == 0x403aaf000 + 0x919000 * d);
}

/// TLS's start costs more with more transport-parameter bytes.
pub proof fn lemma_tls_new_mono(a: nat, c: nat)
    requires
        a <= c,
    ensures
        tls::api::x_tls_new(a) <= tls::api::x_tls_new(c),
{
    assert(tls::api::c_tls_byte() * (a + 1) <= tls::api::c_tls_byte() * (c + 1)) by (nonlinear_arith)
        requires
            a <= c,
    ;
}

/// A refused datagram: the connection's attempt and the empty events.
pub proof fn lemma_ledger_accept_refused(d: nat)
    ensures
        x_initial_keys(MAX_CID_LEN as nat) + x_h3s_accept(d) + quic::protect::x_open_datagram(d) + 1 + (d + 24)
            <= x_qs_accept(d),
{
    lemma_cost_floor(0, d, 0);
    lemma_h3s_cost_values();
    lemma_qs_cost_values();
}

/// The slots `initial_slots` fills are `accept_keys`.
#[verifier::spinoff_prover]
proof fn lemma_accept_keys(d: Seq<u8>, dcid: Seq<u8>, k: Seq<Option<SpecKeyPair>>)
    requires
        quic::header::rfc_long_header(d) matches Some(
            quic::header::SpecHeader::Long { ty: quic::header::LongType::Initial, dcid: x, .. },
        ) && x == dcid,
        k.len() == 3 && k[0] == Some(crate::keys::rfc_initial_keys(dcid)) && k[1] is None && k[2] is None,
    ensures
        k == accept_keys(d),
        accept_keys_ok(d, k),
{
    hide(quic::header::rfc_long_header);
    hide(crate::keys::rfc_initial_keys);
    reveal(accept_keys);
    reveal(accept_keys_ok);
    let a = accept_keys(d);
    assert(a.len() == 3 && a[0] == k[0] && a[1] == k[1] && a[2] == k[2]);
    assert(k =~= a);
}

/// A refused datagram's outcome: no connection, for a reason `allowed_accept_err` gives, no event.
pub proof fn lemma_refused_ok(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams)
    requires
        allowed_accept_err(d, tp, accept_keys(d)),
    ensures
        accepted_ok(d, path, now, r, tp, None, Seq::<AppEvent>::empty()),
{
    reveal(accepted_ok);
}

/// Refused at the header: `d` begins with no Initial.
#[verifier::spinoff_prover]
proof fn lemma_refused_header(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams)
    requires
        !(quic::header::rfc_long_header(d) matches Some(
            quic::header::SpecHeader::Long { ty: quic::header::LongType::Initial, .. },
        )),
    ensures
        accepted_ok(d, path, now, r, tp, None, Seq::<AppEvent>::empty()),
{
    reveal(allowed_accept_err);
    lemma_refused_ok(d, path, now, r, tp);
}

/// Refused by the connection's `accept_datagram`.
#[verifier::spinoff_prover]
proof fn lemma_refused_step(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams)
    requires
        accept_datagram_step(d, path, now, r.conn, tp, accept_keys(d), None),
    ensures
        accepted_ok(d, path, now, r, tp, None, Seq::<AppEvent>::empty()),
{
    reveal(accept_datagram_step);
    lemma_refused_ok(d, path, now, r, tp);
}

/// An accepted connection's outcome, from its witness.
pub proof fn lemma_accepted_ok(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    tp: TransportParams,
    q: SpecQuicServer,
    ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>,
    c: SpecConn,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
)
    requires
        qs_ensures_accept(d, path, now, r, tp, Seq::empty(), ev, Some(q)),
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2),
        ev.len() <= quic::h3_server_api::h3s_pump_ev_cap(),
        quic::h3_server_api::h3s_held_ok(q.h3s),
        crate::api_spec::qs_tls::ran_ok(q.log, q.tls),
        crate::api_spec::tls_broke::unbroken(q),
        crate::api_spec::qs_credit::few_told(q),
        crate::api_spec::qs_link::rx_pkts(q.v_conn_spec()) == crate::api_spec::qs_acts::got_pkts(q.log),
        crate::api_spec::qs_view::peer_told(q.h3s.conn, q.tls),
        quic::conn::conn_ld_ok(q.h3s.conn),
        crate::api_spec::qs_gone::gone_told(q),
        quic::api_spec::conn_fed::trs_lawful(q.v_conn_spec()),
        q.v_conn_spec().v_phase_spec() is Open ==> quic::api_spec::conn_fed::hs_validated(q.v_conn_spec()),
    ensures
        accepted_ok(d, path, now, r, tp, Some(q), ev),
{
    lemma_accept_tls(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_accept_heard(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accepted_ok);
}

/// The accepting datagram's failures are at most its bytes.
pub proof fn lemma_accept_failed_le(d: Seq<u8>, k: Seq<Option<SpecKeyPair>>)
    ensures
        accept_failed(d, k) <= d.len(),
{
    hide(rfc_open_datagram_kp);
    reveal(accept_failed);
    lemma_rx_moved(d, rx_keys(k, false), None, 0, seq![None, None, None], k[0]->Some_0, 0, 0);
}

/// What a just accepted connection holds for the glue: its datagram's CRYPTO bytes (at most `n`), and no trace of TLS.
#[verifier::opaque]
pub open spec fn conn_fresh(c: SpecConn, n: nat) -> bool {
    &&& forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= n
    &&& forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= n
    &&& ev_load(c) <= n
    &&& c.v_crypto_written_spec(PacketKind::Initial) == Seq::<u8>::empty()
    &&& c.v_crypto_written_spec(PacketKind::Handshake) == Seq::<u8>::empty()
    &&& !c.v_live(PacketKind::OneRtt)
    &&& !c.v_peer_tp_known_spec()
    &&& c.v_tls_out() == SpecTlsOut::none(c.v_tls_out().key)
    &&& c.v_phase_spec() is Open ==> hs_quiet(c)
    &&& sends(c) ==> c.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty()
    // no Handshake packet opened, so the Initial space is still there (RFC 9001 §4.9.1)
    &&& sends(c) && c.v_live(PacketKind::Handshake) ==> c.v_live(PacketKind::Initial)
    &&& c.v_phase_spec() is Open ==> c.v_crypto_base_spec(PacketKind::OneRtt) == 0
    &&& c.v_tls_left_spec() >= quic::send_stream::CRYPTO_SEND_CAP
    &&& c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial) == 0
    &&& c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake) == 0
}

/// `first_step` from `fresh_server`'s and `tls_step`'s ensures, and what `settle` may cost after it.
proof fn lemma_first_step(c: SpecConn, k: Seq<Option<SpecKeyPair>>, failed: nat, s1: SpecQuicServer, s2: SpecQuicServer,
    now: u64, r: SpecRand, d: Seq<u8>)
    requires
        conn_fresh(c, d.len()),
        born_logged(s1, d),
        crate::api_spec::tls_broke::born_clean(s1),
        accept_fresh(s1, c),
        s1.keys == k && k.len() == 3,
        s1.kp is None && s1.sec is None && s1.failed_lh == failed,
        qs_ensures_tls_step(s1, s2, now, r, d.len()),
        s2.stash == s1.stash,
        kp_pre(s1),
        kp_step(s1, s2),
        crate::api_spec::tls_broke::tls_told(s1, s2),
    ensures
        first_step(c, k, failed, s1, s2, now, r, d),
        kp_pre(s2),
        qs_events(s2) <= d.len(),
        s2.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(s2.h3s.conn),
        v_loads_ok(s2.h3s.conn),
{
    reveal(conn_fresh);
    reveal(first_step);
    lemma_kp_step_pre(s1, s2);
    lemma_ev_fed(s2.h3s.conn, c);
}

/// The connection `accept_kp` gives for `d` under the Initial keys `k`, `failed` of its packets not opened.
#[verifier::opaque]
pub open spec fn conn_from(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, failed: nat) -> bool {
    &&& k.len() == 3 && k[1] is None && k[2] is None
    &&& k == accept_keys(d)
    &&& accept_keys_ok(d, k)
    &&& accept_datagram_step(d, path, now, rand, tp, k, Some(c))
    // the failures counted over all the passes (RFC 9001 §6.6)
    &&& accept_counted(d, path, now, rand, tp, k, c, failed)
}

/// What `accept_kp` ensures gives both.
proof fn lemma_conn_fresh(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    keys: Seq<Option<SpecKeyPair>>, c: SpecConn, failed: nat)
    requires
        keys.len() == 3 && keys[1] is None && keys[2] is None,
        keys == accept_keys(d),
        accept_keys_ok(d, keys),
        accept_datagram_step(d, path, now, rand, tp, keys, Some(c)),
        accept_counted(d, path, now, rand, tp, keys, c, failed),
    ensures
        d.len() <= MAX_UDP_PAYLOAD,
        failed <= d.len(),
        conn_fresh(c, d.len()),
        conn_from(d, path, now, rand, tp, keys, c, failed),
{
    lemma_accept_pipe(d, path, now, rand, tp, keys, c);
    quic::api_spec::pipe_step::lemma_accept_counted_le(d, path, now, rand, tp, keys, c, failed);
    reveal(conn_fresh);
    reveal(conn_from);
}

/// What `accept` was given.
pub ghost struct Accepting {
    pub d: Seq<u8>,
    pub path: PathId,
    pub now: u64,
    pub rand: Seq<u8>,
    pub tp: TransportParams,
}

/// The glue around the accepted connection before its log: `lemma_fresh_core` and the key slots.
#[verifier::spinoff_prover]
proof fn lemma_fresh_held(s0: SpecQuicServer, c: SpecConn, n: nat)
    requires
        s0.h3s.conn == c,
        quic::h3_server_api::h3s_fresh(s0.h3s),
        s0.level is Initial && s0.init_end == 0 && s0.fed_i == 0 && s0.fed_h == 0,
        s0.stash is None && s0.kp is None && s0.sec is None,
        s0.log == Seq::<TlsCall>::empty(),
        s0.keys.len() == 3 && s0.keys[0] is Some && s0.keys[1] is None && s0.keys[2] is None,
        s0.tls.hs == tls::whole::hs_start(),
        s0.tls.wire.peer_tp is None,
        s0.tls.wire == tls::rfc8446::wire_start(),
        rfc_transport_params(s0.tls.tp, false) == Ok::<SpecTp, u64>(c.hs.local_tp@),
        conn_fresh(c, n),
        n <= MAX_UDP_PAYLOAD,
    ensures
        qsg_core_ok(s0),
        ended_ok(s0),
        ended_hs(s0),
        kp_held(s0),
        held_ok_plus(c, n),
        v_loads_ok(c),
{
    reveal(conn_fresh);
    lemma_fresh_core(s0);
    lemma_held_start(s0.keys, s0.tls.cfg, s0.tls.tp);
    reveal(crate::api_spec::qs_gen::gen_ok);
    lemma_slots_none(s0);
    assert(keyed(s0)) by {
        reveal(keyed);
        reveal(installed);
    }
    lemma_logged_none(c.v_out_log(), s0.kp);
}

/// `lemma_accept_log` on the connection `conn_from` names.
proof fn lemma_fresh_log(s0: SpecQuicServer, c: SpecConn, failed: nat, x: Accepting) -> (log: Seq<TlsCall>)
    requires
        s0.h3s.conn == c,
        s0.kp is None && s0.sec is None,
        s0.tls.hs == tls::whole::hs_start(),
        s0.tls.wire.peer_tp is None,
        s0.tls.wire == tls::rfc8446::wire_start(),
        conn_from(x.d, x.path, x.now, x.rand, x.tp, s0.keys, c, failed),
        x.d.len() <= MAX_UDP_PAYLOAD,
    ensures
        crate::api_spec::qs_link::link_ok(SpecQuicServer { log, ..s0 }),
        born_logged(SpecQuicServer { log, ..s0 }, x.d),
{
    reveal(conn_from);
    lemma_accept_log(s0, x.d, x.path, x.now, x.rand, x.tp)
}

/// The entries of the accepting datagram keep what the glue knows, and none is a call of TLS.
#[verifier::spinoff_prover]
proof fn lemma_fresh_entries(s0: SpecQuicServer, q: SpecQuicServer, d: Seq<u8>)
    requires
        s0.log == Seq::<TlsCall>::empty(),
        q == (SpecQuicServer { log: q.log, ..s0 }),
        born_logged(q, d),
        qsg_core_ok(s0),
        kp_held(s0),
    ensures
        qsg_core_ok(q),
        kp_held(q),
        forall|i: int| 0 <= i < q.log.len() ==> !is_tls(#[trigger] q.log[i]),
{
    hide(qsg_core_ok);
    hide(kp_held);
    let e = TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 };
    let m = SpecQuicServer { log: seq![e], ..s0 };
    assert(s0.log.push(e) =~= m.log);
    lemma_quiet_one(s0, m, e);
    assert(rx_ext(m.log, q.log, d)) by {
        reveal(born_logged);
    }
    lemma_quiet(m, q, d);
    assert forall|i: int| 0 <= i < q.log.len() implies !is_tls(#[trigger] q.log[i]) by {
        reveal(rx_ext);
        reveal(crate::api_spec::qs_held::log_ext);
        if i >= 1 {
            assert(rx_from(q.log[i], d));
        } else {
            assert(q.log[0] == m.log[0]);
        }
    }
}

/// `accept_fresh`, of the glue with a log that holds no call of TLS.
#[verifier::spinoff_prover]
proof fn lemma_fresh_start(s0: SpecQuicServer, q: SpecQuicServer, c: SpecConn)
    requires
        s0.h3s.conn == c,
        quic::h3_server_api::h3s_fresh(s0.h3s),
        s0.level is Initial && s0.init_end == 0 && s0.fed_i == 0 && s0.fed_h == 0,
        s0.stash is None,
        s0.tls.hs == tls::whole::hs_start(),
        s0.tls.wire.peer_tp is None,
        s0.tls.wire == tls::rfc8446::wire_start(),
        rfc_transport_params(s0.tls.tp, false) == Ok::<SpecTp, u64>(c.hs.local_tp@),
        s0.tls.tp == quic::tp::spec_server_tp_bytes(c.hs.local_tp@),
        rfc_transport_params(s0.tls.tp, false) == Ok::<SpecTp, u64>(c.hs.local_tp@),
        q == (SpecQuicServer { log: q.log, ..s0 }),
        forall|i: int| 0 <= i < q.log.len() ==> !is_tls(#[trigger] q.log[i]),
    ensures
        accept_fresh(q, c),
{
    hide(quic::tp::spec_server_tp_bytes);
    hide(rfc_transport_params);
}

/// What holds of the glue `s0` holds with its log, which has the accepting datagram's entries.
#[verifier::spinoff_prover]
proof fn lemma_fresh_logged(s0: SpecQuicServer, q: SpecQuicServer, c: SpecConn, d: Seq<u8>)
    requires
        s0.h3s.conn == c,
        quic::h3_server_api::h3s_fresh(s0.h3s),
        s0.level is Initial && s0.init_end == 0 && s0.fed_i == 0 && s0.fed_h == 0,
        s0.stash is None && s0.kp is None && s0.sec is None,
        s0.log == Seq::<TlsCall>::empty(),
        s0.failed_lh <= MAX_UDP_PAYLOAD,
        s0.tls.hs == tls::whole::hs_start(),
        s0.tls.wire.peer_tp is None,
        s0.tls.wire == tls::rfc8446::wire_start(),
        rfc_transport_params(s0.tls.tp, false) == Ok::<SpecTp, u64>(c.hs.local_tp@),
        s0.tls.tp == quic::tp::spec_server_tp_bytes(c.hs.local_tp@),
        q == (SpecQuicServer { log: q.log, ..s0 }),
        born_logged(q, d),
        crate::api_spec::qs_link::link_ok(q),
        qsg_core_ok(s0),
        kp_held(s0),
        ended_ok(s0),
        ended_hs(s0),
    ensures
        accept_fresh(q, c),
        qsg_core_ok(q),
        ended_ok(q) && ended_hs(q),
        kp_pre(q),
{
    hide(qsg_core_ok);
    hide(kp_held);
    hide(crate::api_spec::qs_link::link_ok);
    hide(accept_fresh);
    hide(rfc_transport_params);
    hide(quic::tp::spec_server_tp_bytes);
    hide(quic::h3_server_api::h3s_fresh);
    lemma_fresh_entries(s0, q, d);
    lemma_fresh_start(s0, q, c);
    lemma_ended_same(q, s0);
    lemma_ended_hs_same(q, s0);
}

/// A log linked to an open connection has no packet refused.
proof fn lemma_fresh_unrefused(q: SpecQuicServer)
    requires
        crate::api_spec::qs_link::link_ok(q),
    ensures
        q.h3s.conn.v_phase_spec() is Open ==> crate::api_spec::qs_link::none_refused(q.log),
{
    reveal(crate::api_spec::qs_link::taken_same);
}

/// An open connection that holds its invariant judged every frame it took.
proof fn lemma_fresh_clean(v: SpecQuicServer)
    requires
        conn_inv(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open ==> crate::api_spec::qs_link::none_refused(v.log),
    ensures
        crate::api_spec::tls_broke::born_clean(v),
{
    assert(quic::rfc_conn::conn_lawful(v.h3s.conn)) by {
        reveal(quic::rfc_conn::conn_lawful);
    }
    if v.h3s.conn.v_phase_spec() is Open {
        quic::rfc_conn::lemma_lawful_open(v.h3s.conn);
    }
}

/// The glue around the accepted connection, `s0` but for its log, and that log.
#[verifier::spinoff_prover]
proof fn lemma_fresh_server(s0: SpecQuicServer, c: SpecConn, n: nat, failed: nat, x: Accepting) -> (log: Seq<TlsCall>)
    requires
        s0.h3s.conn == c,
        quic::h3_server_api::h3s_fresh(s0.h3s),
        s0.level is Initial && s0.init_end == 0 && s0.fed_i == 0 && s0.fed_h == 0,
        s0.stash is None && s0.kp is None && s0.sec is None,
        s0.log == Seq::<TlsCall>::empty(),
        s0.keys.len() == 3 && s0.keys[0] is Some && s0.keys[1] is None && s0.keys[2] is None,
        s0.tls.hs == tls::whole::hs_start(),
        s0.tls.wire.peer_tp is None,
        s0.tls.wire == tls::rfc8446::wire_start(),
        rfc_transport_params(s0.tls.tp, false) == Ok::<SpecTp, u64>(c.hs.local_tp@),
        s0.tls.tp == quic::tp::spec_server_tp_bytes(c.hs.local_tp@),
        conn_fresh(c, n),
        conn_from(x.d, x.path, x.now, x.rand, x.tp, s0.keys, c, failed),
        n <= MAX_UDP_PAYLOAD,
        failed <= n,
        s0.failed_lh == failed,
        x.d.len() <= MAX_UDP_PAYLOAD,
    ensures
        ({
            let q = SpecQuicServer { log, ..s0 };
            &&& accept_fresh(q, c)
            &&& qsg_core_ok(q)
            &&& ended_ok(q) && ended_hs(q)
            &&& kp_pre(q)
            &&& born_logged(q, x.d)
        }),
        c.v_phase_spec() is Open ==> crate::api_spec::qs_link::none_refused(log),
        held_ok_plus(c, n),
        v_loads_ok(c),
{
    hide(qsg_core_ok);
    hide(kp_held);
    hide(crate::api_spec::qs_link::link_ok);
    hide(accept_fresh);
    hide(rfc_transport_params);
    hide(quic::tp::spec_server_tp_bytes);
    hide(quic::h3_server_api::h3s_fresh);
    hide(held_ok_plus);
    hide(v_loads_ok);
    lemma_fresh_held(s0, c, n);
    let log = lemma_fresh_log(s0, c, failed, x);
    lemma_fresh_unrefused(SpecQuicServer { log, ..s0 });
    lemma_fresh_logged(s0, SpecQuicServer { log, ..s0 }, c, x.d);
    log
}

proof fn lemma_ended_hs_same(q: SpecQuicServer, s0: SpecQuicServer)
    requires
        ended_hs(s0),
        q.h3s == s0.h3s,
        q.tls == s0.tls,
    ensures
        ended_hs(q),
{
    reveal(ended_hs);
}

/// The glue before TLS's first step, `s1`, and after it, `s2`.
#[verifier::opaque]
pub open spec fn first_step(c: SpecConn, k: Seq<Option<SpecKeyPair>>, failed: nat, s1: SpecQuicServer, s2: SpecQuicServer,
    now: u64, r: SpecRand, d: Seq<u8>) -> bool {
    &&& accept_fresh(s1, c)
    &&& s1.keys == k
    &&& s1.kp is None && s1.sec is None && s1.failed_lh == failed
    &&& born_logged(s1, d)
    &&& crate::api_spec::tls_broke::born_clean(s1)
    &&& qs_ensures_tls_step(s1, s2, now, r, d.len())
    &&& s2.stash == s1.stash
    &&& kp_ok(s1)
    &&& kp_step(s1, s2)
    &&& crate::api_spec::tls_broke::tls_told(s1, s2)
}

/// What `born_told` says of the datagram's step, from `conn_from`.
#[verifier::spinoff_prover]
proof fn lemma_told_conn(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, failed: nat)
    requires
        conn_from(d, path, now, rand, tp, k, c, failed),
    ensures
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
{
    reveal(conn_from);
}

/// ... and of TLS's first step, from `first_step`.
#[verifier::spinoff_prover]
proof fn lemma_told_first(c: SpecConn, k: Seq<Option<SpecKeyPair>>, failed: nat, s1: SpecQuicServer, s2: SpecQuicServer,
    now: u64, r: SpecRand, d: Seq<u8>)
    requires
        first_step(c, k, failed, s1, s2, now, r, d),
    ensures
        s1.h3s.conn == c,
        crate::api_spec::tls_broke::born_clean(s1),
        born_logged(s1, d),
        qs_ensures_tls_step(s1, s2, now, r, d.len()),
{
    hide(qs_ensures_tls_step);
    hide(crate::api_spec::tls_broke::born_clean);
    reveal(first_step);
    lemma_fresh_conn(s1, c);
}

/// `born_told` from its parts.
#[verifier::spinoff_prover]
proof fn lemma_born_told(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer,
    ev: Seq<AppEvent>, k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        accept_datagram_step(d, path, now, r.conn, tp, k, Some(c)),
        s1.h3s.conn == c,
        crate::api_spec::tls_broke::born_clean(s1),
        born_logged(s1, d),
        qs_ensures_tls_step(s1, s2, now, r, d.len()),
        qs_ensures_settle(s2, q, Seq::empty(), ev),
        kp_ok(s2),
        kp_step(s2, q),
    ensures
        crate::api_spec::qs_kp::born_told(d, path, now, r, tp, q, ev, k, c, s1, s2),
{
    hide(qs_ensures_tls_step);
    hide(qs_ensures_settle);
    hide(crate::api_spec::tls_broke::born_clean);
    reveal(crate::api_spec::qs_kp::born_told);
    lemma_kp_step_glue(s2, q);
}

proof fn lemma_fresh_conn(s1: SpecQuicServer, c: SpecConn)
    requires
        accept_fresh(s1, c),
    ensures
        s1.h3s.conn == c,
{
}

/// `accepted_ok` from its parts.
proof fn lemma_started(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer,
    ev: Seq<AppEvent>, k: Seq<Option<SpecKeyPair>>, c: SpecConn, failed: nat, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        conn_from(d, path, now, r.conn, tp, k, c, failed),
        first_step(c, k, failed, s1, s2, now, r, d),
        qs_ensures_settle(s2, q, Seq::empty(), ev),
        kp_ok(s2),
        kp_step(s2, q),
        ev.len() <= quic::h3_server_api::h3s_pump_ev_cap(),
        quic::h3_server_api::h3s_held_ok(q.h3s),
        qs_ensures_accept(d, path, now, r, tp, Seq::empty(), ev, Some(q)),
        crate::api_spec::qs_tls::ran_ok(q.log, q.tls),
        crate::api_spec::tls_broke::unbroken(q),
        crate::api_spec::qs_credit::few_told(q),
        crate::api_spec::qs_link::rx_pkts(q.v_conn_spec()) == crate::api_spec::qs_acts::got_pkts(q.log),
        crate::api_spec::qs_view::peer_told(q.h3s.conn, q.tls),
        quic::conn::conn_ld_ok(q.h3s.conn),
        crate::api_spec::qs_gone::gone_told(q),
        quic::api_spec::conn_fed::trs_lawful(q.v_conn_spec()),
        q.v_conn_spec().v_phase_spec() is Open ==> quic::api_spec::conn_fed::hs_validated(q.v_conn_spec()),
    ensures
        accepted_ok(d, path, now, r, tp, Some(q), ev),
{
    reveal(conn_from);
    reveal(first_step);
    lemma_kp_step_glue(s1, s2);
    lemma_kp_step_glue(s2, q);
    assert(crate::api_spec::qs_step::accept_mid(d, path, now, r, tp, q, ev, k, c, s1, s2));
    lemma_told_conn(d, path, now, r.conn, tp, k, c, failed);
    lemma_told_first(c, k, failed, s1, s2, now, r, d);
    lemma_born_told(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    lemma_accepted_ok(d, path, now, r, tp, q, ev, k, c, s1, s2);
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// The connection for the client Initial `d` (`QuicServerApi::accept`; RFC 9000 §7.2, §14.1).
    pub fn accept(
        cfg: &'a ServerConfig,
        d: &[u8],
        path: PathId,
        now: u64,
        r: &Rand,
        tp: &TransportParams,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (res: (Option<Self>, CapVec<AppEvent>))
        requires
            cfg.wf(),
            old(b).n() >= x_qs_accept(d@.len() as nat),
        ensures
            res.1.wf(),
            res.1.cap() <= qs_ev_cap(),
            match res.0 {
                Some(q) => q.wf() && q.view().tls.cfg == cfg@ && accepted_ok(
                    d@,
                    path,
                    now,
                    qs_rand(*r),
                    *tp,
                    Some(q.view()),
                    res.1@,
                ),
                None => accepted_ok(d@, path, now, qs_rand(*r), *tp, None, res.1@),
            },
            old(b).n() - final(b).n() <= x_qs_accept(d@.len() as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_accept(d@.len() as nat),
    {
        proof {
            lemma_ledger_accept_refused(d@.len() as nat);
        }
        let dcid = Self::accept_dcid(d, Tracked(b));
        let mut keys = match Self::first_keys(Ghost(d@), dcid, Tracked(b)) {
            Some(x) => x,
            None => {
                proof {
                    lemma_refused_header(d@, path, now, qs_rand(*r), *tp);
                }
                tick(Tracked(b), 1);
                return (None, CapVec::new(0));
            },
        };
        let (s, failed) = match Self::first_conn(d, path, now, r, tp, &keys, Tracked(b)) {
            Some(x) => x,
            None => {
                forget_pair(&mut keys[0]);
                proof {
                    lemma_refused_step(d@, path, now, qs_rand(*r), *tp);
                }
                tick(Tracked(b), 1);
                return (None, CapVec::new(0));
            },
        };
        proof {
            lemma_ledger_accept(d@.len() as nat);
        }
        let (q, ev) = Self::start_tls(cfg, s, keys, failed, d, now, r, Ghost(path), Ghost(*tp), Tracked(b));
        // the connection holds its own copy
        forget_pair(&mut keys[0]);
        (Some(q), ev)
    }

    /// The header's parse, `c_header(d)`: the Destination Connection ID of the client's first Initial packet.
    fn accept_dcid(d: &[u8], Tracked(b): Tracked<&mut Budget>) -> (dcid: Option<Vec<u8>>)
        requires
            old(b).n() >= d@.len() + 24,
        ensures
            match dcid {
                Some(c) => crate::cids::initial_od(d@) == Some(c@),
                None => crate::cids::initial_od(d@) is None,
            },
            old(b).n() - final(b).n() <= d@.len() + 24,
            final(b).asked() <= old(b).asked() + d@.len(),
    {
        let (dcid, Ghost(w)) = initial_dcid(d);
        proof {
            b.ask(d@.len());
        }
        if d.len() > 0 {
            tick(Tracked(b), 24);
            tick(Tracked(b), d.len() as u64);
        }
        assert(w <= d.len() + 24);
        dcid
    }

    /// The key slots of the connection a client Initial `d` opens: its Destination Connection ID `dcid`'s Initial keys. None if
    /// `d` is no Initial or its connection ID is too long.
    fn first_keys(Ghost(d): Ghost<Seq<u8>>, dcid: Option<Vec<u8>>, Tracked(b): Tracked<&mut Budget>) -> (k: Option<[Option<KeyPair>; 3]>)
        requires
            match dcid {
                Some(c) => crate::cids::initial_od(d) == Some(c@),
                None => crate::cids::initial_od(d) is None,
            },
            old(b).n() >= x_initial_keys(MAX_CID_LEN as nat),
        ensures
            k matches Some(k) ==> k.deep_view().len() == 3 && k.deep_view()[0] is Some && k.deep_view()[1] is None && k.deep_view()[2] is None
                && k.deep_view() == accept_keys(d) && accept_keys_ok(d, k.deep_view()),
            k is None ==> crate::cids::initial_od(d) is None,
            old(b).n() - final(b).n() <= if k is Some {
                x_initial_keys(MAX_CID_LEN as nat)
            } else {
                0
            },
            final(b).asked() <= old(b).asked() + A_INITIAL,
    {
        let dcid = dcid?;
        if dcid.len() > MAX_CID_LEN {
            // `rfc_long_header` has no longer one
            assert(false);
            return None;
        }
        let k = Self::initial_slots(dcid.as_slice(), Tracked(b));
        proof {
            lemma_accept_keys(d, dcid@, k.deep_view());
        }
        Some(k)
    }

    /// The connection for `d` under its Initial keys, and how many of its packets did not open.
    fn first_conn(d: &[u8], path: PathId, now: u64, r: &Rand, tp: &TransportParams, keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>) -> (res: Option<(S, u64)>)
        requires
            keys.deep_view().len() == 3 && keys.deep_view()[0] is Some && keys.deep_view()[1] is None && keys.deep_view()[2] is None,
            keys.deep_view() == accept_keys(d@),
            accept_keys_ok(d@, keys.deep_view()),
            old(b).n() >= x_h3s_accept(d@.len() as nat) + quic::protect::x_open_datagram(d@.len() as nat),
        ensures
            res matches Some((s, n)) ==> {
                &&& s.wf()
                &&& quic::h3_server_api::h3s_fresh(s.view())
                &&& d@.len() <= MAX_UDP_PAYLOAD
                &&& conn_from(d@, path, now, r.conn@, *tp, keys.deep_view(), s.view().conn, n as nat)
                &&& conn_fresh(s.view().conn, d@.len())
                &&& n <= d@.len()
            },
            res is None ==> accept_datagram_step(d@, path, now, r.conn@, *tp, keys.deep_view(), None),
            old(b).n() - final(b).n() <= x_h3s_accept(d@.len() as nat) + quic::protect::x_open_datagram(d@.len() as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_accept(d@.len() as nat),
    {
        let res = S::accept_kp(d, path, now, &r.conn, tp, keys, Tracked(b));
        proof {
            if let Some((s, n)) = &res {
                lemma_conn_fresh(d@, path, now, r.conn@, *tp, keys.deep_view(), s.view().conn, *n as nat);
            }
        }
        res
    }

    /// The key slots of a fresh connection: the Initial keys of `dcid` (`initial_keys_b`), none at the other levels.
    fn initial_slots(dcid: &[u8], Tracked(b): Tracked<&mut Budget>) -> (k: [Option<KeyPair>; 3])
        requires
            dcid@.len() <= MAX_CID_LEN,
            old(b).n() >= x_initial_keys(MAX_CID_LEN as nat),
        ensures
            k.deep_view().len() == 3 && k.deep_view()[1] is None && k.deep_view()[2] is None,
            k.deep_view()[0] == Some(crate::keys::rfc_initial_keys(dcid@)),
            old(b).n() - final(b).n() <= x_initial_keys(MAX_CID_LEN as nat),
            final(b).asked() <= old(b).asked() + A_INITIAL,
    {
        hide(crate::keys::rfc_initial_keys);
        [Some(initial_keys_b(dcid, Tracked(b))), None, None]
    }

    /// The glue around the accepted connection `s`: TLS started on its parameters, nothing fed.
    #[verifier::spinoff_prover]
    fn fresh_server(cfg: &'a ServerConfig, s: S, keys: [Option<KeyPair>; 3], failed: u64, Ghost(n): Ghost<nat>,
        Ghost(c): Ghost<SpecConn>, Ghost(x): Ghost<Accepting>, Tracked(b): Tracked<&mut Budget>) -> (q: Self)
        requires
            cfg.wf(),
            s.wf(),
            s.view().conn == c,
            quic::h3_server_api::h3s_fresh(s.view()),
            keys.deep_view().len() == 3 && keys.deep_view()[0] is Some && keys.deep_view()[1] is None && keys.deep_view()[2] is None,
            n <= MAX_UDP_PAYLOAD,
            failed <= n,
            conn_fresh(c, n),
            conn_from(x.d, x.path, x.now, x.rand, x.tp, keys.deep_view(), c, failed as nat),
            x.d.len() <= MAX_UDP_PAYLOAD,
            old(b).n() >= x_fresh(),
        ensures
            q.s.wf(),
            q.tls.wf(),
            stash_wf(q.stash),
            opt_kp_wf(q.kp),
            q.view().tls.cfg == cfg@,
            accept_fresh(q.view(), c),
            q.view().keys == keys.deep_view(),
            q.view().kp is None && q.view().sec is None && q.view().failed_lh == failed,
            qsg_core_ok(q.view()),
            ended_ok(q.view()) && ended_hs(q.view()),
            kp_pre(q.view()),
            born_logged(q.view(), x.d),
            crate::api_spec::tls_broke::born_clean(q.view()),
            conn_inv(c),
            held_ok_plus(c, n),
            v_loads_ok(c),
            old(b).n() - final(b).n() <= x_fresh(),
            final(b).asked() <= old(b).asked() + MAX_SERVER_TP_LEN + m_tls_new(MAX_SERVER_TP_LEN as nat),
    {
        proof {
            s.lemma_wf();
            lemma_cost_floor(s.mem_len(), 0, 0);
            tls::ask::lemma_octets(MAX_SERVER_TP_LEN as nat);
        }
        let lp = s.local_params(Tracked(b));
        // The buffer's slot writes (ruling R8).
        let mut tpb: CapVec<u8> = CapVec::with_slots_b(MAX_SERVER_TP_LEN, Tracked(b));
        serialize_server_params_c(lp, &mut tpb, Tracked(b));
        proof {
            tpb.lemma_wf();
            lemma_tls_new_mono(tpb@.len() as nat, MAX_SERVER_TP_LEN as nat);
        }
        let tls = tls_tp::TlsTp::new(T::new(cfg, tpb.into_vec(), Tracked(b)));
        let mut q = QuicServerG {
            s,
            tls,
            keys,
            level: Level::Initial,
            init_end: 0,
            fed_i: 0,
            fed_h: 0,
            init_rx: Ghost(c),
            stash: None,
            log: Ghost(Seq::empty()),
            kp: None,
            sec: None,
            failed_lh: failed,
            _p: PhantomData,
        };
        let ghost s0 = q.view();
        let ghost log = lemma_fresh_server(s0, c, n, failed as nat, x);
        q.log = Ghost(log);
        proof {
            lemma_fresh_clean(q.view());
        }
        q
    }

    /// The glue around `s`, past TLS's first step.
    #[verifier::spinoff_prover]
    fn first_tls(cfg: &'a ServerConfig, s: S, keys: [Option<KeyPair>; 3], failed: u64, d: &[u8], now: u64, r: &Rand,
        Ghost(x): Ghost<Accepting>, Tracked(b): Tracked<&mut Budget>) -> (res: (Self, Ghost<SpecQuicServer>))
        requires
            // The call brought the clock to `now` already.
            now <= s.view().conn.now,
            cfg.wf(),
            s.wf(),
            keys.deep_view().len() == 3 && keys.deep_view()[0] is Some && keys.deep_view()[1] is None && keys.deep_view()[2] is None,
            d@.len() <= MAX_UDP_PAYLOAD,
            failed <= d@.len(),
            conn_fresh(s.view().conn, d@.len()),
            x.d == d@,
            quic::h3_server_api::h3s_fresh(s.view()),
            conn_from(x.d, x.path, x.now, x.rand, x.tp, keys.deep_view(), s.view().conn, failed as nat),
            old(b).n() >= x_fresh() + x_tls_step(d@.len() as nat),
        ensures
            res.0.s.wf(),
            res.0.tls.wf(),
            stash_wf(res.0.stash),
            opt_kp_wf(res.0.kp),
            res.0.view().tls.cfg == cfg@,
            qsg_core_ok(res.0.view()),
            ended_ok(res.0.view()),
            res.0.view().keys.len() == 3,
            kp_pre(res.0.view()),
            res.0.view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(res.0.view().h3s.conn),
            v_loads_ok(res.0.view().h3s.conn),
            qs_events(res.0.view()) <= d@.len(),
            first_step(s.view().conn, keys.deep_view(), failed as nat, res.1@, res.0.view(), now, qs_rand(*r), d@),
            old(b).n() - final(b).n() <= x_fresh() + x_tls_step(d@.len() as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + MAX_SERVER_TP_LEN + m_tls_new(MAX_SERVER_TP_LEN as nat) + 2 * m_feed() + m_h3s_close(0),
    {
        hide(qsg_core_ok);
        let ghost c = s.view().conn;
        let ghost k = keys.deep_view();
        let mut q = Self::fresh_server(cfg, s, keys, failed, Ghost(d@.len() as nat), Ghost(c), Ghost(x), Tracked(b));
        let ghost s1 = q.view();
        q.tls_step(now, r, d.len(), Tracked(b));
        proof {
            lemma_first_step(c, k, failed as nat, s1, q.view(), now, qs_rand(*r), d@);
        }
        (q, Ghost(s1))
    }

    /// `accept` past the connection `s`: TLS starts on its parameters, TLS's first step, then `settle`.
    fn start_tls(
        cfg: &'a ServerConfig,
        s: S,
        keys: [Option<KeyPair>; 3],
        failed: u64,
        d: &[u8],
        now: u64,
        r: &Rand,
        Ghost(path): Ghost<PathId>,
        Ghost(tp): Ghost<TransportParams>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (res: (Self, CapVec<AppEvent>))
        requires
            cfg.wf(),
            s.wf(),
            keys.deep_view().len() == 3 && keys.deep_view()[0] is Some && keys.deep_view()[1] is None && keys.deep_view()[2] is None,
            conn_from(d@, path, now, r.conn@, tp, keys.deep_view(), s.view().conn, failed as nat),
            conn_fresh(s.view().conn, d@.len()),
            quic::h3_server_api::h3s_fresh(s.view()),
            d@.len() <= MAX_UDP_PAYLOAD,
            failed <= d@.len(),
            old(b).n() >= x_accept_run(d@.len() as nat),
        ensures
            res.0.wf(),
            res.0.view().tls.cfg == cfg@,
            res.1.wf(),
            res.1.cap() <= qs_ev_cap(),
            accepted_ok(d@, path, now, qs_rand(*r), tp, Some(res.0.view()), res.1@),
            old(b).n() - final(b).n() <= x_accept_run(d@.len() as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + MAX_SERVER_TP_LEN + m_tls_new(MAX_SERVER_TP_LEN as nat) + 2 * m_feed() + m_h3s_close(0) + m_h3s_pump() + m_h3s_small(),
    {
        let ghost c = s.view().conn;
        let ghost k = keys.deep_view();
        proof {
            reveal(conn_from);
            super::rans::lemma_accept_clock(d@, path, now, r.conn@, tp, k, c);
        }
        let (mut q, s1) = Self::first_tls(cfg, s, keys, failed, d, now, r,
            Ghost(Accepting { d: d@, path, now, rand: r.conn@, tp }), Tracked(b));
        let ghost s2 = q.view();
        proof {
            lemma_settle_mono(qs_events(s2), d@.len() as nat);
        }
        let ev = q.settle(Tracked(b));
        proof {
            q.s.lemma_wf();
            assert(quic::api_spec::conn_fed::trs_lawful(q.view().h3s.conn));
            q.lemma_unbroken();
            q.lemma_credit();
            q.lemma_wf();
            super::ops::lemma_inv_pn(q.view().v_conn_spec());
            lemma_started(d@, path, now, qs_rand(*r), tp, q.view(), ev@, k, c, failed as nat, s1@, s2);
        }
        (q, ev)
    }
}

} // verus!
