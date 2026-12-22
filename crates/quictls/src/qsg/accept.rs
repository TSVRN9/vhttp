//! `accept` (legacy `accept_b` over `S` and `T`): the client Initial's DCID gives the Initial keys, `accept_datagram`
//! makes the connection (`H3ServerApi::accept`), TLS starts on the connection's own transport parameters, TLS's
//! first step runs on the datagram's CRYPTO bytes, then `settle`.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_order::*;
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use quic::api::p4d::{H3sKpApi};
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

verus! {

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
    ensures
        d.len() <= MAX_UDP_PAYLOAD,
        forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= d.len(),
        forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= d.len(),
        ev_load(c) <= d.len(),
        !c.v_peer_tp_known_spec(),
        c.v_phase_spec() is Open ==> c.v_crypto_base_spec(PacketKind::OneRtt) == 0,
        c.v_tls_left_spec() >= quic::send_stream::CRYPTO_SEND_CAP,
        c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial) == 0,
        c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake)
            == 0,
        c.v_tls_out() == SpecTlsOut::none(),
        keys.len() == 3 && keys[1] is None && c.v_phase_spec() is Open ==> hs_quiet(c),
{
    // The header and packet parses stay atoms: the lemmas below state what this proof uses of them.
    hide(rfc_open_datagram);
    hide(quic::header::rfc_long_header);
    reveal(accept_datagram_step);
    let c0 = choose|c0: SpecConn| #[trigger] quic::api_spec::pipe_step::accept_mid(d, path, now, rand, tp, keys, c0, c);
    let ks = rx_keys(keys, false);
    let none3 = seq![None::<u64>, None, None];
    let rx = rfc_open_datagram(d, ks, none3);
    lemma_open_datagram_crypto(d, ks, none3);
    lemma_open_datagram_load(d, ks, none3);
    let p = if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 };
    reveal(conn_step_accept);
    assert(conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(c0)));
    lemma_fresh_zero(c0);
    lemma_events_on_datagram(c0, c, path, d.len() as usize, rx.packets, rx.error, now, rand);
    let g = quic::crypto_count::plains_crypto(rx.packets);
    lemma_kept_g_mono(c, c0, g, d.len());
    lemma_kept_g_elim(c, c0, d.len());
    super::rx::lemma_rx_kept_g(c, c0, d.len());
    lemma_unfold_v_tls_out(c0);
    if keys.len() == 3 && keys[1] is None {
        lemma_open_datagram_kinds(d, ks, none3);
        lemma_quiet_moved(c, c0, rx.packets, ks);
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
        v.tls.hs.phase is Start,
        v.tls.wire == tls::rfc8446::wire_start(),
        rfc_transport_params(v.tls.tp, false) == Ok::<SpecTp, u64>(v.h3s.conn.hs.local_tp@),
        v.h3s.conn.v_tls_out() == SpecTlsOut::none(),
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
    reveal(ended_ok);
    reveal(ended_hs);
    reveal(qsg_log_ok);
    reveal(qsg_new_data_ok);
    reveal(qsg_init_ok);
    reveal(qsg_fed_ok);
    reveal(qsg_phase_ok);
    reveal(qsg_send_ok);
    reveal(qsg_known_ok);
    reveal(super::rx::qsg_rx_ok);
    reveal(super::out::qsg_out_ok);
    reveal(super::out::qsg_out_open);
    reveal(super::out::qsg_tp_ok);
    lemma_unfold_v_peer_tp_known_spec(v.h3s.conn);
}

/// `accept`'s charge past the connection: its parameters' getter and encoding, TLS's start, TLS's first step and
/// `settle`.
pub open spec fn x_accept_run(d: nat) -> nat {
    x_fresh() + x_tls_step(d) + x_settle(d)
}

/// `fresh`'s part of it.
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
    assert(x_settle(d) == 0x203aaf000 + 0x919000 * d);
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
{
    hide(quic::header::rfc_long_header);
    hide(crate::keys::rfc_initial_keys);
    reveal(accept_keys);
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
    ensures
        accepted_ok(d, path, now, r, tp, Some(q), ev),
{
    lemma_accept_tls(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accepted_ok);
}

/// The accepting datagram's failures are at most its bytes.
pub proof fn lemma_accept_failed_le(d: Seq<u8>, k: Seq<Option<SpecKeyPair>>)
    ensures
        accept_failed(d, k) <= d.len(),
{
    hide(rfc_open_datagram_kp);
    lemma_rx_moved(d, rx_keys(k, false), None, 0, seq![None, None, None], k[0]->Some_0, 0, 0);
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// The connection for the client Initial `d` (`QuicServerApi::accept`; RFC 9000 §7.2, §14.1).
    #[verifier::spinoff_prover]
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
    {
        hide(crate::keys::rfc_initial_keys);
        proof {
            lemma_cost_floor(0, d@.len() as nat, 0);
            lemma_qs_cost_values();
            lemma_ledger_accept_refused(d@.len() as nat);
        }
        let (dcid, Ghost(w)) = initial_dcid(d);
        // the header's parse, `c_header(d)`
        if d.len() > 0 {
            tick(Tracked(b), 24);
            tick(Tracked(b), d.len() as u64);
        }
        assert(w <= d.len() + 24);
        let dcid = match dcid {
            Some(x) => x,
            None => {
                proof {
                    lemma_refused_header(d@, path, now, qs_rand(*r), *tp);
                }
                tick(Tracked(b), 1);
                return (None, CapVec::new(0));
            },
        };
        if dcid.len() > MAX_CID_LEN {
            // `rfc_long_header` has no longer one
            assert(false);
            tick(Tracked(b), 1);
            return (None, CapVec::new(0));
        }
        proof {
            lemma_ledger_accept_refused(d@.len() as nat);
        }
        let mut keys = Self::initial_slots(dcid.as_slice(), Tracked(b));
        let ghost k = keys.deep_view();
        proof { lemma_accept_keys(d@, dcid@, k); }
        let (s, failed) = match S::accept_kp(d, path, now, &r.conn, tp, &keys, Tracked(b)) {
            Some(x) => x,
            None => {
                forget_pair(&mut keys[0]);
                proof {
                    lemma_ledger_accept_refused(d@.len() as nat);
                    lemma_refused_step(d@, path, now, qs_rand(*r), *tp);
                }
                tick(Tracked(b), 1);
                return (None, CapVec::new(0));
            },
        };
        let ghost c = s.view().conn;
        proof {
            lemma_accept_pipe(d@, path, now, r.conn@, *tp, k, c);
            lemma_accept_failed_le(d@, k);
            lemma_ledger_accept(d@.len() as nat);
        }
        let (q, ev, gs) = Self::start_tls(cfg, s, keys, failed, d, now, r, Ghost(path), Ghost(*tp), Ghost(c),
            Tracked(b));
        // the connection holds its own copy
        forget_pair(&mut keys[0]);
        let ghost s1 = gs@.0;
        let ghost s2 = gs@.1;
        proof {
            q.s.lemma_wf();
            lemma_accepted_ok(d@, path, now, qs_rand(*r), *tp, q.view(), ev@, k, c, s1, s2);
        }
        (Some(q), ev)
    }

    /// The key slots of a fresh connection: the Initial keys of `dcid` (`initial_keys_b`), none at the other levels.
    fn initial_slots(dcid: &[u8], Tracked(b): Tracked<&mut Budget>) -> (k: [Option<KeyPair>; 3])
        requires
            dcid@.len() <= MAX_CID_LEN,
            old(b).n() >= x_initial_keys(MAX_CID_LEN as nat),
        ensures
            k.deep_view().len() == 3 && k.deep_view()[0] == Some(crate::keys::rfc_initial_keys(dcid@)) && k.deep_view()[1] is None && k.deep_view()[2] is None,
            old(b).n() - final(b).n() <= x_initial_keys(MAX_CID_LEN as nat),
    {
        hide(crate::keys::rfc_initial_keys);
        [Some(initial_keys_b(dcid, Tracked(b))), None, None]
    }

    /// The glue around a fresh connection `s` (`accept_fresh`): TLS at its start on the connection's parameters.
    #[verifier::spinoff_prover]
    fn fresh(cfg: &'a ServerConfig, s: S, keys: [Option<KeyPair>; 3], failed: u64, Ghost(c): Ghost<SpecConn>,
        Tracked(b): Tracked<&mut Budget>) -> (q: Self)
        requires
            cfg.wf(),
            s.wf(),
            s.view().conn == c,
            quic::h3_server_api::h3s_fresh(s.view()),
            keys.deep_view().len() == 3 && keys.deep_view()[1] is None && keys.deep_view()[2] is None,
            !c.v_peer_tp_known_spec(),
            c.v_phase_spec() is Open ==> c.v_crypto_base_spec(PacketKind::OneRtt) == 0,
            c.v_tls_left_spec() >= quic::send_stream::CRYPTO_SEND_CAP,
            c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial) == 0,
            c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake)
                == 0,
            c.v_tls_out() == SpecTlsOut::none(),
            c.v_phase_spec() is Open ==> hs_quiet(c),
            failed <= MAX_UDP_PAYLOAD,
            old(b).n() >= x_fresh(),
        ensures
            q.s.wf(),
            q.tls.wf(),
            q.stash is None,
            q.kp is None,
            qsg_core_ok(q.view()),
            ended_hs(q.view()),
            kp_pre(q.view()),
            q.view().tls.cfg == cfg@,
            q.view().keys == keys.deep_view(),
            q.view().h3s.conn == c,
            q.view().failed_lh == failed,
            accept_fresh(q.view(), c),
            old(b).n() - final(b).n() <= x_fresh(),
    {
        hide(quic::tp::spec_server_tp_bytes);
        proof {
            s.lemma_wf();
            lemma_cost_floor(s.mem_len(), 0, 0);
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
        let q = QuicServerG {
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
        proof {
            let v = q.view();
            lemma_fresh_core(v);
            assert(v.keys =~= keys.deep_view());
            assert(v.keys[1] == keys@[1].deep_view() && v.keys[2] == keys@[2].deep_view());
            lemma_slots_none(v);
            lemma_logged_none(v.h3s.conn.v_out_log(), v.kp);
            assert(kp_pre(v));
        }
        q
    }

    /// `accept` past the connection `s`: TLS starts on its parameters, TLS's first step, then `settle`.
    #[verifier::spinoff_prover]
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
        Ghost(c): Ghost<SpecConn>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (res: (Self, CapVec<AppEvent>, Ghost<(SpecQuicServer, SpecQuicServer)>))
        requires
            cfg.wf(),
            s.wf(),
            s.view().conn == c,
            quic::h3_server_api::h3s_fresh(s.view()),
            keys.deep_view() == accept_keys(d@),
            keys.deep_view().len() == 3 && keys.deep_view()[1] is None && keys.deep_view()[2] is None,
            accept_datagram_step(d@, path, now, r.conn@, tp, keys.deep_view(), Some(c)),
            d@.len() <= MAX_UDP_PAYLOAD,
            failed as nat == accept_failed(d@, keys.deep_view()),
            failed <= d@.len(),
            forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= d@.len(),
            forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= d@.len(),
            ev_load(c) <= d@.len(),
            !c.v_peer_tp_known_spec(),
            c.v_phase_spec() is Open ==> c.v_crypto_base_spec(PacketKind::OneRtt) == 0,
            c.v_tls_left_spec() >= quic::send_stream::CRYPTO_SEND_CAP,
            c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial) == 0,
            c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake)
                == 0,
            c.v_tls_out() == SpecTlsOut::none(),
            c.v_phase_spec() is Open ==> hs_quiet(c),
            old(b).n() >= x_accept_run(d@.len() as nat),
        ensures
            res.0.wf(),
            res.0.view().tls.cfg == cfg@,
            res.1.wf(),
            res.1@.len() <= quic::h3_server_api::h3s_pump_ev_cap(),
            res.1.cap() <= quic::h3_server_api::h3s_pump_ev_cap(),
            qs_ensures_accept(d@, path, now, qs_rand(*r), tp, Seq::empty(), res.1@, Some(res.0.view())),
            accept_mid_kp(d@, path, now, qs_rand(*r), tp, res.0.view(), res.1@,
                keys.deep_view(), c, res.2@.0, res.2@.1),
            old(b).n() - final(b).n() <= x_accept_run(d@.len() as nat),
    {
        hide(quic::tp::spec_server_tp_bytes);
        let ghost k = keys.deep_view();
        let mut q = Self::fresh(cfg, s, keys, failed, Ghost(c), Tracked(b));
        let ghost s1 = q.view();
        proof {
            assert(held_ok_plus(c, d@.len() as nat));
            assert(v_loads_ok(c));
        }
        q.tls_step(now, r, d.len(), Tracked(b));
        let ghost s2 = q.view();
        proof {
            lemma_kp_step_pre(s1, s2);
            lemma_ev_fed(s2.h3s.conn, c);
            assert(qs_events(s2) <= d@.len());
            lemma_settle_mono(qs_events(s2), d@.len() as nat);
        }
        let ev = q.settle(Tracked(b));
        proof {
            lemma_kp_step_glue(s1, s2);
            lemma_kp_step_glue(s2, q.view());
            assert(crate::api_spec::qs_step::accept_mid(d@, path, now, qs_rand(*r), tp, q.view(), ev@, k, c, s1, s2));
            reveal(accept_mid_kp);
            assert(accept_mid_kp(d@, path, now, qs_rand(*r), tp, q.view(), ev@, k, c, s1, s2));
        }
        (q, ev, Ghost((s1, s2)))
    }
}

} // verus!
