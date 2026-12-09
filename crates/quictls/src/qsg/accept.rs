//! `accept` (legacy `accept_b` over `S` and `T`): the client Initial's DCID gives the Initial keys, `accept_datagram`
//! makes the connection (`H3ServerApi::accept`), TLS starts on the connection's own transport parameters, TLS's
//! first step runs on the datagram's CRYPTO bytes, then `settle`.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::apply::*;
use super::cost::*;
use super::events::*;
use super::feed::*;
use super::inv::*;
use super::pipe::*;
use super::settle::*;
use super::tls_step::*;
use super::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::SpecRand;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_rand, x_qs_accept, x_qs_bytes};
use crate::keys::initial_keys;
use crate::server::{Rand, TlsCall, MAX_FEED};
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
use quic::pipeline::initial_dcid;
#[cfg(verus_keep_ghost)]
use quic::pipeline::rx_keys;
#[cfg(verus_keep_ghost)]
use quic::protect::rfc_open_datagram;
#[cfg(verus_keep_ghost)]
use quic::recv_stream::event_views;
use quic::tp::{serialize_server_params, TransportParams, MAX_SERVER_TP_LEN};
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
        c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial) == 0,
        c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake)
            == 0,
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
    assert forall|k: PacketKind| #[trigger] c0.v_crypto_held(k) == 0 && c0.v_crypto_load(k) == 0 by {
        lemma_unfold_v_crypto_held(c0, k);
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
        v.h3s.conn.v_phase_spec() is Open && v.h3s.conn.v_live(PacketKind::Initial) ==> v.h3s.conn.v_crypto_base_spec(
            PacketKind::Initial,
        ) == 0,
        v.h3s.conn.v_phase_spec() is Open && v.h3s.conn.v_live(PacketKind::Handshake)
            ==> v.h3s.conn.v_crypto_base_spec(PacketKind::Handshake) == 0,
    ensures
        qsg_core_ok(v),
{
    reveal(qsg_log_ok);
    reveal(qsg_init_ok);
    reveal(qsg_fed_ok);
    reveal(qsg_phase_ok);
}

/// `accept`'s charge past the connection: its parameters' getter, TLS's start, TLS's first step and `settle`.
pub open spec fn x_accept_run(d: nat) -> nat {
    k_h3s() + tls::api::x_tls_new(MAX_SERVER_TP_LEN as nat) + x_tls_step(d) + x_settle(d)
}

/// `accept`'s ledger (ruling QSG-R2): the connection (`x_h3s_accept`) and the rest, or a refusal's empty events.
pub proof fn lemma_ledger_accept(d: nat)
    requires
        d <= MAX_UDP_PAYLOAD,
    ensures
        x_h3s_accept(d) + x_accept_run(d) + 1 <= x_qs_accept(d),
{
    lemma_cost_floor(0, d, 0);
    lemma_h3s_cost_values();
    lemma_qs_cost_values();
    tls::api::lemma_tls_cost_values();
    assert(tls::hs_exec::EV_CAP == 6);
    assert(tls::api::c_tls_byte() * (d + 1) == 0x200 * d + 0x200);
    assert(tls::api::c_tls_byte() * (MAX_SERVER_TP_LEN as nat + 1) == 0x200 * 175);
    assert(u_ev() == 0x30_0000 + 3 * k_h3s());
    assert(x_apply(EV_CAP as nat, TLS_SEND_MAX as nat) == 0x107b70d000);
    assert(x_apply(EV_CAP as nat, 0) == 0xbd0d000);
    assert(x_feed(Level::Initial, d) == 0x1089c7f208 + 0x100200 * d);
    assert(x_feed(Level::Handshake, d) == 0x1a27f208 + 0x100200 * d);
    assert((d + 1) * k_h3s() == 0x819000 * d + 0x819000);
    assert(x_settle(d) == 0x203aaf000 + 0x919000 * d);
}

/// A refused datagram: the connection's attempt and the empty events.
pub proof fn lemma_ledger_accept_refused(d: nat)
    ensures
        x_h3s_accept(d) + 1 <= x_qs_accept(d),
{
    lemma_cost_floor(0, d, 0);
    lemma_h3s_cost_values();
    lemma_qs_cost_values();
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3ServerApi> QuicServerG<'a, C, T, H, S> {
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
        proof {
            reveal(accepted_ok);
            lemma_cost_floor(0, d@.len() as nat, 0);
            lemma_qs_cost_values();
        }
        // The header's DCID and the Initial keys: off the budget (row sc-aead-cost).
        let dcid = match initial_dcid(d) {
            Some(x) => x,
            None => {
                tick(Tracked(b), 1);
                return (None, CapVec::new(0));
            },
        };
        if dcid.len() > MAX_CID_LEN {
            tick(Tracked(b), 1);
            return (None, CapVec::new(0));
        }
        let keys: [Option<KeyPair>; 3] = [Some(initial_keys(dcid.as_slice())), None, None];
        let ghost k = keys.deep_view();
        proof {
            lemma_h3s_cost_values();
            assert(x_h3s_accept(d@.len() as nat) <= x_qs_accept(d@.len() as nat));
        }
        let s = match S::accept(d, path, now, &r.conn, tp, &keys, Tracked(b)) {
            Some(s) => s,
            None => {
                proof {
                    lemma_ledger_accept_refused(d@.len() as nat);
                }
                tick(Tracked(b), 1);
                return (None, CapVec::new(0));
            },
        };
        let ghost c = s.view().conn;
        proof {
            lemma_accept_pipe(d@, path, now, r.conn@, *tp, k, c);
            lemma_ledger_accept(d@.len() as nat);
        }
        let (q, ev, gs) = Self::accept_run(cfg, s, keys, d, now, r, Ghost(path), Ghost(*tp), Ghost(c),
            Tracked(b));
        let ghost s1 = gs@.0;
        let ghost s2 = gs@.1;
        proof {
            assert(crate::api_spec::qs_step::accept_mid(d@, path, now, qs_rand(*r), *tp, q.view(), ev@, k, c, s1, s2));
        }
        (Some(q), ev)
    }

    /// `accept` past the connection `s`: TLS starts on its parameters, TLS's first step, then `settle`.
    #[verifier::spinoff_prover]
    fn accept_run(
        cfg: &'a ServerConfig,
        s: S,
        keys: [Option<KeyPair>; 3],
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
            keys.deep_view().len() == 3 && keys.deep_view()[1] is None && keys.deep_view()[2] is None,
            accept_datagram_step(d@, path, now, r.conn@, tp, keys.deep_view(), Some(c)),
            d@.len() <= MAX_UDP_PAYLOAD,
            forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= d@.len(),
            forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= d@.len(),
            ev_load(c) <= d@.len(),
            !c.v_peer_tp_known_spec(),
            c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial) == 0,
            c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake)
                == 0,
            old(b).n() >= x_accept_run(d@.len() as nat),
        ensures
            res.0.wf(),
            res.0.view().tls.cfg == cfg@,
            res.1.wf(),
            qs_ensures_accept(d@, path, now, qs_rand(*r), tp, Seq::empty(), res.1@, Some(res.0.view())),
            crate::api_spec::qs_step::accept_mid(d@, path, now, qs_rand(*r), tp, res.0.view(), res.1@,
                keys.deep_view(), c, res.2@.0, res.2@.1),
            old(b).n() - final(b).n() <= x_accept_run(d@.len() as nat),
    {
        hide(quic::tp::spec_server_tp_bytes);
        let ghost k = keys.deep_view();
        proof {
            s.lemma_wf();
            lemma_cost_floor(s.mem_len(), 0, 0);
        }
        let lp = s.local_params(Tracked(b));
        // The parameters' encoding: off the budget (row sc-aead-cost).
        let mut tpb: Vec<u8> = Vec::new();
        serialize_server_params(lp, &mut tpb);
        let tls = T::new(cfg, tpb, Tracked(b));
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
            _p: PhantomData,
        };
        let ghost s1 = q.view();
        proof {
            lemma_fresh_core(s1);
            assert(accept_fresh(s1, c));
        }
        q.tls_step(now, r, d.len(), Tracked(b));
        let ghost s2 = q.view();
        proof {
            lemma_ev_fed(s2.h3s.conn, c);
        }
        let ev = q.settle(Tracked(b));
        proof {
            assert(crate::api_spec::qs_step::accept_mid(d@, path, now, qs_rand(*r), tp, q.view(), ev@, k, c, s1, s2));
        }
        (q, ev, Ghost((s1, s2)))
    }
}

} // verus!
