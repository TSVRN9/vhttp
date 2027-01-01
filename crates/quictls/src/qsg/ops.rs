//! `QuicServerG`'s calls that are one `H3ServerApi` call and the key sync (each with `QuicServerApi`'s signature and
//! ensures): `transmit` (and the protection under the held keys), `on_timeout`, `send_response`, `send_body`,
//! `poll_cid_updates`, `on_reset_candidate`, `next_timeout`, `has_backlog`.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_order::*;
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::api_spec::qs_gen::*;
#[allow(unused_imports)]
use crate::api_spec::qs_keyed::*;
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_link::*;
#[allow(unused_imports)]
use quic::api::p4d::{H3sKpApi, KeyPhaseApi};
#[cfg(verus_keep_ghost)]
use quic::api::p4d::opt_kp_wf;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[allow(unused_imports)]
use super::kp::*;
#[cfg(verus_keep_ghost)]
use byteq::wipe::zeroed;

use super::cost::*;
#[cfg(verus_keep_ghost)]
use super::receive::x_aead;
use super::inv::*;
use super::steps::*;
#[cfg(verus_keep_ghost)]
use super::keys::x_sync;
use super::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_step::*;
use h3::codes::H3_NO_ERROR;
#[cfg(verus_keep_ghost)]
use crate::compose::*;
use byteq::budget::{tick, Budget};
use h3::message::Response;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_droppable;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::trans::lemma_crypto_kept_trans;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::trans::{lemma_keeps_later_crypto_kept, lemma_keeps_later_live_drained, lemma_keeps_later_refl};
#[cfg(verus_keep_ghost)]
use quic::conn::v_rec_measure;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::next_timeout_ok;
use quic::conn::{B_PUMP, RAND_LEN};
use quic::datagram::{OutDatagram, PathId, MAX_DATAGRAM};
#[cfg(verus_keep_ghost)]
use quic::datagram::out_datagram_len;
use quic::aead::KeyPair;
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::{h3s_flush_due, h3s_held_ok, h3s_next_req, h3s_req_due};
use quic::h3s_event::AppEvent;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use quic::protect::*;
#[cfg(verus_keep_ghost)]
use quic::protect_b::c_protect_pkt;
use quic::route::CidUpdate;
use quic::codes::MAX_CID_LEN;
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use h3::conn::{fields_size, resp_fields};

verus! {

/// What `seal_one` leaves for `settle_sealed`: `v` is `m` past the poll with the key phase the protection of `dg` left, `out` the
/// bytes for `r`; with no datagram, `m`'s own key phase and no bytes.
#[verifier::opaque]
pub open spec fn sealed_as(m: SpecQuicServer, v: SpecQuicServer, dg: Option<quic::datagram::SpecOutDatagram>, r: Option<PathId>, out: Seq<u8>) -> bool {
    &&& v == (SpecQuicServer { h3s: v.h3s, kp: v.kp, ..m })
    // all of `kp_pre` but the log, which holds the datagram from the poll on
    &&& kp_slots(SpecQuicServer { kp: v.kp, ..m })
    &&& m.h3s.conn.v_phase_spec() is Open ==> !rx_over(v.kp, m.failed_lh)
    &&& match dg {
        Some(d) => {
            let p = rfc_protect_datagram_kp(d, m.keys, m.kp);
            r == Some(d.path) && out == p.0 && v.kp == p.1 && out.len() <= out_datagram_len(d) <= MAX_DATAGRAM
        },
        None => r is None && out.len() == 0 && v.kp == m.kp,
    }
}

proof fn lemma_sealed_none(m: SpecQuicServer, v: SpecQuicServer)
    requires
        kp_pre(m),
        v == (SpecQuicServer { h3s: v.h3s, ..m }),
    ensures
        sealed_as(m, v, None, None, Seq::empty()),
{
    reveal(sealed_as);
    assert(SpecQuicServer { kp: v.kp, ..m } =~= m);
}

/// A server with another key phase and secret is as well formed, if they are (`seal`, split for the rlimit).
proof fn lemma_conn_ok_kp(m: SpecQuicServer, m0: SpecQuicServer)
    requires
        qsg_conn_ok(m0),
        kp_pre(m),
        m == with_kp(m0, m),
    ensures
        qsg_conn_ok(m),
{
    lemma_ended_same(m, m0);
}

/// What `seal` hands `settle_sealed`: the server `m` that the datagram was protected by, and that its packets are all in the bytes (split from it).
#[verifier::spinoff_prover]
proof fn lemma_seal_ends(v0: SpecQuicServer, m0: SpecQuicServer, m: SpecQuicServer, v1: SpecQuicServer, now: u64,
    dg: Option<quic::datagram::SpecOutDatagram>, r: Option<PathId>, out: Seq<u8>)
    requires
        qs_poll_close(v0, m0, now),
        qsg_conn_ok(m0),
        kp_pre(m0),
        h3_on(m0),
        kp_pre(m),
        m == with_kp(m0, qs_updated(v0, now, dg is Some)),
        h3s_step_transmit(m0.h3s, v1.h3s, now, dg),
        quic::api::conn::conn_inv(m0.h3s.conn),
        quic::api::conn::conn_inv(v1.h3s.conn),
        sealed_as(m, v1, dg, r, out),
    ensures
        qsg_conn_ok(m),
        h3_on(m),
        m == with_kp(m0, qs_updated(v0, now, r is Some)),
        dg is Some ==> seals_in(v1.h3s.conn, v1.kp),
        r is Some ==> out.len() == quic::datagram::packets_len(v1.h3s.conn.v_out_log().last().packets),
{
    lemma_conn_ok_kp(m, m0);
    lemma_h3_on_quiet(m0, m);
    super::seal_all::lemma_seal_polled(v0, m0, m, v1, now, dg, r, out);
}

/// A datagram went: every space in use can number a packet more, in `v0` as in `m`, which is it past the close an AEAD limit made.
proof fn lemma_tx_nums(v0: SpecQuicServer, m0: SpecQuicServer, m: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        quic::api::conn::conn_inv(v0.h3s.conn),
        qs_kp_inv(v0),
        crate::api_spec::qs_tls::ran_ok(v0.log, v0.tls),
        crate::api_spec::qs_tls::done_told(v0.h3s.conn, crate::api_spec::qs_tls::answers(v0.log)),
        qs_poll_close(v0, m0, now),
        m.h3s == m0.h3s,
        qs_tx_kp(m, now, new, r, out),
        r is Some,
    ensures
        crate::api_spec::qs_nums::nums_told(v0),
{
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (r is Some <==> dg is Some)
        && (dg matches Some(x) ==> r == Some(x.path));
    lemma_transmit_facts(m.h3s, new.h3s, now, dg);
    crate::api_spec::qs_nums::lemma_nums_told(v0, m.h3s.conn);
}

/// What AEAD_LIMIT_REACHED's close, or none, leaves of the server for `seal` (split from `transmit_run`).
proof fn lemma_run_closed(v0: SpecQuicServer, m0: SpecQuicServer, now: u64)
    requires
        qs_poll_close(v0, m0, now),
        v_fed_kept(m0.h3s.conn, v0.h3s.conn),
        v_crypto_held_ok(v0.h3s.conn),
        quic::api::conn::conn_inv(m0.h3s.conn),
        ended_ok(v0),
        h3_on(v0),
        qsg_done_ok(v0.h3s.conn, v0.tls),
        qsg_done_ok(m0.h3s.conn, m0.tls),
    ensures
        v_crypto_held_ok(m0.h3s.conn),
        v_loads_ok(m0.h3s.conn),
        ended_ok(m0),
        h3_on(m0),
        with_kp(m0, v0) == m0,
{
    super::pump::lemma_held_fed(m0.h3s.conn, v0.h3s.conn);
    lemma_ended_kept(m0, v0);
    lemma_h3_on_quiet(v0, m0);
    assert(with_kp(m0, v0) =~= m0);
}

/// `transmit_step` from `transmit_run`'s two steps: AEAD_LIMIT_REACHED's close when due (`m0`), then the key update and the poll.
#[verifier::spinoff_prover]
proof fn lemma_run_composes(v0: SpecQuicServer, m0: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        qs_inv(v0),
        crate::api_spec::qs_gone::timer_told(v0),
        quic::api::conn::conn_inv(v0.h3s.conn),
        crate::api_spec::qs_tls::ran_ok(v0.log, v0.tls),
        crate::api_spec::qs_tls::done_told(v0.h3s.conn, crate::api_spec::qs_tls::answers(v0.log)),
        qs_poll_close(v0, m0, now),
        qs_tx_kp(with_kp(m0, qs_updated(v0, now, r is Some)), now, new, r, out),
        r is Some ==> out.len() == quic::datagram::packets_len(new.h3s.conn.v_out_log().last().packets),
        h3s_held_ok(new.h3s),
        h3_on(new),
        quic::api_spec::p4d_pipe::pn_inv(new.v_conn_spec()),
        crate::api_spec::qs_credit::log_credit(new.tls.cfg, new.tls.tp, new.log, new.v_conn_spec().v_out_log()),
        v_tls_sent(new),
        quic::rfc_conn::ids_logged(new.v_conn_spec()),
        quic::api_spec::conn_fed::trs_lawful(new.v_conn_spec()),
        quic::api_spec::p9c::closes_ok(new.v_conn_spec()),
        quic::conn::conn_ld_ok(v0.v_conn_spec()) && quic::conn::conn_ld_ok(new.v_conn_spec()),
        crate::api_spec::qs_link::rx_pkts(new.v_conn_spec()) == crate::api_spec::qs_acts::got_pkts(new.log),
        quic::api::conn::conn_inv(new.h3s.conn),
    ensures
        transmit_step(v0, now, new, r, out),
{
    let m = with_kp(m0, qs_updated(v0, now, r is Some));
    crate::qsg::kp::lemma_aead_close_kept(v0, m0, now);
    lemma_close_then_update(v0, m0, now, r is Some);
    if r is Some {
        lemma_tx_nums(v0, m0, m, now, new, r, out);
    }
    crate::api_spec::qs_sealed::lemma_tx_sealed_of(v0, now, m, new, r, out);
    assert(crate::api_spec::qs_link::rx_pkts(v0.h3s.conn) == crate::api_spec::qs_acts::got_pkts(v0.log)) by {
        reveal(crate::api_spec::qs_link::taken_same);
    }
    crate::updates::lemma_tx_turned(v0, now, m0, m, new, r, out);
    assert(crate::api_spec::qs_step::both_kept(v0.v_conn_spec(), new.v_conn_spec())) by {
        reveal(crate::api_spec::qs_step::both_kept);
    }
    crate::api_spec::qs_nums::lemma_live_ahead(v0);
    assert(crate::api_spec::qs_ate::all_queued(v0));
    lemma_run_flight(v0, m0, now, new, r, out);
    lemma_transmit_composes(v0, now, m, new, r, out);
}

/// `flight_shown` of what `transmit_run` did: a datagram with more than a close went from an open connection, which holds
/// in its CRYPTO streams all that TLS answered with (`all_queued`).
#[verifier::spinoff_prover]
proof fn lemma_run_flight(v0: SpecQuicServer, m0: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        crate::api_spec::qs_ate::all_queued(v0),
        quic::api::conn::conn_inv(v0.h3s.conn),
        qs_poll_close(v0, m0, now),
        qs_tx_kp(with_kp(m0, qs_updated(v0, now, r is Some)), now, new, r, out),
    ensures
        crate::api_spec::qs_ate::flight_shown(v0, new),
{
    hide(quic::api::conn::conn_inv);
    reveal(crate::api_spec::qs_ate::flight_shown);
    let (a, b) = (v0.v_conn_spec().v_out_log(), new.v_conn_spec().v_out_log());
    let answered = crate::api_spec::qs_tls::tls_sent(crate::api_spec::qs_tls::answers(v0.log), PacketKind::Handshake);
    if a.len() < b.len() && crate::api_spec::qs_ate::carries_hello(b.last()) && answered.len() > 0 {
        lemma_hello_from_open(v0, m0, now, new, r, out);
        lemma_open_shown(v0);
    }
}

/// A datagram that may carry the ServerHello went from an open connection with the Initial space in use.
#[verifier::spinoff_prover]
proof fn lemma_hello_from_open(v0: SpecQuicServer, m0: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        qs_poll_close(v0, m0, now),
        qs_tx_kp(with_kp(m0, qs_updated(v0, now, r is Some)), now, new, r, out),
        v0.v_conn_spec().v_out_log().len() < new.v_conn_spec().v_out_log().len(),
        crate::api_spec::qs_ate::carries_hello(new.v_conn_spec().v_out_log().last()),
    ensures
        v0.h3s.conn.v_phase_spec() is Open,
        v0.h3s.conn.v_live(PacketKind::Initial),
{
    let m = with_kp(m0, qs_updated(v0, now, r is Some));
    assert(m0 != v0 ==> m0.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log() && !(m0.h3s.conn.v_phase_spec() is Open)) by {
        if m0 != v0 {
            reveal(conn_step_close);
        }
    }
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (r is Some
        <==> dg is Some) && (dg matches Some(x) ==> r == Some(x.path));
    lemma_transmit_facts(m.h3s, new.h3s, now, dg);
    assert(dg is Some);
    let d = dg->0;
    assert(new.h3s.conn.v_out_log().last() == d);
    lemma_sent_keyed(m.h3s.conn, new.h3s.conn, now, d);
    lemma_hello_sent(m.h3s.conn, d);
}

/// Only a connection open and with the Initial space in use sends what may carry the ServerHello.
#[verifier::spinoff_prover]
proof fn lemma_hello_sent(o: SpecConn, d: quic::datagram::SpecOutDatagram)
    requires
        !(o.v_phase_spec() is Draining) && !(o.v_phase_spec() is Closed),
        o.v_phase_spec() is Closing ==> quic::conn::only_close(d),
        forall|i: int|
            0 <= i < d.packets.len() ==> o.v_tx_keyed((#[trigger] d.packets[i]).kind) || d.packets[i].kind is OneRtt,
        crate::api_spec::qs_ate::carries_hello(d),
    ensures
        o.v_phase_spec() is Open,
        o.v_live(PacketKind::Initial),
{
    let (j, k) = choose|j: int, k: int|
        0 <= j < d.packets.len() && d.packets[j].kind is Initial && 0 <= k < d.packets[j].frames.len()
            && #[trigger] d.packets[j].frames[k] is Crypto;
    assert(!quic::conn::only_close(d)) by {
        assert(!(d.packets[j].frames[k] is ConnectionClose));
    }
    assert(o.v_tx_keyed(d.packets[j].kind) || d.packets[j].kind is OneRtt);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_keyed(o, PacketKind::Initial);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_live(o, PacketKind::Initial);
}

/// What a datagram sent says of the connection it left: its phase, and the keys of each packet.
#[verifier::spinoff_prover]
proof fn lemma_sent_keyed(o: SpecConn, n: SpecConn, now: u64, d: quic::datagram::SpecOutDatagram)
    requires
        conn_step_poll_transmit(o, n, now, Some(d)),
    ensures
        !(o.v_phase_spec() is Draining) && !(o.v_phase_spec() is Closed),
        o.v_phase_spec() is Closing ==> quic::conn::only_close(d),
        forall|i: int|
            0 <= i < d.packets.len() ==> o.v_tx_keyed((#[trigger] d.packets[i]).kind) || d.packets[i].kind is OneRtt,
{
    assert(v_transmit_ok(o, n, d));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(o, n, d);
}

/// An open connection with the Initial space in use has written all TLS answered with at the Handshake level.
#[verifier::spinoff_prover]
proof fn lemma_open_shown(v: SpecQuicServer)
    requires
        crate::api_spec::qs_ate::all_queued(v),
        quic::api::conn::conn_inv(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open,
        v.h3s.conn.v_live(PacketKind::Initial),
        crate::api_spec::qs_tls::tls_sent(crate::api_spec::qs_tls::answers(v.log), PacketKind::Handshake).len() > 0,
    ensures
        quic::conn::keys_shown(v.h3s.conn),
{
    let c = v.h3s.conn;
    assert(c.v_live(PacketKind::Handshake));
    assert(c.v_crypto_written_spec(PacketKind::Handshake) == crate::api_spec::qs_tls::tls_sent(
        crate::api_spec::qs_tls::answers(v.log), PacketKind::Handshake)) by {
        reveal(crate::api_spec::qs_ate::all_queued);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_written_spec(c, PacketKind::Handshake);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tls_out(c);
}

/// `qs_tx_kp` from its parts: the poll of `m` (`v1` after it, its key phase as the protection left it) and the key sync.
#[verifier::spinoff_prover]
proof fn lemma_tx_sealed(
    m: SpecQuicServer,
    now: u64,
    v1: SpecQuicServer,
    v: SpecQuicServer,
    dg: Option<quic::datagram::SpecOutDatagram>,
    r: Option<PathId>,
    out: Seq<u8>,
)
    requires
        h3s_step_transmit(m.h3s, v1.h3s, now, dg),
        v1 == (SpecQuicServer { h3s: v1.h3s, kp: v1.kp, ..m }),
        v == (SpecQuicServer { keys: v.keys, kp: kp_synced(v.keys, v1.kp), sec: sec_synced(v.keys, v1.sec), ..v1 }),
        keys_synced(v),
        match dg {
            Some(d) => {
                let p = rfc_protect_datagram_kp(d, m.keys, m.kp);
                r == Some(d.path) && out == p.0 && v1.kp == p.1 && out.len() <= out_datagram_len(d) <= MAX_DATAGRAM
            },
            None => r is None && out.len() == 0 && v1.kp == m.kp,
        },
    ensures
        qs_tx_kp(m, now, v, r, out),
{
    hide(rfc_protect_datagram_kp);
    lemma_transmit_facts(m.h3s, v1.h3s, now, dg);
    if dg is None {
        assert(out =~= Seq::<u8>::empty());
    } else {
        assert(v1.h3s.conn.v_out_log().last() == dg->Some_0);
    }
    reveal(qs_tx_kp);
}

/// The log after the poll of `m` holds what the key phase `kp`, as the protection left it, counts.
proof fn lemma_polled_logged(
    m: SpecQuicServer,
    n: SpecH3Server,
    now: u64,
    dg: Option<quic::datagram::SpecOutDatagram>,
    kp: Option<SpecKeyPhase>,
)
    requires
        h3s_step_transmit(m.h3s, n, now, dg),
        quic::api::conn::conn_inv(n.conn),
        kp_logged(m.h3s.conn.v_out_log(), m.kp),
        kp == match dg {
            Some(d) => rfc_protect_datagram_kp(d, m.keys, m.kp).1,
            None => m.kp,
        },
    ensures
        kp_logged(n.conn.v_out_log(), kp),
{
    hide(rfc_protect_datagram_kp);
    lemma_transmit_facts(m.h3s, n, now, dg);
    lemma_inv_pn(n.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(n.conn);
    if let Some(d) = dg {
        lemma_logged_push(m.h3s.conn.v_out_log(), d, m.keys, m.kp, n.conn.v_sent(PacketKind::OneRtt).next_pn_spec());
    }
}

/// `conn_inv`'s packet numbers.
pub(super) proof fn lemma_inv_pn(c: quic::api_spec::conn_view::SpecConn)
    requires
        quic::api::conn::conn_inv(c),
    ensures
        quic::api_spec::p4d_pipe::pn_inv(c),
        quic::rfc_conn::ids_logged(c),
        quic::api_spec::conn_fed::trs_lawful(c),
        quic::api_spec::p9c::closes_ok(c),
{
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// All it sent is within the client's credit, by its log.
    pub(super) proof fn lemma_credit(&self)
        requires
            self.wf(),
        ensures
            crate::api_spec::qs_credit::log_credit(self.view().tls.cfg, self.view().tls.tp, self.view().log, self.view().h3s.conn.v_out_log()),
            crate::api_spec::qs_link::rx_pkts(self.view().h3s.conn) == crate::api_spec::qs_acts::got_pkts(self.view().log),
            // RFC 9000 §7.4: the client's parameters it goes by are those TLS has.
            crate::api_spec::qs_view::peer_told(self.view().h3s.conn, self.view().tls),
            // RFC 9001 §4.9: which packet number spaces it gave up is told by its log.
            crate::api_spec::qs_gone::gone_told(self.view()),
            quic::conn::conn_ld_ok(self.view().h3s.conn),
            self.view().h3s.conn.v_phase_spec() is Open && self.view().tls.hs.phase is Complete ==> self.view().h3s.conn.v_live(PacketKind::OneRtt),
    {
        let v = self.view();
        self.lemma_wf();
        assert(quic::api_spec::credit::credit_ok(v.h3s.conn));
        assert(crate::api_spec::qs_link::link_ok(v));
        assert(crate::api_spec::qs_tls::told(v));
        crate::api_spec::qs_credit::lemma_log_credit(v);
        assert(v.h3s.conn.v_phase_spec() is Open ==> !(v.tls.hs.phase is Failed)) by {
            self.tls.lemma_wf();
            reveal(super::inv::qsg_known_ok);
        }
        assert(crate::api_spec::qs_view::failed_heard(v.h3s.conn, v.tls)) by {
            reveal(super::inv::qsg_done_ok);
        }
        crate::api_spec::qs_gone::lemma_gone(v);
        reveal(crate::api_spec::qs_link::taken_same);
    }

    /// What the loss detection timer reads is told by its log.
    pub(super) proof fn lemma_timer(&self)
        requires
            self.wf(),
        ensures
            crate::api_spec::qs_gone::timer_told(self.view()),
            quic::conn::conn_ld_ok(self.view().v_conn_spec()),
    {
        let v = self.view();
        self.lemma_wf();
        assert(crate::api_spec::qs_ran::tp_logged(v.h3s.conn, v.log)) by {
            self.tls.lemma_wf();
            super::logrx::lemma_tp_logged(v);
        }
        crate::api_spec::qs_gone::lemma_timer_told(v);
    }

    /// After an `H3ServerApi` call that kept the CRYPTO state: the glue's invariant back, the key slots synced.
    #[verifier::spinoff_prover]
    fn settle_keys(&mut self, Ghost(v0): Ghost<SpecQuicServer>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            stash_wf(old(self).stash),
            qsg_conn_ok(v0),
            old(self).view() == (SpecQuicServer { h3s: old(self).view().h3s, kp: old(self).view().kp, ..v0 }),
            old(self).view().h3s.conn.v_crypto_kept(v0.h3s.conn),
            tp_kept(old(self).view().h3s.conn, v0.h3s.conn),
            quic::conn::log_grown(v0.h3s.conn.v_out_log(), old(self).view().h3s.conn.v_out_log()),
            opt_kp_wf(old(self).kp),
            kp_slots(SpecQuicServer { kp: old(self).view().kp, ..v0 }),
            link_ok(v0),
            v0.h3s.conn.v_phase_spec() is Open ==> !rx_over(old(self).view().kp, v0.failed_lh),
            kp_logged(old(self).view().h3s.conn.v_out_log(), old(self).view().kp),
            keyed(v0),
            h3_on(v0),
            v0.h3s.started ==> old(self).view().h3s.started,
            told_all(old(self).view()),
            old(self).view().h3s.conn.v_phase_spec() is Open ==> v0.h3s.conn.v_phase_spec() is Open,
            old(self).view().kp == v0.kp || (old(self).view().kp is Some <==> v0.kp is Some) && seals_in(old(self).view().h3s.conn, old(self).view().kp),
            old(b).n() >= 4 * k_h3s(),
        ensures
            final(self).wf(),
            final(self).s == old(self).s,
            final(self).view() == (SpecQuicServer {
                keys: final(self).view().keys,
                kp: kp_synced(final(self).view().keys, old(self).view().kp),
                sec: sec_synced(final(self).view().keys, old(self).view().sec),
                ..old(self).view()
            }),
            old(self).view().kp == v0.kp ==> qs_h3s_only(v0, final(self).view()),
            keys_synced(final(self).view()),
            old(b).n() - final(b).n() <= 4 * k_h3s(),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ended_same(SpecQuicServer { kp: self.view().kp, ..v0 }, v0);
            lemma_conn_ok_kept(SpecQuicServer { kp: self.view().kp, ..v0 }, self.view());
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_kept_elim(self.view().h3s.conn, v0.h3s.conn);
        }
        let ghost v1 = self.view();
        self.sync_keys(Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_taken_kept(v1.h3s.conn, v0.h3s.conn, v0.log);
            lemma_keyed_kept(v0, v1);
            assert(kp_pre(v1));
            lemma_kp_step_pre(v1, self.view());
            lemma_kp_inv_of(self.view());
            lemma_ended_same(self.view(), v1);
            lemma_kept_elim(v1.h3s.conn, v0.h3s.conn);
            lemma_h3_on_kept(v0, self.view());
        }
    }

    /// `d` protected under the keys and key phase held (`rfc_protect_datagram_kp`, `H3sKpApi::protect_kp`) into a
    /// `CapVec` reserved for a whole datagram.
    fn protect_copy(&mut self, d: &OutDatagram, Tracked(b): Tracked<&mut Budget>) -> (out: CapVec<u8>)
        requires
            out_datagram_len(d@) <= MAX_DATAGRAM,
            forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
            old(self).s.wf(),
            opt_kp_wf(old(self).kp),
            old(b).n() >= x_protect_copy(),
        ensures
            out.wf(),
            out@ == rfc_protect_datagram_kp(d@, old(self).view().keys, old(self).view().kp).0,
            out@.len() <= out_datagram_len(d@),
            opt_kp_wf(final(self).kp),
            *final(self) == (QuicServerG { kp: final(self).kp, ..*old(self) }),
            final(self).view() == (SpecQuicServer {
                kp: rfc_protect_datagram_kp(d@, old(self).view().keys, old(self).view().kp).1,
                ..old(self).view()
            }),
            old(b).n() - final(b).n() <= x_protect_copy(),
            final(b).asked() <= old(b).asked() + MAX_DATAGRAM + m_seal(d@.packets.len(), out_datagram_len(d@)),
    {
        proof {
            tls::ask::lemma_octets(MAX_DATAGRAM as nat);
        }
        // The buffer's slot writes (ruling R8).
        let mut out: CapVec<u8> = CapVec::with_slots_b(MAX_DATAGRAM, Tracked(b));
        proof {
            lemma_protect_le(d@);
            lemma_packets_count(d@.packets);
            assert(c_protect_pkt() * d@.packets.len() <= c_protect_pkt() * MAX_DATAGRAM as nat) by (nonlinear_arith)
                requires
                    d@.packets.len() <= MAX_DATAGRAM,
            ;
        }
        S::protect_kp(d, &self.keys, &mut self.kp, &mut out, Tracked(b));
        proof {
            assert(self.keys.deep_view() == old(self).view().keys);
            assert(out@ =~= rfc_protect_datagram_kp(d@, old(self).view().keys, old(self).view().kp).0);
            lemma_protect_kp_len(d@, old(self).view().keys, old(self).view().kp);
        }
        out
    }

    /// The key update when due and permitted (RFC 9001 §6.1, §6.5; `qs_initiate`) of `v0`, the state `transmit` was
    /// called in: `(confirmed, acked, pto)` are its `kp_inputs`, confirmed only while it is open, and nothing since has moved the key phase. `m0` is the state
    /// before the poll: the log of what was sent already holds the datagram polled, which this update comes before.
    #[verifier::spinoff_prover]
    fn initiate_kp(
        &mut self,
        now: u64,
        inputs: (bool, Option<u64>, u64),
        Ghost(v0): Ghost<SpecQuicServer>,
        Ghost(m0): Ghost<SpecQuicServer>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            opt_kp_wf(old(self).kp),
            kp_ok(v0),
            old(self).view() == (SpecQuicServer { h3s: old(self).view().h3s, ..m0 }),
            kp_ok(m0),
            with_kp(m0, v0) == m0,
            m0.keys == v0.keys,
            inputs == (
                v0.h3s.conn.v_live(PacketKind::OneRtt) && v0.h3s.conn.v_phase_spec() is Open,
                v0.h3s.conn.v_sent(PacketKind::OneRtt).largest_acked,
                v0.h3s.conn.v_pto_spec(),
            ),
            old(b).n() >= x_update(),
        ensures
            final(self).s == old(self).s,
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(final(self).kp),
            kp_ok(with_kp(m0, qs_initiate(v0, now))),
            final(self).view() == with_kp(old(self).view(), qs_initiate(v0, now)),
            old(b).n() - final(b).n() <= x_update(),
            final(b).asked() <= old(b).asked(),
    {
        let ghost u0 = self.view();
        let (confirmed, acked, pto) = inputs;
        let p0 = self.kp_phase();
        let mut nn = self.next_pair(Tracked(b));
        match self.kp.take() {
            Some(mut k) => {
                let ghost k0 = k.view();
                proof {
                    assert(hp_same(k0.next, nn@));
                }
                let did = k.initiate(&nn, confirmed, acked, now, pto, Tracked(b));
                proof {
                    quic::key_phase::KeyPhase::lemma_wf(&k);
                    assert(did == (v0.h3s.conn.v_phase_spec() is Open && ku_due(k0) && qs_may(v0, k0, now)));
                }
                self.kp = Some(k);
            },
            None => {},
        }
        nn.wipe();
        assert(nn@.rx.key == zeroed(16) && nn@.tx.key == zeroed(16));
        self.advance_sec(p0, Ghost(v0.kp), Tracked(b));
        proof {
            let v = self.view();
            assert(qs_nn(u0) == qs_nn(v0));
            if v0.kp is Some {
                assert(v.kp == qs_initiate(v0, now).kp);
                assert(kp_shifted(v0.kp, v.kp, qs_nn(v0)));
            }
            assert(v =~= with_kp(u0, qs_initiate(v0, now)));
            let m = with_kp(m0, qs_initiate(v0, now));
            assert(qs_nn(m0) == qs_nn(v0));
            assert(m.kp == v.kp && m.sec == v.sec);
            assert(keyed(m)) by {
                assert(m.kp == m0.kp || m.kp->Some_0.sent == 0);
                lemma_frames_refl(m0.h3s.conn);
                lemma_keyed_kept(m0, m);
            }
            lemma_moved_ok(m0, m, qs_nn(v0));
        }
    }

    /// A datagram's part of `seal`: our key update when due, then `d` protected under the keys and key phase then held.
    /// `m0` is the state before the poll, `v0` the one `transmit` was called in.
    #[verifier::spinoff_prover]
    fn seal_one(
        &mut self,
        d: &OutDatagram,
        now: u64,
        inputs: (bool, Option<u64>, u64),
        Ghost(v0): Ghost<SpecQuicServer>,
        Ghost(m0): Ghost<SpecQuicServer>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (out: CapVec<u8>)
        requires
            out_datagram_len(d@) <= MAX_DATAGRAM,
            forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
            old(self).s.wf(),
            opt_kp_wf(old(self).kp),
            old(self).view() == (SpecQuicServer { h3s: old(self).view().h3s, ..m0 }),
            kp_pre(m0),
            kp_ok(v0),
            with_kp(m0, v0) == m0,
            m0.keys == v0.keys,
            inputs == (
                v0.h3s.conn.v_live(PacketKind::OneRtt) && v0.h3s.conn.v_phase_spec() is Open,
                v0.h3s.conn.v_sent(PacketKind::OneRtt).largest_acked,
                v0.h3s.conn.v_pto_spec(),
            ),
            old(b).n() >= x_update() + x_protect_copy(),
        ensures
            final(self).s == old(self).s,
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(final(self).kp),
            out.wf(),
            out@.len() <= out_datagram_len(d@),
            kp_pre(with_kp(m0, qs_updated(v0, now, true))),
            sealed_as(with_kp(m0, qs_updated(v0, now, true)), final(self).view(), Some(d@), Some(d.path), out@),
            old(b).n() - final(b).n() <= x_update() + x_protect_copy(),
            final(b).asked() <= old(b).asked() + MAX_DATAGRAM + m_seal(d@.packets.len(), out_datagram_len(d@)),
    {
        hide(rfc_protect_datagram_kp);
        proof {
            reveal(sealed_as);
        }
        let ghost m = with_kp(m0, qs_updated(v0, now, true));
        self.initiate_kp(now, inputs, Ghost(v0), Ghost(m0), Tracked(b));
        proof {
            assert(self.view() =~= SpecQuicServer { h3s: self.view().h3s, ..m });
            assert(kp_pre(m));
        }
        let out = self.protect_copy(d, Tracked(b));
        proof {
            lemma_protect_keeps(d@, m.keys, m.kp);
            lemma_gen_sent(m.log, m.kp, self.view().kp, m.sec);
            lemma_slots_sent(m, SpecQuicServer { kp: self.view().kp, ..m });
            if let Some(k) = &self.kp {
                k.lemma_wf();
            }
        }
        out
    }

    /// `seal`'s end: the poll `dg` of `m` sent as `out` on `r`, the key slots synced.
    #[verifier::spinoff_prover]
    fn settle_sealed(
        &mut self,
        now: u64,
        Ghost(m): Ghost<SpecQuicServer>,
        Ghost(dg): Ghost<Option<quic::datagram::SpecOutDatagram>>,
        Ghost(r): Ghost<Option<PathId>>,
        Ghost(out): Ghost<Seq<u8>>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            stash_wf(old(self).stash),
            opt_kp_wf(old(self).kp),
            qsg_conn_ok(m),
            kp_pre(m),
            h3_on(m),
            h3s_step_transmit(m.h3s, old(self).view().h3s, now, dg),
            sealed_as(m, old(self).view(), dg, r, out),
            dg is Some ==> seals_in(old(self).view().h3s.conn, old(self).view().kp),
            old(b).n() >= 4 * k_h3s(),
        ensures
            final(self).wf(),
            qs_tx_kp(m, now, final(self).view(), r, out),
            final(self).view().h3s == old(self).view().h3s,
            old(b).n() - final(b).n() <= 4 * k_h3s(),
            final(b).asked() <= old(b).asked(),
    {
        hide(rfc_protect_datagram_kp);
        proof {
            reveal(sealed_as);
        }
        let ghost v1 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_transmit_facts(m.h3s, v1.h3s, now, dg);
            lemma_told_all(m, v1);
            lemma_polled_logged(m, v1.h3s, now, dg, v1.kp);
        }
        self.settle_keys(Ghost(m), Tracked(b));
        proof {
            let v = self.view();
            assert(v.h3s == v1.h3s);
            lemma_tx_sealed(m, now, v1, v, dg, r, out);
        }
    }

    /// The end of `seal`: the datagram is protected or there is none, and the key sync is left (split from it for the rlimit).
    #[verifier::spinoff_prover]
    fn seal_end(
        &mut self,
        now: u64,
        Ghost(v0): Ghost<SpecQuicServer>,
        Ghost(m0): Ghost<SpecQuicServer>,
        Ghost(dg): Ghost<Option<quic::datagram::SpecOutDatagram>>,
        Ghost(r): Ghost<Option<PathId>>,
        Ghost(out): Ghost<Seq<u8>>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            stash_wf(old(self).stash),
            opt_kp_wf(old(self).kp),
            qs_poll_close(v0, m0, now),
            qsg_conn_ok(m0),
            kp_pre(m0),
            h3_on(m0),
            quic::api::conn::conn_inv(m0.h3s.conn),
            kp_pre(with_kp(m0, qs_updated(v0, now, dg is Some))),
            h3s_step_transmit(m0.h3s, old(self).view().h3s, now, dg),
            sealed_as(with_kp(m0, qs_updated(v0, now, dg is Some)), old(self).view(), dg, r, out),
            old(b).n() >= 4 * k_h3s(),
        ensures
            final(self).wf(),
            qs_tx_kp(with_kp(m0, qs_updated(v0, now, r is Some)), now, final(self).view(), r, out),
            r is Some ==> out.len() == quic::datagram::packets_len(final(self).view().h3s.conn.v_out_log().last().packets),
            !quic::conn::v_has_records(old(self).view().h3s.conn) ==> !quic::conn::v_has_records(final(self).view().h3s.conn),
            old(b).n() - final(b).n() <= 4 * k_h3s(),
            final(b).asked() <= old(b).asked(),
    {
        let ghost m = with_kp(m0, qs_updated(v0, now, dg is Some));
        proof {
            self.s.lemma_wf();
            lemma_seal_ends(v0, m0, m, self.view(), now, dg, r, out);
        }
        self.settle_sealed(now, Ghost(m), Ghost(dg), Ghost(r), Ghost(out), Tracked(b));
    }

    /// `transmit` past AEAD_LIMIT_REACHED's close: `H3ServerApi::transmit`, then for a datagram our key update when due
    /// and the datagram protected under the keys and key phase then held, then the key sync (`qs_tx_kp`).
    #[verifier::spinoff_prover]
    fn seal(&mut self, now: u64, inputs: (bool, Option<u64>, u64), Ghost(v0): Ghost<SpecQuicServer>, Tracked(b): Tracked<
        &mut Budget,
    >) -> (r: (Option<PathId>, CapVec<u8>))
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            stash_wf(old(self).stash),
            opt_kp_wf(old(self).kp),
            qsg_conn_ok(old(self).view()),
            kp_pre(old(self).view()),
            kp_ok(v0),
            h3_on(old(self).view()),
            with_kp(old(self).view(), v0) == old(self).view(),
            old(self).view().keys == v0.keys,
            qs_poll_close(v0, old(self).view(), now),
            inputs == (
                v0.h3s.conn.v_live(PacketKind::OneRtt) && v0.h3s.conn.v_phase_spec() is Open,
                v0.h3s.conn.v_sent(PacketKind::OneRtt).largest_acked,
                v0.h3s.conn.v_pto_spec(),
            ),
            old(b).n() >= x_seal(),
        ensures
            final(self).wf(),
            r.1.wf(),
            qs_tx_kp(with_kp(old(self).view(), qs_updated(v0, now, r.0 is Some)), now, final(self).view(), r.0, r.1@),
            // Every packet logged is in the bytes.
            !quic::conn::v_has_records(old(self).view().h3s.conn) ==> !quic::conn::v_has_records(final(self).view().h3s.conn),
            r.0 is Some ==> r.1@.len() == quic::datagram::packets_len(final(self).view().h3s.conn.v_out_log().last().packets),
            old(b).n() - final(b).n() <= x_seal(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_transmit() + MAX_DATAGRAM + m_seal(3, MAX_DATAGRAM as nat),
    {
        let ghost m0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_dgram_le(self.s.mem_len());
        }
        let dg = self.s.transmit(now, Tracked(b));
        let ghost mm = self.view();
        let ghost dv = quic::h3_server_api::h3s_out_view(dg);
        let ghost m = with_kp(m0, qs_updated(v0, now, dg is Some));
        proof {
            // What it says of the poll itself is not needed here (rlimit).
            assert(kept(m0.h3s, mm.h3s) && h3s_conn_only(m0.h3s, mm.h3s) && (dv matches Some(d) ==> out_datagram_len(d)
                <= MAX_DATAGRAM && forall|i: int| 0 <= i < d.packets.len() ==> protect_ok(#[trigger] d.packets[i]))) by {
                lemma_transmit_facts(m0.h3s, mm.h3s, now, dv);
            }
            self.s.lemma_wf();
        }
        assert(!quic::conn::v_has_records(m0.h3s.conn) ==> !quic::conn::v_has_records(mm.h3s.conn)) by {
            reveal(quic::api_spec::h3s_compose::h3s_step_transmit);
        }
        let (r, out) = match dg {
            Some(d) => {
                let out = self.seal_one(&d, now, inputs, Ghost(v0), Ghost(m0), Tracked(b));
                (Some(d.path), out)
            },
            None => {
                proof {
                    assert(m =~= m0);
                    lemma_sealed_none(m0, mm);
                }
                tick(Tracked(b), 1);
                (None, CapVec::new(0))
            },
        };
        self.seal_end(now, Ghost(v0), Ghost(m0), Ghost(dv), Ghost(r), Ghost(out@), Tracked(b));
        (r, out)
    }

    /// The end of `transmit_run`, from what `seal` leaves (split from it for the rlimit).
    proof fn lemma_run_end(&self, v0: SpecQuicServer, m0: SpecQuicServer, now: u64, r: Option<PathId>, out: Seq<u8>)
        requires
            self.wf(),
            qs_inv(v0),
            crate::api_spec::qs_gone::timer_told(v0),
            quic::api::conn::conn_inv(v0.h3s.conn),
            crate::api_spec::qs_tls::ran_ok(v0.log, v0.tls),
            crate::api_spec::qs_tls::done_told(v0.h3s.conn, crate::api_spec::qs_tls::answers(v0.log)),
            qs_poll_close(v0, m0, now),
            qs_tx_kp(with_kp(m0, qs_updated(v0, now, r is Some)), now, self.view(), r, out),
            r is Some ==> out.len() == quic::datagram::packets_len(self.view().h3s.conn.v_out_log().last().packets),
            quic::conn::conn_ld_ok(v0.v_conn_spec()),
        ensures
            transmit_step(v0, now, self.view(), r, out),
    {
        self.s.lemma_wf();
        assert(h3s_held_ok(self.view().h3s));
        lemma_inv_pn(self.view().h3s.conn);
        assert(v_tls_sent(self.view())) by { self.lemma_wf(); }
        self.lemma_credit();
        lemma_run_composes(v0, m0, now, self.view(), r, out);
    }

    /// `transmit` within its parts' charges: AEAD_LIMIT_REACHED when due, then the poll and what it seals.
    #[verifier::spinoff_prover]
    fn transmit_run(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: (Option<PathId>, CapVec<u8>))
        requires
            old(self).wf(),
            old(b).n() >= x_pre() + x_seal(),
        ensures
            final(self).wf(),
            r.1.wf(),
            transmit_step(old(self).view(), now, final(self).view(), r.0, r.1@),
            !quic::conn::v_has_records(old(self).view().h3s.conn) ==> !quic::conn::v_has_records(final(self).view().h3s.conn),
            old(b).n() - final(b).n() <= x_pre() + x_seal(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_transmit() + MAX_DATAGRAM + m_seal(3, MAX_DATAGRAM as nat) + m_h3s_close(0),
    {
        let ghost v0 = self.view();
        proof {
            self.lemma_timer();
            self.lemma_wf();
            self.s.lemma_wf();
            lemma_dgram_le(self.s.mem_len());
        }
        let (live, acked, pto) = self.s.kp_inputs(Tracked(b));
        // A connection that is over updates no more (docs/rca/2026-12-24-update-after-the-end.md).
        let ph = self.s.phase(Tracked(b));
        let inputs = (live && matches!(ph, Phase::Open), acked, pto);
        self.poll_close(now, Tracked(b));
        let ghost m0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_run_closed(v0, m0, now);
        }
        // A close takes no step of loss recovery.
        assert(!quic::conn::v_has_records(v0.h3s.conn) ==> !quic::conn::v_has_records(m0.h3s.conn)) by {
            reveal(quic::api_spec::conn_step::conn_step_close);
        }
        let (r, out) = self.seal(now, inputs, Ghost(v0), Tracked(b));
        proof {
            self.lemma_run_end(v0, m0, now, r, out@);
        }
        (r, out)
    }

    /// The next datagram, protected under the keys and key phase held (`rfc_protect_datagram_kp`), copied into its
    /// `CapVec`.
    #[verifier::spinoff_prover]
    pub fn transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: (Option<PathId>, CapVec<u8>))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(MAX_DATAGRAM as nat, old(self).mem_len()),
        ensures
            final(self).wf(),
            r.1.wf(),
            transmit_step(old(self).view(), now, final(self).view(), r.0, r.1@),
            !quic::conn::v_has_records(old(self).view().h3s.conn) ==> !quic::conn::v_has_records(final(self).view().h3s.conn),
            old(b).n() - final(b).n() <= x_qs_bytes(MAX_DATAGRAM as nat, old(self).mem_len()),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_transmit(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_transmit(self.s.mem_len(), self.mem_len());
        }
        self.transmit_run(now, Tracked(b))
    }

    /// `on_timeout`'s last step: the key phase's timer (RFC 9001 §6.5).
    #[verifier::spinoff_prover]
    fn kp_timeout(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= quic::api::cost::x_conn(0),
        ensures
            final(self).wf(),
            final(self).view() == (SpecQuicServer { kp: final(self).view().kp, ..old(self).view() }),
            final(self).view().kp == (if old(self).view().kp is Some {
                Some(kp_timeout_next(old(self).view().kp->Some_0, now))
            } else {
                None
            }),
            quic::conn::later(qs_kp_deadline(final(self).view()), now),
            old(b).n() - final(b).n() <= quic::api::cost::x_conn(0),
            final(b).asked() <= old(b).asked(),
    {
        let ghost v1 = self.view();
        proof {
            self.s.lemma_wf();
        }
        match self.kp.take() {
            Some(mut k) => {
                let ghost k0 = k.view();
                proof {
                    k.lemma_wf();
                }
                k.on_timeout(now, Tracked(b));
                proof {
                    k.lemma_wf();
                    lemma_kp_timeout_next(k0, k.view(), now);
                }
                self.kp = Some(k);
            },
            None => {},
        }
        proof {
            self.s.lemma_wf();
            let v = self.view();
            lemma_gen_moved(v1.log, v1.kp, v.kp, v1.sec);
            lemma_slots_sent(v1, v);
            lemma_logged_same(v1.h3s.conn.v_out_log(), v1.kp, v.kp);
            lemma_frames_refl(v1.h3s.conn);
            assert(seals_in(v1.h3s.conn, v1.kp)) by {
                reveal(keyed);
            }
            assert(v1.kp matches Some(k) ==> v.kp->Some_0.sent == k.sent);
            lemma_keyed_kept(v1, v);
            assert(kp_pre(v));
            lemma_kp_inv_of(v);
            lemma_ended_same(v, v1);
            lemma_h3_on_quiet(v1, v);
        }
    }

    #[verifier::spinoff_prover]
    pub fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], ids: bool, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<
        AppEvent,
    >)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(qs_events(old(self).view()), old(self).mem_len()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            timeout_step(old(self).view(), now, rand@, final(self).view(), ev@),
            old(b).n() - final(b).n() <= x_qs_bytes(qs_events(old(self).view()), old(self).mem_len()),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_timeout(),
            // no draw for connection IDs: none is issued (RFC 9000 §5.1.1)
            !ids ==> final(self).view().h3s.conn.cids.issued_g == old(self).view().h3s.conn.cids.issued_g,
            // RFC 9000 §5.1.1: with a draw, an ID still short was refused a real repeat, or was short before a redraw not due.
            ids && final(self).view().h3s.conn.v_phase_spec() is Open ==> quic::api_spec::conn_paths::v_short_refused(old(self).view().h3s.conn, final(self).view().h3s.conn, rand@),
    {
        let ghost v0 = self.view();
        proof {
            self.lemma_timer();
            self.s.lemma_wf();
            lemma_ledger_timeout(qs_events(v0), self.s.mem_len(), self.mem_len());
        }
        let ev = self.s.on_timeout(now, rand, ids, Tracked(b));
        proof {
            lemma_timeout_kept(v0.h3s, self.view().h3s, now, rand@, Seq::empty(), ev@);
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        self.kp_timeout(now, Tracked(b));
        proof {
            self.s.lemma_wf();
            assert(qs_kp_timeout(v0, self.view(), now));
            self.lemma_few();
            assert(quic::api_spec::conn_fed::trs_lawful(self.view().v_conn_spec())) by {
                reveal(quic::api::conn::conn_inv);
            }
            lemma_timeout_composes(v0, now, rand@, self.view(), ev@);
        }
        ev
    }

    #[verifier::spinoff_prover]
    pub fn send_response(&mut self, id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (res: (
        Result<(), SendError>,
        CapVec<AppEvent>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_respond(resp@, old(self).mem_len()),
        ensures
            final(self).wf(),
            res.1.wf(),
            res.1.cap() == 0,
            respond_step(old(self).view(), id, resp@, fin, final(self).view(), res.1@, res.0),
            res.0 matches Err(e) ==> allowed_qs_send_err(old(self).view(), id, resp@, fin, e),
            old(b).n() - final(b).n() <= x_qs_respond(resp@, old(self).mem_len()),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_respond(fields_size(resp_fields(resp@)) as nat + resp@.body.len()),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_respond(resp@, self.s.mem_len(), self.mem_len());
        }
        let res = self.s.send_response(id, resp, fin, Tracked(b));
        proof {
            lemma_respond_kept(v0.h3s, self.view().h3s, id, resp@, fin, Seq::empty(), res.1@, res.0);
            lemma_told_all(v0, self.view());
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_respond_composes(v0, id, resp@, fin, self.view(), res.1@, res.0);
        }
        res
    }

    #[verifier::spinoff_prover]
    pub fn send_body(&mut self, id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (res: (
        Result<usize, SendError>,
        CapVec<AppEvent>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_body(data@.len() as nat, old(self).mem_len()),
        ensures
            final(self).wf(),
            res.1.wf(),
            res.1.cap() == 0,
            send_body_step(old(self).view(), id, data@, fin, final(self).view(), res.1@, res.0),
            res.0 matches Err(e) ==> allowed_qs_body_err(old(self).view(), id, data@, e),
            old(b).n() - final(b).n() <= x_qs_body(data@.len() as nat, old(self).mem_len()),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_body(data@.len() as nat),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_body(data@.len() as nat, self.s.mem_len(), self.mem_len());
        }
        let res = self.s.send_body(id, data, fin, Tracked(b));
        proof {
            lemma_body_kept(v0.h3s, self.view().h3s, id, data@, fin, Seq::empty(), res.1@, res.0);
            lemma_told_all(v0, self.view());
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_send_body_composes(v0, id, data@, fin, self.view(), res.1@, res.0);
        }
        res
    }

    /// GOAWAY (RFC 9114 §5.2), through `H3ServerApi::shutdown`: a started h3's client is told that no further request is
    /// accepted. Before h3 starts there is nothing to send it on.
    #[verifier::spinoff_prover]
    pub fn goaway(&mut self, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<AppEvent>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_body(0, old(self).mem_len()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() == 0,
            qs_goaway_step(old(self).view(), final(self).view(), ev@),
            old(self).view().h3s.started ==> qs_told(final(self).view()),
            old(b).n() - final(b).n() <= x_qs_body(0, old(self).mem_len()),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_goaway(),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_body(0, self.s.mem_len(), self.mem_len());
        }
        let ev = self.s.shutdown(Tracked(b));
        proof {
            lemma_shutdown_kept(v0.h3s, self.view().h3s, Seq::empty(), ev@);
            lemma_told_all(v0, self.view());
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            self.s.lemma_wf();
        }
        ev
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
    //# An endpoint that completes a
    //# graceful shutdown SHOULD use the H3_NO_ERROR error code when closing
    //# the connection.
    /// The server's own end of the connection: CONNECTION_CLOSE with H3_NO_ERROR (RFC 9114 §5.2, §8.1).
    #[verifier::spinoff_prover]
    pub fn end(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_body(0, old(self).mem_len()),
        ensures
            final(self).wf(),
            qs_end_step(old(self).view(), final(self).view(), now),
            old(b).n() - final(b).n() <= x_qs_body(0, old(self).mem_len()),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_small(),
    {
        let ghost v0 = self.view();
        proof {
            self.lemma_timer();
            self.s.lemma_wf();
            lemma_ledger_end(self.s.mem_len(), self.mem_len());
        }
        let e: [u8; 0] = [];
        proof {
            self.lemma_on();
        }
        self.s.close(H3_NO_ERROR, true, &e, now, Tracked(b));
        proof {
            assert(e@ =~= Seq::<u8>::empty());
            let c = self.view().h3s.conn;
            lemma_keeps_later_crypto_kept(c, v0.h3s.conn);
            lemma_keeps_later_live_drained(c, v0.h3s.conn);
            lemma_kept_elim(c, v0.h3s.conn);
            lemma_tp_kept_of(c, v0.h3s.conn);
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            self.s.lemma_wf();
        }
    }

    #[verifier::spinoff_prover]
    pub fn poll_cid_updates(&mut self, Tracked(b): Tracked<&mut Budget>) -> (out: CapVec<CidUpdate>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(
                old(self).view().v_conn_spec().v_updates_spec().len() * (MAX_CID_LEN as nat + 16),
                old(self).mem_len(),
            ),
        ensures
            final(self).wf(),
            out.wf(),
            qs_poll_cids_step(old(self).view(), final(self).view(), out@),
            old(b).n() - final(b).n() <= x_qs_bytes(
                old(self).view().v_conn_spec().v_updates_spec().len() * (MAX_CID_LEN as nat + 16),
                old(self).mem_len(),
            ),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_cids(),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_ledger_cids(v0.v_conn_spec().v_updates_spec().len(), self.s.mem_len(), self.mem_len());
        }
        let out = self.s.poll_cid_updates(Tracked(b));
        proof {
            lemma_keeps_later_crypto_kept(self.view().h3s.conn, v0.h3s.conn);
            lemma_keeps_later_live_drained(self.view().h3s.conn, v0.h3s.conn);
            lemma_kept_elim(self.view().h3s.conn, v0.h3s.conn);
            crate::closing::lemma_close_same(v0.h3s.conn, self.view().h3s.conn);
            lemma_tp_kept_same(self.view().h3s.conn, v0.h3s.conn);
            lemma_told_all(v0, self.view());
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            assert(qs_ensures_poll_cid_updates(v0, self.view(), Seq::empty(), out@));
            self.s.lemma_wf();
        }
        out
    }

    #[verifier::spinoff_prover]
    /// `on_reset_candidate` on a connection with no stream event waiting: it drains, and HTTP/3 is not pumped, for it has
    /// nothing to hear (RFC 9000 §10.2.2).
    #[verifier::spinoff_prover]
    pub fn on_reset_quiet(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).view().h3s.conn.v_events_spec().len() == 0,
            old(self).view().v_conn_spec().v_phase_spec() is Open,
            old(self).view().v_conn_spec().v_reset_matches_on(tail@, path),
            old(b).n() >= x_qs_bytes(qs_events(old(self).view()) + B_PUMP as nat, old(self).mem_len()),
        ensures
            // it arms no timer that is due (RFC 9000 §10.2: the draining period lasts)
            now < u64::MAX && old(self).view().v_conn_spec().v_timers_later(now) ==> final(self).view().v_conn_spec().v_timers_later(now),
            // the key phase goes with its keys, or stays: no deadline of it is new
            final(self).view().kp is None || final(self).view().kp == old(self).view().kp,
            quic::conn::v_has_records(final(self).view().h3s.conn) == quic::conn::v_has_records(old(self).view().h3s.conn),
            final(self).wf(),
            final(self).view().v_conn_spec().v_phase_spec() is Draining,
            qs_ensures_on_reset_candidate(old(self).view(), final(self).view(), tail@, now, Seq::empty(), Seq::empty()),
            qs_reset_at(old(self).view(), tail@, path, now, final(self).view(), Seq::empty()),
            qs_reset_step(old(self).view(), tail@, now, final(self).view(), Seq::empty()),
            old(b).n() - final(b).n() <= x_qs_bytes(qs_events(old(self).view()) + B_PUMP as nat, old(self).mem_len()),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_reset_quiet(),
    {
        let ghost v0 = self.view();
        proof {
            self.lemma_timer();
            self.s.lemma_wf();
            lemma_ledger_reset(qs_events(v0), self.s.mem_len(), self.mem_len());
        }
        self.s.on_reset_candidate(tail, path, now, Tracked(b));
        let ghost m = self.view().h3s;
        proof {
            lemma_unfold_v_events_spec(m.conn);
            lemma_unfold_v_events_spec(v0.h3s.conn);
            self.s.lemma_wf();
            lemma_pump_le(qs_events(v0), self.s.mem_len());
            assert(m.conn.v_phase_spec() is Draining);
            assert(m.conn.v_events_spec().len() == 0);
            quic::h3_server_api::lemma_pump_idle(m);
        }
        let ghost ev = Seq::<AppEvent>::empty();
        proof {
            crate::told::lemma_told_conn(v0.h3s, m);
            crate::told::lemma_told_pump(m, m, Seq::empty(), ev);
            crate::told::lemma_told_trans(v0.h3s, m, m);
            lemma_pump_kept(m, m, Seq::empty(), ev);
            lemma_tp_kept_of(m.conn, v0.h3s.conn);
            lemma_crypto_kept_trans(m.conn, m.conn, v0.h3s.conn);
            assert(v_drained_kept(m.conn, v0.h3s.conn));
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            crate::told::lemma_told_of(v0, self.view());
            crate::talked::lemma_quiet_pump(v0.h3s, m, m, ev);
            crate::cids::lemma_reset_ended(v0.h3s.conn, m, m, ev);
            crate::ended::lemma_left_pump(m, m, Seq::empty(), ev);
            reveal(qs_left_kept);
            assert(qs_ensures_on_reset_candidate(v0, self.view(), tail@, now, Seq::empty(), ev));
            assert(conn_step_on_reset_candidate(v0.h3s.conn, m.conn, tail@, now) && conn_reset_at(v0.h3s.conn, m.conn, tail@, path) && h3s_conn_only(v0.h3s, m)
                && h3s_step_pump(m, self.view().h3s, Seq::empty(), ev));
            self.lemma_few();
            reveal(qs_reset_step);
            assert(qs_reset_at(v0, tail@, path, now, self.view(), ev));
        }
    }

    pub fn on_reset_candidate(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<
        AppEvent,
    >)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(qs_events(old(self).view()) + B_PUMP as nat, old(self).mem_len()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            qs_ensures_on_reset_candidate(old(self).view(), final(self).view(), tail@, now, Seq::empty(), ev@),
            qs_reset_at(old(self).view(), tail@, path, now, final(self).view(), ev@),
            qs_reset_step(old(self).view(), tail@, now, final(self).view(), ev@),
            old(b).n() - final(b).n() <= x_qs_bytes(qs_events(old(self).view()) + B_PUMP as nat, old(self).mem_len()),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_reset(),
    {
        let ghost v0 = self.view();
        proof {
            self.lemma_timer();
            self.s.lemma_wf();
            lemma_ledger_reset(qs_events(v0), self.s.mem_len(), self.mem_len());
        }
        self.s.on_reset_candidate(tail, path, now, Tracked(b));
        let ghost m = self.view().h3s;
        proof {
            lemma_unfold_v_events_spec(m.conn);
            lemma_unfold_v_events_spec(v0.h3s.conn);
            assert(h3s_pending_events(m) == h3s_pending_events(v0.h3s));
            self.s.lemma_wf();
            lemma_pump_le(qs_events(v0), self.s.mem_len());
        }
        let ev = self.s.pump(Tracked(b));
        proof {
            crate::told::lemma_told_conn(v0.h3s, m);
            crate::told::lemma_told_pump(m, self.view().h3s, Seq::empty(), ev@);
            crate::told::lemma_told_trans(v0.h3s, m, self.view().h3s);
            lemma_pump_kept(m, self.view().h3s, Seq::empty(), ev@);
            lemma_tp_kept_of(m.conn, v0.h3s.conn);
            lemma_crypto_kept_trans(self.view().h3s.conn, m.conn, v0.h3s.conn);
            assert(v_drained_kept(self.view().h3s.conn, v0.h3s.conn));
        }
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            crate::told::lemma_told_of(v0, self.view());
            crate::talked::lemma_quiet_pump(v0.h3s, m, self.view().h3s, ev@);
            crate::cids::lemma_reset_ended(v0.h3s.conn, m, self.view().h3s, ev@);
            crate::ended::lemma_left_pump(m, self.view().h3s, Seq::empty(), ev@);
            reveal(qs_left_kept);
            assert(qs_ensures_on_reset_candidate(v0, self.view(), tail@, now, Seq::empty(), ev@));
            assert(conn_step_on_reset_candidate(v0.h3s.conn, m.conn, tail@, now) && conn_reset_at(v0.h3s.conn, m.conn, tail@, path) && h3s_conn_only(v0.h3s, m)
                && h3s_step_pump(m, self.view().h3s, Seq::empty(), ev@));
            self.lemma_few();
            reveal(qs_reset_step);
            assert(qs_reset_at(v0, tail@, path, now, self.view(), ev@));
        }
        ev
    }

    pub fn next_timeout(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            qs_next_timeout_kp(self.view(), r),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            S::capped() ==> final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_next_timeout(self.s.mem_len(), self.mem_len());
        }
        let a = self.s.next_timeout(Tracked(b));
        let ph = self.s.phase(Tracked(b));
        let r = if matches!(ph, Phase::Closed) {
            a
        } else {
            let d = match &self.kp {
                Some(k) => {
                    proof {
                        k.lemma_wf();
                    }
                    k.deadline(Tracked(b))
                },
                None => None,
            };
            match (a, d) {
                (Some(x), Some(y)) => Some(if x <= y {
                    x
                } else {
                    y
                }),
                (None, _) => d,
                (_, None) => a,
            }
        };
        proof {
            lemma_next_timeout_kp(self.view(), a, r);
        }
        r
    }

    /// N3: nothing backlogged and the connection `conn_droppable`.
    pub fn is_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (!self.view().v_has_backlog_spec() && conn_droppable(self.view().v_conn_spec())),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        // Cheaper than `has_backlog`: a droppable connection is Closed, so only the recovery's backlog and h3's tables
        // can remain (`v_has_backlog_spec`); three getters in all.
        if !self.s.conn_droppable(Tracked(b)) {
            return false;
        }
        // An ended connection takes no more bytes.
        proof { reveal(h3s_flush_due); }
        if self.s.has_backlog(Tracked(b)) {
            return false;
        }
        self.s.h3_droppable(Tracked(b))
    }

    /// Whether h3 has started, so that `goaway` can tell the client.
    pub fn h3_started(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == self.view().h3s.started,
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        self.s.h3_started(Tracked(b))
    }

    /// The connection's phase is Open.
    pub fn is_open(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().v_conn_spec().v_phase_spec() is Open),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        let ph = self.s.phase(Tracked(b));
        matches!(ph, Phase::Open)
    }

    /// N1: the connection's phase is Closed.
    pub fn events_waiting(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().h3s.conn.v_events_spec().len() > 0),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        self.s.events_waiting(Tracked(b))
    }

    pub fn reset_matches_on(&self, tail: &[u8; 16], path: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == self.view().v_conn_spec().v_reset_matches_on(tail@, path),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        self.s.reset_matches_on(tail, path, Tracked(b))
    }

    pub fn taken_mark(&self, Tracked(b): Tracked<&mut Budget>) -> (r: quic::taken_mark::TakenMark)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == quic::taken_mark::taken_mark_of(self.view().v_conn_spec()),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        self.s.taken_mark(Tracked(b))
    }

    pub fn keeps_datagram(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().stash is Some),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        self.stash.is_some()
    }

    pub fn is_closed(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().v_conn_spec().v_phase_spec() is Closed),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        let ph = self.s.phase(Tracked(b));
        matches!(ph, Phase::Closed)
    }

    /// N2: 1-RTT keys are live.
    pub fn is_established(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == self.view().v_conn_spec().v_live(PacketKind::OneRtt),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        self.s.is_live(PacketKind::OneRtt, Tracked(b))
    }

    /// Path `q` is one of the connection's (RFC 9000 §9): a packet that opened came on it. In O(1).
    pub fn has_path(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == quic::api_spec::conn_paths::conn_paths(self.view().v_conn_spec()).contains(q),
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(self.view().h3s.conn, q);
            quic::api_spec::conn_paths::lemma_conn_paths(self.view().v_conn_spec());
        }
        self.s.has_path(q, Tracked(b))
    }

    /// The connection's tokens with the paths they count on (`ConnApi::token_marks`).
    pub fn token_marks(&self, Tracked(b): Tracked<&mut Budget>) -> (r: quic::cid::TokenMarks)
        requires
            self.wf(),
            old(b).n() >= quic::api::conn::X_TAKES,
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= quic::api::conn::X_TAKES,
            forall|t: Seq<u8>, q: PathId| #[trigger] self.view().h3s.conn.v_reset_matches_on(t, q) <==> exists|i: int|
                0 <= i < 8 && #[trigger] quic::cid::marked_at(r@, i, t, q),
    {
        proof {
            self.s.lemma_wf();
        }
        self.s.token_marks(Tracked(b))
    }

    /// Whether `tail` is a Stateless Reset for the connection on path `q` (`ConnApi::takes_reset`).
    pub fn takes_reset(&self, tail: &[u8; 16], q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= quic::api::conn::X_TAKES,
        ensures
            r == self.view().h3s.conn.v_reset_matches_on(tail@, q),
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= quic::api::conn::X_TAKES,
    {
        proof {
            self.s.lemma_wf();
        }
        self.s.takes_reset(tail, q, Tracked(b))
    }

    /// The first connection ID the connection drew (RFC 9000 §5.1), the one its long headers carry: always one of its own.
    pub fn first_cid(&self, Tracked(b): Tracked<&mut Budget>) -> (r: [u8; 8])
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            self.view().h3s.conn.cids.issued_g.len() > 0 && r@ == self.view().h3s.conn.cids.issued_g[0],
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        self.s.first_cid(Tracked(b))
    }

    /// D13's backlog: the connection's (`H3ServerApi::has_backlog`), or, while open, unread CRYPTO bytes at a level at
    /// or above TLS's.
    pub fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().v_has_backlog_spec() || h3s_req_due(self.view().h3s) || h3s_flush_due(self.view().h3s)),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        if self.s.has_backlog(Tracked(b)) {
            return true;
        }
        let ph = self.s.phase(Tracked(b));
        if !matches!(ph, Phase::Open) {
            // Ruling QSG-R3: h3's tables drain once the connection has left Open.
            return !self.s.h3_droppable(Tracked(b));
        }
        let r = (matches!(self.level, Level::Initial) && self.s.crypto_unread(PacketKind::Initial, Tracked(b)) > 0)
            || (!matches!(self.level, Level::OneRtt) && self.s.crypto_unread(PacketKind::Handshake, Tracked(b)) > 0)
            || self.s.crypto_unread(PacketKind::OneRtt, Tracked(b)) > 0;
        r
    }

    /// C34 (ruling COORD-R6): the glue's held request of least stream ID, when one is due.
    pub fn next_request(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(u64, &h3::head::SecRequest)>)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            (r is Some) == h3s_req_due(self.view().h3s),
            r matches Some(p) ==> self.view().h3s.held.contains_key(p.0) && self.view().h3s.held[p.0] == p.1@
                && p.1.wf(),
            r matches Some(p) ==> h3s_next_req(self.view().h3s, p.0),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
        }
        self.s.next_request(Tracked(b))
    }

    /// A Closed connection's CRYPTO stores and its Initial and Handshake send contexts to their teardown slots
    /// (`crypto_drop`, then `discard_closed`), then the key sync. A no-op unless Closed.
    #[verifier::spinoff_prover]
    /// Whether loss recovery has a record still to process (`H3ServerApi::has_records`).
    pub fn has_records(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= quic::api::cost::x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= quic::api::cost::x_conn(0),
            r == quic::conn::v_has_records(self.view().v_conn_spec()),
    {
        proof {
            self.s.lemma_wf();
        }
        self.s.has_records(Tracked(b))
    }

    /// One record of loss recovery's queue (`H3ServerApi::count_record`), then the key slots' sync.
    #[verifier::spinoff_prover]
    pub fn count_record(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= crate::api::x_qs_count(),
        ensures
            final(self).wf(),
            crate::api::qs_count_step(old(self).view(), final(self).view()),
            v_rec_measure(old(self).view().v_conn_spec()) <= 2 * quic::api::recovery::MAX_RECORDS,
            quic::conn::v_has_records(old(self).view().v_conn_spec()) ==> v_rec_measure(final(self).view().v_conn_spec())
                < v_rec_measure(old(self).view().v_conn_spec()),
            old(b).n() - final(b).n() <= crate::api::x_qs_count(),
            sized() && S::capped() ==> final(b).asked() + quic::api_spec::mem_ask::m_c_weight() * v_rec_measure(
                final(self).view().v_conn_spec()) <= old(b).asked() + quic::api_spec::mem_ask::m_c_weight() * v_rec_measure(
                old(self).view().v_conn_spec()),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            self.lemma_timer();
        }
        self.s.count_record(Tracked(b));
        let ghost c2 = self.s.view().conn;
        proof {
            self.s.lemma_wf();
            assert(c2.v_crypto_kept(v0.h3s.conn));
            assert(c2.v_phase_spec() == v0.h3s.conn.v_phase_spec());
            assert(c2.v_live(PacketKind::OneRtt) == v0.h3s.conn.v_live(PacketKind::OneRtt));
            lemma_tp_kept_of(c2, v0.h3s.conn);
            lemma_told_all(v0, self.view());
        }
        let ghost h2 = self.s.view();
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            assert(self.view().h3s == h2);
            self.s.lemma_wf();
        }
    }

    pub fn retire(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_call(old(self).mem_len()),
        ensures
            final(self).wf(),
            qs_retire_step(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_qs_call(old(self).mem_len()),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_small(),
    {
        let ghost v0 = self.view();
        let ghost b0 = b.n();
        proof {
            self.s.lemma_wf();
            lemma_ledger_retire(self.mem_len());
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let ph = self.s.phase(Tracked(b));
        if matches!(ph, Phase::Closed) {
            proof {
                lemma_bpump_le(self.s.mem_len());
            }
            self.s.crypto_drop(Tracked(b));
            let ghost c1 = self.s.view().conn;
            proof {
                self.s.lemma_wf();
                lemma_bpump_le(self.s.mem_len());
            }
            self.s.discard_closed(Tracked(b));
            proof {
                lemma_crypto_kept_trans(self.s.view().conn, c1, v0.h3s.conn);
                // a Closed connection is short of no ID, so both steps keep it armed and due (`conn_cids_by`)
                assert(quic::api_spec::conn_paths::v_armed_kept(v0.h3s.conn, c1) && quic::api_spec::conn_paths::v_due_kept(v0.h3s.conn, c1)) by {
                    reveal(quic::api_spec::conn_paths::v_armed);
                    reveal(quic::api_spec::conn_paths::v_due);
                }
                assert(quic::api_spec::conn_paths::v_armed_kept(c1, self.s.view().conn) && quic::api_spec::conn_paths::v_due_kept(
                    c1, self.s.view().conn)) by {
                    reveal(quic::api_spec::conn_paths::v_armed);
                    reveal(quic::api_spec::conn_paths::v_due);
                }
                assert(quic::conn::conn_cids_by(v0.h3s.conn, c1, Seq::empty()));
                assert(quic::conn::conn_cids_by(c1, self.s.view().conn, Seq::empty()));
                quic::conn::lemma_cids_by_trans(v0.h3s.conn, c1, self.s.view().conn, Seq::empty());
                if v0.h3s.conn.v_closed_retired() {
                    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_updates_spec(v0.h3s.conn);
                    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_updates_spec(c1);
                    crate::ended::lemma_swept_same(v0, SpecQuicServer { h3s: self.s.view(), ..v0 });
                }
                quic::api_spec::conn_on::lemma_on_kept(v0.h3s.conn, c1);
                quic::api_spec::conn_on::lemma_on_kept(c1, self.s.view().conn);
                quic::api_spec::conn_on::lemma_on_trans(v0.h3s.conn, c1, self.s.view().conn);
                assert(quic::api_spec::conn_fed::conn_fed(v0.h3s.conn, self.s.view().conn, None, 0)) by {
                    reveal(quic::conn::conn_rec_kept);
                    quic::api_spec::conn_fed::lemma_fed_kept(v0.h3s.conn, self.s.view().conn, None, 0);
                }
            }
            // Closed teardown: the teardown the retired connection holds, freed whole.
            let ghost h1 = self.s.view();
            let ghost d1 = h1.conn;
            proof {
                self.s.lemma_wf();
                assert(forall|k: PacketKind| #[trigger] c1.v_crypto_held(k) == 0);
                assert(d1.v_closed_retired());
                lemma_bpump_le(self.s.mem_len());
            }
            self.s.free_closed(Tracked(b));
            proof {
                let d2 = self.s.view().conn;
                lemma_crypto_kept_trans(d2, d1, v0.h3s.conn);
                quic::conn::lemma_cids_by_trans(v0.h3s.conn, d1, d2, Seq::empty());
                if v0.h3s.conn.v_closed_retired() {
                    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_updates_spec(d1);
                    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_updates_spec(d2);
                    crate::ended::lemma_swept_same(SpecQuicServer { h3s: h1, ..v0 }, SpecQuicServer { h3s: self.s.view(), ..v0 });
                }
                quic::api_spec::conn_on::lemma_on_kept(d1, d2);
                quic::api_spec::conn_on::lemma_on_trans(v0.h3s.conn, d1, d2);
                assert(quic::api_spec::conn_fed::conn_fed(v0.h3s.conn, d2, None, 0)) by {
                    reveal(quic::conn::conn_rec_kept);
                    quic::api_spec::conn_fed::lemma_fed_kept(d1, d2, None, 0);
                    quic::api_spec::conn_fed::lemma_fed_trans(v0.h3s.conn, d1, d2, None, 0, 0);
                }
            }
        } else {
            proof {
                lemma_keeps_later_refl(v0.h3s.conn);
                lemma_keeps_later_crypto_kept(v0.h3s.conn, v0.h3s.conn);
                assert(qs_ensures_retire_closed(v0, v0));
                quic::api_spec::conn_on::lemma_on_refl(v0.h3s.conn);
                quic::api_spec::conn_fed::lemma_fed_kept(v0.h3s.conn, v0.h3s.conn, None, 0);
            }
            return;
        }
        let ghost c2 = self.s.view().conn;
        proof {
            lemma_kept_elim(c2, v0.h3s.conn);
            reveal(quic::conn::conn_rec_kept);
            assert(v_rec_measure(c2) <= v_rec_measure(v0.h3s.conn));
            assert(c2.v_rx_measure() <= v0.h3s.conn.v_rx_measure());
            assert(c2.v_phase_spec() == v0.h3s.conn.v_phase_spec());
            assert(self.s.view().h3 == v0.h3s.h3);
        }
        let ghost h2 = self.s.view();
        self.settle_keys(Ghost(v0), Tracked(b));
        proof {
            assert(self.view().h3s == h2);
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(h2.conn, v0.h3s.conn);
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_pns_same(h2.conn, v0.h3s.conn);
            assert(qs_ensures_retire_closed(v0, self.view()));
            assert(self.view().h3s.conn.paths == v0.h3s.conn.paths);
            self.s.lemma_wf();
            assert(h3s_conn_only(v0.h3s, self.view().h3s));
        }
    }

    /// The glue's own `drop_empty` (its connection and h3 hold nothing to free), TLS's (`c_tls_drop`, a constant), then
    /// the stash, charged by the bytes it may hold (one UDP payload), as the glue charges its queue (ruling QSG-R4).
    pub fn drop_empty(self, Tracked(b): Tracked<&mut Budget>)
        requires
            self.wf(),
            !self.view().v_has_backlog_spec(),
            quic::api::conn::conn_droppable(self.view().v_conn_spec()),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_ledger_getters(self.s.mem_len(), self.mem_len());
            quic::h3_server_api::lemma_h3s_cost_values();
            tls::api::lemma_tls_cost_values();
        }
        // The packet keys and 1-RTT secrets go zeroed (RFC 8446 §6, tr-43); the key phase zeroes its own (`KeyPhase`'s Drop).
        let mut g = self;
        forget_pair(&mut g.keys[0]);
        forget_pair(&mut g.keys[1]);
        forget_pair(&mut g.keys[2]);
        forget_sec(&mut g.sec);
        let QuicServerG { s, tls, .. } = g;
        s.drop_empty(Tracked(b));
        tls.drop_empty(Tracked(b));
        // The stash (one UDP payload) drops at the end of this fn.
        tick(Tracked(b), quic::aead::MAX_UDP_PAYLOAD as u64 + 1);
    }
}

} // verus!
