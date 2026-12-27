//! What the glue reads of the pipeline's steps (`H3ServerApi::receive` and `refeed`): a datagram grows each level's
//! CRYPTO positions by at most its bytes, and not at all past a UDP payload, and the stream events' load by at most its
//! bytes. Interface-only (ruling H34F-R12): over `ConnApi`'s vocabulary, its unfold lemmas and quic's counting lemmas.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_keyed::*;

use super::inv::*;
use crate::api_spec::qs_view::*;
use quic::aead::{SpecKeyPair, MAX_UDP_PAYLOAD};
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::conn::conn_rec_kept;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_events::lemma_events_on_datagram;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::open_kinds::{kinds_keyed, lemma_open_datagram_kinds, lemma_open_datagram_kp_kinds};
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use tls::server::spec_rank;
use quic::crypto_stream::MAX_CRYPTO_BUFFER;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_events_load;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::pipeline::rx_keys;
#[cfg(verus_keep_ghost)]
use quic::recv_stream::event_views;

verus! {

/// What a datagram may add to a level's CRYPTO positions: its bytes, none past a UDP payload (no packet opens).
pub open spec fn dgram_g(d: Seq<u8>) -> nat {
    if d.len() <= MAX_UDP_PAYLOAD {
        d.len()
    } else {
        0
    }
}

/// The stream events' load the connection holds.
pub open spec fn ev_load(c: SpecConn) -> nat {
    h3s_events_load(event_views(c.v_events_spec()))
}

/// `v_crypto_kept_g` grows with its bound.
pub proof fn lemma_kept_g_mono(c: SpecConn, o: SpecConn, p: nat, g: nat)
    requires
        c.v_crypto_kept_g(o, p),
        p <= g,
    ensures
        c.v_crypto_kept_g(o, g),
{
    lemma_unfold_v_crypto_kept_g(c, o, p);
    lemma_unfold_v_crypto_kept_g(c, o, g);
    lemma_unfold_v_crypto_kept_bg(c, o, None, p);
    lemma_unfold_v_crypto_recv_kept(c, o, None, p);
    lemma_unfold_v_crypto_kept_bg(c, o, None, g);
    lemma_unfold_v_crypto_recv_kept(c, o, None, g);
}

/// `v_crypto_kept_g` then `v_crypto_kept` is `v_crypto_kept_g`.
pub proof fn lemma_kept_g_then(c2: SpecConn, c1: SpecConn, c0: SpecConn, g: nat)
    requires
        c1.v_crypto_kept_g(c0, g),
        c2.v_crypto_kept(c1),
    ensures
        c2.v_crypto_kept_g(c0, g),
{
    lemma_unfold_v_tp_same(c2, c0);
    lemma_unfold_v_tp_same(c2, c1);
    lemma_unfold_v_tp_same(c1, c0);
    lemma_unfold_v_crypto_kept(c2, c1);
    lemma_unfold_v_crypto_kept_g(c2, c1, 0);
    lemma_unfold_v_crypto_kept_bg(c2, c1, None, 0);
    lemma_unfold_v_crypto_recv_kept(c2, c1, None, 0);
    lemma_unfold_v_crypto_kept_g(c1, c0, g);
    lemma_unfold_v_crypto_kept_bg(c1, c0, None, g);
    lemma_unfold_v_crypto_recv_kept(c1, c0, None, g);
    lemma_unfold_v_crypto_kept_g(c2, c0, g);
    lemma_unfold_v_crypto_kept_bg(c2, c0, None, g);
    lemma_unfold_v_crypto_recv_kept(c2, c0, None, g);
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

/// A step that moves nothing is `v_crypto_kept_g`.
pub proof fn lemma_kept_g_refl(c: SpecConn, g: nat)
    ensures
        c.v_crypto_kept_g(c, g),
{
    lemma_unfold_v_tp_same(c, c);
    lemma_unfold_v_crypto_kept_g(c, c, g);
    lemma_unfold_v_crypto_kept_bg(c, c, None, g);
    lemma_unfold_v_crypto_recv_kept(c, c, None, g);
    lemma_unfold_v_written_same(c, c);
    lemma_unfold_v_frames_kept_in(c, c);
    lemma_unfold_v_frames_same(c, c);
}

/// `hs_moved_by` packets none of which is of the Handshake space.
pub proof fn lemma_quiet_moved(c: SpecConn, o: SpecConn, packets: Seq<SpecPlain>, keys: Seq<Option<SpecKeyPair>>)
    requires
        quic::api_spec::crypto_log::hs_moved_by(o, c, packets),
        kinds_keyed(packets, keys),
        c.v_live(PacketKind::OneRtt) ==> o.v_live(PacketKind::OneRtt),
    ensures
        keys[1] is None ==> quiet_kept(c, o) && hs_none_kept(c, o),
        done_kept(c, o),
{
    lemma_unfold_v_live(c, PacketKind::OneRtt);
    lemma_unfold_v_live(o, PacketKind::OneRtt);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_recv(c, PacketKind::Handshake);
    lemma_unfold_v_recv(o, PacketKind::Handshake);
    crate::api_spec::qs_keyed::lemma_live3(c);
    crate::api_spec::qs_keyed::lemma_live3(o);
    if keys[1] is None {
        assert forall|i: int| 0 <= i < packets.len() implies !((#[trigger] packets[i]).kind is Handshake) by {
            assert(keys[space_idx(packets[i].kind)] is Some);
        }
        if sends(c) && o.spaces.recv_h.received_pns() == Set::<u64>::empty() {
            assert(c.spaces.recv_h.received_pns() =~= Set::<u64>::empty());
        }
    }
}

/// `pipeline::receive`'s step with the key phase: the positions grow by at most `dgram_g(d)`, the events' load by at
/// most `d`'s bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_pipe_step(
    c0: SpecConn,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    c2: SpecConn,
)
    requires
        pipe_receive_rx(c0, rx_of_kp(c0, keys, kp, f, nn, d, now).0, d, path, now, rand, c2),
    ensures
        c2.v_crypto_kept_g(c0, dgram_g(d)),
        tp_base(c2, c0),
        done_kept(c2, c0),
        // RFC 9001 §4.9.1: without Handshake keys, no Handshake packet is processed.
        keys.len() == 3 && keys[1] is None ==> quiet_kept(c2, c0) && hs_none_kept(c2, c0),
        ev_load(c2) <= ev_load(c0) + d.len(),
        c2.v_client_scid_spec() == c0.v_client_scid_spec(),
{
    hide(rfc_open_datagram_kp);
    lemma_unfold_v_client_scid_spec(c2);
    lemma_unfold_v_client_scid_spec(c0);
    let ks = rx_keys(keys, quic::api_spec::pipe_step::opens_1rtt(c0));
    let rx = rx_of_kp(c0, keys, kp, f, nn, d, now).0;
    let c1 = choose|c1: SpecConn| #[trigger] pipe_mid(c0, rx, d, path, now, rand, c1, c2);
    lemma_open_datagram_kp_crypto(d, ks, kp, f, largest3(c0), nn, now, c0.v_pto_spec());
    lemma_open_datagram_kp_load(d, ks, kp, f, largest3(c0), nn, now, c0.v_pto_spec());
    lemma_events_on_datagram(c0, c1, path, d.len() as usize, rx.packets, rx.error, now, rand);
    lemma_kept_g_mono(c1, c0, quic::crypto_count::plains_crypto(rx.packets), dgram_g(d));
    lemma_tp_kept_of(c1, c0);
    lemma_open_datagram_kp_kinds(d, ks, kp, f, largest3(c0), nn, now, c0.v_pto_spec());
    lemma_unfold_v_live(c1, PacketKind::OneRtt);
    lemma_unfold_v_live(c0, PacketKind::OneRtt);
    lemma_quiet_moved(c1, c0, rx.packets, ks);
    if rx.reset_tail is Some {
        lemma_tp_kept_of(c2, c1);
        lemma_kept_g_then(c2, c1, c0, dgram_g(d));
        lemma_unfold_v_crypto_kept(c2, c1);
        lemma_none_kept(c2, c1);
        lemma_unfold_v_events_spec(c1);
        lemma_unfold_v_events_spec(c2);
    }
}

/// `pipeline::refeed_one_rtt`'s step with the key phase: as `lemma_pipe_step`.
#[verifier::spinoff_prover]
pub proof fn lemma_refeed_pipe(
    c: SpecConn,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    n: SpecConn,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
)
    requires
        refeed_kp_step(c, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        n.v_crypto_kept_g(c, dgram_g(d)),
        tp_kept(n, c),
        hs_none_kept(n, c),
        ev_load(n) <= ev_load(c) + d.len(),
        conn_rec_kept(c, n),
        n.v_client_scid_spec() == c.v_client_scid_spec(),
{
    hide(rfc_open_datagram_kp);
    lemma_unfold_v_client_scid_spec(n);
    lemma_unfold_v_client_scid_spec(c);
    reveal(conn_rec_kept);
    lemma_kept_g_refl(c, dgram_g(d));
    let k1 = seq![None, None, keys[2]];
    let ks = rx_keys(k1, quic::api_spec::pipe_step::opens_1rtt(c));
    let rx = rx_of_kp(c, k1, kp, f, nn, d, now).0;
    lemma_open_datagram_kp_crypto(d, ks, kp, f, largest3(c), nn, now, c.v_pto_spec());
    lemma_open_datagram_kp_load(d, ks, kp, f, largest3(c), nn, now, c.v_pto_spec());
    broadcast use quic::api_spec::ld_run::group_ld_grew;

    if n != c {
        lemma_tp_kept_of(n, c);
        lemma_open_datagram_kp_kinds(d, ks, kp, f, largest3(c), nn, now, c.v_pto_spec());
        lemma_quiet_moved(n, c, rx.packets, ks);
        lemma_events_on_datagram(c, n, path, quic::api_spec::pipe_step::again_len(c, path, d), rx.packets, rx.error, now, rand);
        lemma_kept_g_mono(n, c, quic::crypto_count::plains_crypto(rx.packets), dgram_g(d));
    }
}

/// `v_crypto_kept_g` opened over the vocabulary: `lemma_kept_elim`'s frame, the positions growing by at most `g`, and
/// the loads only at a level frames still reach.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_g_elim(c: SpecConn, o: SpecConn, g: nat)
    requires
        c.v_crypto_kept_g(o, g),
    ensures
        c.v_crypto_base_spec(PacketKind::Initial) >= o.v_crypto_base_spec(PacketKind::Initial),
        c.v_crypto_end_spec(PacketKind::Initial) >= o.v_crypto_end_spec(PacketKind::Initial),
        forall|p: nat| #[trigger]
            o.v_crypto_received(PacketKind::Initial, p) ==> c.v_crypto_received(PacketKind::Initial, p),
        o.v_live(PacketKind::OneRtt) ==> c.v_live(PacketKind::OneRtt),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.v_live(PacketKind::Initial) ==> o.v_live(PacketKind::Initial),
        c.v_live(PacketKind::Handshake) ==> o.v_live(PacketKind::Handshake),
        c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial)
            == o.v_crypto_base_spec(PacketKind::Initial),
        c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake)
            == o.v_crypto_base_spec(PacketKind::Handshake),
        forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= o.v_crypto_held(k) + g,
        forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= o.v_crypto_load(k) + (if o.v_phase_spec() is Open
            && (k is OneRtt || o.v_live(k)) {
            g
        } else {
            0
        }),
        c.v_peer_tp_known_spec() ==> o.v_peer_tp_known_spec(),
        c.v_crypto_backlog() <= o.v_crypto_backlog() + g,
        c.v_tls_left_spec() >= o.v_tls_left_spec(),
        c.v_tls_out() == o.v_tls_out(),
        c.hs.local_tp == o.hs.local_tp,
        c.hs.peer_tp == o.hs.peer_tp,
{
    lemma_unfold_v_tp_same(c, o);
    lemma_unfold_v_tls_out(c);
    lemma_unfold_v_tls_out(o);
    lemma_unfold_v_crypto_kept_g(c, o, g);
    lemma_unfold_v_crypto_kept_bg(c, o, None, g);
    lemma_unfold_v_crypto_recv_kept(c, o, None, g);
    lemma_unfold_v_peer_tp_known_spec(c);
    lemma_unfold_v_peer_tp_known_spec(o);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(o);
    lemma_unfold_v_crypto_base_spec(c, PacketKind::Handshake);
    lemma_unfold_v_crypto_base_spec(o, PacketKind::Handshake);
    lemma_unfold_v_crypto_base_spec(c, PacketKind::Initial);
    lemma_unfold_v_crypto_base_spec(o, PacketKind::Initial);
    assert forall|k: PacketKind| #[trigger] c.v_live(k) == match k {
        PacketKind::Initial => c.live.live_i,
        PacketKind::Handshake => c.live.live_h,
        PacketKind::OneRtt => c.live.complete,
    } && o.v_live(k) == match k {
        PacketKind::Initial => o.live.live_i,
        PacketKind::Handshake => o.live.live_h,
        PacketKind::OneRtt => o.live.complete,
    } by {
        lemma_unfold_v_live(c, k);
        lemma_unfold_v_live(o, k);
    }
    assert(c.v_live(PacketKind::Initial) == c.live.live_i);
    assert(o.v_live(PacketKind::Initial) == o.live.live_i);
    assert(c.v_live(PacketKind::Handshake) == c.live.live_h);
    assert(o.v_live(PacketKind::Handshake) == o.live.live_h);
    assert(c.v_live(PacketKind::OneRtt) == c.live.complete);
    assert(o.v_live(PacketKind::OneRtt) == o.live.complete);
    assert forall|p: nat| #[trigger] o.v_crypto_received(PacketKind::Initial, p) implies c.v_crypto_received(
        PacketKind::Initial,
        p,
    ) by {
        lemma_unfold_v_crypto_received(c, PacketKind::Initial, p);
        lemma_unfold_v_crypto_received(o, PacketKind::Initial, p);
    }
    assert forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= o.v_crypto_held(k) + g by {
        lemma_unfold_v_crypto_held(c, k);
        lemma_unfold_v_crypto_held(o, k);
        lemma_unfold_v_crx_spec(c, k);
        lemma_unfold_v_crx_spec(o, k);
    }
    assert forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= o.v_crypto_load(k) + (if o.v_phase_spec() is Open
        && (k is OneRtt || o.v_live(k)) {
        g
    } else {
        0
    }) by {
        lemma_unfold_v_crypto_load(c, k);
        lemma_unfold_v_crypto_load(o, k);
        lemma_unfold_v_crx_spec(c, k);
        lemma_unfold_v_crx_spec(o, k);
    }
}

/// A datagram's step keeps `qsg_core_ok` (it changes no glue field).
#[verifier::spinoff_prover]
pub proof fn lemma_core_kept_g(v0: SpecQuicServer, v1: SpecQuicServer, g: nat)
    requires
        qsg_core_ok(v0),
        v1 == (SpecQuicServer { h3s: v1.h3s, keys: v1.keys, kp: v1.kp, sec: v1.sec, failed_lh: v1.failed_lh, ..v0 }),
        v1.h3s.conn.v_crypto_kept_g(v0.h3s.conn, g),
        tp_base(v1.h3s.conn, v0.h3s.conn),
        done_kept(v1.h3s.conn, v0.h3s.conn),
        v1.h3s.conn.v_client_scid_spec() == v0.h3s.conn.v_client_scid_spec(),
        spec_rank(v0.tls.hs.phase) > 1 ==> quiet_kept(v1.h3s.conn, v0.h3s.conn),
    ensures
        qsg_core_ok(v1),
{
    let c = v1.h3s.conn;
    let o = v0.h3s.conn;
    lemma_kept_g_elim(c, o, g);
    lemma_unfold_v_crypto_kept_g(c, o, g);
    lemma_kept_told(c, o, None, g);
    crate::api_spec::qs_tls::lemma_told_kept(v0, v1, tls::flight::Level::Initial, Seq::empty(), crate::api_spec::qs_tls::answers(
        v0.log,
    ).len() as int);
    super::rx::lemma_rx_kept_g(c, o, g);
    super::rx::lemma_rx_kept(c, o, v0.tls.wire, v0.fed_i, v0.fed_h);
    reveal(qsg_init_ok);
    reveal(qsg_fed_ok);
    reveal(qsg_phase_ok);
    reveal(qsg_send_ok);
    reveal(qsg_known_ok);
    reveal(qsg_done_ok);
    lemma_wrote_kept(c, o, v0.log);
    super::out::lemma_out_kept(c, o, v0.tls);
    if c.v_phase_spec() is Open {
        super::out::lemma_open_kept(c, o, v0.tls);
    }
    assert(qsg_init_ok(c, v0.level, v0.init_end, v0.fed_i, v0.init_rx));
    assert(qsg_fed_ok(c, v0.fed_i, v0.fed_h));
    assert(qsg_phase_ok(c, v0.tls));
}

/// D6 after a datagram: the loads stay within their bound (a level frames reach held its whole load), and each level
/// holds at most `g` more than before.
#[verifier::spinoff_prover]
pub proof fn lemma_loads_g(c: SpecConn, o: SpecConn, g: nat)
    requires
        c.v_crypto_kept_g(o, g),
        conn_inv(o),
        v_loads_ok(o),
        o.v_phase_spec() is Open ==> v_crypto_held_ok(o),
        g <= MAX_UDP_PAYLOAD,
    ensures
        v_loads_ok(c),
        forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= o.v_crypto_held(k) + g,
        c.v_crypto_backlog() <= o.v_crypto_backlog() + g,
{
    lemma_kept_g_elim(c, o, g);
    assert forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
        assert(o.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
        if o.v_phase_spec() is Open && (k is OneRtt || o.v_live(k)) {
            assert(o.v_crypto_load(k) == o.v_crypto_held(k));
            assert(o.v_crypto_held(k) <= MAX_CRYPTO_BUFFER);
        }
    }
}

/// The glue's TLS steps keep the events' load (`v_fed_kept`).
pub proof fn lemma_ev_fed(c: SpecConn, o: SpecConn)
    requires
        v_fed_kept(c, o),
    ensures
        ev_load(c) == ev_load(o),
{
    lemma_unfold_v_events_spec(c);
    lemma_unfold_v_events_spec(o);
}

} // verus!
