//! Every packet `transmit` logs is sealed: its level has keys (`keyed`, `wrote_ok`, `level_told`), and the 1-RTT ones are under the
//! confidentiality limit, so the datagram is as long as its packets (docs/rca/2026-12-24-logged-not-sent.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::inv::*;
use super::kp::*;
use super::steps::*;
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_keyed::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::p4d::*;
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
use quic::datagram::*;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use quic::protect::*;
use tls::flight::Level;

verus! {

/// What the glue knows of a connection's levels as it polls: which have their keys.
pub open spec fn seals_all(v: SpecQuicServer) -> bool {
    &&& keyed(v)
    &&& wrote_ok(v.h3s.conn, v.log)
    &&& level_told(v)
    &&& qsg_phase_ok(v.h3s.conn, v.tls)
    &&& conn_inv(v.h3s.conn)
    &&& v.kp is Some <==> v.keys[2] is Some
}

/// A Handshake packet may be built only at a level TLS gave the keys of.
#[verifier::spinoff_prover]
proof fn lemma_hs_installed(v: SpecQuicServer)
    requires
        seals_all(v),
        sends(v.h3s.conn),
        v.h3s.conn.v_hs_keyed(),
    ensures
        v.keys[1] is Some,
{
    let c = v.h3s.conn;
    reveal(keyed);
    reveal(wrote_ok);
    lemma_unfold_v_hs_keyed(c);
    lemma_unfold_v_tls_out(c);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_recv(c, PacketKind::Handshake);
    lemma_live3(c);
}

/// A 1-RTT packet may be sent only past the 1-RTT keys: by a complete handshake, or past the flight that gave them with the
/// client's transport parameters.
#[verifier::spinoff_prover]
proof fn lemma_ap_installed(v: SpecQuicServer, n: SpecConn)
    requires
        seals_all(v),
        v.h3s.conn.v_phase_spec() is Open && (v.h3s.conn.v_tx_open() || n.v_tx_open()) || v.h3s.conn.v_phase_spec() is Closing
            && v.h3s.conn.v_live(PacketKind::OneRtt),
        n.live.complete ==> v.h3s.conn.live.complete,
        n.hs.peer_tp == v.h3s.conn.hs.peer_tp,
    ensures
        v.keys[2] is Some,
{
    let c = v.h3s.conn;
    reveal(keyed);
    reveal(wrote_ok);
    reveal(qsg_phase_ok);
    lemma_unfold_v_tx_open(c);
    lemma_unfold_v_tx_open(n);
    lemma_unfold_v_peer_tp_known_spec(c);
    lemma_live3(c);
}

/// The datagram polled, `v`'s keys held: each packet has its level's.
#[verifier::spinoff_prover]
proof fn lemma_dgram_keyed(v: SpecQuicServer, n: SpecH3Server, now: u64, d: SpecOutDatagram)
    requires
        seals_all(v),
        h3s_step_transmit(v.h3s, n, now, Some(d)),
    ensures
        all_keyed(d.packets, v.keys),
        sends(v.h3s.conn),
{
    lemma_transmit_facts(v.h3s, n, now, Some(d));
    let (o, c) = (v.h3s.conn, n.conn);
    lemma_kept_elim(c, o);
    lemma_live3(o);
    lemma_live3(c);
    assert forall|i: int| 0 <= i < d.packets.len() implies (#[trigger] v.keys[space_idx(d.packets[i].kind)]) is Some by {
        let k = d.packets[i].kind;
        assert(o.v_tx_keyed(k) || (k is OneRtt && c.v_tx_open()));
        lemma_unfold_v_tx_keyed(o, k);
        lemma_unfold_v_tx_live(o, k);
        reveal(keyed);
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {
                lemma_hs_installed(v);
            },
            PacketKind::OneRtt => {
                lemma_ap_installed(v, c);
            },
        }
    }
}

/// 1-RTT packets are packets, and there are none where every packet is of another level.
proof fn lemma_count_1rtt(ps: Seq<SpecOutPacket>)
    ensures
        count_1rtt(ps) <= ps.len(),
        (forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt)) ==> count_1rtt(ps) == 0,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        lemma_count_1rtt_step(ps, ps.len() - 1);
        assert(ps.take(ps.len() as int) =~= ps);
        assert(ps.take(ps.len() - 1) =~= q);
        lemma_count_1rtt(q);
        if forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt) {
            assert(!(ps[ps.len() - 1].kind is OneRtt));
            assert forall|i: int| 0 <= i < q.len() implies !((#[trigger] q[i]).kind is OneRtt) by {
                assert(q[i] == ps[i]);
            }
        }
    } else {
        assert(ps.take(0) =~= ps);
        reveal(Seq::filter);
    }
}

/// `c` 1-RTT packets go from `o` to `n`: three at most, and one in a close, which is counted.
pub open spec fn counted(o: SpecConn, n: SpecConn, c: nat) -> bool {
    &&& c <= 3
    &&& o.v_phase_spec() is Closing ==> c <= 1 && n.v_closes() == o.v_closes() + 1 && n.v_closes() <= quic::lifecycle::CLOSES_MAX
}

/// `counted` of the datagram polled.
#[verifier::spinoff_prover]
proof fn lemma_dgram_count(o: SpecH3Server, n: SpecH3Server, now: u64, d: SpecOutDatagram)
    requires
        h3s_step_transmit(o, n, now, Some(d)),
        conn_inv(n.conn),
    ensures
        counted(o.conn, n.conn, count_1rtt(d.packets)),
{
    lemma_transmit_facts(o, n, now, Some(d));
    lemma_count_1rtt(d.packets);
    if o.conn.v_phase_spec() is Closing {
        lemma_unfold_v_close_sent(n.conn, o.conn, out_datagram_len(d));
        lemma_live3(o.conn);
        if !o.conn.v_live(PacketKind::OneRtt) {
            assert forall|i: int| 0 <= i < d.packets.len() implies !((#[trigger] d.packets[i]).kind is OneRtt) by {}
        }
    }
}

/// The packets the key phase `kp` of `c` has sealed as it polls: below `ku_close_at` while open, for the update due there was made.
pub open spec fn sealed_below(c: SpecConn, kp: Option<SpecKeyPhase>) -> bool {
    kp matches Some(k) ==> k.sent <= if c.v_phase_spec() is Open {
        (ku_close_at() - 1) as nat
    } else {
        open_seals() + c.v_closes()
    }
}

/// The state `transmit` seals from: `m0` after AEAD_LIMIT_REACHED's step from `v0`, with our key update made when due.
#[verifier::spinoff_prover]
proof fn lemma_updated_room(v0: SpecQuicServer, m0: SpecQuicServer, now: u64)
    requires
        qs_aead_close(v0, m0, now),
        keyed(m0),
    ensures
        sends(m0.h3s.conn) ==> sealed_below(m0.h3s.conn, qs_initiate(v0, now).kp),
{
    reveal(keyed);
    let c = m0.h3s.conn;
    if c.v_phase_spec() is Open {
        assert(m0 == v0);
        assert(!qs_close_due(v0, now));
    }
    if let Some(k0) = v0.kp {
        if v0.h3s.conn.v_phase_spec() is Open && ku_due(k0) && qs_may(v0, k0, now) {
            assert(qs_initiate(v0, now).kp->Some_0.sent == 0);
        } else {
            assert(qs_initiate(v0, now) == v0);
        }
    }
}

/// Packets that all have keys, the 1-RTT ones within the limit: all sealed, and counted.
#[verifier::spinoff_prover]
proof fn lemma_seal_whole(d: SpecOutDatagram, keys: Seq<Option<quic::aead::SpecKeyPair>>, kp: Option<SpecKeyPhase>)
    requires
        forall|i: int| 0 <= i < d.packets.len() ==> protect_ok(#[trigger] d.packets[i]),
        all_keyed(d.packets, keys),
        kp matches Some(k) ==> k.sent + count_1rtt(d.packets) < conf_limit(),
    ensures
        rfc_protect_datagram_kp(d, keys, kp).0.len() == packets_len(d.packets),
        match kp {
            Some(k) => rfc_protect_datagram_kp(d, keys, kp).1 matches Some(b) && b.sent == k.sent + count_1rtt(d.packets),
            None => rfc_protect_datagram_kp(d, keys, kp).1 is None,
        },
{
    hide(protect_keyed_kp);
    hide(protect_keyed);
    hide(count_1rtt);
    hide(protect_ok);
    lemma_protect_kp_len(d, keys, kp);
    if let Some(k) = kp {
        lemma_keyed_kp_eq(d.packets, keys, k);
    }
}

/// The packets polled can be protected.
#[verifier::spinoff_prover]
proof fn lemma_dgram_protects(o: SpecH3Server, n: SpecH3Server, now: u64, d: SpecOutDatagram)
    requires
        h3s_step_transmit(o, n, now, Some(d)),
    ensures
        forall|i: int| 0 <= i < d.packets.len() ==> protect_ok(#[trigger] d.packets[i]),
{
    hide(protect_ok);
    hide(conn_step_poll_transmit);
    hide(kept);
    lemma_transmit_facts(o, n, now, Some(d));
}

/// The 1-RTT packets sealed so far and those of this datagram: within the limit, and with room for the closes.
proof fn lemma_room(o: SpecConn, n: SpecConn, kp: Option<SpecKeyPhase>, c: nat)
    requires
        sends(o),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        sealed_below(o, kp),
        counted(o, n, c),
    ensures
        seals_more(n, kp, c),
{
}

/// The key phase `kp` seals `c` packets more within the limit, with room for the closes there may be in `n` after them.
pub open spec fn seals_more(n: SpecConn, kp: Option<SpecKeyPhase>, c: nat) -> bool {
    kp matches Some(k) ==> k.sent + c < conf_limit() && (sends(n) ==> k.sent + c <= open_seals() + (if n.v_phase_spec() is Open {
        0
    } else {
        n.v_closes()
    }))
}

/// `seals_more` of the datagram polled from `m0`, under the key phase held once our update is made.
#[verifier::spinoff_prover]
proof fn lemma_dgram_room(v0: SpecQuicServer, m0: SpecQuicServer, n: SpecH3Server, now: u64, d: SpecOutDatagram)
    requires
        qs_aead_close(v0, m0, now),
        seals_all(m0),
        h3s_step_transmit(m0.h3s, n, now, Some(d)),
        conn_inv(n.conn),
        n.conn.v_phase_spec() is Open ==> m0.h3s.conn.v_phase_spec() is Open,
        sends(m0.h3s.conn),
    ensures
        seals_more(n.conn, qs_initiate(v0, now).kp, count_1rtt(d.packets)),
{
    hide(count_1rtt);
    hide(conn_inv);
    hide(qs_initiate);
    hide(qs_aead_close);
    hide(seals_all);
    hide(sealed_below);
    hide(seals_more);
    hide(counted);
    assert(keyed(m0)) by {
        reveal(seals_all);
    }
    lemma_updated_room(v0, m0, now);
    lemma_dgram_count(m0.h3s, n, now, d);
    lemma_room(m0.h3s.conn, n.conn, qs_initiate(v0, now).kp, count_1rtt(d.packets));
}

/// `lemma_seal_whole`, and the room it leaves.
#[verifier::spinoff_prover]
proof fn lemma_seal_room(n: SpecConn, d: SpecOutDatagram, keys: Seq<Option<quic::aead::SpecKeyPair>>, kp: Option<SpecKeyPhase>)
    requires
        forall|i: int| 0 <= i < d.packets.len() ==> protect_ok(#[trigger] d.packets[i]),
        all_keyed(d.packets, keys),
        seals_more(n, kp, count_1rtt(d.packets)),
    ensures
        rfc_protect_datagram_kp(d, keys, kp).0.len() == packets_len(d.packets),
        seals_in(n, rfc_protect_datagram_kp(d, keys, kp).1),
{
    hide(rfc_protect_datagram_kp);
    hide(protect_ok);
    hide(count_1rtt);
    hide(all_keyed);
    hide(packets_len);
    lemma_seal_whole(d, keys, kp);
}

/// A datagram polled from `m0` is sealed whole, under the keys held once our update is made, and leaves room for the closes.
#[verifier::spinoff_prover]
pub proof fn lemma_dgram_sealed(v0: SpecQuicServer, m0: SpecQuicServer, n: SpecH3Server, now: u64, d: SpecOutDatagram, kp: Option<SpecKeyPhase>)
    requires
        kp == qs_initiate(v0, now).kp,
        qs_aead_close(v0, m0, now),
        seals_all(m0),
        h3s_step_transmit(m0.h3s, n, now, Some(d)),
        conn_inv(n.conn),
        n.conn.v_phase_spec() is Open ==> m0.h3s.conn.v_phase_spec() is Open,
    ensures
        rfc_protect_datagram_kp(d, m0.keys, kp).0.len() == packets_len(d.packets),
        seals_in(n.conn, rfc_protect_datagram_kp(d, m0.keys, kp).1),
{
    hide(rfc_protect_datagram_kp);
    hide(protect_ok);
    hide(count_1rtt);
    hide(conn_inv);
    hide(all_keyed);
    hide(qs_initiate);
    hide(qs_aead_close);
    hide(packets_len);
    hide(seals_all);
    hide(seals_more);
    hide(seals_in);
    lemma_dgram_keyed(m0, n, now, d);
    lemma_dgram_room(v0, m0, n, now, d);
    lemma_dgram_protects(m0.h3s, n, now, d);
    lemma_seal_room(n.conn, d, m0.keys, kp);
}

/// The same of what `seal_one` left, for `settle_sealed`: `out` is `dg`'s packets whole.
#[verifier::spinoff_prover]
pub proof fn lemma_seal_polled(v0: SpecQuicServer, m0: SpecQuicServer, m: SpecQuicServer, v1: SpecQuicServer, now: u64,
    dg: Option<SpecOutDatagram>, r: Option<quic::datagram::PathId>, out: Seq<u8>)
    requires
        qs_aead_close(v0, m0, now),
        qsg_core_ok(m0),
        kp_ok(m0),
        conn_inv(m0.h3s.conn),
        m == (SpecQuicServer { kp: m.kp, sec: m.sec, ..m0 }),
        dg is Some ==> m.kp == qs_initiate(v0, now).kp,
        h3s_step_transmit(m0.h3s, v1.h3s, now, dg),
        conn_inv(v1.h3s.conn),
        super::ops::sealed_as(m, v1, dg, r, out),
    ensures
        dg is Some ==> seals_in(v1.h3s.conn, v1.kp) && out.len() == packets_len(v1.h3s.conn.v_out_log().last().packets),
        r is Some <==> dg is Some,
{
    hide(rfc_protect_datagram_kp);
    hide(conn_inv);
    hide(qs_initiate);
    hide(qs_aead_close);
    hide(seals_all);
    hide(packets_len);
    hide(qsg_core_ok);
    hide(kp_ok);
    hide(kp_slots);
    reveal(super::ops::sealed_as);
    if let Some(d) = dg {
        lemma_seals_of(m0);
        lemma_polled_last(m0.h3s, v1.h3s, now, d);
        lemma_dgram_sealed(v0, m0, v1.h3s, now, d, m.kp);
    }
}

/// The datagram polled is the log's last, and a connection still open was.
#[verifier::spinoff_prover]
proof fn lemma_polled_last(o: SpecH3Server, n: SpecH3Server, now: u64, d: SpecOutDatagram)
    requires
        h3s_step_transmit(o, n, now, Some(d)),
    ensures
        n.conn.v_out_log().last() == d,
        n.conn.v_phase_spec() is Open ==> o.conn.v_phase_spec() is Open,
{
    lemma_transmit_facts(o, n, now, Some(d));
    lemma_kept_elim(n.conn, o.conn);
}

/// The glue's invariant gives what the seal needs.
pub proof fn lemma_seals_of(v: SpecQuicServer)
    requires
        qsg_core_ok(v),
        kp_ok(v),
        conn_inv(v.h3s.conn),
    ensures
        seals_all(v),
{
}

} // verus!
