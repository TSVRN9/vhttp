//! What a datagram's bytes are: its packets, each protected under the connection's keys of its level, a 1-RTT one under those of the
//! generation in use (RFC 9001 §5.3, §6.1). `qs_tx_kp` says it in the terms of the keys held; here it is said in those of the log
//! (`key_is`), which is what a run's history names keys by.
//!
//! Every packet the connection logs is in the bytes: it is given none at a level without keys, nor one the confidentiality limit leaves
//! out (qs_keyed.rs, qsg/seal_all.rs; docs/rca/2026-12-24-logged-not-sent.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_gen::*;
use super::qs_held::*;
use super::qs_kp::*;
use super::qs_link::*;
use super::qs_tls::*;
use super::qs_view::*;
use crate::glue::*;
use quic::aead::SpecKeyPair;
use quic::api_spec::p4d::*;
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
use quic::datagram::*;
use quic::payload::PacketKind;
use quic::protect::*;
use tls::flight::Level;

verus! {

/// The generation a packet of kind `k` is sealed under by a connection in key phase `kp`.
pub open spec fn gen_now(kp: Option<SpecKeyPhase>, k: PacketKind) -> nat {
    match kp {
        Some(x) if k is OneRtt => x.gen,
        _ => 0,
    }
}

/// The keys a packet of kind `k` is sealed under.
pub open spec fn pair_now(v: SpecQuicServer, k: PacketKind) -> SpecKeyPair {
    if k is OneRtt {
        v.kp->Some_0.cur
    } else {
        v.keys[space_idx(k)]->Some_0
    }
}

/// The packets `ps` protected as `v` does, one after another, none left out.
pub open spec fn sealed_all(ps: Seq<SpecOutPacket>, v: SpecQuicServer) -> Seq<u8>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        let p = ps.last();
        sealed_all(ps.drop_last(), v) + rfc_protect_g(p, pair_now(v, p.kind).tx, gen_now(v.kp, p.kind) % 2 == 1)
    }
}

/// The keys `v` seals the packets `ps` under are the connection's, as the log has them; and a 1-RTT packet's are its key phase's.
pub open spec fn sealed_under(log: Seq<TlsCall>, ps: Seq<SpecOutPacket>, v: SpecQuicServer) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> key_is(log, (#[trigger] ps[i]).kind, gen_now(v.kp, ps[i].kind), pair_now(v, ps[i].kind)) && (
    ps[i].kind is OneRtt ==> v.kp is Some)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9
//# After QUIC has completed a move to a new encryption level, packet
//# protection keys for previous encryption levels can be discarded.
/// Each packet of `ps` is of a level whose keys `v` still has in use, as its log tells (RFC 9001 §4.9): of none that is `behind` it.
pub open spec fn sealed_in_use(ps: Seq<SpecOutPacket>, v: SpecQuicServer) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> !super::qs_nums::behind(v, (#[trigger] ps[i]).kind)
}

/// A 1-RTT packet is among `ps`.
pub open spec fn has_one_rtt(ps: Seq<SpecOutPacket>) -> bool {
    exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# Endpoints MUST count the number of encrypted packets for each set of
//# keys.
/// A datagram `out` that has all its packets, a 1-RTT one among them, is counted under its key (that of `v`), which could seal one more.
pub open spec fn tx_counted(v: SpecQuicServer, new: SpecQuicServer, ps: Seq<SpecOutPacket>, out: Seq<u8>) -> bool {
    out.len() == packets_len(ps) && has_one_rtt(ps) ==> (v.kp matches Some(x) && x.sent + 1 < conf_limit() && (new.kp matches Some(y) ==> x.sent < y.sent))
}

/// The datagram `out` that `transmit` gave, if any, is the packets logged, sealed under the connection's keys: of the generation held, or
/// the next if this datagram begins one (`qs_updated`).
#[verifier::opaque]
pub open spec fn tx_sealed(old: SpecQuicServer, now: u64, new: SpecQuicServer, sent: bool, out: Seq<u8>) -> bool {
    let ps = new.h3s.conn.v_out_log().last().packets;
    let v = qs_updated(old, now, true);
    &&& sent ==> out.len() == packets_len(ps) && out == sealed_all(ps, v) && sealed_under(new.log, ps, v) && sealed_in_use(ps, old)
    &&& sent ==> tx_counted(v, new, ps, out)
    // nor does it go while a space it is not of, but in use, can number no packet more
    &&& sent ==> super::qs_nums::nums_told(old)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
/// An ACK frame of a 1-RTT packet taken names the 1-RTT packet `n`.
pub open spec fn ack_in(log: Seq<TlsCall>, n: u64) -> bool {
    exists|i: int, a: quic::ack::SpecAck| 0 <= i < log.len() && log[i] is Got && #[trigger] log[i]->Got_p.frames.contains(quic::frame::SpecFrame::Ack(a))
        && log[i]->Got_p.kind is OneRtt && quic::ack::ack_contains(a, n)
}

/// The 1-RTT packet `n`, sent, is of `v`'s key phase, being no earlier than the first sent in it, and is acknowledged.
pub open spec fn acked_since(v: SpecQuicServer, n: u64) -> bool {
    &&& v.kp matches Some(k) && k.first_tx matches Some(f) && f <= n
    &&& quic::conn::log_pns(v.h3s.conn.v_out_log(), PacketKind::OneRtt).contains(n)
    &&& ack_in(v.log, n)
}

/// An open connection whose key phase may be followed by an update of ours has such a packet.
#[verifier::spinoff_prover]
pub proof fn lemma_may_acked(v: SpecQuicServer, now: u64) -> (n: u64)
    requires
        quic::api::conn::conn_inv(v.h3s.conn),
        rx_pkts(v.h3s.conn) == got_pkts(v.log),
        v.h3s.conn.v_phase_spec() is Open,
        v.kp matches Some(k) && qs_may(v, k, now),
    ensures
        acked_since(v, n),
{
    let (c, k) = (v.h3s.conn, PacketKind::OneRtt);
    let n = c.v_sent(k).largest_acked->0;
    quic::api_spec::ld_told::theorem_acked_told_rfc9001_6_1(c, n);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c);
    let j = choose|j: int| 0 <= j < c.rx_log.len() && quic::api_spec::ld_told::names(#[trigger] c.rx_log[j], k, n);
    let x = c.rx_log[j].p;
    let a = choose|a: quic::ack::SpecAck| #[trigger] x.frames.contains(quic::frame::SpecFrame::Ack(a)) && a.largest == n;
    assert(rx_pkts(c)[j] == x);
    let i = lemma_got_at(v.log, j);
    assert(quic::ack::ack_contains(a, n)) by {
        assert(quic::ack::ack_range(a, -1).0 <= n <= quic::ack::ack_range(a, -1).1);
    }
    assert(v.log[i]->Got_p.frames.contains(quic::frame::SpecFrame::Ack(a)));
    n
}

/// The entry of the log that packet `j` of those taken is.
pub proof fn lemma_got_at(log: Seq<TlsCall>, j: int) -> (i: int)
    requires
        0 <= j < got_pkts(log).len(),
    ensures
        0 <= i < log.len(),
        log[i] matches TlsCall::Got { p, .. } && p == got_pkts(log)[j],
    decreases log.len(),
{
    let l = log.drop_last();
    if j < got_pkts(l).len() {
        let i = lemma_got_at(l, j);
        assert(l[i] == log[i]);
        i
    } else {
        log.len() - 1
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a key update prior to having confirmed
//# the handshake (Section 4.1.2).
/// A transmit that begins our own key update comes after TLS's handshake (which confirms a server's, §4.1.2) and an acknowledgment of a
/// packet sent in the key phase it ends (`acked_since`), and its datagram has 1-RTT packets alone, whatever became of the connection.
#[verifier::opaque]
pub open spec fn tx_turned(old: SpecQuicServer, now: u64, new: SpecQuicServer, sent: bool) -> bool {
    sent && qs_updated(old, now, true).kp != old.kp ==> old.tls.hs.phase is Complete && (exists|n: u64| #[trigger] acked_since(old, n)) && forall|i: int|
        0 <= i < new.h3s.conn.v_out_log().last().packets.len() ==> (#[trigger] new.h3s.conn.v_out_log().last().packets[i]).kind is OneRtt
}

/// One more packet, sealed or passed over: all the bytes there could be only if it was sealed, and all before it.
#[verifier::spinoff_prover]
proof fn lemma_whole_step(p: SpecOutPacket, v: SpecQuicServer, r: (Seq<u8>, SpecKeyPhase), n: nat)
    requires
        protect_ok(p),
        v.kp matches Some(k) && r.1.cur == k.cur && r.1.phase == k.phase && k.phase == (k.gen % 2 == 1),
        r.0.len() <= n,
    ensures
        ({
            let s = match v.keys[space_idx(p.kind)] {
                None => r.0,
                Some(kp) => if p.kind is OneRtt {
                    if r.1.sent + 1 < conf_limit() {
                        r.0 + rfc_protect_kp(p, r.1.cur.tx, r.1.phase)
                    } else {
                        r.0
                    }
                } else {
                    r.0 + rfc_protect(p, kp.tx)
                },
            };
            &&& s.len() <= n + out_packet_len(p)
            &&& s.len() == n + out_packet_len(p) ==> {
                &&& r.0.len() == n
                &&& v.keys[space_idx(p.kind)] is Some
                &&& s == r.0 + rfc_protect_g(p, pair_now(v, p.kind).tx, gen_now(v.kp, p.kind) % 2 == 1)
            }
        }),
{
    hide(rfc_protect);
    hide(rfc_protect_g);
    hide(rfc_protect_kp);
    let (tx, bit) = (pair_now(v, p.kind).tx, gen_now(v.kp, p.kind) % 2 == 1);
    lemma_protect_g(p, tx, bit);
    lemma_rfc_protect_g_len(p, tx, bit);
}

/// `protect_keyed_kp`'s bytes, when they are all there could be.
#[verifier::spinoff_prover]
proof fn lemma_whole_kp(ps: Seq<SpecOutPacket>, v: SpecQuicServer)
    requires
        forall|i: int| 0 <= i < ps.len() ==> protect_ok(#[trigger] ps[i]),
        v.kp matches Some(k) && k.phase == (k.gen % 2 == 1),
    ensures
        ({
            let r = protect_keyed_kp(ps, v.keys, v.kp->Some_0);
            &&& r.0.len() <= packets_len(ps)
            &&& r.0.len() == packets_len(ps) ==> r.0 == sealed_all(ps, v) && all_keyed(ps, v.keys)
        }),
    decreases ps.len(),
{
    hide(protect_ok);
    hide(rfc_protect);
    hide(rfc_protect_g);
    hide(rfc_protect_kp);
    hide(out_packet_len);
    if ps.len() > 0 {
        let q = ps.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies protect_ok(#[trigger] q[i]) by {
            assert(q[i] == ps[i]);
        }
        lemma_whole_kp(q, v);
        crate::qsg::kp::lemma_protect_keyed_keeps(q, v.keys, v.kp->Some_0);
        assert(protect_ok(ps[ps.len() - 1]));
        lemma_whole_step(ps.last(), v, protect_keyed_kp(q, v.keys, v.kp->Some_0), packets_len(q));
        assert forall|i: int| 0 <= i < ps.len() && protect_keyed_kp(ps, v.keys, v.kp->Some_0).0.len() == packets_len(ps) implies (
        #[trigger] v.keys[space_idx(ps[i].kind)]) is Some by {
            if i < q.len() {
                assert(q[i] == ps[i]);
            }
        }
    }
}

/// The same before there is a key phase: no 1-RTT keys, so no 1-RTT packet in the bytes.
#[verifier::spinoff_prover]
proof fn lemma_whole_none(ps: Seq<SpecOutPacket>, v: SpecQuicServer)
    requires
        forall|i: int| 0 <= i < ps.len() ==> protect_ok(#[trigger] ps[i]),
        v.kp is None,
        v.keys[2] is None,
    ensures
        protect_keyed(ps, v.keys).len() <= packets_len(ps),
        protect_keyed(ps, v.keys).len() == packets_len(ps) ==> protect_keyed(ps, v.keys) == sealed_all(ps, v) && all_keyed(ps, v.keys),
    decreases ps.len(),
{
    hide(protect_ok);
    hide(rfc_protect);
    hide(rfc_protect_g);
    hide(out_packet_len);
    if ps.len() > 0 {
        let (q, p) = (ps.drop_last(), ps.last());
        assert forall|i: int| 0 <= i < q.len() implies protect_ok(#[trigger] q[i]) by {
            assert(q[i] == ps[i]);
        }
        lemma_whole_none(q, v);
        assert(protect_ok(ps[ps.len() - 1]));
        assert(out_packet_len(p) > 0) by {
            reveal(out_packet_len);
        }
        if v.keys[space_idx(p.kind)] is Some {
            let tx = pair_now(v, p.kind).tx;
            lemma_protect_g(p, tx, false);
            lemma_rfc_protect_g_len(p, tx, false);
        } else {
            assert(protect_keyed(q, v.keys) + Seq::<u8>::empty() =~= protect_keyed(q, v.keys));
        }
        assert forall|i: int| 0 <= i < ps.len() && protect_keyed(ps, v.keys).len() == packets_len(ps) implies (
        #[trigger] v.keys[space_idx(ps[i].kind)]) is Some by {
            if i < q.len() {
                assert(q[i] == ps[i]);
            }
        }
    }
}

/// Each key held is the log's, of the generation in use.
#[verifier::spinoff_prover]
proof fn lemma_pair_held(v: SpecQuicServer, k: PacketKind)
    requires
        held_ok(v.log, v.keys, v.tls.cfg, v.tls.tp),
        gen_ok(v.log, v.kp, v.sec),
        link_ok(v),
        v.kp is Some <==> v.keys[2] is Some,
        v.keys[space_idx(k)] is Some,
    ensures
        key_is(v.log, k, gen_now(v.kp, k), pair_now(v, k)),
{
    hide(gen_keys);
    hide(entry_keys);
    match k {
        PacketKind::Initial => {},
        PacketKind::Handshake => {
            reveal(held_ok);
        },
        PacketKind::OneRtt => {
            reveal(gen_at);
        },
    }
}

/// Our key update leaves the keys the log's, one generation on.
#[verifier::spinoff_prover]
proof fn lemma_updated_held(old: SpecQuicServer, now: u64, sends: bool)
    requires
        qs_kp_inv(old),
    ensures
        ({
            let v = qs_updated(old, now, sends);
            &&& v.log == old.log && v.keys == old.keys && v.tls == old.tls
            &&& gen_ok(v.log, v.kp, v.sec)
            &&& v.kp is Some <==> v.keys[2] is Some
            &&& link_ok(v)
            &&& held_ok(v.log, v.keys, v.tls.cfg, v.tls.tp)
        }),
{
    let v = qs_updated(old, now, sends);
    if v.kp != old.kp {
        assert(kp_shifted(old.kp, v.kp, qs_nn(old)));
        lemma_gen_moved(old.log, old.kp, v.kp, old.sec);
    }
}

/// The datagram of a transmit is the seal of the one logged, whose packets can be protected.
#[verifier::spinoff_prover]
proof fn lemma_tx_parts(m: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        qs_tx_kp(m, now, new, r, out),
        r is Some,
    ensures
        ({
            let l = new.h3s.conn.v_out_log().last();
            &&& out == rfc_protect_datagram_kp(l, m.keys, m.kp).0
            &&& new.kp == kp_synced(new.keys, rfc_protect_datagram_kp(l, m.keys, m.kp).1)
            &&& forall|i: int| 0 <= i < l.packets.len() ==> protect_ok(#[trigger] l.packets[i])
        }),
        new.log == m.log,
{
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] quic::api_spec::h3s_compose::h3s_step_transmit(m.h3s, new.h3s, now, dg) && (r is Some
        <==> dg is Some) && (dg matches Some(x) ==> r == Some(x.path));
    crate::qsg::steps::lemma_transmit_facts(m.h3s, new.h3s, now, dg);
    assert(new.h3s.conn.v_out_log().last() == dg->Some_0);
}

/// The packets that have keys are sealed under the log's.
#[verifier::spinoff_prover]
proof fn lemma_under(ps: Seq<SpecOutPacket>, v: SpecQuicServer)
    requires
        all_keyed(ps, v.keys),
        held_ok(v.log, v.keys, v.tls.cfg, v.tls.tp),
        gen_ok(v.log, v.kp, v.sec),
        link_ok(v),
        v.kp is Some <==> v.keys[2] is Some,
    ensures
        sealed_under(v.log, ps, v),
{
    assert forall|i: int| 0 <= i < ps.len() implies key_is(v.log, (#[trigger] ps[i]).kind, gen_now(v.kp, ps[i].kind), pair_now(v, ps[i].kind)) && (
    ps[i].kind is OneRtt ==> v.kp is Some) by {
        assert(v.keys[space_idx(ps[i].kind)] is Some);
        lemma_pair_held(v, ps[i].kind);
    }
}

/// The keys held are in use: a discarded level's are not held.
#[verifier::spinoff_prover]
proof fn lemma_held_used(v: SpecQuicServer, ps: Seq<SpecOutPacket>)
    requires
        all_keyed(ps, v.keys),
        link_ok(v),
        ran_ok(v.log, v.tls),
        qs_complete_ok(v),
        qs_keys_discarded(v),
        super::qs_tls::done_stays(v.h3s.conn, super::qs_tls::answers(v.log)),
    ensures
        sealed_in_use(ps, v),
{
    hide(done_at);
    reveal(super::qs_tls::done_stays);
    assert(super::qs_tls::tls_fold(v.tls.cfg, v.tls.tp, v.log).1 == super::qs_tls::answers(v.log)) by {
        reveal(ran_ok);
    }
    reveal(taken_same);
    lemma_ran_done(v);
    assert forall|i: int| 0 <= i < ps.len() implies !super::qs_nums::behind(v, (#[trigger] ps[i]).kind) by {
        assert(v.keys[space_idx(ps[i].kind)] is Some);
    }
}

/// `tx_sealed` of a transmit, from the seal and what the connection held.
#[verifier::spinoff_prover]
pub proof fn lemma_tx_sealed_of(old: SpecQuicServer, now: u64, m: SpecQuicServer, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        qs_kp_inv(old),
        ran_ok(old.log, old.tls),
        qs_complete_ok(old),
        qs_keys_discarded(old),
        super::qs_tls::done_stays(old.h3s.conn, super::qs_tls::answers(old.log)),
        qs_tx_kp(m, now, new, r, out),
        m.kp == qs_updated(old, now, r is Some).kp,
        m.keys == old.keys,
        m.log == old.log,
        r is Some ==> out.len() == packets_len(new.h3s.conn.v_out_log().last().packets),
        r is Some ==> super::qs_nums::nums_told(old),
    ensures
        tx_sealed(old, now, new, r is Some, out),
{
    if r is Some {
        lemma_tx_parts(m, now, new, r, out);
        lemma_updated_held(old, now, true);
        let (l, v) = (new.h3s.conn.v_out_log().last(), qs_updated(old, now, true));
        lemma_seal_whole(l, v, out);
        if out.len() == packets_len(l.packets) {
            lemma_held_used(old, l.packets);
        }
        lemma_seal_counts(l, v, new, out);
    }
    reveal(tx_sealed);
}

/// `protect_keyed_kp` counts a 1-RTT packet when it leaves none out.
#[verifier::spinoff_prover]
proof fn lemma_counts(ps: Seq<SpecOutPacket>, v: SpecQuicServer)
    requires
        forall|i: int| 0 <= i < ps.len() ==> protect_ok(#[trigger] ps[i]),
        v.kp matches Some(k) && k.phase == (k.gen % 2 == 1),
    ensures
        ({
            let (k, r) = (v.kp->Some_0, protect_keyed_kp(ps, v.keys, v.kp->Some_0));
            &&& r.1.gen == k.gen && k.sent <= r.1.sent
            &&& r.0.len() == packets_len(ps) && has_one_rtt(ps) ==> k.sent + 1 < conf_limit() && k.sent < r.1.sent
        }),
    decreases ps.len(),
{
    hide(protect_ok);
    hide(rfc_protect);
    hide(rfc_protect_g);
    hide(rfc_protect_kp);
    hide(out_packet_len);
    if ps.len() > 0 {
        let (q, p, k) = (ps.drop_last(), ps.last(), v.kp->Some_0);
        assert forall|i: int| 0 <= i < q.len() implies protect_ok(#[trigger] q[i]) by {
            assert(q[i] == ps[i]);
        }
        lemma_counts(q, v);
        lemma_whole_kp(q, v);
        crate::qsg::kp::lemma_protect_keyed_keeps(q, v.keys, k);
        let r = protect_keyed_kp(q, v.keys, k);
        assert(protect_ok(ps[ps.len() - 1]));
        lemma_whole_step(p, v, r, packets_len(q));
        assert(out_packet_len(p) > 0) by {
            reveal(out_packet_len);
        }
        if protect_keyed_kp(ps, v.keys, k).0.len() == packets_len(ps) && has_one_rtt(ps) && !(p.kind is OneRtt) {
            let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt;
            assert(q[i] == ps[i]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_seal_counts(l: SpecOutDatagram, v: SpecQuicServer, new: SpecQuicServer, out: Seq<u8>)
    requires
        out == rfc_protect_datagram_kp(l, v.keys, v.kp).0,
        new.kp == kp_synced(new.keys, rfc_protect_datagram_kp(l, v.keys, v.kp).1),
        forall|i: int| 0 <= i < l.packets.len() ==> protect_ok(#[trigger] l.packets[i]),
        gen_ok(v.log, v.kp, v.sec),
        v.kp is Some <==> v.keys[2] is Some,
    ensures
        tx_counted(v, new, l.packets, out),
{
    hide(protect_ok);
    if v.kp is Some {
        assert(v.kp->Some_0.phase == (v.kp->Some_0.gen % 2 == 1)) by {
            reveal(gen_at);
        }
        lemma_counts(l.packets, v);
        crate::qsg::kp::lemma_packets_count(l.packets);
    } else if out.len() == packets_len(l.packets) && has_one_rtt(l.packets) {
        lemma_whole(l, v);
        let i = choose|i: int| 0 <= i < l.packets.len() && (#[trigger] l.packets[i]).kind is OneRtt;
        assert(v.keys[space_idx(l.packets[i].kind)] is Some);
    }
}

/// The two of the bytes `out`.
#[verifier::spinoff_prover]
proof fn lemma_seal_whole(l: SpecOutDatagram, v: SpecQuicServer, out: Seq<u8>)
    requires
        out == rfc_protect_datagram_kp(l, v.keys, v.kp).0,
        forall|i: int| 0 <= i < l.packets.len() ==> protect_ok(#[trigger] l.packets[i]),
        held_ok(v.log, v.keys, v.tls.cfg, v.tls.tp),
        gen_ok(v.log, v.kp, v.sec),
        link_ok(v),
        v.kp is Some <==> v.keys[2] is Some,
    ensures
        out.len() == packets_len(l.packets) ==> out == sealed_all(l.packets, v) && sealed_under(v.log, l.packets, v) && all_keyed(l.packets, v.keys),
{
    if out.len() == packets_len(l.packets) {
        lemma_whole(l, v);
        lemma_under(l.packets, v);
    }
}

/// A datagram's bytes, when they are all there could be.
#[verifier::spinoff_prover]
proof fn lemma_whole(l: SpecOutDatagram, v: SpecQuicServer)
    requires
        forall|i: int| 0 <= i < l.packets.len() ==> protect_ok(#[trigger] l.packets[i]),
        gen_ok(v.log, v.kp, v.sec),
        v.kp is Some <==> v.keys[2] is Some,
        rfc_protect_datagram_kp(l, v.keys, v.kp).0.len() == packets_len(l.packets),
    ensures
        rfc_protect_datagram_kp(l, v.keys, v.kp).0 == sealed_all(l.packets, v),
        all_keyed(l.packets, v.keys),
{
    hide(protect_ok);
    hide(rfc_protect_g);
    crate::qsg::kp::lemma_packets_count(l.packets);
    if v.kp is Some {
        assert(v.kp->Some_0.phase == (v.kp->Some_0.gen % 2 == 1)) by {
            reveal(gen_at);
        }
        lemma_whole_kp(l.packets, v);
    } else {
        lemma_whole_none(l.packets, v);
    }
}

/// Nothing sent, nothing to say.
pub proof fn lemma_tx_none(old: SpecQuicServer, now: u64, new: SpecQuicServer, out: Seq<u8>)
    ensures
        tx_sealed(old, now, new, false, out),
{
    reveal(tx_sealed);
}

} // verus!
