//! dq-crypto-level: RFC 9001 §4 and §4.9 (TLS's bytes, first or again, at the encryption level TLS wrote them) and
//! §4.9.1 (no Initial packet after the first Handshake packet). The proof is `log_crypto` and `initial_ended` in
//! `conn_inv` (api_spec/crypto_log.rs); this is the state, run.
mod common;

use common::*;
use quic::ack::AckFrame;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

fn pkt(kind: PacketKind, dcid: &[u8], pn: u64, frames: Vec<Frame>) -> PlainPacket {
    PlainPacket { kind, dcid: dcid.to_vec(), scid: C1.to_vec(), token: vec![], pn, frames }
}

/// A server with a flight written: 90 bytes of 7 at Initial, 700 bytes of 9 at Handshake.
fn flight() -> Connection {
    let first = || pkt(PacketKind::Initial, &S1, 0, vec![Frame::Crypto { offset: 0, data: vec![1; 100] }]);
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    c.crypto_write_b(PacketKind::Initial, &[7; 90], Tracked::assume_new());
    c.crypto_write_b(PacketKind::Handshake, &[9; 700], Tracked::assume_new());
    c
}

/// Everything sent at `now`: per CRYPTO frame its packet's kind and its bytes, after checking the level; and the kinds.
fn drain(c: &mut Connection, now: u64) -> (Vec<(PacketKind, usize)>, Vec<PacketKind>) {
    let (mut crypto, mut kinds) = (vec![], vec![]);
    while let Some(d) = c.poll_transmit_b(now, Tracked::assume_new()) {
        for p in d.packets.iter() {
            kinds.push(p.kind);
            for f in p.frames.iter() {
                if let Frame::Crypto { data, .. } = f {
                    let want = if p.kind == PacketKind::Initial { 7 } else { 9 };
                    assert!(p.kind != PacketKind::OneRtt && data.iter().all(|b| *b == want), "{:?}", p.kind);
                    crypto.push((p.kind, data.len()));
                }
            }
        }
    }
    (crypto, kinds)
}

/// A lost Initial CRYPTO frame goes out again at Initial, though the Handshake keys are in use.
#[test]
fn sent_again_at_its_own_level() {
    let mut c = flight();
    let (crypto, _) = drain(&mut c, 0);
    assert!(crypto.contains(&(PacketKind::Initial, 90)));
    assert!(crypto.iter().any(|(k, _)| *k == PacketKind::Handshake));
    // Probe timeouts until an Initial probe is out; its ACK declares the first packet lost by time (§6.1.2).
    let mut again = vec![];
    let (mut t, mut sent) = (0, 1);
    for _ in 0..4 {
        t = c.next_timeout().unwrap();
        c.on_timeout_b(t, &rnd(4), true, Tracked::assume_new());
        let (crypto, kinds) = drain(&mut c, t);
        again.extend(crypto);
        sent += kinds.iter().filter(|k| **k == PacketKind::Initial).count() as u64;
        if sent > 1 {
            break;
        }
    }
    assert!(sent > 1, "an Initial probe");
    let f = Frame::Ack(AckFrame { largest: sent - 1, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None });
    c.on_datagram_b(0, 1200, vec![pkt(PacketKind::Initial, &rnd(1)[..8], 1, vec![f])], None, t + 10_000, &rnd(3), true, Tracked::assume_new());
    for _ in 0..16 {
        c.backlog_step_b(0, Tracked::assume_new());
    }
    again.extend(drain(&mut c, t + 10_000).0);
    assert!(again.contains(&(PacketKind::Initial, 90)), "{again:?}");
}

/// The first Handshake packet ends Initial: its unacknowledged CRYPTO data is not sent again, at any level.
#[test]
fn no_initial_after_a_handshake_packet() {
    let mut c = flight();
    assert!(drain(&mut c, 0).1.contains(&PacketKind::Initial));
    let hs = pkt(PacketKind::Handshake, &rnd(1)[..8], 0, vec![Frame::Ping]);
    c.on_datagram_b(0, 1200, vec![hs], None, 1_000, &rnd(3), true, Tracked::assume_new());
    let mut kinds = drain(&mut c, 1_000).1;
    for _ in 0..4 {
        let Some(t) = c.next_timeout() else { break };
        c.on_timeout_b(t, &rnd(4), true, Tracked::assume_new());
        kinds.extend(drain(&mut c, t).1);
    }
    assert!(!kinds.is_empty() && !kinds.contains(&PacketKind::Initial), "{kinds:?}");
}

/// RFC 9001 §4.9.1: a Handshake packet that itself ends the connection (it acknowledges a packet never sent) discards the Initial keys like any
/// other, so the close goes out in a Handshake packet alone (docs/rca/2026-12-25-close-under-initial.md).
#[test]
fn no_initial_close_for_a_handshake_packet() {
    let mut c = flight();
    drain(&mut c, 0);
    let bad = Frame::Ack(AckFrame { largest: 1000, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None });
    c.on_datagram_b(0, 1200, vec![pkt(PacketKind::Handshake, &rnd(1)[..8], 0, vec![bad])], None, 10, &rnd(3), true, Tracked::assume_new());
    let d = c.poll_transmit_b(10, Tracked::assume_new()).expect("a close");
    assert!(d.packets.iter().any(|p| p.frames.iter().any(|f| matches!(f, Frame::ConnectionClose { .. }))));
    let kinds: Vec<_> = d.packets.iter().map(|p| p.kind).collect();
    assert_eq!(kinds, [PacketKind::Handshake]);
}
