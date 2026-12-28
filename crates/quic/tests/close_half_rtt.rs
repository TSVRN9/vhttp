//! RFC 9000 §10.2.3: a server that holds 1-RTT keys and has not completed the handshake sends its close in a 1-RTT packet too.
mod common;

use common::*;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

/// A server whose flight is out and whose client has sent one Initial only.
fn flight_sent() -> Connection {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), Tracked::assume_new());
    c.crypto_write_b(PacketKind::Initial, &[2; 90], Tracked::assume_new());
    c.crypto_write_b(PacketKind::Handshake, &[2; 700], Tracked::assume_new());
    c.on_peer_params(&ptp(), 0);
    while c.poll_transmit_b(0, Tracked::assume_new()).is_some() {}
    c
}

fn close_kinds(app: bool, reason: &[u8]) -> Vec<PacketKind> {
    let mut c = flight_sent();
    c.close(0x0a, app, reason, 1_000);
    let d = c.poll_transmit_b(1_000, Tracked::assume_new()).expect("a close goes");
    for p in d.packets.iter() {
        assert!(p.frames.len() == 1 && matches!(p.frames[0], Frame::ConnectionClose { .. }));
    }
    d.packets.iter().map(|p| p.kind).collect()
}

#[test]
fn a_close_before_completion_goes_in_1rtt_too() {
    use PacketKind::*;
    assert_eq!(close_kinds(false, &[b'x'; 64]), [Initial, Handshake, OneRtt]);
    assert_eq!(close_kinds(true, &[b'x'; 64]), [Initial, Handshake, OneRtt]);
}
