//! Row audit-silent-client, docs/rca/2026-12-27-backoff-outruns-idle.md: a client that completes the handshake and is never heard of again
//! keeps its slot. Each probe for what it never acknowledged doubles the PTO, and the idle timeout of three PTOs with it, ahead of the clock.
//! This test records the defect: it turns red when the connection is given up in time, and then the row closes.
mod common;

use common::*;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

const SEC: u64 = 1_000_000;

#[test]
fn a_vanished_client_is_kept_for_a_day() {
    let ini = || PlainPacket { kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }] };
    let mut c = Connection::accept_b(&ini(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![ini()], None, 0, &rnd(1), Tracked::assume_new());
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![hs], None, 10, &rnd(9), Tracked::assume_new());
    c.on_peer_params(&ptp(), 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    // HANDSHAKE_DONE goes out, and nothing ever comes back.
    let mut now = 10;
    let mut expired = 0;
    while c.poll_transmit_b(now, Tracked::assume_new()).is_some() {}
    while now < 24 * 3600 * SEC {
        now = c.next_timeout().unwrap().max(now);
        c.on_timeout_b(now, &rnd(3), Tracked::assume_new());
        assert_eq!(c.phase(), Phase::Open, "given up after {} s", now / SEC);
        expired += 1;
        while c.poll_transmit_b(now, Tracked::assume_new()).is_some() {}
    }
    // The idle timeout that both sides advertised was over within the first few.
    assert!(expired < 30);
}
