//! The idle timeout of a client that vanishes with a packet of the server's unacknowledged (row mm-idle-endless,
//! docs/rca/2026-12-26-idle-timeout-that-never-comes.md).
mod common;
use common::*;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

/// RFC 9000 §10.1: "the connection is silently closed and its state is discarded when it remains idle for longer than" the timeout, here 30 s.
/// Ours waits three times the probe timeout at least, with the backoff it has when it looks. Each probe is due before that and doubles it, so the
/// connection of a client that is gone is kept as long as the clock runs. What is asserted here is that fault, to be turned round when it is mended.
#[test]
fn a_client_that_is_gone_is_kept_for_ever() {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), Tracked::assume_new());
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![hs], None, 10, &rnd(9), Tracked::assume_new());
    c.on_peer_params(&ptp(), 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    assert_eq!((ltp().max_idle_timeout, ptp().max_idle_timeout), (30_000, 0));
    // the HANDSHAKE_DONE, which nobody acknowledges
    while c.poll_transmit_b(20, Tracked::assume_new()).is_some() {}
    const YEAR: u64 = 365 * 24 * 3_600 * 1_000_000;
    while let Some(t) = c.next_timeout().filter(|t| *t <= YEAR) {
        c.on_timeout_b(t, &rnd(3), Tracked::assume_new());
        for _ in 0..16 {
            c.backlog_step_b(0, Tracked::assume_new());
        }
        while c.poll_transmit_b(t, Tracked::assume_new()).is_some() {}
    }
    assert_eq!(c.phase(), Phase::Open);
}
