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
/// It is three probe timeouts at least, and these without the backoff of the probes: with it each probe, due before the end, moved the end past the
/// next one, and the connection of a client that is gone was open after a year.
#[test]
fn a_client_that_is_gone_is_forgotten() {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![hs], None, 10, &rnd(9), true, Tracked::assume_new());
    c.on_peer_params(&ptp(), 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    // our IDs are drawn by the timer that the handshake arms, due at once
    c.on_timeout_b(10, &rnd(2), true, Tracked::assume_new());
    assert_eq!((ltp().max_idle_timeout, ptp().max_idle_timeout), (30_000, 0));
    // the HANDSHAKE_DONE, which nobody acknowledges
    while c.poll_transmit_b(20, Tracked::assume_new()).is_some() {}
    const YEAR: u64 = 365 * 24 * 3_600 * 1_000_000;
    let (mut probes, mut gone) = (0, None);
    while let Some(t) = c.next_timeout().filter(|t| *t <= YEAR) {
        c.on_timeout_b(t, &rnd(3), true, Tracked::assume_new());
        for _ in 0..16 {
            c.backlog_step_b(0, Tracked::assume_new());
        }
        while c.poll_transmit_b(t, Tracked::assume_new()).is_some() {
            probes += 1;
        }
        if c.phase() != Phase::Open && gone.is_none() {
            gone = Some(t);
        }
    }
    // 30 s after the HANDSHAKE_DONE, the first packet that asked for an answer since the client was heard, though probes went out until then
    assert_eq!((c.phase(), gone), (Phase::Closed, Some(20 + 30_000_000)));
    assert!(probes >= 3, "{probes}");
}

/// RFC 9000 §10.2: a closing connection persists for three PTOs. Parameters we refuse (§7.3) still name the client's max_ack_delay, and the
/// PTO is of it: 3 x (999 ms + 1000 ms).
#[test]
fn refused_params_kept_three_pto_of_their_ack_delay() {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    let mut tp = ptp();
    tp.max_ack_delay = 1000;
    tp.initial_source_connection_id = Some(vec![0x55; 8]);
    c.on_peer_params(&tp, 10);
    assert_eq!(c.phase(), Phase::Closing);
    assert_eq!(c.next_timeout(), Some(10 + 3 * (999_000 + 1_000_000)));
}
