//! When a connection that is closing gets the client's stateless reset, its end stays where it was (RFC 9000 §10.2.2;
//! docs/rca/2026-12-28-reset-moved-the-end.md).
mod common;

use common::*;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

const MS: u64 = 1_000;
const TOKEN: [u8; 16] = [1; 16];

fn drain(c: &mut Connection, now: u64) -> usize {
    let mut n = 0;
    while c.poll_transmit_b(now, Tracked::assume_new()).is_some() {
        n += 1;
    }
    n
}

/// A connection open on one path, that sends to the ID to which `TOKEN` belongs.
fn open() -> Connection {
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
    drain(&mut c, 20);
    let id = Frame::NewConnectionId { seq: 1, retire_prior_to: 1, cid: vec![0xd1; 8], reset_token: TOKEN };
    let p = PlainPacket { kind: PacketKind::OneRtt, dcid: L0.to_vec(), scid: vec![], token: vec![], pn: 0, frames: vec![id] };
    c.on_datagram_b(0, 1200, vec![p], None, 30, &rnd(10), true, Tracked::assume_new());
    assert!(drain(&mut c, 30) > 0);
    assert_eq!(c.phase(), Phase::Open);
    c
}

/// When the timers, run as the shell runs them, have the connection's state go.
fn over(c: &mut Connection) -> u64 {
    loop {
        let t = c.next_timeout().expect("a deadline until it is closed");
        c.on_timeout_b(t, &rnd(3), true, Tracked::assume_new());
        if c.phase() == Phase::Closed {
            return t;
        }
    }
}

fn closing() -> Connection {
    let mut c = open();
    c.close(0x100, true, &[], 100 * MS, Tracked::assume_new());
    assert_eq!(drain(&mut c, 100 * MS), 1);
    assert_eq!(c.phase(), Phase::Closing);
    c
}

/// "the draining state ends when the closing state would have ended": whenever the reset comes, and however often.
#[test]
fn a_reset_does_not_move_the_end_of_a_closing_connection() {
    let end = over(&mut closing());
    assert!(end > 100 * MS);
    for at in [100 * MS, 150 * MS, end - 1] {
        let mut c = closing();
        c.on_reset_candidate(&TOKEN, 0, at);
        c.on_reset_candidate(&TOKEN, 0, at);
        assert_eq!((c.phase(), c.next_timeout()), (Phase::Draining, Some(end)), "reset at {at}");
        assert_eq!(drain(&mut c, at), 0);
        assert_eq!(over(&mut c), end, "reset at {at}");
    }
}

/// An open connection has no end yet: its draining period is counted from the reset on.
#[test]
fn a_reset_of_an_open_connection_begins_the_period() {
    let period = over(&mut closing()) - 100 * MS;
    let mut c = open();
    c.on_reset_candidate(&TOKEN, 0, 200 * MS);
    assert_eq!((c.phase(), c.next_timeout()), (Phase::Draining, Some(200 * MS + period)));
    assert_eq!(over(&mut c), 200 * MS + period);
}
