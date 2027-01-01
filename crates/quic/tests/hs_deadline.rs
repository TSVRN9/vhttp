//! docs/rca/2026-12-22-handshake-no-deadline.md: a client that never finishes the handshake cannot hold its
//! slot by refreshing the idle timer with Initials. The proof is `Connection::timed_out`'s and `timers_cover`'s
//! handshake clauses with every op's frame on `hs_dl`; this is the attack, run.
mod common;

use common::*;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

const SEC: u64 = 1_000_000;

fn ini(pn: u64, frames: Vec<Frame>) -> PlainPacket {
    PlainPacket { kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn, frames }
}

fn accepted(t0: u64) -> Connection {
    let first = || ini(0, vec![Frame::Crypto { offset: 0, data: vec![1; 100] }]);
    let mut c = Connection::accept_b(&first(), 1200, 0, t0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, t0, &rnd(1), true, Tracked::assume_new());
    c
}

/// Runs the connection's timers due by `now`, as the shell does, and drains its sends; the time it closed, if it did.
fn run_to(c: &mut Connection, now: u64) -> Option<u64> {
    for _ in 0..1000 {
        match c.next_timeout() {
            Some(t) if t <= now => {
                c.on_timeout_b(t, &rnd(3), true, Tracked::assume_new());
                if c.phase() == Phase::Closed {
                    return Some(t);
                }
                while c.poll_transmit_b(t, Tracked::assume_new()).is_some() {}
            },
            _ => return None,
        }
    }
    panic!("the timers never settled");
}

/// The audit's attack: one ClientHello Initial, then a PING-only Initial every 5 s. Each is accepted and restarts the
/// 30 s idle timer; the connection closes at its handshake deadline all the same.
#[test]
fn initial_pings_do_not_outlive_the_handshake_deadline() {
    let t0 = 7 * SEC;
    let mut c = accepted(t0);
    for i in 1..=12u64 {
        let now = t0 + 5 * i * SEC;
        if let Some(t) = run_to(&mut c, now) {
            assert_eq!(t, t0 + 10 * SEC);
            return;
        }
        c.on_datagram_b(0, 1200, vec![ini(i, vec![Frame::Ping])], None, now, &rnd(2), true, Tracked::assume_new());
        assert_eq!(c.phase(), Phase::Open, "a PING-only Initial is accepted");
    }
    panic!("still open 60 s after accept with the handshake unfinished");
}

/// A completed handshake has no deadline: only the idle timeout closes it.
#[test]
fn completed_handshake_outlives_the_deadline() {
    let mut c = accepted(0);
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![hs], None, 10, &rnd(9), true, Tracked::assume_new());
    c.on_peer_params(&ptp(), 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    // our IDs are drawn by the timer that the handshake arms, due at once
    c.on_timeout_b(10, &rnd(2), true, Tracked::assume_new());
    assert!(run_to(&mut c, 20 * SEC).is_none());
    assert_eq!(c.phase(), Phase::Open);
}
