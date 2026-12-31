//! Regression test of docs/rca/2026-12-28-discard-dropped-losses.md: a packet number space's keys are discarded while the
//! controller has not yet taken all of a lost batch. The losses stay the controller's: nothing but an ACK goes until it has
//! them all, and persistent congestion (RFC 9002 §7.6.2) then leaves the minimum window.
mod common;

use common::*;
use quic::ack::AckFrame;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

const MS: u64 = 1_000;

fn ini(pn: u64, frames: Vec<Frame>) -> PlainPacket {
    PlainPacket { kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn, frames }
}

fn ack(pn: u64) -> Frame {
    Frame::Ack(AckFrame { largest: pn, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None })
}

fn accepted() -> Connection {
    let first = || ini(0, vec![Frame::Crypto { offset: 0, data: vec![1; 100] }]);
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    c
}

/// Every packet sent at `now` until nothing is left: its space, its number and whether it elicits an ACK.
fn drain(c: &mut Connection, now: u64) -> Vec<(PacketKind, u64, bool)> {
    let mut v = vec![];
    while let Some(d) = c.poll_transmit_b(now, Tracked::assume_new()) {
        for p in &d.packets {
            v.push((p.kind, p.pn, p.frames.iter().any(|f| !matches!(f, Frame::Ack(_)))));
        }
    }
    v
}

/// The lost and acknowledged records' work, a constant number of steps for this test's few records.
fn pump(c: &mut Connection) {
    for _ in 0..16 {
        c.backlog_step_b(0, Tracked::assume_new());
    }
}

fn write(c: &mut Connection, k: PacketKind, n: usize) {
    c.crypto_write_b(k, &vec![2; n], Tracked::assume_new());
}

/// Everything that goes out at `now`, in bytes.
fn flush(c: &mut Connection, now: u64) -> usize {
    let mut n = 0;
    while let Some(d) = c.poll_transmit_b(now, Tracked::assume_new()) {
        n += datagram_len(&d);
    }
    n
}

/// Initial packets at 110, 1150, 1155 and 1300 ms, the last acknowledged at 1410 ms: the first three are lost, the first two
/// more than the persistent congestion duration apart. The controller takes `k` records, then a Handshake packet of the
/// client's discards the Initial space, acknowledging with `acks` the server's Handshake packet of 0 ms. What goes before the
/// controller has the rest, and after.
fn run(k: usize, acks: bool, between: bool) -> (usize, usize) {
    let mut c = accepted();
    write(&mut c, PacketKind::Initial, 50);
    if acks {
        write(&mut c, PacketKind::Handshake, 50);
    }
    let first = drain(&mut c, 0);
    c.on_datagram_b(0, 12000, vec![ini(1, vec![ack(0)])], None, 100 * MS, &rnd(2), true, Tracked::assume_new());
    pump(&mut c);
    let mut last = 0;
    let mut mid = None;
    for at in [110, 1150, 1155, 1300] {
        if between && at == 1150 {
            write(&mut c, PacketKind::Handshake, 50);
            let v = drain(&mut c, 500 * MS);
            mid = v.iter().find(|p| p.0 == PacketKind::Handshake && p.2).map(|p| p.1);
        }
        write(&mut c, PacketKind::Initial, 50);
        let v = drain(&mut c, at * MS);
        if let Some(p) = v.iter().filter(|p| p.0 == PacketKind::Initial && p.2).last() {
            last = p.1;
        }
    }
    c.on_datagram_b(0, 1200, vec![ini(2, vec![ack(last)])], None, 1410 * MS, &rnd(2), true, Tracked::assume_new());
    for _ in 0..k {
        c.backlog_step_b(0, Tracked::assume_new());
    }
    let mut frames = vec![Frame::Ping];
    if acks {
        let p = first.iter().find(|p| p.0 == PacketKind::Handshake && p.2).expect("a Handshake packet of 0 ms");
        frames.push(ack(p.1));
    }
    if between {
        frames.push(ack(mid.expect("a Handshake packet of 500 ms")));
    }
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), ..ini(0, frames) };
    c.on_datagram_b(0, 1200, vec![hs], None, 1410 * MS, &rnd(2), true, Tracked::assume_new());
    assert_eq!(c.phase(), Phase::Open);
    write(&mut c, PacketKind::Handshake, 9000);
    let before = flush(&mut c, 1600 * MS);
    pump(&mut c);
    (before, flush(&mut c, 1600 * MS))
}

#[test]
fn a_discard_between_two_takes_keeps_the_persistent_congestion() {
    for k in 0..8 {
        let (before, after) = run(k, false, false);
        // while a lost record waits, an ACK alone; after, kMinimumWindow (2 * 1200)
        assert!(k >= 4 || before < 100, "k={k}: {before} bytes went with losses waiting");
        assert!(before + after <= 2400 + 100, "k={k}: {before} + {after} bytes");
        assert!(before + after >= 1200, "k={k}: {before} + {after} bytes");
    }
}

/// The same, where the packet that discards also acknowledges a Handshake packet sent before the four: it says nothing of a
/// packet sent between them, and the lot is judged as it was declared (RFC 9002 B.8;
/// docs/rca/2026-12-28-discard-dropped-losses.md).
#[test]
fn a_discard_with_an_ack_of_an_earlier_handshake_packet_keeps_the_persistent_congestion() {
    for k in 0..8 {
        let (before, after) = run(k, true, false);
        assert!(k >= 4 || before < 100, "k={k}: {before} bytes went with losses waiting");
        assert!(before + after <= 2400 + 100, "k={k}: {before} + {after} bytes");
        assert!(before + after >= 1200, "k={k}: {before} + {after} bytes");
    }
}

/// The packet that discards acknowledges a Handshake packet sent between the first two lost, once the controller has taken both:
/// the two were declared lost and counted before the ACK was read, so persistent congestion is theirs (RFC 9002 B.8).
#[test]
fn an_ack_read_after_the_two_were_counted_keeps_the_persistent_congestion() {
    // the first take is of the acknowledged packet, so the second lost one is counted at the third
    for k in 3..8 {
        let (before, after) = run(k, false, true);
        assert!(before + after <= 2400 + 100, "k={k}: {before} + {after} bytes");
    }
}

/// The client's transport parameters arrive with a `max_ack_delay` of 200 ms after the Initial packets of `run` are lost and
/// before the controller has all of them, as they do when the client is asked to retry its ClientHello. The lot is judged by
/// the delay held when it was declared lost, the default 25 ms (RFC 9002 B.8; docs/rca/2026-12-29-delay-at-the-pump.md).
#[test]
fn parameters_after_a_loss_do_not_change_its_persistent_congestion() {
    for k in 0..3 {
        let mut c = accepted();
        write(&mut c, PacketKind::Initial, 50);
        drain(&mut c, 0);
        c.on_datagram_b(0, 12000, vec![ini(1, vec![ack(0)])], None, 100 * MS, &rnd(2), true, Tracked::assume_new());
        pump(&mut c);
        let mut last = 0;
        for at in [110, 1150, 1155, 1300] {
            write(&mut c, PacketKind::Initial, 50);
            let v = drain(&mut c, at * MS);
            if let Some(p) = v.iter().filter(|p| p.0 == PacketKind::Initial && p.2).last() {
                last = p.1;
            }
        }
        c.on_datagram_b(0, 1200, vec![ini(2, vec![ack(last)])], None, 1410 * MS, &rnd(2), true, Tracked::assume_new());
        for _ in 0..k {
            c.backlog_step_b(0, Tracked::assume_new());
        }
        let mut p = ptp();
        p.max_ack_delay = 200;
        c.on_peer_params(&p, 1410 * MS);
        assert_eq!(c.phase(), Phase::Open);
        pump(&mut c);
        write(&mut c, PacketKind::Initial, 9000);
        let n = flush(&mut c, 1600 * MS);
        // kMinimumWindow (2 * 1200)
        assert!(n >= 1200 && n <= 2400 + 100, "k={k}: {n} bytes");
    }
}
