//! RFC 9002 §7.6.2 over all packet number spaces and §7.8, run: what a loss leaves of the congestion window, and when the
//! window grows. The proofs are `pc_floor` in `pc_apply` and `conn_limited` in `poll_transmit`'s ensures.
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

/// The spaces of `v`'s ack-eliciting packets, in order.
fn eliciting(v: &[(PacketKind, u64, bool)]) -> Vec<PacketKind> {
    v.iter().filter(|p| p.2).map(|p| p.0).collect()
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

/// Handshake packets sent at 110 ms and 1150 ms are lost in one ACK, further apart than the persistent congestion duration
/// (RFC 9002 §7.6.1). `between`: an Initial packet sent at 600 ms is acknowledged at 700 ms. Gives
/// the connection and the bytes that go out next.
fn after_long_loss(between: bool) -> (Connection, usize) {
    let mut c = long_loss(between);
    pump(&mut c);
    let n = fill(&mut c, 1300 * MS).0;
    (c, n)
}

/// `after_long_loss` before the lost packets are declared.
fn long_loss(between: bool) -> Connection {
    let (mut c, last) = long_silence(between);
    acked(&mut c, 0, last, 1300);
    c
}

/// Handshake packet `pn` of the client acknowledges ours, `largest`, at `at` ms.
fn acked(c: &mut Connection, pn: u64, largest: u64, at: u64) {
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), ..ini(pn, vec![ack(largest)]) };
    c.on_datagram_b(0, 1200, vec![hs], None, at * MS, &rnd(2), true, Tracked::assume_new());
    assert_eq!(c.phase(), Phase::Open);
}

/// `long_loss` before the ACK, and the last packet sent, which that one acknowledges.
fn long_silence(between: bool) -> (Connection, u64) {
    let mut c = accepted();
    write(&mut c, PacketKind::Initial, 50);
    drain(&mut c, 0);
    c.on_datagram_b(0, 1200, vec![ini(1, vec![ack(0)])], None, 100 * MS, &rnd(2), true, Tracked::assume_new());
    pump(&mut c);
    write(&mut c, PacketKind::Handshake, 50);
    assert_eq!(eliciting(&drain(&mut c, 110 * MS)), [PacketKind::Handshake]);
    if between {
        write(&mut c, PacketKind::Initial, 50);
        let i = drain(&mut c, 600 * MS).iter().find(|p| p.0 == PacketKind::Initial).unwrap().1;
        c.on_datagram_b(0, 1200, vec![ini(2, vec![ack(i)])], None, 700 * MS, &rnd(2), true, Tracked::assume_new());
        pump(&mut c);
    }
    let mut last = 0;
    for at in [1150, 1200] {
        write(&mut c, PacketKind::Handshake, 50);
        last = drain(&mut c, at * MS).last().unwrap().1;
    }
    (c, last)
}

/// 9000 more bytes to send at `now`: how many bytes go out, and the last packet number.
fn fill(c: &mut Connection, now: u64) -> (usize, u64) {
    write(c, PacketKind::Handshake, 9000);
    let (mut n, mut pn) = (0, 0);
    while let Some(d) = c.poll_transmit_b(now, Tracked::assume_new()) {
        n += datagram_len(&d);
        pn = d.packets.last().unwrap().pn;
    }
    (n, pn)
}

/// RFC 9002 §7.6.2: no persistent congestion when a packet of another space, sent between the two lost ones, was acknowledged.
/// The window of 12 000 bytes is then halved, not cut to the minimum of 2400.
#[test]
fn an_acknowledged_packet_of_another_space_ends_the_run() {
    let cut = after_long_loss(false).1;
    assert!(cut <= 2400, "{cut}");
    let halved = after_long_loss(true).1;
    assert!((4000..=6000).contains(&halved), "{halved}");
}

/// RFC 9002 §7.6.1, B.8: the losses are judged by the round trip held when they are declared. One more packet goes at 1201 ms and is
/// acknowledged at 3000 ms, before the controller took the lost ones: by that sample they would lie too close together
/// (docs/rca/2026-12-27-losses-judged-late.md).
#[test]
fn a_sample_after_the_loss_does_not_undo_it() {
    let (mut c, last) = long_silence(false);
    write(&mut c, PacketKind::Handshake, 50);
    let next = drain(&mut c, 1201 * MS).last().unwrap().1;
    acked(&mut c, 0, last, 1300);
    acked(&mut c, 1, next, 3000);
    pump(&mut c);
    let cut = fill(&mut c, 3000 * MS).0;
    assert!(cut <= 2400, "{cut}");
}

/// RFC 9002 §7.3.2, §7.6.2: a packet detected lost ends the window. Until it is declared nothing but an ACK goes out: the window it
/// leaves here is the minimum of 2400 bytes, not the 6000 of an ordinary loss.
#[test]
fn nothing_goes_out_by_a_window_that_a_loss_has_ended() {
    let mut c = long_loss(false);
    write(&mut c, PacketKind::Handshake, 9000);
    assert_eq!(eliciting(&drain(&mut c, 1300 * MS)), []);
    pump(&mut c);
    let (mut n, mut pns) = (0, 0);
    while let Some(d) = c.poll_transmit_b(1300 * MS, Tracked::assume_new()) {
        n += datagram_len(&d);
        pns += 1;
    }
    assert!(pns > 0 && n <= 2400, "{n}");
}

/// RFC 9002 §7.8: "When this occurs, the congestion window SHOULD NOT be increased". The packets acknowledged before the loss
/// left the window of 12 000 bytes nearly empty, so half of 12 000 is what the loss leaves; once 6000 bytes in flight have
/// filled that, their acknowledgment grows it.
#[test]
fn only_a_filled_window_grows() {
    let (mut c, n) = after_long_loss(true);
    assert!((4801..=6000).contains(&n), "{n}");
    let hs = |pn, a, r| PlainPacket {
        kind: PacketKind::Handshake,
        dcid: L0.to_vec(),
        ..ini(pn, vec![Frame::Ack(AckFrame { largest: a, delay: 0, first_range: r, ranges: vec![].into(), ecn: None })])
    };
    let (mut now, mut pn, mut most) = (1300 * MS, 7, n);
    for i in 1..4 {
        now += 100 * MS;
        c.on_datagram_b(0, 1200, vec![hs(i, pn, pn - 3)], None, now, &rnd(2), true, Tracked::assume_new());
        assert_eq!(c.phase(), Phase::Open);
        pump(&mut c);
        let (m, last) = fill(&mut c, now);
        most = most.max(m);
        pn = last;
    }
    assert!(most > 6000, "{most}");
}
