//! docs/rca/2026-12-22-pto-beside-loss-time.md: RFC 9002 §6.2.1, "The PTO timer MUST NOT be set if a timer is set for time
//! threshold loss detection", over all packet number spaces (A.8, A.9). The proof is `ld_alone` in `next_timeout`'s ensures
//! and `pto_timed` in `on_timeout`'s; this is the state, run.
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
    PlainPacket { kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn, frames: frames.into() }
}

fn ack(pn: u64) -> Frame {
    Frame::Ack(AckFrame { largest: pn, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None })
}

fn accepted() -> Connection {
    let first = || ini(0, vec![Frame::Crypto { offset: 0, data: vec![1; 100] }]);
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()].into(), None, 0, &rnd(1), Tracked::assume_new());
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
        c.backlog_step_b(Tracked::assume_new());
    }
}

fn write(c: &mut Connection, k: PacketKind, n: usize) {
    c.crypto_write_b(k, &vec![2; n], Tracked::assume_new());
}

/// Initial 0 and Handshake 0 leave at 0 ms, Initial 1 and 2 at 195 ms, and an ACK of Initial 2 comes at 295 ms: an RTT of
/// 100 ms, so a PTO of 100 + 4 x 50 = 300 ms and a loss delay of 112.5 ms. Handshake's PTO is then at 300 ms and Initial 1's
/// loss time at 307.5 ms. Until the loss time no PTO fires; at it, Handshake's does, with one backoff step.
#[test]
fn no_pto_beside_another_spaces_loss_time() {
    let mut c = accepted();
    write(&mut c, PacketKind::Initial, 50);
    write(&mut c, PacketKind::Handshake, 50);
    assert_eq!(eliciting(&drain(&mut c, 0)), [PacketKind::Initial, PacketKind::Handshake]);
    for pn in 1..=2 {
        write(&mut c, PacketKind::Initial, 50);
        assert_eq!(drain(&mut c, 195 * MS), [(PacketKind::Initial, pn, true)]);
    }
    c.on_datagram_b(0, 1200, vec![ini(1, vec![ack(2)])].into(), None, 295 * MS, &rnd(2), Tracked::assume_new());
    assert_eq!(c.phase(), Phase::Open);
    // Initial 0, sent 295 ms ago, is lost already and goes out again.
    pump(&mut c);
    drain(&mut c, 295 * MS);

    let loss = 307 * MS + 500;
    assert_eq!(c.next_timeout(Tracked::assume_new()), Some(loss), "the loss time is the timer, not Handshake's PTO at 300 ms");
    c.on_timeout_b(300 * MS, &rnd(3), Tracked::assume_new());
    assert_eq!(drain(&mut c, 300 * MS), [], "a probe sent beside a pending loss time");
    assert_eq!(c.next_timeout(Tracked::assume_new()), Some(loss));

    // The loss time runs out: Initial 1 is lost, and with no loss time left Handshake's PTO, already past, fires once.
    c.on_timeout_b(loss, &rnd(3), Tracked::assume_new());
    pump(&mut c);
    assert!(eliciting(&drain(&mut c, loss)).contains(&PacketKind::Handshake), "Handshake's probe");
    assert_eq!(c.next_timeout(Tracked::assume_new()), Some(loss + 2 * 300 * MS), "one backoff step");
}

/// Initial and Handshake data in flight with no loss time: the earliest PTO fires alone, one backoff step, and the other
/// space sends a probe beside it (§6.2.4), as its own packets may be the only ones the client can open.
#[test]
fn one_pto_probes_every_space_in_flight() {
    let mut c = accepted();
    write(&mut c, PacketKind::Initial, 50);
    write(&mut c, PacketKind::Handshake, 50);
    drain(&mut c, 0);
    // §6.2.2: before a sample, the RTT is 333 ms and its variation half that, so the PTO is 999 ms.
    let pto = c.next_timeout(Tracked::assume_new()).unwrap();
    assert!((998 * MS..=1000 * MS).contains(&pto), "{pto}");
    c.on_timeout_b(pto, &rnd(3), Tracked::assume_new());
    let mut sent = eliciting(&drain(&mut c, pto));
    sent.dedup();
    assert_eq!(sent, [PacketKind::Initial, PacketKind::Handshake]);
    assert_eq!(c.next_timeout(Tracked::assume_new()), Some(pto + 2 * pto));
}

/// RFC 9002 §6.2.2.1: with some 20 bytes of the anti-amplification budget left no probe fits, so no PTO is armed and none backs
/// off, until the client's next datagram, when the overdue PTO fires as the first one.
#[test]
fn no_pto_without_room_for_a_probe() {
    let mut c = accepted();
    let mut left = 3 * 1200;
    let mut send = |c: &mut Connection, n: usize| {
        write(c, PacketKind::Handshake, n);
        let mut m = 0;
        while let Some(d) = c.poll_transmit_b(0, Tracked::assume_new()) {
            m += datagram_len(&d, Tracked::assume_new());
        }
        left -= m;
        (m, left)
    };
    let (m, _) = send(&mut c, 500);
    let (_, l) = send(&mut c, 1000);
    // The first datagram's overhead, for the sizes of the last two.
    let over = m - 500;
    let (_, l) = send(&mut c, l - 1000 - over);
    let (_, l) = send(&mut c, l - over + 30);
    assert!((1..40).contains(&l), "{l}");

    let quiet = c.next_timeout(Tracked::assume_new()).unwrap();
    assert!(quiet >= 10_000 * MS, "a PTO at {quiet} with no room for a probe");
    c.on_timeout_b(2_000 * MS, &rnd(3), Tracked::assume_new());
    assert_eq!(drain(&mut c, 2_000 * MS), []);
    c.on_datagram_b(0, 1200, vec![ini(1, vec![Frame::Ping])].into(), None, 2_100 * MS, &rnd(2), Tracked::assume_new());
    let pto = c.next_timeout(Tracked::assume_new()).unwrap();
    assert!((998 * MS..=1000 * MS).contains(&pto), "{pto}");
    c.on_timeout_b(2_100 * MS, &rnd(3), Tracked::assume_new());
    assert!(eliciting(&drain(&mut c, 2_100 * MS)).contains(&PacketKind::Handshake));
    assert_eq!(c.next_timeout(Tracked::assume_new()), Some(2_100 * MS + 2 * pto), "one backoff step");
}
