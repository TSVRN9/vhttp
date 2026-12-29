//! A PATH_CHALLENGE that comes while the server's table of packets sent is nearly full (row echo-held-records,
//! docs/rca/2026-12-27-response-behind-the-probe-reserve.md).
mod common;

use common::*;
use quic::ack::AckFrame;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

struct Run {
    c: Connection,
    pn: u64,
    now: u64,
    /// The server's packets in flight, oldest first.
    held: Vec<u64>,
    responses: usize,
    /// Those of `held` that are a piece of one byte.
    small: Vec<u64>,
}

impl Run {
    fn drain(&mut self) {
        while let Some(d) = self.c.poll_transmit_b(self.now, Tracked::assume_new()) {
            for p in d.packets.iter().filter(|p| p.kind == PacketKind::OneRtt) {
                self.responses += p.frames.iter().filter(|f| matches!(f, Frame::PathResponse(_))).count();
                if !p.frames.iter().all(|f| matches!(f, Frame::Ack(_) | Frame::Padding)) {
                    self.held.push(p.pn);
                }
                if p.frames.iter().any(|f| matches!(f, Frame::Stream { .. })) {
                    self.small.push(p.pn);
                }
            }
        }
    }

    fn send(&mut self, frames: Vec<Frame>) {
        self.now += 10;
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid: L0.to_vec(), scid: vec![], token: vec![], pn: self.pn, frames };
        self.pn += 1;
        self.c.on_datagram_b(0, 1200, vec![p], None, self.now, &rnd(5), true, Tracked::assume_new());
        for _ in 0..8 {
            self.c.backlog_step_b(0, Tracked::assume_new());
        }
        self.drain();
    }

    /// The client acknowledges packets `lo..=hi`.
    fn ack(&mut self, lo: u64, hi: u64) {
        self.held.retain(|n| *n < lo || *n > hi);
        self.send(vec![Frame::Ack(AckFrame { largest: hi, delay: 0, first_range: hi - lo, ranges: vec![].into(), ecn: None })]);
    }

    fn write(&mut self, id: u64, n: usize) {
        assert_eq!(self.c.stream_write_b(id, &vec![7; n], false, Tracked::assume_new()), Ok(n));
        self.drain();
    }

    fn ack_oldest(&mut self) {
        let old = self.held[0];
        self.ack(old, old);
    }

    /// A PATH_CHALLENGE more, and whether it was answered at once.
    fn asked(&mut self) -> bool {
        let was = self.responses;
        self.send(vec![Frame::PathChallenge([7; 8])]);
        self.responses > was
    }

    /// A PATH_CHALLENGE that the window lets the server answer.
    fn ask(&mut self) {
        while self.room() < 1200 {
            self.ack_oldest();
        }
        assert!(self.asked());
    }

    fn room(&self) -> u64 {
        self.c.send_room(0, Tracked::assume_new())
    }
}

/// The streams that the send buffer has room for at once.
const STREAMS: u64 = 10;

/// A client that asks for one PATH_RESPONSE after another and acknowledges only the oldest of the server's packets, one at a time, until `n` are
/// in flight. No packet is lost by that: none was sent before one acknowledged. First the window grows, then four pieces of one byte go out on each
/// stream.
fn many_held(n: usize) -> Run {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut l = ltp();
    l.initial_max_streams_bidi = STREAMS;
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &l, Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![hs], None, 10, &rnd(9), true, Tracked::assume_new());
    let mut p = ptp();
    p.initial_max_data = 1 << 30;
    p.initial_max_stream_data_bidi_local = 1 << 30;
    c.on_peer_params(&p, 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    // our IDs are drawn by the timer that the handshake arms, due at once
    c.on_timeout_b(10, &rnd(2), Tracked::assume_new());
    let mut r = Run { c, pn: 0, now: 20, held: vec![], responses: 0, small: vec![] };
    r.drain();
    for i in 0..STREAMS {
        r.send(vec![Frame::Stream { stream_id: 4 * i, offset: 0, data: vec![1], fin: false }]);
    }
    while r.held.len() < 986 {
        r.ask();
    }
    for i in 0..4 * STREAMS {
        r.write(4 * (i % STREAMS), 1);
        r.ack_oldest();
    }
    while r.held.len() < n {
        r.ask();
    }
    assert_eq!(r.held.len(), n);
    r
}

/// RFC 9000 §8.2.2: "An endpoint MUST NOT delay transmission of a packet containing a PATH_RESPONSE frame unless constrained by
/// congestion control." The records that are kept for probes are no such constraint.
#[test]
fn a_response_does_not_wait_for_the_probe_reserve() {
    let mut r = many_held(992);
    assert!(r.asked());
    assert_eq!(r.held.len(), 993);
}

/// Asked again and again, the server fills the last records too, if the client keeps the burst limit open by acknowledging one old packet at a
/// time. Then the table has none, and no probe is owed that could have one freed (RFC 9002 §6.2.4), so the response waits. No window keeps it: the
/// acknowledgement of a packet of less than 100 bytes lets go the response of 1200. What is asserted here is what is left of the fault (row
/// echo-held-records), to be turned round when it is mended.
#[test]
fn a_full_table_and_no_window_holds_a_response() {
    let mut r = many_held(992);
    // the oldest packet is one of the small pieces
    while r.held.len() < 1024 || !r.small.contains(&r.held[0]) {
        r.ack_oldest();
        while r.held.len() < 1024 && r.asked() {}
    }
    assert!(!r.asked());
    let was = r.responses;
    r.ack_oldest();
    assert_eq!(r.responses, was + 1);
}
