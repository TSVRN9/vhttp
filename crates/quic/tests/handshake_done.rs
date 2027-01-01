//! dq-handshake-done: RFC 9001 §4.1.2 (a server sends HANDSHAKE_DONE as soon as the handshake is complete) and RFC 9000
//! §13.3 (again until one is acknowledged). The proof is `done_sent`, `done_kept` and `owed_clear` in the ensures of
//! `on_handshake_complete`, `backlog_step` and `poll_transmit`; this is the state, run.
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

fn pkt(kind: PacketKind, dcid: &[u8], pn: u64, frames: Vec<Frame>) -> PlainPacket {
    PlainPacket { kind, dcid: dcid.to_vec(), scid: C1.to_vec(), token: vec![], pn, frames }
}

fn completed() -> Connection {
    let first = || pkt(PacketKind::Initial, &S1, 0, vec![Frame::Crypto { offset: 0, data: vec![1; 100] }]);
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    let mut tp = ptp();
    tp.initial_source_connection_id = Some(C1.to_vec());
    c.on_peer_params(&tp, 0);
    c.on_handshake_complete_b(b"h3", 0, &rnd(2), Tracked::assume_new());
    // our IDs are drawn by the timer that the handshake arms, due at once
    c.on_timeout_b(0, &rnd(2), true, Tracked::assume_new());
    assert_eq!(c.phase(), Phase::Open, "{:?}", c.close_info());
    c
}

/// Everything sent at `now`: the numbers of the 1-RTT packets that carry HANDSHAKE_DONE, and the last 1-RTT number.
fn drain(c: &mut Connection, now: u64) -> (Vec<u64>, Option<u64>) {
    let (mut done, mut last) = (vec![], None);
    while let Some(d) = c.poll_transmit_b(now, Tracked::assume_new()) {
        for p in d.packets.iter().filter(|p| p.kind == PacketKind::OneRtt) {
            last = Some(p.pn);
            if p.frames.iter().any(|f| matches!(f, Frame::HandshakeDone)) {
                done.push(p.pn);
            }
        }
    }
    (done, last)
}

fn acked(c: &mut Connection, pn: u64, of: u64, now: u64) {
    let f = Frame::Ack(AckFrame { largest: of, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None });
    // The CID the server chose for itself, from `accept`'s randomness: it takes no 1-RTT packet to the client's `S1`.
    let p = pkt(PacketKind::OneRtt, &rnd(1)[..8], pn, vec![f]);
    c.on_datagram_b(0, 1200, vec![p], None, now, &rnd(3), true, Tracked::assume_new());
    for _ in 0..16 {
        c.backlog_step_b(0, Tracked::assume_new());
    }
    assert_eq!(c.phase(), Phase::Open);
}

/// The completed handshake's first poll sends it, once.
#[test]
fn sent_when_the_handshake_completes() {
    let mut c = completed();
    assert_eq!(drain(&mut c, 0).0.len(), 1);
    assert_eq!(drain(&mut c, 0).0, []);
}

/// An acknowledged one is not sent again; a lost one is, until acknowledged.
#[test]
fn sent_again_until_acknowledged() {
    let mut c = completed();
    let first = drain(&mut c, 0).0[0];
    // No ACK: the PTO's probe is a later packet, whose ACK declares the first lost by time (§6.1.2).
    let pto = c.next_timeout().unwrap();
    c.on_timeout_b(pto, &rnd(4), true, Tracked::assume_new());
    let (done, last) = drain(&mut c, pto);
    let probe = last.expect("a probe");
    assert!(done.is_empty() && probe > first);
    acked(&mut c, 0, probe, pto + 10 * MS);
    let again = drain(&mut c, pto + 10 * MS).0;
    assert_eq!(again.len(), 1, "a lost HANDSHAKE_DONE goes out again");
    acked(&mut c, 1, again[0], pto + 20 * MS);
    assert_eq!(drain(&mut c, pto + 20 * MS).0, [], "an acknowledged one does not");
}
