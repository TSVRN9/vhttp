//! What a server that closes in the middle of a packet leaves undone, though the packet's later frames were received: the cases in which
//! the master statement, which reads the whole packet, once refused it (mm-may-close-settled, mm-close-from-new-path), and a close that cannot go (mm-stop-no-budget).
mod common;

use common::*;
use quic::ack::AckFrame;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

const D1: [u8; 8] = [0xd1; 8];
const D2: [u8; 8] = [0xd2; 8];

fn new_cid(seq: u64, cid: [u8; 8]) -> Frame {
    Frame::NewConnectionId { seq, retire_prior_to: 0, cid: cid.to_vec(), reset_token: [seq as u8; 16] }
}

/// A connection past its handshake, and the server's IDs besides `L0`.
fn open() -> (Connection, Vec<Vec<u8>>) {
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
    let mut ids = vec![];
    for (_, p) in sent(&mut c, 20) {
        for f in p.frames.iter() {
            if let Frame::NewConnectionId { cid, .. } = f {
                ids.push(cid.to_vec());
            }
        }
    }
    (c, ids)
}

/// All that goes out at `now`: each packet, and the path of its datagram.
fn sent(c: &mut Connection, now: u64) -> Vec<(PathId, OutPacket)> {
    let mut out = vec![];
    while let Some(d) = c.poll_transmit_b(now, Tracked::assume_new()) {
        for p in d.packets {
            out.push((d.path, p));
        }
    }
    out
}

fn take(c: &mut Connection, path: PathId, dcid: &[u8], pn: u64, frames: Vec<Frame>, now: u64) {
    let p = PlainPacket { kind: PacketKind::OneRtt, dcid: dcid.to_vec(), scid: vec![], token: vec![], pn, frames };
    c.on_datagram_b(path, 1200, vec![p], None, now, &rnd(10 + pn as u8), true, Tracked::assume_new());
}

fn closes(out: &[(PathId, OutPacket)]) -> Vec<PathId> {
    out.iter().filter(|(_, p)| p.frames.iter().any(|f| matches!(f, Frame::ConnectionClose { .. }))).map(|(q, _)| *q).collect()
}

/// RFC 9000 §9.3: only a recipient that permits the migration sends to the new address. This one closes for the packet that would have
/// moved it, and its close goes to the address it was at.
#[test]
fn a_violation_from_a_new_address_moves_nothing() {
    let (mut c, ids) = open();
    take(&mut c, 0, &L0, 0, vec![new_cid(1, D1)], 1_000);
    sent(&mut c, 1_000);
    assert_eq!(c.active_path(), 0);
    // an ID never given (§19.16); PING is no probing frame (§9.1)
    take(&mut c, 1, &ids[0], 1, vec![Frame::Ping, Frame::RetireConnectionId(99)], 2_000);
    assert_eq!(c.phase(), Phase::Closing);
    assert_eq!(c.active_path(), 0);
    assert_eq!(closes(&sent(&mut c, 2_000)), vec![0]);
}

/// The control: without the violation the connection moves.
#[test]
fn the_same_packet_without_it_moves() {
    let (mut c, ids) = open();
    take(&mut c, 0, &L0, 0, vec![new_cid(1, D1)], 1_000);
    sent(&mut c, 1_000);
    take(&mut c, 1, &ids[0], 1, vec![Frame::Ping], 2_000);
    assert_eq!(c.phase(), Phase::Open);
    assert_eq!(c.active_path(), 1);
}

/// When the closing period ends of a connection that takes `frames` in one packet at 1 s, its own packets sent at 20 us still out.
fn period(frames: Vec<Frame>) -> u64 {
    let (mut c, _) = open();
    take(&mut c, 0, &L0, 0, vec![new_cid(1, D1)], 1_000);
    sent(&mut c, 1_000);
    take(&mut c, 0, &L0, 1, frames, 1_000_000);
    assert_eq!(c.phase(), Phase::Closing);
    assert_eq!(closes(&sent(&mut c, 1_000_000)), vec![0]);
    c.next_timeout().unwrap()
}

/// Number 1 for a second ID: an error a server MAY close for (RFC 9000 §19.15).
fn twice() -> Frame {
    new_cid(1, D2)
}

/// An ACK frame in front of the frame the server closes for is taken, one behind it is not: the round trip of one second that it shows
/// is in the closing period (three PTOs, §10.2) in the first case only.
#[test]
fn an_ack_behind_the_violation_is_not_taken() {
    let ack = || Frame::Ack(AckFrame { largest: 0, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None });
    let alone = period(vec![twice()]);
    assert_eq!(period(vec![twice(), ack()]), alone);
    assert_ne!(period(vec![ack(), twice()]), alone);
}

/// RFC 9000 §8.1: a server asked to stop closes a handshake whose client has used up what it may be sent. The close never goes, no act
/// shows it, and the state goes after three PTOs, long before the idle timeout (30 s) and the handshake's deadline (10 s).
#[test]
fn a_stop_with_no_budget_left_closes_in_silence() {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    c.crypto_write_b(PacketKind::Initial, &[2; 90], Tracked::assume_new());
    c.crypto_write_b(PacketKind::Handshake, &[2; 4000], Tracked::assume_new());
    assert!(!sent(&mut c, 0).is_empty());
    c.close(0x100, true, &[], 1_000, Tracked::assume_new());
    assert_eq!(c.phase(), Phase::Closing);
    assert_eq!(closes(&sent(&mut c, 1_000)), Vec::<PathId>::new());
    let end = c.next_timeout().unwrap();
    assert!(end < 5_000_000, "{end}");
    c.on_timeout_b(end, &rnd(3), true, Tracked::assume_new());
    assert_eq!(c.phase(), Phase::Closed);
}

/// A first close that the amplification limit held back goes once later datagrams raise the limit, undecryptable ones too (RFC 9000 §10.2.1).
#[test]
fn a_held_back_first_close_goes_later() {
    let first = PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first, 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.close(7, true, b"", 1, Tracked::assume_new());
    let sent_close = |c: &mut Connection, now| sent(c, now).iter().any(|(_, p)| p.frames.iter().any(|f| matches!(f, Frame::ConnectionClose { .. })));
    assert!(!sent_close(&mut c, 1), "nothing counted yet: no room for a close");
    // nothing opened in this one, and still too little
    c.on_datagram_b(0, 5, vec![], None, 2, &rnd(2), true, Tracked::assume_new());
    assert!(!sent_close(&mut c, 2));
    c.on_datagram_b(0, 100, vec![], None, 3, &rnd(3), true, Tracked::assume_new());
    assert!(sent_close(&mut c, 3));
}

/// RFC 9000 §8.1: "receipt of a packet protected with Handshake keys confirms that the peer successfully processed an Initial packet. Once an
/// endpoint has successfully processed a Handshake packet from the peer, it can consider the peer address to have been validated." So does the
/// server for the packet it closes for: a client that used up what it may be sent hears why.
#[test]
fn a_close_for_a_handshake_packet_goes_whatever_was_sent() {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    c.crypto_write_b(PacketKind::Initial, &[2; 90], Tracked::assume_new());
    c.crypto_write_b(PacketKind::Handshake, &[2; 4000], Tracked::assume_new());
    assert!(!sent(&mut c, 0).is_empty());
    // an ACK of a number never sent (§13.1), in a datagram too small to open the limit for an answer
    let bad = Frame::Ack(AckFrame { largest: 1000, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None });
    let p = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![bad] };
    c.on_datagram_b(0, 1, vec![p], None, 1_000, &rnd(2), true, Tracked::assume_new());
    assert_eq!(c.phase(), Phase::Closing);
    assert_eq!(closes(&sent(&mut c, 1_000)), vec![0]);
}

/// RFC 9000 §10.3.1: a Stateless Reset drains a connection that was closing too, and a draining endpoint sends nothing more (§10.2.2). So a
/// close still held back by the amplification limit (§8.1, on a path the client moved to) never goes, although the client's later datagrams,
/// its reset among them, would have raised the limit (docs/areas/cl-asleep4.md).
#[test]
fn a_reset_drops_a_close_held_back_on_a_new_path() {
    let (mut c, ids) = open();
    take(&mut c, 0, &L0, 0, vec![new_cid(1, D1)], 1_000);
    sent(&mut c, 1_000);
    // the client moves with a small datagram: what the server answers there takes all the limit allows
    let p = PlainPacket { kind: PacketKind::OneRtt, dcid: ids[0].clone(), scid: vec![], token: vec![], pn: 1, frames: vec![Frame::Ping] };
    c.on_datagram_b(1, 40, vec![p], None, 2_000, &rnd(11), true, Tracked::assume_new());
    assert_eq!(c.active_path(), 1);
    assert!(sent(&mut c, 2_000).iter().any(|(q, _)| *q == 1), "D1 is used: its reset token is one to take");
    c.close(0x100, true, &[0; 60], 3_000, Tracked::assume_new());
    assert_eq!(c.phase(), Phase::Closing);
    assert_eq!(closes(&sent(&mut c, 3_000)), Vec::<PathId>::new(), "no room for the close");
    c.on_reset_candidate(&[1; 16], 1, 4_000);
    assert_eq!(c.phase(), Phase::Draining);
    assert_eq!(closes(&sent(&mut c, 4_000)), Vec::<PathId>::new());
}

/// A close held back by the limit of RFC 9000 §8.1 goes once a datagram of the client's makes room, 100 ms before the closing period would
/// have ended. Returns the end set when it began, the time the close went, and the end after that.
fn late_held_close(end_it: impl FnOnce(&mut Connection)) -> (u64, u64, u64) {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    c.crypto_write_b(PacketKind::Initial, &[2; 90], Tracked::assume_new());
    c.crypto_write_b(PacketKind::Handshake, &[2; 4000], Tracked::assume_new());
    assert!(!sent(&mut c, 0).is_empty());
    end_it(&mut c);
    assert_eq!(closes(&sent(&mut c, 1_000)), Vec::<PathId>::new());
    let end = c.next_timeout().unwrap();
    let late = end - 100_000;
    let ping = PlainPacket { kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 1, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![ping], None, late, &rnd(2), true, Tracked::assume_new());
    assert!(!closes(&sent(&mut c, late)).is_empty());
    (end, late, c.next_timeout().unwrap())
}

/// The server's own shutdown did not have to close: the client, told late, is given three PTOs from then (§10.2, "at least").
#[test]
fn a_late_held_close_of_choice_restarts_the_period() {
    let (end, late, after) = late_held_close(|c| c.close(0x100, true, &[], 1_000, Tracked::assume_new()));
    assert_eq!(after, late + (end - 1_000));
}

/// A close that the RFC requires keeps the end it was given: the period began with the error.
#[test]
fn a_late_held_required_close_keeps_its_end() {
    let (end, _, after) = late_held_close(|c| c.close(0x0a, false, &[], 1_000, Tracked::assume_new()));
    assert_eq!(after, end);
}

/// Nor did an ACK of a number never sent (§13.1, "SHOULD"), which the code alone does not tell from a violation that must close. An Initial
/// with one opens room for its own close (§14.1), so the lateness here is the caller's: it polls 100 ms after.
#[test]
fn a_late_close_for_an_unsent_ack_restarts_the_period() {
    let first = PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first, 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first], None, 0, &rnd(1), true, Tracked::assume_new());
    let bad = Frame::Ack(AckFrame { largest: 1000, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None });
    let p = PlainPacket { kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 1, frames: vec![bad] };
    c.on_datagram_b(0, 1200, vec![p], None, 1_000, &rnd(2), true, Tracked::assume_new());
    assert_eq!(c.phase(), Phase::Closing);
    let end = c.next_timeout().unwrap();
    assert!(!closes(&sent(&mut c, 101_000)).is_empty());
    assert_eq!(c.next_timeout(), Some(end + 100_000));
}
