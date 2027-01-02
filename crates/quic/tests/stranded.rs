//! RFC 9000 §10: a server may drop a connection's state only without a validated path it can send on. The active path
//! loses its connection ID while the only ID left is held by the client's other validated address
//! (`Connection::rewrite_active`): the connection goes on there. It used to close silently.
mod common;

use common::*;
use quic::conn::*;
use quic::tp::TransportParams;
use quic::datagram::*;
use quic::ack::AckFrame;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::path::PathState;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

const D1: [u8; 8] = [0xd1; 8];
const D2: [u8; 8] = [0xd2; 8];
const D3: [u8; 8] = [0xd3; 8];

fn new_cid(seq: u64, retire_prior_to: u64, cid: [u8; 8]) -> Frame {
    Frame::NewConnectionId { seq, retire_prior_to, cid: cid.to_vec(), reset_token: [seq as u8; 16] }
}

struct Client {
    c: Connection,
    pn: u64,
    /// The server's connection IDs, as its NEW_CONNECTION_ID frames give them.
    ids: Vec<Vec<u8>>,
    /// The latest challenge sent to each path.
    challenge: [Option<[u8; 8]>; 3],
}

impl Client {
    fn drain(&mut self, now: u64) {
        while let Some(d) = self.c.poll_transmit_b(now, Tracked::assume_new()) {
            for p in d.packets.iter() {
                for f in p.frames.iter() {
                    match f {
                        Frame::NewConnectionId { cid, .. } => self.ids.push(cid.to_vec()),
                        Frame::PathChallenge(x) => self.challenge[d.path as usize] = Some(*x),
                        _ => {},
                    }
                }
            }
        }
    }

    fn send(&mut self, path: PathId, dcid: Vec<u8>, frames: Vec<Frame>, now: u64) {
        self.send_len(path, dcid, frames, now, 1200);
    }

    fn send_len(&mut self, path: PathId, dcid: Vec<u8>, frames: Vec<Frame>, now: u64, len: usize) {
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid, scid: vec![], token: vec![], pn: self.pn, frames };
        self.pn += 1;
        self.c.on_datagram_b(path, len, vec![p], None, now, &rnd(10 + self.pn as u8), true, Tracked::assume_new());
        self.drain(now);
    }
}

fn open() -> Client {
    open_with(&ltp(), &ptp())
}

fn open_with(tp: &TransportParams, pp: &TransportParams) -> Client {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), tp, Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![hs], None, 10, &rnd(9), true, Tracked::assume_new());
    c.on_peer_params(pp, 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    // our IDs are drawn by the timer that the handshake arms, due at once
    c.on_timeout_b(10, &rnd(2), true, Tracked::assume_new());
    let mut t = Client { c, pn: 0, ids: vec![], challenge: [None; 3] };
    t.drain(20);
    t
}

/// Path 0 (active) holds the ID with sequence number 1, path 1 (validated) the one with 2, and no other is left.
fn two_paths() -> Client {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    assert_eq!(t.c.path_dcid(0), Some(D1.to_vec()));
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    let other = t.ids[0].clone();
    assert_ne!(other, L0.to_vec());
    t.send(1, other.clone(), vec![Frame::Ping], 3_000);
    assert_eq!(t.c.path_dcid(1), Some(D2.to_vec()));
    let x = t.challenge[1].expect("the new path is challenged");
    t.send(1, other, vec![Frame::PathResponse(x)], 4_000);
    assert_eq!(t.c.path_state(1), Some(PathState::Validated));
    t.send(0, L0.to_vec(), vec![Frame::Ping], 5_000);
    assert_eq!(t.c.active_path(), 0);
    assert_eq!(t.c.phase(), Phase::Open);
    t
}

#[test]
fn moves_to_the_validated_path_that_has_an_id() {
    let mut t = two_paths();
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2)], 6_000);
    assert_eq!(t.c.phase(), Phase::Open);
    assert_eq!(t.c.active_path(), 1);
    assert_eq!(t.c.path_dcid(1), Some(D2.to_vec()));
    assert_eq!(t.c.path_dcid(0), None, "the retired ID is used no more (§5.1.2)");
}

/// RFC 9000 §9.3.3: the client leaves path 1 before it was validated, and path 1 is validated all the same. The challenge out there is the one: none
/// replaces it (§9.3), and its answer is taken (§8.2.3).
#[test]
fn the_path_left_is_challenged_though_never_validated() {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    let other = t.ids[0].clone();
    t.send(1, other.clone(), vec![Frame::Ping], 3_000);
    assert_eq!(t.c.active_path(), 1);
    assert_ne!(t.c.path_state(1), Some(PathState::Validated));
    let first = t.challenge[1].take().expect("the new path is challenged");
    t.send(0, L0.to_vec(), vec![Frame::Ping], 4_000);
    assert_eq!(t.c.active_path(), 0);
    assert_eq!(t.challenge[1], None);
    t.send(1, other, vec![Frame::PathResponse(first)], 5_000);
    assert_eq!(t.c.path_state(1), Some(PathState::Validated));
}

/// RFC 9000 §19.15: the same NEW_CONNECTION_ID may come again, and here it comes with Retire Prior To raised. The active path's ID is retired, and the
/// only one left was used on the other path, which is not validated (§9.5): no validated address has an ID to send to it with, and the connection
/// ends without a word (§10).
#[test]
fn a_repeat_that_retires_the_last_id_of_a_validated_path_ends_the_connection() {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    let other = t.ids[0].clone();
    t.send(1, other, vec![Frame::Ping], 3_000);
    assert_eq!(t.c.path_dcid(1), Some(D2.to_vec()));
    assert_ne!(t.c.path_state(1), Some(PathState::Validated));
    t.send(0, L0.to_vec(), vec![Frame::Ping], 4_000);
    assert_eq!(t.c.active_path(), 0);
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2)], 5_000);
    assert_eq!(t.c.phase(), Phase::Closed);
}

/// What `drain` sends now: each packet's number and whether it carries the first byte of stream 3.
fn sends(t: &mut Client, now: u64) -> Vec<(u64, bool)> {
    for _ in 0..8 {
        t.c.backlog_step_b(0, Tracked::assume_new());
    }
    let mut out = vec![];
    while let Some(d) = t.c.poll_transmit_b(now, Tracked::assume_new()) {
        for p in d.packets.iter() {
            out.push((p.pn, p.frames.iter().any(|f| matches!(f, Frame::Stream { offset: 0, .. }))));
        }
    }
    out
}

/// RFC 9002 §6.1.2: the time threshold of the losses an ACK frame shows is that of the path active as its datagram arrived,
/// although a NEW_CONNECTION_ID before it in the same packet moved the connection. Path 0's round trip is the sample this
/// ACK gives (1 s, so nothing sent 1 s ago is lost); path 1 was never measured, and by its 333 ms the first packet would be.
#[test]
fn an_ack_after_the_move_keeps_the_threshold_of_the_path_it_arrived_under() {
    let mut t = two_paths();
    assert_eq!(t.c.stream_write_b(3, &[7; 40], false, Tracked::assume_new()), Ok(40));
    let first = sends(&mut t, 10_000);
    assert_eq!(first.len(), 1);
    assert!(first[0].1);
    assert_eq!(t.c.stream_write_b(3, &[8; 40], false, Tracked::assume_new()), Ok(40));
    let second = sends(&mut t, 11_000);
    assert_eq!(second.len(), 1);
    let ack = Frame::Ack(AckFrame { largest: second[0].0, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None });
    let p = PlainPacket { kind: PacketKind::OneRtt, dcid: L0.to_vec(), scid: vec![], token: vec![], pn: t.pn, frames: vec![new_cid(2, 2, D2), ack] };
    let now = 1_011_000;
    t.c.on_datagram_b(0, 1200, vec![p], None, now, &rnd(99), true, Tracked::assume_new());
    assert_eq!(t.c.phase(), Phase::Open);
    assert_eq!(t.c.active_path(), 1, "the NEW_CONNECTION_ID moved the connection");
    assert!(sends(&mut t, now).iter().all(|&(_, again)| !again), "the first packet was declared lost by the other path's threshold");
}

/// The only ID left is held by a path that nothing was sent to: its datagram only probed, and was acknowledged on the active path.
/// No datagram went under the ID, so §9.5 binds it to no address, and the connection goes on with it where its validated path is.
#[test]
fn takes_back_an_id_that_nothing_went_under() {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    let other = t.ids[0].clone();
    let p = PlainPacket { kind: PacketKind::OneRtt, dcid: other, scid: vec![], token: vec![], pn: t.pn, frames: vec![new_cid(2, 1, D2)] };
    t.pn += 1;
    t.c.on_datagram_b(1, 1200, vec![p], None, 3_000, &rnd(77), true, Tracked::assume_new());
    while let Some(d) = t.c.poll_transmit_b(3_000, Tracked::assume_new()) {
        assert_eq!(d.path, 0, "nothing goes to the probing address");
    }
    assert_eq!(t.c.path_dcid(1), Some(D2.to_vec()), "but an ID is reserved for it");
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2)], 4_000);
    assert_eq!(t.c.phase(), Phase::Open);
    assert_eq!(t.c.path_dcid(0), Some(D2.to_vec()));
    assert_eq!(t.c.path_dcid(1), None);
}

/// The only ID left is held by two paths that nothing was sent to: their datagrams only probed, under one ID of ours, so the second
/// took the first's (§9.5 MAY). No datagram went under it, so it is bound to no address, and the connection goes on with it where
/// its validated path is. It used to close silently.
#[test]
fn takes_back_an_id_that_two_paths_share_unused() {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    let other = t.ids[0].clone();
    for (path, now) in [(1, 3_000), (2, 3_500)] {
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid: other.clone(), scid: vec![], token: vec![], pn: t.pn, frames: vec![new_cid(2, 1, D2)] };
        t.pn += 1;
        t.c.on_datagram_b(path, 1200, vec![p], None, now, &rnd(70 + path as u8), true, Tracked::assume_new());
        while let Some(d) = t.c.poll_transmit_b(now, Tracked::assume_new()) {
            assert_eq!(d.path, 0, "nothing goes to a probing address");
        }
    }
    assert_eq!((t.c.path_dcid(1), t.c.path_dcid(2)), (Some(D2.to_vec()), Some(D2.to_vec())), "both are given the one ID");
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2)], 4_000);
    assert_eq!(t.c.phase(), Phase::Open);
    assert_eq!(t.c.path_dcid(0), Some(D2.to_vec()));
    assert_eq!((t.c.path_dcid(1), t.c.path_dcid(2)), (None, None));
}

/// RFC 9000 §9.5: the client used one of our IDs on both addresses, so it linked the two itself, and one of its IDs sent to both
/// links nothing more. The active path loses its ID, and the only one left is held by such a path, which is not validated: the
/// connection goes on with that ID. It used to close silently.
#[test]
fn takes_the_id_of_a_path_the_client_linked() {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    t.send(1, L0.to_vec(), vec![Frame::Ping], 3_000);
    let other = t.ids[0].clone();
    t.send(1, other.clone(), vec![Frame::Ping], 3_500);
    assert_eq!(t.c.path_dcid(1), Some(D2.to_vec()), "a new ID of ours gets a new ID of theirs");
    t.send(1, other, vec![Frame::Ping], 3_600);
    assert_ne!(t.c.path_state(1), Some(PathState::Validated));
    t.send(0, L0.to_vec(), vec![Frame::Ping], 4_000);
    assert_eq!(t.c.active_path(), 0);
    assert_eq!(t.c.path_dcid(0), Some(D1.to_vec()));
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2)], 5_000);
    assert_eq!(t.c.phase(), Phase::Open);
    assert_eq!(t.c.active_path(), 0);
    assert_eq!(t.c.path_dcid(0), Some(D2.to_vec()));
}

/// The active path loses its ID, joined to no holder of one; the client's other validated address lost its own too, but the client used
/// one of our IDs there and on an address that still holds one (§9.5 MAY). The connection moves to the validated address under that
/// ID. It used to close silently.
#[test]
fn gives_the_linked_id_to_another_validated_path() {
    let mut tp = ltp();
    tp.active_connection_id_limit = 8;
    let mut pp = ptp();
    pp.active_connection_id_limit = 8;
    let mut t = open_with(&tp, &pp);
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    t.send(0, L0.to_vec(), vec![new_cid(3, 1, D3)], 2_500);
    let (y1, y2) = (t.ids[0].clone(), t.ids[1].clone());
    // path 1 takes D2 and is validated, path 2 takes D3 and is not
    t.send(1, y1.clone(), vec![Frame::Ping], 3_000);
    let x = t.challenge[1].expect("the new path is challenged");
    t.send(1, y1.clone(), vec![Frame::PathResponse(x)], 3_100);
    assert_eq!(t.c.path_state(1), Some(PathState::Validated));
    t.send(2, y2.clone(), vec![Frame::Ping], 3_200);
    // the client uses path 2's ID of ours from path 1 once, then its own again
    t.send(1, y2, vec![Frame::Ping], 3_300);
    t.send(1, y1, vec![Frame::Ping], 3_400);
    t.send(0, L0.to_vec(), vec![Frame::Ping], 4_000);
    assert_eq!(t.c.active_path(), 0);
    let held: Vec<_> = (0..3).map(|p| t.c.path_dcid(p)).collect();
    assert_eq!(held, vec![Some(D1.to_vec()), Some(D2.to_vec()), Some(D3.to_vec())], "one ID each");
    t.send(0, L0.to_vec(), vec![new_cid(3, 3, D3)], 5_000);
    assert_eq!(t.c.phase(), Phase::Open);
    assert_eq!(t.c.active_path(), 1);
    assert_eq!(t.c.path_dcid(1), Some(D3.to_vec()));
}

/// RFC 9000 §5.1.2: "Upon receipt of an increased Retire Prior To field, the peer MUST stop using the corresponding connection IDs". The repeat that
/// strands also retires sequence number 1, under which nothing ever went: the connection closes without a word, so no RETIRE_CONNECTION_ID for it goes out.
#[test]
fn closes_with_a_retired_id_whose_retire_has_not_gone_out() {
    let mut tp = ltp();
    tp.active_connection_id_limit = 4;
    let mut t = open_with(&tp, &ptp());
    t.send(0, L0.to_vec(), vec![new_cid(2, 0, D2)], 1_000);
    let other = t.ids[0].clone();
    t.send(1, other, vec![Frame::Ping], 3_000);
    assert_eq!(t.c.path_dcid(1), Some(D2.to_vec()), "path 1 takes sequence number 2");
    assert_ne!(t.c.path_state(1), Some(PathState::Validated));
    t.send(0, L0.to_vec(), vec![Frame::Ping], 3_500);
    // Sequence number 1 comes late, and nothing is sent under it.
    t.send(0, L0.to_vec(), vec![new_cid(1, 0, D1)], 4_000);
    assert_eq!(t.c.active_path(), 0);
    assert_eq!(t.c.phase(), Phase::Open);
    assert_ne!(t.c.path_dcid(0), Some(D1.to_vec()));
    let p = PlainPacket { kind: PacketKind::OneRtt, dcid: L0.to_vec(), scid: vec![], token: vec![], pn: t.pn, frames: vec![new_cid(2, 2, D2)] };
    t.c.on_datagram_b(0, 1200, vec![p], None, 5_000, &rnd(40), true, Tracked::assume_new());
    assert_eq!(t.c.phase(), Phase::Closed);
    assert!(t.c.poll_transmit_b(6_000, Tracked::assume_new()).is_none());
}

/// RFC 9000 §14.2: path 1 was validated by a small datagram, and the challenge in 1200 bytes that followed had no answer, so it
/// carries nothing more. The client is there once again and back, and then path 0's ID is retired: the only one left is path 1's,
/// which may not go to another address (§9.5). Nothing can be sent (§10).
#[test]
fn an_id_held_by_a_path_that_failed_its_mtu_check_is_no_path() {
    let mut tp = ltp();
    tp.active_connection_id_limit = 4;
    let mut t = open_with(&tp, &ptp());
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    let other = t.ids[0].clone();
    // A small datagram: the amplification limit keeps the challenge small.
    t.send_len(1, other.clone(), vec![Frame::Ping], 3_000, 100);
    let x = t.challenge[1].take().expect("the new path is challenged");
    t.send_len(1, other.clone(), vec![Frame::PathResponse(x)], 4_000, 100);
    assert_eq!(t.c.path_state(1), Some(PathState::Validated));
    assert!(t.challenge[1].is_some(), "and challenged again, in 1200 bytes");
    t.send(0, L0.to_vec(), vec![Frame::Ping], 5_000);
    assert_eq!(t.c.active_path(), 0);
    let late = 4_000_000;
    t.c.on_timeout_b(late, &rnd(33), true, Tracked::assume_new());
    t.drain(late);
    t.send(1, other, vec![Frame::Ping], late + 1_000);
    t.send(0, L0.to_vec(), vec![Frame::Ping], late + 2_000);
    assert_eq!(t.c.active_path(), 0);
    assert_eq!(t.c.phase(), Phase::Open);
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2)], late + 3_000);
    assert_eq!(t.c.phase(), Phase::Closed);
    assert!(t.c.close_info().is_none());
}

/// RFC 9000 §19.15 lets an ID given under two numbers be a connection error, and §9.5 forbids sending it to a second address. The
/// server notices a clash with an ID it still holds; one the client retired and gives again it takes. Here D1 goes to path 1 as
/// number 1, is retired, and comes again as number 3, and path 1 takes it again but never proves its address. When path 0's ID is
/// retired, D1 is the only one left and it is path 1's: the server has nowhere to send.
#[test]
fn an_id_given_again_under_a_second_number_is_no_path_elsewhere() {
    let mut tp = ltp();
    tp.active_connection_id_limit = 4;
    let mut t = open_with(&tp, &ptp());
    t.send(0, L0.to_vec(), vec![new_cid(1, 0, D1)], 1_000);
    let ours = t.ids[0].clone();
    t.send(1, ours.clone(), vec![Frame::Ping], 2_000);
    assert_eq!(t.c.path_dcid(1), Some(D1.to_vec()), "path 1 takes number 1");
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2)], 3_000);
    assert_eq!(t.c.path_dcid(0), Some(D2.to_vec()));
    assert_eq!(t.c.path_dcid(1), None, "number 1 is retired");
    t.send(0, L0.to_vec(), vec![new_cid(3, 2, D1)], 4_000);
    assert_eq!(t.c.phase(), Phase::Open, "the server does not notice the second number");
    t.send(1, ours, vec![Frame::Ping], 5_000);
    assert_eq!(t.c.path_dcid(1), Some(D1.to_vec()), "path 1 takes number 3");
    assert_ne!(t.c.path_state(1), Some(PathState::Validated));
    t.send(0, L0.to_vec(), vec![Frame::Ping], 6_000);
    assert_eq!(t.c.active_path(), 0);
    t.send(0, L0.to_vec(), vec![new_cid(3, 3, D1)], 7_000);
    assert_eq!(t.c.phase(), Phase::Closed);
}
/// As above, but path 2 then probes under another ID of ours, which parts the two (§9.5): one of them leaves D2, and nothing ever
/// went under it. The one that keeps it has proved no address, so D2 is still bound to none.
#[test]
fn takes_back_an_id_that_a_parted_path_left_unused() {
    let mut tp = ltp();
    tp.active_connection_id_limit = 8;
    let mut pp = ptp();
    pp.active_connection_id_limit = 8;
    let mut t = open_with(&tp, &pp);
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    let (y1, y2) = (t.ids[0].clone(), t.ids[1].clone());
    for (path, id, now) in [(1, y1.clone(), 3_000), (2, y1.clone(), 3_500), (2, y2, 3_600)] {
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid: id, scid: vec![], token: vec![], pn: t.pn, frames: vec![new_cid(2, 1, D2)] };
        t.pn += 1;
        t.c.on_datagram_b(path, 1200, vec![p], None, now, &rnd(70 + t.pn as u8), true, Tracked::assume_new());
        while let Some(d) = t.c.poll_transmit_b(now, Tracked::assume_new()) {
            assert_eq!(d.path, 0, "nothing goes to a probing address");
        }
    }
    let held = (t.c.path_dcid(1), t.c.path_dcid(2));
    assert!(held == (Some(D2.to_vec()), None) || held == (None, Some(D2.to_vec())), "one keeps it: {held:?}");
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2)], 4_000);
    assert_eq!(t.c.phase(), Phase::Open);
    assert_eq!(t.c.path_dcid(0), Some(D2.to_vec()));
}

#[test]
fn takes_back_an_id_that_two_parted_paths_left_unused() {
    let mut tp = ltp();
    tp.active_connection_id_limit = 8;
    let mut pp = ptp();
    pp.active_connection_id_limit = 8;
    let mut t = open_with(&tp, &pp);
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    let (y1, y2) = (t.ids[0].clone(), t.ids[1].clone());
    for (path, id, now) in [(1, y1.clone(), 3_000), (2, y1.clone(), 3_500), (3, y1.clone(), 3_550), (3, y2, 3_600)] {
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid: id, scid: vec![], token: vec![], pn: t.pn, frames: vec![new_cid(2, 1, D2)] };
        t.pn += 1;
        t.c.on_datagram_b(path, 1200, vec![p], None, now, &rnd(70 + t.pn as u8), true, Tracked::assume_new());
        while let Some(d) = t.c.poll_transmit_b(now, Tracked::assume_new()) {
            assert_eq!(d.path, 0, "nothing goes to a probing address");
        }
    }
    eprintln!("held: {:?}", (t.c.path_dcid(1), t.c.path_dcid(2), t.c.path_dcid(3)));
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2)], 4_000);
    assert_eq!(t.c.phase(), Phase::Open);
    assert_eq!(t.c.path_dcid(0), Some(D2.to_vec()));
}

/// Path 0 (active) holds D1 (number 1); path 1, probing under an ID of ours, holds D2 (number 2) and was sent a PATH_RESPONSE under it.
fn one_left_on_a_probing_path() -> Client {
    let mut tp = ltp();
    tp.active_connection_id_limit = 4;
    let mut t = open_with(&tp, &ptp());
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    let other = t.ids[0].clone();
    t.send(1, other, vec![Frame::PathChallenge([7; 8])], 3_000);
    assert_eq!(t.c.path_dcid(1), Some(D2.to_vec()));
    assert_ne!(t.c.path_state(1), Some(PathState::Validated));
    t.send(0, L0.to_vec(), vec![Frame::Ping], 4_000);
    assert_eq!(t.c.active_path(), 0);
    t
}

/// RFC 9000 §19.15: a Retire Prior To raised by one frame takes the active path's ID, and a later frame of the same packet gives a new one.
/// The connection has an ID to send with once the packet is read; it used to close silently between the two frames.
#[test]
fn a_later_frame_of_the_packet_gives_the_id_to_go_on_with() {
    let mut t = one_left_on_a_probing_path();
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2), new_cid(3, 2, D3)], 5_000);
    assert_eq!(t.c.phase(), Phase::Open);
    assert_eq!(t.c.active_path(), 0);
    assert_eq!(t.c.path_dcid(0), Some(D3.to_vec()));
}

/// With no such frame the connection still ends without a word, at the packet's end; frames between are read.
#[test]
fn a_packet_that_leaves_no_id_still_ends_the_connection() {
    let mut t = one_left_on_a_probing_path();
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2), Frame::Ping], 5_000);
    assert_eq!(t.c.phase(), Phase::Closed);
    assert!(t.c.close_info().is_none());
}

/// An error later in the packet cannot be told to the client, which the server has no ID to send to: silent, as before.
#[test]
fn an_error_after_the_last_id_is_gone_ends_the_connection_silently() {
    let mut t = one_left_on_a_probing_path();
    let ack = Frame::Ack(AckFrame { largest: 1_000, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None });
    t.send(0, L0.to_vec(), vec![new_cid(2, 2, D2), ack], 5_000);
    assert_eq!(t.c.phase(), Phase::Closed);
    assert!(t.c.close_info().is_none());
}

/// At that silent close no ID changes paths: the active path keeps the retired one, and the current ID, D2, stays with path 1, under which
/// it went out. The close used to give D2 to the active path, which nothing ever went under there
/// (docs/rca/2027-01-01-a-close-gave-an-id-nothing-went-under.md).
#[test]
fn a_silent_close_moves_no_id() {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![new_cid(1, 1, D1)], 1_000);
    t.send(0, L0.to_vec(), vec![new_cid(2, 1, D2)], 2_000);
    let other = t.ids[0].clone();
    t.send(1, other, vec![Frame::Ping], 3_000);
    t.send(0, L0.to_vec(), vec![Frame::Ping], 4_000);
    let p = PlainPacket { kind: PacketKind::OneRtt, dcid: L0.to_vec(), scid: vec![], token: vec![], pn: t.pn, frames: vec![new_cid(2, 2, D2)] };
    t.c.on_datagram_b(0, 1200, vec![p], None, 5_000, &rnd(40), true, Tracked::assume_new());
    assert_eq!(t.c.phase(), Phase::Closed);
    assert_eq!((t.c.path_dcid(0), t.c.path_dcid(1)), (Some(D1.to_vec()), Some(D2.to_vec())));
    assert!(t.c.poll_transmit_b(6_000, Tracked::assume_new()).is_none());
}
