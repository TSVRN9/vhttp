//! Which of two paths keeps the one connection ID they shared, when RFC 9000 §9.5 has the server part them
//! (`Connection::part_paths`, docs/rca/2026-12-28-validated-path-robbed.md).
mod common;

use common::*;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::path::PathState;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

const MS: u64 = 1_000;

/// Three probe timeouts of a path with no round trip known: 3 x (333 + 4 x 166.5 + 25) ms.
const THREE: u64 = 3 * (333_000 + 4 * 166_500 + 25_000);

/// What went out: on which path, under which connection ID, with which frames.
type Out = (PathId, Vec<u8>, Vec<Frame>);

struct Client {
    c: Connection,
    pn: u64,
    ids: Vec<Vec<u8>>,
    out: Vec<Out>,
}

impl Client {
    fn drain(&mut self, now: u64) {
        while let Some(d) = self.c.poll_transmit_b(now, Tracked::assume_new()) {
            for p in d.packets {
                for f in p.frames.iter() {
                    if let Frame::NewConnectionId { cid, .. } = f {
                        self.ids.push(cid.to_vec());
                    }
                }
                self.out.push((d.path, p.dcid, p.frames));
            }
        }
    }

    /// The packet `pn` arrives on `path`.
    fn arrive(&mut self, path: PathId, pn: u64, dcid: &[u8], frames: Vec<Frame>, now: u64) {
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid: dcid.to_vec(), scid: vec![], token: vec![], pn, frames };
        self.c.on_datagram_b(path, 1200, vec![p], None, now, &rnd(10 + 8 * pn as u8), true, Tracked::assume_new());
        assert_eq!(self.c.phase(), Phase::Open);
        self.drain(now);
    }

    fn send(&mut self, path: PathId, dcid: &[u8], frames: Vec<Frame>, now: u64) {
        let pn = self.pn;
        self.pn += 1;
        self.arrive(path, pn, dcid, frames, now);
    }

    /// The server's timers up to `until`, as the shell runs them.
    fn wait(&mut self, until: u64) {
        while let Some(t) = self.c.next_timeout().filter(|t| *t <= until) {
            self.c.on_timeout_b(t, &rnd(3), true, Tracked::assume_new());
            for _ in 0..16 {
                self.c.backlog_step_b(0, Tracked::assume_new());
            }
            self.drain(t);
        }
    }

    /// The data of the last challenge that went to `path`.
    fn asked(&self, path: PathId) -> [u8; 8] {
        self.out.iter().rev().find_map(|(q, _, fs)| {
            fs.iter().find_map(|f| match f {
                Frame::PathChallenge(x) if *q == path => Some(*x),
                _ => None,
            })
        }).expect("a challenge")
    }

    /// The IDs that `path` was sent to under, in the order of their first use.
    fn under(&self, path: PathId) -> Vec<Vec<u8>> {
        let mut r: Vec<Vec<u8>> = vec![];
        for o in self.out.iter().filter(|o| o.0 == path) {
            if !r.contains(&o.1) {
                r.push(o.1.clone());
            }
        }
        r
    }

    fn at(&self) -> (PathId, Phase) {
        (self.c.active_path(), self.c.phase())
    }
}

/// A connection confirmed on path 0, whose client chose `scid` and gave no other connection ID.
fn open(scid: &[u8]) -> Client {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: scid.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: scid.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![hs], None, 10, &rnd(9), true, Tracked::assume_new());
    let mut tp = ptp();
    tp.initial_source_connection_id = Some(scid.to_vec());
    c.on_peer_params(&tp, 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    // our IDs are drawn by the timer that the handshake arms, due at once
    c.on_timeout_b(10, &rnd(2), true, Tracked::assume_new());
    let mut t = Client { c, pn: 0, ids: vec![], out: vec![] };
    t.drain(20);
    t.send(0, &L0, vec![Frame::Ping], 30);
    t
}

fn new_id(seq: u64, b: u8) -> Frame {
    Frame::NewConnectionId { seq, retire_prior_to: 0, cid: vec![b; 8], reset_token: [b; 16] }
}

/// Someone who sees the client's packets sends a copy of one from another address, ahead of it (RFC 9000 §9.3.2). The server goes there, with the ID
/// that it sends to the client with, and asks. The client, still at its own address, takes another of our IDs, and the two may share no longer. The
/// validated path keeps the ID: the server is back there, and stays when the challenge has had no answer.
#[test]
fn a_copied_packet_does_not_end_the_connection() {
    let mut t = open(&C1);
    let id = t.ids[0].clone();
    t.send(1, &L0, vec![Frame::Ping], 100 * MS);
    assert_eq!(t.at(), (1, Phase::Open));
    t.send(0, &id, vec![Frame::Ping], 150 * MS);
    let back = t.at();
    t.wait(3 * THREE);
    assert_eq!((back, t.at()), ((0, Phase::Open), (0, Phase::Open)));
    t.send(0, &id, vec![Frame::Ping], 3 * THREE + MS);
    assert_eq!((t.at(), t.under(0)), ((0, Phase::Open), vec![C1.to_vec()]));
}

/// The same, the copies of later packets ahead of the client's own too: it is the packet at the wrong address that brings the other ID of ours.
/// The validated path keeps the ID, and it may go to the other address still, which the client's reuse of `L0` has linked to the first (RFC 9000
/// §9.5; mm-path-act (1)): the server follows the newest packet there (§9.3), asks, and reverts when the challenge has had no answer (§9.3.2).
#[test]
fn the_wrong_address_brings_the_new_id() {
    let mut t = open(&C1);
    let id = t.ids[0].clone();
    t.send(1, &L0, vec![Frame::Ping], 100 * MS);
    t.send(1, &id, vec![Frame::Ping], 150 * MS);
    let there = t.at();
    t.wait(3 * THREE);
    assert_eq!((there, t.at()), ((1, Phase::Open), (0, Phase::Open)));
    assert_eq!((t.c.path_dcid(0), t.under(0), t.under(1)), (Some(C1.to_vec()), vec![C1.to_vec()], vec![C1.to_vec()]));
}

/// The client has given an unused ID, and the packet that parts the two is an old one: the server goes on where the newest packet came from (§9.3),
/// under the unused ID, and the validated path has kept its own to go back to (§9.3.2).
#[test]
fn an_unused_id_goes_to_the_path_in_use() {
    let mut t = open(&C1);
    let id = t.ids[0].clone();
    t.send(0, &L0, vec![new_id(1, 0xd1)], 40 * MS);
    let late = t.pn;
    t.pn += 1;
    t.send(1, &L0, vec![Frame::Ping], 100 * MS);
    t.arrive(0, late, &id, vec![Frame::Ping], 150 * MS);
    let on = t.at();
    t.send(1, &L0, vec![Frame::Ping], 160 * MS);
    t.wait(3 * THREE);
    assert_eq!((on, t.at()), ((1, Phase::Open), (0, Phase::Open)));
    assert_eq!((t.under(0), t.under(1)), (vec![C1.to_vec()], vec![C1.to_vec(), vec![0xd1; 8]]));
}

/// Copies from two addresses: three paths have the one ID. Whichever is parted first, the validated one has it at the end.
#[test]
fn three_paths_with_one_id() {
    for parted in 0..3 {
        let mut t = open(&C1);
        let id = t.ids[0].clone();
        t.send(1, &L0, vec![Frame::Ping], 100 * MS);
        t.send(2, &L0, vec![Frame::Ping], 110 * MS);
        t.send(parted, &id, vec![Frame::Ping], 150 * MS);
        t.wait(3 * THREE);
        assert_eq!(t.at(), (0, Phase::Open), "{parted}");
        t.send(0, &id, vec![Frame::Ping], 3 * THREE + MS);
        assert_eq!((t.at(), t.under(0)), ((0, Phase::Open), vec![C1.to_vec()]), "{parted}");
    }
}

/// The client did move, and answered: both paths are validated. The one in use keeps the ID.
#[test]
fn of_two_validated_the_one_in_use_keeps_it() {
    let mut t = open(&C1);
    let id = t.ids[0].clone();
    t.send(1, &L0, vec![Frame::Ping], 100 * MS);
    let x = t.asked(1);
    t.send(1, &L0, vec![Frame::PathResponse(x)], 150 * MS);
    let x = t.asked(1);
    t.send(1, &L0, vec![Frame::PathResponse(x)], 160 * MS);
    assert_eq!((t.c.path_state(0), t.c.path_state(1)), (Some(PathState::Validated), Some(PathState::Validated)));
    t.send(1, &id, vec![Frame::Ping], 200 * MS);
    t.wait(3 * THREE);
    t.send(1, &id, vec![Frame::Ping], 3 * THREE + MS);
    assert_eq!((t.at(), t.under(1)), ((1, Phase::Open), vec![C1.to_vec()]));
}

/// A client whose own ID is empty is sent that on every path: nothing is parted (§9.5), and the server follows the newest packet.
#[test]
fn an_empty_id_is_never_parted() {
    let mut t = open(&[]);
    let id = t.ids[0].clone();
    t.send(1, &L0, vec![Frame::Ping], 100 * MS);
    t.send(1, &id, vec![Frame::Ping], 150 * MS);
    assert_eq!(t.at(), (1, Phase::Open));
    t.wait(3 * THREE);
    assert_eq!(t.at(), (0, Phase::Open));
}
