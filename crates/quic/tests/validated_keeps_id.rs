//! RFC 9000 §9.3.2: a packet an attacker copies from another address moves the server to a path it cannot validate, and the
//! client's own path, validated, must be there to go back to. So the client's connection ID that both share stays with the
//! validated path when the client's next one of ours parts them (docs/rca/2026-12-28-validated-path-robbed.md).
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

/// What went out: when, on which path, the packet's number and its frames.
type Out = (u64, PathId, u64, Vec<Frame>);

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
                self.out.push((now, d.path, p.pn, p.frames));
            }
        }
    }

    fn send(&mut self, path: PathId, dcid: &[u8], frames: Vec<Frame>, now: u64) {
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid: dcid.to_vec(), scid: vec![], token: vec![], pn: self.pn, frames };
        self.pn += 1;
        self.c.on_datagram_b(path, 1200, vec![p], None, now, &rnd(10 + 8 * self.pn as u8), true, Tracked::assume_new());
        self.drain(now);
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
}

fn open() -> Client {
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
    let mut t = Client { c, pn: 0, ids: vec![], out: vec![] };
    t.drain(20);
    t
}

/// Three probe timeouts of a path with no round trip known: 3 x (333 + 4 x 166.5 + 25) ms.
const THREE: u64 = 3 * (333_000 + 4 * 166_500 + 25_000);

fn spare(seq: u64, retire_prior_to: u64, x: u8) -> Frame {
    Frame::NewConnectionId { seq, retire_prior_to, cid: vec![x; 8], reset_token: [x; 16] }
}

/// The server is on path 1, where a copied packet came from; the client goes on at path 0 under another ID of ours. Its only
/// own ID is C1. The server lost it for path 0, stayed on path 1, and closed when nobody answered there.
#[test]
fn the_validated_path_keeps_the_id() {
    let mut t = open();
    t.send(1, &L0, vec![Frame::Ping], 100 * MS);
    assert_eq!((t.c.active_path(), t.c.path_dcid(0), t.c.path_dcid(1)), (1, Some(C1.to_vec()), Some(C1.to_vec())));
    assert_ne!(t.c.path_state(1), Some(PathState::Validated));
    let id = t.ids[0].clone();
    t.send(0, &id, vec![Frame::Ping], 200 * MS);
    let after = (t.c.path_dcid(0), t.c.path_dcid(1));
    // The client is silent while the challenge to path 1 runs out.
    t.wait(100 * MS + 2 * THREE);
    assert_eq!(t.c.phase(), Phase::Open, "closed with path 0 validated: the IDs were {after:?}");
    assert_eq!(after, (Some(C1.to_vec()), None));
    assert_eq!((t.c.active_path(), t.c.path_state(0)), (0, Some(PathState::Validated)));
}

/// The same with the client's rotated packet copied too, and the copy first: the packet that parts the two came from path 1. Path 0 keeps
/// the ID; path 1 may send with it still, which the client's reuse of `L0` has linked to path 0 (§9.5; mm-path-act (1)).
#[test]
fn a_copy_that_comes_first_takes_nothing() {
    let mut t = open();
    t.send(1, &L0, vec![Frame::Ping], 100 * MS);
    let id = t.ids[0].clone();
    t.send(1, &id, vec![Frame::Ping], 200 * MS);
    let after = (t.c.path_dcid(0), t.c.path_dcid(1));
    t.wait(100 * MS + 2 * THREE);
    assert_eq!(t.c.phase(), Phase::Open, "closed with path 0 validated: the IDs were {after:?}");
    assert_eq!((after, t.c.active_path()), ((Some(C1.to_vec()), Some(C1.to_vec())), 0));
}

/// With an unused ID the path that loses, being the one in use, takes it (§9.5), and the server goes on there (§9.3).
#[test]
fn the_other_path_takes_an_unused_id() {
    let mut t = open();
    t.send(0, &L0, vec![spare(1, 0, 0xd1)], 30 * MS);
    t.send(1, &L0, vec![Frame::Ping], 100 * MS);
    let id = t.ids[0].clone();
    t.send(1, &id, vec![Frame::Ping], 200 * MS);
    assert_eq!((t.c.active_path(), t.c.path_dcid(0), t.c.path_dcid(1)), (1, Some(C1.to_vec()), Some(vec![0xd1; 8])));
    t.wait(100 * MS + 2 * THREE);
    assert_eq!((t.c.phase(), t.c.active_path()), (Phase::Open, 0));
}

/// The client retires both IDs in use and gives one: the validated path takes it, not the path in use, which nobody answers on.
#[test]
fn the_validated_path_takes_the_only_new_id() {
    let mut t = open();
    t.send(0, &L0, vec![spare(1, 0, 0xd1)], 30 * MS);
    let id = t.ids[0].clone();
    t.send(1, &id, vec![Frame::Ping], 100 * MS);
    assert_eq!((t.c.active_path(), t.c.path_dcid(0), t.c.path_dcid(1)), (1, Some(C1.to_vec()), Some(vec![0xd1; 8])));
    t.send(1, &id, vec![spare(2, 2, 0xd2)], 200 * MS);
    let after = (t.c.path_dcid(0), t.c.path_dcid(1));
    t.wait(100 * MS + 2 * THREE);
    assert_eq!(t.c.phase(), Phase::Open, "closed with path 0 validated: the IDs were {after:?}");
    assert_eq!((after, t.c.active_path()), ((Some(vec![0xd2; 8]), None), 0));
}

/// The last validated path has no ID and none is unused: the server goes back to the one validated before it, which has one.
#[test]
fn an_older_validated_path_with_an_id_is_gone_back_to() {
    let mut t = open();
    t.send(1, &L0, vec![Frame::Ping], 100 * MS);
    let data = t.out.iter().filter(|o| o.1 == 1).flat_map(|o| o.3.iter()).find_map(|f| match f {
        Frame::PathChallenge(d) => Some(*d),
        _ => None,
    });
    let id = t.ids[0].clone();
    t.send(0, &id, vec![Frame::Ping], 200 * MS);
    t.send(0, &id, vec![Frame::PathResponse(data.expect("path 1 is challenged"))], 210 * MS);
    assert_eq!((t.c.path_state(1), t.c.path_dcid(1)), (Some(PathState::Validated), None));
    t.send(2, &id, vec![Frame::Ping], 300 * MS);
    assert_eq!((t.c.active_path(), t.c.path_dcid(0), t.c.path_dcid(2)), (2, Some(C1.to_vec()), Some(C1.to_vec())));
    t.wait(300 * MS + 2 * THREE);
    assert_eq!((t.c.phase(), t.c.active_path()), (Phase::Open, 0));
}

/// The last validated path has lost its ID, and the server is on an address that has proved nothing. An unused ID comes: the validated path
/// takes it, not the next address heard, and the server goes back there.
#[test]
fn the_validated_path_takes_a_spare_before_a_new_address() {
    let mut t = open();
    t.send(1, &L0, vec![Frame::Ping], 100 * MS);
    let data = t.out.iter().filter(|o| o.1 == 1).flat_map(|o| o.3.iter()).find_map(|f| match f {
        Frame::PathChallenge(d) => Some(*d),
        _ => None,
    });
    let (id, id2) = (t.ids[0].clone(), t.ids[1].clone());
    t.send(0, &id, vec![Frame::Ping], 200 * MS);
    t.send(0, &id, vec![Frame::PathResponse(data.expect("path 1 is challenged"))], 210 * MS);
    t.send(2, &id, vec![Frame::Ping], 300 * MS);
    assert_eq!((t.c.active_path(), t.c.path_state(1), t.c.path_dcid(1)), (2, Some(PathState::Validated), None));
    t.send(2, &id, vec![spare(1, 0, 0xd1)], 310 * MS);
    t.send(3, &id2, vec![Frame::Ping], 320 * MS);
    assert_eq!((t.c.path_dcid(1), t.c.path_dcid(3)), (Some(vec![0xd1; 8]), None));
}
