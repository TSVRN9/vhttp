//! RFC 9000 §5.1.2, §9.5: an ID of the client's that no path was ever given stays there for a new path, also when the one the
//! server counts as current was retired (docs/rca/2026-12-31-the-current-id-that-no-path-took.md).
mod common;

use common::*;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

struct Client {
    c: Connection,
    pn: u64,
    /// The server's connection IDs, as its NEW_CONNECTION_ID frames give them.
    ids: Vec<Vec<u8>>,
    /// The path and Destination Connection ID of each 1-RTT packet sent.
    went: Vec<(PathId, Vec<u8>)>,
    /// The last PATH_CHALLENGE data sent on each path.
    asked: Vec<(PathId, [u8; 8])>,
}

impl Client {
    fn drain(&mut self, now: u64) {
        while let Some(d) = self.c.poll_transmit_b(now, Tracked::assume_new()) {
            for p in d.packets.iter() {
                if p.kind == PacketKind::OneRtt {
                    self.went.push((d.path, p.dcid.to_vec()));
                }
                for f in p.frames.iter() {
                    if let Frame::PathChallenge(x) = f {
                        self.asked.push((d.path, *x));
                    }
                    if let Frame::NewConnectionId { cid, .. } = f {
                        self.ids.push(cid.to_vec());
                    }
                }
            }
        }
    }

    fn send(&mut self, path: PathId, dcid: Vec<u8>, frames: Vec<Frame>, now: u64) {
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid, scid: vec![], token: vec![], pn: self.pn, frames };
        self.pn += 1;
        self.c.on_datagram_b(path, 1200, vec![p], None, now, &rnd(10 + self.pn as u8), true, Tracked::assume_new());
        self.drain(now);
    }
}

fn open() -> Client {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut tp = ltp();
    tp.active_connection_id_limit = 4;
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &tp, Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![hs], None, 10, &rnd(9), true, Tracked::assume_new());
    c.on_peer_params(&ptp(), 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    // our IDs are drawn by the timer that the handshake arms, due at once
    c.on_timeout_b(10, &rnd(2), true, Tracked::assume_new());
    let mut t = Client { c, pn: 0, ids: vec![], went: vec![], asked: vec![] };
    t.drain(20);
    t
}

fn give(seq: u64, retire_prior_to: u64) -> Frame {
    Frame::NewConnectionId { seq, retire_prior_to, cid: vec![0xd0 + seq as u8; 8], reset_token: [seq as u8; 16] }
}

/// The client's frame with number 1 comes after the one with number 2, which a second, validated path took. Then number 0 is
/// retired: 1 becomes the current one, the first path takes 3, and 1 is what a third path gets.
#[test]
fn an_id_no_path_took_is_there_for_a_new_path() {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![give(2, 0)], 30);
    let ours = t.ids.clone();
    assert!(ours.len() >= 2);
    t.send(1, ours[0].clone(), vec![Frame::Ping], 40);
    assert_eq!(t.c.active_path(), 1);
    // validated, so that no path is given an ID to go back to before the others
    let x = t.asked.iter().rev().find(|(p, _)| *p == 1).expect("a challenge").1;
    t.send(1, ours[0].clone(), vec![Frame::PathResponse(x)], 45);
    t.send(1, ours[0].clone(), vec![give(1, 0)], 50);
    t.send(1, ours[0].clone(), vec![give(3, 1)], 60);
    let before = t.went.len();
    t.send(2, ours[1].clone(), vec![Frame::Ping], 70);
    let to_new: Vec<&Vec<u8>> = t.went[before..].iter().filter(|(p, _)| *p == 2).map(|(_, c)| c).collect();
    assert_eq!(to_new.first().map(|c| c.as_slice()), Some(&[0xd1; 8][..]), "went: {:?}", &t.went[before..]);
}
