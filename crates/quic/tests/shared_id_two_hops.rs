//! RFC 9000 §9.5: an ID of the client's goes to a second address only where packets from there came under the same ID of ours.
//! Two addresses joined only through a third, which the server never had an ID for, are not joined by it. The statement's
//! `master::progress::same_id` does join them (docs/areas/cl-pathact.md, item (D)).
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
    tp.active_connection_id_limit = 8;
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &tp, Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![hs], None, 10, &rnd(9), true, Tracked::assume_new());
    let mut pp = ptp();
    pp.active_connection_id_limit = 8;
    c.on_peer_params(&pp, 10);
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

#[test]
fn chain_through_a_path_without_an_id() {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![give(1, 0)], 30);
    let ours = t.ids.clone();
    assert!(ours.len() >= 3, "{}", ours.len());
    // x1 = path 0 (client ID 0), x2 = path 1 (client ID 1)
    t.send(1, ours[0].clone(), vec![Frame::Ping], 40);
    let x = t.asked.iter().rev().find(|(p, _)| *p == 1).expect("a challenge").1;
    t.send(1, ours[0].clone(), vec![Frame::PathResponse(x)], 45);
    // z = path 2: two of our IDs that nobody used: no ID of the client's left for it
    t.send(2, ours[1].clone(), vec![Frame::Ping], 50);
    t.send(2, ours[2].clone(), vec![Frame::Ping], 51);
    // x1 and x2 each use the first of the two: joined to z
    t.send(0, ours[1].clone(), vec![Frame::Ping], 60);
    t.send(1, ours[1].clone(), vec![Frame::Ping], 61);
    // y = path 3 uses the second: joined to z alone
    let before = t.went.len();
    t.send(3, ours[2].clone(), vec![Frame::Ping], 70);
    assert!(t.went.iter().all(|(p, _)| *p < 2), "an ID went to a third address: {:?}", &t.went[before..]);
}
