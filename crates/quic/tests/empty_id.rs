//! RFC 9000 §5.1.1: "A zero-length Destination Connection ID field is used in all packets sent toward such an endpoint over any
//! network path." A client that chose the zero-length connection ID changes its address and our connection ID together: the
//! server follows, and challenges the new address (§9, §9.3). It used to stay at the old one for ever.
mod common;

use common::*;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::path::PathState;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

struct Client {
    c: Connection,
    scid: Vec<u8>,
    pn: u64,
    /// The server's connection IDs, as its NEW_CONNECTION_ID frames give them.
    ids: Vec<Vec<u8>>,
    /// Each datagram's path, its packets' connection IDs, and the challenge in it.
    out: Vec<(PathId, Vec<Vec<u8>>, Option<[u8; 8]>)>,
}

impl Client {
    fn drain(&mut self, now: u64) {
        self.out.clear();
        while let Some(d) = self.c.poll_transmit_b(now, Tracked::assume_new()) {
            let mut x = None;
            for f in d.packets.iter().flat_map(|p| p.frames.iter()) {
                match f {
                    Frame::NewConnectionId { cid, .. } => self.ids.push(cid.to_vec()),
                    Frame::PathChallenge(y) => x = Some(*y),
                    _ => {},
                }
            }
            self.out.push((d.path, d.packets.iter().map(|p| p.dcid.to_vec()).collect(), x));
        }
    }

    fn send(&mut self, path: PathId, dcid: Vec<u8>, frames: Vec<Frame>, now: u64) {
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid, scid: vec![], token: vec![], pn: self.pn, frames };
        self.pn += 1;
        self.c.on_datagram_b(path, 1200, vec![p], None, now, &rnd(10 + self.pn as u8), true, Tracked::assume_new());
        self.drain(now);
    }

    fn challenge(&self, path: PathId) -> Option<[u8; 8]> {
        self.out.iter().filter(|o| o.0 == path).find_map(|o| o.2)
    }
}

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
    let mut t = Client { c, scid: scid.to_vec(), pn: 0, ids: vec![], out: vec![] };
    t.drain(20);
    t
}

#[test]
fn a_client_with_the_empty_id_is_followed() {
    let mut t = open(&[]);
    t.send(0, L0.to_vec(), vec![Frame::Ping], 1_000);
    let other = t.ids[0].clone();
    assert_ne!(other, L0.to_vec());
    t.send(1, other.clone(), vec![Frame::Ping], 2_000);
    assert_eq!(t.c.path_dcid(1), Some(vec![]));
    assert_eq!(t.c.active_path(), 1, "§9.3: what follows goes to the new address");
    let x = t.challenge(1).expect("§9: the new address is validated");
    assert!(t.challenge(0).is_some(), "§9.3.3: and so is the old one");
    assert!(t.out.iter().all(|o| o.1.iter().all(|d| *d == t.scid)), "every packet goes under the empty ID");
    t.send(1, other.clone(), vec![Frame::PathResponse(x)], 3_000);
    assert_eq!(t.c.path_state(1), Some(PathState::Validated));
    // Back again, and on to a third address, each time under another of our IDs or the same.
    t.send(0, L0.to_vec(), vec![Frame::Ping], 4_000);
    assert_eq!(t.c.active_path(), 0);
    t.send(2, other, vec![Frame::Ping], 5_000);
    assert_eq!(t.c.active_path(), 2);
    assert_eq!(t.c.path_dcid(2), Some(vec![]));
    assert_eq!(t.c.phase(), Phase::Open);
}

/// §9.5 is kept for every other ID: the client moved with another of our IDs and gave us no spare one, so nothing goes to the new address.
#[test]
fn a_client_with_a_longer_id_is_not_sent_to_under_it_twice() {
    let mut t = open(&C1);
    t.send(0, L0.to_vec(), vec![Frame::Ping], 1_000);
    let other = t.ids[0].clone();
    t.send(1, other, vec![Frame::Ping], 2_000);
    assert_eq!(t.c.path_dcid(1), None);
    assert_eq!(t.c.active_path(), 0);
    assert!(t.out.iter().all(|o| o.0 == 0));
}
