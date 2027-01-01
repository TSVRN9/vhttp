//! RFC 9000 §9.5: a client that moves with a connection ID of ours that it used before may be answered with the ID that went there, on
//! whichever of its addresses that was (docs/rca/2026-12-28-reuse-asked-of-the-active-path-alone.md).
mod common;

use common::*;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

const D1: [u8; 8] = [0xd1; 8];

struct Client {
    c: Connection,
    pn: u64,
    /// The server's connection IDs, as its NEW_CONNECTION_ID frames give them.
    ids: Vec<Vec<u8>>,
}

impl Client {
    fn drain(&mut self, now: u64) {
        while let Some(d) = self.c.poll_transmit_b(now, Tracked::assume_new()) {
            for p in d.packets.iter() {
                for f in p.frames.iter() {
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
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![hs], None, 10, &rnd(9), true, Tracked::assume_new());
    c.on_peer_params(&ptp(), 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    // our IDs are drawn by the timer that the handshake arms, due at once
    c.on_timeout_b(10, &rnd(2), true, Tracked::assume_new());
    let mut t = Client { c, pn: 0, ids: vec![] };
    t.drain(20);
    t
}

/// The client gives one spare ID. It goes to path 1 and back to path 0, which keeps ours `L0`; then it comes from path 2 with the ID of
/// ours that it used on path 1. No unused ID is left, and the active path's may not go there.
#[test]
fn the_id_of_the_other_path_goes_to_the_new_address() {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![Frame::NewConnectionId { seq: 1, retire_prior_to: 0, cid: D1.to_vec(), reset_token: [1; 16] }], 1_000);
    let other = t.ids[0].clone();
    assert_ne!(other, L0.to_vec());
    t.send(1, other.clone(), vec![Frame::Ping], 2_000);
    assert_eq!(t.c.path_dcid(1), Some(D1.to_vec()));
    t.send(0, L0.to_vec(), vec![Frame::Ping], 3_000);
    assert_eq!(t.c.active_path(), 0);
    assert_eq!(t.c.path_dcid(0), Some(C1.to_vec()));
    t.send(2, other, vec![Frame::Ping], 4_000);
    assert_eq!(t.c.phase(), Phase::Open);
    assert_eq!(t.c.path_dcid(2), Some(D1.to_vec()));
    assert_eq!(t.c.active_path(), 2);
}

/// An ID of ours that the client used on no address that has one of its IDs joins nothing: the new address gets none.
#[test]
fn an_id_of_ours_used_nowhere_else_shares_nothing() {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![Frame::NewConnectionId { seq: 1, retire_prior_to: 0, cid: D1.to_vec(), reset_token: [1; 16] }], 1_000);
    let (one, two) = (t.ids[0].clone(), t.ids[1].clone());
    t.send(1, one, vec![Frame::Ping], 2_000);
    t.send(0, L0.to_vec(), vec![Frame::Ping], 3_000);
    t.send(2, two, vec![Frame::Ping], 4_000);
    assert_eq!(t.c.path_dcid(2), None);
    assert_eq!(t.c.active_path(), 0);
}

/// Path 1 heard our ID `one` and another since. The client comes from path 2 with `one` again, and no ID of its is unused: path 1's goes
/// there, though path 1's last ID of ours differs (mm-path-act (1)).
#[test]
fn an_id_of_ours_heard_before_the_last_one_still_joins() {
    let mut t = open();
    t.send(0, L0.to_vec(), vec![Frame::NewConnectionId { seq: 1, retire_prior_to: 0, cid: D1.to_vec(), reset_token: [1; 16] }], 1_000);
    let (one, two) = (t.ids[0].clone(), t.ids[1].clone());
    t.send(1, one.clone(), vec![Frame::Ping], 2_000);
    t.send(1, two, vec![Frame::Ping], 3_000);
    t.send(0, L0.to_vec(), vec![Frame::Ping], 4_000);
    assert_eq!(t.c.active_path(), 0);
    t.send(2, one, vec![Frame::Ping], 5_000);
    assert_eq!(t.c.path_dcid(2), Some(D1.to_vec()));
    assert_eq!(t.c.active_path(), 2);
}
