//! A close held back by §8.1 on a path the server moved to, with no PATH_CHALLENGE ever sent (docs/areas/cl-gonemoved.md, "A close
//! held back on a later path"). The path moved from has a full congestion window, so its challenge waits; the new path was probed in a
//! small datagram, so its own challenge waits for 1200 bytes of budget (docs/rca/2026-12-28-late-path-response.md). A long ACK then
//! leaves less than a close. This is lawful; it is here because a proof that assumed "moved and never challenged has room" would be wrong.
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
    lens: Vec<usize>,
}

impl Client {
    fn drain(&mut self, now: u64) {
        while let Some(d) = self.c.poll_transmit_b(now, Tracked::assume_new()) {
            self.lens.push(datagram_len(&d));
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
        self.send_len(path, dcid, frames, now, 1200);
    }

    /// In a datagram of `len` bytes.
    fn send_len(&mut self, path: PathId, dcid: &[u8], frames: Vec<Frame>, now: u64, len: usize) {
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid: dcid.to_vec(), scid: vec![], token: vec![], pn: self.pn, frames };
        self.pn += 1;
        self.c.on_datagram_b(path, len, vec![p], None, now, &rnd(10u8.wrapping_add((self.pn % 29) as u8 * 8)), true, Tracked::assume_new());
        assert_eq!(self.c.phase(), Phase::Open);
        self.drain(now);
    }
}

fn open() -> Client {
    open_holding(2)
}

/// `open`, the server taking `ids` connection IDs of the client's.
fn open_holding(ids: u64) -> Client {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut tp = ltp();
    tp.active_connection_id_limit = ids;
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &tp, Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    let hs = PlainPacket { kind: PacketKind::Handshake, dcid: L0.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0, frames: vec![Frame::Ping] };
    c.on_datagram_b(0, 1200, vec![hs], None, 10, &rnd(9), true, Tracked::assume_new());
    let mut pt = ptp();
    pt.initial_max_data = 1_000_000;
    pt.initial_max_stream_data_bidi_local = 1_000_000;
    c.on_peer_params(&pt, 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    // our IDs are drawn by the timer that the handshake arms, due at once
    c.on_timeout_b(10, &rnd(2), true, Tracked::assume_new());
    let mut t = Client { c, pn: 0, ids: vec![], out: vec![], lens: vec![] };
    t.drain(20);
    let id = Frame::NewConnectionId { seq: 1, retire_prior_to: 0, cid: vec![0xd1; 8], reset_token: [1; 16] };
    t.send(0, &L0, vec![id], 30);
    t
}


#[test]
fn a_close_is_held_on_a_path_never_challenged() {
    let mut t = open();
    let id = t.ids[0].clone();
    t.send(0, &L0, vec![Frame::Stream { stream_id: 0, offset: 0, data: vec![1; 8], fin: true }], 40 * MS);
    t.c.stream_write_b(0, &vec![7; 60_000], true, Tracked::assume_new()).unwrap();
    t.drain(50 * MS);
    // gaps in the packet numbers make the ACK long
    for _ in 0..22 {
        t.pn += 100_000;
        t.send(0, &L0, vec![Frame::Ping], 55 * MS);
    }
    // a probe in a small datagram, answered alone
    t.send_len(1, &id, vec![Frame::PathChallenge([9; 8])], 60 * MS, 40);
    // the client moves
    t.send_len(1, &id, vec![Frame::Ping], 70 * MS, 29);
    assert_eq!(t.c.active_path(), 1);
    let before = t.out.len();
    t.c.close(0x100, true, b"", 80 * MS, Tracked::assume_new());
    t.drain(80 * MS);
    assert_eq!(t.c.phase(), Phase::Closing);
    assert_eq!(t.out.len(), before, "the close found room");
    assert!(!t.out.iter().any(|o| o.3.iter().any(|f| matches!(f, Frame::PathChallenge(_)))), "a challenge went");
    assert_eq!(t.c.path_state(1), Some(PathState::Validating));
}
