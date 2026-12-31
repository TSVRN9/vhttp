//! RFC 9000 §9.5: the client's one ID goes on, from path to path, to one that the new address shares no ID of ours with, and
//! each path that does is parted from it (`Connection::part_paths`). The server sends nothing to the new address. The
//! statement's `master::progress::set_aside` has to keep the ID, which counts for that address (`counts_for`: it went to
//! one joined to it directly), for an address with none, and each address it went to may still be sent to with it (`cid_for`
//! over `same_id`): so `path_ok` refuses the server's `Act::Path` here (docs/areas/cl-pathact.md).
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
            self.c.on_timeout_b(t, &rnd(3), Tracked::assume_new());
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
    tp.active_connection_id_limit = 8;
    c.on_peer_params(&tp, 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    let mut t = Client { c, pn: 0, ids: vec![], out: vec![] };
    t.drain(20);
    t.send(0, &L0, vec![Frame::Ping], 30);
    t
}

fn new_id(seq: u64, b: u8) -> Frame {
    Frame::NewConnectionId { seq, retire_prior_to: 0, cid: vec![b; 8], reset_token: [b; 16] }
}

/// Validates `path`: its PATH_CHALLENGE is answered, and the one of 1200 bytes after it (RFC 9000 §8.2).
fn validate(t: &mut Client, path: PathId, dcid: &[u8], now: u64) {
    for k in 0..2 {
        let x = t.asked(path);
        t.send(path, dcid, vec![Frame::PathResponse(x)], now + k * MS);
    }
    assert_eq!(t.c.path_state(path), Some(PathState::Validated));
}

#[test]
fn the_id_went_on_past_the_new_address() {
    let mut t = open(&C1);
    assert!(t.ids.len() >= 2, "{}", t.ids.len());
    let (s1, s2) = (t.ids[0].clone(), t.ids[1].clone());
    // B comes under `L0` as A does, and shares the client's one ID.
    t.send(1, &L0, vec![Frame::Ping], 100 * MS);
    validate(&mut t, 1, &L0, 150 * MS);
    // B takes `s1`: A and B part, the one in use keeps the ID.
    t.send(1, &s1, vec![Frame::Ping], 200 * MS);
    assert_eq!((t.c.path_dcid(0), t.c.path_dcid(1)), (None, Some(C1.to_vec())));
    // C comes under `s1` as B does, and shares it; then it takes `s2`, and B and C part.
    t.send(2, &s1, vec![Frame::Ping], 300 * MS);
    validate(&mut t, 2, &s1, 350 * MS);
    t.send(2, &s2, vec![Frame::Ping], 400 * MS);
    assert_eq!((t.c.path_dcid(1), t.c.path_dcid(2)), (None, Some(C1.to_vec())));
    // D comes under `L0`, as A did: neither A nor B has the ID any more, and C shares nothing with D.
    let n = t.out.len();
    t.send(3, &L0, vec![Frame::Ping], 500 * MS);
    assert_eq!((t.c.path_dcid(3), t.at()), (None, (2, Phase::Open)));
    assert!(t.out[n..].iter().all(|o| o.0 != 3), "{:?}", t.out[n..].iter().map(|o| o.0).collect::<Vec<_>>());
    // Each of A, B and C was sent to under the ID.
    assert!((0..3).all(|p| t.under(p) == vec![C1.to_vec()]));
}
