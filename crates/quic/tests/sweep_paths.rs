//! What someone who copies, delays, re-addresses or drops the client's packets does to its paths (RFC 9000 §9). A test that asserts what the
//! server should do and does not yet is ignored, with its open row of docs/carryovers.tsv.
#![allow(dead_code)]
mod common;

use common::*;
use quic::ack::AckFrame;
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
        let pn = self.hold();
        self.deliver(path, dcid, pn, 1200, frames, now);
        assert_eq!(self.c.phase(), Phase::Open);
    }

    /// The client sent a packet that the network holds: its number.
    fn hold(&mut self) -> u64 {
        self.pn += 1;
        self.pn - 1
    }

    /// Packet `pn` arrives from the address of `path`, in a datagram of `len` bytes.
    fn deliver(&mut self, path: PathId, dcid: &[u8], pn: u64, len: usize, frames: Vec<Frame>, now: u64) {
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid: dcid.to_vec(), scid: vec![], token: vec![], pn, frames };
        self.c.on_datagram_b(path, len, vec![p], None, now, &rnd((10 + 8 * (now / 1000 + pn)) as u8), true, Tracked::assume_new());
        self.drain(now);
    }

    /// The client answers the last challenge sent to `path`, from there.
    fn answer(&mut self, path: PathId, dcid: &[u8], now: u64) {
        let (_, _, x) = self.asked(path);
        self.send(path, dcid, vec![Frame::PathResponse(x)], now);
    }

    /// The client has every packet that went out.
    fn all_acked(&self) -> Frame {
        let last = self.out.iter().map(|o| o.2).max().unwrap();
        Frame::Ack(AckFrame { largest: last, delay: 0, first_range: last, ranges: vec![].into(), ecn: None })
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

    /// The last challenge that went to `path`, when, and in which packet.
    fn asked(&self, path: PathId) -> (u64, u64, [u8; 8]) {
        self.out.iter().rev().find_map(|(t, q, pn, fs)| {
            fs.iter().find_map(|f| match f {
                Frame::PathChallenge(x) if *q == path => Some((*t, *pn, *x)),
                _ => None,
            })
        }).expect("a challenge")
    }

    /// Where the packets that are no probe of a path went between two times (RFC 9000 §9.1).
    fn went(&self, from: u64, to: u64) -> Vec<PathId> {
        let probing = |f: &Frame| matches!(f, Frame::PathChallenge(_) | Frame::PathResponse(_) | Frame::NewConnectionId { .. } | Frame::Padding);
        self.out.iter().filter(|(t, _, _, fs)| from < *t && *t < to && !fs.iter().all(probing)).map(|o| o.1).collect()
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
    let id = Frame::NewConnectionId { seq: 1, retire_prior_to: 0, cid: vec![0xd1; 8], reset_token: [1; 16] };
    t.send(0, &L0, vec![id], 30);
    t
}


/// Three probe timeouts of a path with no round trip known.
const THREE: u64 = 3 * (333_000 + 4 * 166_500 + 25_000);

fn ncid(seq: u64, retire_prior_to: u64) -> Frame {
    Frame::NewConnectionId { seq, retire_prior_to, cid: vec![0xd0 + seq as u8; 8], reset_token: [seq as u8; 16] }
}

/// F1. One old packet, held and sent on from another address, takes the only spare ID, for good.
fn spare(attack: bool) -> Client {
    let mut t = open();
    let (id1, id2) = (t.ids[0].clone(), t.ids[1].clone());
    let old = t.hold();
    t.send(0, &id1, vec![Frame::Ping], 100 * MS); // the client changes ID where it is
    if attack {
        t.deliver(1, &L0, old, 1200, vec![Frame::Ping], 110 * MS);
        assert_eq!(t.c.active_path(), 0);
    }
    t.wait(20_000 * MS);
    t.send(2, &id2, vec![Frame::Ping], 20_000 * MS); // much later, the client moves
    t
}
#[test]
fn f1_control() {
    let t = spare(false);
    assert_eq!(t.c.active_path(), 2);
}
#[test]
#[ignore = "row cl-pathfix-spare"]
fn f1_old_packet_takes_the_spare() {
    let mut t = spare(true);
    let id2 = t.ids[1].clone();
    for i in 1..5 {
        t.send(2, &id2, vec![Frame::Ping], (20_000 + 1000 * i) * MS);
    }
    assert_eq!((t.c.active_path(), t.out.iter().filter(|o| o.1 == 2).count() > 0), (2, true), "the client at path 2 gets nothing");
}

/// F1b. The same with the newest packet raced from another address, whose validation then fails: the ID is not given back.
#[test]
#[ignore = "row cl-pathfix-spare"]
fn f1b_failed_path_keeps_its_id() {
    let mut t = open();
    let (id1, id2) = (t.ids[0].clone(), t.ids[1].clone());
    t.send(1, &id1, vec![Frame::Ping], 100 * MS); // a copy, first
    t.send(0, &id1, vec![Frame::Ping], 110 * MS);
    t.wait(20_000 * MS);
    assert_eq!((t.c.active_path(), t.c.path_state(1)), (0, Some(PathState::Unvalidated)));
    t.send(2, &id2, vec![Frame::Ping], 20_000 * MS);
    assert_eq!(t.c.active_path(), 2);
}

/// F1c. No attacker: the client moves twice, with a new ID each time.
#[test]
#[ignore = "row cl-pathfix-second-move"]
fn f1c_second_move() {
    let mut t = open();
    let (id1, id2) = (t.ids[0].clone(), t.ids[1].clone());
    t.send(1, &id1, vec![Frame::Ping], 100 * MS);
    t.answer(1, &id1, 150 * MS);
    assert_eq!(t.c.active_path(), 1);
    t.wait(10_000 * MS);
    t.send(2, &id2, vec![Frame::Ping], 10_000 * MS);
    assert_eq!(t.c.active_path(), 2);
}

/// F2. An old packet sets back which ID the client used last on its path; its next NAT rebinding is not followed.
fn set_back(attack: bool) -> Client {
    let mut t = open();
    let id1 = t.ids[0].clone();
    let old = t.hold();
    t.send(1, &id1, vec![Frame::Ping], 100 * MS);
    t.answer(1, &id1, 150 * MS);
    if attack {
        t.deliver(1, &L0, old, 1200, vec![Frame::Ping], 200 * MS); // the old packet, from the client's address of now
    }
    t.send(2, &id1, vec![Frame::Ping], 5_000 * MS); // the NAT gives it another port
    t
}
#[test]
fn f2_control() {
    assert_eq!(set_back(false).c.active_path(), 2);
}
#[test]
#[ignore = "row cl-pathfix-old-used"]
fn f2_old_packet_sets_the_used_id_back() {
    assert_eq!(set_back(true).c.active_path(), 2);
}

/// F3. The client replaces both its IDs by one while the server is on an attacker's address.
fn replaced(at: PathId) -> Client {
    let mut t = open();
    let id1 = t.ids[0].clone();
    t.send(at, &id1, vec![Frame::Ping], 100 * MS);
    assert_eq!(t.c.active_path(), at);
    t.send(at, &id1, vec![ncid(2, 2)], 110 * MS);
    t.wait(3 * THREE);
    t
}
#[test]
fn f3_control() {
    let t = replaced(0);
    assert_eq!((t.c.phase(), t.c.active_path()), (Phase::Open, 0));
}
#[test]
fn f3_retired_ids_go_to_the_unvalidated_path() {
    let t = replaced(1);
    assert_eq!((t.c.phase(), t.c.active_path()), (Phase::Open, 0));
}

/// F4. The client went 0, 1, 0. A copy from path 2: its validation fails, and the server goes to 1, where the client is not.
fn back(attack: bool, wait: u64) -> Client {
    let mut t = open();
    let id1 = t.ids[0].clone();
    t.send(1, &id1, vec![Frame::Ping], 100 * MS);
    t.answer(1, &id1, 150 * MS);
    t.send(0, &L0, vec![Frame::Ping], wait * MS);
    assert_eq!(t.c.active_path(), 0);
    if attack {
        let n = t.out.len();
        t.send(2, &L0, vec![Frame::Ping], (wait + 100) * MS);
        let asked0 = t.out[n..].iter().any(|o| o.1 == 0 && o.3.iter().any(|f| matches!(f, Frame::PathChallenge(_))));
        println!("path 0 challenged when it was left: {asked0}");
        if asked0 {
            t.answer(0, &L0, (wait + 150) * MS);
        }
    }
    t.wait(25_000 * MS);
    t
}
#[test]
fn f4_control() {
    assert_eq!(back(false, 1_000).c.active_path(), 0);
}
#[test]
fn f4_control_challenged_anew() {
    let t = back(true, 4_000);
    assert_eq!((t.c.active_path(), t.c.phase()), (0, Phase::Open));
}
#[test]
fn f4_falls_back_to_where_the_client_is_not() {
    let t = back(true, 1_000);
    let late = t.went(10_000 * MS, 25_000 * MS);
    assert_eq!((t.c.active_path(), t.c.phase()), (0, Phase::Open), "{late:?}");
}

/// F4, the path left validated after the one the client is on: the client goes 0, 1, answers at 0, and speaks at 1 once more. A copy from path 2.
#[test]
fn f4_the_path_left_answers_late() {
    let mut t = open();
    let id1 = t.ids[0].clone();
    t.send(1, &id1, vec![Frame::Ping], 100 * MS);
    t.answer(1, &id1, 150 * MS);
    t.answer(0, &L0, 200 * MS);
    t.send(1, &id1, vec![Frame::Ping], 250 * MS);
    t.send(2, &id1, vec![Frame::Ping], 300 * MS);
    assert_eq!(t.c.active_path(), 2);
    t.wait(25_000 * MS);
    assert_eq!((t.c.active_path(), t.c.phase()), (1, Phase::Open));
}

/// The order that F4 needs, used against the client: it is at 0, and packets come from 1, which it left. An old one changes nothing.
#[test]
fn f4_old_packet_from_the_path_left() {
    let mut t = open();
    let id1 = t.ids[0].clone();
    t.send(1, &id1, vec![Frame::Ping], 100 * MS);
    t.answer(1, &id1, 150 * MS);
    let old = t.hold();
    t.send(0, &L0, vec![Frame::Ping], 1_000 * MS);
    t.deliver(1, &id1, old, 1200, vec![Frame::Ping], 1_050 * MS);
    assert_eq!(t.c.active_path(), 0);
    t.send(2, &L0, vec![Frame::Ping], 1_100 * MS);
    t.wait(25_000 * MS);
    assert_eq!((t.c.active_path(), t.c.phase()), (0, Phase::Open));
}

/// The newest one, raced, from 1, then another from 2: the client's answer at 0, the path left, has the server go back there.
#[test]
fn f4_raced_from_the_path_left() {
    let mut t = open();
    let id1 = t.ids[0].clone();
    t.send(1, &id1, vec![Frame::Ping], 100 * MS);
    t.answer(1, &id1, 150 * MS);
    t.send(0, &L0, vec![Frame::Ping], 4_000 * MS);
    t.send(1, &L0, vec![Frame::Ping], 4_100 * MS);
    t.send(2, &L0, vec![Frame::Ping], 4_110 * MS);
    t.answer(0, &L0, 4_150 * MS);
    assert_eq!(t.c.active_path(), 2);
    t.wait(25_000 * MS);
    assert_eq!((t.c.active_path(), t.c.phase()), (0, Phase::Open));
}

/// F5. An unvalidated path that is not active keeps the ID, and the validated path the client comes back to loses it.
fn returned(attack: bool) -> Client {
    let mut t = open();
    let (id1, id2) = (t.ids[0].clone(), t.ids[1].clone());
    let old = t.hold();
    t.send(0, &L0, vec![Frame::Ping], 90 * MS);
    if attack {
        t.deliver(1, &L0, old, 1200, vec![Frame::Ping], 95 * MS);
    }
    t.send(2, &id1, vec![Frame::Ping], 100 * MS);
    t.answer(2, &id1, 150 * MS);
    t.send(0, &id2, vec![Frame::Ping], 5_000 * MS);
    t
}
#[test]
fn f5_control() {
    assert_eq!(returned(false).c.active_path(), 0);
}
#[test]
fn f5_split_between_two_inactive_paths() {
    assert_eq!(returned(true).c.active_path(), 0);
}

/// F6. With the spare gone to an attacker's address, a repeated NEW_CONNECTION_ID that retires the ID in use ends the connection.
fn repeat(attack: bool) -> Client {
    let mut t = open();
    let id1 = t.ids[0].clone();
    let old = t.hold();
    t.send(0, &id1, vec![Frame::Ping], 100 * MS);
    if attack {
        t.deliver(1, &L0, old, 1200, vec![Frame::Ping], 110 * MS);
    }
    let pn = t.hold();
    t.deliver(0, &id1, pn, 1200, vec![Frame::NewConnectionId { seq: 1, retire_prior_to: 1, cid: vec![0xd1; 8], reset_token: [1; 16] }], 200 * MS);
    t
}
#[test]
fn f6_control() {
    assert_eq!(repeat(false).c.phase(), Phase::Open);
}
#[test]
#[ignore = "row cl-pathfix-spare"]
fn f6_repeat_with_the_spare_taken() {
    assert_eq!(repeat(true).c.phase(), Phase::Open);
}

/// R1. Fifteen copies from fifteen addresses: they share the ID, and the client's path is kept. Its next address has no room (aud-s6).
#[test]
fn r1_many_addresses() {
    let mut t = open();
    for p in 1..16 {
        t.send(p, &L0, vec![Frame::Ping], (100 + p) * MS);
    }
    t.wait(5 * THREE);
    assert_eq!((t.c.phase(), t.c.active_path()), (Phase::Open, 0));
    t.send(0, &L0, vec![Frame::Ping], 5 * THREE + MS);
    assert_eq!(t.c.active_path(), 0);
    t.send(16, &L0, vec![Frame::Ping], 5 * THREE + 2 * MS);
    println!("R1: after a move to a 17th address: active {} state {:?}", t.c.active_path(), t.c.path_state(16));
}

/// R2. The 1200-byte check of the path the client moved to is lost once.
#[test]
fn r2_mtu_check_lost_once() {
    let mut t = open();
    let id1 = t.ids[0].clone();
    let pn = t.hold();
    t.deliver(1, &id1, pn, 100, vec![Frame::Ping], 100 * MS);
    let (_, _, x) = t.asked(1);
    let pn = t.hold();
    t.deliver(1, &id1, pn, 100, vec![Frame::PathResponse(x)], 150 * MS);
    let (_, _, y) = t.asked(1);
    println!("R2: a second challenge went: {}", x != y);
    let pn = t.hold();
    t.deliver(1, &id1, pn, 1200, vec![Frame::Ping], 160 * MS);
    let (at, _, y) = t.asked(1);
    println!("R2: a second challenge went: {} at {at}", x != y);
    t.wait(3 * THREE);
    println!("R2: probe lost: active {} {:?}", t.c.active_path(), t.c.phase());
    let now = 3 * THREE + MS;
    t.send(1, &id1, vec![Frame::Ping], now);
    println!("R2: the client speaks: active {}", t.c.active_path());
    t.answer(1, &id1, now + 50 * MS);
    println!("R2: it answers the new check: active {}", t.c.active_path());
    t.send(1, &id1, vec![Frame::Ping], now + 100 * MS);
    println!("R2: it speaks again: active {}", t.c.active_path());
    assert_eq!(t.c.active_path(), 1);
}

/// R3. An old packet of the same ID moves nothing.
#[test]
fn r3_old_packet_moves_nothing() {
    let mut t = open();
    let old = t.hold();
    t.send(0, &L0, vec![Frame::Ping], 100 * MS);
    t.deliver(1, &L0, old, 1200, vec![Frame::Ping], 110 * MS);
    t.wait(3 * THREE);
    assert_eq!((t.c.phase(), t.c.active_path()), (Phase::Open, 0));
}

/// F1 and F2 when the client had retired its first ID before the old packet arrives: the gate drops that.
#[test]
fn r4_old_packet_after_the_retirement() {
    let mut t = open();
    let (id1, id2) = (t.ids[0].clone(), t.ids[1].clone());
    let old = t.hold();
    t.send(0, &id1, vec![Frame::RetireConnectionId(0)], 100 * MS);
    t.deliver(1, &L0, old, 1200, vec![Frame::Ping], 110 * MS);
    println!("R4: path 1 {:?}", t.c.path_state(1));
    t.send(2, &id2, vec![Frame::Ping], 5_000 * MS);
    assert_eq!(t.c.active_path(), 2);
}

/// F1b, the client having retired its first ID in the raced packet.
#[test]
#[ignore = "row cl-pathfix-spare"]
fn f1b_with_retirement() {
    let mut t = open();
    let (id1, id2) = (t.ids[0].clone(), t.ids[1].clone());
    t.send(1, &id1, vec![Frame::RetireConnectionId(0)], 100 * MS);
    t.send(0, &id1, vec![Frame::Ping], 110 * MS);
    t.wait(20_000 * MS);
    assert_eq!(t.c.active_path(), 0);
    t.send(2, &id2, vec![Frame::Ping], 20_000 * MS);
    assert_eq!(t.c.active_path(), 2);
}

/// F3, but one packet of the client's gets through from its own address before the validation fails.
#[test]
fn f3_healed_by_one_packet() {
    let mut t = open();
    let id1 = t.ids[0].clone();
    t.send(1, &id1, vec![Frame::Ping], 100 * MS);
    t.send(1, &id1, vec![ncid(2, 2)], 110 * MS);
    t.send(0, &id1, vec![Frame::Ping], 1_000 * MS);
    t.wait(3 * THREE);
    assert_eq!((t.c.phase(), t.c.active_path()), (Phase::Open, 0));
}

/// F4 with one raced packet that holds an ACK alone: the client has nothing in flight and waits.
#[test]
fn f4_one_raced_ack() {
    let mut t = open();
    let id1 = t.ids[0].clone();
    t.send(1, &id1, vec![Frame::Ping], 100 * MS);
    t.answer(1, &id1, 150 * MS);
    t.send(0, &L0, vec![Frame::Ping], 1_000 * MS);
    let ack = t.all_acked();
    t.send(2, &L0, vec![ack], 1_100 * MS);
    assert_eq!(t.c.active_path(), 2);
    t.wait(25_000 * MS);
    assert_eq!((t.c.active_path(), t.c.phase()), (0, Phase::Open));
}

/// F5 with no attacker: the path that shares the ID was validated (a NAT rebinding).
#[test]
fn f5b_two_validated_inactive_paths() {
    let mut t = open();
    let (id1, id2) = (t.ids[0].clone(), t.ids[1].clone());
    t.send(1, &L0, vec![Frame::Ping], 50 * MS);
    t.answer(1, &L0, 80 * MS);
    t.send(2, &id1, vec![Frame::Ping], 100 * MS);
    t.answer(2, &id1, 150 * MS);
    t.send(0, &id2, vec![Frame::Ping], 5_000 * MS);
    assert_eq!(t.c.active_path(), 0);
}
