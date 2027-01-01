//! Where a server sends after a PATH_CHALLENGE stayed without its answer (`master::current_path`,
//! docs/rca/2026-12-26-come-back-and-given-up.md).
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
        self.c.on_datagram_b(path, len, vec![p], None, now, &rnd((10 + 37 * self.pn) as u8), true, Tracked::assume_new());
        assert_eq!(self.c.phase(), Phase::Open);
        self.drain(now);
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
    c.on_peer_params(&ptp(), 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    // our IDs are drawn by the timer that the handshake arms, due at once
    c.on_timeout_b(10, &rnd(2), Tracked::assume_new());
    let mut t = Client { c, pn: 0, ids: vec![], out: vec![], lens: vec![] };
    t.drain(20);
    let id = Frame::NewConnectionId { seq: 1, retire_prior_to: 0, cid: vec![0xd1; 8], reset_token: [1; 16] };
    t.send(0, &L0, vec![id], 30);
    t
}

/// Three probe timeouts of a path with no round trip known: 3 x (333 + 4 x 166.5 + 25) ms.
const THREE: u64 = 3 * (333_000 + 4 * 166_500 + 25_000);

/// The client goes from path 0 to path 1 and back. The challenge that path 0 got when it was left has no answer: the client was not there to
/// get it. When its time is over the server is still on path 0, which the handshake validated and which the client uses.
#[test]
fn the_path_come_back_to_is_kept() {
    let mut t = open();
    let id = t.ids[0].clone();
    t.send(1, &id, vec![Frame::Ping], 100 * MS);
    let (left, _, _) = t.asked(0);
    assert_eq!(left, 100 * MS);
    let (_, _, x) = t.asked(1);
    t.send(1, &id, vec![Frame::PathResponse(x)], 150 * MS);
    assert_eq!(t.c.path_state(1), Some(PathState::Validated));
    t.send(0, &L0, vec![Frame::Ping], 1_000 * MS);
    assert_eq!(t.c.active_path(), 0);
    let (again, _, _) = t.asked(1);
    assert_eq!(again, 1_000 * MS);
    // the client speaks just before that time is over, and is acknowledged just after
    t.wait(left + THREE - 10 * MS);
    t.send(0, &L0, vec![Frame::Ping], left + THREE - 10 * MS);
    t.wait(again + THREE - MS);
    // path 0's challenge is given up by now, path 1's is not
    let on = t.went(left + THREE, again + THREE);
    assert!(!on.is_empty() && on.iter().all(|q| *q == 0), "{on:?}");
    // nor does it leave when its own timer, has looked
    t.wait(20 * THREE);
    assert_eq!((t.c.active_path(), t.c.path_state(0)), (0, Some(PathState::Validated)));
}

/// The client goes to path 1, back and to path 1 again within a round trip. RFC 9000 §9.3 asks for a validation "if validation is not already
/// underway": none is begun over the one out, however often the client turns, and its answer to that one validates path 1 (§8.2.3;
/// docs/rca/2026-12-26-earlier-challenge-forgotten.md).
#[test]
fn an_answer_is_taken_however_often_the_client_turned() {
    let mut t = open();
    let id = t.ids[0].clone();
    t.send(1, &id, vec![Frame::Ping], 100 * MS);
    let x = t.asked(1);
    let left = t.asked(0);
    for i in 1..4 {
        t.send(0, &L0, vec![Frame::Ping], (100 + 20 * i - 10) * MS);
        t.send(1, &id, vec![Frame::Ping], (100 + 20 * i) * MS);
        assert_eq!((t.asked(1), t.asked(0)), (x, left));
    }
    t.send(1, &id, vec![Frame::PathResponse(x.2)], 180 * MS);
    assert_eq!(t.c.path_state(1), Some(PathState::Validated));
}

/// A challenge whose time is over is not waited for: a new one is owed (§8.2.4), whether its timer has run or not.
#[test]
fn a_new_challenge_is_owed_once_the_time_is_over() {
    for timers in [false, true] {
        let mut t = open();
        let id = t.ids[0].clone();
        t.send(1, &id, vec![Frame::Ping], 100 * MS);
        let (left, out) = (t.asked(0), t.asked(1));
        if timers {
            t.wait(100 * MS + THREE);
        }
        let later = 100 * MS + THREE + MS;
        t.send(0, &L0, vec![Frame::Ping], later);
        t.send(1, &id, vec![Frame::Ping], later + MS);
        let (again, anew) = (t.asked(0), t.asked(1));
        assert!(again.0 >= later && again.2 != left.2, "{timers} {again:?}");
        assert!(anew.0 >= later && anew.2 != out.2, "{timers} {anew:?}");
    }
}

/// The client moves to path 1 and is heard no more. RFC 9000 §9.3.2 has the server go back to path 0, the last it validated, once the validation of
/// path 1 fails, and §8.2.4 has that fail by a timer: three probe timeouts, without the backoff of the probes that the challenge itself asks for. (With
/// it the validation never failed, and every probe went to path 1: row mm-validation-endless.)
#[test]
fn a_validation_fails_though_probes_go_out() {
    let mut t = open();
    let id = t.ids[0].clone();
    t.send(0, &L0, vec![t.all_acked()], 40 * MS);
    t.send(1, &id, vec![Frame::Ping], 100 * MS);
    t.wait(9 * THREE);
    assert_eq!((t.c.active_path(), t.c.path_state(0), t.c.phase()), (0, Some(PathState::Validated), Phase::Open));
    let early = t.went(200 * MS, 100 * MS + THREE);
    assert!(!early.is_empty() && early.iter().all(|q| *q == 1), "{early:?}");
    let late = t.went(100 * MS + 2 * THREE, 9 * THREE);
    assert!(!late.is_empty() && late.iter().all(|q| *q == 0), "{late:?}");
}

/// The client moves to path 1 and acknowledges the challenge there, but its response is lost (RFC 9000 §13.3: it is sent once). Nothing is left to
/// probe for, the validation fails in time, and the server is on path 0 again, though the challenge that path 0 got when the client left it has no
/// answer either. What it sends then goes there.
#[test]
fn a_lost_response_has_the_server_go_back() {
    let mut t = open();
    let id = t.ids[0].clone();
    t.send(1, &id, vec![Frame::Ping], 100 * MS);
    assert_eq!((t.asked(0).0, t.asked(1).0), (100 * MS, 100 * MS));
    t.send(1, &id, vec![t.all_acked()], 150 * MS);
    t.wait(2 * THREE);
    assert_eq!((t.c.active_path(), t.c.path_state(0), t.c.phase()), (0, Some(PathState::Validated), Phase::Open));
    t.c.close(0x100, true, &[], 2 * THREE, Tracked::assume_new());
    t.drain(2 * THREE);
    assert_eq!(t.went(THREE, 3 * THREE), [0]);
}

/// The client moves to path 1 in a small datagram, so the challenge there is small (RFC 9000 §8.2.1: §8.1 allows no more), and lets the server
/// give the validation up (§8.2.4) without an answer. The server still counts what it may send there, and nothing smaller than 1200 bytes follows
/// the first path datagram: the echo of the client's own challenge waits for the client's next bytes, and then goes in full
/// (docs/rca/2026-12-28-late-path-response.md). The answer to the small challenge, late as it is, still validates.
#[test]
fn only_the_first_path_datagram_is_small() {
    let mut t = open();
    let id = t.ids[0].clone();
    t.lens.clear();
    let from = t.out.len();
    t.send_len(1, &id, vec![Frame::Ping], 100 * MS, 60);
    let (_, _, x) = t.asked(1);
    let path_frame = |f: &Frame| matches!(f, Frame::PathChallenge(_) | Frame::PathResponse(_));
    let small = |t: &Client, from: usize| -> Vec<usize> {
        let lens = t.lens.iter().zip(&t.out[from..]);
        lens.filter(|(n, o)| o.1 == 1 && **n < 1200 && o.3.iter().any(path_frame)).map(|(n, _)| *n).collect()
    };
    assert_eq!(small(&t, from).len(), 1);
    t.wait(100 * MS + THREE);
    let late = 100 * MS + THREE + MS;
    t.send_len(1, &id, vec![Frame::PathChallenge([7; 8])], late, 60);
    assert_ne!(t.c.path_state(1), Some(PathState::Validated));
    assert_eq!(small(&t, from).len(), 1, "{:?}", t.lens);
    let echoed = |t: &Client| t.out.iter().any(|o| o.1 == 1 && o.3.contains(&Frame::PathResponse([7; 8])));
    assert!(!echoed(&t));
    t.send(1, &id, vec![Frame::Ping], late + MS);
    assert!(echoed(&t));
    assert_eq!(small(&t, from).len(), 1, "{:?}", t.lens);
    t.send_len(1, &id, vec![Frame::PathResponse(x)], late + 2 * MS, 60);
    assert_eq!(t.c.path_state(1), Some(PathState::Validated));
}

/// Paths 1 to 3 each get a short challenge (the client's datagrams from there are small, so the amplification limit allows no more), and one
/// datagram answers all three: a datagram's draws serve the second probes (RFC 9000 §8.2.1) of two, and path 3 is validated without one.
fn three_answered() -> Client {
    let mut t = open_holding(8);
    for seq in 2..5u64 {
        let id = Frame::NewConnectionId { seq, retire_prior_to: 0, cid: vec![0xd0 + seq as u8; 8], reset_token: [seq as u8; 16] };
        t.send(0, &L0, vec![id], 30 + seq);
    }
    let ids = t.ids.clone();
    for q in 1..4u64 {
        t.send_len(q, &ids[q as usize - 1], vec![Frame::Ping], (100 + 10 * q) * MS, 100);
    }
    t.send(0, &L0, vec![Frame::Ping], 140 * MS);
    let answers = (1..4u64).map(|q| Frame::PathResponse(t.asked(q).2)).collect();
    t.send(0, &L0, answers, 150 * MS);
    let probed = |q| t.asked(q).0 == 150 * MS;
    assert_eq!((probed(1), probed(2), probed(3)), (true, true, false));
    t
}

/// Path 3 is owed its probe "with the next packet on the path": here that packet is one with which the client moves back to path 3, where the
/// server does not send when it takes it in (docs/rca/2026-12-28-probe-owed-on-a-path-come-back-to.md).
#[test]
fn a_path_come_back_to_gets_its_second_probe() {
    let mut t = three_answered();
    let id = t.ids[2].clone();
    t.send(3, &id, vec![Frame::Ping], 160 * MS);
    assert_eq!(t.c.active_path(), 3);
    assert_eq!(t.asked(3).0, 160 * MS);
}

/// That packet may come late, from a path the client has left: it moves nothing. When the client's next path fails its validation the server is
/// back on path 3, and the probe is owed there, though the client may never be heard from it again.
#[test]
fn a_path_gone_back_to_gets_its_second_probe() {
    let mut t = three_answered();
    let id = t.ids[2].clone();
    let late = t.pn;
    t.pn += 1;
    t.send_len(4, &L0, vec![Frame::Ping], 160 * MS, 100);
    assert_eq!(t.c.active_path(), 4);
    let next = std::mem::replace(&mut t.pn, late);
    t.send(3, &id, vec![Frame::Ping], 161 * MS);
    t.pn = next;
    assert_eq!(t.c.active_path(), 4);
    // past the time of path 4's validation, not of one that starts then
    t.wait(160 * MS + THREE + THREE / 2);
    assert_eq!((t.c.active_path(), t.c.phase()), (3, Phase::Open));
    assert!(t.asked(3).0 > 160 * MS, "no second validation: {}", t.asked(3).0 / MS);
}

/// The answer to a challenge whose time was over (§8.2.4) is one to "a previous PATH_CHALLENGE frame" (§8.2.3) all the same, whether
/// a new challenge replaced it or not (docs/rca/2026-12-28-abandoned-challenge-answer.md).
#[test]
fn an_answer_after_the_time_is_over_validates() {
    for replaced in [false, true] {
        let mut t = open();
        let id = t.ids[0].clone();
        t.send(1, &id, vec![Frame::Ping], 100 * MS);
        let (_, _, x) = t.asked(1);
        t.send(0, &L0, vec![t.all_acked()], 140 * MS);
        t.wait(100 * MS + THREE);
        let mut now = 100 * MS + THREE + MS;
        if replaced {
            // a few times over: each new challenge ends unanswered too
            for _ in 0..3 {
                t.send(1, &id, vec![Frame::Ping], now);
                assert_ne!(t.asked(1).2, x);
                t.send(0, &L0, vec![t.all_acked()], now + MS);
                t.wait(now + 2 * THREE);
                now += 2 * THREE + MS;
            }
        }
        assert_ne!(t.c.path_state(1), Some(PathState::Validated), "{replaced}");
        t.send(0, &L0, vec![Frame::PathResponse(x)], now);
        assert_eq!(t.c.path_state(1), Some(PathState::Validated), "{replaced}");
    }
}

/// The client goes to path 1, which answers; then path 0 answers the challenge it got when it was left. That second validation of path 0
/// is a validation too (§8.2.3), the last: when path 2 fails, the server is on path 0 (§9.3.2, `master::last_valid`).
#[test]
fn a_second_validation_takes_the_last_validated_place() {
    let mut t = open_holding(3);
    let more = Frame::NewConnectionId { seq: 2, retire_prior_to: 0, cid: vec![0xd2; 8], reset_token: [2; 16] };
    t.send(0, &L0, vec![more], 40 * MS);
    let (one, two) = (t.ids[0].clone(), t.ids[1].clone());
    t.send(1, &one, vec![Frame::Ping], 100 * MS);
    let ((_, _, left), (_, _, x)) = (t.asked(0), t.asked(1));
    t.send(1, &one, vec![Frame::PathResponse(x)], 150 * MS);
    t.send(1, &one, vec![Frame::PathResponse(left)], 160 * MS);
    t.send(2, &two, vec![Frame::Ping], 1_000 * MS);
    assert_eq!(t.c.active_path(), 2);
    t.wait(1_000 * MS + 2 * THREE);
    assert_eq!((t.c.active_path(), t.c.phase()), (0, Phase::Open));
}

/// A challenge is waited for by the round trips held as it went (§8.2.4; docs/rca/2026-12-28-a-deadline-that-moved.md): a client that
/// acknowledges the packet late, without the answer, makes the path's round trip longer and moves no deadline.
#[test]
fn a_challenge_keeps_the_deadline_it_went_with() {
    let mut t = open();
    let one = t.ids[0].clone();
    t.send(1, &one, vec![Frame::Ping], 100 * MS);
    let (at, pn, _) = t.asked(1);
    let late = Frame::Ack(AckFrame { largest: pn, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None });
    t.send(1, &one, vec![late], at + 2_000 * MS);
    t.wait(at + THREE);
    assert_eq!((t.c.active_path(), t.c.phase()), (0, Phase::Open));
}

/// A connection closed by a packet from a third address says so on the path it was on, and after that path's validation fails, on the last
/// validated one, as RFC 9000 §9.3.2 asks (docs/areas/cl-pathact.md, the run against `sent_allowed`).
#[test]
fn a_closing_connection_reverts_when_the_validation_fails() {
    let mut t = open_holding(4);
    let one = t.ids[0].clone();
    t.send(1, &one, vec![Frame::Ping], 100 * MS);
    let bad = Frame::Ack(AckFrame { largest: 9999, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None });
    let feed = |t: &mut Client, path: PathId, frames: Vec<Frame>, now: u64| {
        let p = PlainPacket { kind: PacketKind::OneRtt, dcid: one.to_vec(), scid: vec![], token: vec![], pn: t.pn, frames };
        t.pn += 1;
        t.c.on_datagram_b(path, 1200, vec![p], None, now, &rnd(10 + 8 * t.pn as u8), true, Tracked::assume_new());
        t.drain(now);
    };
    feed(&mut t, 2, vec![bad], 200 * MS);
    assert_eq!((t.c.phase(), t.out.last().unwrap().1), (Phase::Closing, 1));
    t.wait(100 * MS + THREE);
    feed(&mut t, 1, vec![Frame::Ping], 100 * MS + THREE + MS);
    assert_eq!((t.c.phase(), t.out.last().unwrap().1), (Phase::Closing, 0));
}

/// The client's path 1 is validated in small datagrams, and `rounds` challenges of 1200 bytes there have no answer in time, the client going on
/// to use it (§8.2.4, §14.2). Then the answer to the first of them comes. The path the server is on afterwards, the client using path 1.
fn late_answer_to_the_first_full_challenge(rounds: u64) -> PathId {
    let mut t = open();
    let id = t.ids[0].clone();
    t.send_len(1, &id, vec![Frame::Ping], 100 * MS, 60);
    let (_, _, small) = t.asked(1);
    // (a gap in the numbers: `rnd` of two neighbours overlaps, and the data of each challenge must be its own)
    t.pn += 5;
    t.send(1, &id, vec![Frame::PathResponse(small)], 110 * MS);
    let (sent, pn, first) = t.asked(1);
    assert_eq!(sent, 110 * MS);
    assert!(first != small);
    let at = t.out.iter().position(|o| o.2 == pn && o.1 == 1).unwrap();
    assert!(t.lens[t.lens.len() - t.out.len() + at] >= 1200);
    let mut now = 110 * MS + 2 * THREE;
    t.wait(now);
    assert_eq!(t.c.active_path(), 0);
    for _ in 1..rounds {
        let before = t.asked(1).2;
        t.send(1, &id, vec![Frame::Ping], now);
        assert!(t.asked(1).2 != before);
        // acknowledged at once: unanswered padded challenges would else fill the congestion window
        let ack = t.all_acked();
        t.send(1, &id, vec![ack], now + MS);
        now += 2 * THREE;
        t.wait(now);
    }
    t.send(1, &id, vec![Frame::PathResponse(first)], now + MS);
    t.send(1, &id, vec![Frame::Ping], now + 2 * MS);
    assert_eq!(t.c.phase(), Phase::Open);
    t.c.active_path()
}

/// An answer to a challenge given up is taken while the path keeps it (§8.2.3): until `path::MAX_PAST` later ones went out, whether or not
/// one is out now (`master::answer_counts`, the owner's ruling of 2026-12-29; docs/rca/2026-12-30-an-answer-counted-and-dropped.md).
/// After nine later ones the answer to the first is dropped, and the path stays without its 1200 bytes.
#[test]
fn an_answer_to_a_challenge_no_longer_kept_is_not_taken() {
    assert_eq!(late_answer_to_the_first_full_challenge(9), 1);
    assert_eq!(late_answer_to_the_first_full_challenge(10), 0);
}

/// Paths 1 to 3 each get a short challenge (the client's datagrams from there are small, so the amplification limit allows no more), and one
/// datagram answers all three: a datagram's draws serve the second probes (RFC 9000 §8.2.1) of two, and path 3 is validated without one.
fn three_answered() -> Client {
    let mut t = open_holding(8);
    for seq in 2..5u64 {
        let id = Frame::NewConnectionId { seq, retire_prior_to: 0, cid: vec![0xd0 + seq as u8; 8], reset_token: [seq as u8; 16] };
        t.send(0, &L0, vec![id], 30 + seq);
    }
    let ids = t.ids.clone();
    for q in 1..4u64 {
        t.send_len(q, &ids[q as usize - 1], vec![Frame::Ping], (100 + 10 * q) * MS, 100);
    }
    t.send(0, &L0, vec![Frame::Ping], 140 * MS);
    let answers = (1..4u64).map(|q| Frame::PathResponse(t.asked(q).2)).collect();
    t.send(0, &L0, answers, 150 * MS);
    let probed = |q| t.asked(q).0 == 150 * MS;
    assert_eq!((probed(1), probed(2), probed(3)), (true, true, false));
    t
}

/// Path 3 is owed its probe "with the next packet on the path": here that packet is one with which the client moves back to path 3, where the
/// server does not send when it takes it in (docs/rca/2026-12-28-probe-owed-on-a-path-come-back-to.md).
#[test]
fn a_path_come_back_to_gets_its_second_probe() {
    let mut t = three_answered();
    let id = t.ids[2].clone();
    t.send(3, &id, vec![Frame::Ping], 160 * MS);
    assert_eq!(t.c.active_path(), 3);
    assert_eq!(t.asked(3).0, 160 * MS);
}

/// That packet may come late, from a path the client has left: it moves nothing. When the client's next path fails its validation the server is
/// back on path 3, and the probe is owed there, though the client may never be heard from it again.
#[test]
fn a_path_gone_back_to_gets_its_second_probe() {
    let mut t = three_answered();
    let id = t.ids[2].clone();
    let late = t.pn;
    t.pn += 1;
    t.send_len(4, &L0, vec![Frame::Ping], 160 * MS, 100);
    assert_eq!(t.c.active_path(), 4);
    let next = std::mem::replace(&mut t.pn, late);
    t.send(3, &id, vec![Frame::Ping], 161 * MS);
    t.pn = next;
    assert_eq!(t.c.active_path(), 4);
    // past the time of path 4's validation, not of one that starts then
    t.wait(160 * MS + THREE + THREE / 2);
    assert_eq!((t.c.active_path(), t.c.phase()), (3, Phase::Open));
    assert!(t.asked(3).0 > 160 * MS, "no second validation: {}", t.asked(3).0 / MS);
}
