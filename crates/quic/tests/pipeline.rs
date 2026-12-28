//! Phase 3e Task 5: the receive and send pipelines over `Connection` (RFC 9000 §14, §17.2,
//! §17.3.1; RFC 9001 §5.7).
mod common;
use common::*;
use quic::ack::AckFrame;
use quic::aead::*;
use quic::conn::Connection;
use quic::datagram::*;
use quic::frame::Frame;
use quic::cid::LOCAL_CID_LEN;
use quic::header::{initial_dcid, parse_header, Header};
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use quic::protect::*;
use quic::tp::TransportParams;
use vstd::prelude::Tracked;

// The datagram glue around `Connection`, as the server's (`H3ServerG`) does it: open, gate the 1-RTT keys, hand over.
type Keys = [Option<KeyPair>; 3];

fn open_for(c: &Connection, d: &[u8], keys: [Option<&KeyPair>; 3]) -> Rx {
    let largest = [c.largest_pn(PacketKind::Initial), c.largest_pn(PacketKind::Handshake), c.largest_pn(PacketKind::OneRtt)];
    let one = if c.handshake_complete() && matches!(c.phase(), Phase::Open) { keys[2] } else { None };
    open_datagram_b(d, &[keys[0], keys[1], one], &largest, Tracked::assume_new())
}

fn all_to(rx: &Rx, dcid: &[u8]) -> bool {
    rx.packets.iter().all(|p| p.dcid.as_slice() == dcid) && rx.error.as_ref().is_none_or(|(_, h)| h.dcid.as_slice() == dcid)
}

fn accept_datagram(d: &[u8], path: u64, now: u64, rand: &[u8; 129], tp: &TransportParams, keys: &Keys) -> (Option<Connection>, ()) {
    let accept = || {
        let dcid = initial_dcid(d).0?;
        let rx = open_datagram_b(d, &[keys[0].as_ref(), keys[1].as_ref(), None], &[None, None, None], Tracked::assume_new());
        let p = match rx.packets.first() {
            Some(p) => p,
            None => &rx.error.as_ref()?.1,
        };
        if p.dcid != dcid {
            return None;
        }
        let mut c = Connection::accept_b(p, d.len(), path, now, rand, tp, Tracked::assume_new())?;
        c.on_datagram_b(path, d.len(), rx.packets, rx.error, now, rand, Tracked::assume_new());
        Some(c)
    };
    (accept(), ())
}

fn receive(c: &mut Connection, d: &[u8], path: u64, now: u64, rand: &[u8; 129], keys: &Keys) {
    let rx = open_for(c, d, lend_keys(keys));
    c.on_datagram_b(path, d.len(), rx.packets, rx.error, now, rand, Tracked::assume_new());
    if let Some(tail) = rx.reset_tail {
        c.on_reset_candidate(&tail, now);
    }
}

fn refeed_one_rtt(c: &mut Connection, d: &[u8], path: u64, now: u64, rand: &[u8; 129], keys: &Keys) {
    if !c.handshake_complete() || !matches!(c.phase(), Phase::Open) || d.len() > quic::aead::MAX_UDP_PAYLOAD {
        return;
    }
    let first = match parse_header(d, LOCAL_CID_LEN).0 {
        Some(Header::Long { dcid, .. }) | Some(Header::Short { dcid, .. }) | Some(Header::UnsupportedVersion { dcid, .. }) => dcid,
        None => return,
    };
    let rx = open_for(c, d, [None, None, keys[2].as_ref()]);
    if all_to(&rx, &first) {
        c.on_datagram_b(path, 0, rx.packets, rx.error, now, rand, Tracked::assume_new());
    }
}

fn transmit(c: &mut Connection, now: u64, keys: &Keys, out: &mut Vec<u8>) -> Option<u64> {
    out.clear();
    let d = c.poll_transmit_b(now, Tracked::assume_new())?;
    protect_datagram(&d, keys, out);
    Some(d.path)
}

/// Server view: Initial keys only.
const K: [Option<KeyPair>; 3] = [Some(KeyPair { rx: CLIENT, tx: SERVER }), None, None];
/// Client view: Initial keys only.
const KC: [Option<KeyPair>; 3] = [Some(KeyPair { rx: SERVER, tx: CLIENT }), None, None];
/// Arbitrary 1-RTT keys, the same both ways.
const T: PacketKeys = PacketKeys { key: [7; 16], iv: [8; 12], hp: [9; 16] };
/// Server view with Initial and 1-RTT keys.
const K1: [Option<KeyPair>; 3] = [K[0], None, Some(KeyPair { rx: T, tx: T })];
const NL: [Option<u64>; 3] = [None; 3];

fn crypto() -> Vec<Frame> {
    vec![Frame::Crypto { offset: 0, data: A2_CRYPTO.to_vec() }]
}

fn protected(p: &OutPacket, k: &PacketKeys) -> Vec<u8> {
    let mut v = Vec::new();
    protect(p, k, &mut v);
    v
}

/// A client Initial to S1 with pn length 4.
fn ini(scid: &[u8], pn: u64, frames: Vec<Frame>, padding: usize) -> Vec<u8> {
    let p = OutPacket {
        kind: PacketKind::Initial,
        dcid: S1.to_vec(),
        scid: scid.to_vec(),
        pn,
        pn_len: 4,
        frames,
        padding,
        spin: false,
    };
    protected(&p, &CLIENT)
}

/// SCID C1, which `ptp()`'s `initial_source_connection_id` names: 1200 bytes with A.2's CRYPTO
/// frame and padding 909.
fn ini_c1(pn: u64, frames: Vec<Frame>, padding: usize) -> Vec<u8> {
    ini(&C1, pn, frames, padding)
}

/// A.2 with its reserved bit 0x08 set before protection: AEAD succeeds over a bad header.
fn reserved_set() -> Vec<u8> {
    let mut pt = hex("060040f1");
    pt.extend(A2_CRYPTO);
    pt.extend([0u8; 917]);
    build(&hex("cb00000001088394c8f03e5157080000449e00000002"), 18, 2, &pt, &CLIENT)
}

/// A 42-byte client Initial, pn 4 (4 bytes), reserved bit 0x08 set, `[Ping]` and 3 PADDING:
/// Length 4 + 4 + 16 = 24.
fn reserved_pn4() -> Vec<u8> {
    let b = build(&hex("cb00000001088394c8f03e5157080000401800000004"), 18, 4, &[0x01, 0, 0, 0], &CLIENT);
    assert_eq!(b.len(), 42);
    b
}

fn accepted_a2() -> Connection {
    accept_datagram(&A2, 0, 0, &rnd(1), &ltp(), &K).0.expect("accepted")
}

/// Decrypts the server's datagram with the client's keys.
fn client_open(out: &[u8]) -> Vec<Frame> {
    match unprotect(out, &lend_keys(&KC), &NL, Tracked::assume_new()).0 {
        Ok((Some(p), n)) => {
            assert_eq!(n, out.len());
            p.frames
        },
        r => panic!("not decrypted: {:?}", r),
    }
}

fn ack(largest: u64) -> Frame {
    Frame::Ack(AckFrame { largest, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None })
}

#[test]
fn initial_dcid_reads_initials() {
    assert_eq!(initial_dcid(&A2).0, Some(S1.to_vec()));
    let mut hs = A2;
    hs[0] = 0xe3;
    assert_eq!(initial_dcid(&hs).0, None);
    assert_eq!(initial_dcid(&[0x43; 30]).0, None);
}

#[test]
fn accept_transmit_a2() {
    let mut c = accepted_a2();
    let mut out = vec![0xff; 5];
    assert_eq!(transmit(&mut c, 0, &K, &mut out), Some(0));
    // 3d2's 47-byte ACK-only Initial without its 8-byte DCID (A.2's SCID is empty), its packet number in 4 bytes, not 1.
    assert_eq!(out.len(), 42);
    let want = PlainPacket {
        kind: PacketKind::Initial,
        dcid: vec![],
        scid: rnd(1)[0..8].to_vec(),
        token: vec![],
        pn: 0,
        frames: vec![ack(2)],
    };
    assert_eq!(unprotect(&out, &lend_keys(&KC), &NL, Tracked::assume_new()).0, Ok((Some(want), 42)));
    assert_eq!(transmit(&mut c, 0, &K, &mut out), None);
    assert!(out.is_empty());
}

#[test]
fn accept_rejects() {
    let short = ini(&[], 2, crypto(), 916);
    assert_eq!(short.len(), 1199);
    assert!(accept_datagram(&short, 0, 0, &rnd(1), &ltp(), &K).0.is_none());
    assert!(accept_datagram(&A2, 0, 0, &rnd(1), &ltp(), &[None; 3]).0.is_none());
    let mut bad = A2;
    bad[1199] ^= 1;
    assert!(accept_datagram(&bad, 0, 0, &rnd(1), &ltp(), &K).0.is_none());
}

#[test]
fn accept_1350() {
    let d = ini(&[], 2, crypto(), 1067);
    assert_eq!(d.len(), 1350);
    let mut c = accept_datagram(&d, 0, 0, &rnd(1), &ltp(), &K).0.expect("accepted");
    let mut out = Vec::new();
    assert_eq!(transmit(&mut c, 0, &K, &mut out), Some(0));
    assert_eq!(client_open(&out), vec![ack(2)]);
}

#[test]
fn first_packet_error_closes() {
    let d = reserved_set();
    assert_eq!(d.len(), 1200);
    let mut c = accept_datagram(&d, 0, 0, &rnd(1), &ltp(), &K).0.expect("accepted");
    assert_eq!(c.phase(), Phase::Closing);
    let mut out = Vec::new();
    assert_eq!(transmit(&mut c, 0, &K, &mut out), Some(0));
    // The Handshake CONNECTION_CLOSE has no keys and is skipped.
    let cc = Frame::ConnectionClose { app: false, error_code: 0x0a, frame_type: 0, reason: vec![] };
    assert_eq!(client_open(&out), vec![cc]);
    assert!(out.len() <= 3 * 1200);
    assert_eq!(c.phase(), Phase::Closing);
}

#[test]
fn receive_then_error() {
    let mut c = accepted_a2();
    let mut out = Vec::new();
    assert_eq!(transmit(&mut c, 0, &K, &mut out), Some(0));
    let bad = reserved_pn4();
    let i3 = ini(&[], 3, vec![Frame::Ping], 1200 - 42 - 39);
    assert_eq!(i3.len() + bad.len(), 1200);
    receive(&mut c, &[i3, bad].concat(), 0, 5, &rnd(2), &K);
    assert_eq!(c.largest_pn(PacketKind::Initial), Some(3));
    assert_eq!(c.phase(), Phase::Closing);
    assert_eq!(c.close_info(), &Some((false, 0x0a, vec![])));
    assert_eq!(transmit(&mut c, 5, &K, &mut out), Some(0));
    let cc = Frame::ConnectionClose { app: false, error_code: 0x0a, frame_type: 0, reason: vec![] };
    assert!(client_open(&out).contains(&cc));
}

/// A 42-byte client Initial like `reserved_pn4`, its number `n`.
fn reserved_pn(n: u8) -> Vec<u8> {
    let mut h = hex("cb00000001088394c8f03e51570800004018000000");
    h.push(n);
    build(&h, 18, n as u64, &[0x01, 0, 0, 0], &CLIENT)
}

/// RFC 9000 §12.2: each coalesced packet is processed individually. In front lies a second packet 2, in error: the gate drops it as a duplicate, and packet 3
/// behind it is taken all the same (docs/rca/2026-12-26-walk-before-the-gate.md).
#[test]
fn packet_behind_a_dropped_error_is_taken() {
    let mut c = accepted_a2();
    let d = [reserved_pn(2), ini(&[], 3, vec![Frame::Ping], 1200 - 42 - 39)].concat();
    assert_eq!(d.len(), 1200);
    receive(&mut c, &d, 0, 5, &rnd(2), &K);
    assert_eq!(c.phase(), Phase::Open);
    assert_eq!(c.largest_pn(PacketKind::Initial), Some(3));
}

/// RFC 9000 §12.2: a packet to another connection ID than the first packet of the datagram is ignored, also when the first does not open: here packet 4, to
/// another ID of this connection, and an error to it. Packet 3, to the first packet's, is taken (docs/rca/2026-12-27-first-that-opened.md).
#[test]
fn other_dcid_behind_an_unopened_first_ignored() {
    let mut broken = ini(&[], 5, vec![Frame::Ping], 20);
    *broken.last_mut().unwrap() ^= 1;
    let to_l0 = |pn, frames| protected(&OutPacket { pn, frames, ..out(PacketKind::Initial, &L0, &[], 4, 20) }, &CLIENT);
    let fill = |a: Vec<Vec<u8>>| {
        let n = a.concat().len();
        [a.concat(), ini(&[], 3, vec![Frame::Ping], 1200 - n - 39)].concat()
    };
    let mut c = accepted_a2();
    receive(&mut c, &fill(vec![broken.clone(), to_l0(4, vec![Frame::Ping])]), 0, 5, &rnd(2), &K);
    assert_eq!(c.phase(), Phase::Open);
    assert_eq!(c.largest_pn(PacketKind::Initial), Some(3));
    // HANDSHAKE_DONE is no frame of an Initial, and the client's to send in no packet.
    let mut c = accepted_a2();
    receive(&mut c, &fill(vec![broken, to_l0(4, vec![Frame::HandshakeDone])]), 0, 5, &rnd(2), &K);
    assert_eq!(c.phase(), Phase::Open);
    assert_eq!(c.largest_pn(PacketKind::Initial), Some(3));
    // Alone, the packet to that ID is taken.
    let mut c = accepted_a2();
    receive(&mut c, &protected(&OutPacket { pn: 4, ..out(PacketKind::Initial, &L0, &[], 4, 1161) }, &CLIENT), 0, 5, &rnd(2), &K);
    assert_eq!(c.largest_pn(PacketKind::Initial), Some(4));
}

/// An error that the gate lets through still closes, whatever lies behind it.
#[test]
fn error_in_front_closes() {
    let mut c = accepted_a2();
    receive(&mut c, &[reserved_pn(4), ini(&[], 3, vec![Frame::Ping], 1200 - 42 - 39)].concat(), 0, 5, &rnd(2), &K);
    assert_eq!(c.phase(), Phase::Closing);
    assert_eq!(c.close_info(), &Some((false, 0x0a, vec![])));
    assert_eq!(c.largest_pn(PacketKind::Initial), Some(3));
}

/// The datagram that begins a connection: the first packet that opens begins it. The one in error in front names no Source Connection ID, so it is not of that
/// connection (RFC 9000 §7.2) and closes nothing.
#[test]
fn first_packet_behind_an_error_begins() {
    let c = accept_datagram(&[reserved_pn(4), ini(&C1, 2, crypto(), 1200 - 42 - 291)].concat(), 0, 0, &rnd(1), &ltp(), &K).0.expect("accepted");
    assert_eq!(c.phase(), Phase::Open);
    assert_eq!(c.largest_pn(PacketKind::Initial), Some(2));
}

#[test]
fn receive_counts_undecryptable() {
    let mut c = accepted_a2();
    let mut out = Vec::new();
    while transmit(&mut c, 0, &K, &mut out).is_some() {}
    let b0 = c.path_budget(0).unwrap();
    // A.2's header with pn length 1 and Length 1182 over zeros: AEAD fails.
    let mut d = vec![0xc0, 0, 0, 0, 1, 8];
    d.extend(S1);
    d.extend([0, 0, 0x44, 0x9e]);
    d.resize(1200, 0);
    assert_eq!(unprotect(&d, &lend_keys(&K), &NL, Tracked::assume_new()).0, Ok((None, 1200)));
    receive(&mut c, &d, 0, 5, &rnd(2), &K);
    assert_eq!(c.largest_pn(PacketKind::Initial), Some(2));
    assert_eq!(c.phase(), Phase::Open);
    // §8.1: counted although nothing decrypted.
    assert_eq!(c.path_budget(0), Some(b0 + 3600));
}

#[test]
fn one_rtt_gated_until_complete() {
    let d = ini_c1(2, crypto(), 909);
    assert_eq!(d.len(), 1200);
    let mut c = accept_datagram(&d, 0, 0, &rnd(1), &ltp(), &K1).0.expect("accepted");
    // Short header, reserved bit 0x08 set, pn length 1, DCID L0: valid AEAD under T.
    let mut h = vec![0x48];
    h.extend(L0);
    h.push(0);
    let bad = build(&h, 9, 0, &[0x01, 0, 0, 0], &T);
    receive(&mut c, &bad, 0, 10, &rnd(2), &K1);
    assert_eq!(c.phase(), Phase::Open);
    // Nor in the datagram that creates the connection.
    let c2 = accept_datagram(&[d.clone(), bad.clone()].concat(), 0, 0, &rnd(1), &ltp(), &K1).0.expect("accepted");
    assert_eq!(c2.phase(), Phase::Open);
    c.on_peer_params(&ptp(), 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(3), Tracked::assume_new());
    assert!(c.handshake_complete());
    receive(&mut c, &bad, 0, 10, &rnd(2), &K1);
    assert_eq!(c.phase(), Phase::Closing);
    assert_eq!(c.close_info(), &Some((false, 0x0a, vec![])));
}

#[test]
fn timeout_settles() {
    let mut c = accepted_a2();
    let mut out = Vec::new();
    while transmit(&mut c, 0, &K, &mut out).is_some() {}
    let t = c.next_timeout().unwrap();
    c.on_timeout_b(t, &rnd(4), Tracked::assume_new());
    let _v = c.poll_cid_updates_b(Tracked::assume_new());
    let mut n = 0;
    while transmit(&mut c, t, &K, &mut out).is_some() {
        n += 1;
        assert!(n < 1024);
    }
    assert!(c.next_timeout().map_or(true, |u| u > t));
}

/// An error from a packet the gate would drop does not close: here an Initial on a path other
/// than the handshake's (Initial keys are public, so anyone can forge one).
#[test]
fn off_path_error_ignored() {
    let mut c = accepted_a2();
    let mut out = Vec::new();
    while transmit(&mut c, 0, &K, &mut out).is_some() {}
    let i3 = ini(&[], 3, vec![Frame::Ping], 1200 - 42 - 39);
    receive(&mut c, &[i3, reserved_pn4()].concat(), 7, 5, &rnd(2), &K);
    assert_eq!(c.phase(), Phase::Open);
    assert_eq!(c.path_state(7), None);
    assert_eq!(c.largest_pn(PacketKind::Initial), Some(2));
}

/// §14, §14.1: an Initial in a 42-byte datagram is discarded, so its error does not close.
#[test]
fn sub1200_error_ignored() {
    let mut c = accepted_a2();
    let mut out = Vec::new();
    while transmit(&mut c, 0, &K, &mut out).is_some() {}
    receive(&mut c, &reserved_pn4(), 0, 5, &rnd(2), &K);
    assert_eq!(c.phase(), Phase::Open);
}

// Phase 4c Task 2: the glue's hooks.

/// Arbitrary Handshake keys, the same both ways.
const HK: PacketKeys = PacketKeys { key: [4; 16], iv: [5; 12], hp: [6; 16] };
/// Server view with Initial, Handshake and 1-RTT keys.
const K2: [Option<KeyPair>; 3] = [K[0], Some(KeyPair { rx: HK, tx: HK }), K1[2]];

fn out(kind: PacketKind, dcid: &[u8], scid: &[u8], pn_len: u8, padding: usize) -> OutPacket {
    OutPacket { kind, dcid: dcid.to_vec(), scid: scid.to_vec(), pn: 0, pn_len, frames: vec![Frame::Ping], padding, spin: false }
}

/// The client's Handshake packet to L0.
fn hs_l0() -> Vec<u8> {
    protected(&out(PacketKind::Handshake, &L0, &C1, 1, 30), &HK)
}

/// A 1-RTT PING to `dcid`, coalesced after `hs_l0()`.
fn hs_then_1rtt(dcid: &[u8]) -> Vec<u8> {
    [hs_l0(), protected(&out(PacketKind::OneRtt, dcid, &[], 1, 2), &T)].concat()
}

/// Accepted with all keys and the peer's parameters; `d` received before completion.
fn gated(d: &[u8]) -> Connection {
    let mut c = accept_datagram(&ini_c1(2, crypto(), 909), 0, 0, &rnd(1), &ltp(), &K2).0.expect("accepted");
    c.on_peer_params(&ptp(), 10);
    receive(&mut c, d, 0, 10, &rnd(2), &K2);
    assert_eq!(c.largest_pn(PacketKind::Handshake), Some(0));
    assert_eq!(c.largest_pn(PacketKind::OneRtt), None);
    c
}

#[test]
fn refeed_after_complete() {
    let d = hs_then_1rtt(&L0);
    let mut c = gated(&d);
    c.on_handshake_complete_b(b"h3", 10, &rnd(3), Tracked::assume_new());
    refeed_one_rtt(&mut c, &d, 0, 10, &rnd(4), &K2);
    assert_eq!(c.largest_pn(PacketKind::OneRtt), Some(0));
    assert_eq!(c.phase(), Phase::Open);
}

#[test]
fn refeed_before_complete_is_noop() {
    let d = hs_then_1rtt(&L0);
    let mut c = gated(&d);
    refeed_one_rtt(&mut c, &d, 0, 20, &rnd(4), &K2);
    assert_eq!(c.largest_pn(PacketKind::OneRtt), None);
    assert_eq!(c.phase(), Phase::Open);
    // Not even the clock moves.
    assert_eq!(c.now(), 10);
}

/// A CID issued at completion is valid, but not the first header's (RFC 9000 §12.2).
#[test]
fn refeed_other_dcid_ignored() {
    let d = hs_then_1rtt(&rnd(3)[0..8]);
    let mut c = gated(&d);
    c.on_handshake_complete_b(b"h3", 10, &rnd(3), Tracked::assume_new());
    refeed_one_rtt(&mut c, &d, 0, 10, &rnd(4), &K2);
    assert_eq!(c.largest_pn(PacketKind::OneRtt), None);
    // The same packet alone is processed: its CID is active.
    receive(&mut c, &d[hs_l0().len()..], 0, 10, &rnd(5), &K2);
    assert_eq!(c.largest_pn(PacketKind::OneRtt), Some(0));
}

/// The odcid is the first header's DCID, which the caller's Initial keys come from.
#[test]
fn accept_odcid_is_first_header() {
    let mut bad = A2;
    bad[1199] ^= 1;
    let p2 = protected(&out(PacketKind::Initial, &[0x99; 8], &C1, 4, 1150), &CLIENT);
    assert!(accept_datagram(&[&bad[..], &p2].concat(), 0, 0, &rnd(1), &ltp(), &K).0.is_none());
    let c = accepted_a2();
    assert_eq!(c.local_params().original_destination_connection_id, Some(S1.to_vec()));
}

#[test]
fn crypto_end_tracks_received() {
    let mut c = accepted_a2();
    assert_eq!(c.crypto_end(PacketKind::Initial), 241);
    assert!(c.is_live(PacketKind::Initial));
    assert!(c.is_live(PacketKind::Handshake));
    assert!(!c.is_live(PacketKind::OneRtt));
    let f = || vec![Frame::Crypto { offset: 300, data: vec![7; 10] }];
    let n = ini(&[], 3, f(), 1000).len();
    let d = ini(&[], 3, f(), 1000 + 1200 - n);
    assert_eq!(d.len(), 1200);
    receive(&mut c, &d, 0, 5, &rnd(2), &K);
    assert_eq!(c.largest_pn(PacketKind::Initial), Some(3));
    assert_eq!(c.crypto_end(PacketKind::Initial), 310);
}

/// A refeed in Closing owes no second CONNECTION_CLOSE, even with closing-state budget left.
#[test]
fn refeed_in_closing_sends_nothing() {
    let d = hs_then_1rtt(&L0);
    let mut c = gated(&d);
    c.on_handshake_complete_b(b"h3", 10, &rnd(3), Tracked::assume_new());
    let mut buf = Vec::new();
    while transmit(&mut c, 10, &K2, &mut buf).is_some() {}
    c.close(0, true, &[], 11);
    while transmit(&mut c, 11, &K2, &mut buf).is_some() {}
    let big = protected(&OutPacket { pn: 1, ..out(PacketKind::OneRtt, &L0, &[], 1, 1100) }, &T);
    receive(&mut c, &big, 0, 12, &rnd(5), &K2);
    assert_eq!(c.phase(), Phase::Closing);
    let mut n0 = 0;
    while transmit(&mut c, 12, &K2, &mut buf).is_some() {
        if !buf.is_empty() {
            n0 += 1;
        }
    }
    assert!(n0 >= 1, "a closing-state receive owes a close");
    refeed_one_rtt(&mut c, &d, 0, 13, &rnd(4), &K2);
    let mut n1 = 0;
    while transmit(&mut c, 13, &K2, &mut buf).is_some() {
        if !buf.is_empty() {
            n1 += 1;
        }
    }
    assert_eq!(n1, 0, "refeed in Closing sent another CONNECTION_CLOSE");
}

/// `protect_c`'s bytes, appended to a `Vec` (the server protects into a `CapVec`).
fn protect(p: &quic::datagram::OutPacket, k: &quic::aead::PacketKeys, out: &mut Vec<u8>) {
    let mut c = byteq::capvec::CapVec::<u8>::new(0x10000);
    quic::protect_b::protect_c(p, k, &mut c, vstd::prelude::Tracked::assume_new());
    out.extend_from_slice(c.as_slice());
}

/// `protect_datagram_b`'s bytes, appended to a `Vec`.
fn protect_datagram(d: &quic::datagram::OutDatagram, keys: &[Option<quic::aead::KeyPair>; 3], out: &mut Vec<u8>) {
    let mut c = byteq::capvec::CapVec::<u8>::new(0x10000);
    quic::protect_b::protect_datagram_b(d, keys, &mut c, vstd::prelude::Tracked::assume_new());
    out.extend_from_slice(c.as_slice());
}
