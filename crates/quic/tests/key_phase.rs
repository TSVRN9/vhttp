//! dq-kp-dropped-trigger: RFC 9001 §6.1, §6.2. A peer may update its keys again once any packet of the current phase is
//! acknowledged, so the packet that began the phase need not be the one: the connection may have dropped it.
//! The proof is `kp_tx_step` (`acks_from`); this is the peer's two updates, run.
//! And §6.4: packets whose numbers are not in their keys' order are KEY_UPDATE_ERROR whichever came first (`kp_late`).
mod common;

use byteq::capvec::CapVec;
use common::*;
use quic::ack::AckFrame;
use quic::aead::*;
use quic::api::p4d::KeyPhaseApi;
use quic::codes::KEY_UPDATE_ERROR;
use quic::datagram::*;
use quic::frame::Frame;
use quic::key_phase::KeyPhase;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

/// The keys of phase `n`: the same header protection keys (RFC 9001 §6), other packet keys.
fn phase(n: u8) -> KeyPair {
    KeyPair {
        rx: PacketKeys { key: [n; 16], iv: [n; 12], hp: [0xc1; 16] },
        tx: PacketKeys { key: [0x80 | n; 16], iv: [0x80 | n; 12], hp: [0x51; 16] },
    }
}

/// The client's PING numbered `pn` in phase `n`, to an 8-byte connection ID.
fn ping(n: u8, pn: u8) -> Vec<u8> {
    let mut h = vec![0x40 | (n & 1) << 2];
    h.extend([0x11; 8]);
    h.push(pn);
    build(&h, 9, pn as u64, &[&[1u8][..], &[0; 20]].concat(), &phase(n).rx)
}

/// Opens `ping(n, pn)`, with phase `n + 1` the one after the next (`nn`): the error, if any.
fn open(k: &mut KeyPhase, n: u8, pn: u8) -> Option<u64> {
    let r = k.open_1rtt(&ping(n, pn), 9, Some(pn as u64 - 1), &phase(n + 1), 0, 1, Tracked::assume_new());
    match r.0 {
        Ok(Some((p, _))) => {
            assert_eq!(p, pn as u64);
            None
        },
        Ok(None) => panic!("packet {pn} did not open"),
        Err((_, c)) => Some(c),
    }
}

/// Sends an ACK of `pn` alone.
fn ack(k: &mut KeyPhase, pn: u64) {
    let a = AckFrame { largest: pn, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None };
    let p = OutPacket {
        kind: PacketKind::OneRtt, dcid: vec![0x22; 8], scid: vec![], pn, pn_len: 4, frames: vec![Frame::Ack(a)], padding: 0,
        spin: false,
    };
    let mut out = CapVec::new(1200);
    k.seal_1rtt(&p, &mut out, Tracked::assume_new());
}

fn updated() -> KeyPhase {
    let mut k = KeyPhase::new(phase(0), phase(1));
    assert_eq!(open(&mut k, 0, 1), None);
    // the peer's update, in packet 5
    assert_eq!(open(&mut k, 1, 5), None);
    k
}

#[test]
fn an_ack_of_another_packet_of_the_phase_lets_the_peer_update_again() {
    let mut k = updated();
    // The connection dropped packet 5 and recorded packet 6.
    assert_eq!(open(&mut k, 1, 6), None);
    ack(&mut k, 6);
    assert_eq!(open(&mut k, 2, 7), None);
}

#[test]
fn an_ack_of_a_reordered_packet_below_the_trigger_counts() {
    let mut k = updated();
    assert_eq!(open(&mut k, 1, 4), None);
    ack(&mut k, 4);
    assert_eq!(open(&mut k, 2, 7), None);
}

#[test]
fn an_ack_of_the_phase_before_does_not() {
    let mut k = updated();
    ack(&mut k, 1);
    assert_eq!(open(&mut k, 2, 7), Some(KEY_UPDATE_ERROR));
}

#[test]
fn an_update_below_a_packet_of_the_phase_before_is_refused() {
    let mut k = KeyPhase::new(phase(0), phase(1));
    assert_eq!(open(&mut k, 0, 20), None);
    assert_eq!(open(&mut k, 1, 10), Some(KEY_UPDATE_ERROR));
    assert!(!k.phase());
}

#[test]
fn a_current_packet_below_a_delayed_old_one_is_refused() {
    let mut k = updated();
    // packet 4 of phase 0, late, and then packet 3 of phase 1
    assert_eq!(open(&mut k, 0, 4), None);
    assert_eq!(open(&mut k, 1, 6), None);
    assert_eq!(open(&mut k, 1, 3), Some(KEY_UPDATE_ERROR));
}

#[test]
fn an_old_packet_below_an_older_one_is_refused() {
    let mut k = KeyPhase::new(phase(0), phase(1));
    assert_eq!(open(&mut k, 0, 4), None);
    assert_eq!(open(&mut k, 1, 6), None);
    ack(&mut k, 6);
    assert_eq!(open(&mut k, 2, 9), None);
    // phase 1's keys are the previous ones now: 7 is between, 3 is below phase 0's packet 4
    assert_eq!(open(&mut k, 1, 7), None);
    assert_eq!(open(&mut k, 1, 3), Some(KEY_UPDATE_ERROR));
}
