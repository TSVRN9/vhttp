//! Phase 4c Task 1: RFC 9001 §5.1-§5.2 Initial secrets and packet keys against Appendix A.1.
#[path = "../../crypto/tests/common/hkdf.rs"]
mod hkdf5869;
#[path = "../../quic/tests/common/mod.rs"]
mod qc;
use qc::{hex, A2, A2_CRYPTO, A3, A3_PAYLOAD, S1};
use quic::ack::AckFrame;
use quic::aead::KeyPair;
use quic::frame::Frame;
use quic::payload::PacketKind;
use quic::datagram::OutPacket;
use quic::protect::protect;
use tls::codes::*;
use hkdf5869::{hkdf_expand_label, hkdf_extract, hkdf_label};
use tls::label_block::{extract_1, label_1};
use quictls::keys::*;
use vstd::prelude::Tracked;

#[test]
fn a1_labels() {
    assert_eq!(hkdf_label(b"client in", &[], 32, Tracked::assume_new()), hex("00200f746c73313320636c69656e7420696e00"));
    assert_eq!(hkdf_label(b"server in", &[], 32, Tracked::assume_new()), hex("00200f746c7331332073657276657220696e00"));
    assert_eq!(hkdf_label(b"quic key", &[], 16, Tracked::assume_new()), hex("00100e746c7331332071756963206b657900"));
    assert_eq!(hkdf_label(b"quic iv", &[], 12, Tracked::assume_new()), hex("000c0d746c733133207175696320697600"));
    assert_eq!(hkdf_label(b"quic hp", &[], 16, Tracked::assume_new()), hex("00100d746c733133207175696320687000"));
}

#[test]
fn a1_secrets() {
    let init = extract_1(&INITIAL_SALT, &qc::S1, Tracked::assume_new()).0;
    assert_eq!(init, hkdf_extract(&INITIAL_SALT, &qc::S1));
    assert_eq!(init.to_vec(), hex("7db5df06e7a69e432496adedb00851923595221596ae2ae9fb8115c1e9ed0a44"));
    let c = label_1(&init, &LABEL_CLIENT_IN, 32, Tracked::assume_new()).0;
    assert_eq!(c.to_vec(), hex("c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea"));
    let s = label_1(&init, &LABEL_SERVER_IN, 32, Tracked::assume_new()).0;
    assert_eq!(s.to_vec(), hex("3c199828fd139efd216c155ad844cc81fb82fa8d7446fa7d78be803acdda951b"));
}

#[test]
fn a1_packet_keys() {
    let c: [u8; 32] = hex("c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea").try_into().unwrap();
    assert_eq!(packet_keys(&c, Tracked::assume_new()), qc::CLIENT);
}

#[test]
fn a1_keys() {
    let k = initial_keys(&S1, Tracked::assume_new());
    assert_eq!(k.rx, qc::CLIENT);
    assert_eq!(k.tx, qc::SERVER);
    assert_eq!(k.rx.key.to_vec(), hex("1f369613dd76d5467730efcbe3b1a22d"));
    assert_eq!(k.tx.hp.to_vec(), hex("c206b8d9b9f0f37644430b490eeaa314"));
}

#[test]
fn a2_a3_under_derived_keys() {
    let k: KeyPair = initial_keys(&S1, Tracked::assume_new());
    let a2 = OutPacket {
        kind: PacketKind::Initial,
        dcid: S1.to_vec(),
        scid: vec![],
        pn: 2,
        pn_len: 4,
        frames: vec![Frame::Crypto { offset: 0, data: A2_CRYPTO.to_vec() }],
        padding: 917,
        spin: false,
    };
    let mut out = Vec::new();
    protect(&a2, &k.rx, &mut out, Tracked::assume_new());
    assert_eq!(out, A2);
    let ack = AckFrame { largest: 0, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None };
    let a3 = OutPacket {
        kind: PacketKind::Initial,
        dcid: vec![],
        scid: hex("f067a5502a4262b5"),
        pn: 1,
        pn_len: 2,
        frames: vec![Frame::Ack(ack), Frame::Crypto { offset: 0, data: A3_PAYLOAD[9..].to_vec() }],
        padding: 0,
        spin: false,
    };
    let mut out = Vec::new();
    protect(&a3, &k.tx, &mut out, Tracked::assume_new());
    assert_eq!(out, A3);
}

#[test]
fn codes_agree() {
    assert_eq!(PROTOCOL_VIOLATION, quic::codes::PROTOCOL_VIOLATION);
    assert_eq!(CRYPTO_BUFFER_EXCEEDED, quic::codes::CRYPTO_BUFFER_EXCEEDED);
    assert_eq!(CRYPTO_ERROR_BASE, quic::codes::CRYPTO_ERROR_BASE);
    assert_eq!(H3_ALPN, quic::conn::H3_ALPN);
    for a in [
        ALERT_UNEXPECTED_MESSAGE,
        ALERT_ILLEGAL_PARAMETER,
        ALERT_DECODE_ERROR,
        ALERT_PROTOCOL_VERSION,
        ALERT_MISSING_EXTENSION,
        ALERT_HANDSHAKE_FAILURE,
        ALERT_DECRYPT_ERROR,
        ALERT_INTERNAL_ERROR,
        ALERT_NO_APPLICATION_PROTOCOL,
    ] {
        assert!((CRYPTO_ERROR_BASE..=CRYPTO_ERROR_BASE + 0xff).contains(&a));
    }
}

#[test]
fn any_dcid() {
    assert!(initial_keys(&[0x83; 8], Tracked::assume_new()) != initial_keys(&S1, Tracked::assume_new()));
    initial_keys(&[0u8; 20], Tracked::assume_new());
    initial_keys(&[], Tracked::assume_new());
}

/// RFC 9001 Appendix A.5: the key update's next secret (`next_secret`'s label and derivation).
#[test]
fn a5_next_secret() {
    let s = hex("9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b");
    let s: [u8; 32] = s.try_into().unwrap();
    let ku = label_1(&s, &LABEL_QUIC_KU, 32, Tracked::assume_new()).0;
    assert_eq!(ku[..], hkdf_expand_label(&s, &LABEL_QUIC_KU, &[], 32)[..]);
    assert_eq!(ku.to_vec(), hex("1223504755036d556342ee9361d253421a826c9ecdf3c7148684b36b714881f9"));
}
