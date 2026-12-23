//! The CT roots of packet protection (quic::pkt_ct) and the reset-token scan: the values the selftest vectors of
//! tools/ct-driver/selftest.txt pin, checked against the compiled fns.
mod common;
use common::*;
use quic::cid::reset_scan;
use quic::pkt_ct::*;

#[test]
fn seal_open_ct_vectors() {
    let pkt = seal_ct(&CLIENT, 2, 2, &[0x40, 0xaa], &[0x01], 22).0;
    assert_eq!(pkt, hex("47aa29a9d6b15579df8a2bf1561cac87ed0d5585ea2d"));
    let (pn, b0, pt) = open_ct(&pkt, 2, &CLIENT, Some(1)).0.unwrap();
    assert_eq!((pn, b0, pt), (2, 0x41, vec![1, 0, 0]));
    let mut bad = pkt.clone();
    bad[21] ^= 1;
    assert!(open_ct(&bad, 2, &CLIENT, Some(1)).0.is_none());
}

#[test]
fn seal_open_ct_every_pn_len() {
    for n in 1..=4u8 {
        let pkt = seal_ct(&SERVER, 0x1234_5678, n, &[0x40, 1, 2, 3], &[0x01, 0x02], 40).0;
        assert_eq!(pkt.len(), 40);
        let (pn, b0, pt) = open_ct(&pkt, 4, &SERVER, Some(0x1234_5677)).0.unwrap();
        assert_eq!((pn, b0 & 3), (0x1234_5678, n - 1));
        let mut want = vec![1, 2];
        want.resize(40 - 4 - n as usize - 16, 0);
        want.resize(want.len() + n as usize - 1, 0);
        assert_eq!(pt, want);
    }
}

#[test]
fn reset_scan_vectors() {
    let t1 = hex("00112233445566778899aabbccddeeff");
    let t2 = hex("0f0e0d0c0b0a09080706050403020100");
    let mut toks = [0u8; 128];
    toks[..32].copy_from_slice(&[t1.clone(), t2.clone()].concat());
    let live = [0, 1, 0, 0, 0, 0, 0, 0];
    assert!(reset_scan(&toks, &live, &t2.clone().try_into().unwrap()));
    assert!(!reset_scan(&toks, &live, &t1.try_into().unwrap()));
}

// The `_into` roots' vectors (tools/ct-driver/selftest.txt): seal_ct_into's packet, its staging buffer u (the header
// with the pn length bits, pn 0002, the PING, the padding) and GCTR's buffer y (the 2 sealed bytes, then the keystream
// byte over the d = 1 zero); open_ct_into's plaintext, the unmasked packet and y, and on a bad tag the unmasked packet
// with out and y untouched.
#[test]
fn seal_open_ct_into_vectors() {
    let (mut out, mut u, mut y) = (vec![0u8; 22], vec![0u8; 6], vec![0u8; 3]);
    let _ = seal_ct_into(&CLIENT, 2, 2, &[0x40, 0xaa], &[0x01], 22, &mut out, &mut u, &mut y);
    assert_eq!((out.clone(), u, y), (hex("47aa29a9d6b15579df8a2bf1561cac87ed0d5585ea2d"), hex("41aa00020100"), hex("d6b189")));
    let (mut o2, mut u2, mut y2) = (vec![0u8; 3], vec![0u8; 22], vec![0u8; 3]);
    let r = open_ct_into(&out, 2, &CLIENT, Some(1), &mut o2, &mut u2, &mut y2).0;
    assert_eq!((r, o2, u2, y2), (Some((2, 0x41)), hex("010000"), hex("41aa0002d6b15579df8a2bf1561cac87ed0d5585ea2d"), hex("010089")));
    let mut bad = out.clone();
    bad[21] ^= 1;
    let (mut o3, mut u3, mut y3) = (vec![0u8; 3], vec![0u8; 22], vec![0u8; 3]);
    let r = open_ct_into(&bad, 2, &CLIENT, Some(1), &mut o3, &mut u3, &mut y3).0;
    assert_eq!((r, o3, u3, y3), (None, hex("000000"), hex("5caa97a9d6b15579df8a2bf1561cac87ed0d5585ea2c"), hex("000000")));
}
