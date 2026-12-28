//! The CT roots of packet protection (quic::pkt_ct) and the reset-token scan: the values the selftest vectors of
//! tools/ct-driver/selftest.txt pin, checked against the compiled fns.
mod common;
use common::*;
use quic::aead::PacketKeys;
use quic::cid::reset_scan;
use quic::pkt_ct::*;

#[test]
fn seal_open_ct_vectors() {
    let pkt = seal_ct(&CLIENT, 2, 2, &[0x40, 0xaa], &[0x01], 22, vstd::prelude::Tracked::assume_new()).0;
    assert_eq!(pkt, hex("47aa29a9d6b15579df8a2bf1561cac87ed0d5585ea2d"));
    let (pn, b0, pt) = open_ct(&pkt, 2, &CLIENT, Some(1), vstd::prelude::Tracked::assume_new()).0.unwrap();
    assert_eq!((pn, b0, pt), (2, 0x41, vec![1, 0, 0]));
    let mut bad = pkt.clone();
    bad[21] ^= 1;
    assert!(open_ct(&bad, 2, &CLIENT, Some(1), vstd::prelude::Tracked::assume_new()).0.is_none());
}

#[test]
fn seal_open_ct_every_pn_len() {
    for n in 1..=4u8 {
        let pkt = seal_ct(&SERVER, 0x1234_5678, n, &[0x40, 1, 2, 3], &[0x01, 0x02], 40, vstd::prelude::Tracked::assume_new()).0;
        assert_eq!(pkt.len(), 40);
        let (pn, b0, pt) = open_ct(&pkt, 4, &SERVER, Some(0x1234_5677), vstd::prelude::Tracked::assume_new()).0.unwrap();
        assert_eq!((pn, b0 & 3), (0x1234_5678, n - 1));
        let mut want = vec![1, 2];
        want.resize(40 - 4 - n as usize - 16, 0);
        want.resize(want.len() + n as usize - 1, 0);
        assert_eq!(pt, want);
    }
}

/// `open_sel_ct`: phase 0's keys CLIENT's, the next ones SERVER's and the previous ones CLIENT's with key and iv bytes
/// flipped, all under CLIENT's header protection key; packets of phase 1 name the next keys, or the previous ones below `lim`,
/// the first number opened in the phase.
#[test]
fn open_sel_ct_vectors() {
    let next = PacketKeys { hp: CLIENT.hp, ..SERVER };
    let prev = PacketKeys { key: CLIENT.key.map(|b| !b), iv: CLIENT.iv.map(|b| !b), hp: CLIENT.hp };
    let seal = |k: &PacketKeys, b0: u8| seal_ct(k, 2, 2, &[b0, 0xaa], &[0x01], 22, vstd::prelude::Tracked::assume_new()).0;
    let open = |pkt: &[u8], phase: bool, lim: u64| open_sel_ct(pkt, 2, Some(1), &CLIENT, &next, &prev, true, phase, lim, true, vstd::prelude::Tracked::assume_new()).0;
    let (cur0, next1, prev1) = (seal(&CLIENT, 0x40), seal(&next, 0x44), seal(&prev, 0x44));
    assert_eq!(cur0, hex("47aa29a9d6b15579df8a2bf1561cac87ed0d5585ea2d"));
    assert_eq!(next1, hex("58aaeadc3eba59fdd43860794382e73597a4a526920b"));
    assert_eq!(prev1, hex("49aa27b33e1f192ad683341e5850a819ae13a0798171"));
    let pt = vec![1, 0, 0];
    assert_eq!(open(&cur0, false, 0), Some((2, 0x41, pt.clone(), 0)));
    assert_eq!(open(&cur0, false, u64::MAX), Some((2, 0x41, pt.clone(), 0)));
    assert_eq!(open(&next1, false, 0), Some((2, 0x45, pt.clone(), 1)));
    assert_eq!(open(&next1, false, 2), Some((2, 0x45, pt.clone(), 1)));
    assert_eq!(open(&prev1, false, 3), Some((2, 0x45, pt.clone(), 2)));
    assert_eq!(open(&prev1, false, u64::MAX), Some((2, 0x45, pt, 2)));
    // the keys named are not the ones it was sealed with
    assert_eq!(open(&next1, false, 3), None);
    assert_eq!(open(&prev1, false, 2), None);
    assert_eq!(open(&next1, true, 0), None);
    assert_eq!(open(&cur0, true, 0), None);
}

#[test]
fn select_ct_vectors() {
    let pkt = seal_ct(&CLIENT, 2, 2, &[0x40, 0xaa], &[0x01], 22, vstd::prelude::Tracked::assume_new()).0;
    let prev = PacketKeys { key: std::array::from_fn(|i| i as u8), iv: std::array::from_fn(|i| 16 + i as u8), hp: [7; 16] };
    let with_hp = |k: PacketKeys| PacketKeys { hp: CLIENT.hp, ..k };
    // (previous keys held, phase, first number opened in it) and the keys named
    for (held, phase, first, code, want) in [
        (true, false, None, 0, CLIENT),
        (true, true, Some(3), 2, with_hp(prev)),
        (true, true, None, 2, with_hp(prev)),
        (true, true, Some(2), 1, with_hp(SERVER)),
        (true, true, Some(1), 1, with_hp(SERVER)),
        (false, true, None, 1, with_hp(SERVER)),
        (false, true, Some(3), 1, with_hp(SERVER)),
    ] {
        let r = select_ct(&pkt, 2, Some(1), &CLIENT, &SERVER, &prev, held, phase, first.unwrap_or(0), first.is_some(), vstd::prelude::Tracked::assume_new());
        assert_eq!(r.0, code);
        assert!(r.1 == want);
    }
}

#[test]
fn reset_scan_vectors() {
    let t1 = hex("00112233445566778899aabbccddeeff");
    let t2 = hex("0f0e0d0c0b0a09080706050403020100");
    let toks = [t1.clone(), t2.clone()].concat();
    assert!(reset_scan(&toks, &[0, 1], &t2.clone().try_into().unwrap()));
    assert!(!reset_scan(&toks, &[0, 1], &t1.try_into().unwrap()));
}
