use vstd::prelude::Tracked;
use quic::stateless::*;

fn hex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn dgram(first: u8, version: [u8; 4], dcid: &[u8], scid: &[u8], len: usize) -> Vec<u8> {
    let mut b = vec![first];
    b.extend(version);
    b.push(dcid.len() as u8);
    b.extend(dcid);
    b.push(scid.len() as u8);
    b.extend(scid);
    b.resize(len, 0);
    b
}

#[test]
fn vn_response() {
    let b = dgram(0xc0, [0x1a, 0x2a, 0x3a, 0x4a], &hex("0001020304050607"), &hex("0a0b0c0d"), 1200);
    assert_eq!(
        version_negotiation(&b, vstd::prelude::Tracked::assume_new()).0,
        Some(hex("c000000000040a0b0c0d08000102030405060700000001"))
    );
}

#[test]
fn vn_cid_lengths() {
    for n in [21usize, 255] {
        let dcid = vec![7u8; n];
        let b = dgram(0xc0, [0x1a, 0x2a, 0x3a, 0x4a], &dcid, &[1, 2], 1200);
        let mut want = vec![0xc0, 0, 0, 0, 0, 2, 1, 2, n as u8];
        want.extend(&dcid);
        want.extend([0, 0, 0, 1]);
        assert_eq!(version_negotiation(&b, vstd::prelude::Tracked::assume_new()).0, Some(want));
    }
    let b = dgram(0xc0, [0, 0, 0, 1], &[7u8; 21], &[1, 2], 1200);
    assert_eq!(version_negotiation(&b, vstd::prelude::Tracked::assume_new()).0, None);
}

#[test]
fn vn_not_sent() {
    let v = [0x1a, 0x2a, 0x3a, 0x4a];
    let dcid = hex("0001020304050607");
    let scid = hex("0a0b0c0d");
    assert_eq!(version_negotiation(&dgram(0xc0, v, &dcid, &scid, 1199), vstd::prelude::Tracked::assume_new()).0, None);
    assert_eq!(version_negotiation(&dgram(0xc0, [0, 0, 0, 1], &dcid, &scid, 1200), vstd::prelude::Tracked::assume_new()).0, None);
    assert_eq!(version_negotiation(&dgram(0xc0, [0; 4], &dcid, &scid, 1200), vstd::prelude::Tracked::assume_new()).0, None);
    assert_eq!(version_negotiation(&vec![0x40; 1200], vstd::prelude::Tracked::assume_new()).0, None);
}

/// RFC 9000 §10.3: the reset for a short header datagram: its size, its first two bits, its random bits and its token.
#[test]
fn reset_answer() {
    let key: [u8; 16] = std::array::from_fn(|i| i as u8);
    let rand: Vec<u8> = (0..96).map(|i| 0xa0 ^ i).collect();
    let k = ResetKey::new(&key);
    let cid = [0xc1u8, 2, 3, 4, 5, 6, 7, 8];
    // printf '\xc1\x02\x03\x04\x05\x06\x07\x08' | openssl dgst -sha256 -mac hmac -macopt hexkey:000102030405060708090a0b0c0d0e0f
    let token = hex("32f8460da52a20fb475c4a4aa27ac979");
    assert_eq!(token, reset_token(&key, &cid).0);
    for (n, want) in [(22, 21), (23, 22), (43, 42), (44, 43), (129, 43), (1200, 43), (65535, 43)] {
        let mut d = vec![0x55u8; n];
        d[1..9].copy_from_slice(&cid);
        let r = k.answer(&d, &rand).0.unwrap_or_else(|| panic!("no reset for {n} bytes"));
        assert_eq!(r.len(), want);
        assert_eq!(r[0], rand[0] & 0x3f | 0x40);
        assert_eq!(r[1..want - 16], rand[1..want - 16]);
        assert_eq!(r[want - 16..], token);
    }
}

/// None for a datagram too small to answer with a smaller reset, a long header, or no fixed bit.
#[test]
fn reset_not_sent() {
    let k = ResetKey::new(&[7; 16]);
    let rand = [0x33u8; 96];
    for n in 0..=21 {
        assert_eq!(k.answer(&vec![0x40u8; n], &rand).0, None, "{n} bytes");
    }
    for first in [0x80u8, 0xc0, 0xe1, 0xff, 0x00, 0x3f] {
        let mut d = vec![0x11u8; 100];
        d[0] = first;
        assert_eq!(k.answer(&d, &rand).0, None, "first byte {first:#x}");
    }
}
