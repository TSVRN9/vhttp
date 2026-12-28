//! Admission (RFC 9000 §8.1.2, RFC 9001 §5.8): the Retry packet against RFC 9001 Appendix A.4's integrity tag, and the
//! token's binding to its key, address, lifetime and bytes.
use byteq::capvec::CapVec;
use quic::admission::{integrity_tag, RetryKey};
use quic::api::p10a::AdmissionApi;
use quic::api_spec::p10a::{Admission, Token};
use quic::header::{parse_long_header, Header};
use vstd::prelude::Tracked;

const ODCID: [u8; 8] = [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08];
const SCID: [u8; 8] = [0xf0, 0x67, 0xa5, 0x50, 0x2a, 0x42, 0x62, 0xb5];
const CLIENT: [u8; 5] = [1, 2, 3, 4, 5];
const ADDR: [u8; 19] = [7; 19];
const TTL: u64 = 10_000_000;

fn retry(k: &RetryKey, now: u64) -> Vec<u8> {
    retry_to(k, &ADDR, now)
}

fn retry_to(k: &RetryKey, addr: &[u8], now: u64) -> Vec<u8> {
    let mut out = CapVec::new(1 + 65 + CLIENT.len() + SCID.len() + ODCID.len() + addr.len()); // exactly `retry_packet_len` free
    out.push(0xaa);
    k.retry(&CLIENT, &SCID, &ODCID, addr, now, &mut out, Tracked::assume_new());
    let mut out = out.into_vec();
    assert_eq!(out.remove(0), 0xaa); // appended
    out
}

fn token(p: &[u8]) -> Vec<u8> {
    p[7 + CLIENT.len() + SCID.len()..p.len() - 16].to_vec()
}

fn decide(k: &RetryKey, hs: u64, live: u64, t: &[u8], a: &[u8], now: u64) -> (Admission, Token<Vec<u8>>) {
    k.decide(hs, live, 102, t, a, now, Tracked::assume_new())
}

/// What `t` from `a` is at `now`: the DCID of a valid token, or the kind of one that is not.
fn kind(k: &RetryKey, t: &[u8], a: &[u8], now: u64) -> Result<Vec<u8>, &'static str> {
    match decide(k, 0, 0, t, a, now).1 {
        Token::Valid(o) => Ok(o),
        Token::Stale => Err("stale"),
        Token::NotOurs => Err("not ours"),
    }
}

/// RFC 9001 Appendix A.4.
#[test]
fn rfc9001_a4_tag() {
    let mut w = vec![8];
    w.extend_from_slice(&ODCID);
    w.extend_from_slice(&[0xff, 0, 0, 0, 1, 0, 8]);
    w.extend_from_slice(&SCID);
    w.extend_from_slice(b"token");
    let want = [0x04, 0xa2, 0x65, 0xba, 0x2e, 0xff, 0x4d, 0x82, 0x90, 0x58, 0xfb, 0x3f, 0x0f, 0x24, 0x96, 0xba];
    assert_eq!(integrity_tag(&w, vstd::prelude::Tracked::assume_new()).0, want);
}

#[test]
fn retry_layout_and_size() {
    let p = retry(&RetryKey::new(&[9; 32]), 5);
    assert_eq!(p[..5], [0xf0, 0, 0, 0, 1]);
    assert_eq!(p[5] as usize, CLIENT.len());
    assert_eq!(p[6..11], CLIENT);
    assert_eq!(p[11], 8);
    assert_eq!(p[12..20], SCID);
    // Far under three times the 1200-byte Initial it answers (RFC 9000 §8.1).
    assert_eq!(p.len(), 7 + 5 + 8 + (8 + 1 + 8 + 1 + 19 + 32) + 16);
    // Our own parser reads no server packet of this type, and never answers one.
    assert!(!matches!(parse_long_header(&p, vstd::prelude::Tracked::assume_new()).0, Some(Header::Long { .. })));
}

#[test]
fn token_round_trip_and_refusals() {
    let k = RetryKey::new(&[9; 32]);
    let t = token(&retry(&k, 5));
    assert_eq!(kind(&k, &t, &ADDR, 5), Ok(ODCID.to_vec()));
    assert_eq!(kind(&k, &t, &ADDR, 5 + TTL - 1), Ok(ODCID.to_vec()));
    assert_eq!(kind(&k, &t, &ADDR, 5 + TTL), Err("stale")); // expired
    let mut other = ADDR;
    other[18] ^= 1;
    assert_eq!(kind(&k, &t, &other, 5), Err("stale"));
    assert_eq!(kind(&k, &t, &ADDR[..18], 5), Err("stale"));
    assert_eq!(kind(&RetryKey::new(&[8; 32]), &t, &ADDR, 5), Err("not ours"));
    for i in 0..t.len() {
        let mut u = t.clone();
        u[i] ^= 1;
        assert_eq!(kind(&k, &u, &ADDR, 5), Err("not ours"), "byte {i}");
        assert_eq!(kind(&k, &t[..i], &ADDR, 5), Err("not ours"), "length {i}");
    }
    let mut long = t.clone();
    long.push(0);
    assert_eq!(kind(&k, &long, &ADDR, 5), Err("not ours"));
}

/// The MAC fixes where the DCID ends and the address starts: moving bytes between them, with both length bytes made to
/// agree, gives no token of ours.
#[test]
fn token_bytes_do_not_move_into_the_address() {
    let k = RetryKey::new(&[9; 32]);
    let addr = [7u8; 7];
    let t = token(&retry_to(&k, &addr, 5));
    assert_eq!(kind(&k, &t, &addr, 5), Ok(ODCID.to_vec()));
    let mac = &t[t.len() - 32..];
    let forge = |o: &[u8], a: &[u8]| [&t[..8], &[o.len() as u8], o, &[a.len() as u8], a, mac].concat();
    assert_eq!(forge(&ODCID, &addr), t);
    for n in 1..=addr.len() {
        let (o, a) = ODCID.split_at(ODCID.len() - n);
        let a = [a, &addr[..]].concat();
        assert_eq!(kind(&k, &forge(o, &a), &a, 5), Err("not ours"), "{n} bytes cut");
        let (o, a) = ([&ODCID[..], &addr[..n]].concat(), &addr[n..]);
        assert_eq!(kind(&k, &forge(&o, a), a, 5), Err("not ours"), "{n} bytes moved");
    }
}

#[test]
fn decisions() {
    let k = RetryKey::new(&[9; 32]);
    let t = token(&retry(&k, 5));
    assert!(matches!(decide(&k, 7, 7, &[], &ADDR, 5).0, Admission::New));
    assert!(matches!(decide(&k, 8, 8, &[], &ADDR, 5).0, Admission::Retry));
    assert!(matches!(decide(&k, 8, 8, &[0; 60], &ADDR, 5).0, Admission::Retry));
    assert!(matches!(decide(&k, 8, 8, &t, &ADDR, 5).0, Admission::New));
    // Ours, expired or from another address: never another Retry, under load or not (RFC 9000 §8.1.2).
    for hs in [0, 8] {
        assert!(matches!(decide(&k, hs, 8, &t, &ADDR, 5 + TTL).0, Admission::Refuse));
        assert!(matches!(decide(&k, hs, 8, &t, &[8; 19], 5).0, Admission::Refuse));
    }
    assert!(matches!(decide(&k, 0, 102, &t, &ADDR, 5).0, Admission::Refuse));
}
