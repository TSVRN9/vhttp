//! What the loader leaves in freed memory: an allocator that reads each block as it is freed and counts those that still
//! hold a part of the signing key. Verus cannot say this of a buffer std empties by itself (`Vec::split_off`, a push that
//! grows): the old block has no view (docs/rca/2026-12-23-key-file-on-refusal.md). A sanity check, not the proof: what closes the
//! class is that a key's octets sit in buffers of their own (`tls::config::SigningKey`).
use loader::load::{load, LoadErr, Loaded};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use vstd::prelude::Tracked;

const CERT: &[u8] = include_bytes!("../../os/tests/data/cert.pem");
const KEY: &[u8] = include_bytes!("../../os/tests/data/key.pem");
// KEY, `openssl req -new -x509 -key key.pem -subj /CN=localhost -days 3650`: no subjectAltName
const NOSAN: &[u8] = include_bytes!("data/p256-nosan-cert.pem");
const RSA_CERT: &[u8] = include_bytes!("data/rsa-cert.pem");
const RSA_NOSAN: &[u8] = include_bytes!("data/rsa-nosan-cert.pem");
const RSA_KEY: &[u8] = include_bytes!("data/rsa-key.pem");

/// The one freed block that holds RSA's d after its checks: an integer of theirs (`load::big`, `load::fixw`), as are all
/// that hold p and q, which TRUSTED.md lists as not zeroised (row sc-wipe-rsa-ints).
const RSA_D: usize = 1;

thread_local! {
    /// 16 octets of each secret (P-256 d; RSA d, p, q), and the freed blocks that held one.
    static NEEDLES: Cell<[[u8; 16]; 4]> = const { Cell::new([[0; 16]; 4]) };
    static ARMED: Cell<bool> = const { Cell::new(false) };
    static HITS: Cell<[usize; 4]> = const { Cell::new([0; 4]) };
}

struct Scanning;

unsafe fn scan(p: *mut u8, l: Layout) {
    if !ARMED.try_with(|a| a.get()).unwrap_or(false) {
        return;
    }
    let needles = NEEDLES.with(|n| n.get());
    let at = |i: usize| unsafe { p.add(i).read_volatile() };
    let mut hits = HITS.with(|h| h.get());
    for (n, hit) in needles.iter().zip(&mut hits) {
        *hit += (0..(l.size() + 1).saturating_sub(16)).any(|i| (0..16).all(|j| at(i + j) == n[j])) as usize;
    }
    HITS.with(|h| h.set(hits));
}

unsafe impl GlobalAlloc for Scanning {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        // zeroed, so that no block is read before it was written, or counted for what its last owner left
        System.alloc_zeroed(l)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        scan(p, l);
        System.dealloc(p, l)
    }
    // `realloc` is the trait's own: alloc, copy, dealloc, so a block that grows is read too
}

#[global_allocator]
static ALLOC: Scanning = Scanning;

/// The first PEM block's DER.
fn der(pem: &[u8]) -> Vec<u8> {
    let text = std::str::from_utf8(pem).unwrap();
    let b64: Vec<u8> = text.lines().skip(1).take_while(|l| !l.starts_with("-----")).flat_map(|l| l.bytes()).filter(|&c| c != b'=').collect();
    let six = |c: u8| b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".iter().position(|&x| x == c).unwrap() as u32;
    b64.chunks(4).flat_map(|g| {
        let v = g.iter().fold(0, |v, &c| v << 6 | six(c)) << (6 * (4 - g.len()));
        v.to_be_bytes()[1..g.len()].to_vec()
    }).collect()
}

/// 16 octets, from the fifth on, of the content of each element with this tag and length octets.
fn after(d: &[u8], head: &[u8]) -> Vec<[u8; 16]> {
    d.windows(head.len()).enumerate().filter(|(_, w)| *w == head).map(|(i, _)| d[i + head.len() + 4..][..16].try_into().unwrap()).collect()
}

/// `load`'s answer, and how many blocks it freed with a part of the key in them.
fn run(cert: &[u8], key: &[u8]) -> (Result<Loaded, LoadErr>, [usize; 4]) {
    let argv: Vec<Vec<u8>> = ["--cert", "c.pem", "--key", "k.pem"].iter().map(|a| a.as_bytes().to_vec()).collect();
    let p256 = after(&der(KEY), &[0x04, 0x20]);
    let rsa = der(RSA_KEY);
    // n and d are 256 octets (n with a leading zero), p and q 128 (with one)
    let (d, pq) = (after(&rsa, &[0x02, 0x82, 0x01, 0x00]), after(&rsa, &[0x02, 0x81, 0x81]));
    NEEDLES.with(|n| n.set([p256[0], d[0], pq[0], pq[1]]));
    HITS.with(|h| h.set([0; 4]));
    ARMED.with(|a| a.set(true));
    let r = load(&argv, cert, key, Tracked::assume_new(), Tracked::assume_new()).0;
    ARMED.with(|a| a.set(false));
    (r, HITS.with(|h| h.get()))
}

/// The blocks freed with a part of the key in them when `x` is dropped.
fn dropped<T>(x: T) -> [usize; 4] {
    HITS.with(|h| h.set([0; 4]));
    ARMED.with(|a| a.set(true));
    drop(x);
    ARMED.with(|a| a.set(false));
    HITS.with(|h| h.get())
}

#[test]
fn a_start_frees_no_key() {
    let (r, n) = run(CERT, KEY);
    assert_eq!(n, [0; 4], "P-256");
    // the scan sees what it looks for: the configuration holds the key, in one buffer (P-256) or three (RSA)
    assert_eq!(dropped(r.unwrap_or_else(|_| panic!("refused"))), [1, 0, 0, 0]);
    let (r, n) = run(RSA_CERT, RSA_KEY);
    assert_eq!(n[1], RSA_D, "RSA");
    assert_eq!(dropped(r.unwrap_or_else(|_| panic!("refused"))), [0, 1, 1, 1]);
}

#[test]
fn a_refusal_frees_no_key() {
    let mut both = KEY.to_vec();
    let at = RSA_KEY.windows(14).position(|w| w == b"-----BEGIN RSA").unwrap();
    both.extend_from_slice(&RSA_KEY[at..]);
    // an RSA key certificate with one octet of its text changed
    let mut bad = RSA_KEY.to_vec();
    let x = at + 200;
    bad[x] = if bad[x] == b'A' { b'B' } else { b'A' };
    // a self-signed certificate is its own issuer: a chain of it past MAX_CERT_CHAIN
    let long = CERT.repeat(0x1_0000 / der(CERT).len() + 1);
    let cases: [(&str, &[u8], &[u8], fn(&LoadErr) -> bool); 9] = [
        ("no name", NOSAN, KEY, |e| matches!(e, LoadErr::CertName)),
        ("no name, RSA", RSA_NOSAN, RSA_KEY, |e| matches!(e, LoadErr::CertName)),
        ("too long", &long, KEY, |e| matches!(e, LoadErr::ChainSize)),
        ("another's certificate", RSA_CERT, KEY, |e| matches!(e, LoadErr::CertKeyMismatch)),
        ("another's certificate, RSA", CERT, RSA_KEY, |e| matches!(e, LoadErr::CertKeyMismatch)),
        ("a certificate block too many", CERT, &both, |e| matches!(e, LoadErr::KeyFile)),
        ("no key certificate", RSA_CERT, &RSA_KEY[..at], |e| matches!(e, LoadErr::KeyFile)),
        ("a bad key certificate", RSA_CERT, &bad, |e| matches!(e, LoadErr::RsaKey | LoadErr::RsaPrimality)),
        ("no key", CERT, CERT, |e| matches!(e, LoadErr::KeyFile)),
    ];
    for (name, cert, key, want) in cases {
        let (r, n) = run(cert, key);
        assert!(r.as_ref().is_err_and(want), "{name}: another answer");
        assert_eq!(n[0], 0, "{name}: a freed block holds a part of the key");
        assert!(n[1] <= RSA_D, "{name}: {} freed blocks hold a part of d", n[1]);
    }
}
