// tls::transcript::Sha256Stream against crypto::sha256::sha256 of the same prefix.
use crypto::sha256::{sha256, sha256_block, SHA256_H0};
use tls::transcript::Sha256Stream;
use vstd::prelude::Tracked;

fn xorshift(x: &mut u64) -> u64 {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    *x
}

fn data(len: usize, seed: u64) -> Vec<u8> {
    let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    (0..len).map(|_| xorshift(&mut x) as u8).collect()
}

fn snap(s: &Sha256Stream) -> [u8; 32] {
    s.snapshot_b(Tracked::assume_new())
}

// FIPS 180-4 "abc": one padded block, so one compression of H0 gives the digest's words (the
// tools/ct-driver/selftest.txt vector for the sha256_block CT root).
#[test]
fn sha256_block_abc() {
    let mut block = [0u8; 64];
    block[..3].copy_from_slice(b"abc");
    block[3] = 0x80;
    block[63] = 0x18;
    let mut h = SHA256_H0;
    sha256_block(&mut h, &block, Tracked::assume_new());
    assert_eq!(
        h,
        [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]
    );
}

// Review Focus 4 (F20): every length 0..200, both in one absorb and byte by byte with a snapshot
// after each byte (the one/two-block padding boundary at 55/56 and the block edges at 64, 128).
#[test]
fn every_length_0_to_200() {
    let m = data(200, 7);
    let mut bytewise = Sha256Stream::new();
    assert_eq!(snap(&bytewise), sha256(&[], Tracked::assume_new()));
    for len in 0..200 {
        let mut whole = Sha256Stream::new();
        let _ = whole.absorb_b(&m[..len], Tracked::assume_new());
        assert_eq!(snap(&whole), sha256(&m[..len], Tracked::assume_new()), "one absorb, len {len}");
        let _ = bytewise.absorb_b(&m[len..len + 1], Tracked::assume_new());
        assert_eq!(snap(&bytewise), sha256(&m[..len + 1], Tracked::assume_new()), "bytewise, len {}", len + 1);
        // the same prefix in seeded random chunks (empty ones included)
        for seed in 1..=4u64 {
            let mut x = seed * 1000 + len as u64;
            let mut cut = Sha256Stream::new();
            let mut at = 0;
            while at < len {
                let k = ((xorshift(&mut x) % 80) as usize).min(len - at);
                let _ = cut.absorb_b(&m[at..at + k], Tracked::assume_new());
                at += k;
            }
            assert_eq!(snap(&cut), sha256(&m[..len], Tracked::assume_new()), "random chunks, len {len}, seed {seed}");
        }
    }
}

// Seeded random inputs at random splits (empty chunks included), a snapshot after each chunk.
#[test]
fn random_splits() {
    for seed in 1..=32u64 {
        let mut x = seed;
        let total = (xorshift(&mut x) % 1200) as usize;
        let m = data(total, seed + 100);
        let mut s = Sha256Stream::new();
        let mut at = 0;
        while at < total {
            let k = ((xorshift(&mut x) % 150) as usize).min(total - at);
            let _ = s.absorb_b(&m[at..at + k], Tracked::assume_new());
            at += k;
            assert_eq!(snap(&s), sha256(&m[..at], Tracked::assume_new()), "seed {seed}, prefix {at}");
        }
    }
}

// A snapshot leaves the stream as it was: later absorbs give what they give without it.
#[test]
fn snapshot_leaves_later_absorbs_unchanged() {
    let m = data(300, 3);
    for cut in [0, 1, 55, 56, 63, 64, 65, 127, 128, 200, 300] {
        let mut a = Sha256Stream::new();
        let mut b = Sha256Stream::new();
        let _ = a.absorb_b(&m[..cut], Tracked::assume_new());
        let _ = b.absorb_b(&m[..cut], Tracked::assume_new());
        for _ in 0..3 {
            let _ = snap(&a);
        }
        let _ = a.absorb_b(&m[cut..], Tracked::assume_new());
        let _ = b.absorb_b(&m[cut..], Tracked::assume_new());
        assert_eq!(snap(&a), snap(&b), "cut {cut}");
        assert_eq!(snap(&a), sha256(&m, Tracked::assume_new()), "cut {cut}");
    }
}
