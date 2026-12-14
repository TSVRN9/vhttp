//! SipHash-2-4 against the reference implementation's vectors (key 00..0f, message 00..0f: vectors.h entry 16).
use crypto::siphash::siphash24_16;

#[test]
fn reference_vector_16() {
    let mut key = [0u8; 16];
    let mut m = [0u8; 16];
    for i in 0..16 {
        key[i] = i as u8;
        m[i] = i as u8;
    }
    assert_eq!(siphash24_16(&key, &m).to_le_bytes(), [0xdb, 0x9b, 0xc2, 0x57, 0x7f, 0xcc, 0x2a, 0x3f]);
}

#[test]
fn key_matters() {
    let m = [7u8; 16];
    assert_ne!(siphash24_16(&[0u8; 16], &m), siphash24_16(&[1u8; 16], &m));
}

#[test]
fn token_key_vector() {
    let k: [u8; 16] = core::array::from_fn(|i| i as u8);
    // the selftest vector of tools/ct-driver/selftest.txt; the first word is reference_vector_16's
    assert_eq!(crypto::siphash::token_key(&k, &k), (0x3f2acc7f57c29bdb, 0xa140134e4eea6c7c, 0x42055035d5872d44));
}
