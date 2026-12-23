use crypto::hkdf::hkdf_extract;
use crypto::hmac::hmac_sha256;
use crypto::hmac_fix::hmac_pub;

fn h(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

#[test]
fn rfc4231_hmac() {
    assert_eq!(
        hmac_sha256(&[0x0b; 20], b"Hi There").to_vec(),
        h("b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7")
    );
    assert_eq!(
        hmac_sha256(b"Jefe", b"what do ya want for nothing?").to_vec(),
        h("5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
    );
    assert_eq!(
        hmac_sha256(&[0xaa; 131], b"Test Using Larger Than Block-Size Key - Hash Key First").to_vec(),
        h("60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54")
    );
}

#[test]
fn rfc5869_hkdf() {
    let ikm = [0x0b; 22];
    let prk = hkdf_extract(&h("000102030405060708090a0b0c"), &ikm);
    assert_eq!(prk.to_vec(), h("077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"));
    let prk = hkdf_extract(&[], &ikm);
    assert_eq!(prk.to_vec(), h("19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"));
    assert_eq!(hkdf_extract(&[0u8; 32], &ikm), prk);
}

fn pattern(len: usize, seed: usize) -> Vec<u8> {
    (0..len).map(|i| (i * 31 + seed) as u8).collect()
}

#[test]
fn hmac_matches_rustcrypto() {
    use hmac::Mac;
    for klen in 0..=130 {
        let key = pattern(klen, 7);
        for mlen in [0, 1, 55, 56, 63, 64, 65, 119, 120, 300] {
            let msg = pattern(mlen, 3);
            let mut m = <hmac::Hmac<sha2::Sha256> as hmac::KeyInit>::new_from_slice(&key).unwrap();
            m.update(&msg);
            let want: [u8; 32] = m.finalize().into_bytes().into();
            assert_eq!(hmac_sha256(&key, &msg), want, "key {klen} msg {mlen}");
        }
    }
}

#[test]
fn hkdf_matches_rustcrypto() {
    let ikm = pattern(22, 11);
    for slen in 0..=130 {
        let salt = pattern(slen, 5);
        let want: [u8; 32] = hkdf::Hkdf::<sha2::Sha256>::extract(Some(&salt), &ikm).0.into();
        assert_eq!(hkdf_extract(&salt, &ikm), want, "salt {slen}");
    }
}

/// Every length it takes, one block and two, against the general HMAC; 46 and 62 octets of this pattern under the key
/// 00..1f are its selftest vectors.
#[test]
fn hmac_pub_matches() {
    let key: [u8; 32] = core::array::from_fn(|i| i as u8);
    for n in 0..=119usize {
        let m: Vec<u8> = (0..n).map(|i| (i * 31 + 7) as u8).collect();
        assert_eq!(hmac_pub(&key, &m).0, hmac_sha256(&key, &m), "{n}");
    }
}
