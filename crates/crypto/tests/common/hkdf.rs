//! RFC 5869 §2.2-2.3 and RFC 8446 §7.1 written out over the shipped HMAC, for lengths the server never asks for. The vectors
//! run through these; the fixed blocks that ship (`tls::label_block`) are compared with them.
#![allow(dead_code)]
use crypto::hmac::hmac_sha256;
use vstd::prelude::Tracked;

/// `spec_hkdf_extract`: HMAC-Hash(salt, IKM).
pub fn hkdf_extract(salt: &[u8], ikm: &[u8]) -> [u8; 32] {
    hmac_sha256(salt, ikm, Tracked::assume_new())
}

/// `spec_hkdf_expand`: the first `len` octets of T(1) | T(2) | .., T(i) = HMAC-Hash(PRK, T(i-1) | info | i).
pub fn hkdf_expand(prk: &[u8], info: &[u8], len: usize) -> Vec<u8> {
    let (mut out, mut t) = (vec![], vec![]);
    for i in 1..=len.div_ceil(32) {
        t = hmac_sha256(prk, &[&t[..], info, &[u8::try_from(i).unwrap()]].concat(), Tracked::assume_new()).to_vec();
        out.extend_from_slice(&t);
    }
    out.truncate(len);
    out
}

/// `spec_hkdf_label`: struct { uint16 length; opaque label<7..255> = "tls13 " + Label; opaque context<0..255>; }.
pub fn hkdf_label(label: &[u8], context: &[u8], len: u16) -> Vec<u8> {
    let l = [b"tls13 ", label].concat();
    [&len.to_be_bytes()[..], &[u8::try_from(l.len()).unwrap()], &l, &[u8::try_from(context.len()).unwrap()], context].concat()
}

/// `spec_hkdf_expand_label`.
pub fn hkdf_expand_label(secret: &[u8; 32], label: &[u8], context: &[u8], len: usize) -> Vec<u8> {
    hkdf_expand(secret, &hkdf_label(label, context, len as u16), len)
}
