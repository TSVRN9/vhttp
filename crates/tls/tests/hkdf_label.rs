use crypto::sha256::sha256;
use tls::codes::*;
use tls::label_block::{label_1, label_ctx};

fn hex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn s32(s: &str) -> [u8; 32] {
    hex(s).try_into().unwrap()
}

/// RFC 8446 §7.1 HKDF-Expand-Label to at most 32 octets, written out over HMAC (RFC 5869 §2.3, T(1)).
fn expand_label(secret: &[u8; 32], label: &[u8], ctx: &[u8], len: u8) -> Vec<u8> {
    let msg = [&[0, len, 6 + label.len() as u8], &b"tls13 "[..], label, &[ctx.len() as u8], ctx, &[1]].concat();
    crypto::hmac::hmac_sha256(secret, &msg)[..len as usize].to_vec()
}

/// `label_1`'s and `label_ctx`'s fixed blocks at every length they take, and RFC 9001 A.1's client packet keys.
#[test]
fn label_blocks_are_expand_label() {
    let s = s32("3403e781e2af7b6508da28574f6e95a1abf162de83a97927c37672a4a0cef8a1");
    for ll in 1..=44usize {
        let label = vec![b'a' + (ll % 26) as u8; ll];
        for len in [1u8, 12, 16, 31, 32] {
            assert_eq!(label_1(&s, &label, len).0[..len as usize], expand_label(&s, &label, &[], len)[..]);
        }
        if ll <= 12 {
            let ctx = sha256(&label);
            assert_eq!(label_ctx(&s, &label, &ctx)[..], expand_label(&s, &label, &ctx, 32)[..]);
        }
    }
    let c = s32("c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea");
    assert_eq!(label_1(&c, b"quic key", 16).0[..16], hex("1f369613dd76d5467730efcbe3b1a22d")[..]);
    assert_eq!(label_1(&c, b"quic iv", 12).0[..12], hex("fa044b2f42a3fd3b46fb255c")[..]);
    assert_eq!(label_1(&c, b"quic hp", 16).0[..16], hex("9f50449e04a0e810283a1e9933adedd2")[..]);
}

#[test]
fn label_1_rfc8448_s5() {
    let s = s32("3403e781e2af7b6508da28574f6e95a1abf162de83a97927c37672a4a0cef8a1");
    assert_eq!(label_1(&s, b"key", 16).0[..16], hex("4646bfac1712c426cd78d8a24a8a6f6b")[..]);
    assert_eq!(label_1(&s, b"iv", 12).0[..12], hex("c7d395c08d62f297d13768ea")[..]);
    let c = s32("158aa7ab8855073582b41d674b4055cabcc534728f659314861b4e08e2011566");
    assert_eq!(label_1(&c, b"key", 16).0[..16], hex("2f1f918663d590e7421149a29d94b0b6")[..]);
    assert_eq!(label_1(&c, b"iv", 12).0[..12], hex("414d5485235e1a688793bd74")[..]);
}

#[test]
fn label_ctx_derived() {
    let s = s32("33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a");
    assert_eq!(label_ctx(&s, b"derived", &sha256(b"")), s32("6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba"));
}

#[test]
fn new_alert_sums() {
    assert_eq!(ALERT_HANDSHAKE_FAILURE, CRYPTO_ERROR_BASE + 40);
    assert_eq!(ALERT_DECRYPT_ERROR, CRYPTO_ERROR_BASE + 51);
    assert_eq!(ALERT_INTERNAL_ERROR, CRYPTO_ERROR_BASE + 80);
    assert_eq!(ALERT_NO_APPLICATION_PROTOCOL, CRYPTO_ERROR_BASE + 120);
}
