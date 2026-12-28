//! scripts/ct-leak.sh's harness (mem-binary-ct): runs crypto's secret entry points, linked against the shipped build's
//! own object code, under valgrind's memcheck with every secret input marked undefined. memcheck then reports each
//! conditional jump, conditional move and address that depends on a secret, in the machine code that runs.
//!
//! What a clean run says: for the public inputs run here, no jump or address was chosen by the marked bytes, so every
//! secret of the same public shape takes the same path. It says nothing of public shapes not run, or of instructions
//! whose time depends on their operands (division, P-CPU).
//!
//! `ct-memcheck` runs the entry points; `ct-memcheck leak` leaks on purpose, so the script knows the marks took.
use std::hint::black_box;

/// VALGRIND_MAKE_MEM_UNDEFINED (memcheck.h, x86-64): outside valgrind the sequence does nothing.
fn secret(b: &mut [u8]) {
    let args: [u64; 6] = [0x4d43_0001, b.as_mut_ptr() as u64, b.len() as u64, 0, 0, 0];
    // SAFETY: the client request reads `args` and changes memcheck's shadow of `b` only; the four rotations of rdi
    // total 128 bits and the exchange is of rbx with itself.
    unsafe {
        std::arch::asm!("rol rdi, 3", "rol rdi, 13", "rol rdi, 61", "rol rdi, 51", "xchg rbx, rbx",
            in("rax") args.as_ptr(), inout("rdx") 0u64 => _, options(nostack));
    }
}

/// `n` bytes, marked secret. Their values only choose which path a leak would take.
fn key(n: usize, seed: u8) -> Vec<u8> {
    let mut v: Vec<u8> = (0..n).map(|i| (i as u8).wrapping_mul(31).wrapping_add(seed)).collect();
    secret(&mut v);
    v
}

fn open(n: usize, seed: u8) -> Vec<u8> {
    (0..n).map(|i| (i as u8).wrapping_mul(17).wrapping_add(seed)).collect()
}

fn hex(src: &str, name: &str) -> Vec<u8> {
    let at = src.find(&format!("const {name}: &str = \"")).expect("the vector");
    let s = &src[at..];
    let s = &s[s.find('"').unwrap() + 1..];
    let s = &s[..s.find('"').unwrap()];
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("leak") {
        let k = key(16, 1);
        let t = black_box([7u8; 256]);
        if black_box(&k)[0] == 3 {
            black_box(1);
        }
        black_box(black_box(&t)[black_box(&k)[1] as usize]);
        return;
    }
    let nonce = open(12, 3);
    // lengths on each side of the AES and SHA-256 block boundaries
    for n in [0usize, 1, 15, 16, 17, 55, 56, 63, 64, 65, 200] {
        let k16 = key(16, 5);
        let msg = key(n, 9);
        let aad = open(n % 40, 11);
        black_box(crypto::sha256::sha256(&msg));
        black_box(crypto::hmac::hmac_sha256(&key(32, 13), &msg));
        black_box(crypto::hmac::hmac_sha256(&key(n, 14), &msg));
        black_box(crypto::hkdf::hkdf_extract(&open(n, 15), &msg));
        black_box(crypto::hkdf::hkdf_expand(&key(32, 16), &open(n, 17), n + 1));
        let sealed = crypto::gcm::aes128_gcm_seal(&k16, &nonce, &aad, &msg);
        black_box(&sealed);
        // the right tag and a wrong one: accept and reject are the same path up to the declassified bit
        let mut ct = crypto::gcm::aes128_gcm_seal(&open(16, 5), &nonce, &aad, &open(n, 9));
        black_box(crypto::gcm::aes128_gcm_open(&k16, &nonce, &aad, &ct));
        black_box(crypto::gcm::aes128_gcm_open(&open(16, 5), &nonce, &aad, &ct));
        if let Some(b) = ct.last_mut() {
            *b ^= 1;
        }
        black_box(crypto::gcm::aes128_gcm_open(&open(16, 5), &nonce, &aad, &ct));
    }
    // the packet-number-length selection: `d` is the secret (RFC 9001 §9.5)
    for d in 0u8..4 {
        let mut s = [d];
        secret(&mut s);
        let w = key(64, 21);
        black_box(crypto::gcm_sel::aes128_gcm_seal_sel(&key(16, 22), &nonce, &w, 5, s[0]));
        black_box(crypto::gcm_sel::aes128_gcm_open_sel(&key(16, 22), &nonce, &open(80, 23), 5, s[0]));
    }
    let k16 = key(16, 25);
    black_box(crypto::aes::aes128_encrypt_block(&k16, &key(16, 26)));
    let mut a = [0u8; 16];
    a.copy_from_slice(&key(16, 27));
    let mut b = [0u8; 16];
    b.copy_from_slice(&key(16, 28));
    black_box(crypto::siphash::siphash24_16(&a, &b));
    black_box(crypto::siphash::token_key(&a, &b));
    // P-256: scalars of several values, one of them out of range (n <= d)
    let peer = crypto::p256::p256_public_key(&open(32, 2)).0.expect("a public key");
    for seed in [1u8, 77, 200] {
        let d = key(32, seed);
        black_box(&crypto::p256::p256_public_key(&d));
        black_box(&crypto::p256::p256_ecdh(&d, &peer));
        black_box(&crypto::ecdsa::p256_ecdsa_sign(&d, &open(40, seed)));
    }
    let mut over = vec![0xffu8; 32];
    secret(&mut over);
    black_box(&crypto::p256::p256_public_key(&over));
    black_box(&crypto::ecdsa::p256_ecdsa_sign(&over, &open(40, 1)));
    // RSA-2048: d secret; n public, p and q are not read by signing
    let src = include_str!("../../crates/crypto/tests/alloc_cost.rs");
    let mut key2048 = crypto::rsa::RsaPrivateKey { n: hex(src, "N2048"), e: vec![1, 0, 1], d: hex(src, "D2048"), p: vec![], q: vec![] };
    secret(&mut key2048.d);
    black_box(&crypto::rsa::rsa_pss_sha256_sign(&key2048, &open(40, 4), &open(32, 6)));
}
