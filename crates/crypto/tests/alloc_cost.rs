//! 9b4 Task 7a: crypto's input-path buffers are exact. Under a per-thread counting allocator (the design of
//! crates/quic/tests/input_cost.rs), each call's allocations are deterministic: the exact list of requested sizes, no
//! `realloc`, and every returned buffer requested at exactly its output length.
use byteq::capvec::CapVec;
use crypto::ecdsa::{ecdsa_der_len, serialize_ecdsa_der, serialize_ecdsa_der_cap};
use crypto::gcm::{aes128_gcm_open, aes128_gcm_seal};
use crypto::hkdf::hkdf_expand;
use crypto::rsa::{rsa_pss_sha256_sign, RsaPrivateKey};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use vstd::prelude::Tracked;

struct Counting;

const LOG: usize = 32;

// while ON: the requested size of each alloc/alloc_zeroed (the first LOG of them), their count, the realloc count
thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static SIZES: Cell<[usize; LOG]> = const { Cell::new([0; LOG]) };
    static N: Cell<usize> = const { Cell::new(0) };
    static RE: Cell<usize> = const { Cell::new(0) };
}

fn note(size: usize) {
    let _ = ON.try_with(|on| {
        if on.get() {
            let n = N.with(|n| n.replace(n.get() + 1));
            if n < LOG {
                SIZES.with(|s| {
                    let mut v = s.get();
                    v[n] = size;
                    s.set(v)
                });
            }
        }
    });
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        note(l.size());
        System.alloc(l)
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        note(l.size());
        System.alloc_zeroed(l)
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        let _ = ON.try_with(|on| {
            if on.get() {
                RE.with(|r| r.set(r.get() + 1))
            }
        });
        System.realloc(p, l, n)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        System.dealloc(p, l)
    }
}

#[global_allocator]
static ALLOC: Counting = Counting;

/// Runs `f` under the counter: its result, the requested sizes in order, and asserts no realloc.
fn measure<R>(f: impl FnOnce() -> R) -> (R, Vec<usize>) {
    N.with(|n| n.set(0));
    RE.with(|r| r.set(0));
    ON.with(|o| o.set(true));
    let r = f();
    ON.with(|o| o.set(false));
    let n = N.with(|n| n.get());
    assert!(n <= LOG, "{n} allocations, more than the log holds");
    assert_eq!(RE.with(|r| r.get()), 0, "a realloc");
    (r, SIZES.with(|s| s.get())[..n].to_vec())
}

#[test]
fn hkdf_expand_exact() {
    let prk = [7u8; 32];
    for (il, len) in [(0, 0), (10, 1), (10, 32), (10, 33), (520, 100), (520, 8160)] {
        let info = vec![3u8; il];
        let (r, sizes) = measure(|| hkdf_expand(&prk, &info, len, Tracked::assume_new()));
        let want = if len == 0 { vec![] } else { vec![len, il + 33] };
        assert_eq!(sizes, want, "info {il} len {len}");
        assert_eq!((r.len(), r.capacity()), (len, len));
    }
}

#[test]
fn gcm_seal_open_exact() {
    let (key, nonce, aad) = ([1u8; 16], [2u8; 12], [3u8; 20]);
    for pl in [0, 1, 15, 16, 17, 1000] {
        let pt = vec![9u8; pl];
        let (ct, sizes) = measure(|| aes128_gcm_seal(&key, &nonce, &aad, &pt, Tracked::assume_new()));
        assert_eq!(sizes, vec![pl + 16], "seal {pl}");
        assert_eq!((ct.len(), ct.capacity()), (pl + 16, pl + 16));
        let (got, sizes) = measure(|| aes128_gcm_open(&key, &nonce, &aad, &ct, Tracked::assume_new()));
        assert_eq!(sizes, if pl == 0 { vec![] } else { vec![pl] }, "open {pl}");
        let got = got.unwrap();
        assert_eq!((got.capacity(), &got), (pl, &pt));
        let mut bad = ct.clone();
        bad[pl] ^= 1;
        let (none, sizes) = measure(|| aes128_gcm_open(&key, &nonce, &aad, &bad, Tracked::assume_new()));
        assert!(none.is_none() && sizes.is_empty(), "rejected open {pl}");
    }
}

#[test]
fn ecdsa_der_cap_exact() {
    let mut sigs = vec![[0u8; 64], [0xffu8; 64], [0x7fu8; 64]];
    let mut s = [0u8; 64];
    s[31] = 1;
    s[32] = 0x80;
    sigs.push(s);
    for sig in sigs {
        let mut old = Vec::new();
        serialize_ecdsa_der(&sig, &mut old, Tracked::assume_new());
        let (der, sizes) = measure(|| {
            let n = ecdsa_der_len(&sig, Tracked::assume_new()).0;
            let mut d = CapVec::new(n);
            serialize_ecdsa_der_cap(&sig, &mut d, Tracked::assume_new());
            d.into_vec()
        });
        assert_eq!(der, old);
        assert_eq!(sizes, vec![old.len()]);
        assert_eq!(der.capacity(), old.len());
    }
}

fn h(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

// tests/rsa_pss.rs's pss_rfc9500_2048 key; rsa_pss_sha256_sign reads only n and d.
const N2048: &str = "b0f9e81943a7ae9892aade17ca7c40f8744fed2f8148e6c8eaa27b7d001548fb5192ab28b56c5060b118ccd131e594874c6ca989b56c27296f09fb93a034df32e97c6ff0998cfd8e6f42dda58acd1fa97986f144f3d154d67650175e6854b3a952003bc06887b8455ac2b19f7b2f76504ebc98ec945571b07892150ddc6a74ca0fbcd35497ce81534daf9418844b13aea31f9d5a6b9557bbdf619efd4e887f2d42b8dd8bc987eae1bf89cab85ee21e356305df6c07a8838e3ef41c595dcce43dafc49123ef4d8abba93d3905e4028d7ba91484a27596e07b4b6ed992f077b524d3dcfe7ddd5549be7cce8da035cfa0b3fb8f9e46f732b2a86b460165c08f5313";
const D2048: &str = "061a931863f94c3a9e3c5f17ea4cea1f67963b73a5a8325ad59f85ab79ad979720be1d41c9d812d6f2e4b713b3fe86113b353837b4012741f4e9743ad2e35ff0ad4034757e3b9af726fbe311cae8138d25d033516728b3735e2099b310dd7300dbaa29babe2032de797de38b16403c7abd41cb48703e98d836f5b0323530456cdaa2afd4edb75478f3ea60342662e493734b2b6c42a1c36d2b33ebffec76079daa507059e8148498758095fe9f2460bfd95715404884240ac1607a1de13a9e52601e0152a136da9226341bf827c85595116120ef202c8d42c44ca47babdd33ab7755885008bbe8cb5ec6d25180f1bf0dcace91972544ea44bc4a13b59b74d6f9";
const SIG2048: &str = "8febad92958e60a78526f46a4054d7f864a71c7821b5a320dd941eaffdd8c1aa9c910479b6d778a02f388c942fefd72065b0f105fd5a2b4f9fdfb394a007967926a39a8700f5e9c504078b12d90c8cf5a8c259b9b292bb69c9bd6b2d9f2c141ba8a8f64fa49da75b4c790d82231d0109ae243b1bdd2789c8d9a8a1775f5a201ad6858474c811a379b7df3ec17d906420f67faa09ed0a35325166251371b83fd97404bb646280cdbe3b34d24b0412f56809644d4ffa5cb0806bb05a5e37ccc4319c9dd13763ade7d9c893681d5fc968460373a9ec382a642c25e340616ad7584745e4adc67a649ef63d11221f45b39c82869ce96f4ebf97fb4efb2e15eb57286b";

// emsa_pss_encode_exec (mp 72, db emLen - 33, mgf1_exec's 7 blocks of 32 with a 36-octet input each and its emLen - 33
// result, EM emLen), then rsasp1's pad_be of n, d and EM to 256 and limbs_to_be_n's 8 nl octets and k-octet result.
#[test]
fn rsa_pss_sign_exact() {
    let key = RsaPrivateKey { n: h(N2048), e: vec![1, 0, 1], d: h(D2048), p: vec![], q: vec![] };
    let salt: Vec<u8> = (0..32).collect();
    let (s, sizes) = measure(|| rsa_pss_sha256_sign(&key, b"TLS 1.3, server CertificateVerify", &salt, Tracked::assume_new()).0);
    assert_eq!(s, h(SIG2048));
    let mut want = vec![72, 223, 224];
    want.extend([36; 7]);
    want.extend([223, 256, 256, 256, 256, 256, 256]);
    assert_eq!(sizes, want);
    assert_eq!(s.capacity(), 256);
}
