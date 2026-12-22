//! HMAC-SHA256 (RFC 2104 §2, B = 64, L = 32): spec and verified exec code.
#[allow(unused_imports)]
use crate::bytes::*;
#[allow(unused_imports)]
use crate::sha256::*;
use byteq::wipe::*;
use vstd::prelude::*;

verus! {

/// RFC 2104 §2: K0, the key hashed if longer than B = 64 bytes, then right-padded with zeros to B.
pub open spec fn hmac_k0(key: Seq<u8>) -> Seq<u8> {
    let k = if key.len() > 64 {
        spec_sha256(key)
    } else {
        key
    };
    k + Seq::new((64 - k.len()) as nat, |i: int| 0u8)
}

/// RFC 2104 §2: H((K0 xor opad) || H((K0 xor ipad) || msg)), ipad = 64 x 0x36, opad = 64 x 0x5c.
pub open spec fn spec_hmac_sha256(key: Seq<u8>, msg: Seq<u8>) -> Seq<u8> {
    let k0 = hmac_k0(key);
    let ipad = Seq::new(64, |i: int| 0x36u8);
    let opad = Seq::new(64, |i: int| 0x5cu8);
    spec_sha256(xor_bytes(k0, opad) + spec_sha256(xor_bytes(k0, ipad) + msg))
}

/// `hmac_k0` is 64 octets: the hashed key (if longer than 64) or the key, then zeros.
proof fn lemma_hmac_k0(key: Seq<u8>)
    ensures
        hmac_k0(key).len() == 64,
        forall|j: int|
            0 <= j < 64 ==> #[trigger] hmac_k0(key)[j] == if key.len() > 64 && j < 32 {
                spec_sha256(key)[j]
            } else if key.len() <= 64 && j < key.len() {
                key[j]
            } else {
                0u8
            },
{
    lemma_spec_sha256_len(key);
}

/// `hmac_sha256_core`'s work (one unit per loop iteration): the key's hash when it is over 64 octets, the 64 pad
/// iterations, the inner hash over the ipad block and the message and the outer hash over the opad block and 32 octets.
pub open spec fn c_hmac(klen: nat, mlen: nat) -> nat {
    (if klen > 64 { c_sha256(klen) } else { 0 }) + 64 + c_sha256_cat(64, mlen) + c_sha256_cat(64, 32)
}

// RFC 2104 §2 steps (1)-(7), with the core's 2^61-byte hash bound on msg.
#[ct::secret(key, msg)]
pub(crate) fn hmac_sha256_core(key: &[u8], msg: &[u8]) -> (res: ([u8; 32], Ghost<nat>))
    requires
        key@.len() <= MAX_INPUT_LEN,
        msg@.len() + 64 < 0x2000_0000_0000_0000,
    ensures
        res.0@ == spec_hmac_sha256(key@, msg@),
        res.1@ == c_hmac(key@.len(), msg@.len()),
{
    let long = key.len() > 64;
    let ghost mut work: nat = 0;
    let mut kh = if long {
        let (kh, Ghost(wk)) = sha256_work(key);
        proof {
            work = wk;
        }
        kh
    } else {
        [0u8; 32]
    };
    let ghost k0 = hmac_k0(key@);
    let ghost xi = xor_bytes(k0, Seq::new(64, |i: int| 0x36u8));
    let ghost xo = xor_bytes(k0, Seq::new(64, |i: int| 0x5cu8));
    proof {
        lemma_hmac_k0(key@);
    }
    // The key zero-padded into a fixed block first (one compare per octet), so the pad loop below reads constant bounds only.
    let mut kb = [0u8; 64];
    let klen: usize = if long { 0 } else { key.len() };
    let mut c: usize = 0;
    // A fixed 64 iterations behind the public guard c < klen; the key's octet is read out of line (`byte_at`).
    while c < 64
        invariant
            c <= 64,
            klen <= 64,
            klen == (if long { 0 } else { key@.len() as usize }),
            kb@.len() == 64,
            forall|i: int| 0 <= i < c && i < klen ==> kb@[i] == key@[i],
            forall|i: int| klen <= i < 64 ==> kb@[i] == 0u8,
            forall|i: int| c <= i < 64 ==> kb@[i] == 0u8,
        decreases 64 - c,
    {
        if c < klen {
            kb[c] = byte_at(key, c);
        }
        c += 1;
    }
    let mut ipad = [0u8; 64];
    let mut opad = [0u8; 64];
    let mut j: usize = 0;
    while j < 64
        invariant
            j <= 64,
            work == (if long { c_sha256(key@.len()) } else { 0 }) + j,
            long == (key@.len() > 64),
            long ==> kh@ == spec_sha256(key@),
            !long ==> forall|i: int| 0 <= i < 64 ==> kb@[i] == (if i < key@.len() { key@[i] } else { 0u8 }),
            k0 == hmac_k0(key@),
            xi == xor_bytes(k0, Seq::new(64, |i: int| 0x36u8)),
            xo == xor_bytes(k0, Seq::new(64, |i: int| 0x5cu8)),
            forall|i: int| 0 <= i < j ==> #[trigger] ipad@[i] == xi[i],
            forall|i: int| 0 <= i < j ==> #[trigger] opad@[i] == xo[i],
        decreases 64 - j,
    {
        proof {
            lemma_hmac_k0(key@);
        }
        let b: u8 = if long {
            if j < 32 {
                kh[j]
            } else {
                0
            }
        } else {
            kb[j]
        };
        ipad[j] = b ^ 0x36;
        opad[j] = b ^ 0x5c;
        j += 1;
        proof {
            work = work + 1;
        }
    }
    assert(ipad@ =~= xi);
    assert(opad@ =~= xo);
    let (mut inner, Ghost(w1)) = sha256_cat(ipad.as_slice(), msg);
    proof {
        lemma_spec_sha256_len(xi + msg@);
    }
    let (out, Ghost(w2)) = sha256_cat(opad.as_slice(), inner.as_slice());
    // The key blocks and the inner hash are forgotten (tr-43).
    wipe32(&mut kh);
    wipe64(&mut kb);
    wipe64(&mut ipad);
    wipe64(&mut opad);
    wipe32(&mut inner);
    assert(kh@ == zeroed(32) && kb@ == zeroed(64) && ipad@ == zeroed(64) && opad@ == zeroed(64) && inner@ == zeroed(32));
    (out, Ghost(work + w1 + w2))
}

// `sha256_cat`'s work over a 64-octet prefix and `m` octets is at most 3m + 400: per 64 octets one 145-unit block,
// the tail's copy, at most two padded blocks of 144, the prefix block and words_be's 8.
proof fn lemma_c_sha256_cat_le(p: nat, m: nat)
    requires
        p == 0 || p == 64,
    ensures
        c_sha256_cat(p, m) <= 3 * m + 400,
{
    let q = m / 64;
    let r = m % 64;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m as int, 64);
    assert(145 * q + r <= 3 * m) by (nonlinear_arith)
        requires
            m == 64 * q + r,
            r >= 0,
    ;
    assert((m / 64) * 145 == 145 * q) by (nonlinear_arith)
        requires
            q == m / 64,
    ;
}

/// `c_hmac` is linear in both lengths: at most 3 per octet of key and message, plus 1600.
proof fn lemma_c_hmac_le(klen: nat, mlen: nat)
    ensures
        c_hmac(klen, mlen) <= 3 * (klen + mlen) + 1600,
{
    lemma_c_sha256_cat_le(64, mlen);
    lemma_c_sha256_cat_le(64, 32);
    lemma_c_sha256_cat_le(0, klen);
}

/// `c_hmac` under a 32-octet key (HKDF's PRK): at most 3m + 928.
pub(crate) proof fn lemma_c_hmac32(m: nat)
    ensures
        c_hmac(32, m) <= 3 * m + 928,
{
    lemma_c_sha256_cat_le(64, m);
    assert(c_sha256_cat(64, 32) == 362) by (compute_only);
}

/// RFC 2104 §2 (B = 64, L = 32); verified against spec_hmac_sha256, with its work (one unit per loop iteration).
#[ct::secret(key, msg)]
pub fn hmac_sha256_work(key: &[u8], msg: &[u8]) -> (r: ([u8; 32], Ghost<nat>))
    requires
        key@.len() <= MAX_INPUT_LEN,
        msg@.len() <= MAX_INPUT_LEN,
    ensures
        r.0@ == spec_hmac_sha256(key@, msg@),
        r.1@ == c_hmac(key@.len(), msg@.len()),
        r.1@ <= 3 * (key@.len() + msg@.len()) + 1600,
{
    proof {
        lemma_c_hmac_le(key@.len(), msg@.len());
    }
    hmac_sha256_core(key, msg)
}

/// RFC 2104 §2 (B = 64, L = 32); verified against spec_hmac_sha256.
#[ct::secret(key, msg)]
#[inline(never)]
pub fn hmac_sha256(key: &[u8], msg: &[u8]) -> (r: [u8; 32])
    requires
        key@.len() <= MAX_INPUT_LEN,
        msg@.len() <= MAX_INPUT_LEN,
    ensures
        r@ == spec_hmac_sha256(key@, msg@),
{
    hmac_sha256_core(key, msg).0
}

} // verus!
