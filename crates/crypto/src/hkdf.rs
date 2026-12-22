//! HKDF-SHA256 (RFC 5869 §2.2-2.3): specs and verified exec code.
#[allow(unused_imports)]
use crate::bytes::*;
#[allow(unused_imports)]
use crate::hmac::*;
use vstd::prelude::*;

verus! {

/// RFC 5869 §2.2 HKDF-Extract: HMAC-Hash(salt, IKM). An absent salt is HashLen zeros, which equals the empty salt
/// (`lemma_hkdf_extract_absent_salt`).
pub open spec fn spec_hkdf_extract(salt: Seq<u8>, ikm: Seq<u8>) -> Seq<u8> {
    spec_hmac_sha256(salt, ikm)
}

/// HKDF-Extract with an absent salt (RFC 5869 §2.2: "a string of HashLen zeros", 32 here) equals HKDF-Extract with the empty salt: HMAC pads both keys
/// with zeros to the 64-octet block (RFC 2104 §2 step 1), so both K0 are 64 zeros.
proof fn lemma_hkdf_extract_absent_salt(m: Seq<u8>)
    ensures
        spec_hmac_sha256(Seq::empty(), m) == spec_hmac_sha256(Seq::new(32, |i: int| 0u8), m),
        spec_hkdf_extract(Seq::empty(), m) == spec_hkdf_extract(Seq::new(32, |i: int| 0u8), m),
{
    assert(hmac_k0(Seq::empty()) =~= hmac_k0(Seq::new(32, |i: int| 0u8)));
}

/// RFC 5869 §2.3: T(0) is empty; T(i) = HMAC-Hash(PRK, T(i-1) | info | i as one octet).
pub open spec fn hkdf_t(prk: Seq<u8>, info: Seq<u8>, i: nat) -> Seq<u8>
    decreases i,
{
    if i == 0 {
        Seq::empty()
    } else {
        spec_hmac_sha256(prk, hkdf_t(prk, info, (i - 1) as nat) + info + seq![i as u8])
    }
}

/// RFC 5869 §2.3: T(1) | T(2) | ... | T(n).
pub open spec fn hkdf_t_cat(prk: Seq<u8>, info: Seq<u8>, n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        hkdf_t_cat(prk, info, (n - 1) as nat) + hkdf_t(prk, info, n)
    }
}

/// RFC 5869 §2.3 Expand: OKM = first L octets of T(1) | ... | T(N), N = ceil(L / HashLen).
pub open spec fn spec_hkdf_expand(prk: Seq<u8>, info: Seq<u8>, len: nat) -> Seq<u8> {
    hkdf_t_cat(prk, info, ((len + 31) / 32) as nat).take(len as int)
}

/// RFC 5869 §2.2; verified against spec_hkdf_extract.
#[ct::secret(salt, ikm)]
#[inline(never)]
pub fn hkdf_extract(salt: &[u8], ikm: &[u8]) -> (r: [u8; 32])
    requires
        salt@.len() <= MAX_INPUT_LEN,
        ikm@.len() <= MAX_INPUT_LEN,
    ensures
        r@ == spec_hkdf_extract(salt@, ikm@),
        // RFC 5869 §2.2: an empty salt is the absent salt, HashLen zeros
        salt@.len() == 0 ==> r@ == spec_hkdf_extract(Seq::new(32, |i: int| 0u8), ikm@),
{
    proof {
        lemma_hkdf_extract_absent_salt(ikm@);
        if salt@.len() == 0 {
            assert(salt@ =~= Seq::<u8>::empty());
        }
    }
    hmac_sha256(salt, ikm)
}

/// RFC 5869 §2.2, with its work.
#[ct::secret(salt, ikm)]
pub fn hkdf_extract_work(salt: &[u8], ikm: &[u8]) -> (r: ([u8; 32], Ghost<nat>))
    requires
        salt@.len() <= MAX_INPUT_LEN,
        ikm@.len() <= MAX_INPUT_LEN,
    ensures
        r.0@ == spec_hkdf_extract(salt@, ikm@),
        // RFC 5869 §2.2: an empty salt is the absent salt, HashLen zeros
        salt@.len() == 0 ==> r.0@ == spec_hkdf_extract(Seq::new(32, |i: int| 0u8), ikm@),
        // one HMAC (one unit per loop iteration)
        r.1@ <= 3 * (salt@.len() + ikm@.len()) + 1600,
{
    proof {
        lemma_hkdf_extract_absent_salt(ikm@);
        if salt@.len() == 0 {
            assert(salt@ =~= Seq::<u8>::empty());
        }
    }
    hmac_sha256_work(salt, ikm)
}

} // verus!
