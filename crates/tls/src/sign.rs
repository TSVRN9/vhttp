//! The server CertificateVerify content and signature (RFC 8446 §4.4.3).
use crate::codes::*;
use crate::config::*;
use crypto::ecdsa::*;
use crypto::rsa::*;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use vstd::prelude::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
//# The digital signature is then computed over the concatenation of:
//#
//# -  A string that consists of octet 32 (0x20) repeated 64 times
//#
//# -  The context string
//#
//# -  A single 0 byte which serves as the separator
//#
//# -  The content to be signed
pub open spec fn spec_cv_content(th: Seq<u8>) -> Seq<u8> {
    Seq::new(64, |_i| 0x20u8) + CV_SERVER_CONTEXT@ + seq![0x00u8] + th
}

pub open spec fn spec_cv_raw(key: SpecSigningKey, m: Seq<u8>, salt: Seq<u8>) -> Option<Seq<u8>> {
    match key {
        SpecSigningKey::EcdsaP256(d) => match spec_ecdsa_p256_sha256_sign(d, m) {
            Some(rs) => Some(spec_ecdsa_der(rs)),
            None => None,
        },
        SpecSigningKey::Rsa(k) => Some(spec_rsassa_pss_sign(k.0, m, salt)),
    }
}

/// `None` for an invalid ECDSA scalar or no suitable RFC 6979 nonce within `ECDSA_SIGN_MAX_ATTEMPTS` attempts. A
/// well-formed key's signature is at most `CV_SIG_MAX` octets (`lemma_cv_sig_len`), so it always fits the u16 vector.
pub open spec fn spec_cv_signature(key: SpecSigningKey, th: Seq<u8>, salt: Seq<u8>) -> Option<
    Seq<u8>,
> {
    spec_cv_raw(key, spec_cv_content(th), salt)
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-6.2
//# internal_error:  An internal error unrelated to the peer or the
//# correctness of the protocol (such as a memory allocation failure)
//# makes it impossible to continue.
/// Rule 5: signing fails only when the key gives no signature, which is internal_error (RFC 8446 §6.2), never for
/// anything the peer sent.
pub open spec fn allowed_sign_err(key: SpecSigningKey, th: Seq<u8>, salt: Seq<u8>, e: u64) -> bool {
    e == ALERT_INTERNAL_ERROR && spec_cv_signature(key, th, salt) is None
}

/// `allowed_sign_err` is not vacuous: an RSA key always signs.
pub proof fn lemma_allowed_sign_err_rejects(key: SpecSigningKey, th: Seq<u8>, salt: Seq<u8>, e: u64)
    requires
        key is Rsa,
    ensures
        !allowed_sign_err(key, th, salt, e),
{
}

/// The longest CertificateVerify signature: RSA-PSS at the 4096-bit modulus `rsa_key_wf` allows (512 octets); ECDSA's
/// DER is at most 72.
pub const CV_SIG_MAX: usize = 512;

/// The minimal octets of os2ip(t) are no longer than t (for t nonempty). Here, not in crypto, so crypto's pinned object
/// code (docs/crypto-binary-digests.txt) does not move for a proof.
proof fn lemma_min_octets_len(t: Seq<u8>)
    requires
        t.len() >= 1,
    ensures
        min_octets(crypto::bytes::os2ip(t)).len() <= t.len(),
    decreases t.len(),
{
    let x = crypto::bytes::os2ip(t);
    if x >= 256 {
        let p = t.drop_last();
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            x as int,
            256,
            crypto::bytes::os2ip(p) as int,
            t.last() as int,
        );
        if p.len() == 0 {
            assert(crypto::bytes::os2ip(p) == 0);
        } else {
            lemma_min_octets_len(p);
        }
    }
}

/// `spec_ecdsa_der` of a 64-octet (r, s) is at most 72 octets: each INTEGER's contents are at most 33.
proof fn lemma_ecdsa_der_max(sig: Seq<u8>)
    requires
        sig.len() == 64,
    ensures
        spec_ecdsa_der(sig).len() <= 72,
{
    lemma_min_octets_len(sig.subrange(0, 32));
    lemma_min_octets_len(sig.subrange(32, 64));
}

pub proof fn lemma_cv_sig_len(key: SpecSigningKey, th: Seq<u8>, salt: Seq<u8>)
    requires
        key_wf(key),
    ensures
        spec_cv_signature(key, th, salt) matches Some(s) ==> s.len() <= CV_SIG_MAX,
{
    let m = spec_cv_content(th);
    match key {
        SpecSigningKey::EcdsaP256(d) => {
            if let Some(rs) = spec_ecdsa_p256_sha256_sign(d, m) {
                let h1 = crypto::sha256::spec_sha256(m);
                let i = choose|i: nat| i < ECDSA_SIGN_MAX_ATTEMPTS && #[trigger] least_suitable(d, h1, i);
                let k = rfc6979_k(d, h1, i);
                crypto::bytes::lemma_i2osp_len(ecdsa_r(k), 32);
                crypto::bytes::lemma_i2osp_len(ecdsa_s(crypto::bytes::os2ip(d), ecdsa_h(h1), k), 32);
                lemma_ecdsa_der_max(rs);
            }
        },
        SpecSigningKey::Rsa(k) => {
            crypto::bytes::lemma_i2osp_len(
                (vstd::arithmetic::power::pow(crypto::bytes::os2ip(
                    crypto::rsa::emsa_pss_encode(m, (crypto::rsa::bitlen(k.0.n) - 1) as nat, salt),
                ) as int, k.0.d) % (k.0.n as int)) as nat,
                (crypto::rsa::bitlen(k.0.n) + 7) / 8,
            );
        },
    }
}

pub fn cv_content(th: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (res: (Vec<u8>, Ghost<nat>))
    requires
        old(bud).n() >= c_cv_content(),
    ensures
        res.0@ == spec_cv_content(th@),
        res.0@.len() == 130,
        res.1@ == c_cv_content(),
        final(bud).n() == old(bud).n() - res.1@,
{
    // One exact buffer (9b4 T11): 64 spaces, the context string, the separator, the hash.
    let mut r: CapVec<u8> = CapVec::with_slots_b(130, Tracked(bud));
    let mut i: usize = 0;
    while i < 64
        invariant
            i <= 64,
            old(bud).n() >= c_cv_content(),
            bud.n() + 131 + i == old(bud).n(),
            r.wf(),
            r.cap() == 130,
            r@ == Seq::new(i as nat, |_j| 0x20u8),
        decreases 64 - i,
    {
        tick(Tracked(bud), 1);
        r.push(0x20);
        i += 1;
        assert(r@ =~= Seq::new(i as nat, |_j| 0x20u8));
    }
    let Ghost(w1) = r.push_slice_b(&CV_SERVER_CONTEXT, Tracked(bud));
    r.push(0x00);
    let Ghost(w2) = r.push_slice_b(th, Tracked(bud));
    assert(r@ =~= spec_cv_content(th@));
    (r.into_vec(), Ghost((131 + 64 + w1 + w2) as nat))
}

/// `cv_content`'s work (one unit per loop iteration, `CapVec::new(c)` charged c + 1): the buffer of 130, the 64-space fill,
/// the 33-octet context and the 32-octet hash.
pub open spec fn c_cv_content() -> nat {
    131 + 64 + 33 + 32
}

fn sign_ecdsa(d: &[u8; 32], content: &Vec<u8>, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<Vec<u8>>, Ghost<nat>))
    requires
        old(bud).n() >= c_sign_ecdsa(),
        content@.len() == 130,
    ensures
        r.0.deep_view() == spec_cv_raw(SpecSigningKey::EcdsaP256(d@), content@, Seq::empty()),
        r.1@ <= c_sign_ecdsa(),
        final(bud).n() == old(bud).n() - r.1@,
{
    hide(spec_ecdsa_p256_sha256_sign);
    let (sg, w) = p256_ecdsa_sign(d, content, Tracked(bud));
    match sg {
        None => {
            assert(spec_ecdsa_p256_sha256_sign(d@, content@) is None);
            (None, w)
        },
        Some(rs) => {
            proof {
                lemma_ecdsa_der_len(rs@);
            }
            let (dl, Ghost(w1)) = ecdsa_der_len(&rs, Tracked(bud));
            let mut der: CapVec<u8> = CapVec::with_slots_b(dl, Tracked(bud));
            let Ghost(w2) = serialize_ecdsa_der_cap(&rs, &mut der, Tracked(bud));
            assert(spec_ecdsa_p256_sha256_sign(d@, content@) == Some(rs@));
            assert(der@ == spec_ecdsa_der(rs@));
            (Some(der.into_vec()), Ghost((w@ + w1 + (dl + 1) + w2) as nat))
        },
    }
}

fn sign_rsa(k: &RsaKey, content: &Vec<u8>, salt: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        old(bud).n() >= c_rsa_sign_max(),
        key_wf(SpecSigningKey::Rsa(k@)),
        k.wf(),
        content@.len() == 130,
    ensures
        r.0@ == spec_rsassa_pss_sign(k@.0, content@, salt@),
        r.1@ <= c_rsa_sign_max(),
        final(bud).n() == old(bud).n() - r.1@,
{
    proof {
        lemma_c_rsa_sign_max(k.n@.len(), k.d@.len(), bitlen(k@.0.n), 130);
    }
    rsa_pss_sha256_sign(k.n.as_slice(), k.d.as_slice(), content, salt, Ghost(k@.0), Tracked(bud))
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
//# In addition, the signature algorithm MUST be compatible with the key
//# in the sender's end-entity certificate.  RSA signatures MUST use an
//# RSASSA-PSS algorithm, regardless of whether RSASSA-PKCS1-v1_5
//# algorithms appear in "signature_algorithms".  The SHA-1 algorithm
//# MUST NOT be used in any signatures of CertificateVerify messages.
/// The two key kinds sign with `ecdsa_secp256r1_sha256` (SHA-256) and `rsa_pss_rsae_sha256`
/// (RSASSA-PSS, SHA-256) only. `salt` is ignored for ECDSA (RFC 6979).
#[verifier::spinoff_prover]
pub fn sign_cv(key: &SigningKey, th: &[u8; 32], salt: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (res: (Result<Vec<u8>, u64>, Ghost<nat>))
    requires
        old(bud).n() >= c_sign_pk(),
        key_wf(key@),
        key.wf(),
    ensures
        res.0 matches Ok(s) ==> spec_cv_signature(key@, th@, salt@) == Some(s@),
        res.0 matches Err(e) ==> e == ALERT_INTERNAL_ERROR,
        res.0 is Ok <==> spec_cv_signature(key@, th@, salt@) is Some,
        res.0 matches Err(e) ==> allowed_sign_err(key@, th@, salt@, e),
        res.1@ <= c_sign_pk(),
        final(bud).n() == old(bud).n() - res.1@,
{
    hide(spec_cv_content);
    hide(spec_ecdsa_p256_sha256_sign);
    hide(c_rsa_sign_max);
    hide(c_sign_ecdsa);
    hide(c_cv_content);
    proof {
        lemma_sign_ecdsa_le();
    }
    let (content, Ghost(wc)) = cv_content(th, Tracked(bud));
    let (sig, w): (Vec<u8>, Ghost<nat>) = match key {
        SigningKey::EcdsaP256(d) => {
            match sign_ecdsa(d, &content, Tracked(bud)) {
                (Some(s), w) => (s, Ghost(wc + w@)),
                (None, w) => return (Err(ALERT_INTERNAL_ERROR), Ghost(wc + w@)),
            }
        },
        SigningKey::Rsa(k) => {
            let (s, Ghost(w)) = sign_rsa(k, &content, salt, Tracked(bud));
            (s, Ghost(wc + w))
        },
    };
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
    //# Servers MUST send this message when authenticating
    //# via a certificate.
    (Ok(sig), w)
}

/// `sign_ecdsa`'s work: `p256_ecdsa_sign` on the 130-octet content, `ecdsa_der_len`, the exact buffer (`CapVec::new(n)`
/// charged n + 1 at most 73) and `serialize_ecdsa_der_cap`.
pub open spec fn c_sign_ecdsa() -> nat {
    c_p256_ecdsa_sign(130) + c_der_len() + 73 + c_der_serialize()
}

/// ECDSA's total is under the RSA-4096 total `c_sign_pk` bounds (the two constants are numerals once unfolded).
#[verifier::spinoff_prover]
proof fn lemma_sign_ecdsa_le()
    ensures
        c_cv_content() + c_sign_ecdsa() <= c_sign_pk(),
{
    assert(c_cv_content() + c_sign_ecdsa() <= c_sign_pk()) by (compute);
}

/// The most work `sign_cv` does (its Ghost result): `cv_content`, then ECDSA P-256's `c_sign_ecdsa` or, at the largest key
/// `rsa_key_wf` admits, `c_rsa_sign_max`. The sum of its parts: no allowance.
pub open spec fn c_sign_pk() -> nat {
    c_cv_content() + c_rsa_sign_max()
}

} // verus!
