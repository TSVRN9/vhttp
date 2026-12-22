#[cfg(verus_keep_ghost)]
use crate::{
    bytes::os2ip,
    ecdsa::{ecdsa_h, ecdsa_r, ecdsa_s, p256_ecdsa_sign, rfc6979_k, spec_ecdsa_p256_sha256_sign},
    gcm::{aes128_gcm_open, spec_gcm_open},
    gcm_sel::aes128_gcm_open_sel,
    p256::{p256_ecdh, p256_n, p256_public_key, spec_p256_ecdh, spec_p256_public_key},
};
use vstd::prelude::*;

verus! {
/// `x` may be released: one of the two rules below was applied to this value. Closed, and established nowhere else, so
/// a `declassify` without its rule fails Verus. It is bookkeeping, not a claim about secrecy: what a rule's use says is
/// the rule's own `requires` and the site's TRUSTED.md row.
pub(crate) closed spec fn released<T>(x: T) -> bool { true }

/// The outcome sites: one variant per fn whose public result shows a released bit, holding that call's arguments.
/// A site picks a variant, never the bit: `shows` fixes it, and `lemma_shown` proves it from the fn's own `ensures`.
pub(crate) ghost enum Site<'a> {
    GcmOpen { key: &'a [u8], nonce: &'a [u8], aad: &'a [u8], ct: &'a [u8] },
    GcmOpenSel { key: &'a [u8], nonce: &'a [u8], w: &'a [u8], lo: usize, d: u8 },
    PublicKey { d: &'a [u8] },
    Ecdh { d: &'a [u8], peer: &'a [u8] },
    EcdsaSign { d: &'a [u8], msg: &'a [u8] },
}

/// Whether the site's fn returns a value on these arguments.
pub(crate) open spec fn shows(s: Site) -> bool {
    match s {
        Site::GcmOpen { key, nonce, aad, ct } => spec_gcm_open(key@, nonce@, aad@, ct@) is Some,
        Site::GcmOpenSel { key, nonce, w, lo, d } => spec_gcm_open(key@, nonce@, w@.take(lo + 1 + d), w@.skip(lo + 1 + d)) is Some,
        Site::PublicKey { d } => spec_p256_public_key(d@) is Some,
        Site::Ecdh { d, peer } => spec_p256_ecdh(d@, peer@) is Some,
        Site::EcdsaSign { d, msg } => spec_ecdsa_p256_sha256_sign(d@, msg@) is Some,
    }
}

/// Every result a site's fn may return, by its own `ensures`, is `Some` exactly when `shows` says so. A new variant does
/// not compile without its line here. No fn calls this: a site's fn citing its own `ensures` would be a cycle.
pub(crate) proof fn lemma_shown(s: Site)
    ensures
        match s {
            Site::GcmOpen { key, nonce, aad, ct } =>
                forall|r| #[trigger] call_ensures(aes128_gcm_open, (key, nonce, aad, ct), r) ==> (r is Some) == shows(s),
            Site::GcmOpenSel { key, nonce, w, lo, d } =>
                forall|r| #[trigger] call_ensures(aes128_gcm_open_sel, (key, nonce, w, lo, d), r) ==> (r.0 is Some) == shows(s),
            Site::PublicKey { d } => forall|r| #[trigger] call_ensures(p256_public_key, (d,), r) ==> (r.0 is Some) == shows(s),
            Site::Ecdh { d, peer } => forall|r| #[trigger] call_ensures(p256_ecdh, (d, peer), r) ==> (r.0 is Some) == shows(s),
            Site::EcdsaSign { d, msg } => forall|r| #[trigger] call_ensures(p256_ecdsa_sign, (d, msg), r) ==> (r.0 is Some) == shows(s),
        },
{
    hide(spec_gcm_open);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_ecdsa_p256_sha256_sign);
}

/// Outcome rule: the site's outcome may be released, as itself, negated or as 0/1: the site's result shows it anyway.
pub(crate) proof fn outcome(s: Site)
    ensures
        released(shows(s)),
        released(!shows(s)),
        released(if shows(s) { 1u64 } else { 0u64 }),
{ }

/// Retry rule: why attempt `j` of RFC 6979 section 3.2 step h, for the key `x` and the message's hash `h1`, is not taken:
/// its nonce is out of range, or it gives r = 0 or s = 0. The next attempt starts then, which the time shows, and an
/// attempt that is not taken is never output. No fn's result shows it, so the TRUSTED.md rows say why it is public: it
/// happens with probability about 2^-32.
pub(crate) proof fn retry(x: Seq<u8>, h1: Seq<u8>, j: nat)
    ensures
        ({
            let k = rfc6979_k(x, h1, j);
            &&& released(1 <= k < p256_n())
            &&& released(if ecdsa_r(k) == 0 { 1u64 } else { 0u64 })
            &&& released(if ecdsa_s(os2ip(x), ecdsa_h(h1), k) == 0 { 1u64 } else { 0u64 })
        }),
{ }

/// Constant-time checker marker: the result is treated as public. Every call site has a
/// `ct-declassify:` row in TRUSTED.md and applies `outcome` or `retry` to the value first.
#[inline(always)]
pub(crate) fn declassify<T>(x: T) -> (r: T)
    requires released(x),
    ensures r == x,
{ x }
}
