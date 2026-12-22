#[cfg(verus_keep_ghost)]
use crate::{
    ecdsa::{p256_ecdsa_sign, spec_ecdsa_p256_sha256_sign},
    gcm::{aes128_gcm_open, spec_gcm_open},
    gcm_sel::aes128_gcm_open_sel,
    p256::{p256_ecdh, p256_public_key, spec_p256_ecdh, spec_p256_public_key},
};
#[cfg(verus_keep_ghost)]
use byteq::budget::Budget;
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
                forall|b: Tracked<&mut Budget>, r| #[trigger] call_ensures(aes128_gcm_open, (key, nonce, aad, ct, b), r) ==> (r is Some) == shows(s),
            Site::GcmOpenSel { key, nonce, w, lo, d } =>
                forall|b: Tracked<&mut Budget>, r| #[trigger] call_ensures(aes128_gcm_open_sel, (key, nonce, w, lo, d, b), r) ==> (r.0 is Some) == shows(s),
            Site::PublicKey { d } => forall|b: Tracked<&mut Budget>, r| #[trigger] call_ensures(p256_public_key, (d, b), r) ==> (r.0 is Some) == shows(s),
            Site::Ecdh { d, peer } => forall|b: Tracked<&mut Budget>, r| #[trigger] call_ensures(p256_ecdh, (d, peer, b), r) ==> (r.0 is Some) == shows(s),
            Site::EcdsaSign { d, msg } => forall|b: Tracked<&mut Budget>, r| #[trigger] call_ensures(p256_ecdsa_sign, (d, msg, b), r) ==> (r.0 is Some) == shows(s),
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

/// Row rule: nothing is proved of `x`. Only its TRUSTED.md row says why it is public (the RFC 6979 retries).
pub(crate) proof fn row_only<T>(x: T)
    ensures released(x),
{ }

/// Constant-time checker marker: the result is treated as public. Every call site has a
/// `ct-declassify:` row in TRUSTED.md and applies `outcome` or `row_only` to the value first.
#[inline(always)]
pub(crate) fn declassify<T>(x: T) -> (r: T)
    requires released(x),
    ensures r == x,
{ x }
}
