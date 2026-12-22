#[cfg(verus_keep_ghost)]
use crate::{
    bytes::os2ip,
    ecdsa::{p256_ecdsa_sign, spec_ecdsa_p256_sha256_sign},
    gcm::{aes128_gcm_open, spec_gcm_open},
    gcm_sel::aes128_gcm_open_sel,
    p256::{fe_from_be, p256_ecdh, p256_p, p256_public_key, sec1_decode, sec1_decode_exec, spec_p256_ecdh, spec_p256_public_key},
};
use vstd::prelude::*;

verus! {
/// The types a declassify shim accepts: integers and `bool` only, so every instance is a scalar.
pub trait Declassifiable {}
impl Declassifiable for u8 {}
impl Declassifiable for u16 {}
impl Declassifiable for u32 {}
impl Declassifiable for u64 {}
impl Declassifiable for usize {}
impl Declassifiable for i8 {}
impl Declassifiable for i16 {}
impl Declassifiable for i32 {}
impl Declassifiable for i64 {}
impl Declassifiable for isize {}
impl Declassifiable for bool {}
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
    FeFromBe { b: &'a [u8], off: usize },
    Sec1Decode { b: &'a [u8] },
    EcdsaSign { d: &'a [u8], msg: &'a [u8] },
}

/// Whether the site's fn returns a value on these arguments.
pub(crate) open spec fn shows(s: Site) -> bool {
    match s {
        Site::GcmOpen { key, nonce, aad, ct } => spec_gcm_open(key@, nonce@, aad@, ct@) is Some,
        Site::GcmOpenSel { key, nonce, w, lo, d } => spec_gcm_open(key@, nonce@, w@.take(lo + 1 + d), w@.skip(lo + 1 + d)) is Some,
        Site::PublicKey { d } => spec_p256_public_key(d@) is Some,
        Site::Ecdh { d, peer } => spec_p256_ecdh(d@, peer@) is Some,
        Site::FeFromBe { b, off } => os2ip(b@.subrange(off as int, off + 32)) < p256_p(),
        Site::Sec1Decode { b } => sec1_decode(b@) is Some,
        Site::EcdsaSign { d, msg } => spec_ecdsa_p256_sha256_sign(d@, msg@) is Some,
    }
}

/// Every result a site's fn may return, by its own `ensures`, is `Some` (or `true`) exactly when `shows` says so. A new variant does
/// not compile without its line here. No fn calls this: a site's fn citing its own `ensures` would be a cycle.
pub(crate) proof fn lemma_shown(s: Site)
    ensures
        match s {
            Site::GcmOpen { key, nonce, aad, ct } =>
                forall|r| #[trigger] call_ensures(aes128_gcm_open, (key, nonce, aad, ct), r) ==> (r is Some) == shows(s),
            Site::GcmOpenSel { key, nonce, w, lo, d } =>
                forall|out: &mut [u8], y: &mut [u8], r| #[trigger] call_ensures(aes128_gcm_open_sel, (key, nonce, w, lo, d, out, y), r) ==> r.0 == shows(s),
            Site::PublicKey { d } => forall|r| #[trigger] call_ensures(p256_public_key, (d,), r) ==> (r.0 is Some) == shows(s),
            Site::Ecdh { d, peer } => forall|r| #[trigger] call_ensures(p256_ecdh, (d, peer), r) ==> (r.0 is Some) == shows(s),
            Site::FeFromBe { b, off } => forall|r| #[trigger] call_ensures(fe_from_be, (b, off), r) ==> (r is Some) == shows(s),
            Site::Sec1Decode { b } => forall|r| #[trigger] call_ensures(sec1_decode_exec, (b,), r) ==> (r is Some) == shows(s),
            Site::EcdsaSign { d, msg } => forall|r| #[trigger] call_ensures(p256_ecdsa_sign, (d, msg), r) ==> (r.0 is Some) == shows(s),
        },
{
    hide(spec_gcm_open);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(sec1_decode);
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
/// `ct-declassify:` row in TRUSTED.md, applies `outcome` or `row_only` to the value first, and keeps its call in the
/// shipped object code (ctasm::decl_bind::decl_bound reads each site's call in the image). `optimize(none)` makes
/// the body LLVM `optnone`, which LLVM's attribute inference skips: without it the identity body is inferred `readnone`
/// with a `returned` argument, and LLVM deletes the call wherever the instance shares the caller's codegen unit
/// (docs/rca/2026-12-14-declassify-call-deleted.md).
#[inline(never)]
#[optimize(none)]
pub(crate) fn declassify<T: Declassifiable>(x: T) -> (r: T)
    requires released(x),
    ensures r == x,
{ x }
}
