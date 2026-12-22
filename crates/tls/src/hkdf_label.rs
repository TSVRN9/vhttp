//! HKDF-Expand-Label and Derive-Secret (RFC 8446 §7.1): the specs; the code is `label_block`.
//
// RFC 8446 §7.1:
//   HKDF-Expand-Label(Secret, Label, Context, Length) =
//        HKDF-Expand(Secret, HkdfLabel, Length)
//   struct { uint16 length = Length;
//            opaque label<7..255> = "tls13 " + Label;
//            opaque context<0..255> = Context; } HkdfLabel;
//   Derive-Secret(Secret, Label, Messages) =
//        HKDF-Expand-Label(Secret, Label, Transcript-Hash(Messages), Hash.length)
use crate::codes::*;
use crate::pl::*;
use crypto::hkdf::*;
use vstd::prelude::*;

verus! {

pub open spec fn spec_hkdf_label(label: Seq<u8>, context: Seq<u8>, len: nat) -> Seq<u8> {
    spec_be_bytes(len, 2) + spec_vec_bytes(255, LABEL_PREFIX@ + label) + spec_vec_bytes(
        255,
        context,
    )
}

pub open spec fn spec_hkdf_expand_label(secret: Seq<u8>, label: Seq<u8>, context: Seq<u8>, len: nat) -> Seq<u8> {
    spec_hkdf_expand(secret, spec_hkdf_label(label, context, len), len)
}

/// `messages` is the §4.4.1 transcript as a byte string.
pub open spec fn spec_derive_secret(secret: Seq<u8>, label: Seq<u8>, messages: Seq<u8>) -> Seq<u8> {
    spec_hkdf_expand_label(secret, label, crypto::sha256::spec_sha256(messages), 32)
}

/// The `<7..255>` bound on the label, after the 6-byte prefix.
pub open spec fn label_ok(label: Seq<u8>) -> bool {
    1 <= label.len() <= 249
}

/// A bound on the work (AEAD-COST, one unit per loop iteration) of one HKDF-Expand-Label to `len` octets with an `ll`-octet
/// label and a `cl`-octet context (`label_block`).
pub open spec fn c_expand_label(ll: nat, cl: nat, len: nat) -> nat {
    let il = 10 + ll + cl;
    ((len + 31) / 32) as nat * (3 * il + 1100) + 2 * il + len + 100 + 2 * (ll + cl) + 21
}

} // verus!
