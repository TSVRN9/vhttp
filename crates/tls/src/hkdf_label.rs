//! HKDF-Expand-Label and Derive-Secret (RFC 8446 §7.1).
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
use byteq::budget::Budget;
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

/// Over fixed blocks (`label_block`): §7.1's labels are at most 12 octets.
#[ct::secret(secret, transcript_hash)] #[ct::public(label)]
pub fn derive_secret(secret: &[u8; 32], label: &[u8], transcript_hash: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 32])
    requires
        old(bud).n() >= crate::label_block::c_label_1(),
        1 <= label@.len() <= 12,
    ensures
        r@ == spec_hkdf_expand_label(secret@, label@, transcript_hash@, 32),
        final(bud).n() == old(bud).n() - crate::label_block::c_label_1(),
{
    hide(spec_hkdf_expand_label);
    let (r, _) = crate::label_block::label_ctx_1(secret, label, transcript_hash.as_slice(), 32, Tracked(bud));
    assert(r@ =~= r@.take(32));
    r
}

} // verus!
