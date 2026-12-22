//! HKDF-Expand-Label to at most one hash (RFC 8446 §7.1) over fixed blocks: with a label and a context of at most 44 octets
//! together it is one HMAC of one message block, four SHA-256 blocks (`crypto::hmac_fix`). The key schedule's longest
//! message, Derive-Secret's with a 12-octet label and a 32-octet hash, just fits (55 octets), so TLS and QUIC derive every
//! secret here. Every loop has a constant bound, so `ctmir`'s relative-cost run bounds a budgeted caller by a constant
//! (sc-budget-unticked), which `hkdf_expand_label_w`'s length-driven loops do not allow.
use crate::codes::*;
use crate::hkdf_label::*;
#[allow(unused_imports)]
use crate::pl::*;
#[allow(unused_imports)]
use crypto::bytes::*;
#[allow(unused_imports)]
use crypto::hkdf::*;
#[allow(unused_imports)]
use crypto::hmac::*;
use crypto::hmac_fix::*;
#[allow(unused_imports)]
use crypto::sha256::*;
use vstd::prelude::*;

verus! {

/// HKDF-Expand's message for T(1): the HkdfLabel, then the counter 1.
pub open spec fn label_msg(label: Seq<u8>, ctx: Seq<u8>, len: nat) -> Seq<u8> {
    spec_hkdf_label(label, ctx, len) + seq![1u8]
}

/// `label_1`'s work: the label block's 64 octets and the HMAC over it.
pub open spec fn c_label_1() -> nat {
    64 + c_hmac_n(1)
}

/// `c_label_1`'s value, for callers whose own bound is a number.
pub proof fn lemma_c_label_1()
    ensures
        c_label_1() == 828,
{
    assert(c_label_1() == 828) by (compute);
}

/// One output block of HKDF-Expand-Label is one HMAC over `label_msg`.
proof fn lemma_label_1(secret: Seq<u8>, label: Seq<u8>, ctx: Seq<u8>, len: nat)
    requires
        1 <= len <= 32,
    ensures
        spec_hkdf_expand_label(secret, label, ctx, len) == spec_hmac_sha256(secret, label_msg(label, ctx, len)).take(len as int),
{
    hide(spec_hmac_sha256);
    let info = spec_hkdf_label(label, ctx, len);
    assert((len + 31) / 32 == 1);
    reveal_with_fuel(hkdf_t, 2);
    reveal_with_fuel(hkdf_t_cat, 2);
    assert(Seq::<u8>::empty() + info + seq![1u8] =~= label_msg(label, ctx, len));
    assert(hkdf_t_cat(secret, info, 1) =~= hkdf_t(secret, info, 1));
}

/// `label_msg`'s octets.
proof fn lemma_label_msg(label: Seq<u8>, ctx: Seq<u8>, len: nat)
    requires
        label.len() + ctx.len() <= 44,
        len <= 32,
    ensures
        label_msg(label, ctx, len) =~= seq![0u8, len as u8, (6 + label.len()) as u8] + LABEL_PREFIX@ + label + seq![
            ctx.len() as u8,
        ] + ctx + seq![1u8],
{
    assert(len_width(255) == 1);
}

/// The padded block of `label_msg`. Out of line, so that its loop counts from 0 in one place whatever the labels are
/// (docs/design/ct-asm.md, octets out of line).
#[ct::secret(ctx)] #[ct::public(label, len)]
#[inline(never)]
fn label_block(label: &[u8], ctx: &[u8], len: u8) -> (r: [u8; 64])
    requires
        label@.len() + ctx@.len() <= 44,
        len <= 32,
    ensures
        r@ == pad_block(64, label_msg(label@, ctx@, len as nat)),
{
    let mut b = [0u8; 64];
    let ll = label.len();
    let cl = ctx.len();
    let ghost m = label_msg(label@, ctx@, len as nat);
    let ghost q = m + seq![0x80u8] + Seq::new((55 - m.len()) as nat, |i: int| 0u8);
    proof {
        lemma_label_msg(label@, ctx@, len as nat);
        lemma_i2osp_len(8 * (64 + m.len()), 8);
    }
    let mut i: usize = 0;
    while i < 56
        invariant
            i <= 56,
            ll == label@.len(),
            cl == ctx@.len(),
            ll + cl <= 44,
            len <= 32,
            m =~= seq![0u8, len, (6 + ll) as u8] + LABEL_PREFIX@ + label@ + seq![cl as u8] + ctx@ + seq![1u8],
            q == m + seq![0x80u8] + Seq::new((55 - m.len()) as nat, |i: int| 0u8),
            forall|j: int| 0 <= j < i ==> b@[j] == #[trigger] q[j],
        decreases 56 - i,
    {
        b[i] = if i == 1 {
            len
        } else if i == 2 {
            (6 + ll) as u8
        } else if 3 <= i && i < 9 {
            LABEL_PREFIX[i - 3]
        } else if 9 <= i && i < 9 + ll {
            byte_at(label, i - 9)
        } else if i == 9 + ll {
            cl as u8
        } else if 10 + ll <= i && i < 10 + ll + cl {
            byte_at(ctx, i - 10 - ll)
        } else if i == 10 + ll + cl {
            1
        } else if i == 11 + ll + cl {
            0x80
        } else {
            0
        };
        i += 1;
    }
    let ghost b0 = b@;
    put_len(&mut b, 8 * (64 + 11 + ll as u64 + cl as u64));
    assert(b@ =~= q + i2osp(8 * (64 + m.len()), 8));
    b
}

/// HKDF-Expand-Label(secret, label, "", len) is the first `len` octets of the result, with its work.
#[ct::secret(secret)] #[ct::public(label, len)]
pub fn label_1(secret: &[u8; 32], label: &[u8], len: u8) -> (r: ([u8; 32], Ghost<nat>))
    requires
        label@.len() <= 44,
        1 <= len <= 32,
    ensures
        r.0@.take(len as int) == spec_hkdf_expand_label(secret@, label@, seq![], len as nat),
        r.1@ == c_label_1(),
{
    hide(spec_hmac_sha256);
    let z = [0u8; 1];
    let e = vstd::slice::slice_subrange(&z, 0, 0);
    assert(e@ =~= Seq::<u8>::empty());
    proof {
        lemma_label_msg(label@, e@, len as nat);
        lemma_label_1(secret@, label@, e@, len as nat);
    }
    // public, so not wiped
    let lb = label_block(label, e, len);
    let (r, Ghost(w)) = hmac_1(secret, Ghost(label_msg(label@, e@, len as nat)), &lb);
    (r, Ghost(64 + w))
}

/// HKDF-Expand-Label(secret, label, ctx, 32) of a 32-octet context: Derive-Secret for `ctx` a transcript hash.
#[ct::secret(secret, ctx)] #[ct::public(label)]
pub fn label_ctx(secret: &[u8; 32], label: &[u8], ctx: &[u8; 32]) -> (r: [u8; 32])
    requires
        label@.len() <= 12,
    ensures
        r@ == spec_hkdf_expand_label(secret@, label@, ctx@, 32),
{
    hide(spec_hmac_sha256);
    proof {
        lemma_label_msg(label@, ctx@, 32);
        lemma_label_1(secret@, label@, ctx@, 32);
    }
    let lb = label_block(label, ctx.as_slice(), 32);
    let (r, _) = hmac_1(secret, Ghost(label_msg(label@, ctx@, 32)), &lb);
    assert(r@.take(32) =~= r@);
    r
}

} // verus!
