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
use crypto::bytes::copy_at;
use byteq::wipe::*;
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

/// One `copy_at` step: the written prefix grows by `src`.
proof fn lemma_copy_step(d0: Seq<u8>, d1: Seq<u8>, at: int, src: Seq<u8>, p: Seq<u8>)
    requires
        0 <= at,
        at + src.len() <= d0.len(),
        d0.take(at) == p,
        d1 == d0.take(at) + src + d0.skip(at + src.len()),
    ensures
        d1.len() == d0.len(),
        d1.take(at + src.len()) == p + src,
{
    assert(d1.take(at + src.len()) =~= p + src);
}

/// The written bytes are the §7.1 HkdfLabel.
proof fn lemma_label_bytes(label: Seq<u8>, context: Seq<u8>, len: u16, b0: u8, b1: u8, b2: u8, b3: u8)
    requires
        label_ok(label),
        context.len() <= 255,
        b0 == (len / 256) as u8,
        b1 == (len % 256) as u8,
        b2 == (6 + label.len()) as u8,
        b3 == context.len() as u8,
    ensures
        seq![b0, b1, b2] + LABEL_PREFIX@ + label + seq![b3] + context == spec_hkdf_label(label, context, len as nat),
{
    assert(len_width(255) == 1);
    assert(seq![b0, b1, b2] + LABEL_PREFIX@ + label + seq![b3] + context =~= spec_hkdf_label(label, context, len as nat));
}

#[ct::secret(context)] #[ct::public(label, len)]
pub fn hkdf_label(label: &[u8], context: &[u8], len: u16) -> (r: Vec<u8>)
    requires
        label_ok(label@),
        context@.len() <= 255,
    ensures
        r@ == spec_hkdf_label(label@, context@, len as nat),
        r@.len() <= 2 + 1 + 255 + 1 + 255,
{
    hkdf_label_w(label, context, len).0
}

/// `hkdf_expand_label_w`'s work (AEAD-COST, one unit per loop iteration and per allocated octet): the HkdfLabel
/// (`ll`-octet label, `cl`-octet context) and one HKDF-Expand to `len` octets over it.
pub open spec fn c_expand_label(ll: nat, cl: nat, len: nat) -> nat {
    let il = 10 + ll + cl;
    ((len + 31) / 32) as nat * (3 * il + 1100) + 2 * il + len + 100 + 2 * (ll + cl) + 21
}

/// `hkdf_label`, with its work: the buffer's allocation and `hkdf_label_into`'s five copies.
#[ct::secret(context)] #[ct::public(label, len)]
pub fn hkdf_label_w(label: &[u8], context: &[u8], len: u16) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        label_ok(label@),
        context@.len() <= 255,
    ensures
        r.0@ == spec_hkdf_label(label@, context@, len as nat),
        r.0@.len() <= 2 + 1 + 255 + 1 + 255,
        r.0@.len() == 10 + label@.len() + context@.len(),
        r.1@ == 2 * (label@.len() + context@.len()) + 21,
{
    // One exact buffer (9b4 T11), made at its final length and written in place.
    let n = 2 + 1 + 6 + label.len() + 1 + context.len();
    let mut out: Vec<u8> = vec![0u8; n];
    let Ghost(w) = hkdf_label_into(label, context, len, out.as_mut_slice());
    assert(out@ =~= out@.take(n as int));
    (out, Ghost(n as nat + 1 + w))
}

/// The HkdfLabel into `out[..10 + label.len() + context.len()]`, the rest unchanged, with its work (the five copies):
/// crypto's `copy_at`, a CT path for the secret context (9t3).
#[ct::secret(context, out)] #[ct::public(label, len)]
pub fn hkdf_label_into(label: &[u8], context: &[u8], len: u16, out: &mut [u8]) -> (w: Ghost<nat>)
    requires
        label_ok(label@),
        context@.len() <= 255,
        old(out)@.len() >= 10 + label@.len() + context@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@.take(10 + label@.len() + context@.len() as int) == spec_hkdf_label(label@, context@, len as nat),
        w@ == 10 + label@.len() + context@.len(),
{
    // the length, the prefixed label, the context
    let b0 = (len / 256) as u8;
    let b1 = (len % 256) as u8;
    let b2 = (6 + label.len()) as u8;
    let b3 = context.len() as u8;
    let hd = [b0, b1, b2];
    let cl = [b3];
    let ll = label.len();
    let ghost d0 = out@;
    let Ghost(w0) = copy_at(out, 0, &hd);
    proof { assert(d0.take(0) =~= Seq::<u8>::empty()); lemma_copy_step(d0, out@, 0, hd@, Seq::empty()); }
    let ghost p1 = Seq::<u8>::empty() + hd@;
    let ghost d1 = out@;
    let Ghost(w1) = copy_at(out, 3, &LABEL_PREFIX);
    proof { lemma_copy_step(d1, out@, 3, LABEL_PREFIX@, p1); }
    let ghost p2 = p1 + LABEL_PREFIX@;
    let ghost d2 = out@;
    let Ghost(w2) = copy_at(out, 9, label);
    proof { lemma_copy_step(d2, out@, 9, label@, p2); }
    let ghost p3 = p2 + label@;
    let ghost d3 = out@;
    let Ghost(w3) = copy_at(out, 9 + ll, &cl);
    proof { lemma_copy_step(d3, out@, 9 + ll, cl@, p3); }
    let ghost p4 = p3 + cl@;
    let ghost d4 = out@;
    let Ghost(w4) = copy_at(out, 10 + ll, context);
    proof {
        lemma_copy_step(d4, out@, 10 + ll, context@, p4);
        assert(hd@ =~= seq![b0, b1, b2]);
        assert(cl@ =~= seq![b3]);
        assert(Seq::<u8>::empty() + hd@ =~= hd@);
        lemma_label_bytes(label@, context@, len, b0, b1, b2, b3);
    }
    Ghost(w0 + w1 + w2 + w3 + w4)
}

#[ct::secret(secret, context)] #[ct::public(label, len)]
pub fn hkdf_expand_label(secret: &[u8; 32], label: &[u8], context: &[u8], len: usize) -> (r: Vec<u8>)
    requires
        label_ok(label@),
        context@.len() <= 255,
        len <= 8160,
    ensures
        r@ == spec_hkdf_expand_label(secret@, label@, context@, len as nat),
        r@.len() == len,
{
    hkdf_expand_label_w(secret, label, context, len).0
}

/// `hkdf_expand_label`, with its work (`c_expand_label`): `len` octets allocated, then `hkdf_expand_label_into`.
#[ct::secret(secret, context)] #[ct::public(label, len)]
pub fn hkdf_expand_label_w(secret: &[u8; 32], label: &[u8], context: &[u8], len: usize) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        label_ok(label@),
        context@.len() <= 255,
        len <= 8160,
    ensures
        r.0@ == spec_hkdf_expand_label(secret@, label@, context@, len as nat),
        r.0@.len() == len,
        r.1@ <= c_expand_label(label@.len(), context@.len(), len as nat),
{
    let mut r: Vec<u8> = vec![0u8; len];
    let w = hkdf_expand_label_into(secret, label, context, r.as_mut_slice());
    proof {
        lemma_spec_hkdf_expand_len(secret@, spec_hkdf_label(label@, context@, len as nat), len as nat);
    }
    (r, w)
}

/// HKDF-Expand-Label into `out`, `out.len()` octets, with its work (`c_expand_label`): a CT root that allocates
/// nothing (CTASM-R17). The HkdfLabel (at most 2 + 1 + 255 + 1 + 255 = 514 octets) and HKDF-Expand's scratch (33
/// more) are on the stack.
#[ct::secret(secret, context, out)] #[ct::public(label)]
#[inline(never)]
pub fn hkdf_expand_label_into(secret: &[u8; 32], label: &[u8], context: &[u8], out: &mut [u8]) -> (w: Ghost<nat>)
    requires
        label_ok(label@),
        context@.len() <= 255,
        old(out)@.len() <= 8160,
    ensures
        final(out)@ == spec_hkdf_expand_label(secret@, label@, context@, old(out)@.len() as nat),
        w@ <= c_expand_label(label@.len(), context@.len(), old(out)@.len() as nat),
{
    let len = out.len();
    let n = 10 + label.len() + context.len();
    let mut info = [0u8; 514];
    let Ghost(wl) = hkdf_label_into(label, context, len as u16, &mut info);
    let is = vstd::slice::slice_subrange(&info, 0, n);
    let mut buf = [0u8; 547];
    let Ghost(we) = hkdf_expand_into(secret.as_slice(), is, &mut buf, out);
    proof {
        assert(is@ == info@.take(n as int));
    }
    Ghost(wl + we)
}

/// HKDF-Expand-Label with Length = Hash.length = 32, as an array.
#[ct::secret(secret, context)] #[ct::public(label)]
pub fn hkdf_expand_label_32(secret: &[u8; 32], label: &[u8], context: &[u8]) -> (r: [u8; 32])
    requires
        label_ok(label@),
        context@.len() <= 255,
    ensures
        r@ == spec_hkdf_expand_label(secret@, label@, context@, 32),
{
    hkdf_expand_label_32_w(secret, label, context).0
}

/// `hkdf_expand_label_32`, with its work: `hkdf_expand_label_into` on a stack array.
#[ct::secret(secret, context)] #[ct::public(label)]
pub fn hkdf_expand_label_32_w(secret: &[u8; 32], label: &[u8], context: &[u8]) -> (r: ([u8; 32], Ghost<nat>))
    requires
        label_ok(label@),
        context@.len() <= 255,
    ensures
        r.0@ == spec_hkdf_expand_label(secret@, label@, context@, 32),
        r.1@ <= c_expand_label(label@.len(), context@.len(), 32) + 32,
{
    let mut r = [0u8; 32];
    let Ghost(we) = hkdf_expand_label_into(secret, label, context, &mut r);
    (r, Ghost(we + 32))
}

#[ct::secret(secret, transcript_hash)] #[ct::public(label)]
#[inline(never)]
pub fn derive_secret(secret: &[u8; 32], label: &[u8], transcript_hash: &[u8; 32]) -> (r: [u8; 32])
    requires
        label_ok(label@),
    ensures
        r@ == spec_hkdf_expand_label(secret@, label@, transcript_hash@, 32),
{
    hkdf_expand_label_32(secret, label, transcript_hash.as_slice())
}

} // verus!
