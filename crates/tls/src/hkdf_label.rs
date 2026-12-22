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
use crypto::hmac::hmac_sha256_short;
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
    ((len + 31) / 32) as nat * (3 * il + 1000) + 2 * il + len + 100 + 2 * (ll + cl) + 21
}

/// `hkdf_label`, with its work: the buffer's allocation and the five copies.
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
    // One exact buffer (9b4 T11), made at its final length and written in place (crypto's `vec![0u8; n]` and
    // `copy_at`, a CT path for the secret context, 9t3): the length, the prefixed label, the context.
    let n = 2 + 1 + 6 + label.len() + 1 + context.len();
    let mut out: Vec<u8> = vec![0u8; n];
    let b0 = (len / 256) as u8;
    let b1 = (len % 256) as u8;
    let b2 = (6 + label.len()) as u8;
    let b3 = context.len() as u8;
    let hd = [b0, b1, b2];
    let cl = [b3];
    let ll = label.len();
    let ghost d0 = out@;
    let Ghost(w0) = copy_at(&mut out, 0, &hd);
    proof { assert(d0.take(0) =~= Seq::<u8>::empty()); lemma_copy_step(d0, out@, 0, hd@, Seq::empty()); }
    let ghost p1 = Seq::<u8>::empty() + hd@;
    let ghost d1 = out@;
    let Ghost(w1) = copy_at(&mut out, 3, &LABEL_PREFIX);
    proof { lemma_copy_step(d1, out@, 3, LABEL_PREFIX@, p1); }
    let ghost p2 = p1 + LABEL_PREFIX@;
    let ghost d2 = out@;
    let Ghost(w2) = copy_at(&mut out, 9, label);
    proof { lemma_copy_step(d2, out@, 9, label@, p2); }
    let ghost p3 = p2 + label@;
    let ghost d3 = out@;
    let Ghost(w3) = copy_at(&mut out, 9 + ll, &cl);
    proof { lemma_copy_step(d3, out@, 9 + ll, cl@, p3); }
    let ghost p4 = p3 + cl@;
    let ghost d4 = out@;
    let Ghost(w4) = copy_at(&mut out, 10 + ll, context);
    proof {
        lemma_copy_step(d4, out@, 10 + ll, context@, p4);
        assert(out@ =~= out@.take(n as int));
        assert(hd@ =~= seq![b0, b1, b2]);
        assert(cl@ =~= seq![b3]);
        assert(Seq::<u8>::empty() + hd@ =~= hd@);
        lemma_label_bytes(label@, context@, len, b0, b1, b2, b3);
    }
    (out, Ghost(n as nat + 1 + w0 + w1 + w2 + w3 + w4))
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

/// `hkdf_expand_label`, with its work (`c_expand_label`).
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
    let (info, Ghost(wl)) = hkdf_label_w(label, context, len as u16);
    let (r, Ghost(we)) = hkdf_expand_work(secret.as_slice(), info.as_slice(), len);
    proof {
        lemma_spec_hkdf_expand_len(secret@, info@, len as nat);
    }
    (r, Ghost(wl + we))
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

/// `hkdf_expand_label_32`, with its work: the expansion and the 32-octet copy.
#[ct::secret(secret, context)] #[ct::public(label)]
pub fn hkdf_expand_label_32_w(secret: &[u8; 32], label: &[u8], context: &[u8]) -> (r: ([u8; 32], Ghost<nat>))
    requires
        label_ok(label@),
        context@.len() <= 255,
    ensures
        r.0@ == spec_hkdf_expand_label(secret@, label@, context@, 32),
        r.1@ <= c_expand_label(label@.len(), context@.len(), 32) + 32,
{
    let (mut v, Ghost(we)) = hkdf_expand_label_w(secret, label, context, 32);
    let (r, Ghost(wt)) = take32(&mut v);
    assert(v@ == zeroed(32));
    (r, Ghost(we + wt))
}

/// HKDF-Expand-Label to 32 octets under a label of at most 12 octets and a context of nothing or one hash (`has`): the key
/// schedule's whole use of it. The HkdfLabel and the counter are at most 55 octets, so it is one HMAC over one fixed buffer:
/// constant loops, no allocation.
#[verifier::spinoff_prover]
#[ct::secret(secret, context)] #[ct::public(label, has)]
fn expand_short(secret: &[u8; 32], label: &[u8], context: &[u8; 32], has: bool) -> (r: [u8; 32])
    requires
        1 <= label@.len() <= 12,
    ensures
        r@ == spec_hkdf_expand_label(secret@, label@, if has { context@ } else { Seq::empty() }, 32),
{
    let ghost cx = if has { context@ } else { Seq::<u8>::empty() };
    let ll = label.len();
    let cn: usize = if has { 32 } else { 0 };
    let mut m = [0u8; 64];
    m[1] = 32;
    m[2] = 6 + ll as u8;
    m[3] = LABEL_PREFIX[0];
    m[4] = LABEL_PREFIX[1];
    m[5] = LABEL_PREFIX[2];
    m[6] = LABEL_PREFIX[3];
    m[7] = LABEL_PREFIX[4];
    m[8] = LABEL_PREFIX[5];
    let ghost hd = seq![0u8, 32u8, (6 + ll) as u8] + LABEL_PREFIX@;
    assert(m@.take(9) =~= hd);
    let mut j: usize = 0;
    while j < 12
        invariant
            j <= 12,
            ll == label@.len(),
            1 <= ll <= 12,
            hd.len() == 9,
            forall|x: int| 0 <= x < 9 ==> m@[x] == hd[x],
            forall|x: int| 0 <= x < j && x < ll ==> m@[9 + x] == #[trigger] label@[x],
        decreases 12 - j,
    {
        if j < ll {
            m[9 + j] = label[j];
        }
        j += 1;
    }
    m[9 + ll] = cn as u8;
    let ghost p = hd + label@ + seq![cn as u8];
    let mut k: usize = 0;
    while k < 32
        invariant
            k <= 32,
            1 <= ll <= 12,
            p.len() == 10 + ll,
            forall|x: int| 0 <= x < 10 + ll ==> m@[x] == p[x],
            forall|x: int| 0 <= x < k && has ==> m@[10 + ll + x] == #[trigger] context@[x],
        decreases 32 - k,
    {
        if has {
            m[10 + ll + k] = context[k];
        }
        k += 1;
    }
    let n = 10 + ll + cn;
    m[n] = 1;
    proof {
        assert(m@.take(n + 1) =~= p + cx + seq![1u8]);
        lemma_label_bytes(label@, cx, 32, 0, 32, (6 + ll) as u8, cn as u8);
        lemma_expand_32(secret@, spec_hkdf_label(label@, cx, 32));
    }
    let r = hmac_sha256_short(secret, &m, n + 1);
    wipe64(&mut m);
    assert(m@ == zeroed(64));
    r
}

#[ct::secret(secret, transcript_hash)] #[ct::public(label)]
pub fn derive_secret(secret: &[u8; 32], label: &[u8], transcript_hash: &[u8; 32]) -> (r: [u8; 32])
    requires
        1 <= label@.len() <= 12,
    ensures
        r@ == spec_hkdf_expand_label(secret@, label@, transcript_hash@, 32),
{
    expand_short(secret, label, transcript_hash, true)
}

/// `derive_secret` with no context (the Finished key).
#[ct::secret(secret)] #[ct::public(label)]
pub fn expand_label_no_context(secret: &[u8; 32], label: &[u8]) -> (r: [u8; 32])
    requires
        1 <= label@.len() <= 12,
    ensures
        r@ == spec_hkdf_expand_label(secret@, label@, Seq::empty(), 32),
{
    let z = [0u8; 32];
    expand_short(secret, label, &z, false)
}

} // verus!
