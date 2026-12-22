//! HKDF-Expand-Label to at most one hash (RFC 8446 §7.1) over fixed blocks: with an empty context and a label of at most
//! 44 octets it is one HMAC, four SHA-256 blocks. Every loop has a constant bound, so `ctmir`'s relative-cost run bounds
//! a budgeted caller by a constant (sc-budget-unticked), which `hkdf_expand_label_w`'s length-driven loops do not allow.
use crate::codes::*;
use crate::hkdf_label::*;
#[allow(unused_imports)]
use crate::pl::*;
use crate::transcript::{put_len, words_be};
#[cfg(verus_keep_ghost)]
use crate::transcript::{lemma_blocks_concat, lemma_blocks_one};
#[allow(unused_imports)]
use crypto::bytes::*;
#[allow(unused_imports)]
use crypto::hkdf::*;
#[allow(unused_imports)]
use crypto::hmac::*;
use crypto::sha256::*;
use byteq::wipe::*;
use vstd::prelude::*;

verus! {

/// HKDF-Expand's message for T(1): the HkdfLabel with an empty context, then the counter 1.
pub open spec fn label_msg(label: Seq<u8>, len: nat) -> Seq<u8> {
    spec_hkdf_label(label, seq![], len) + seq![1u8]
}

/// FIPS 180-4 §5.1.1's last block of a message that is one whole block and then `m`.
spec fn pad_block(m: Seq<u8>) -> Seq<u8> {
    m + seq![0x80u8] + Seq::new((55 - m.len()) as nat, |i: int| 0u8) + i2osp(8 * (64 + m.len()), 8)
}

/// `label_1`'s work (one unit per octet made, at least the loops' iterations): the label block's 64, the pads' 64, four `sha256_block`, two
/// `words_be`, the inner digest's 32 octets, and the wipes: the two pads, the two hash states, the inner digest and its block.
pub open spec fn c_label_1() -> nat {
    64 + 64 + 4 * c_compress() + 2 * 8 + 32 + (64 + 64 + 8 + 8 + 32 + 64)
}

/// SHA-256 of the block `p` and then at most 55 octets `m` is two compressions.
proof fn lemma_sha_two(p: Seq<u8>, m: Seq<u8>, blk: Seq<u8>)
    requires
        p.len() == 64,
        m.len() <= 55,
        blk == pad_block(m),
    ensures
        spec_sha256(p + m) == sha256_words_be(sha256_compress(sha256_compress(SHA256_H0@, p), blk)),
{
    hide(sha256_compress);
    lemma_i2osp_len(8 * (64 + m.len()), 8);
    assert((55 - (p + m).len() as int) % 64int == 55 - m.len());
    assert(sha256_pad(p + m) =~= p + blk);
    lemma_blocks_concat(SHA256_H0@, p, blk);
    lemma_blocks_one(SHA256_H0@, p);
    lemma_blocks_one(sha256_compress(SHA256_H0@, p), blk);
}

/// One output block of HKDF-Expand-Label is one HMAC over `label_msg`.
proof fn lemma_label_1(secret: Seq<u8>, label: Seq<u8>, len: nat)
    requires
        1 <= len <= 32,
    ensures
        spec_hkdf_expand_label(secret, label, seq![], len) == spec_hmac_sha256(secret, label_msg(label, len)).take(len as int),
{
    hide(spec_hmac_sha256);
    let info = spec_hkdf_label(label, seq![], len);
    assert((len + 31) / 32 == 1);
    reveal_with_fuel(hkdf_t, 2);
    reveal_with_fuel(hkdf_t_cat, 2);
    assert(Seq::<u8>::empty() + info + seq![1u8] =~= label_msg(label, len));
    assert(hkdf_t_cat(secret, info, 1) =~= hkdf_t(secret, info, 1));
}

/// `label_msg`'s octets.
proof fn lemma_label_msg(label: Seq<u8>, len: nat)
    requires
        label.len() <= 44,
        len <= 32,
    ensures
        label_msg(label, len) =~= seq![0u8, len as u8, (6 + label.len()) as u8] + LABEL_PREFIX@ + label + seq![0u8, 1u8],
{
    assert(len_width(255) == 1);
}

/// The padded block of `label_msg`.
#[ct::public(label, len)]
fn label_block(label: &[u8], len: u8) -> (r: [u8; 64])
    requires
        label@.len() <= 44,
        len <= 32,
    ensures
        r@ == pad_block(label_msg(label@, len as nat)),
{
    let mut b = [0u8; 64];
    let ll = label.len();
    let ghost m = label_msg(label@, len as nat);
    let ghost q = m + seq![0x80u8] + Seq::new((55 - m.len()) as nat, |i: int| 0u8);
    proof {
        lemma_label_msg(label@, len as nat);
        lemma_i2osp_len(8 * (64 + m.len()), 8);
    }
    let mut i: usize = 0;
    while i < 56
        invariant
            i <= 56,
            ll == label@.len(),
            ll <= 44,
            len <= 32,
            m =~= seq![0u8, len, (6 + ll) as u8] + LABEL_PREFIX@ + label@ + seq![0u8, 1u8],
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
            label[i - 9]
        } else if i == 10 + ll {
            1
        } else if i == 11 + ll {
            0x80
        } else {
            0
        };
        i += 1;
    }
    let ghost b0 = b@;
    put_len(&mut b, 8 * (64 + 11 + ll as u64));
    assert(b@ =~= q + i2osp(8 * (64 + m.len()), 8));
    b
}

/// The padded block of a 32-octet digest.
#[ct::secret(d)]
fn digest_block(d: &[u8; 32]) -> (r: [u8; 64])
    ensures
        r@ == pad_block(d@),
{
    let mut b = [0u8; 64];
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> b@[j] == d@[j],
            forall|j: int| i <= j < 64 ==> b@[j] == 0,
        decreases 32 - i,
    {
        b[i] = d[i];
        i += 1;
    }
    b[32] = 0x80;
    put_len(&mut b, 768);
    proof {
        lemma_i2osp_len(768, 8);
    }
    assert(b@ =~= pad_block(d@));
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
    hide(sha256_compress);
    hide(spec_sha256);
    hide(spec_hkdf_label);
    let mut ip = [0x36u8; 64];
    let mut op = [0x5cu8; 64];
    let ghost k0 = hmac_k0(secret@);
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> ip@[j] == secret@[j] ^ 0x36u8,
            forall|j: int| i <= j < 64 ==> ip@[j] == 0x36u8,
            forall|j: int| 0 <= j < i ==> op@[j] == secret@[j] ^ 0x5cu8,
            forall|j: int| i <= j < 64 ==> op@[j] == 0x5cu8,
        decreases 32 - i,
    {
        ip[i] = secret[i] ^ 0x36;
        op[i] = secret[i] ^ 0x5c;
        i += 1;
    }
    let ghost m = label_msg(label@, len as nat);
    let ghost ps = xor_bytes(k0, Seq::new(64, |j: int| 0x36u8));
    let ghost qs = xor_bytes(k0, Seq::new(64, |j: int| 0x5cu8));
    proof {
        assert(0u8 ^ 0x36u8 == 0x36u8) by (bit_vector);
        assert(0u8 ^ 0x5cu8 == 0x5cu8) by (bit_vector);
        assert(ip@ =~= ps);
        assert(op@ =~= qs);
        lemma_label_msg(label@, len as nat);
    }
    let lb = label_block(label, len);
    let mut h = SHA256_H0;
    sha256_block(&mut h, &ip);
    sha256_block(&mut h, &lb);
    let mut d = words_be(&h);
    let mut db = digest_block(&d);
    let mut g = SHA256_H0;
    sha256_block(&mut g, &op);
    sha256_block(&mut g, &db);
    let r = words_be(&g);
    proof {
        lemma_sha_two(ps, m, lb@);
        lemma_sha_two(qs, d@, db@);
        assert(r@ == spec_hmac_sha256(secret@, m));
        lemma_label_1(secret@, label@, len as nat);
    }
    // HMAC's pads, the hash states and the inner digest with its block are forgotten (tr-43); the label block is public.
    wipe64(&mut ip);
    wipe64(&mut op);
    wipe_u32x8(&mut h);
    wipe_u32x8(&mut g);
    wipe32(&mut d);
    wipe64(&mut db);
    assert(ip@ == zeroed(64) && op@ == zeroed(64) && d@ == zeroed(32) && db@ == zeroed(64));
    assert(forall|j: int| 0 <= j < 8 ==> h@[j] == 0 && g@[j] == 0);
    (r, Ghost(c_label_1()))
}

} // verus!
