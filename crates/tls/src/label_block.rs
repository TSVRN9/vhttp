//! The key schedule's HMACs (RFC 8446 §7.1, RFC 9001 §5.2) over fixed blocks: HKDF-Expand-Label to at most one hash, its
//! label and context at most 44 octets together, and HMAC or HKDF-Extract of at most 55 octets under a key of at most 64.
//! Each is one HMAC, four SHA-256 blocks. Every loop has a constant bound, so `ctmir`'s relative-cost run bounds a
//! budgeted caller by a constant (sc-budget-unticked), which `hkdf_expand_label_w`'s and `hmac_sha256`'s length-driven
//! loops do not allow.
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
use byteq::budget::{tick, Budget};
use byteq::wipe::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// HKDF-Expand's message for T(1): the HkdfLabel, then the counter 1.
pub open spec fn label_msg(label: Seq<u8>, ctx: Seq<u8>, len: nat) -> Seq<u8> {
    spec_hkdf_label(label, ctx, len) + seq![1u8]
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

/// `hmac_pad`'s part of `c_label_1`: all but the label block's 64.
spec fn c_hmac_pad() -> nat {
    (c_label_1() - 64) as nat
}

/// `sha256_empty`'s work: one `sha256_block` and one `words_be`.
pub open spec fn c_sha256_empty() -> nat {
    c_compress() + 8
}

/// `hmac_1`'s work: `c_label_1`'s, its message block in the label block's place, and that block's wipe.
pub open spec fn c_hmac_1() -> nat {
    c_label_1() + 64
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
        label_msg(label, ctx, len) =~= seq![0u8, len as u8, (6 + label.len()) as u8] + LABEL_PREFIX@ + label + seq![ctx.len() as u8]
            + ctx + seq![1u8],
{
    assert(len_width(255) == 1);
}

/// The padded block of `label_msg`.
#[ct::secret(ctx)] #[ct::public(label, len)]
fn label_block(label: &[u8], ctx: &[u8], len: u8, Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 64])
    requires
        old(bud).n() >= 56,
        label@.len() + ctx@.len() <= 44,
        len <= 32,
    ensures
        r@ == pad_block(label_msg(label@, ctx@, len as nat)),
        final(bud).n() == old(bud).n() - 56,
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
            old(bud).n() >= 56,
            bud.n() + i == old(bud).n(),
            ll == label@.len(),
            cl == ctx@.len(),
            ll + cl <= 44,
            len <= 32,
            m =~= seq![0u8, len, (6 + ll) as u8] + LABEL_PREFIX@ + label@ + seq![cl as u8] + ctx@ + seq![1u8],
            q == m + seq![0x80u8] + Seq::new((55 - m.len()) as nat, |i: int| 0u8),
            forall|j: int| 0 <= j < i ==> b@[j] == #[trigger] q[j],
        decreases 56 - i,
    {
        tick(Tracked(bud), 1);
        b[i] = if i == 1 {
            len
        } else if i == 2 {
            (6 + ll) as u8
        } else if 3 <= i && i < 9 {
            LABEL_PREFIX[i - 3]
        } else if 9 <= i && i < 9 + ll {
            label[i - 9]
        } else if i == 9 + ll {
            cl as u8
        } else if 10 + ll <= i && i < 10 + ll + cl {
            ctx[i - 10 - ll]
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

/// The padded block of a message of at most 55 octets.
#[ct::secret(d)]
fn msg_block(d: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 64])
    requires
        old(bud).n() >= 56,
        d@.len() <= 55,
    ensures
        r@ == pad_block(d@),
        final(bud).n() == old(bud).n() - 56,
{
    let mut b = [0u8; 64];
    let n = d.len();
    let mut i: usize = 0;
    while i < 56
        invariant
            i <= 56,
            old(bud).n() >= 56,
            bud.n() + i == old(bud).n(),
            n == d@.len(),
            n <= 55,
            forall|j: int| 0 <= j < i ==> b@[j] == if j < n {
                d@[j]
            } else if j == n {
                0x80u8
            } else {
                0u8
            },
        decreases 56 - i,
    {
        tick(Tracked(bud), 1);
        b[i] = if i < n {
            d[i]
        } else if i == n {
            0x80
        } else {
            0
        };
        i += 1;
    }
    put_len(&mut b, 8 * (64 + n as u64));
    proof {
        lemma_i2osp_len(8 * (64 + d@.len()), 8);
    }
    assert(b@ =~= pad_block(d@));
    b
}

/// HMAC-SHA256 under a key of at most 64 octets, `mb` the padded block of the message `m`.
#[ct::secret(key, mb)]
fn hmac_pad(key: &[u8], mb: &[u8; 64], Ghost(m): Ghost<Seq<u8>>, Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 32])
    requires
        old(bud).n() >= c_hmac_pad(),
        key@.len() <= 64,
        m.len() <= 55,
        mb@ == pad_block(m),
    ensures
        r@ == spec_hmac_sha256(key@, m),
        final(bud).n() == old(bud).n() - c_hmac_pad(),
{
    hide(sha256_compress);
    hide(spec_sha256);
    let mut ip = [0x36u8; 64];
    let mut op = [0x5cu8; 64];
    let ghost k0 = hmac_k0(key@);
    let n = key.len();
    let mut i: usize = 0;
    while i < 64
        invariant
            i <= 64,
            old(bud).n() >= c_hmac_pad(),
            bud.n() + i == old(bud).n(),
            n == key@.len(),
            n <= 64,
            k0 == hmac_k0(key@),
            forall|j: int| 0 <= j < i ==> ip@[j] == k0[j] ^ 0x36u8,
            forall|j: int| 0 <= j < i ==> op@[j] == k0[j] ^ 0x5cu8,
        decreases 64 - i,
    {
        tick(Tracked(bud), 1);
        let k: u8 = if i < n {
            key[i]
        } else {
            0
        };
        ip[i] = k ^ 0x36;
        op[i] = k ^ 0x5c;
        i += 1;
    }
    let ghost ps = xor_bytes(k0, Seq::new(64, |j: int| 0x36u8));
    let ghost qs = xor_bytes(k0, Seq::new(64, |j: int| 0x5cu8));
    assert(ip@ =~= ps);
    assert(op@ =~= qs);
    let mut h = SHA256_H0;
    sha256_block(&mut h, &ip, Tracked(bud));
    sha256_block(&mut h, mb, Tracked(bud));
    let mut d = words_be(&h, Tracked(bud));
    let mut db = msg_block(d.as_slice(), Tracked(bud));
    let mut g = SHA256_H0;
    sha256_block(&mut g, &op, Tracked(bud));
    sha256_block(&mut g, &db, Tracked(bud));
    let r = words_be(&g, Tracked(bud));
    proof {
        lemma_sha_two(ps, m, mb@);
        lemma_sha_two(qs, d@, db@);
    }
    // the wipes make no loop: the rest of what `c_label_1` counts for them
    tick(Tracked(bud), 216);
    // HMAC's pads, the hash states and the inner digest with its block are forgotten (tr-43); the message block is the
    // caller's.
    wipe64(&mut ip);
    wipe64(&mut op);
    wipe_u32x8(&mut h);
    wipe_u32x8(&mut g);
    wipe32(&mut d);
    wipe64(&mut db);
    assert(ip@ == zeroed(64) && op@ == zeroed(64) && d@ == zeroed(32) && db@ == zeroed(64));
    assert(forall|j: int| 0 <= j < 8 ==> h@[j] == 0 && g@[j] == 0);
    r
}

/// HKDF-Expand-Label(secret, label, ctx, len) is the first `len` octets of the result, with its work.
#[ct::secret(secret, ctx)] #[ct::public(label, len)]
pub fn label_ctx_1(secret: &[u8; 32], label: &[u8], ctx: &[u8], len: u8, Tracked(bud): Tracked<&mut Budget>) -> (r: ([u8; 32], Ghost<nat>))
    requires
        old(bud).n() >= c_label_1(),
        label@.len() + ctx@.len() <= 44,
        1 <= len <= 32,
    ensures
        r.0@.take(len as int) == spec_hkdf_expand_label(secret@, label@, ctx@, len as nat),
        r.1@ == c_label_1(),
        final(bud).n() == old(bud).n() - r.1@,
{
    hide(spec_hmac_sha256);
    hide(spec_hkdf_label);
    let ghost m = label_msg(label@, ctx@, len as nat);
    proof {
        lemma_label_msg(label@, ctx@, len as nat);
        lemma_label_1(secret@, label@, ctx@, len as nat);
    }
    // The label block stays: its label and its context (a transcript hash) are public.
    let lb = label_block(label, ctx, len, Tracked(bud));
    // the label block's 8 length octets, made without a loop
    tick(Tracked(bud), 8);
    (hmac_pad(secret.as_slice(), &lb, Ghost(m), Tracked(bud)), Ghost(c_label_1()))
}

/// `label_ctx_1` with an empty context.
#[ct::secret(secret)] #[ct::public(label, len)]
pub fn label_1(secret: &[u8; 32], label: &[u8], len: u8, Tracked(bud): Tracked<&mut Budget>) -> (r: ([u8; 32], Ghost<nat>))
    requires
        old(bud).n() >= c_label_1(),
        label@.len() <= 44,
        1 <= len <= 32,
    ensures
        r.0@.take(len as int) == spec_hkdf_expand_label(secret@, label@, seq![], len as nat),
        r.1@ == c_label_1(),
        final(bud).n() == old(bud).n() - r.1@,
{
    hide(spec_hkdf_expand_label);
    // no `[u8; 0]`: ctmir refuses unit-like arrays
    let e = slice_subrange(label, 0, 0);
    assert(e@ =~= Seq::<u8>::empty());
    label_ctx_1(secret, label, e, len, Tracked(bud))
}

/// HMAC-SHA256 of at most 55 octets under a key of at most 64, with its work.
#[ct::secret(key, msg)]
pub fn hmac_1(key: &[u8], msg: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: ([u8; 32], Ghost<nat>))
    requires
        old(bud).n() >= c_hmac_1(),
        key@.len() <= 64,
        msg@.len() <= 55,
    ensures
        r.0@ == spec_hmac_sha256(key@, msg@),
        r.1@ == c_hmac_1(),
        final(bud).n() == old(bud).n() - r.1@,
{
    hide(spec_hmac_sha256);
    let mut mb = msg_block(msg, Tracked(bud));
    let r = hmac_pad(key, &mb, Ghost(msg@), Tracked(bud));
    // the message block's 8 length octets and its wipe, made without a loop
    tick(Tracked(bud), 8 + 64);
    wipe64(&mut mb);
    assert(mb@ == zeroed(64));
    (r, Ghost(c_hmac_1()))
}

/// HKDF-Extract (RFC 5869 §2.2) of at most 55 octets under a salt of at most 64, with its work: one HMAC.
#[ct::secret(salt, ikm)]
pub fn extract_1(salt: &[u8], ikm: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: ([u8; 32], Ghost<nat>))
    requires
        old(bud).n() >= c_hmac_1(),
        salt@.len() <= 64,
        ikm@.len() <= 55,
    ensures
        r.0@ == spec_hkdf_extract(salt@, ikm@),
        r.1@ == c_hmac_1(),
        final(bud).n() == old(bud).n() - r.1@,
{
    hmac_1(salt, ikm, Tracked(bud))
}

/// SHA-256 of the empty string (Derive-Secret's "" transcript): one block.
pub fn sha256_empty(Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 32])
    requires
        old(bud).n() >= c_sha256_empty(),
    ensures
        r@ == spec_sha256(seq![]),
        final(bud).n() == old(bud).n() - c_sha256_empty(),
{
    hide(sha256_compress);
    let mut b = [0u8; 64];
    b[0] = 0x80;
    put_len(&mut b, 0);
    let mut h = SHA256_H0;
    sha256_block(&mut h, &b, Tracked(bud));
    proof {
        lemma_i2osp_len(0, 8);
        assert(sha256_pad(seq![]) =~= b@);
        lemma_blocks_one(SHA256_H0@, b@);
    }
    words_be(&h, Tracked(bud))
}

} // verus!
