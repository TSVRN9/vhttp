//! HMAC-SHA-256 under a 32-octet key over padded blocks of fixed number: what HKDF-Expand-Label, HKDF-Extract, the Finished
//! MAC and RFC 6979 need. `hmac`'s general code hashes a message of any length, so its shipped code carries a loop, a
//! tail and a padding case per call; here every loop has a constant bound and each MAC is a fixed run of `compress`, which
//! `ctmir`'s relative cost bounds by a constant and CT-ASM judges in a fraction of the steps (docs/areas/cl-ctasmmerge.md).
#[allow(unused_imports)]
use crate::bytes::*;
#[allow(unused_imports)]
use crate::hmac::*;
use crate::sha256::*;
use byteq::wipe::*;
use vstd::prelude::*;

verus! {

/// FIPS 180-4 §5.1.1's last block of a message that is `w` octets of whole blocks and then `m`.
pub open spec fn pad_block(w: nat, m: Seq<u8>) -> Seq<u8> {
    m + seq![0x80u8] + Seq::new((55 - m.len()) as nat, |i: int| 0u8) + i2osp(8 * (w + m.len()), 8)
}

/// `sha256_blocks` over a block-aligned prefix and then the rest is `sha256_blocks` over both.
pub proof fn lemma_blocks_concat(h: Seq<u32>, a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() % 64 == 0,
    ensures
        sha256_blocks(h, a + b) == sha256_blocks(sha256_blocks(h, a), b),
    decreases a.len(),
{
    hide(sha256_compress);
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert(a.len() >= 64 && (a.len() - 64) % 64 == 0);
        assert((a + b).take(64) =~= a.take(64));
        assert((a + b).skip(64) =~= a.skip(64) + b);
        lemma_blocks_concat(sha256_compress(h, a.take(64)), a.skip(64), b);
    }
}

/// `sha256_blocks` over one block is one compression.
pub proof fn lemma_blocks_one(h: Seq<u32>, blk: Seq<u8>)
    requires
        blk.len() == 64,
    ensures
        sha256_blocks(h, blk) == sha256_compress(h, blk),
{
    hide(sha256_compress);
    assert(blk.take(64) =~= blk);
    let e = blk.skip(64);
    assert(e.len() == 0);
    assert(sha256_blocks(sha256_compress(h, blk), e) == sha256_compress(h, blk));
}

/// SHA-256 of the whole blocks `w` and then at most 55 octets `m` is one compression after `w`'s blocks.
proof fn lemma_sha_tail(w: Seq<u8>, m: Seq<u8>)
    requires
        w.len() % 64 == 0,
        m.len() <= 55,
    ensures
        pad_block(w.len(), m).len() == 64,
        spec_sha256(w + m) == sha256_words_be(
            sha256_compress(sha256_blocks(SHA256_H0@, w), pad_block(w.len(), m)),
        ),
{
    hide(sha256_compress);
    let blk = pad_block(w.len(), m);
    lemma_i2osp_len(8 * (w.len() + m.len()), 8);
    assert((55 - (w + m).len() as int) % 64int == 55 - m.len());
    assert(sha256_pad(w + m) =~= w + blk);
    lemma_blocks_concat(SHA256_H0@, w, blk);
    lemma_blocks_one(sha256_blocks(SHA256_H0@, w), blk);
}

/// The hash states after HMAC's two pad blocks under `key`: ipad's, then opad's.
pub open spec fn hmac_pads(key: Seq<u8>) -> (Seq<u32>, Seq<u32>) {
    (
        sha256_compress(SHA256_H0@, xor_bytes(hmac_k0(key), Seq::new(64, |i: int| 0x36u8))),
        sha256_compress(SHA256_H0@, xor_bytes(hmac_k0(key), Seq::new(64, |i: int| 0x5cu8))),
    )
}

/// The MAC from the inner state `h` after the padded message, and the outer pad's state `g`.
pub open spec fn hmac_fin(h: Seq<u32>, g: Seq<u32>) -> Seq<u8> {
    sha256_words_be(sha256_compress(g, pad_block(64, sha256_words_be(h))))
}

/// HMAC of the whole blocks `w` and then `m`, from the two pads' states.
proof fn lemma_hmac(key: Seq<u8>, w: Seq<u8>, m: Seq<u8>)
    requires
        key.len() == 32,
        w.len() % 64 == 0,
        m.len() <= 55,
    ensures
        ({
            let (h, g) = hmac_pads(key);
            spec_hmac_sha256(key, w + m) == hmac_fin(
                sha256_compress(sha256_blocks(h, w), pad_block(64 + w.len(), m)),
                g,
            )
        }),
{
    hide(sha256_compress);
    hide(spec_sha256);
    let k0 = hmac_k0(key);
    let ps = xor_bytes(k0, Seq::new(64, |i: int| 0x36u8));
    let qs = xor_bytes(k0, Seq::new(64, |i: int| 0x5cu8));
    let d = spec_sha256(ps + (w + m));
    assert(ps + (w + m) =~= (ps + w) + m);
    lemma_sha_tail(ps + w, m);
    lemma_blocks_concat(SHA256_H0@, ps, w);
    lemma_blocks_one(SHA256_H0@, ps);
    lemma_spec_sha256_len(ps + (w + m));
    lemma_sha_tail(qs, d);
    lemma_blocks_one(SHA256_H0@, qs);
}

/// Writes the 64-bit big-endian `bits` at b[56..64].
#[ct::secret(b)] #[ct::public(bits)]
pub fn put_len(b: &mut [u8; 64], bits: u64)
    ensures
        forall|j: int| 0 <= j < 56 ==> final(b)@[j] == old(b)@[j],
        forall|j: int| 56 <= j < 64 ==> final(b)@[j] == i2osp(bits as nat, 8)[j - 56],
{
    b[56] = (bits >> 56) as u8;
    b[57] = (bits >> 48) as u8;
    b[58] = (bits >> 40) as u8;
    b[59] = (bits >> 32) as u8;
    b[60] = (bits >> 24) as u8;
    b[61] = (bits >> 16) as u8;
    b[62] = (bits >> 8) as u8;
    b[63] = bits as u8;
    proof {
        lemma_i2osp_be8(bits);
    }
}

/// The padded block of the 32 octets `d` after one block (HMAC's pad).
#[ct::secret(d)]
fn block_32(d: &[u8; 32]) -> (r: [u8; 64])
    ensures
        r@ == pad_block(64, d@),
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
    assert(b@ =~= pad_block(64, d@));
    b
}

/// The padded block of `d || c`, 33 octets, after one block.
#[ct::secret(d)] #[ct::public(c)]
fn block_33(d: &[u8; 32], c: u8) -> (r: [u8; 64])
    ensures
        r@ == pad_block(64, d@ + seq![c]),
{
    let mut b = block_32(d);
    b[32] = c;
    b[33] = 0x80;
    put_len(&mut b, 776);
    proof {
        lemma_i2osp_len(776, 8);
        lemma_i2osp_len(768, 8);
    }
    assert(b@ =~= pad_block(64, d@ + seq![c]));
    b
}

/// `hmac_key`'s work: the pads' 64 octets, two `compress`, and their wipes.
pub open spec fn c_hmac_key() -> nat {
    64 + 2 * c_compress() + 128
}

/// `hmac_out`'s work: two `words_be`, the inner digest's 32 octets, one `compress`, and the wipes.
pub open spec fn c_hmac_out() -> nat {
    2 * 8 + 32 + c_compress() + (8 + 8 + 32 + 64)
}

/// The work of an HMAC over `n` padded message blocks.
pub open spec fn c_hmac_n(n: nat) -> nat {
    c_hmac_key() + n * c_compress() + c_hmac_out()
}

/// The states after HMAC's two pad blocks.
#[ct::secret(key)]
#[inline(never)]
fn hmac_key(key: &[u8; 32]) -> (r: (([u32; 8], [u32; 8]), Ghost<nat>))
    ensures
        (r.0.0@, r.0.1@) == hmac_pads(key@),
        r.1@ == c_hmac_key(),
{
    hide(sha256_compress);
    let mut ip = [0x36u8; 64];
    let mut op = [0x5cu8; 64];
    let ghost k0 = hmac_k0(key@);
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> ip@[j] == key@[j] ^ 0x36u8,
            forall|j: int| i <= j < 64 ==> ip@[j] == 0x36u8,
            forall|j: int| 0 <= j < i ==> op@[j] == key@[j] ^ 0x5cu8,
            forall|j: int| i <= j < 64 ==> op@[j] == 0x5cu8,
        decreases 32 - i,
    {
        ip[i] = key[i] ^ 0x36;
        op[i] = key[i] ^ 0x5c;
        i += 1;
    }
    proof {
        assert(0u8 ^ 0x36u8 == 0x36u8) by (bit_vector);
        assert(0u8 ^ 0x5cu8 == 0x5cu8) by (bit_vector);
        assert(ip@ =~= xor_bytes(k0, Seq::new(64, |j: int| 0x36u8)));
        assert(op@ =~= xor_bytes(k0, Seq::new(64, |j: int| 0x5cu8)));
    }
    let mut h = SHA256_H0;
    let mut g = SHA256_H0;
    let _ = compress(&mut h, &ip);
    let _ = compress(&mut g, &op);
    // The key's pads are forgotten (tr-43); the states are the caller's to wipe.
    wipe64(&mut ip);
    wipe64(&mut op);
    assert(ip@ == zeroed(64) && op@ == zeroed(64));
    ((h, g), Ghost(c_hmac_key()))
}

/// The MAC from the inner and the outer state; both are wiped.
#[ct::secret(h, g)]
#[inline(never)]
fn hmac_out(h: &mut [u32; 8], g: &mut [u32; 8]) -> (r: ([u8; 32], Ghost<nat>))
    ensures
        r.0@ == hmac_fin(old(h)@, old(g)@),
        r.1@ == c_hmac_out(),
{
    hide(sha256_compress);
    let (mut d, _) = words_be(h);
    let mut db = block_32(&d);
    let _ = compress(g, &db);
    let (r, _) = words_be(g);
    // The hash states and the inner digest with its block are forgotten (tr-43).
    wipe_u32x8(h);
    wipe_u32x8(g);
    wipe32(&mut d);
    wipe64(&mut db);
    assert(d@ == zeroed(32) && db@ == zeroed(64) && (forall|j: int| 0 <= j < 8 ==> h@[j] == 0 && g@[j] == 0));
    (r, Ghost(c_hmac_out()))
}

/// HMAC-SHA-256 of the message `m` of at most 55 octets, whose padded block is `b`, with its work.
#[ct::secret(key, b)]
#[inline(never)]
pub fn hmac_1(key: &[u8; 32], Ghost(m): Ghost<Seq<u8>>, b: &[u8; 64]) -> (r: ([u8; 32], Ghost<nat>))
    requires
        m.len() <= 55,
        b@ == pad_block(64, m),
    ensures
        r.0@ == spec_hmac_sha256(key@, m),
        r.1@ == c_hmac_n(1),
{
    hide(sha256_compress);
    hide(spec_hmac_sha256);
    let ((mut h, mut g), _) = hmac_key(key);
    proof {
        let e = Seq::<u8>::empty();
        lemma_hmac(key@, e, m);
        assert(e + m =~= m);
        assert(sha256_blocks(h@, e) == h@);
    }
    let _ = compress(&mut h, b);
    let (r, _) = hmac_out(&mut h, &mut g);
    (r, Ghost(c_hmac_n(1)))
}

/// HMAC-SHA-256 of the block `a` and then `m` of at most 55 octets, whose padded block is `b`, with its work.
#[ct::secret(key, a, b)]
#[inline(never)]
pub fn hmac_2(key: &[u8; 32], a: &[u8; 64], Ghost(m): Ghost<Seq<u8>>, b: &[u8; 64]) -> (r: ([u8; 32], Ghost<nat>))
    requires
        m.len() <= 55,
        b@ == pad_block(128, m),
    ensures
        r.0@ == spec_hmac_sha256(key@, a@ + m),
        r.1@ == c_hmac_n(2),
{
    hide(sha256_compress);
    hide(spec_hmac_sha256);
    let ((mut h, mut g), _) = hmac_key(key);
    proof {
        lemma_hmac(key@, a@, m);
        lemma_blocks_one(h@, a@);
    }
    let _ = compress(&mut h, a);
    let _ = compress(&mut h, b);
    let (r, _) = hmac_out(&mut h, &mut g);
    (r, Ghost(c_hmac_n(2)))
}

/// HMAC-SHA-256 of 32 octets, with its work: HKDF-Extract under a 32-octet salt, the Finished MAC, RFC 6979's `V`.
#[ct::secret(key, m)]
pub fn hmac_32(key: &[u8; 32], m: &[u8; 32]) -> (r: ([u8; 32], Ghost<nat>))
    ensures
        r.0@ == spec_hmac_sha256(key@, m@),
        r.1@ == 32 + 64 + c_hmac_n(1),
{
    hide(spec_hmac_sha256);
    let mut b = block_32(m);
    let (r, _) = hmac_1(key, Ghost(m@), &b);
    wipe64(&mut b);
    assert(b@ == zeroed(64));
    (r, Ghost(32 + 64 + c_hmac_n(1)))
}

/// HMAC-SHA-256 of `m || c`, 33 octets, with its work.
#[ct::secret(key, m)] #[ct::public(c)]
pub fn hmac_33(key: &[u8; 32], m: &[u8; 32], c: u8) -> (r: ([u8; 32], Ghost<nat>))
    ensures
        r.0@ == spec_hmac_sha256(key@, m@ + seq![c]),
        r.1@ == 32 + 64 + c_hmac_n(1),
{
    hide(spec_hmac_sha256);
    let mut b = block_33(m, c);
    let (r, _) = hmac_1(key, Ghost(m@ + seq![c]), &b);
    wipe64(&mut b);
    assert(b@ == zeroed(64));
    (r, Ghost(32 + 64 + c_hmac_n(1)))
}

/// HMAC-SHA-256 of `v || sep || x || y`, 97 octets, with its work: RFC 6979 §3.2 steps d and f.
#[ct::secret(key, v, x, y)] #[ct::public(sep)]
pub fn hmac_97(key: &[u8; 32], v: &[u8; 32], sep: u8, x: &[u8; 32], y: &[u8; 32]) -> (r: ([u8; 32], Ghost<nat>))
    ensures
        r.0@ == spec_hmac_sha256(key@, v@ + seq![sep] + x@ + y@),
        r.1@ == 32 + 128 + c_hmac_n(2),
{
    hide(spec_hmac_sha256);
    let mut a = [0u8; 64];
    let mut b = [0u8; 64];
    a[32] = sep;
    b[0] = x[31];
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            a@[32] == sep,
            b@[0] == x@[31],
            forall|j: int| 0 <= j < i ==> a@[j] == v@[j] && b@[1 + j] == y@[j],
            forall|j: int| 0 <= j < i && j < 31 ==> a@[33 + j] == x@[j],
            forall|j: int| 33 <= j < 64 ==> b@[j] == 0,
        decreases 32 - i,
    {
        a[i] = v[i];
        if i < 31 {
            a[33 + i] = x[i];
        }
        b[1 + i] = y[i];
        i += 1;
    }
    b[33] = 0x80;
    put_len(&mut b, 1288);
    let ghost m = seq![x@[31]] + y@;
    proof {
        lemma_i2osp_len(1288, 8);
        assert(b@ =~= pad_block(128, m));
        assert(a@ + m =~= v@ + seq![sep] + x@ + y@);
    }
    let (r, _) = hmac_2(key, &a, Ghost(m), &b);
    wipe64(&mut a);
    wipe64(&mut b);
    assert(a@ == zeroed(64) && b@ == zeroed(64));
    (r, Ghost(32 + 128 + c_hmac_n(2)))
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn arr(s: u8) -> [u8; 32] {
        core::array::from_fn(|i| s.wrapping_mul(31).wrapping_add(i as u8 * 7))
    }

    /// The fixed forms against the general HMAC (`hmac::tests` has RFC 4231's vectors for that one).
    #[test]
    fn fixed_is_general() {
        for s in 0..=255u8 {
            let (k, v, x, y) = (arr(s), arr(s ^ 1), arr(s ^ 2), arr(s ^ 3));
            assert_eq!(hmac_32(&k, &v).0, hmac_sha256(&k, &v));
            assert_eq!(hmac_33(&k, &v, s).0, hmac_sha256(&k, &[&v[..], &[s]].concat()));
            assert_eq!(hmac_97(&k, &v, s, &x, &y).0, hmac_sha256(&k, &[&v[..], &[s], &x, &y].concat()));
        }
    }
}
