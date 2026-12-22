//! HMAC-SHA-256 under a 32-octet key over padded blocks of fixed number: what HKDF-Expand-Label, HKDF-Extract, the Finished
//! MAC and RFC 6979 need. `hmac`'s general code hashes a message of any length, so its shipped code carries a loop, a
//! tail and a padding case per call; here every loop has a constant bound and each MAC is a fixed run of `compress`, which
//! `ctmir`'s relative cost bounds by a constant and CT-ASM judges in a fraction of the steps (docs/design/ct-asm.md).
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
#[inline(never)]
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

/// The work of an HMAC over `n` padded message blocks: `n + 3` steps (HMAC's two pads and the digest's block beside the
/// message's), each one `compress` and a loop of at most 32 octets; the inner digest and the MAC; the wipes.
pub open spec fn c_hmac_n(n: nat) -> nat {
    (n + 3) * (1 + 32 + c_compress()) + 2 * 8 + (8 + 32 + 64)
}

/// HMAC's pad under `key`: K0 xor 64 octets `c`.
#[ct::secret(key)] #[ct::public(c)]
#[inline(never)]
fn pad_key(key: &[u8; 32], c: u8) -> (r: [u8; 64])
    ensures
        r@ == xor_bytes(hmac_k0(key@), Seq::new(64, |i: int| c)),
{
    let mut b = [c; 64];
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> b@[j] == key@[j] ^ c,
            forall|j: int| i <= j < 64 ==> b@[j] == c,
        decreases 32 - i,
    {
        b[i] = key[i] ^ c;
        i += 1;
    }
    proof {
        assert(0u8 ^ c == c) by (bit_vector);
        assert(b@ =~= xor_bytes(hmac_k0(key@), Seq::new(64, |j: int| c)));
    }
    b
}

/// The hash state before step `t` of `hmac_run`: the inner hash's until the outer pad (step `n`), then the outer's.
spec fn run_st(key: Seq<u8>, a: Seq<u8>, b: Seq<u8>, two: bool, t: int) -> Seq<u32> {
    let (h, g) = hmac_pads(key);
    let n: int = if two { 3 } else { 2 };
    if t <= 0 {
        SHA256_H0@
    } else if t == 1 {
        h
    } else if t < n {
        sha256_compress(h, a)
    } else if t == n {
        sha256_compress(if two { sha256_compress(h, a) } else { h }, b)
    } else if t == n + 1 {
        g
    } else {
        sha256_compress(g, pad_block(64, sha256_words_be(run_st_in(key, a, b, two))))
    }
}

/// The inner hash's last state.
spec fn run_st_in(key: Seq<u8>, a: Seq<u8>, b: Seq<u8>, two: bool) -> Seq<u32> {
    let h = hmac_pads(key).0;
    sha256_compress(if two { sha256_compress(h, a) } else { h }, b)
}

/// The MAC under `key` of the padded blocks `a` (if `two`) and `b`. One `compress` a step of one loop, not a run of
/// calls: CT-ASM walks `compress` once a call site.
#[ct::secret(key, a, b)] #[ct::public(two)]
#[verifier::spinoff_prover]
#[inline(never)]
fn hmac_run(key: &[u8; 32], a: &[u8; 64], b: &[u8; 64], two: bool) -> (r: ([u8; 32], Ghost<nat>))
    ensures
        r.0@ == hmac_fin(run_st_in(key@, a@, b@, two), hmac_pads(key@).1),
        r.1@ == c_hmac_n(if two { 2 } else { 1 }),
{
    hide(sha256_compress);
    hide(sha256_words_be);
    // One step a block and two for the pads, a constant on each arm: the step bounds read the loop's end from it.
    let end: usize = if two {
        5
    } else {
        4
    };
    let mut st = SHA256_H0;
    let mut d = [0u8; 32];
    let mut blk = [0u8; 64];
    let mut t: usize = 0;
    // ct: a public count
    while t < end
        invariant
            end == if two { 5usize } else { 4usize },
            t <= end,
            t == end - 1 ==> d@ == sha256_words_be(run_st_in(key@, a@, b@, two)),
            st@ == run_st(key@, a@, b@, two, t as int),
        decreases end - t,
    {
        if t == 0 {
            blk = pad_key(key, 0x36);
        } else if t == end - 2 {
            let (v, _) = words_be(&st);
            d = v;
            st = SHA256_H0;
            blk = pad_key(key, 0x5c);
        } else if t == end - 1 {
            // `d` from the step before: the outer hash's state is `g`
            blk = block_32(&d);
        } else if t == end - 3 {
            blk = *b;
        } else {
            blk = *a;
        }
        let _ = compress(&mut st, &blk);
        t += 1;
    }
    let (r, _) = words_be(&st);
    // The hash state, the key's pads and the inner digest with its block are forgotten (tr-43).
    wipe_u32x8(&mut st);
    wipe32(&mut d);
    wipe64(&mut blk);
    assert(d@ == zeroed(32) && blk@ == zeroed(64) && (forall|j: int| 0 <= j < 8 ==> st@[j] == 0));
    (r, Ghost(c_hmac_n(if two { 2 } else { 1 })))
}

/// HMAC-SHA-256 of the message `m` of at most 55 octets, whose padded block is `b`, with its work.
#[ct::secret(key, b)]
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
    proof {
        let e = Seq::<u8>::empty();
        lemma_hmac(key@, e, m);
        assert(e + m =~= m);
        assert(sha256_blocks(hmac_pads(key@).0, e) == hmac_pads(key@).0);
    }
    hmac_run(key, b, b, false)
}

/// HMAC-SHA-256 of the block `a` and then `m` of at most 55 octets, whose padded block is `b`, with its work.
#[ct::secret(key, a, b)]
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
    proof {
        lemma_hmac(key@, a@, m);
        lemma_blocks_one(hmac_pads(key@).0, a@);
    }
    hmac_run(key, a, b, true)
}

/// Octet `i` of the padding of the public message `m` (FIPS 180-4 §5.1.1) but for its length field: `m`, 0x80, zeros.
#[ct::public(m, i)]
#[inline(never)]
fn pad_at(m: &[u8], i: usize) -> (r: u8)
    ensures
        r == if i < m@.len() { m@[i as int] } else if i == m@.len() { 0x80u8 } else { 0u8 },
{
    if i < m.len() {
        m[i]
    } else if i == m.len() {
        0x80
    } else {
        0
    }
}

/// HMAC-SHA-256 under a secret key of a public message of at most 119 octets (two blocks), with its work: the Retry
/// token's MAC (RFC 9000 §8.1.4).
#[ct::secret(key)] #[ct::public(m)]
#[verifier::spinoff_prover]
#[inline(never)]
pub fn hmac_pub(key: &[u8; 32], m: &[u8]) -> (r: ([u8; 32], Ghost<nat>))
    requires
        m@.len() <= 119,
    ensures
        r.0@ == spec_hmac_sha256(key@, m@),
        // the padding's loop and at most two message blocks: 128 + c_hmac_n(2)
        r.1@ <= 1053,
{
    hide(sha256_compress);
    hide(spec_hmac_sha256);
    let n = m.len();
    let two = n > 55;
    let mut a = [0u8; 64];
    let mut b = [0u8; 64];
    let mut i: usize = 0;
    while i < 64
        invariant
            i <= 64,
            two == (m@.len() > 55),
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == pad_oct(m@, j),
            forall|j: int| 0 <= j < i ==> #[trigger] b@[j] == pad_oct(m@, if two { j + 64 } else { j }),
        decreases 64 - i,
    {
        a[i] = pad_at(m, i);
        b[i] = pad_at(m, if two { i + 64 } else { i });
        i += 1;
    }
    put_len(&mut b, 8 * (64 + n as u64));
    proof {
        lemma_i2osp_len(8 * (64 + m@.len()), 8);
        if two {
            lemma_hmac2(key@, m@, a@, b@);
        } else {
            let e = Seq::<u8>::empty();
            lemma_hmac(key@, e, m@);
            assert(e + m@ =~= m@);
            assert(sha256_blocks(hmac_pads(key@).0, e) == hmac_pads(key@).0);
            assert(b@ =~= pad_block(64, m@));
        }
    }
    let (r, Ghost(w)) = hmac_run(key, &a, &b, two);
    assert(c_hmac_n(1) <= 925 && c_hmac_n(2) == 925) by (compute);
    (r, Ghost(128 + w))
}

/// `pad_at`'s value.
spec fn pad_oct(m: Seq<u8>, i: int) -> u8 {
    if i < m.len() { m[i] } else if i == m.len() { 0x80 } else { 0 }
}

/// HMAC of a message whose padding ends in its second block: `a` and `b` are the two blocks.
proof fn lemma_hmac2(key: Seq<u8>, m: Seq<u8>, a: Seq<u8>, b: Seq<u8>)
    requires
        key.len() == 32,
        55 < m.len() <= 119,
        a.len() == 64,
        b.len() == 64,
        forall|j: int| 0 <= j < 64 ==> #[trigger] a[j] == pad_oct(m, j),
        forall|j: int| 0 <= j < 56 ==> #[trigger] b[j] == pad_oct(m, j + 64),
        forall|j: int| 56 <= j < 64 ==> #[trigger] b[j] == i2osp(8 * (64 + m.len()), 8)[j - 56],
    ensures
        spec_hmac_sha256(key, m) == hmac_fin(
            sha256_compress(sha256_compress(hmac_pads(key).0, a), b),
            hmac_pads(key).1,
        ),
{
    hide(sha256_compress);
    let k0 = hmac_k0(key);
    let ps = xor_bytes(k0, Seq::new(64, |i: int| 0x36u8));
    let qs = xor_bytes(k0, Seq::new(64, |i: int| 0x5cu8));
    let x = ps + m;
    lemma_i2osp_len(8 * x.len(), 8);
    assert((55 - x.len() as int) % 64int == 119 - m.len());
    assert(sha256_pad(x) =~= ps + (a + b));
    lemma_blocks_concat(SHA256_H0@, ps, a + b);
    lemma_blocks_one(SHA256_H0@, ps);
    lemma_blocks_concat(sha256_compress(SHA256_H0@, ps), a, b);
    lemma_blocks_one(sha256_compress(SHA256_H0@, ps), a);
    lemma_blocks_one(sha256_compress(sha256_compress(SHA256_H0@, ps), a), b);
    let d = spec_sha256(x);
    lemma_spec_sha256_len(x);
    lemma_sha_tail(qs, d);
    lemma_blocks_one(SHA256_H0@, qs);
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
