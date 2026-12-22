//! The handshake transcript as a streaming SHA-256 (RFC 8446 §4.4.1 Transcript-Hash, FIPS 180-4
//! §6.2): bytes are absorbed as they arrive, and a snapshot of the hash so far costs O(1).
//! The stream carries no `ct::secret` (spec D5): the transcript is public handshake bytes. `words_be` and `put_len` do,
//! for `label_block`, which runs them on key material.
#[allow(unused_imports)]
use crypto::bytes::*;
use byteq::budget::{tick, Budget};
use crypto::sha256::*;
#[allow(unused_imports)]
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

// Cost convention (9b2's): one unit per element written (copies and stack zero-inits alike) and per byte
// compressed (64 per `sha256_block`).
/// The cost constant of `absorb`, per byte given: a buffered byte costs 1, plus 64 if it completes the
/// block; a whole block from `s` costs 64 (zero-init) + 64 (copy) + 64 (compressed) = 3 per byte.
pub open spec fn c_absorb() -> nat {
    65
}

/// The cost of `snapshot`: 8 words of `h` copied, 128 bytes zero-initialised (two blocks), at most 63
/// buffered bytes copied, 9 padding bytes written, two blocks compressed (128), and `words_be`'s 32-byte
/// zero-init and 32 writes (8 + 128 + 63 + 9 + 128 + 64 = 400).
pub open spec fn c_snap() -> nat {
    400
}

/// SHA-256 over a byte stream: `h` is the hash state over the whole 64-byte blocks of `abs`,
/// `buf[..n]` the bytes after them, `total` the length of `abs`.
pub struct Sha256Stream {
    h: [u32; 8],
    buf: [u8; 64],
    n: usize,
    total: u64,
    abs: Ghost<Seq<u8>>,
}

impl View for Sha256Stream {
    type V = Seq<u8>;

    closed spec fn view(&self) -> Seq<u8> {
        self.abs@
    }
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
        if a.len() < 64 {
            lemma_small_mod(a.len(), 64);
        }
        lemma_mod64(a.len() - 64);
        assert((a + b).take(64) =~= a.take(64));
        assert((a + b).skip(64) =~= a.skip(64) + b);
        lemma_blocks_concat(sha256_compress(h, a.take(64)), a.skip(64), b);
    }
}

/// One more whole block: one more compression.
proof fn lemma_blocks_snoc(h: Seq<u32>, a: Seq<u8>, blk: Seq<u8>)
    requires
        a.len() % 64 == 0,
        blk.len() == 64,
    ensures
        sha256_blocks(h, a + blk) == sha256_compress(sha256_blocks(h, a), blk),
{
    lemma_blocks_concat(h, a, blk);
    lemma_blocks_one(sha256_blocks(h, a), blk);
}

/// `sha256_blocks` over one block is one compression.
pub(crate) proof fn lemma_blocks_one(h: Seq<u32>, blk: Seq<u8>)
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

/// `l % 64` after one more byte or one more block, and the block-aligned part of `l`.
proof fn lemma_mod64(l: int)
    requires
        l >= 0,
    ensures
        0 <= l % 64 < 64,
        (l - l % 64) % 64 == 0,
        l % 64 + 1 < 64 ==> (l + 1) % 64 == l % 64 + 1,
        l % 64 + 1 == 64 ==> (l + 1) % 64 == 0,
        (l + 64) % 64 == l % 64,
        64 * (l / 64) == l - l % 64,
{
    lemma_fundamental_div_mod(l, 64);
    lemma_mod_pos_bound(l, 64);
    let q = l / 64;
    let r = l % 64;
    lemma_fundamental_div_mod_converse(l - r, 64, q, 0);
    if r + 1 < 64 {
        lemma_fundamental_div_mod_converse(l + 1, 64, q, r + 1);
    } else {
        lemma_fundamental_div_mod_converse(l + 1, 64, q + 1, 0);
    }
    lemma_fundamental_div_mod_converse(l + 64, 64, q + 1, r);
}

proof fn bv_div256_u32(x: u32) by (bit_vector)
    ensures
        x / 256 == x >> 8,
        (x >> 8) / 256 == x >> 16,
        (x >> 16) / 256 == x >> 24,
        (x % 256) as u8 == x as u8,
        ((x >> 8) % 256) as u8 == (x >> 8) as u8,
        ((x >> 16) % 256) as u8 == (x >> 16) as u8,
        ((x >> 24) % 256) as u8 == (x >> 24) as u8,
{
}

proof fn bv_div256_u64(x: u64) by (bit_vector)
    ensures
        x / 256 == x >> 8,
        (x >> 8) / 256 == x >> 16,
        (x >> 16) / 256 == x >> 24,
        (x >> 24) / 256 == x >> 32,
        (x >> 32) / 256 == x >> 40,
        (x >> 40) / 256 == x >> 48,
        (x >> 48) / 256 == x >> 56,
        (x % 256) as u8 == x as u8,
        ((x >> 8) % 256) as u8 == (x >> 8) as u8,
        ((x >> 16) % 256) as u8 == (x >> 16) as u8,
        ((x >> 24) % 256) as u8 == (x >> 24) as u8,
        ((x >> 32) % 256) as u8 == (x >> 32) as u8,
        ((x >> 40) % 256) as u8 == (x >> 40) as u8,
        ((x >> 48) % 256) as u8 == (x >> 48) as u8,
        ((x >> 56) % 256) as u8 == (x >> 56) as u8,
{
}

/// I2OSP(x, 4) of a 32-bit word is its big-endian bytes.
proof fn lemma_i2osp_be4(x: u32)
    ensures
        i2osp(x as nat, 4) =~= seq![(x >> 24) as u8, (x >> 16) as u8, (x >> 8) as u8, x as u8],
{
    reveal_with_fuel(i2osp, 5);
    bv_div256_u32(x);
}

/// I2OSP(x, 8) of a 64-bit word is its big-endian bytes.
proof fn lemma_i2osp_be8(x: u64)
    ensures
        i2osp(x as nat, 8) =~= seq![
            (x >> 56) as u8,
            (x >> 48) as u8,
            (x >> 40) as u8,
            (x >> 32) as u8,
            (x >> 24) as u8,
            (x >> 16) as u8,
            (x >> 8) as u8,
            x as u8,
        ],
{
    reveal_with_fuel(i2osp, 9);
    bv_div256_u64(x);
}

/// The padded message is m's block-aligned prefix followed by the padded tail from `base` on.
proof fn lemma_pad_split(m: Seq<u8>, base: int)
    requires
        0 <= base <= m.len(),
        base % 64 == 0,
    ensures
        sha256_blocks(SHA256_H0@, sha256_pad(m)) == sha256_blocks(
            sha256_blocks(SHA256_H0@, m.take(base)),
            sha256_pad(m).skip(base),
        ),
{
    hide(sha256_compress);
    let p = sha256_pad(m);
    lemma_i2osp_len(8 * m.len(), 8);
    assert(p.take(base) =~= m.take(base));
    assert(p =~= m.take(base) + p.skip(base));
    lemma_blocks_concat(SHA256_H0@, m.take(base), p.skip(base));
}

// FIPS 180-4 §6.2.2 step 4: H_0..H_7 as 32 big-endian bytes (crypto's own copy is private).
#[ct::secret(h)]
pub(crate) fn words_be(h: &[u32; 8]) -> (r: [u8; 32])
    ensures
        r@ == sha256_words_be(h@),
{
    let mut r = [0u8; 32];
    let mut i: usize = 0;
    assert(r@.take(0) =~= sha256_words_be(h@.take(0)));
    while i < 8
        invariant
            i <= 8,
            r@.take(4 * i as int) == sha256_words_be(h@.take(i as int)),
        decreases 8 - i,
    {
        let x = h[i];
        let ghost r0 = r@;
        r[4 * i] = (x >> 24) as u8;
        r[4 * i + 1] = (x >> 16) as u8;
        r[4 * i + 2] = (x >> 8) as u8;
        r[4 * i + 3] = x as u8;
        proof {
            lemma_i2osp_be4(x);
            let t = h@.take(i + 1);
            assert(t.drop_last() =~= h@.take(i as int));
            assert(t.last() == x);
            assert(r@.take(4 * i + 4) =~= r0.take(4 * i as int) + i2osp(x as nat, 4));
        }
        i += 1;
    }
    assert(h@.take(8) =~= h@);
    assert(r@.take(32) =~= r@);
    r
}

// Writes the 64-bit big-endian `bits` at b[56..64].
#[ct::secret(b)] #[ct::public(bits)]
pub(crate) fn put_len(b: &mut [u8; 64], bits: u64)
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

impl Sha256Stream {
    pub closed spec fn wf(&self) -> bool {
        let m = self.abs@;
        let base = m.len() - self.n;
        &&& self.n < 64
        &&& self.n == m.len() % 64
        &&& self.total == m.len()
        &&& m.len() < 0x2000_0000_0000_0000
        &&& self.h@ == sha256_blocks(SHA256_H0@, m.take(base))
        &&& self.buf@.take(self.n as int) == m.skip(base)
    }

    pub fn new() -> (r: Sha256Stream)
        ensures
            r.wf(),
            r@ == Seq::<u8>::empty(),
    {
        let r = Sha256Stream { h: SHA256_H0, buf: [0u8; 64], n: 0, total: 0, abs: Ghost(Seq::empty()) };
        assert(r.abs@.take(0) =~= Seq::<u8>::empty());
        assert(r.buf@.take(0) =~= r.abs@.skip(0));
        r
    }

    // One byte into the buffer; a full buffer is compressed.
    fn push_byte(&mut self, x: u8) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self)@.len() + 1 < 0x2000_0000_0000_0000,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.push(x),
            r@ <= c_absorb(),
    {
        hide(sha256_compress);
        hide(sha256_blocks);
        let ghost m = self.abs@;
        let ghost base = m.len() - self.n;
        let ghost m2 = m.push(x);
        proof {
            lemma_mod64(m.len() as int);
        }
        let n = self.n;
        let ghost b0 = self.buf@;
        proof {
            assert forall|k: int| 0 <= k < n implies b0[k] == m[base + k] by {
                assert(b0.take(n as int)[k] == m.skip(base)[k]);
            }
        }
        self.buf[n] = x;
        self.total = self.total + 1;
        self.abs = Ghost(m2);
        assert(m2.take(base) =~= m.take(base));
        assert(self.buf@.take(n + 1) =~= m2.skip(base));
        if n + 1 == 64 {
            let ghost h0 = self.h@;
            // the block in an object of its own: what is sliced holds no pointer (leak_xd::x_secrets)
            let block = self.buf;
            sha256_block(&mut self.h, &block);
            self.n = 0;
            proof {
                assert(self.buf@ =~= m2.skip(base));
                assert(m2.take(m2.len() as int) =~= m.take(base) + self.buf@);
                lemma_blocks_snoc(SHA256_H0@, m.take(base), self.buf@);
                assert(self.buf@.take(0) =~= m2.skip(m2.len() as int));
            }
            Ghost(65nat)
        } else {
            self.n = n + 1;
            Ghost(1nat)
        }
    }

    // One whole block from `s[i..i + 64]`, the buffer being empty.
    fn push_block(&mut self, s: &[u8], i: usize) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).n == 0,
            i + 64 <= s@.len(),
            old(self)@.len() + 64 < 0x2000_0000_0000_0000,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@.subrange(i as int, i + 64),
            r@ <= 64 * c_absorb(),
    {
        hide(sha256_compress);
        hide(sha256_blocks);
        let mut blk = [0u8; 64];
        let mut j: usize = 0;
        while j < 64
            invariant
                j <= 64,
                s@.len() == s.len(),
                i + 64 <= s@.len(),
                forall|k: int| 0 <= k < j ==> blk@[k] == s@[i + k],
            decreases 64 - j,
        {
            blk[j] = s[i + j];
            j += 1;
        }
        let ghost m = self.abs@;
        let ghost m2 = m + blk@;
        proof {
            assert(blk@ =~= s@.subrange(i as int, i + 64));
            lemma_mod64(m.len() as int);
            assert(m.take(m.len() as int) =~= m);
            lemma_blocks_snoc(SHA256_H0@, m, blk@);
        }
        sha256_block(&mut self.h, &blk);
        self.total = self.total + 64;
        self.abs = Ghost(m2);
        proof {
            assert(m2.take(m2.len() as int) =~= m2);
            assert(self.buf@.take(0) =~= m2.skip(m2.len() as int));
        }
        // 64 bytes zero-initialised, 64 copied, 64 compressed
        Ghost(192nat)
    }

    /// Appends `s` to the stream: O(|s| + 1).
    pub fn absorb(&mut self, s: &[u8]) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self)@.len() + s@.len() < 0x2000_0000_0000_0000,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            r@ <= c_absorb() * (s@.len() + 1),
    {
        // absorb only threads wf through push_byte/push_block; its body stays out of the loop's queries.
        hide(Sha256Stream::wf);
        hide(sha256_blocks);
        let ghost m0 = self@;
        let ghost mut work: nat = 0;
        let mut i: usize = 0;
        assert(m0 + s@.take(0) =~= m0);
        while i < s.len()
            invariant
                self.wf(),
                i <= s@.len(),
                self@ == m0 + s@.take(i as int),
                m0.len() + s@.len() < 0x2000_0000_0000_0000,
                work <= 65 * i,
            decreases s@.len() - i,
        {
            if self.n == 0 && s.len() - i >= 64 {
                let Ghost(c) = self.push_block(s, i);
                proof {
                    work = work + c;
                    assert(s@.take(i as int) + s@.subrange(i as int, i + 64) =~= s@.take(i + 64));
                }
                i += 64;
            } else {
                let Ghost(c) = self.push_byte(s[i]);
                proof {
                    work = work + c;
                    assert(s@.take(i as int).push(s@[i as int]) =~= s@.take(i + 1));
                }
                i += 1;
            }
        }
        assert(s@.take(i as int) =~= s@);
        assert(work <= c_absorb() * (s@.len() + 1));
        Ghost(work)
    }

    /// The SHA-256 of everything absorbed so far; the stream is unchanged.
    pub fn snapshot(&self) -> (r: ([u8; 32], Ghost<nat>))
        requires
            self.wf(),
        ensures
            r.0@ == spec_sha256(self@),
            r.1@ <= c_snap(),
    {
        hide(sha256_compress);
        hide(sha256_blocks);
        hide(sha256_pad);
        let ghost m = self.abs@;
        let ghost base = m.len() - self.n;
        let n = self.n;
        let mut h = self.h;
        let mut b1 = [0u8; 64];
        let mut b2 = [0u8; 64];
        let mut i: usize = 0;
        while i < n
            invariant
                n == self.n,
                n < 64,
                i <= n,
                forall|k: int| 0 <= k < i ==> b1@[k] == self.buf@[k],
                forall|k: int| i <= k < 64 ==> b1@[k] == 0u8,
            decreases n - i,
        {
            b1[i] = self.buf[i];
            i += 1;
        }
        b1[n] = 0x80;
        let bits: u64 = self.total * 8;
        proof {
            lemma_mod64(m.len() as int);
            lemma_pad_tail(m);
            lemma_pad_split(m, base);
            assert(bits as nat == 8 * m.len());
            assert forall|k: int| 0 <= k < n implies self.buf@[k] == m[base + k] by {
                assert(self.buf@.take(n as int)[k] == m.skip(base)[k]);
            }
        }
        let ghost p = sha256_pad(m).skip(base);
        let ghost h0 = h@;
        if n < 56 {
            put_len(&mut b1, bits);
            proof {
                assert(b1@ =~= p);
                lemma_blocks_one(h0, b1@);
            }
            sha256_block(&mut h, &b1);
        } else {
            put_len(&mut b2, bits);
            proof {
                assert(b1@ + b2@ =~= p);
                lemma_blocks_concat(h0, b1@, b2@);
                lemma_blocks_one(h0, b1@);
                lemma_blocks_one(sha256_compress(h0, b1@), b2@);
            }
            sha256_block(&mut h, &b1);
            sha256_block(&mut h, &b2);
        }
        // h copied (8), b1/b2 zero-initialised (128), n bytes copied, 9 written, at most two blocks
        // compressed (128), words_be's zero-init and writes (64)
        let ghost cost: nat = 8 + 128 + n as nat + 9 + 128 + 64;
        (words_be(&h), Ghost(cost))
    }
}

// ---- The budget forms (FD-7 T17, L-QB): twins of the cost carriers above, ticking a `Budget` in place of the
// `Ghost<nat>`. The old fns stay for the callers that have not converted.

impl Sha256Stream {
    // `push_byte` on the budget. A byte is a unit, plus 64 when it fills the buffer and the block is compressed.
    fn push_byte_b(&mut self, x: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self)@.len() + 1 < 0x2000_0000_0000_0000,
            old(bud).n() >= (if old(self).n + 1 == 64 { 65nat } else { 1nat }),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.push(x),
            final(self).n == (if old(self).n + 1 == 64 { 0 } else { old(self).n + 1 }),
            old(bud).n() - final(bud).n() == (if old(self).n + 1 == 64 { 65nat } else { 1nat }),
    {
        hide(sha256_compress);
        hide(sha256_blocks);
        tick(Tracked(bud), 1);
        let ghost m = self.abs@;
        let ghost base = m.len() - self.n;
        let ghost m2 = m.push(x);
        proof {
            lemma_mod64(m.len() as int);
        }
        let n = self.n;
        let ghost b0 = self.buf@;
        proof {
            assert forall|k: int| 0 <= k < n implies b0[k] == m[base + k] by {
                assert(b0.take(n as int)[k] == m.skip(base)[k]);
            }
        }
        self.buf[n] = x;
        self.total = self.total + 1;
        self.abs = Ghost(m2);
        assert(m2.take(base) =~= m.take(base));
        assert(self.buf@.take(n + 1) =~= m2.skip(base));
        if n + 1 == 64 {
            let ghost h0 = self.h@;
            tick(Tracked(bud), 64);
            // the block in an object of its own: what is sliced holds no pointer (leak_xd::x_secrets)
            let block = self.buf;
            sha256_block(&mut self.h, &block);
            self.n = 0;
            proof {
                assert(self.buf@ =~= m2.skip(base));
                assert(m2.take(m2.len() as int) =~= m.take(base) + self.buf@);
                lemma_blocks_snoc(SHA256_H0@, m.take(base), self.buf@);
                assert(self.buf@.take(0) =~= m2.skip(m2.len() as int));
            }
        } else {
            self.n = n + 1;
        }
    }

    // `push_block` on the budget.
    fn push_block_b(&mut self, s: &[u8], i: usize, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).n == 0,
            i + 64 <= s@.len(),
            old(self)@.len() + 64 < 0x2000_0000_0000_0000,
            old(bud).n() >= 192,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@.subrange(i as int, i + 64),
            final(self).n == 0,
            old(bud).n() - final(bud).n() == 192,
    {
        hide(sha256_compress);
        hide(sha256_blocks);
        // 64 bytes zero-initialised, 64 copied, 64 compressed
        tick(Tracked(bud), 192);
        let mut blk = [0u8; 64];
        let mut j: usize = 0;
        while j < 64
            invariant
                j <= 64,
                s@.len() == s.len(),
                i + 64 <= s@.len(),
                forall|k: int| 0 <= k < j ==> blk@[k] == s@[i + k],
            decreases 64 - j,
        {
            blk[j] = s[i + j];
            j += 1;
        }
        let ghost m = self.abs@;
        let ghost m2 = m + blk@;
        proof {
            assert(blk@ =~= s@.subrange(i as int, i + 64));
            lemma_mod64(m.len() as int);
            assert(m.take(m.len() as int) =~= m);
            lemma_blocks_snoc(SHA256_H0@, m, blk@);
        }
        sha256_block(&mut self.h, &blk);
        self.total = self.total + 64;
        self.abs = Ghost(m2);
        proof {
            assert(m2.take(m2.len() as int) =~= m2);
            assert(self.buf@.take(0) =~= m2.skip(m2.len() as int));
        }
    }

    /// `absorb` on the budget.
    pub fn absorb_b(&mut self, s: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self)@.len() + s@.len() < 0x2000_0000_0000_0000,
            old(bud).n() >= 4 * s@.len() + 64,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            old(bud).n() - final(bud).n() <= c_absorb() * (s@.len() + 1),
            old(bud).n() - final(bud).n() <= 4 * s@.len() + 64,
    {
        // absorb only threads wf through push_byte/push_block; its body stays out of the loop's queries.
        hide(Sha256Stream::wf);
        hide(sha256_blocks);
        assert(self.n < 64) by {
            reveal(Sha256Stream::wf);
        }
        let ghost m0 = self@;
        let mut i: usize = 0;
        assert(m0 + s@.take(0) =~= m0);
        while i < s.len()
            invariant
                self.wf(),
                i <= s@.len(),
                self@ == m0 + s@.take(i as int),
                m0.len() + s@.len() < 0x2000_0000_0000_0000,
                self.n < 64,
                old(bud).n() >= 4 * s@.len() + 64,
                old(bud).n() - bud.n() + self.n <= 4 * i + 64,
            decreases s@.len() - i,
        {
            tick(Tracked(bud), 1);
            if self.n == 0 && s.len() - i >= 64 {
                self.push_block_b(s, i, Tracked(bud));
                proof {
                    assert(s@.take(i as int) + s@.subrange(i as int, i + 64) =~= s@.take(i + 64));
                }
                i += 64;
            } else {
                self.push_byte_b(s[i], Tracked(bud));
                proof {
                    assert(s@.take(i as int).push(s@[i as int]) =~= s@.take(i + 1));
                }
                i += 1;
            }
        }
        assert(s@.take(i as int) =~= s@);
        assert(c_absorb() * (s@.len() + 1) == 65 * s@.len() + 65) by (nonlinear_arith)
            requires
                c_absorb() == 65,
        ;
    }

    /// `snapshot` on the budget.
    pub fn snapshot_b(&self, Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 32])
        requires
            self.wf(),
            old(bud).n() >= c_snap(),
        ensures
            r@ == spec_sha256(self@),
            old(bud).n() - final(bud).n() <= c_snap(),
    {
        hide(sha256_compress);
        hide(sha256_blocks);
        hide(sha256_pad);
        let ghost m = self.abs@;
        let ghost base = m.len() - self.n;
        let n = self.n;
        // `h` copied (8), `b1` and `b2` zero-initialised (128)
        tick(Tracked(bud), 136);
        let mut h = self.h;
        let mut b1 = [0u8; 64];
        let mut b2 = [0u8; 64];
        let mut i: usize = 0;
        while i < n
            invariant
                n == self.n,
                n < 64,
                i <= n,
                forall|k: int| 0 <= k < i ==> b1@[k] == self.buf@[k],
                forall|k: int| i <= k < 64 ==> b1@[k] == 0u8,
                old(bud).n() >= c_snap(),
                old(bud).n() - bud.n() == 136 + i,
            decreases n - i,
        {
            tick(Tracked(bud), 1);
            b1[i] = self.buf[i];
            i += 1;
        }
        // the 0x80 and the length, 9 bytes written
        tick(Tracked(bud), 9);
        b1[n] = 0x80;
        let bits: u64 = self.total * 8;
        proof {
            lemma_mod64(m.len() as int);
            lemma_pad_tail(m);
            lemma_pad_split(m, base);
            assert(bits as nat == 8 * m.len());
            assert forall|k: int| 0 <= k < n implies self.buf@[k] == m[base + k] by {
                assert(self.buf@.take(n as int)[k] == m.skip(base)[k]);
            }
        }
        let ghost p = sha256_pad(m).skip(base);
        let ghost h0 = h@;
        if n < 56 {
            put_len(&mut b1, bits);
            proof {
                assert(b1@ =~= p);
                lemma_blocks_one(h0, b1@);
            }
            tick(Tracked(bud), 64);
            sha256_block(&mut h, &b1);
        } else {
            put_len(&mut b2, bits);
            proof {
                assert(b1@ + b2@ =~= p);
                lemma_blocks_concat(h0, b1@, b2@);
                lemma_blocks_one(h0, b1@);
                lemma_blocks_one(sha256_compress(h0, b1@), b2@);
            }
            tick(Tracked(bud), 128);
            sha256_block(&mut h, &b1);
            sha256_block(&mut h, &b2);
        }
        // `words_be`'s zero-init and writes (64)
        tick(Tracked(bud), 64);
        words_be(&h)
    }
}


} // verus!
