//! AES-128-GCM (NIST SP 800-38D, 96-bit IV, 128-bit tag): spec and verified exec.
#[allow(unused_imports)]
use crate::aes::*;
#[allow(unused_imports)]
use crate::bytes::*;
#[allow(unused_imports)]
use vstd::arithmetic::div_mod::*;
use byteq::wipe::*;
use vstd::prelude::*;

verus! {

/// SP 800-38D §5.2.1.1: len(P) <= 2^39 - 256 bits, i.e. 2^36 - 32 bytes.
pub const GCM_MAX_PT_LEN: u64 = 0xF_FFFF_FFE0;

/// SP 800-38D §6.3 Algorithm 1, steps 2-3 from loop index i: bit x_i is `(x >> (127 - i)) & 1`.
pub open spec fn gf128_loop(x: u128, z: u128, v: u128, i: nat) -> u128
    decreases 128 - i,
{
    if i >= 128 {
        z
    } else {
        let z2 = if (x >> ((127 - i) as u128)) & 1 == 1 {
            z ^ v
        } else {
            z
        };
        let v2 = if v & 1 == 1 {
            (v >> 1) ^ (0xE1u128 << 120u128)
        } else {
            v >> 1
        };
        gf128_loop(x, z2, v2, i + 1)
    }
}

/// SP 800-38D §6.3 Algorithm 1: x . y in GF(2^128), Z0 = 0, V0 = Y, R = 11100001 || 0^120.
pub open spec fn gf128_mul(x: u128, y: u128) -> u128 {
    gf128_loop(x, 0, y, 0)
}

/// SP 800-38D §6.4: Y_0 = 0, Y_i = (Y_{i-1} xor X_i) . H, result Y_m.
pub open spec fn ghash(h: u128, x: Seq<u8>) -> u128
    recommends
        x.len() % 16 == 0,
    decreases x.len(),
{
    if x.len() < 16 {
        0
    } else {
        let n = (x.len() - 16) as nat;
        gf128_mul(ghash(h, x.subrange(0, n as int)) ^ (os2ip(x.subrange(n as int, x.len() as int)) as u128), h)
    }
}

/// SP 800-38D §6.2: increment the rightmost 32 bits of the block, mod 2^32, as a big-endian integer.
pub open spec fn inc32(cb: Seq<u8>) -> Seq<u8> {
    cb.subrange(0, 12) + i2osp((os2ip(cb.subrange(12, 16)) + 1) % 4294967296, 4)
}

/// SP 800-38D §6.5 GCTR: X_i xor CIPH_K(CB_i), CB_{i+1} = inc32(CB_i); a final partial block
/// uses the leading bytes of CIPH_K(CB_n).
pub open spec fn gctr(key: Seq<u8>, icb: Seq<u8>, x: Seq<u8>) -> Seq<u8>
    decreases x.len(),
{
    if x.len() == 0 {
        Seq::empty()
    } else {
        let n: int = if x.len() >= 16 {
            16
        } else {
            x.len() as int
        };
        let ks = spec_aes128_encrypt(key, icb);
        xor_bytes(x.subrange(0, n), ks.subrange(0, n)) + gctr(
            key,
            inc32(icb),
            x.subrange(n, x.len() as int),
        )
    }
}

/// Zero padding of `s` up to a multiple of 16 bytes (the 0^v and 0^u of SP 800-38D §7.1 step 4).
pub open spec fn zero_pad16(s: Seq<u8>) -> Seq<u8> {
    Seq::new(((16 - s.len() % 16) % 16) as nat, |i: int| 0u8)
}

/// SP 800-38D §7.1 step 2: J0 = IV || 0^31 || 1 for a 96-bit IV.
pub open spec fn gcm_j0(nonce: Seq<u8>) -> Seq<u8> {
    nonce + seq![0u8, 0u8, 0u8, 1u8]
}

/// SP 800-38D §7.1 steps 1, 2, 5, 6: T = GCTR_K(J0, S), S = GHASH_H(A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64),
/// lengths in bits.
pub open spec fn gcm_tag(key: Seq<u8>, nonce: Seq<u8>, aad: Seq<u8>, c: Seq<u8>) -> Seq<u8> {
    let h = os2ip(spec_aes128_encrypt(key, Seq::new(16, |i: int| 0u8))) as u128;
    let s = ghash(
        h,
        aad + zero_pad16(aad) + c + zero_pad16(c) + i2osp(8 * aad.len(), 8) + i2osp(8 * c.len(), 8),
    );
    gctr(key, gcm_j0(nonce), i2osp(s as nat, 16))
}

/// SP 800-38D §7.1: C = GCTR_K(inc32(J0), P); the output is C || T.
pub open spec fn spec_gcm_seal(key: Seq<u8>, nonce: Seq<u8>, aad: Seq<u8>, pt: Seq<u8>) -> Seq<u8> {
    let c = gctr(key, inc32(gcm_j0(nonce)), pt);
    c + gcm_tag(key, nonce, aad, c)
}

/// SP 800-38D §7.2: None if the input is shorter than the tag or the tag does not match.
pub open spec fn spec_gcm_open(key: Seq<u8>, nonce: Seq<u8>, aad: Seq<u8>, ct: Seq<u8>) -> Option<
    Seq<u8>,
> {
    if ct.len() < 16 {
        None
    } else {
        let c = ct.subrange(0, ct.len() - 16);
        let t = ct.subrange(ct.len() - 16, ct.len() as int);
        if t != gcm_tag(key, nonce, aad, c) {
            None
        } else {
            Some(gctr(key, inc32(gcm_j0(nonce)), c))
        }
    }
}

// SP 800-38D §6.3 Algorithm 1 steps 3-4: one masked step, no branch on x or v.
proof fn bv_gf128_step(x: u128, z: u128, v: u128, s: u128) by (bit_vector)
    requires
        s < 128,
    ensures
        ((x >> s) & 1) * 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128
            <= 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128,
        (v & 1) * (0xE1u128 << 120u128) <= (0xE1u128 << 120u128),
        (z ^ (v & ((((x >> s) & 1) * 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128) as u128)))
            == (if (x >> s) & 1 == 1 {
            z ^ v
        } else {
            z
        }),
        ((v >> 1) ^ (((v & 1) * (0xE1u128 << 120u128)) as u128)) == (if v & 1 == 1 {
            (v >> 1) ^ (0xE1u128 << 120u128)
        } else {
            v >> 1
        }),
{
}

// SP 800-38D §6.3 Algorithm 1: constant-time-style x . y in GF(2^128).
// 128 masked shift/xor steps per 16-byte block, about 0.16 µs/block (release). Carry-less multiply (PCLMULQDQ) needs an
// equivalence lemma; 4-bit Shoup tables are faster but index by H, so they are not constant-time style.
#[ct::secret(x, y)]
fn gf128_mul_exec(x: u128, y: u128) -> (r: (u128, Ghost<nat>))
    ensures
        r.0 == gf128_mul(x, y),
        r.1@ == 128,
{
    let ghost mut work: nat = 0;
    let mut z: u128 = 0;
    let mut v: u128 = y;
    let mut i: usize = 0;
    while i < 128
        invariant
            i <= 128,
            work == i,
            gf128_loop(x, z, v, i as nat) == gf128_mul(x, y),
        decreases 128 - i,
    {
        let s: u128 = (127 - i) as u128;
        proof {
            bv_gf128_step(x, z, v, s);
        }
        z = z ^ (v & (((x >> s) & 1) * 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128));
        v = (v >> 1) ^ ((v & 1) * (0xE1u128 << 120u128));
        i += 1;
        proof {
            work = work + 1;
        }
    }
    (z, Ghost(work))
}

proof fn bv_be128(hi: u64, lo: u64) by (bit_vector)
    ensures
        ((hi as u128) << 64) | (lo as u128) == (hi as u128) * 0x1_0000_0000_0000_0000 + (lo as u128),
{
}

// SP 800-38D §6.1: a 16-byte block as a 128-bit big-endian integer, by two loads (charged as its 16 octets).
#[ct::secret(src)] #[ct::public(off)]
fn load_be128(src: &[u8], off: usize) -> (r: (u128, Ghost<nat>))
    requires
        off + 16 <= src@.len(),
    ensures
        r.0 as nat == os2ip(src@.subrange(off as int, off + 16)),
        r.1@ == 16,
{
    let _n = src.len();
    let hi = crate::mont::load_be64(src, off);
    let lo = crate::mont::load_be64(src, off + 8);
    proof {
        let (a, b) = (src@.subrange(off as int, off + 8), src@.subrange(off + 8, off + 16));
        assert(src@.subrange(off as int, off + 16) =~= a + b);
        lemma_os2ip_append(a, b);
        crate::mont::lemma_pow256();
        bv_be128(hi, lo);
    }
    (((hi as u128) << 64) | (lo as u128), Ghost(16))
}

proof fn bv_div256_u128(x: u128) by (bit_vector)
    ensures
        x / 256 == x >> 8,
        (x >> 8) / 256 == x >> 16,
        (x >> 16) / 256 == x >> 24,
        (x >> 24) / 256 == x >> 32,
        (x >> 32) / 256 == x >> 40,
        (x >> 40) / 256 == x >> 48,
        (x >> 48) / 256 == x >> 56,
        (x >> 56) / 256 == x >> 64,
        (x >> 64) / 256 == x >> 72,
        (x >> 72) / 256 == x >> 80,
        (x >> 80) / 256 == x >> 88,
        (x >> 88) / 256 == x >> 96,
        (x >> 96) / 256 == x >> 104,
        (x >> 104) / 256 == x >> 112,
        (x >> 112) / 256 == x >> 120,
        (x % 256) as u8 == x as u8,
        ((x >> 8) % 256) as u8 == (x >> 8) as u8,
        ((x >> 16) % 256) as u8 == (x >> 16) as u8,
        ((x >> 24) % 256) as u8 == (x >> 24) as u8,
        ((x >> 32) % 256) as u8 == (x >> 32) as u8,
        ((x >> 40) % 256) as u8 == (x >> 40) as u8,
        ((x >> 48) % 256) as u8 == (x >> 48) as u8,
        ((x >> 56) % 256) as u8 == (x >> 56) as u8,
        ((x >> 64) % 256) as u8 == (x >> 64) as u8,
        ((x >> 72) % 256) as u8 == (x >> 72) as u8,
        ((x >> 80) % 256) as u8 == (x >> 80) as u8,
        ((x >> 88) % 256) as u8 == (x >> 88) as u8,
        ((x >> 96) % 256) as u8 == (x >> 96) as u8,
        ((x >> 104) % 256) as u8 == (x >> 104) as u8,
        ((x >> 112) % 256) as u8 == (x >> 112) as u8,
        ((x >> 120) % 256) as u8 == (x >> 120) as u8,
{
}

/// I2OSP(x, 16) of a 128-bit block is its big-endian bytes.
proof fn lemma_i2osp_be16(x: u128)
    ensures
        i2osp(x as nat, 16) =~= seq![
            (x >> 120) as u8,
            (x >> 112) as u8,
            (x >> 104) as u8,
            (x >> 96) as u8,
            (x >> 88) as u8,
            (x >> 80) as u8,
            (x >> 72) as u8,
            (x >> 64) as u8,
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
    reveal_with_fuel(i2osp, 17);
    bv_div256_u128(x);
}

// SP 800-38D §6.1: a 128-bit integer as a 16-byte big-endian block.
#[ct::secret(x)]
fn store_be128(x: u128) -> (r: [u8; 16])
    ensures
        r@ == i2osp(x as nat, 16),
{
    let r = [
        (x >> 120) as u8,
        (x >> 112) as u8,
        (x >> 104) as u8,
        (x >> 96) as u8,
        (x >> 88) as u8,
        (x >> 80) as u8,
        (x >> 72) as u8,
        (x >> 64) as u8,
        (x >> 56) as u8,
        (x >> 48) as u8,
        (x >> 40) as u8,
        (x >> 32) as u8,
        (x >> 24) as u8,
        (x >> 16) as u8,
        (x >> 8) as u8,
        x as u8,
    ];
    proof {
        lemma_i2osp_be16(x);
    }
    assert(r@ =~= i2osp(x as nat, 16));
    r
}

// SP 800-38D §6.4 GHASH over d || 0^v, d = data[from..to], continuing from *y0 = GHASH_H(s[0..off]), in place. The buffer
// comes whole, with the two ends: each octet read is then compared with the buffer's own length, where a slice's pointer
// and length would leave CT-ASM a relation of three variables to keep. The parameters' order is for CT-ASM too: `to` alone
// is past the sixth register, where a constant is a `push $0` it does not decode and a slice is copied through an xmm
// register that keeps no pointer.
#[ct::secret(y0, h, data)] #[ct::public(from, to)]
fn ghash_padded(
    y0: &mut u128,
    h: &u128,
    data: &[u8],
    from: usize,
    to: usize,
    Ghost(s): Ghost<Seq<u8>>,
    Ghost(off): Ghost<int>,
) -> (w: Ghost<nat>)
    requires
        from <= to <= data@.len(),
        0 <= off,
        off % 16 == 0,
        off + (data@.subrange(from as int, to as int) + zero_pad16(data@.subrange(from as int, to as int))).len() <= s.len(),
        s.subrange(off, off + (data@.subrange(from as int, to as int) + zero_pad16(data@.subrange(from as int, to as int))).len()) == data@.subrange(from as int, to as int) + zero_pad16(data@.subrange(from as int, to as int)),
        *old(y0) == ghash(*h, s.take(off)),
    ensures
        *final(y0) == ghash(*h, s.take(off + (data@.subrange(from as int, to as int) + zero_pad16(data@.subrange(from as int, to as int))).len())),
        // a full block's iteration, load and multiply (145), then the padded last block's copy, load and multiply
        w@ <= 10 * data@.subrange(from as int, to as int).len() + 160,
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    let ghost mut work: nat = 0;
    let ghost d = data@.subrange(from as int, to as int);
    let len = to - from;
    let ghost p = d + zero_pad16(d);
    let h = *h;
    let mut y = *y0;
    let mut i: usize = 0;
    let ghost mut nb: int = 0;
    while len - i >= 16
        invariant
            0 <= off,
            off % 16 == 0,
            p == d + zero_pad16(d),
            off + p.len() <= s.len(),
            s.subrange(off, off + p.len()) == p,
            from <= to <= data@.len(),
            len == to - from,
            d == data@.subrange(from as int, to as int),
            i <= len,
            i == 16 * nb,
            y == ghash(h, s.take(off + i)),
            16 * work <= 145 * i,
        decreases len - i,
    {
        let (blk, Ghost(wl)) = load_be128(data, from + i);
        proof {
            assert(data@.subrange(from + i, from + i + 16) =~= d.subrange(i as int, i + 16));
            let t = s.take(off + i + 16);
            let tb = t.subrange(off + i, off + i + 16);
            assert forall|k: int| 0 <= k < 16 implies #[trigger] tb[k]
                == d.subrange(i as int, i + 16)[k] by {
                assert(s.subrange(off, off + p.len())[i + k] == p[i + k]);
            }
            assert(t.subrange(0, off + i) =~= s.take(off + i));
            assert(tb =~= d.subrange(i as int, i + 16));
            // SP 800-38D §6.4 step 4: one block of GHASH.
            assert(ghash(h, t) == gf128_mul(ghash(h, s.take(off + i)) ^ (os2ip(
                d.subrange(i as int, i + 16),
            ) as u128), h));
        }
        let (y1, Ghost(wm)) = gf128_mul_exec(y ^ blk, h);
        y = y1;
        i += 16;
        proof {
            nb = nb + 1;
            work = work + 1 + wl + wm;
        }
    }
    // SP 800-38D §7.1 step 4: the last partial block, zero-padded to 16 bytes.
    let r = len - i;
    proof {
        lemma_fundamental_div_mod_converse(len as int, 16, nb, r as int);
    }
    if r > 0 {
        let mut buf = [0u8; 16];
        let mut j: usize = 0;
        // 16 steps whatever r is, as `gctr_write`'s
        while j < 16
            invariant
                from <= to <= data@.len(),
                d == data@.subrange(from as int, to as int),
                i + r == len == to - from,
                r < 16,
                j <= 16,
                16 * work <= 145 * i + 16 * j,
                forall|k: int| 0 <= k < j && k < r ==> buf@[k] == d[i + k],
                forall|k: int| 0 <= k < 16 && (j <= k || r <= k) ==> buf@[k] == 0u8,
            decreases 16 - j,
        {
            buf[j] = if j < r { byte_at(data, from + i + j) } else { 0 };
            j += 1;
            proof {
                work = work + 1;
            }
        }
        let (blk, Ghost(wl)) = load_be128(buf.as_slice(), 0);
        proof {
            assert(p.len() == i + 16);
            let t = s.take(off + i + 16);
            let tb = t.subrange(off + i, off + i + 16);
            assert forall|k: int| 0 <= k < 16 implies #[trigger] tb[k]
                == buf@[k] by {
                assert(s.subrange(off, off + p.len())[i + k] == p[i + k]);
            }
            assert(t.subrange(0, off + i) =~= s.take(off + i));
            assert(tb =~= buf@.subrange(0, 16));
            // SP 800-38D §6.4 step 4: the padded last block.
            assert(ghash(h, t) == gf128_mul(ghash(h, s.take(off + i)) ^ (os2ip(
                buf@.subrange(0, 16),
            ) as u128), h));
        }
        let (y1, Ghost(wm)) = gf128_mul_exec(y ^ blk, h);
        y = y1;
        proof {
            work = work + wl + wm;
        }
    } else {
        assert(p.len() == i);
    }
    *y0 = y;
    Ghost(work)
}

// SP 800-38D §6.5, §7.1 step 2: the counter block nonce || [c]_32.
// Not inlined: hoisted out of `gctr_write`'s loop, the nonce's last word was read by `movss`, which CT-ASM does not decode.
#[inline(never)]
#[ct::secret(nonce)] #[ct::public(c)]
fn ctr_block(nonce: &[u8], c: u32) -> (r: ([u8; 16], Ghost<nat>))
    requires
        nonce@.len() == 12,
    ensures
        r.0@ == nonce@ + i2osp(c as nat, 4),
        r.1@ == 12,
{
    let ghost mut work: nat = 0;
    let mut r = [0u8; 16];
    let mut i: usize = 0;
    while i < 12
        invariant
            nonce.len() == 12,
            i <= 12,
            work == i,
            forall|k: int| 0 <= k < i ==> r@[k] == nonce@[k],
        decreases 12 - i,
    {
        r[i] = nonce[i];
        i += 1;
        proof {
            work = work + 1;
        }
    }
    r[12] = (c >> 24) as u8;
    r[13] = (c >> 16) as u8;
    r[14] = (c >> 8) as u8;
    r[15] = c as u8;
    proof {
        crate::sha256::lemma_i2osp_be4(c);
    }
    assert(r@ =~= nonce@ + i2osp(c as nat, 4));
    (r, Ghost(work))
}

proof fn bv_u32_bytes(c: u32) by (bit_vector)
    ensures
        ((c >> 24) as u8) as u32 * 0x100_0000 + ((c >> 16) as u8) as u32 * 0x1_0000 + ((
        c >> 8) as u8) as u32 * 0x100 + (c as u8) as u32 == c,
{
}

proof fn lemma_wrapping_inc(c: u32)
    ensures
        vstd::wrapping::u32_specs::wrapping_add(c, 1) as nat == (c as nat + 1) % 0x1_0000_0000,
{
}

// SP 800-38D §6.2: inc32 of nonce || [c]_32 is nonce || [c + 1 mod 2^32]_32.
proof fn lemma_inc32(nonce: Seq<u8>, c: u32)
    requires
        nonce.len() == 12,
    ensures
        inc32(nonce + i2osp(c as nat, 4)) == nonce + i2osp(
            vstd::wrapping::u32_specs::wrapping_add(c, 1) as nat,
            4,
        ),
{
    let cb = nonce + i2osp(c as nat, 4);
    crate::sha256::lemma_i2osp_be4(c);
    assert(cb.subrange(0, 12) =~= nonce);
    let lo = cb.subrange(12, 16);
    assert(lo =~= i2osp(c as nat, 4));
    crate::sha256::lemma_os2ip4(lo);
    bv_u32_bytes(c);
    assert(os2ip(lo) == c as nat);
    lemma_wrapping_inc(c);
}

// SP 800-38D §7.1 step 2: J0 = nonce || [1]_32, and the first payload counter block is
// nonce || [2]_32.
pub(crate) proof fn lemma_j0(nonce: Seq<u8>)
    requires
        nonce.len() == 12,
    ensures
        gcm_j0(nonce) =~= nonce + i2osp(1, 4),
        inc32(gcm_j0(nonce)) =~= nonce + i2osp(2, 4),
{
    reveal_with_fuel(i2osp, 5);
    assert(i2osp(1, 4) =~= seq![0u8, 0u8, 0u8, 1u8]);
    lemma_inc32(nonce, 1);
    assert(vstd::wrapping::u32_specs::wrapping_add(1u32, 1) == 2);
}

/// SP 800-38D §6.5: GCTR preserves the length of its input.
pub proof fn lemma_gctr_len(key: Seq<u8>, icb: Seq<u8>, x: Seq<u8>)
    ensures
        gctr(key, icb, x).len() == x.len(),
    decreases x.len(),
{
    if x.len() > 0 {
        let n: int = if x.len() >= 16 {
            16
        } else {
            x.len() as int
        };
        lemma_gctr_len(key, inc32(icb), x.subrange(n, x.len() as int));
    }
}

// One block of gctr_write's loop: writing X_i xor CIPH_K(CB_i) at off keeps its invariant at off + n.
proof fn lemma_gctr_write_step(
    key: Seq<u8>,
    nonce: Seq<u8>,
    c: u32,
    x: Seq<u8>,
    off: int,
    n: int,
    ks: Seq<u8>,
    o: Seq<u8>,
    o2: Seq<u8>,
    old: Seq<u8>,
    target: Seq<u8>,
)
    requires
        nonce.len() == 12,
        0 <= off < x.len(),
        n == if x.len() - off >= 16 { 16 } else { x.len() - off },
        ks.len() == 16,
        ks == spec_aes128_encrypt(key, nonce + i2osp(c as nat, 4)),
        x.len() <= old.len(),
        o.len() == old.len(),
        o.skip(off) == old.skip(off),
        o.take(off) + gctr(key, nonce + i2osp(c as nat, 4), x.skip(off)) == target,
        o2 == o.take(off) + xor_bytes(x.subrange(off, off + n), ks.subrange(0, n)) + o.skip(off + n),
    ensures
        o2.len() == old.len(),
        o2.skip(off + n) == old.skip(off + n),
        o2.take(off + n) + gctr(
            key,
            nonce + i2osp(vstd::wrapping::u32_specs::wrapping_add(c, 1) as nat, 4),
            x.skip(off + n),
        ) == target,
{
    hide(spec_aes128_encrypt);
    let icb = nonce + i2osp(c as nat, 4);
    let rest = x.skip(off);
    let xb = xor_bytes(x.subrange(off, off + n), ks.subrange(0, n));
    assert(rest.subrange(0, n) =~= x.subrange(off, off + n));
    assert(rest.subrange(n, rest.len() as int) =~= x.skip(off + n));
    lemma_inc32(nonce, c);
    // SP 800-38D §6.5 steps 5-7: one block of GCTR.
    assert(gctr(key, icb, rest) == xb + gctr(key, inc32(icb), x.skip(off + n)));
    assert(o2.take(off + n) =~= o.take(off) + xb);
    assert(o2.skip(off + n) =~= o.skip(off).skip(n));
    assert(old.skip(off + n) =~= old.skip(off).skip(n));
    assert(o.take(off) + (xb + gctr(key, inc32(icb), x.skip(off + n))) =~= o2.take(off + n) + gctr(
        key,
        inc32(icb),
        x.skip(off + n),
    ));
}

// SP 800-38D §6.5 GCTR from counter block nonce || [c0]_32, written over out[0..x.len()].
#[ct::secret(rk, nonce, x, out)] #[ct::public(c0)]
pub(crate) fn gctr_write(
    rk: &[u8; 176],
    Ghost(key): Ghost<Seq<u8>>,
    nonce: &[u8],
    c0: u32,
    x: &[u8],
    out: &mut [u8],
) -> (w: Ghost<nat>)
    requires
        rk_ok(rk@, key),
        nonce@.len() == 12,
        x@.len() <= old(out)@.len(),
    ensures
        final(out)@ == gctr(key, nonce@ + i2osp(c0 as nat, 4), x@) + old(out)@.skip(x@.len() as int),
        // per 16-byte block: its iteration, the counter block (12), one AES block (18250), the xor and copy (2 x 16)
        w@ <= c_gctr_w(x@.len() as int),
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    reveal(c_gctr_w);
    // out's length is a usize
    let _ol = out.len();
    let ghost mut work: nat = 0;
    let ghost mut nb: nat = 0;
    let ghost target = gctr(key, nonce@ + i2osp(c0 as nat, 4), x@);
    let mut c = c0;
    let mut off: usize = 0;
    assert(x@.skip(0) =~= x@);
    while off < x.len()
        invariant
            rk_ok(rk@, key),
            nonce@.len() == 12,
            off <= x.len(),
            x@.len() <= old(out)@.len() == _ol,
            out@.len() == old(out)@.len(),
            out@.skip(off as int) == old(out)@.skip(off as int),
            out@.take(off as int) + gctr(key, nonce@ + i2osp(c as nat, 4), x@.skip(off as int)) == target,
            work <= 19638 * nb,
            16 * nb <= off + 15,
            off < x.len() ==> off == 16 * nb,
        decreases x.len() - off,
    {
        let (cb, Ghost(wc)) = ctr_block(nonce, c);
        let (ks, Ghost(we)) = encrypt_rk(rk, Ghost(key), &cb);
        let n: usize = if x.len() - off >= 16 {
            16
        } else {
            x.len() - off
        };
        let mut blk = [0u8; 16];
        let mut j: usize = 0;
        // 16 steps whatever n is: the counter's end is then a constant, where CT-ASM would need `j < n <= 16`
        while j < 16
            invariant
                n <= 16,
                off + n <= x.len(),
                j <= 16,
                forall|k: int| 0 <= k < j && k < n ==> #[trigger] blk@[k] == x@[off + k] ^ ks@[k],
            decreases 16 - j,
        {
            let b = if j < n { byte_at(x, off + j) } else { 0 };
            blk[j] = b ^ ks[j];
            j += 1;
        }
        let ghost o = out@;
        let Ghost(wk) = copy_at(out, off, vstd::slice::slice_subrange(blk.as_slice(), 0, n));
        proof {
            assert(blk@.subrange(0, n as int) =~= xor_bytes(x@.subrange(off as int, off + n), ks@.subrange(0, n as int)));
            lemma_gctr_write_step(key, nonce@, c, x@, off as int, n as int, ks@, o, out@, old(out)@, target);
        }
        c = c.wrapping_add(1);
        off += n;
        proof {
            work = work + 1 + wc + we + 16 + wk;
            nb = nb + 1;
        }
    }
    assert(out@.take(off as int) + gctr(key, nonce@ + i2osp(c as nat, 4), x@.skip(off as int)) =~= out@.take(
        off as int,
    ));
    assert(out@ =~= out@.take(off as int) + out@.skip(off as int));
    Ghost(work)
}

// `gctr_write` on a `Vec` (the GCM roots' outputs; see `copy_at_vec`).
#[ct::secret(rk, nonce, x, out)] #[ct::public(c0)]
pub(crate) fn gctr_write_vec(
    rk: &[u8; 176],
    Ghost(key): Ghost<Seq<u8>>,
    nonce: &[u8],
    c0: u32,
    x: &[u8],
    out: &mut Vec<u8>,
) -> (w: Ghost<nat>)
    requires
        rk_ok(rk@, key),
        nonce@.len() == 12,
        x@.len() <= old(out)@.len() <= usize::MAX,
    ensures
        final(out)@ == gctr(key, nonce@ + i2osp(c0 as nat, 4), x@) + old(out)@.skip(x@.len() as int),
        // per 16-byte block: its iteration, the counter block (12), one AES block (18250), the xor and copy (2 x 16)
        w@ <= c_gctr_w(x@.len() as int),
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    reveal(c_gctr_w);
    let ghost mut work: nat = 0;
    let ghost mut nb: nat = 0;
    let ghost target = gctr(key, nonce@ + i2osp(c0 as nat, 4), x@);
    let mut c = c0;
    let mut off: usize = 0;
    assert(x@.skip(0) =~= x@);
    while off < x.len()
        invariant
            rk_ok(rk@, key),
            nonce@.len() == 12,
            off <= x.len(),
            x@.len() <= old(out)@.len() <= usize::MAX,
            out@.len() == old(out)@.len(),
            out@.skip(off as int) == old(out)@.skip(off as int),
            out@.take(off as int) + gctr(key, nonce@ + i2osp(c as nat, 4), x@.skip(off as int)) == target,
            work <= 19638 * nb,
            16 * nb <= off + 15,
            off < x.len() ==> off == 16 * nb,
        decreases x.len() - off,
    {
        let (cb, Ghost(wc)) = ctr_block(nonce, c);
        let (ks, Ghost(we)) = encrypt_rk(rk, Ghost(key), &cb);
        let n: usize = if x.len() - off >= 16 {
            16
        } else {
            x.len() - off
        };
        let mut blk = [0u8; 16];
        let mut j: usize = 0;
        // 16 steps whatever n is: the counter's end is then a constant, where CT-ASM would need `j < n <= 16`
        while j < 16
            invariant
                n <= 16,
                off + n <= x.len(),
                j <= 16,
                forall|k: int| 0 <= k < j && k < n ==> #[trigger] blk@[k] == x@[off + k] ^ ks@[k],
            decreases 16 - j,
        {
            let b = if j < n { byte_at(x, off + j) } else { 0 };
            blk[j] = b ^ ks[j];
            j += 1;
        }
        let ghost o = out@;
        let Ghost(wk) = copy_at_vec(out, off, vstd::slice::slice_subrange(blk.as_slice(), 0, n));
        proof {
            assert(blk@.subrange(0, n as int) =~= xor_bytes(x@.subrange(off as int, off + n), ks@.subrange(0, n as int)));
            lemma_gctr_write_step(key, nonce@, c, x@, off as int, n as int, ks@, o, out@, old(out)@, target);
        }
        c = c.wrapping_add(1);
        off += n;
        proof {
            work = work + 1 + wc + we + 16 + wk;
            nb = nb + 1;
        }
    }
    assert(out@.take(off as int) + gctr(key, nonce@ + i2osp(c as nat, 4), x@.skip(off as int)) =~= out@.take(
        off as int,
    ));
    assert(out@ =~= out@.take(off as int) + out@.skip(off as int));
    Ghost(work)
}


// SP 800-38D §7.1 step 4: a zero-padded string is a whole number of blocks.
proof fn lemma_pad16(d: Seq<u8>)
    ensures
        (d + zero_pad16(d)).len() % 16 == 0,
{
    let l = d.len() as int;
    lemma_fundamental_div_mod(l, 16);
    lemma_mod_pos_bound(l, 16);
    if l % 16 == 0 {
        lemma_mod_multiples_basic(l / 16, 16);
    } else {
        lemma_mod_multiples_basic(l / 16 + 1, 16);
    }
}

// SP 800-38D §7.1 step 5: the GHASH input S = A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64, in its
// three parts.
proof fn lemma_tag_layout(aad: Seq<u8>, c: Seq<u8>)
    ensures
        ({
            let pa = aad + zero_pad16(aad);
            let pc = c + zero_pad16(c);
            let ls = i2osp(8 * aad.len(), 8) + i2osp(8 * c.len(), 8);
            let s = aad + zero_pad16(aad) + c + zero_pad16(c) + i2osp(8 * aad.len(), 8) + i2osp(8 * c.len(), 8);
            &&& ls.len() == 16
            &&& pa.len() % 16 == 0
            &&& s.len() == pa.len() + pc.len() + 16
            &&& s.subrange(0, pa.len() as int) == pa
            &&& s.subrange(pa.len() as int, (pa.len() + pc.len()) as int) == pc
            &&& s.subrange((pa.len() + pc.len()) as int, s.len() as int) == ls
            &&& s.take(0).len() == 0
        }),
{
    // Only the parts' lengths matter below.
    hide(i2osp);
    hide(zero_pad16);
    let pa = aad + zero_pad16(aad);
    let pc = c + zero_pad16(c);
    let ls = i2osp(8 * aad.len(), 8) + i2osp(8 * c.len(), 8);
    let s = aad + zero_pad16(aad) + c + zero_pad16(c) + i2osp(8 * aad.len(), 8) + i2osp(8 * c.len(), 8);
    lemma_i2osp_len(8 * aad.len(), 8);
    lemma_i2osp_len(8 * c.len(), 8);
    lemma_pad16(aad);
    assert(s =~= pa + pc + ls);
    assert(s.subrange(0, pa.len() as int) =~= pa);
    assert(s.subrange(pa.len() as int, (pa.len() + pc.len()) as int) =~= pc);
    assert(s.subrange((pa.len() + pc.len()) as int, s.len() as int) =~= ls);
    assert(s.take(0).len() == 0);
}

// SP 800-38D §7.1 step 5: [len(A)]_64 || [len(C)]_64 from its sixteen stored bytes.
proof fn lemma_len_block(lb: Seq<u8>, la: u64, lc: u64)
    requires
        lb.len() == 16,
        lb[0] == (la >> 56) as u8,
        lb[1] == (la >> 48) as u8,
        lb[2] == (la >> 40) as u8,
        lb[3] == (la >> 32) as u8,
        lb[4] == (la >> 24) as u8,
        lb[5] == (la >> 16) as u8,
        lb[6] == (la >> 8) as u8,
        lb[7] == la as u8,
        lb[8] == (lc >> 56) as u8,
        lb[9] == (lc >> 48) as u8,
        lb[10] == (lc >> 40) as u8,
        lb[11] == (lc >> 32) as u8,
        lb[12] == (lc >> 24) as u8,
        lb[13] == (lc >> 16) as u8,
        lb[14] == (lc >> 8) as u8,
        lb[15] == lc as u8,
    ensures
        lb == i2osp(la as nat, 8) + i2osp(lc as nat, 8),
{
    crate::sha256::lemma_i2osp_be8(la);
    crate::sha256::lemma_i2osp_be8(lc);
    assert(lb =~= i2osp(la as nat, 8) + i2osp(lc as nat, 8));
}

// SP 800-38D §6.4 step 4: the last block of GHASH.
proof fn lemma_ghash_last(h: u128, s: Seq<u8>, n: int)
    requires
        0 <= n,
        s.len() == n + 16,
    ensures
        ghash(h, s) == gf128_mul(ghash(h, s.take(n)) ^ (os2ip(s.subrange(n, s.len() as int)) as u128), h),
{
    hide(gf128_mul);
    assert(s.subrange(0, n) =~= s.take(n));
}

// SP 800-38D §6.5: GCTR_K(J0, X) on the one full block X = [y]_128.
proof fn lemma_tag_gctr(key: Seq<u8>, nonce: Seq<u8>, y: u128, yb: Seq<u8>, ks: Seq<u8>, t: Seq<u8>)
    requires
        nonce.len() == 12,
        yb == i2osp(y as nat, 16),
        ks == spec_aes128_encrypt(key, nonce + i2osp(1, 4)),
        ks.len() == 16,
        t.len() == 16,
        forall|k: int| 0 <= k < 16 ==> #[trigger] t[k] == yb[k] ^ ks[k],
    ensures
        t == gctr(key, gcm_j0(nonce), i2osp(y as nat, 16)),
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    let x = i2osp(y as nat, 16);
    lemma_j0(nonce);
    lemma_i2osp_len(y as nat, 16);
    assert(x.subrange(16, 16) =~= Seq::<u8>::empty());
    assert(gctr(key, inc32(gcm_j0(nonce)), Seq::<u8>::empty()) == Seq::<u8>::empty());
    assert(gctr(key, gcm_j0(nonce), x) == xor_bytes(
        x.subrange(0, 16),
        spec_aes128_encrypt(key, gcm_j0(nonce)).subrange(0, 16),
    ) + gctr(key, inc32(gcm_j0(nonce)), x.subrange(16, 16)));
    assert(t =~= gctr(key, gcm_j0(nonce), x));
}

/// `gctr_write`'s work over `l` octets; opaque, so its callers' contexts hold no arithmetic they do not reveal.
#[verifier::opaque]
pub(crate) open spec fn c_gctr_w(l: int) -> int {
    1228 * l + 18411
}

/// `gcm_tag_fin`'s work over `l` octets of AAD and ciphertext; opaque, as `c_gctr_w`.
#[verifier::opaque]
pub(crate) open spec fn c_tag_w(l: int) -> int {
    10 * l + 480
}

/// `gcm_tag_keys`'s work: two AES blocks and two 16-octet loads; opaque, as `c_gctr_w`.
#[verifier::opaque]
pub(crate) open spec fn c_tag_keys() -> int {
    39214
}

/// The hash subkey H as its 128-bit integer and the tag's mask E_K(J0): what `gcm_tag_fin` needs of the key.
pub(crate) open spec fn tag_keys_ok(h: u128, ks: Seq<u8>, key: Seq<u8>, nonce: Seq<u8>) -> bool {
    &&& h as nat == os2ip(spec_aes128_encrypt(key, Seq::new(16, |i: int| 0u8)))
    &&& ks == spec_aes128_encrypt(key, nonce + i2osp(1, 4))
}

/// SP 800-38D §7.1 step 1 and step 6's one counter block: two AES blocks, once for all the tags under one key and nonce.
#[ct::secret(rk, nonce)]
pub(crate) fn gcm_tag_keys(rk: &[u8; 176], Ghost(key): Ghost<Seq<u8>>, nonce: &[u8]) -> (r: (u128, [u8; 16], Ghost<nat>))
    requires
        rk_ok(rk@, key),
        nonce@.len() == 12,
    ensures
        tag_keys_ok(r.0, r.1@, key, nonce@),
        r.2@ <= c_tag_keys(),
{
    hide(spec_aes128_encrypt);
    hide(key_word);
    reveal(c_tag_keys);
    // H = CIPH_K(0^128)
    let zero = [0u8; 16];
    assert(zero@ =~= Seq::new(16, |i: int| 0u8));
    let (mut hb, Ghost(w1)) = encrypt_rk(rk, Ghost(key), &zero);
    let (h, Ghost(w2)) = load_be128(hb.as_slice(), 0);
    assert(hb@.subrange(0, 16) =~= hb@);
    let (cb, Ghost(w3)) = ctr_block(nonce, 1);
    let (ks, Ghost(w4)) = encrypt_rk(rk, Ghost(key), &cb);
    // H's octets (tr-43)
    wipe16(&mut hb);
    assert(hb@ == zeroed(16));
    (h, ks, Ghost(w1 + w2 + w3 + w4))
}

/// SP 800-38D §7.1 steps 1, 2, 5, 6: the tag GCTR_K(J0, GHASH_H(A || 0^v || C || 0^u || lengths)).
#[ct::secret(rk, nonce, aad, c)]
pub(crate) fn gcm_tag_exec(rk: &[u8; 176], Ghost(key): Ghost<Seq<u8>>, nonce: &[u8], aad: &[u8], c: &[u8]) -> (t: ([u8; 16], Ghost<nat>))
    requires
        rk_ok(rk@, key),
        nonce@.len() == 12,
        aad@.len() <= MAX_INPUT_LEN,
        c@.len() <= GCM_MAX_PT_LEN,
    ensures
        t.0@ == gcm_tag(key, nonce@, aad@, c@),
        t.1@ <= c_tag_keys() + c_tag_w(aad@.len() + c@.len() as int),
{
    hide(gcm_tag);
    let (h, mut ks, Ghost(w0)) = gcm_tag_keys(rk, Ghost(key), nonce);
    assert(aad@.take(aad@.len() as int) =~= aad@ && c@.subrange(0, c@.len() as int) =~= c@);
    let (t, Ghost(w)) = gcm_tag_fin(0, c.len(), &h, &ks, Ghost(key), Ghost(nonce@), aad, aad.len(), c);
    // E_K(J0), the tag's mask (tr-43)
    wipe16(&mut ks);
    assert(ks@ == zeroed(16));
    (t, Ghost(w0 + w))
}

/// AES-128-GCM of an empty plaintext, which is the tag of the associated data `aad` alone, with its work: the Retry
/// Integrity Tag (RFC 9001 §5.8).
#[ct::secret(key, nonce, aad)]
#[inline(never)]
pub fn aes128_gcm_tag(key: &[u8; 16], nonce: &[u8; 12], aad: &[u8]) -> (r: ([u8; 16], Ghost<nat>))
    requires
        aad@.len() <= MAX_INPUT_LEN,
    ensures
        r.0@ == spec_gcm_seal(key@, nonce@, aad@, Seq::empty()),
        r.1@ <= 10 * aad@.len() + 100_000,
{
    hide(spec_aes128_encrypt);
    hide(gcm_tag);
    hide(key_word);
    let mut rk = [0u8; 176];
    let Ghost(w0) = expand_key(key.as_slice(), &mut rk);
    let (h, mut ks, Ghost(w1)) = gcm_tag_keys(&rk, Ghost(key@), nonce.as_slice());
    let (t, Ghost(w2)) = gcm_tag_fin(0, 0, &h, &ks, Ghost(key@), Ghost(nonce@), aad, aad.len(), aad);
    // the round keys and E_K(J0), the tag's mask (tr-43)
    wipe176(&mut rk);
    wipe16(&mut ks);
    proof {
        reveal(c_tag_w);
        reveal(c_tag_keys);
        assert(rk@ == zeroed(176) && ks@ == zeroed(16));
        assert(aad@.take(aad@.len() as int) =~= aad@ && aad@.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(gctr(key@, inc32(gcm_j0(nonce@)), Seq::<u8>::empty()) =~= Seq::<u8>::empty());
        assert(spec_gcm_seal(key@, nonce@, aad@, Seq::empty()) =~= gcm_tag(key@, nonce@, aad@, Seq::empty()));
    }
    (t, Ghost(w0 + w1 + w2))
}

/// The tag from H and E_K(J0) (`gcm_tag_keys`), of the associated data `ab[..al]` and the ciphertext `cb[from..to]`.
#[ct::secret(h, ks, ab, cb)] #[ct::public(al, from, to)]
#[inline(never)]
pub(crate) fn gcm_tag_fin(
    from: usize,
    to: usize,
    h: &u128,
    ks: &[u8; 16],
    Ghost(key): Ghost<Seq<u8>>,
    Ghost(nonce): Ghost<Seq<u8>>,
    ab: &[u8],
    al: usize,
    cb: &[u8],
) -> (t: ([u8; 16], Ghost<nat>))
    requires
        tag_keys_ok(*h, ks@, key, nonce),
        nonce.len() == 12,
        al <= ab@.len(),
        from <= to <= cb@.len(),
        al <= MAX_INPUT_LEN,
        to - from <= GCM_MAX_PT_LEN,
    ensures
        t.0@ == gcm_tag(key, nonce, ab@.take(al as int), cb@.subrange(from as int, to as int)),
        // two GHASH runs, the lengths block, the xor
        t.1@ <= c_tag_w(al + (to - from)),
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    hide(ghash);
    hide(gctr);
    reveal(c_tag_w);
    let ghost aad = ab@.take(al as int);
    let ghost c = cb@.subrange(from as int, to as int);
    let ghost pa = aad + zero_pad16(aad);
    let ghost pc = c + zero_pad16(c);
    let ghost ls = i2osp(8 * aad.len(), 8) + i2osp(8 * c.len(), 8);
    let ghost s = aad + zero_pad16(aad) + c + zero_pad16(c) + i2osp(8 * aad.len(), 8) + i2osp(
        8 * c.len(),
        8,
    );
    proof {
        lemma_tag_layout(aad, c);
        assert(ghash(*h, s.take(0)) == 0) by {
            reveal_with_fuel(ghash, 1);
        }
    }
    assert(ab@.subrange(0, al as int) =~= aad);
    // SP 800-38D §7.1 step 5: GHASH over A || 0^v, then C || 0^u.
    let mut y: u128 = 0;
    let Ghost(w3) = ghash_padded(&mut y, h, ab, 0, al, Ghost(s), Ghost(0));
    let Ghost(w4) = ghash_padded(&mut y, h, cb, from, to, Ghost(s), Ghost(pa.len() as int));
    // SP 800-38D §7.1 step 5: the last block, [len(A)]_64 || [len(C)]_64 in bits.
    let la: u64 = 8 * (al as u64);
    let lc: u64 = 8 * ((to - from) as u64);
    let mut lb = [0u8; 16];
    lb[0] = (la >> 56) as u8;
    lb[1] = (la >> 48) as u8;
    lb[2] = (la >> 40) as u8;
    lb[3] = (la >> 32) as u8;
    lb[4] = (la >> 24) as u8;
    lb[5] = (la >> 16) as u8;
    lb[6] = (la >> 8) as u8;
    lb[7] = la as u8;
    lb[8] = (lc >> 56) as u8;
    lb[9] = (lc >> 48) as u8;
    lb[10] = (lc >> 40) as u8;
    lb[11] = (lc >> 32) as u8;
    lb[12] = (lc >> 24) as u8;
    lb[13] = (lc >> 16) as u8;
    lb[14] = (lc >> 8) as u8;
    lb[15] = lc as u8;
    proof {
        lemma_len_block(lb@, la, lc);
    }
    let (lbv, Ghost(w5)) = load_be128(lb.as_slice(), 0);
    proof {
        let n = (pa.len() + pc.len()) as int;
        assert(lb@.subrange(0, 16) =~= lb@);
        assert(s.take(s.len() as int) =~= s);
        lemma_ghash_last(*h, s, n);
    }
    let (y, Ghost(w6)) = gf128_mul_exec(y ^ lbv, *h);
    // SP 800-38D §7.1 step 6: T = GCTR_K(J0, S), one full block.
    let yb = store_be128(y);
    let ghost mut work: nat = w3 + w4 + w5 + w6;
    let mut t = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            work == w3 + w4 + w5 + w6 + i,
            forall|k: int| 0 <= k < i ==> #[trigger] t@[k] == yb@[k] ^ ks@[k],
        decreases 16 - i,
    {
        t[i] = yb[i] ^ ks[i];
        i += 1;
        proof {
            work = work + 1;
        }
    }
    proof {
        lemma_tag_gctr(key, nonce, y, yb@, ks@, t@);
    }
    (t, Ghost(work))
}

// The tag compare: one masked step, so diff stays 0 exactly while the bytes match.
proof fn bv_ctacc(acc: u8, a: u8, b: u8) by (bit_vector)
    ensures
        ((acc | (a ^ b)) == 0) == (acc == 0 && a == b),
{
}

/// SP 800-38D §7.2 step 8: whether the 16 bytes of `ct` at `n` are the tag `t`, all 16 compared, no early
/// exit. The one tag compare of every GCM open in this crate. It releases the verdict, so the caller proves first that
/// the verdict is its own outcome (`ct::outcome`).
#[inline(never)]
#[ct::secret(t, ct)] #[ct::public(n)]
pub(crate) fn tag_is(t: &[u8; 16], ct: &[u8], n: usize) -> (r: (bool, Ghost<nat>))
    requires
        n + 16 <= ct@.len(),
        crate::ct::released(ct@.subrange(n as int, n + 16) != t@),
    ensures
        r.0 == (ct@.subrange(n as int, n + 16) == t@),
        r.1@ == 16,
{
    let ghost mut work: nat = 0;
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    while i < 16
        invariant
            n + 16 <= ct.len(),
            i <= 16,
            work == i,
            (diff == 0) == (ct@.subrange(n as int, n + i) =~= t@.take(i as int)),
        decreases 16 - i,
    {
        proof {
            bv_ctacc(diff, ct@[n + i], t@[i as int]);
            let s0 = ct@.subrange(n as int, n + i);
            let t0 = t@.take(i as int);
            let s1 = ct@.subrange(n as int, n + i + 1);
            let t1 = t@.take(i + 1);
            assert(s1 =~= s0.push(ct@[n + i]));
            assert(t1 =~= t0.push(t@[i as int]));
            if s1 =~= t1 {
                assert(s1.drop_last() =~= t1.drop_last());
                assert(s1[i as int] == t1[i as int]);
            }
        }
        diff = diff | (byte_at(ct, n + i) ^ t[i]);
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(t@.take(16) =~= t@);
    // The only branch on tag bytes; it reveals only accept/reject, which the caller learns anyway.
    // Negated after the call: as the fn's last act the call would be a jump, where CT-ASM sees no release.
    (!crate::ct::declassify(diff != 0), Ghost(work))
}

// aes128_gcm_seal's buffer: C written over its first |C| octets, then T at |C|, makes exactly C || T.
proof fn lemma_seal_layout(c: Seq<u8>, z: Seq<u8>, o1: Seq<u8>, t: Seq<u8>, o2: Seq<u8>)
    requires
        z.len() == c.len() + 16,
        o1 == c + z.skip(c.len() as int),
        t.len() == 16 ==> o2 == o1.take(c.len() as int) + t + o1.skip(c.len() + 16 as int),
    ensures
        o1.subrange(0, c.len() as int) == c,
        t.len() == 16 ==> o2 == c + t,
{
    assert(o1.subrange(0, c.len() as int) =~= c);
    if t.len() == 16 {
        assert(o2 =~= c + t);
    }
}

/// SP 800-38D §7.1 (96-bit IV, 128-bit tag); verified against spec_gcm_seal.
#[verifier::spinoff_prover]
#[ct::secret(key, pt)] #[ct::public(nonce, aad)]
#[inline(never)]
pub fn aes128_gcm_seal(key: &[u8], nonce: &[u8], aad: &[u8], pt: &[u8]) -> (r: Vec<u8>)
    requires
        key@.len() == 16,
        nonce@.len() == 12,
        aad@.len() <= MAX_INPUT_LEN,
        pt@.len() <= GCM_MAX_PT_LEN,
        pt@.len() + 16 <= usize::MAX,  // the output's length; implied by GCM_MAX_PT_LEN on 64-bit targets
    ensures
        r@ == spec_gcm_seal(key@, nonce@, aad@, pt@),
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    hide(gcm_tag);
    hide(gctr);
    let mut rk = [0u8; 176];
    let _ = expand_key(key, &mut rk);
    // Made at its final length: C is pt.len() octets and T is 16.
    let mut out: Vec<u8> = vec![0u8; pt.len() + 16];
    // SP 800-38D §7.1 step 3: C = GCTR_K(inc32(J0), P), inc32(J0) = nonce || [2]_32.
    proof {
        lemma_j0(nonce@);
    }
    let ghost z = out@;
    gctr_write_vec(&rk, Ghost(key@), nonce, 2, pt, &mut out);
    let ghost c = gctr(key@, inc32(gcm_j0(nonce@)), pt@);
    let ghost o1 = out@;
    proof {
        lemma_gctr_len(key@, inc32(gcm_j0(nonce@)), pt@);
        lemma_seal_layout(c, z, o1, Seq::empty(), o1);
    }
    // SP 800-38D §7.1 steps 4-7: the tag over A and C; the output is C || T.
    let cs = vstd::slice::slice_subrange(out.as_slice(), 0, pt.len());
    let (t, _) = gcm_tag_exec(&rk, Ghost(key@), nonce, aad, cs);
    // the key schedule holds the key (tr-43)
    wipe176(&mut rk);
    assert(rk@ == zeroed(176));
    copy_at_vec(&mut out, pt.len(), t.as_slice());
    proof {
        lemma_seal_layout(c, z, o1, t@, out@);
    }
    out
}

/// SP 800-38D §7.2; verified against spec_gcm_open. The tag is checked before any plaintext is produced.
#[ct::secret(key)] #[ct::public(nonce, aad, ct)]
#[inline(never)]
pub fn aes128_gcm_open(key: &[u8], nonce: &[u8], aad: &[u8], ct: &[u8]) -> (r: Option<Vec<u8>>)
    requires
        key@.len() == 16,
        nonce@.len() == 12,
        aad@.len() <= MAX_INPUT_LEN,
        ct@.len() <= GCM_MAX_PT_LEN + 16,
    ensures
        r.deep_view() == spec_gcm_open(key@, nonce@, aad@, ct@),
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    if ct.len() < 16 {
        return None;
    }
    let mut rk = [0u8; 176];
    let _ = expand_key(key, &mut rk);
    let n = ct.len() - 16;
    let c = vstd::slice::slice_subrange(ct, 0, n);
    // SP 800-38D §7.2 steps 2, 3, 5-7: T' over A and C.
    let (t, _) = gcm_tag_exec(&rk, Ghost(key@), nonce, aad, c);
    assert(t@ == gcm_tag(key@, nonce@, aad@, ct@.subrange(0, ct.len() - 16)));
    // SP 800-38D §7.2 step 8: compare T with T'.
    proof {
        crate::ct::outcome(crate::ct::Site::GcmOpen { key, nonce, aad, ct });
    }
    let (eq, _) = tag_is(&t, ct, n);
    if !eq {
        wipe176(&mut rk);
        assert(rk@ == zeroed(176));
        return None;
    }
    // SP 800-38D §7.2 step 4: P = GCTR_K(inc32(J0), C), only after the tag matched.
    let mut out: Vec<u8> = vec![0u8; c.len()];
    proof {
        lemma_j0(nonce@);
    }
    gctr_write_vec(&rk, Ghost(key@), nonce, 2, c, &mut out);
    wipe176(&mut rk);
    assert(rk@ == zeroed(176));
    assert(out@ =~= gctr(key@, inc32(gcm_j0(nonce@)), c@));
    Some(out)
}

} // verus!

#[cfg(test)]
mod tests {
    // GCM spec test case 2 (K = 0^128, P = 0^128): H, C and GHASH_H(A = {}, C).
    #[test]
    fn ghash_tc2() {
        let h = 0x66e94bd4ef8a2c3b884cfa59ca342b2eu128;
        assert_eq!(crate::aes::aes128_encrypt_block(&[0; 16], &[0; 16]), h.to_be_bytes());
        let c = 0x0388dace60b6a392f328c2b971b2fe78u128;
        let y = super::gf128_mul_exec(c, h).0;
        // the length block: len(A) = 0, len(C) = 128 bits
        assert_eq!(super::gf128_mul_exec(y ^ 128, h).0, 0xf38cbb1ad69223dcc3457ae5b6b0f885u128);
    }
}
