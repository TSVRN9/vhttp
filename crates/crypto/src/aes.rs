//! AES-128 block cipher (FIPS 197): spec and verified exec code written in constant-time style (timing unverified; see TRUSTED.md).
#[allow(unused_imports)]
use crate::bytes::*;
use byteq::wipe::*;
use vstd::prelude::*;

verus! {

/// FIPS 197-upd1 §4.2 eq. (4.5) xtime: multiplication by x in GF(2^8) modulo x^8 + x^4 + x^3 + x + 1.
pub open spec fn xtime(b: u8) -> u8 {
    if b & 0x80 != 0 {
        ((b & 0x7f) << 1) ^ 0x1b
    } else {
        b << 1
    }
}

/// FIPS 197 §4.2: GF(2^8) product as shift-and-xtime over the low `n` bits of `b`.
pub open spec fn gmul_n(a: u8, b: u8, n: nat) -> u8
    decreases n,
{
    if n == 0 {
        0
    } else {
        (if b & 1 == 1 {
            a
        } else {
            0u8
        }) ^ gmul_n(xtime(a), b >> 1, (n - 1) as nat)
    }
}

/// FIPS 197 §4.2: GF(2^8) multiplication.
pub open spec fn gmul(a: u8, b: u8) -> u8 {
    gmul_n(a, b, 8)
}

/// FIPS 197-upd1 §4.4 eq. (4.11): b^n in GF(2^8).
pub open spec fn gpow(b: u8, n: nat) -> u8
    decreases n,
{
    if n == 0 {
        1
    } else {
        gmul(b, gpow(b, (n - 1) as nat))
    }
}

/// FIPS 197 §5.1.1: multiplicative inverse in GF(2^8), b^254, with 0 mapped to 0.
pub open spec fn ginv(b: u8) -> u8 {
    gpow(b, 254)
}

/// FIPS 197-upd1 §5.1.1 eq. (5.3): bit i of the affine transformation of x, with c = 0x63.
pub open spec fn sbox_bit(x: u8, i: nat) -> u8 {
    ((x >> (i as u8)) ^ (x >> (((i + 4) % 8) as u8)) ^ (x >> (((i + 5) % 8) as u8)) ^ (x >> (
    ((i + 6) % 8) as u8)) ^ (x >> (((i + 7) % 8) as u8)) ^ (0x63u8 >> (i as u8))) & 1
}

/// FIPS 197-upd1 §5.1.1 eq. (5.3): bits 0..n of the affine transformation of x, assembled into a byte.
pub open spec fn sbox_bits(x: u8, n: nat) -> u8
    decreases n,
{
    if n == 0 {
        0
    } else {
        sbox_bits(x, (n - 1) as nat) | (sbox_bit(x, (n - 1) as nat) << (((n - 1) as nat) as u8))
    }
}

/// FIPS 197 §5.1.1: SubBytes substitution of one byte, defined algebraically.
pub open spec fn sbox(b: u8) -> u8 {
    sbox_bits(ginv(b), 8)
}

/// FIPS 197 §5.2: RotWord.
pub open spec fn rot_word(w: Seq<u8>) -> Seq<u8> {
    seq![w[1], w[2], w[3], w[0]]
}

/// FIPS 197 §5.2: SubWord.
pub open spec fn sub_word(w: Seq<u8>) -> Seq<u8> {
    Seq::new(4, |i: int| sbox(w[i]))
}

/// FIPS 197 §5.2: Rcon[j] = x^(j-1) in GF(2^8), j >= 1.
pub open spec fn rcon(j: nat) -> u8
    decreases j,
{
    if j <= 1 {
        1
    } else {
        xtime(rcon((j - 1) as nat))
    }
}

/// FIPS 197 §5.2, Algorithm 2 (Nk = 4): word w[i] of the expanded key.
pub open spec fn key_word(key: Seq<u8>, i: nat) -> Seq<u8>
    decreases i,
{
    if i < 4 {
        key.subrange(4 * i as int, 4 * i + 4 as int)
    } else {
        let prev = key_word(key, (i - 1) as nat);
        let temp = if i % 4 == 0 {
            xor_bytes(sub_word(rot_word(prev)), seq![rcon(i / 4), 0u8, 0u8, 0u8])
        } else {
            prev
        };
        xor_bytes(key_word(key, (i - 4) as nat), temp)
    }
}

/// FIPS 197 §5.1.4: the round key for `round`, words w[4*round .. 4*round+3].
pub open spec fn round_key(key: Seq<u8>, round: nat) -> Seq<u8> {
    key_word(key, 4 * round) + key_word(key, 4 * round + 1) + key_word(key, 4 * round + 2)
        + key_word(key, 4 * round + 3)
}

/// FIPS 197 §5.1.1 SubBytes. State s[r][c] = s[r + 4c] (§3.4).
pub open spec fn sub_bytes(s: Seq<u8>) -> Seq<u8> {
    Seq::new(16, |i: int| sbox(s[i]))
}

/// FIPS 197 §5.1.2 ShiftRows: s'[r][c] = s[r][(c + r) mod 4].
pub open spec fn shift_rows(s: Seq<u8>) -> Seq<u8> {
    Seq::new(16, |i: int| s[i % 4 + 4 * (((i / 4) + (i % 4)) % 4)])
}

/// FIPS 197 §5.1.3 MixColumns: each column times the matrix 02 03 01 01 (rows rotated right).
pub open spec fn mix_columns(s: Seq<u8>) -> Seq<u8> {
    Seq::new(
        16,
        |i: int|
            {
                let r = i % 4;
                let c = i / 4;
                gmul(2, s[4 * c + r]) ^ gmul(3, s[4 * c + (r + 1) % 4]) ^ s[4 * c + (r + 2) % 4]
                    ^ s[4 * c + (r + 3) % 4]
            },
    )
}

/// FIPS 197 §5.1.4 AddRoundKey.
pub open spec fn add_round_key(s: Seq<u8>, key: Seq<u8>, round: nat) -> Seq<u8> {
    xor_bytes(s, round_key(key, round))
}

/// State after the initial AddRoundKey and `n` full rounds (FIPS 197 §5.1, Algorithm 1).
pub open spec fn aes128_rounds(key: Seq<u8>, block: Seq<u8>, n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        add_round_key(block, key, 0)
    } else {
        add_round_key(
            mix_columns(shift_rows(sub_bytes(aes128_rounds(key, block, (n - 1) as nat)))),
            key,
            n,
        )
    }
}

/// FIPS 197 §5.1, Algorithm 1 (Nr = 10): the final round omits MixColumns.
pub open spec fn spec_aes128_encrypt(key: Seq<u8>, block: Seq<u8>) -> Seq<u8> {
    add_round_key(shift_rows(sub_bytes(aes128_rounds(key, block, 9))), key, 10)
}

// FIPS 197 §4.2 eq. (4.5): xtime as a masked xor, no branch on b.
proof fn bv_xtime(b: u8) by (bit_vector)
    ensures
        (b >> 7) * 0x1b <= 0x1b,
        ((b << 1) ^ (((b >> 7) * 0x1b) as u8)) == (if b & 0x80 != 0 {
            ((b & 0x7f) << 1) ^ 0x1b
        } else {
            b << 1
        }),
{
}

// Work units (AEAD-COST ruling AEAD-R2: one per loop iteration). Private, so no exported symbol is added to crypto's
// digest-pinned object code; the public fns state their bounds as literals.
pub(crate) open spec fn c_gmul() -> nat {
    8
}

// 13 multiplies (sbox_ct's addition chain) and its loop's 6 iterations.
pub(crate) open spec fn c_sbox() -> nat {
    110
}

// 16 S-boxes and their iterations.
pub(crate) open spec fn c_sub_bytes() -> nat {
    1776
}

// 16 iterations.
pub(crate) open spec fn c_mix_columns() -> nat {
    16
}

// One round of encrypt_rk's loop: its iteration, SubBytes, ShiftRows (16), MixColumns, AddRoundKey (16).
pub(crate) open spec fn c_round() -> nat {
    1825
}

// encrypt_rk: the initial AddRoundKey (16), 9 rounds, the last without MixColumns.
pub(crate) open spec fn c_encrypt() -> nat {
    18250
}

// expand_key: the 16 key bytes, then 40 words, every fourth with 4 S-boxes and their iterations.
pub(crate) open spec fn c_expand() -> nat {
    16696
}

// FIPS 197 §4.2 eq. (4.5): constant-time-style xtime.
#[ct::secret(b)]
fn xtime_ct(b: u8) -> (r: u8)
    ensures
        r == xtime(b),
{
    proof {
        bv_xtime(b);
    }
    (b << 1) ^ ((b >> 7) * 0x1b)
}

// FIPS 197 §4.2: select a when bit 0 of b is set, as a mask.
proof fn bv_sel8(a: u8, b: u8) by (bit_vector)
    ensures
        (b & 1) * 0xff <= 0xff,
        (a & (((b & 1) * 0xff) as u8)) == (if b & 1 == 1 {
            a
        } else {
            0u8
        }),
{
}

// FIPS 197 §4.2: xor associativity and identity on bytes; 0u8 ^ p == p gives gmul_ct's
// invariant on loop entry (acc = 0).
proof fn bv_xor8(p: u8, q: u8, s: u8) by (bit_vector)
    ensures
        ((p ^ q) ^ s) == (p ^ (q ^ s)),
        (p ^ 0u8) == p,
        (0u8 ^ p) == p,
{
}

// FIPS 197 §4.2: constant-time-style GF(2^8) multiplication, 8 masked shift-and-xtime steps.
// Not inlined: MixColumns' loop then holds no other loop, across which CT-ASM's inference loses its column index.
#[inline(never)]
#[ct::secret(a, b)]
fn gmul_ct(a: u8, b: u8) -> (r: (u8, Ghost<nat>))
    ensures
        r.0 == gmul(a, b),
        r.1@ == c_gmul(),
{
    let ghost mut work: nat = 0;
    let mut acc: u8 = 0;
    let mut aa = a;
    let mut bb = b;
    let mut i: usize = 0;
    proof {
        bv_xor8(gmul(a, b), 0, 0);
    }
    while i < 8
        invariant
            i <= 8,
            work == i,
            (acc ^ gmul_n(aa, bb, (8 - i) as nat)) == gmul(a, b),
        decreases 8 - i,
    {
        proof {
            bv_sel8(aa, bb);
            bv_xor8(
                acc,
                if bb & 1 == 1 {
                    aa
                } else {
                    0u8
                },
                gmul_n(xtime(aa), bb >> 1, (8 - i - 1) as nat),
            );
        }
        acc = acc ^ (aa & ((bb & 1) * 0xff));
        aa = xtime_ct(aa);
        bb = bb >> 1;
        i += 1;
        proof {
            work = work + 1;
        }
    }
    proof {
        bv_xor8(acc, 0, 0);
    }
    (acc, Ghost(work))
}

spec fn sq(x: u8) -> u8 {
    gmul(x, x)
}

// FIPS 197 §5.1.1: x^254 by an addition chain of 13 multiplies.
spec fn ginv_chain(x: u8) -> u8 {
    let x2 = sq(x);
    let x3 = gmul(x2, x);
    let x6 = sq(x3);
    let x7 = gmul(x6, x);
    let x14 = sq(x7);
    let x15 = gmul(x14, x);
    let x30 = sq(x15);
    let x31 = gmul(x30, x);
    let x62 = sq(x31);
    let x63 = gmul(x62, x);
    let x126 = sq(x63);
    let x127 = gmul(x126, x);
    sq(x127)
}

// ginv_chain's x^(2^(n + 1) - 1), n square-and-multiply steps from x.
spec fn chain_n(x: u8, n: nat) -> u8
    decreases n,
{
    if n == 0 {
        x
    } else {
        gmul(sq(chain_n(x, (n - 1) as nat)), x)
    }
}

proof fn lemma_chain_n(x: u8)
    ensures
        ginv_chain(x) == sq(chain_n(x, 6)),
{
    hide(gmul);
    reveal_with_fuel(chain_n, 7);
}

// FIPS 197 §4.2: the products by 2 and 3 of MixColumns, for x in lo..hi.
spec fn mul23_ok(lo: nat, hi: nat) -> bool
    decreases hi - lo,
{
    if lo >= hi {
        true
    } else {
        gmul(2, lo as u8) == xtime(lo as u8) && gmul(3, lo as u8) == xtime(lo as u8) ^ (lo as u8) && mul23_ok(lo + 1, hi)
    }
}

proof fn lemma_mul23_elem(lo: nat, hi: nat, x: nat)
    requires
        mul23_ok(lo, hi),
        lo <= x < hi <= 256,
    ensures
        gmul(2, x as u8) == xtime(x as u8),
        gmul(3, x as u8) == xtime(x as u8) ^ (x as u8),
    decreases x - lo,
{
    if x > lo {
        lemma_mul23_elem(lo + 1, hi, x);
    }
}

proof fn lemma_mul23(x: u8)
    ensures
        gmul(2, x) == xtime(x),
        gmul(3, x) == xtime(x) ^ x,
{
    hide(gmul);
    hide(xtime);
    assert(mul23_ok(0, 64)) by (compute_only);
    assert(mul23_ok(64, 128)) by (compute_only);
    assert(mul23_ok(128, 192)) by (compute_only);
    assert(mul23_ok(192, 256)) by (compute_only);
    lemma_mul23_elem(64 * (x / 64) as nat, 64 * (x / 64) as nat + 64, x as nat);
}

// FIPS 197 §5.1.1: the affine map, written as byte rotations.
spec fn affine(x: u8) -> u8 {
    x ^ ((x << 1) | (x >> 7)) ^ ((x << 2) | (x >> 6)) ^ ((x << 3) | (x >> 5)) ^ ((x << 4) | (x >> 4))
        ^ 0x63
}

spec fn sbox_chunk_ok(lo: nat, hi: nat) -> bool
    decreases hi - lo,
{
    if lo >= hi {
        true
    } else {
        affine(ginv_chain(lo as u8)) == sbox(lo as u8) && sbox_chunk_ok(lo + 1, hi)
    }
}

proof fn lemma_sbox_chunk_0()
    ensures
        sbox_chunk_ok(0, 16),
{
    assert(sbox_chunk_ok(0, 16)) by (compute_only);
}

proof fn lemma_sbox_chunk_1()
    ensures
        sbox_chunk_ok(16, 32),
{
    assert(sbox_chunk_ok(16, 32)) by (compute_only);
}

proof fn lemma_sbox_chunk_2()
    ensures
        sbox_chunk_ok(32, 48),
{
    assert(sbox_chunk_ok(32, 48)) by (compute_only);
}

proof fn lemma_sbox_chunk_3()
    ensures
        sbox_chunk_ok(48, 64),
{
    assert(sbox_chunk_ok(48, 64)) by (compute_only);
}

proof fn lemma_sbox_chunk_4()
    ensures
        sbox_chunk_ok(64, 80),
{
    assert(sbox_chunk_ok(64, 80)) by (compute_only);
}

proof fn lemma_sbox_chunk_5()
    ensures
        sbox_chunk_ok(80, 96),
{
    assert(sbox_chunk_ok(80, 96)) by (compute_only);
}

proof fn lemma_sbox_chunk_6()
    ensures
        sbox_chunk_ok(96, 112),
{
    assert(sbox_chunk_ok(96, 112)) by (compute_only);
}

proof fn lemma_sbox_chunk_7()
    ensures
        sbox_chunk_ok(112, 128),
{
    assert(sbox_chunk_ok(112, 128)) by (compute_only);
}

proof fn lemma_sbox_chunk_8()
    ensures
        sbox_chunk_ok(128, 144),
{
    assert(sbox_chunk_ok(128, 144)) by (compute_only);
}

proof fn lemma_sbox_chunk_9()
    ensures
        sbox_chunk_ok(144, 160),
{
    assert(sbox_chunk_ok(144, 160)) by (compute_only);
}

proof fn lemma_sbox_chunk_10()
    ensures
        sbox_chunk_ok(160, 176),
{
    assert(sbox_chunk_ok(160, 176)) by (compute_only);
}

proof fn lemma_sbox_chunk_11()
    ensures
        sbox_chunk_ok(176, 192),
{
    assert(sbox_chunk_ok(176, 192)) by (compute_only);
}

proof fn lemma_sbox_chunk_12()
    ensures
        sbox_chunk_ok(192, 208),
{
    assert(sbox_chunk_ok(192, 208)) by (compute_only);
}

proof fn lemma_sbox_chunk_13()
    ensures
        sbox_chunk_ok(208, 224),
{
    assert(sbox_chunk_ok(208, 224)) by (compute_only);
}

proof fn lemma_sbox_chunk_14()
    ensures
        sbox_chunk_ok(224, 240),
{
    assert(sbox_chunk_ok(224, 240)) by (compute_only);
}

proof fn lemma_sbox_chunk_15()
    ensures
        sbox_chunk_ok(240, 256),
{
    assert(sbox_chunk_ok(240, 256)) by (compute_only);
}

proof fn lemma_sbox_chunk_elem(lo: nat, hi: nat, x: nat)
    requires
        sbox_chunk_ok(lo, hi),
        lo <= x < hi,
        x < 256,
    ensures
        affine(ginv_chain(x as u8)) == sbox(x as u8),
    decreases x - lo,
{
    if x > lo {
        lemma_sbox_chunk_elem(lo + 1, hi, x);
    }
}

// FIPS 197 §5.1.1: the chain-and-affine S-box equals the spec S-box on all 256 inputs.
proof fn lemma_sbox_chain(x: u8)
    ensures
        affine(ginv_chain(x)) == sbox(x),
{
    hide(sbox);
    hide(ginv_chain);
    hide(affine);
    hide(sbox_chunk_ok);
    lemma_sbox_chunk_0();
    lemma_sbox_chunk_1();
    lemma_sbox_chunk_2();
    lemma_sbox_chunk_3();
    lemma_sbox_chunk_4();
    lemma_sbox_chunk_5();
    lemma_sbox_chunk_6();
    lemma_sbox_chunk_7();
    lemma_sbox_chunk_8();
    lemma_sbox_chunk_9();
    lemma_sbox_chunk_10();
    lemma_sbox_chunk_11();
    lemma_sbox_chunk_12();
    lemma_sbox_chunk_13();
    lemma_sbox_chunk_14();
    lemma_sbox_chunk_15();
    lemma_sbox_chunk_elem(16 * (x / 16) as nat, 16 * (x / 16) as nat + 16, x as nat);
}

// FIPS 197 §5.1.1: constant-time-style S-box, no table and no branch on x.
// S-box = 13 constant-time-style GF(2^8) multiplies (8 masked steps each) + affine, about 9.2 µs per AES block
// (release, Task 5 gcm_64kib). A Boyar-Peralta bitsliced circuit or AES-NI would be faster and needs its own equivalence proof.
#[inline(never)]
#[ct::secret(x)]
pub(crate) fn sbox_ct(x: u8) -> (r: (u8, Ghost<nat>))
    ensures
        r.0 == sbox(x),
        r.1@ == c_sbox(),
{
    // the chain's six square-and-multiply steps in a loop, not in a row: CT-ASM walks a callee once a call site
    let ghost mut work: nat = 0;
    let mut z = x;
    let mut i: usize = 0;
    while i < 6
        invariant
            i <= 6,
            z == chain_n(x, i as nat),
            work == 17 * i,
        decreases 6 - i,
    {
        let (q, Ghost(w0)) = gmul_ct(z, z);
        let (m, Ghost(w1)) = gmul_ct(q, x);
        z = m;
        i += 1;
        proof {
            work = work + 1 + w0 + w1;
        }
    }
    let (y, Ghost(w2)) = gmul_ct(z, z);
    proof {
        lemma_chain_n(x);
        lemma_sbox_chain(x);
    }
    (
        y ^ ((y << 1) | (y >> 7)) ^ ((y << 2) | (y >> 6)) ^ ((y << 3) | (y >> 5)) ^ ((y << 4) | (y >> 4)) ^ 0x63,
        Ghost(work + w2),
    )
}

// FIPS 197 §5.1.1 SubBytes.
#[ct::secret(s)]
fn sub_bytes_exec(s: &[u8; 16]) -> (r: ([u8; 16], Ghost<nat>))
    ensures
        r.0@ == sub_bytes(s@),
        r.1@ == c_sub_bytes(),
{
    hide(sbox);
    let ghost mut work: nat = 0;
    let mut r = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            work == 111 * i,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == sbox(s@[j]),
        decreases 16 - i,
    {
        let (v, Ghost(w)) = sbox_ct(s[i]);
        r[i] = v;
        i += 1;
        proof {
            work = work + 1 + w;
        }
    }
    assert(r@ =~= sub_bytes(s@));
    (r, Ghost(work))
}

// FIPS 197 §5.1.2 ShiftRows; the index depends only on the public position i.
#[ct::secret(s)]
fn shift_rows_exec(s: &[u8; 16]) -> (r: ([u8; 16], Ghost<nat>))
    ensures
        r.0@ == shift_rows(s@),
        r.1@ == 16,
{
    let ghost mut work: nat = 0;
    let mut r = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            work == i,
            forall|j: int| 0 <= j < i ==> r@[j] == s@[j % 4 + 4 * (((j / 4) + (j % 4)) % 4)],
        decreases 16 - i,
    {
        r[i] = s[i % 4 + 4 * ((i / 4 + i % 4) % 4)];
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(r@ =~= shift_rows(s@));
    (r, Ghost(work))
}

// FIPS 197 §5.1.3 MixColumns.
#[ct::secret(s)]
fn mix_columns_exec(s: &[u8; 16]) -> (r: ([u8; 16], Ghost<nat>))
    ensures
        r.0@ == mix_columns(s@),
        r.1@ == c_mix_columns(),
{
    hide(gmul);
    let ghost mut work: nat = 0;
    let mut out = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            work == i,
            forall|j: int|
                0 <= j < i ==> out@[j] == gmul(2, s@[4 * (j / 4) + j % 4]) ^ gmul(
                    3,
                    s@[4 * (j / 4) + (j % 4 + 1) % 4],
                ) ^ s@[4 * (j / 4) + (j % 4 + 2) % 4] ^ s@[4 * (j / 4) + (j % 4 + 3) % 4],
        decreases 16 - i,
    {
        let r = i % 4;
        let c = i / 4;
        let a = s[4 * c + r];
        let b = s[4 * c + (r + 1) % 4];
        proof {
            lemma_mul23(a);
            lemma_mul23(b);
        }
        out[i] = xtime_ct(a) ^ (xtime_ct(b) ^ b) ^ s[4 * c + (r + 2) % 4] ^ s[4 * c + (r + 3) % 4];
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(out@ =~= mix_columns(s@));
    (out, Ghost(work))
}

// FIPS 197 §5.2: rk holds the 44 expanded-key words w[0..44] of key, 4 bytes each.
pub(crate) closed spec fn rk_ok(rk: Seq<u8>, key: Seq<u8>) -> bool {
    rk.len() == 176 && forall|j: nat|
        j < 44 ==> rk.subrange(4 * j as int, 4 * j + 4 as int) == #[trigger] key_word(key, j)
}

// FIPS 197 §5.1.4: round key `r` is bytes 16r..16r+16 of the expanded key.
proof fn lemma_round_key(rk: Seq<u8>, key: Seq<u8>, r: nat)
    requires
        rk_ok(rk, key),
        r <= 10,
    ensures
        rk.subrange(16 * r as int, 16 * r + 16 as int) =~= round_key(key, r),
{
    hide(key_word);
    let w0 = key_word(key, 4 * r);
    let w1 = key_word(key, 4 * r + 1);
    let w2 = key_word(key, 4 * r + 2);
    let w3 = key_word(key, 4 * r + 3);
    assert(rk.subrange(16 * r as int, 16 * r + 16 as int) =~= w0 + w1 + w2 + w3);
}

// FIPS 197 §5.1.4 AddRoundKey with round key `round` read from the expanded key.
// Out of line: inlined, LLVM steps a pointer into rk by 16 beside the round counter, and CT-ASM keeps no relation between
// the two, so the pointer has no upper bound.
#[inline(never)]
#[ct::secret(s, rk)] #[ct::public(round)]
fn add_round_key_exec(s: &[u8; 16], rk: &[u8; 176], round: usize, Ghost(key): Ghost<Seq<u8>>) -> (r:
    ([u8; 16], Ghost<nat>))
    requires
        rk_ok(rk@, key),
        round <= 10,
    ensures
        r.0@ == add_round_key(s@, key, round as nat),
        r.1@ == 16,
{
    hide(key_word);
    let ghost mut work: nat = 0;
    let mut out = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            work == i,
            round <= 10,
            forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == s@[j] ^ rk@[16 * round + j],
        decreases 16 - i,
    {
        out[i] = s[i] ^ rk[16 * round + i];
        i += 1;
        proof {
            work = work + 1;
        }
    }
    proof {
        lemma_round_key(rk@, key, round as nat);
    }
    assert(out@ =~= add_round_key(s@, key, round as nat));
    (out, Ghost(work))
}

// expand_key's step: writing word i in place keeps words 0..i and adds word i.
proof fn lemma_key_words_extend(old: Seq<u8>, rk: Seq<u8>, key: Seq<u8>, i: nat, x0: u8, x1: u8, x2: u8, x3: u8)
    requires
        4 <= i < 44,
        old.len() == 176,
        forall|j: nat| j < i ==> old.subrange(4 * j as int, 4 * j + 4 as int) == #[trigger] key_word(key, j),
        ({ let k = 4 * i as int; rk == old.update(k, x0).update(k + 1, x1).update(k + 2, x2).update(k + 3, x3) }),
        seq![x0, x1, x2, x3] == key_word(key, i),
    ensures
        forall|j: nat| j < i + 1 ==> rk.subrange(4 * j as int, 4 * j + 4 as int) == #[trigger] key_word(key, j),
{
    hide(key_word);
    assert forall|j: nat| j < i + 1 implies rk.subrange(4 * j as int, 4 * j + 4 as int) == #[trigger] key_word(key, j) by {
        if j < i {
            assert(rk.subrange(4 * j as int, 4 * j + 4 as int) =~= old.subrange(4 * j as int, 4 * j + 4 as int));
        } else {
            assert(rk.subrange(4 * j as int, 4 * j + 4 as int) =~= seq![x0, x1, x2, x3]);
        }
    }
}

// FIPS 197 §5.2 SubWord.
#[ct::secret(w)]
fn sub_word_exec(w: &[u8; 4]) -> (r: ([u8; 4], Ghost<nat>))
    ensures
        r.0@ == sub_word(w@),
        r.1@ == 444,
{
    hide(sbox);
    let ghost mut work: nat = 0;
    let mut r = [0u8; 4];
    let mut i: usize = 0;
    while i < 4
        invariant
            i <= 4,
            work == 111 * i,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == sbox(w@[j]),
        decreases 4 - i,
    {
        let (v, Ghost(wk)) = sbox_ct(w[i]);
        r[i] = v;
        i += 1;
        proof {
            work = work + 1 + wk;
        }
    }
    assert(r@ =~= sub_word(w@));
    (r, Ghost(work))
}

// FIPS 197 §5.2, Algorithm 2 (Nk = 4): the 44-word key schedule, one word per step.
#[verifier::spinoff_prover]
#[ct::secret(key, rk)]
pub(crate) fn expand_key(key: &[u8], rk: &mut [u8; 176]) -> (r: Ghost<nat>)
    requires
        key@.len() == 16,
    ensures
        rk_ok(final(rk)@, key@),
        r@ <= c_expand(),
{
    hide(sbox);
    let ghost mut work: nat = 0;
    let mut i: usize = 0;
    while i < 16
        invariant
            key.len() == 16,
            i <= 16,
            work == i,
            forall|j: int| 0 <= j < i ==> rk@[j] == key@[j],
        decreases 16 - i,
    {
        rk[i] = key[i];
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert forall|j: nat| j < 4 implies rk@.subrange(4 * j as int, 4 * j + 4 as int)
        == #[trigger] key_word(key@, j) by {
        assert(rk@.subrange(4 * j as int, 4 * j + 4 as int) =~= key@.subrange(
            4 * j as int,
            4 * j + 4 as int,
        ));
    }
    let mut i: usize = 4;
    let mut rc: u8 = 1;
    while i < 44
        invariant
            4 <= i <= 44,
            forall|j: nat|
                j < i ==> rk@.subrange(4 * j as int, 4 * j + 4 as int) == #[trigger] key_word(
                    key@,
                    j,
                ),
            rc == rcon((i / 4) as nat),
            work == 16 + (i - 4) + 444 * ((i - 1) / 4),
        decreases 44 - i,
    {
        let ghost old = rk@;
        let ghost prev = key_word(key@, (i - 1) as nat);
        let ghost back = key_word(key@, (i - 4) as nat);
        let p = 4 * (i - 1);
        let w0 = rk[p];
        let w1 = rk[p + 1];
        let w2 = rk[p + 2];
        let w3 = rk[p + 3];
        proof {
            assert(prev[0] == w0 && prev[1] == w1 && prev[2] == w2 && prev[3] == w3);
        }
        // FIPS 197 §5.2: temp = SubWord(RotWord(temp)) xor Rcon[i/Nk] when i mod Nk = 0.
        let mut t = [w0, w1, w2, w3];
        if i % 4 == 0 {
            let (u, Ghost(v)) = sub_word_exec(&[w1, w2, w3, w0]);
            t = [u[0] ^ rc, u[1] ^ 0, u[2] ^ 0, u[3] ^ 0];
            proof {
                work = work + v;
            }
        }
        let (t0, t1, t2, t3) = (t[0], t[1], t[2], t[3]);
        let ghost temp = if i % 4 == 0 {
            xor_bytes(sub_word(rot_word(prev)), seq![rcon((i / 4) as nat), 0u8, 0u8, 0u8])
        } else {
            prev
        };
        proof {
            assert(temp[0] == t0 && temp[1] == t1 && temp[2] == t2 && temp[3] == t3);
        }
        let q = 4 * (i - 4);
        let b0 = rk[q];
        let b1 = rk[q + 1];
        let b2 = rk[q + 2];
        let b3 = rk[q + 3];
        proof {
            assert(back[0] == b0 && back[1] == b1 && back[2] == b2 && back[3] == b3);
        }
        rk[4 * i] = b0 ^ t0;
        rk[4 * i + 1] = b1 ^ t1;
        rk[4 * i + 2] = b2 ^ t2;
        rk[4 * i + 3] = b3 ^ t3;
        proof {
            assert(key_word(key@, i as nat) == xor_bytes(back, temp));
            assert(seq![b0 ^ t0, b1 ^ t1, b2 ^ t2, b3 ^ t3] =~= key_word(key@, i as nat));
            lemma_key_words_extend(old, rk@, key@, i as nat, b0 ^ t0, b1 ^ t1, b2 ^ t2, b3 ^ t3);
        }
        // FIPS 197 §5.2: Rcon[j + 1] = xtime(Rcon[j]) for j >= 1.
        if (i + 1) % 4 == 0 {
            proof {
                assert((i + 1) / 4 == i / 4 + 1);
            }
            rc = xtime_ct(rc);
        }
        i += 1;
        proof {
            work = work + 1;
        }
    }
    Ghost(work)
}

// FIPS 197 §5.1, Algorithm 1 (Nr = 10) on an expanded key.
#[verifier::spinoff_prover]
#[ct::secret(rk, block)]
pub(crate) fn encrypt_rk(rk: &[u8; 176], Ghost(key): Ghost<Seq<u8>>, block: &[u8; 16]) -> (r: ([u8; 16], Ghost<nat>))
    requires
        rk_ok(rk@, key),
    ensures
        r.0@ == spec_aes128_encrypt(key, block@),
        r.1@ == c_encrypt(),
{
    hide(key_word);
    hide(sbox);
    hide(round_key);
    hide(sub_bytes);
    hide(shift_rows);
    hide(mix_columns);
    // FIPS 197 §5.1.4: the initial AddRoundKey, round key 0.
    let ghost mut work: nat = 0;
    let mut st = [0u8; 16];
    let mut k: usize = 0;
    while k < 16
        invariant
            block.len() == 16,
            k <= 16,
            work == k,
            forall|j: int| 0 <= j < k ==> #[trigger] st@[j] == block@[j] ^ rk@[j],
        decreases 16 - k,
    {
        st[k] = block[k] ^ rk[k];
        k += 1;
        proof {
            work = work + 1;
        }
    }
    proof {
        lemma_round_key(rk@, key, 0);
        assert(st@ =~= add_round_key(block@, key, 0));
    }
    // the ten rounds in one loop, the last without MixColumns (§5.1): one call site of each step for CT-ASM
    let mut r: usize = 1;
    while r <= 10
        invariant
            1 <= r <= 11,
            rk_ok(rk@, key),
            r <= 10 ==> st@ == aes128_rounds(key, block@, (r - 1) as nat),
            r == 11 ==> st@ == spec_aes128_encrypt(key, block@),
            work == 16 + 1825 * (r - 1) - (if r > 10 { 16int } else { 0 }),
        decreases 11 - r,
    {
        let (a, Ghost(w1)) = sub_bytes_exec(&st);
        let (mut b, Ghost(w2)) = shift_rows_exec(&a);
        if r < 10 {
            let (c, Ghost(w3)) = mix_columns_exec(&b);
            b = c;
            proof {
                work = work + w3;
            }
        }
        let (d, Ghost(w4)) = add_round_key_exec(&b, rk, r, Ghost(key));
        st = d;
        r += 1;
        proof {
            work = work + 1 + w1 + w2 + w4;
        }
    }
    (st, Ghost(work))
}

/// FIPS 197 §5.1 (Nr = 10), §5.2 (Nk = 4); verified against spec_aes128_encrypt, with its work.
// The key schedule is recomputed per call (40 S-boxes, about 22% of one block); there is no public expanded-key type.
#[ct::secret(key, block)]
pub fn aes128_encrypt_block_work(key: &[u8], block: &[u8; 16]) -> (r: ([u8; 16], Ghost<nat>))
    requires
        key@.len() == 16,
    ensures
        r.0@ == spec_aes128_encrypt(key@, block@),
        // the key schedule (c_expand) and one block (c_encrypt), in loop iterations (AEAD-R2)
        r.1@ <= 34946,
{
    let mut rk = [0u8; 176];
    let Ghost(w1) = expand_key(key, &mut rk);
    let (r, Ghost(w2)) = encrypt_rk(&rk, Ghost(key@), block);
    // the key schedule holds the key (tr-43)
    wipe176(&mut rk);
    assert(rk@ == zeroed(176));
    (r, Ghost(w1 + w2))
}

/// FIPS 197 §5.1 (Nr = 10), §5.2 (Nk = 4); verified against spec_aes128_encrypt.
#[ct::secret(key, block)]
#[inline(never)]
pub fn aes128_encrypt_block(key: &[u8], block: &[u8]) -> (r: [u8; 16])
    requires
        key@.len() == 16,
        block@.len() == 16,
    ensures
        r@ == spec_aes128_encrypt(key@, block@),
{
    let mut b = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            b@.len() == 16,
            block@.len() == 16,
            forall|j: int| 0 <= j < i ==> b@[j] == block@[j],
        decreases 16 - i,
    {
        b[i] = block[i];
        i += 1;
    }
    assert(b@ =~= block@);
    aes128_encrypt_block_work(key, &b).0
}

} // verus!
