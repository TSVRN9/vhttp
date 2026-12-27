//! AES-128 block cipher (FIPS 197): spec and verified exec code written in constant-time style (timing unverified; see TRUSTED.md).
#[allow(unused_imports)]
use crate::aes_sbox::sbox16;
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
// One pass over sixteen bytes (`sbox16`), which has no loop: a unit a byte.
pub(crate) open spec fn c_sub_bytes() -> nat {
    16
}

// 16 iterations.
pub(crate) open spec fn c_mix_columns() -> nat {
    16
}

// One round of encrypt_rk's loop: its iteration, SubBytes, ShiftRows (16), MixColumns, AddRoundKey (16).
pub(crate) open spec fn c_round() -> nat {
    65
}

// encrypt_rk: the initial AddRoundKey (16), 9 rounds, the final round without MixColumns.
pub(crate) open spec fn c_encrypt() -> nat {
    649
}

// expand_key: the 16 key bytes, then 40 words, each with at most one pass of S-boxes.
pub(crate) open spec fn c_expand() -> nat {
    216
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

spec fn mix_chunk_ok(lo: nat, hi: nat) -> bool
    decreases hi - lo,
{
    lo >= hi || gmul(2, lo as u8) == xtime(lo as u8) && gmul(3, lo as u8) == xtime(lo as u8) ^ lo as u8 && mix_chunk_ok(lo + 1, hi)
}

proof fn lemma_mix_elem(lo: nat, hi: nat, x: nat)
    requires
        mix_chunk_ok(lo, hi),
        lo <= x < hi,
        x < 256,
    ensures
        gmul(2, x as u8) == xtime(x as u8),
        gmul(3, x as u8) == xtime(x as u8) ^ x as u8,
    decreases x - lo,
{
    hide(gmul);
    if x > lo {
        lemma_mix_elem(lo + 1, hi, x);
    }
}

/// FIPS 197 §4.2: the products by 02 and 03 that MixColumns takes, from one xtime (checked on each of the 256 bytes).
proof fn lemma_mix_coeffs(x: u8)
    ensures
        gmul(2, x) == xtime(x),
        gmul(3, x) == xtime(x) ^ x,
{
    hide(gmul);
    assert(mix_chunk_ok(0, 128)) by (compute_only);
    assert(mix_chunk_ok(128, 256)) by (compute_only);
    lemma_mix_elem(if x < 128 { 0 } else { 128 }, if x < 128 { 128 } else { 256 }, x as nat);
}

// FIPS 197 §5.1.1 SubBytes.
#[ct::secret(s)]
fn sub_bytes_exec(s: &[u8; 16]) -> (r: ([u8; 16], Ghost<nat>))
    ensures
        r.0@ == sub_bytes(s@),
        r.1@ == c_sub_bytes(),
{
    hide(sbox);
    let r = sbox16(s);
    assert(r@ =~= sub_bytes(s@));
    (r, Ghost(c_sub_bytes()))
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
        let g = s[4 * c + (r + 1) % 4];
        proof {
            lemma_mix_coeffs(s@[4 * c + r]);
            lemma_mix_coeffs(g);
        }
        out[i] = xtime_ct(s[4 * c + r]) ^ (xtime_ct(g) ^ g) ^ s[4 * c + (r + 2) % 4] ^ s[4 * c + (r + 3) % 4];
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

// FIPS 197 §5.2: the first Nk words are the key.
proof fn lemma_key_words_first(rk: Seq<u8>, key: Seq<u8>)
    requires
        key.len() == 16,
        rk.len() == 176,
        forall|j: int| 0 <= j < 16 ==> rk[j] == key[j],
    ensures
        forall|j: nat| j < 4 ==> rk.subrange(4 * j as int, 4 * j + 4 as int) == #[trigger] key_word(key, j),
{
    assert forall|j: nat| j < 4 implies rk.subrange(4 * j as int, 4 * j + 4 as int) == #[trigger] key_word(key, j) by {
        assert(rk.subrange(4 * j as int, 4 * j + 4 as int) =~= key.subrange(4 * j as int, 4 * j + 4 as int));
    }
}

// FIPS 197 §5.2: w[i] = w[i - 4] xor temp, byte by byte (split from expand_key for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_key_word_step(key: Seq<u8>, i: nat, prev: Seq<u8>, back: Seq<u8>, temp: Seq<u8>, w: Seq<u8>)
    requires
        4 <= i,
        prev == key_word(key, (i - 1) as nat),
        back == key_word(key, (i - 4) as nat),
        temp == (if i % 4 == 0 { xor_bytes(sub_word(rot_word(prev)), seq![rcon(i / 4), 0u8, 0u8, 0u8]) } else { prev }),
        back.len() == 4,
        w.len() == 4,
        forall|j: int| 0 <= j < 4 ==> #[trigger] w[j] == back[j] ^ temp[j],
    ensures
        w == key_word(key, i),
{
    hide(sbox);
    assert(key_word(key, i) == xor_bytes(back, temp));
    assert(w =~= xor_bytes(back, temp));
}

// FIPS 197 §5.2, Algorithm 2 (Nk = 4): the 44-word key schedule, one word per step.
#[verifier::spinoff_prover]
#[ct::secret(key)]
pub(crate) fn expand_key(key: &[u8]) -> (r: ([u8; 176], Ghost<nat>))
    requires
        key@.len() == 16,
    ensures
        rk_ok(r.0@, key@),
        r.1@ <= c_expand(),
{
    hide(sbox);
    hide(key_word);
    let ghost mut work: nat = 0;
    let mut rk = [0u8; 176];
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
    proof {
        lemma_key_words_first(rk@, key@);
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
            work <= 16 + 5 * (i - 4) + (if i % 4 == 0 { 0int } else { 16 - 4 * (i % 4) }),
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
        let (t0, t1, t2, t3) = if i % 4 == 0 {
            let v = sbox16(&[w1, w2, w3, w0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
            let (a1, a2, a3, a0) = (v[0] ^ rc, v[1] ^ 0, v[2] ^ 0, v[3] ^ 0);
            proof {
                work = work + c_sub_bytes();
            }
            (a1, a2, a3, a0)
        } else {
            (w0, w1, w2, w3)
        };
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
            lemma_key_word_step(key@, i as nat, prev, back, temp, seq![b0 ^ t0, b1 ^ t1, b2 ^ t2, b3 ^ t3]);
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
    (rk, Ghost(work))
}

// FIPS 197 §5.1, Algorithm 1 (Nr = 10) on an expanded key.
#[verifier::spinoff_prover]
#[ct::secret(rk, block)]
pub(crate) fn encrypt_rk(rk: &[u8; 176], Ghost(key): Ghost<Seq<u8>>, block: &[u8]) -> (r: ([u8; 16], Ghost<nat>))
    requires
        rk_ok(rk@, key),
        block@.len() == 16,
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
    let mut r: usize = 1;
    while r < 10
        invariant
            1 <= r <= 10,
            rk_ok(rk@, key),
            st@ == aes128_rounds(key, block@, (r - 1) as nat),
            work == 16 + 65 * (r - 1),
        decreases 10 - r,
    {
        let (a, Ghost(w1)) = sub_bytes_exec(&st);
        let (b, Ghost(w2)) = shift_rows_exec(&a);
        let (c, Ghost(w3)) = mix_columns_exec(&b);
        let (d, Ghost(w4)) = add_round_key_exec(&c, rk, r, Ghost(key));
        st = d;
        r += 1;
        proof {
            work = work + 1 + w1 + w2 + w3 + w4;
        }
    }
    // FIPS 197 §5.1: the final round omits MixColumns.
    let (a, Ghost(w1)) = sub_bytes_exec(&st);
    let (b, Ghost(w2)) = shift_rows_exec(&a);
    let (d, Ghost(w3)) = add_round_key_exec(&b, rk, 10, Ghost(key));
    (d, Ghost(work + w1 + w2 + w3))
}

/// FIPS 197 §5.1 (Nr = 10), §5.2 (Nk = 4); verified against spec_aes128_encrypt, with its work.
// The key schedule is recomputed per call (ten passes of the S-box circuit, about a quarter of the work); there is no public expanded-key type.
#[ct::secret(key, block)]
pub fn aes128_encrypt_block_work(key: &[u8], block: &[u8]) -> (r: ([u8; 16], Ghost<nat>))
    requires
        key@.len() == 16,
        block@.len() == 16,
    ensures
        r.0@ == spec_aes128_encrypt(key@, block@),
        // the key schedule (c_expand) and one block (c_encrypt), in loop iterations (AEAD-R2)
        r.1@ <= 865,
{
    let (mut rk, Ghost(w1)) = expand_key(key);
    let (r, Ghost(w2)) = encrypt_rk(&rk, Ghost(key@), block);
    // the key schedule holds the key (tr-43)
    wipe176(&mut rk);
    assert(rk@ == zeroed(176));
    (r, Ghost(w1 + w2))
}

/// FIPS 197 §5.1 (Nr = 10), §5.2 (Nk = 4); verified against spec_aes128_encrypt.
#[ct::secret(key, block)]
pub fn aes128_encrypt_block(key: &[u8], block: &[u8]) -> (r: [u8; 16])
    requires
        key@.len() == 16,
        block@.len() == 16,
    ensures
        r@ == spec_aes128_encrypt(key@, block@),
{
    aes128_encrypt_block_work(key, block).0
}

} // verus!
