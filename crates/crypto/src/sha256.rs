//! SHA-256 (FIPS 180-4): spec functions and verified exec code.
#[allow(unused_imports)]
use crate::bytes::*;
#[allow(unused_imports)]
use vstd::arithmetic::div_mod::*;
use byteq::wipe::*;
use vstd::prelude::*;

verus! {

/// FIPS 180-4 §4.2.2: the sixty-four round constants.
pub const SHA256_K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
        0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
        0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
        0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
        0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
        0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
        0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
        0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// FIPS 180-4 §5.3.3: the initial hash value.
pub const SHA256_H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

// ---- SHA256_K and SHA256_H0 from the prime roots ----

/// n is prime: at least 2 and with no divisor strictly between 1 and n.
pub open spec fn is_prime(n: nat) -> bool {
    n >= 2 && forall|d: nat| 1 < d < n ==> #[trigger] (n % d) != 0
}

/// `ps` is the first |ps| primes in increasing order: strictly increasing, all prime, and holding every prime up to its last.
pub open spec fn first_primes(ps: Seq<nat>) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < ps.len() ==> ps[i] < ps[j]
    &&& forall|i: int| 0 <= i < ps.len() ==> is_prime(#[trigger] ps[i])
    &&& forall|n: nat| ps.len() > 0 && n <= ps.last() && #[trigger] is_prime(n) ==> ps.contains(n)
}

/// k is the first thirty-two bits of the fractional part of the cube root of p (FIPS 180-4 §4.2.2):
/// k = floor(2^32 p^(1/3)) mod 2^32, the floor r being the one integer with r^3 <= 2^96 p < (r + 1)^3.
pub open spec fn cbrt_frac32(k: nat, p: nat) -> bool {
    exists|r: nat| #[trigger] (r * r * r) <= p * 0x1_0000_0000_0000_0000_0000_0000 < (r + 1) * (r + 1) * (r + 1)
        && k == r % 0x1_0000_0000
}

/// k is the first thirty-two bits of the fractional part of the square root of p (FIPS 180-4 §5.3.3):
/// k = floor(2^32 p^(1/2)) mod 2^32, the floor r being the one integer with r^2 <= 2^64 p < (r + 1)^2.
pub open spec fn sqrt_frac32(k: nat, p: nat) -> bool {
    exists|r: nat| #[trigger] (r * r) <= p * 0x1_0000_0000_0000_0000 < (r + 1) * (r + 1) && k == r % 0x1_0000_0000
}

/// The first sixty-four primes (`lemma_sha256_consts` proves it).
pub open spec fn primes64() -> Seq<nat> {
    seq![
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
        59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
        137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
        227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
    ]
}

// No d in [2, d0] divides n.
spec fn no_div(n: nat, d0: nat) -> bool
    decreases d0,
{
    d0 < 2 || (n % d0 != 0 && no_div(n, (d0 - 1) as nat))
}

// Some d in [2, d0] divides n.
spec fn has_div(n: nat, d0: nat) -> bool
    decreases d0,
{
    d0 >= 2 && (n % d0 == 0 || has_div(n, (d0 - 1) as nat))
}

// Each n of [n, hi) is the next entry of ps[i..j], with no divisor up to 17, or has a divisor (17 suffices below 18^2).
spec fn sieve(ps: Seq<nat>, n: nat, i: int, hi: nat, j: int) -> bool
    decreases hi - n,
{
    if n >= hi {
        i == j
    } else if 0 <= i < j && ps[i] == n {
        no_div(n, if n <= 17 { (n - 1) as nat } else { 17 }) && sieve(ps, n + 1, i + 1, hi, j)
    } else {
        has_div(n, if n <= 17 { (n - 1) as nat } else { 17 }) && sieve(ps, n + 1, i, hi, j)
    }
}

// floor(p^(1/e)) for e = 3 (cube) or 2, at most j.
spec fn iroot(p: nat, cube: bool, j: nat) -> nat
    decreases j,
{
    if j == 0 || (if cube { j * j * j } else { j * j }) <= p {
        j
    } else {
        iroot(p, cube, (j - 1) as nat)
    }
}

// The floor r the constant k would have.
spec fn root_of(k: u32, p: nat, cube: bool) -> nat {
    iroot(p, cube, 20) * 0x1_0000_0000 + k as nat
}

spec fn k_ok(k: u32, p: nat) -> bool {
    let r = root_of(k, p, true);
    r * r * r <= p * 0x1_0000_0000_0000_0000_0000_0000 < (r + 1) * (r + 1) * (r + 1)
}

spec fn h_ok(k: u32, p: nat) -> bool {
    let r = root_of(k, p, false);
    r * r <= p * 0x1_0000_0000_0000_0000 < (r + 1) * (r + 1)
}

spec fn ks_ok(n: nat) -> bool
    decreases n,
{
    n == 0 || (k_ok(SHA256_K@[n - 1], primes64()[n - 1]) && ks_ok((n - 1) as nat))
}

spec fn hs_ok(n: nat) -> bool
    decreases n,
{
    n == 0 || (h_ok(SHA256_H0@[n - 1], primes64()[n - 1]) && hs_ok((n - 1) as nat))
}

proof fn lemma_no_div(n: nat, d0: nat)
    requires
        no_div(n, d0),
    ensures
        forall|d: nat| 1 < d <= d0 ==> #[trigger] (n % d) != 0,
    decreases d0,
{
    if d0 >= 2 {
        lemma_no_div(n, (d0 - 1) as nat);
    }
}

proof fn lemma_has_div(n: nat, d0: nat) -> (d: nat)
    requires
        has_div(n, d0),
    ensures
        1 < d <= d0,
        n % d == 0,
    decreases d0,
{
    if n % d0 == 0 {
        d0
    } else {
        lemma_has_div(n, (d0 - 1) as nat)
    }
}

// Below 18^2, no divisor up to 17 means no divisor: the cofactor of a larger one would be at most 17.
proof fn lemma_prime_17(n: nat)
    requires
        2 <= n < 324,
        no_div(n, if n <= 17 { (n - 1) as nat } else { 17 }),
    ensures
        is_prime(n),
{
    lemma_no_div(n, if n <= 17 { (n - 1) as nat } else { 17 });
    assert forall|d: nat| 1 < d < n implies #[trigger] (n % d) != 0 by {
        if n > 17 && d > 17 && n % d == 0 {
            let q = n / d;
            lemma_fundamental_div_mod(n as int, d as int);
            assert(n == d * q);
            assert(1 < q <= 17) by (nonlinear_arith)
                requires
                    n == d * q,
                    17 < d < n,
                    n < 324,
            ;
            lemma_mod_multiples_basic(d as int, q as int);
            assert(n % q == 0);
        }
    }
}

// What the sieve found: ps[i..j] increases inside [n, hi), is prime, and holds every prime of [n, hi).
proof fn lemma_sieve(ps: Seq<nat>, n: nat, i: int, hi: nat, j: int)
    requires
        sieve(ps, n, i, hi, j),
        2 <= n <= hi <= 324,
        0 <= i <= j <= ps.len(),
    ensures
        forall|a: int| i <= a < j ==> n <= #[trigger] ps[a] < hi && is_prime(ps[a]),
        forall|a: int, b: int| i <= a < b < j ==> ps[a] < ps[b],
        forall|m: nat| n <= m < hi && #[trigger] is_prime(m) ==> ps.contains(m),
    decreases hi - n,
{
    if n < hi {
        if i < j && ps[i] == n {
            lemma_prime_17(n);
            lemma_sieve(ps, n + 1, i + 1, hi, j);
        } else {
            let d = lemma_has_div(n, if n <= 17 { (n - 1) as nat } else { 17 });
            assert(!is_prime(n));
            lemma_sieve(ps, n + 1, i, hi, j);
        }
    }
}

proof fn lemma_ks(n: nat, t: int)
    requires
        ks_ok(n),
        0 <= t < n <= 64,
    ensures
        cbrt_frac32(SHA256_K@[t] as nat, primes64()[t]),
    decreases n,
{
    if t == n - 1 {
        let (k, p) = (SHA256_K@[t], primes64()[t]);
        let r = root_of(k, p, true);
        assert(r * r * r <= p * 0x1_0000_0000_0000_0000_0000_0000);
        assert(k as nat == r % 0x1_0000_0000);
    } else {
        lemma_ks((n - 1) as nat, t);
    }
}

proof fn lemma_hs(n: nat, t: int)
    requires
        hs_ok(n),
        0 <= t < n <= 8,
    ensures
        sqrt_frac32(SHA256_H0@[t] as nat, primes64()[t]),
    decreases n,
{
    if t == n - 1 {
        let (k, p) = (SHA256_H0@[t], primes64()[t]);
        let r = root_of(k, p, false);
        assert(r * r <= p * 0x1_0000_0000_0000_0000);
        assert(k as nat == r % 0x1_0000_0000);
    } else {
        lemma_hs((n - 1) as nat, t);
    }
}

// The evaluator's part. The sieve runs in four pieces: its recursion depth is bounded.
proof fn lemma_consts_run()
    ensures
        sieve(primes64(), 2, 0, 80, 22),
        sieve(primes64(), 80, 22, 160, 37),
        sieve(primes64(), 160, 37, 240, 52),
        sieve(primes64(), 240, 52, 312, 64),
        primes64().len() == 64,
        ks_ok(64),
        hs_ok(8),
{
    assert(sieve(primes64(), 2, 0, 80, 22)) by (compute_only);
    assert(sieve(primes64(), 80, 22, 160, 37)) by (compute_only);
    assert(sieve(primes64(), 160, 37, 240, 52)) by (compute_only);
    assert(sieve(primes64(), 240, 52, 312, 64)) by (compute_only);
    assert(primes64().len() == 64) by (compute_only);
    assert(ks_ok(64)) by (compute_only);
    assert(hs_ok(8)) by (compute_only);
}

// The four pieces joined.
proof fn lemma_sieve_join(ps: Seq<nat>)
    requires
        ps.len() == 64,
        sieve(ps, 2, 0, 80, 22),
        sieve(ps, 80, 22, 160, 37),
        sieve(ps, 160, 37, 240, 52),
        sieve(ps, 240, 52, 312, 64),
    ensures
        first_primes(ps),
{
    hide(sieve);
    hide(is_prime);
    lemma_sieve(ps, 2, 0, 80, 22);
    lemma_sieve(ps, 80, 22, 160, 37);
    lemma_sieve(ps, 160, 37, 240, 52);
    lemma_sieve(ps, 240, 52, 312, 64);
    assert forall|n: nat| n <= ps.last() && #[trigger] is_prime(n) implies ps.contains(n) by {
        assert(n >= 2) by {
            reveal(is_prime);
        }
        assert(ps[63] < 312);
    }
}

/// FIPS 180-4 §4.2.2 and §5.3.3: SHA256_K is the first thirty-two bits of the fractional parts of the cube roots of the
/// first sixty-four primes, and SHA256_H0 of the square roots of the first eight.
pub proof fn lemma_sha256_consts()
    ensures
        primes64().len() == 64,
        first_primes(primes64()),
        forall|t: int| 0 <= t < 64 ==> cbrt_frac32(#[trigger] SHA256_K@[t] as nat, primes64()[t]),
        forall|t: int| 0 <= t < 8 ==> sqrt_frac32(#[trigger] SHA256_H0@[t] as nat, primes64()[t]),
{
    hide(primes64);
    hide(sieve);
    hide(ks_ok);
    hide(hs_ok);
    hide(first_primes);
    hide(cbrt_frac32);
    hide(sqrt_frac32);
    lemma_consts_run();
    lemma_sieve_join(primes64());
    assert forall|t: int| 0 <= t < 64 implies cbrt_frac32(#[trigger] SHA256_K@[t] as nat, primes64()[t]) by {
        lemma_ks(64, t);
    }
    assert forall|t: int| 0 <= t < 8 implies sqrt_frac32(#[trigger] SHA256_H0@[t] as nat, primes64()[t]) by {
        lemma_hs(8, t);
    }
}

/// FIPS 180-4 §3.2: addition modulo 2^32.
pub open spec fn add32(a: u32, b: u32) -> u32 {
    ((a + b) % 0x1_0000_0000int) as u32
}

/// FIPS 180-4 §3.2: ROTR^n(x) = (x >> n) | (x << (32 - n)).
pub open spec fn rotr(x: u32, n: u32) -> u32 {
    (x >> n) | (x << (32 - n))
}

/// FIPS 180-4 §4.1.2 (4.2): Ch(x, y, z).
pub open spec fn ch(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ ((!x) & z)
}

/// FIPS 180-4 §4.1.2 (4.3): Maj(x, y, z).
pub open spec fn maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

/// FIPS 180-4 §4.1.2 (4.4): Sigma0.
pub open spec fn bsig0(x: u32) -> u32 {
    rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22)
}

/// FIPS 180-4 §4.1.2 (4.5): Sigma1.
pub open spec fn bsig1(x: u32) -> u32 {
    rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25)
}

/// FIPS 180-4 §4.1.2 (4.6): sigma0.
pub open spec fn ssig0(x: u32) -> u32 {
    rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)
}

/// FIPS 180-4 §4.1.2 (4.7): sigma1.
pub open spec fn ssig1(x: u32) -> u32 {
    rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10)
}

/// FIPS 180-4 §5.1.1: m, a 1 bit (0x80), k zero bits with l + 1 + k = 448 mod 512, then l as
/// a 64-bit big-endian bit length.
pub open spec fn sha256_pad(m: Seq<u8>) -> Seq<u8> {
    let zeros = (55 - m.len() as int) % 64int;
    m + seq![0x80u8] + Seq::new(zeros as nat, |i: int| 0u8) + i2osp(8 * m.len(), 8)
}

/// FIPS 180-4 §6.2.2 step 1: the message schedule word W_t of a 64-byte block.
pub open spec fn sha256_w(block: Seq<u8>, t: nat) -> u32
    decreases t,
{
    if t < 16 {
        os2ip(block.subrange(4 * t as int, 4 * t as int + 4)) as u32
    } else {
        add32(
            add32(
                add32(ssig1(sha256_w(block, (t - 2) as nat)), sha256_w(block, (t - 7) as nat)),
                ssig0(sha256_w(block, (t - 15) as nat)),
            ),
            sha256_w(block, (t - 16) as nat),
        )
    }
}

/// FIPS 180-4 §6.2.2 step 3: one round t on the working variables (a, b, c, d, e, f, g, h).
pub open spec fn sha256_round(block: Seq<u8>, v: Seq<u32>, t: nat) -> Seq<u32> {
    let t1 = add32(
        add32(add32(add32(v[7], bsig1(v[4])), ch(v[4], v[5], v[6])), SHA256_K@[t as int]),
        sha256_w(block, t),
    );
    let t2 = add32(bsig0(v[0]), maj(v[0], v[1], v[2]));
    seq![add32(t1, t2), v[0], v[1], v[2], add32(v[3], t1), v[4], v[5], v[6]]
}

/// FIPS 180-4 §6.2.2 step 3: the first n rounds, starting from the working variables v.
pub open spec fn sha256_rounds(block: Seq<u8>, v: Seq<u32>, n: nat) -> Seq<u32>
    decreases n,
{
    if n == 0 {
        v
    } else {
        sha256_round(block, sha256_rounds(block, v, (n - 1) as nat), (n - 1) as nat)
    }
}

/// FIPS 180-4 §6.2.2 steps 2-4: compress one 64-byte block into the hash value h.
pub open spec fn sha256_compress(h: Seq<u32>, block: Seq<u8>) -> Seq<u32> {
    let v = sha256_rounds(block, h, 64);
    Seq::new(8, |i: int| add32(h[i], v[i]))
}

/// FIPS 180-4 §6.2.2: fold the compression function over the 64-byte blocks of m.
pub open spec fn sha256_blocks(h: Seq<u32>, m: Seq<u8>) -> Seq<u32>
    decreases m.len(),
{
    if m.len() < 64 {
        h
    } else {
        sha256_blocks(sha256_compress(h, m.take(64)), m.skip(64))
    }
}

/// FIPS 180-4 §6.2.2 step 4: the words H_0..H_7 concatenated big-endian.
pub open spec fn sha256_words_be(w: Seq<u32>) -> Seq<u8>
    decreases w.len(),
{
    if w.len() == 0 {
        Seq::empty()
    } else {
        sha256_words_be(w.drop_last()) + i2osp(w.last() as nat, 4)
    }
}

/// FIPS 180-4 §6.2: SHA-256 of the message m (32 octets).
pub open spec fn spec_sha256(m: Seq<u8>) -> Seq<u8> {
    sha256_words_be(sha256_blocks(SHA256_H0@, sha256_pad(m)))
}

proof fn lemma_sha256_words_be_len(w: Seq<u32>)
    ensures
        sha256_words_be(w).len() == 4 * w.len(),
    decreases w.len(),
{
    if w.len() > 0 {
        lemma_sha256_words_be_len(w.drop_last());
        lemma_i2osp_len(w.last() as nat, 4);
    }
}

proof fn lemma_sha256_blocks_len(h: Seq<u32>, m: Seq<u8>)
    requires
        h.len() == 8,
    ensures
        sha256_blocks(h, m).len() == 8,
    decreases m.len(),
{
    if m.len() >= 64 {
        let c = sha256_compress(h, m.take(64));
        assert(c.len() == 8);
        lemma_sha256_blocks_len(c, m.skip(64));
    }
}

/// `spec_sha256` yields 32 octets.
pub proof fn lemma_spec_sha256_len(m: Seq<u8>)
    ensures
        spec_sha256(m).len() == 32,
{
    // the constants `spec_sha256` reads are the ones FIPS 180-4 defines, not only a transcription
    lemma_sha256_consts();
    assert(SHA256_H0@.len() == 8);
    lemma_sha256_blocks_len(SHA256_H0@, sha256_pad(m));
    lemma_sha256_words_be_len(sha256_blocks(SHA256_H0@, sha256_pad(m)));
}

proof fn lemma_wrapping_add32(a: u32, b: u32)
    ensures
        vstd::wrapping::u32_specs::wrapping_add(a, b) == add32(a, b),
{
}

// FIPS 180-4 §3.2: addition modulo 2^32.
#[ct::secret(a, b)]
fn add32_exec(a: u32, b: u32) -> (r: u32)
    ensures
        r == add32(a, b),
{
    proof {
        lemma_wrapping_add32(a, b);
    }
    a.wrapping_add(b)
}

// FIPS 180-4 §4.1.2 (4.2).
#[ct::secret(x, y, z)]
fn ch_exec(x: u32, y: u32, z: u32) -> (r: u32)
    ensures
        r == ch(x, y, z),
{
    (x & y) ^ ((!x) & z)
}

// FIPS 180-4 §4.1.2 (4.3).
#[ct::secret(x, y, z)]
fn maj_exec(x: u32, y: u32, z: u32) -> (r: u32)
    ensures
        r == maj(x, y, z),
{
    (x & y) ^ (x & z) ^ (y & z)
}

// FIPS 180-4 §4.1.2 (4.4).
#[ct::secret(x)]
fn bsig0_exec(x: u32) -> (r: u32)
    ensures
        r == bsig0(x),
{
    ((x >> 2) | (x << 30)) ^ ((x >> 13) | (x << 19)) ^ ((x >> 22) | (x << 10))
}

// FIPS 180-4 §4.1.2 (4.5).
#[ct::secret(x)]
fn bsig1_exec(x: u32) -> (r: u32)
    ensures
        r == bsig1(x),
{
    ((x >> 6) | (x << 26)) ^ ((x >> 11) | (x << 21)) ^ ((x >> 25) | (x << 7))
}

// FIPS 180-4 §4.1.2 (4.6).
#[ct::secret(x)]
fn ssig0_exec(x: u32) -> (r: u32)
    ensures
        r == ssig0(x),
{
    ((x >> 7) | (x << 25)) ^ ((x >> 18) | (x << 14)) ^ (x >> 3)
}

// FIPS 180-4 §4.1.2 (4.7).
#[ct::secret(x)]
fn ssig1_exec(x: u32) -> (r: u32)
    ensures
        r == ssig1(x),
{
    ((x >> 17) | (x << 15)) ^ ((x >> 19) | (x << 13)) ^ (x >> 10)
}

proof fn bv_be32(b0: u32, b1: u32, b2: u32, b3: u32) by (bit_vector)
    requires
        b0 < 256,
        b1 < 256,
        b2 < 256,
        b3 < 256,
    ensures
        (b0 << 24) | (b1 << 16) | (b2 << 8) | b3 == b0 * 0x100_0000 + b1 * 0x1_0000 + b2 * 0x100
            + b3,
{
}

pub(crate) proof fn lemma_os2ip4(s: Seq<u8>)
    requires
        s.len() == 4,
    ensures
        os2ip(s) == s[0] * 0x100_0000 + s[1] * 0x1_0000 + s[2] * 0x100 + s[3],
{
    reveal_with_fuel(os2ip, 5);
    let s3 = s.drop_last();
    let s2 = s3.drop_last();
    let s1 = s2.drop_last();
    assert(s1.drop_last() =~= Seq::<u8>::empty());
    assert(s1 =~= seq![s[0]]);
    assert(s2 =~= seq![s[0], s[1]]);
    assert(s3 =~= seq![s[0], s[1], s[2]]);
}

// The 4 octets src[k..k + 4] at blk[4t..]. Out of line, so that `load_block`'s loop counts words by 1: inlined, LLVM counts
// octets by 4 up to `!= 64`, an end CT-ASM's ranges do not see.
#[inline(never)]
#[ct::secret(blk, src)] #[ct::public(t, k)]
fn load_word(blk: &mut [u8; 64], t: usize, src: &[u8], k: usize)
    requires
        t < 16,
        k + 4 <= src@.len(),
    ensures
        forall|j: int| 0 <= j < 64 ==> final(blk)@[j] == (if 4 * t <= j < 4 * t + 4 { src@[k + (j - 4 * t)] } else { old(blk)@[j] }),
{
    assert(k + 4 <= src.len());
    blk[4 * t] = byte_at(src, k);
    blk[4 * t + 1] = byte_at(src, k + 1);
    blk[4 * t + 2] = byte_at(src, k + 2);
    blk[4 * t + 3] = byte_at(src, k + 3);
}

// The 64 octets src[off..off + 64] as one fixed block (the compression function takes a fixed block); 16 words of 4.
// Not inlined: its bounds compare sits beside its loads; inlined, the caller's two loop counters guard them, a relation CT-ASM loses.
#[inline(never)]
#[ct::secret(src)] #[ct::public(off)]
fn load_block(src: &[u8], off: usize) -> (res: ([u8; 64], Ghost<nat>))
    requires
        off + 64 <= src@.len(),
    ensures
        res.0@ == src@.subrange(off as int, off + 64),
        res.1@ == 16,
{
    let mut blk = [0u8; 64];
    let mut t: usize = 0;
    while t < 16
        invariant
            t <= 16,
            off + 64 <= src@.len(),
            blk@.len() == 64,
            forall|j: int| 0 <= j < 4 * t ==> blk@[j] == src@[off + j],
        decreases 16 - t,
    {
        assert(off + 64 <= src.len());
        load_word(&mut blk, t, src, off + 4 * t);
        t += 1;
    }
    assert(blk@ =~= src@.subrange(off as int, off + 64));
    (blk, Ghost(16))
}

// FIPS 180-4 §6.2.2 step 1: the message schedule W_0..W_63 of the block src, into the caller's array: returned by value it
// is copied, and the copy left on the stack is one the caller's wipe does not reach.
#[ct::secret(src, w)]
fn schedule(src: &[u8; 64], w: &mut [u32; 64]) -> (wk: Ghost<nat>)
    ensures
        forall|j: int| 0 <= j < 64 ==> final(w)@[j] == sha256_w(src@, j as nat),
        wk@ == 64,
{
    let ghost block = src@;
    let mut t: usize = 0;
    // work: one unit per iteration of the two loops
    let ghost mut work: nat = 0;
    while t < 16
        invariant
            work == t,
            block == src@,
            t <= 16,
            forall|j: int| 0 <= j < t ==> w@[j] == sha256_w(block, j as nat),
        decreases 16 - t,
    {
        let i = 4 * t;
        let b0 = src[i] as u32;
        let b1 = src[i + 1] as u32;
        let b2 = src[i + 2] as u32;
        let b3 = src[i + 3] as u32;
        proof {
            let s = block.subrange(4 * t as int, 4 * t as int + 4);
            lemma_os2ip4(s);
            bv_be32(b0, b1, b2, b3);
            assert(s[0] == src@[i as int] && s[1] == src@[i + 1] && s[2] == src@[i + 2] && s[3]
                == src@[i + 3]);
        }
        w[t] = (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;
        t += 1;
        proof {
            work = work + 1;
        }
    }
    while t < 64
        invariant
            work == t,
            block == src@,
            16 <= t <= 64,
            forall|j: int| 0 <= j < t ==> w@[j] == sha256_w(block, j as nat),
        decreases 64 - t,
    {
        w[t] = add32_exec(
            add32_exec(add32_exec(ssig1_exec(w[t - 2]), w[t - 7]), ssig0_exec(w[t - 15])),
            w[t - 16],
        );
        t += 1;
        proof {
            work = work + 1;
        }
    }
    Ghost(work)
}

// FIPS 180-4 §6.2.2 steps 1-4: compress the block src into h.
#[verifier::spinoff_prover]
#[ct::secret(h, src)]
pub(crate) fn compress(h: &mut [u32; 8], src: &[u8; 64]) -> (wk: Ghost<nat>)
    ensures
        final(h)@ == sha256_compress(old(h)@, src@),
        wk@ == c_compress(),
{
    let ghost block = src@;
    // FIPS 180-4 §6.2.2 step 1
    let mut w = [0u32; 64];
    let Ghost(ws) = schedule(src, &mut w);
    let ghost mut work: nat = ws;
    // FIPS 180-4 §6.2.2 step 2
    let (mut a, mut b, mut c, mut d) = (h[0], h[1], h[2], h[3]);
    let (mut e, mut f, mut g, mut hh) = (h[4], h[5], h[6], h[7]);
    assert(seq![a, b, c, d, e, f, g, hh] =~= sha256_rounds(block, old(h)@, 0));
    // FIPS 180-4 §6.2.2 step 3
    // One round per iteration (not unrolled).
    let mut t: usize = 0;
    while t < 64
        invariant
            work == 64 + t,
            t <= 64,
            h@ == old(h)@,
            forall|j: int| 0 <= j < 64 ==> w@[j] == sha256_w(block, j as nat),
            seq![a, b, c, d, e, f, g, hh] == sha256_rounds(block, old(h)@, t as nat),
        decreases 64 - t,
    {
        let t1 = add32_exec(
            add32_exec(add32_exec(add32_exec(hh, bsig1_exec(e)), ch_exec(e, f, g)), SHA256_K[t]),
            w[t],
        );
        let t2 = add32_exec(bsig0_exec(a), maj_exec(a, b, c));
        hh = g;
        g = f;
        f = e;
        e = add32_exec(d, t1);
        d = c;
        c = b;
        b = a;
        a = add32_exec(t1, t2);
        assert(seq![a, b, c, d, e, f, g, hh] =~= sha256_rounds(block, old(h)@, t as nat + 1));
        t += 1;
        proof {
            work = work + 1;
        }
    }
    // FIPS 180-4 §6.2.2 step 4
    h[0] = add32_exec(h[0], a);
    h[1] = add32_exec(h[1], b);
    h[2] = add32_exec(h[2], c);
    h[3] = add32_exec(h[3], d);
    h[4] = add32_exec(h[4], e);
    h[5] = add32_exec(h[5], f);
    h[6] = add32_exec(h[6], g);
    h[7] = add32_exec(h[7], hh);
    assert(h@ =~= sha256_compress(old(h)@, block));
    // The schedule gives back the block, HMAC's padded key among them (tr-43).
    wipe_u32x64(&mut w);
    assert(forall|i: int| 0 <= i < 64 ==> w@[i] == 0);
    Ghost(work)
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
pub(crate) proof fn lemma_i2osp_be4(x: u32)
    ensures
        i2osp(x as nat, 4) =~= seq![(x >> 24) as u8, (x >> 16) as u8, (x >> 8) as u8, x as u8],
{
    reveal_with_fuel(i2osp, 5);
    bv_div256_u32(x);
}

/// I2OSP(x, 8) of a 64-bit word is its big-endian bytes.
pub(crate) proof fn lemma_i2osp_be8(x: u64)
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

// FIPS 180-4 §6.2.2 step 4: H_0..H_7 as 32 big-endian bytes.
#[ct::secret(h)]
#[inline(never)]
pub fn words_be(h: &[u32; 8]) -> (res: ([u8; 32], Ghost<nat>))
    ensures
        res.0@ == sha256_words_be(h@),
        res.1@ == 8,
{
    let mut r = [0u8; 32];
    let mut i: usize = 0;
    let ghost mut work: nat = 0;
    assert(r@.take(0) =~= sha256_words_be(h@.take(0)));
    while i < 8
        invariant
            work == i,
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
        proof {
            work = work + 1;
        }
    }
    assert(h@.take(8) =~= h@);
    assert(r@.take(32) =~= r@);
    (r, Ghost(work))
}

/// A message block at byte k of m is the padded message's block at k.
pub proof fn lemma_pad_block(m: Seq<u8>, k: int)
    requires
        0 <= k,
        k + 64 <= m.len(),
    ensures
        sha256_pad(m).skip(k).take(64) =~= m.subrange(k, k + 64),
        sha256_pad(m).skip(k).skip(64) =~= sha256_pad(m).skip(k + 64),
{
    lemma_i2osp_len(8 * m.len(), 8);
    let p = sha256_pad(m);
    assert(p.len() >= m.len());
    assert forall|j: int| 0 <= j < 64 implies #[trigger] p.skip(k).take(64)[j] == m.subrange(
        k,
        k + 64,
    )[j] by {
        assert(p[k + j] == m[k + j]);
    }
}

/// The padded message from the last whole block of m on: the remaining bytes of m, 0x80,
/// zeros and the 64-bit length, in one block (n = 64) or two (n = 128).
pub proof fn lemma_pad_tail(m: Seq<u8>)
    ensures
        ({
            let base = (64 * (m.len() / 64)) as int;
            let n: int = if m.len() % 64 < 56 {
                64
            } else {
                128
            };
            let p = sha256_pad(m).skip(base);
            let r = m.len() - base;
            &&& p.len() == n
            &&& forall|j: int| 0 <= j < r ==> p[j] == m[base + j]
            &&& p[r] == 0x80u8
            &&& forall|j: int| r < j < n - 8 ==> p[j] == 0u8
            &&& forall|j: int| n - 8 <= j < n ==> p[j] == i2osp(8 * m.len(), 8)[j - (n - 8)]
        }),
{
    let l = m.len() as int;
    let q = l / 64;
    let r = l % 64;
    lemma_fundamental_div_mod(l, 64);
    lemma_mod_pos_bound(l, 64);
    // FIPS 180-4 §5.1.1: k = (55 - l) mod 64 zero bytes, so l + 1 + k + 8 is a block multiple.
    if r < 56 {
        lemma_fundamental_div_mod_converse(55 - l, 64, -q, 55 - r);
    } else {
        lemma_fundamental_div_mod_converse(55 - l, 64, -q - 1, 119 - r);
    }
    lemma_i2osp_len(8 * m.len(), 8);
    let base = 64 * q;
    let n: int = if r < 56 {
        64
    } else {
        128
    };
    let zeros = (55 - l) % 64;
    assert(base + n - 8 == l + 1 + zeros);
}

/// One whole message block at byte k of m: the blocks of the padded message from k on are those
/// from k + 64 on, after compressing m's bytes k..k + 64.
proof fn lemma_pad_step(m: Seq<u8>, k: int, h: Seq<u32>)
    requires
        0 <= k,
        k + 64 <= m.len(),
    ensures
        sha256_blocks(h, sha256_pad(m).skip(k)) == sha256_blocks(
            sha256_compress(h, m.subrange(k, k + 64)),
            sha256_pad(m).skip(k + 64),
        ),
{
    hide(sha256_compress);
    lemma_i2osp_len(8 * m.len(), 8);
    lemma_pad_block(m, k);
    let p = sha256_pad(m).skip(k);
    assert(p.len() >= 64);
    assert(sha256_blocks(h, p) == sha256_blocks(sha256_compress(h, p.take(64)), p.skip(64)));
}

/// FIPS 180-4 §5.1.1: the final buffer's first n bytes are the padded message from byte k on.
proof fn lemma_tail_buf(m: Seq<u8>, nb: int, r: int, buf: Seq<u8>, n: int, bits: u64)
    requires
        0 <= nb,
        0 <= r < 64,
        m.len() == 64 * nb + r,
        n == if r < 56 {
            64int
        } else {
            128int
        },
        bits as nat == 8 * m.len(),
        buf.len() == 128,
        forall|j: int| 0 <= j < r ==> buf[j] == m[64 * nb + j],
        buf[r] == 0x80u8,
        forall|j: int| r < j < n - 8 ==> buf[j] == 0u8,
        buf[n - 8] == (bits >> 56) as u8,
        buf[n - 7] == (bits >> 48) as u8,
        buf[n - 6] == (bits >> 40) as u8,
        buf[n - 5] == (bits >> 32) as u8,
        buf[n - 4] == (bits >> 24) as u8,
        buf[n - 3] == (bits >> 16) as u8,
        buf[n - 2] == (bits >> 8) as u8,
        buf[n - 1] == bits as u8,
    ensures
        sha256_pad(m).skip(64 * nb) =~= buf.take(n),
{
    hide(sha256_pad);
    lemma_fundamental_div_mod_converse(m.len() as int, 64, nb, r);
    lemma_pad_tail(m);
    lemma_i2osp_be8(bits);
}

/// The blocks of the final buffer's first n bytes: one compress (n = 64) or two (n = 128).
proof fn lemma_tail_blocks(h: Seq<u32>, buf: Seq<u8>, n: int)
    requires
        buf.len() == 128,
        n == 64 || n == 128,
    ensures
        n == 64 ==> sha256_blocks(h, buf.take(n)) == sha256_compress(h, buf.subrange(0, 64)),
        n == 128 ==> sha256_blocks(h, buf.take(n)) == sha256_compress(
            sha256_compress(h, buf.subrange(0, 64)),
            buf.subrange(64, 128),
        ),
{
    hide(sha256_compress);
    let bb = buf.take(n);
    assert(bb.take(64) =~= buf.subrange(0, 64));
    let h1 = sha256_compress(h, bb.take(64));
    assert(sha256_blocks(h, bb) == sha256_blocks(h1, bb.skip(64)));
    if n == 128 {
        let b2 = bb.skip(64);
        assert(b2.take(64) =~= buf.subrange(64, 128));
        assert(sha256_blocks(h1, b2) == sha256_blocks(sha256_compress(h1, b2.take(64)), b2.skip(64)));
        assert(sha256_blocks(sha256_compress(h1, b2.take(64)), b2.skip(64)) == sha256_compress(h1, b2.take(64)));
    } else {
        assert(sha256_blocks(h1, bb.skip(64)) == h1);
    }
}

/// `compress`'s work (one unit per loop iteration): the schedule's 16 + 48 and the 64 rounds.
pub open spec fn c_compress() -> nat {
    128
}

/// One block's `load_block` (16 words) and `compress`.
pub open spec fn c_block() -> nat {
    16 + c_compress()
}

/// `sha256_cat`'s work on a prefix of `plen` (0 or 64) and a message of `mlen` octets: the prefix block, a full block
/// per 64 octets (the iteration, `load_block` and `compress`: 145), the tail's copy (64 iterations behind a guard), one or two
/// padded blocks (a loop of 2 behind a guard, each block `load_block` and `compress`) and `words_be`'s 8.
pub open spec fn c_sha256_cat(plen: nat, mlen: nat) -> nat {
    let r = mlen % 64;
    (if plen == 64 { c_block() } else { 0 }) + (mlen / 64) * 145 + 64
        + 2 + (if r < 56 { 1nat } else { 2nat }) * c_block() + 8
}

/// `sha256`'s work on `mlen` octets.
pub open spec fn c_sha256(mlen: nat) -> nat {
    c_sha256_cat(0, mlen)
}

/// `sha256`'s work on a message of at most 130 octets (CertificateVerify's content) is at most 600.
pub proof fn lemma_c_sha256_le(ml: nat)
    requires
        ml <= 130,
    ensures
        c_sha256(ml) <= 600,
{
    assert(ml / 64 <= 2 && ml % 64 < 64) by (nonlinear_arith)
        requires
            ml <= 130,
    ;
    let q = ml / 64;
    assert(q * 129 <= 258) by (nonlinear_arith)
        requires
            q <= 2,
    ;
}

/// `sha256_cat`'s total: the work so far (the prefix block and the full blocks, then the tail's copy), the tail's one
/// or two blocks and `words_be`'s 8 sum to `c_sha256_cat`.
proof fn lemma_sha256_cat_work(plen: nat, mlen: nat, off: nat, full: nat, r: nat, n: nat, pc: nat, work: nat, wt0: nat, wt1: nat, ww: nat)
    requires
        plen == 0 || plen == 64,
        off == 64 * full,
        mlen == off + r,
        r < 64,
        n == if r < 56 { 64nat } else { 128nat },
        pc == if plen == 64 { c_block() } else { 0 },
        work == pc + full * 145 + 64 + 2,
        wt0 == c_block(),
        n == 128 ==> wt1 == c_block(),
        ww == 8,
    ensures
        work + wt0 + (if n == 128 { wt1 } else { 0 }) + ww == c_sha256_cat(plen, mlen),
{
    assert(mlen / 64 == full && mlen % 64 == r) by (nonlinear_arith)
        requires
            off == 64 * full,
            mlen == off + r,
            r < 64,
    ;
}

// FIPS 180-4 §5.1.1, §6.2: SHA-256 of prefix || msg, where prefix is empty or one block
// (HMAC's padded key).
#[verifier::spinoff_prover]
#[ct::secret(prefix, msg)]
pub(crate) fn sha256_cat(prefix: &[u8], msg: &[u8]) -> (res: ([u8; 32], Ghost<nat>))
    requires
        prefix@.len() == 0 || prefix@.len() == 64,
        prefix@.len() + msg@.len() < 0x2000_0000_0000_0000,
    ensures
        res.0@ == spec_sha256(prefix@ + msg@),
        res.1@ == c_sha256_cat(prefix@.len(), msg@.len()),
{
    // Keeps Z3 from unfolding the 64-round sha256_compress body, which only compress's ensures needs.
    hide(sha256_compress);
    // Likewise sha256_pad's Seq concatenations: the lemmas state what the body needs. Without this the
    // query cost swings past --rlimit 4 when an unrelated change reorders the crate's SMT context.
    hide(sha256_pad);
    let ghost m = prefix@ + msg@;
    let ghost pad = sha256_pad(m);
    let ghost target = sha256_blocks(SHA256_H0@, pad);
    proof {
        assert(pad.len() >= m.len()) by {
            reveal(sha256_pad);
            lemma_i2osp_len(8 * m.len(), 8);
        }
        assert(pad.skip(0) =~= pad);
    }
    let mut h = SHA256_H0;
    let ghost mut nb: int = 0;
    let ghost mut work: nat = 0;
    let ghost mut full: nat = 0;
    // Invariant from here on: sha256_blocks(h@, pad.skip(k)) == target, k = bytes consumed.
    if prefix.len() == 64 {
        let ghost h0 = h@;
        proof {
            lemma_pad_step(m, 0, h0);
            assert(m.subrange(0, 64) =~= prefix@.subrange(0, 64));
        }
        let (pb, Ghost(wl)) = load_block(prefix, 0);
        let Ghost(wp) = compress(&mut h, &pb);
        proof {
            nb = 1;
            work = wl + wp;
        }
    }
    // The message's full blocks by block index: each offset 64 * b is bounded by b's own window.
    let nbk: usize = msg.len() / 64;
    let mut b: usize = 0;
    // The prefix block's work: all the loops below add to it.
    let ghost pc: nat = work;
    assert(pc == if prefix@.len() == 64 { c_block() } else { 0 });
    while b < nbk
        invariant
            b == full,
            nbk == msg.len() / 64,
            b <= nbk,
            work == pc + full * 145,
            prefix@.len() == 0 || prefix@.len() == 64,
            prefix@.len() + msg@.len() < 0x2000_0000_0000_0000,
            m == prefix@ + msg@,
            pad == sha256_pad(m),
            pad.len() >= m.len(),
            64 * b <= msg.len(),
            prefix@.len() + 64 * b == 64 * nb,
            sha256_blocks(h@, pad.skip(prefix@.len() + 64 * b)) == target,
        decreases nbk - b,
    {
        proof {
            assert(64 * (b + 1) <= msg.len()) by (nonlinear_arith)
                requires
                    b < nbk,
                    nbk == msg.len() / 64,
            ;
        }
        let off: usize = 64 * b;
        let ghost h0 = h@;
        proof {
            let k = prefix@.len() + off;
            lemma_pad_step(m, k as int, h0);
            assert(m.subrange(k as int, k + 64) =~= msg@.subrange(off as int, off + 64));
        }
        let (mb, Ghost(wl)) = load_block(msg, off);
        let Ghost(wc) = compress(&mut h, &mb);
        b += 1;
        proof {
            nb = nb + 1;
            work = work + 1 + wl + wc;
            full = full + 1;
        }
    }
    // FIPS 180-4 §5.1.1: the last r bytes, 0x80, zeros, then the bit length in one or two blocks.
    let off: usize = 64 * b;
    proof {
        assert(msg.len() - 64 * b < 64 && 64 * b <= msg.len()) by (nonlinear_arith)
            requires
                b == nbk,
                nbk == msg.len() / 64,
        ;
    }
    let r = msg.len() - off;
    let tail = vstd::slice::slice_subrange(msg, off, msg.len());
    let mut buf = [0u8; 128];
    let mut i: usize = 0;
    // A fixed 64 iterations behind the public guard i < r (the tail's copy has no data-dependent trip count).
    while i < 64
        invariant
            off == 64 * full,
            work == pc + full * 145 + i,
            off + r == msg.len(),
            r < 64,
            i <= 64,
            tail@.len() == r,
            tail@ == msg@.subrange(off as int, msg@.len() as int),
            forall|j: int| 0 <= j < i && j < r ==> buf@[j] == msg@[off + j],
            forall|j: int| r <= j < 128 ==> buf@[j] == 0u8,
            forall|j: int| i <= j < 128 ==> buf@[j] == 0u8,
        decreases 64 - i,
    {
        if i < r {
            buf[i] = byte_at(msg, off + i);
        }
        i += 1;
        proof {
            work = work + 1;
        }
    }
    buf[r] = 0x80;
    let n: usize = if r < 56 {
        64
    } else {
        128
    };
    let bits: u64 = (prefix.len() as u64 + msg.len() as u64) * 8;
    // The length at a constant offset per arm: `buf[n - 8]` compiles to `setae; shl $6` as the index, which CT-ASM
    // does not bound.
    let ghost h0 = h@;
    if n == 64 {
        buf[56] = (bits >> 56) as u8;
        buf[57] = (bits >> 48) as u8;
        buf[58] = (bits >> 40) as u8;
        buf[59] = (bits >> 32) as u8;
        buf[60] = (bits >> 24) as u8;
        buf[61] = (bits >> 16) as u8;
        buf[62] = (bits >> 8) as u8;
        buf[63] = bits as u8;
    } else {
        buf[120] = (bits >> 56) as u8;
        buf[121] = (bits >> 48) as u8;
        buf[122] = (bits >> 40) as u8;
        buf[123] = (bits >> 32) as u8;
        buf[124] = (bits >> 24) as u8;
        buf[125] = (bits >> 16) as u8;
        buf[126] = (bits >> 8) as u8;
        buf[127] = bits as u8;
    }
    proof {
        assert(bits as nat == 8 * m.len());
        lemma_tail_buf(m, nb, r as int, buf@, n as int, bits);
        lemma_tail_blocks(h0, buf@, n as int);
    }
    // The one or two padded blocks, by one `compress` in a loop of a constant count: CT-ASM walks a callee once a call
    // site, and the offset is a constant per arm.
    let mut wt0: Ghost<nat> = Ghost(0);
    let mut wt1: Ghost<nat> = Ghost(0);
    let mut k: usize = 0;
    while k < 2
        invariant
            k <= 2,
            n == 64 || n == 128,
            buf@.len() == 128,
            k == 0 ==> h@ == h0,
            k == 1 || (k == 2 && n == 64) ==> h@ == sha256_compress(h0, buf@.subrange(0, 64)),
            k == 2 && n == 128 ==> h@ == sha256_compress(sha256_compress(h0, buf@.subrange(0, 64)), buf@.subrange(64, 128)),
            k >= 1 ==> wt0@ == c_block(),
            k == 2 && n == 128 ==> wt1@ == c_block(),
            work == pc + full * 145 + 64 + k,
        decreases 2 - k,
    {
        if k == 0 || n == 128 {
            let (tb, Ghost(wl)) = load_block(buf.as_slice(), 64 * k);
            let Ghost(wc) = compress(&mut h, &tb);
            if k == 0 {
                wt0 = Ghost(wl + wc);
            } else {
                wt1 = Ghost(wl + wc);
            }
        }
        k += 1;
        proof {
            work = work + 1;
        }
    }
    assert(h@ == target);
    let (d, Ghost(ww)) = words_be(&h);
    proof {
        lemma_sha256_cat_work(prefix@.len(), msg@.len(), off as nat, full, r as nat, n as nat, pc, work, wt0@, wt1@, ww);
        work = work + wt0@ + (if n == 128 { wt1@ } else { 0 }) + ww;
    }
    // The message's tail and the digest's words, secret when HMAC calls this (tr-43).
    wipe128(&mut buf);
    wipe_u32x8(&mut h);
    assert(buf@ == zeroed(128) && (forall|i: int| 0 <= i < 8 ==> h@[i] == 0));
    (d, Ghost(work))
}

/// FIPS 180-4 §6.2.2: compress one 64-byte block into `h` (the streaming transcript's step).
#[ct::secret(h, block)]
#[inline(never)]
pub fn sha256_block(h: &mut [u32; 8], block: &[u8; 64])
    ensures
        final(h)@ == sha256_compress(old(h)@, block@),
{
    let _ = compress(h, block);
}

/// FIPS 180-4 §6.2; verified against spec_sha256.
#[ct::secret(msg)]
#[inline(never)]
pub fn sha256(msg: &[u8]) -> (r: [u8; 32])
    requires
        msg@.len() <= MAX_INPUT_LEN,
    ensures
        r@ == spec_sha256(msg@),
{
    sha256_work(msg).0
}

/// `sha256` with its work (`c_sha256`, one unit per loop iteration).
#[ct::secret(msg)]
pub(crate) fn sha256_work(msg: &[u8]) -> (res: ([u8; 32], Ghost<nat>))
    requires
        msg@.len() <= MAX_INPUT_LEN,
    ensures
        res.0@ == spec_sha256(msg@),
        res.1@ == c_sha256(msg@.len()),
{
    // The empty prefix is a slice of a real block, not `&[]`: `&[]`'s pointer is the dangling 1, and CT-ASM checks
    // `sha256_cat`'s `prefix.len() == 64` branch as if it could be taken (its `cmp $64; jne` gives no edge fact), so
    // the block load must read mapped bytes there (docs/rca/2026-12-18-ctasm-dangling-empty-prefix.md).
    let none = vstd::slice::slice_subrange(NO_PREFIX.as_slice(), 0, 0);
    assert(none@ =~= Seq::<u8>::empty());
    assert(none@ + msg@ =~= msg@);
    sha256_cat(none, msg)
}

/// The backing block of `sha256_work`'s empty prefix.
const NO_PREFIX: [u8; 64] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

} // verus!
