//! SipHash-2-4 (Aumasson and Bernstein, "SipHash: a fast short-input PRF", 2012) on a 16-byte message: the keyed PRF of
//! quic's reset-token index (design §9.4, fill QR-2; RFC 9000 §10.3.1 allows comparing tokens transformed by a
//! keyed PRF). Spec and verified exec code; straight-line ARX, so no branch or index depends on the key or the message.
use vstd::prelude::*;

verus! {

/// Addition modulo 2^64.
pub open spec fn add64(a: u64, b: u64) -> u64 {
    ((a + b) % 0x1_0000_0000_0000_0000int) as u64
}

/// ROTL^n(x) for 0 < n < 64.
pub open spec fn rotl64(x: u64, n: u64) -> u64 {
    (x << n) | (x >> ((64 - n) as u64))
}

/// The little-endian word of `s[o..o + 8]` (the paper's `m_i`, and `k0`, `k1`).
pub open spec fn le64(s: Seq<u8>, o: int) -> u64 {
    (s[o] as u64) | ((s[o + 1] as u64) << 8u64) | ((s[o + 2] as u64) << 16u64) | ((s[o + 3] as u64) << 24u64) | ((s[o
        + 4] as u64) << 32u64) | ((s[o + 5] as u64) << 40u64) | ((s[o + 6] as u64) << 48u64) | ((s[o + 7] as u64)
        << 56u64)
}

/// The state `(v0, v1, v2, v3)`.
pub struct SipState {
    pub v0: u64,
    pub v1: u64,
    pub v2: u64,
    pub v3: u64,
}

/// One SipRound.
pub open spec fn sip_round(s: SipState) -> SipState {
    let v0 = add64(s.v0, s.v1);
    let v1 = rotl64(s.v1, 13) ^ v0;
    let v0 = rotl64(v0, 32);
    let v2 = add64(s.v2, s.v3);
    let v3 = rotl64(s.v3, 16) ^ v2;
    let v0 = add64(v0, v3);
    let v3 = rotl64(v3, 21) ^ v0;
    let v2 = add64(v2, v1);
    let v1 = rotl64(v1, 17) ^ v2;
    let v2 = rotl64(v2, 32);
    SipState { v0, v1, v2, v3 }
}

/// Compression of one message word `m` with c = 2 rounds.
pub open spec fn sip_absorb(s: SipState, m: u64) -> SipState {
    let t = sip_round(sip_round(SipState { v3: s.v3 ^ m, ..s }));
    SipState { v0: t.v0 ^ m, ..t }
}

/// SipHash-2-4 of the 16-byte message `m` under the 16-byte key `k`: initialization, two message words, the final
/// word `16 << 56` (the length byte, no tail bytes), then finalization with d = 4 rounds.
pub open spec fn siphash24_16_spec(k: Seq<u8>, m: Seq<u8>) -> u64 {
    let k0 = le64(k, 0);
    let k1 = le64(k, 8);
    let s = SipState {
        v0: k0 ^ 0x736f6d6570736575u64,
        v1: k1 ^ 0x646f72616e646f6du64,
        v2: k0 ^ 0x6c7967656e657261u64,
        v3: k1 ^ 0x7465646279746573u64,
    };
    let s = sip_absorb(sip_absorb(sip_absorb(s, le64(m, 0)), le64(m, 8)), 0x1000_0000_0000_0000u64);
    let s = SipState { v2: s.v2 ^ 0xffu64, ..s };
    let s = sip_round(sip_round(sip_round(sip_round(s))));
    s.v0 ^ s.v1 ^ s.v2 ^ s.v3
}

proof fn lemma_wrapping_add64(a: u64, b: u64)
    ensures
        vstd::wrapping::u64_specs::wrapping_add(a, b) == add64(a, b),
{
}

#[ct::secret(a, b)]
fn add64_exec(a: u64, b: u64) -> (r: u64)
    ensures
        r == add64(a, b),
{
    proof {
        lemma_wrapping_add64(a, b);
    }
    a.wrapping_add(b)
}

#[ct::secret(s)] #[ct::public(o)]
fn le64_exec(s: &[u8; 16], o: usize) -> (r: u64)
    requires
        o == 0 || o == 8,
    ensures
        r == le64(s@, o as int),
{
    (s[o] as u64) | ((s[o + 1] as u64) << 8u64) | ((s[o + 2] as u64) << 16u64) | ((s[o + 3] as u64) << 24u64) | ((s[o
        + 4] as u64) << 32u64) | ((s[o + 5] as u64) << 40u64) | ((s[o + 6] as u64) << 48u64) | ((s[o + 7] as u64)
        << 56u64)
}

#[ct::secret(s)]
fn sip_round_exec(s: SipState) -> (r: SipState)
    ensures
        r == sip_round(s),
{
    let v0 = add64_exec(s.v0, s.v1);
    let v1 = ((s.v1 << 13u64) | (s.v1 >> 51u64)) ^ v0;
    let v0 = (v0 << 32u64) | (v0 >> 32u64);
    let v2 = add64_exec(s.v2, s.v3);
    let v3 = ((s.v3 << 16u64) | (s.v3 >> 48u64)) ^ v2;
    let v0 = add64_exec(v0, v3);
    let v3 = ((v3 << 21u64) | (v3 >> 43u64)) ^ v0;
    let v2 = add64_exec(v2, v1);
    let v1 = ((v1 << 17u64) | (v1 >> 47u64)) ^ v2;
    let v2 = (v2 << 32u64) | (v2 >> 32u64);
    SipState { v0, v1, v2, v3 }
}

#[ct::secret(s, m)]
fn sip_absorb_exec(s: SipState, m: u64) -> (r: SipState)
    ensures
        r == sip_absorb(s, m),
{
    let t = sip_round_exec(sip_round_exec(SipState { v0: s.v0, v1: s.v1, v2: s.v2, v3: s.v3 ^ m }));
    SipState { v0: t.v0 ^ m, v1: t.v1, v2: t.v2, v3: t.v3 }
}

/// SipHash-2-4 of the 16-byte `m` under `key` (a CT root: straight-line, no secret-dependent branch or index).
#[ct::secret(key, m)]
#[inline(never)]
pub fn siphash24_16(key: &[u8; 16], m: &[u8; 16]) -> (r: u64)
    ensures
        r == siphash24_16_spec(key@, m@),
{
    let k0 = le64_exec(key, 0);
    let k1 = le64_exec(key, 8);
    let s = SipState {
        v0: k0 ^ 0x736f6d6570736575u64,
        v1: k1 ^ 0x646f72616e646f6du64,
        v2: k0 ^ 0x6c7967656e657261u64,
        v3: k1 ^ 0x7465646279746573u64,
    };
    let s = sip_absorb_exec(s, le64_exec(m, 0));
    let s = sip_absorb_exec(s, le64_exec(m, 8));
    let s = sip_absorb_exec(s, 0x1000_0000_0000_0000u64);
    let s = SipState { v0: s.v0, v1: s.v1, v2: s.v2 ^ 0xffu64, v3: s.v3 };
    let s = sip_round_exec(sip_round_exec(sip_round_exec(sip_round_exec(s))));
    s.v0 ^ s.v1 ^ s.v2 ^ s.v3
}

/// The domain tags of the two word masks (distinct from any use of the key on a token itself).
pub const TAG_W0: [u8; 16] = *b"quic-route-tok-0";

pub const TAG_W1: [u8; 16] = *b"quic-route-tok-1";

/// A reset token's key in quic's token index (design §9.4): its SipHash under the boot key, then its two
/// little-endian words each XORed with a mask that is the SipHash of a fixed tag under the same key. Injective in the
/// token (the words alone are), and nothing an index compares is a raw token byte.
pub open spec fn token_key_spec(key: Seq<u8>, t: Seq<u8>) -> (u64, u64, u64) {
    (
        siphash24_16_spec(key, t),
        le64(t, 0) ^ siphash24_16_spec(key, TAG_W0@),
        le64(t, 8) ^ siphash24_16_spec(key, TAG_W1@),
    )
}

proof fn bv_le64_inj(a0: u8, a1: u8, a2: u8, a3: u8, a4: u8, a5: u8, a6: u8, a7: u8, b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8, m: u64)
    by (bit_vector)
    requires
        ((a0 as u64) | ((a1 as u64) << 8u64) | ((a2 as u64) << 16u64) | ((a3 as u64) << 24u64) | ((a4 as u64) << 32u64)
            | ((a5 as u64) << 40u64) | ((a6 as u64) << 48u64) | ((a7 as u64) << 56u64)) ^ m == ((b0 as u64) | ((b1 as u64)
            << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((
        b6 as u64) << 48u64) | ((b7 as u64) << 56u64)) ^ m,
    ensures
        a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4 && a5 == b5 && a6 == b6 && a7 == b7,
{
}

/// Equal masked words at `o` mean equal bytes `o..o + 8`.
proof fn lemma_le64_inj(s1: Seq<u8>, s2: Seq<u8>, o: int, m: u64)
    requires
        0 <= o,
        o + 8 <= s1.len(),
        o + 8 <= s2.len(),
        le64(s1, o) ^ m == le64(s2, o) ^ m,
    ensures
        forall|i: int| o <= i < o + 8 ==> s1[i] == s2[i],
{
    bv_le64_inj(
        s1[o], s1[o + 1], s1[o + 2], s1[o + 3], s1[o + 4], s1[o + 5], s1[o + 6], s1[o + 7],
        s2[o], s2[o + 1], s2[o + 2], s2[o + 3], s2[o + 4], s2[o + 5], s2[o + 6], s2[o + 7], m,
    );
}

/// The token key determines the token (its two masked words already do).
pub proof fn lemma_token_key_inj(key: Seq<u8>, t1: Seq<u8>, t2: Seq<u8>)
    requires
        t1.len() == 16,
        t2.len() == 16,
        token_key_spec(key, t1).1 == token_key_spec(key, t2).1,
        token_key_spec(key, t1).2 == token_key_spec(key, t2).2,
    ensures
        t1 == t2,
{
    lemma_le64_inj(t1, t2, 0, siphash24_16_spec(key, TAG_W0@));
    lemma_le64_inj(t1, t2, 8, siphash24_16_spec(key, TAG_W1@));
    assert(t1 =~= t2);
}

/// `token_key_spec` (a CT root: straight-line, no secret-dependent branch or index).
#[ct::secret(key, t)]
#[inline(never)]
pub fn token_key(key: &[u8; 16], t: &[u8; 16]) -> (r: (u64, u64, u64))
    ensures
        r == token_key_spec(key@, t@),
{
    let m0 = siphash24_16(key, &TAG_W0);
    let m1 = siphash24_16(key, &TAG_W1);
    (siphash24_16(key, t), le64_exec(t, 0) ^ m0, le64_exec(t, 8) ^ m1)
}

} // verus!
