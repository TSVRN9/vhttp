//! SipHash-2-4 (Aumasson and Bernstein, "SipHash: a fast short-input PRF", 2012) on a 16-byte message: the keyed PRF of
//! quic's reset-token index (design §9.4, `bind-siphash`; RFC 9000 §10.3.1 allows comparing tokens transformed by a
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

#[ct::secret(s)]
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

} // verus!
