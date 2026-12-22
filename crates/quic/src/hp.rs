//! Header protection (RFC 9001 §5.4): a 5-byte AES-ECB mask over a 16-byte ciphertext sample
//! (§5.4.2, §5.4.3), applied to the first byte and the packet number as in Figure 6.
//!
//! Timing (RFC 9001 §9.5), constant time in style: no branch, loop count or index in `hp_mask`,
//! `apply_hp` or `remove_hp` depends on the key, the mask, the packet number or its length.
//! Both always read and write all 4 candidate packet number bytes, each XORed with its mask byte
//! under a select mask (0xff or 0) computed arithmetically from the 2-bit length field; the
//! first byte's mask (0x0f long, 0x1f short) is computed from the header form bit, which is not
//! protected. Not met, a known gap: this is style only. Nothing checks quic at the MIR or binary
//! level, so the compiler may still emit a branch; and the AEAD work that follows depends on the
//! payload length, which is the packet length minus the packet number length.
use byteq::budget::{tick, Budget};
use crypto::aes::*;
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};

#[allow(unused_imports)]
use crate::header::*;

verus! {

// =============================================================================
// RFC 9001 transcription
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.2
//# sample_offset = pn_offset + 4
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.2
//# sample = packet[sample_offset..sample_offset+sample_length]
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.3
//# This algorithm samples 16 bytes from the packet ciphertext.
/// The 16 ciphertext bytes from 4 bytes after the start of the Packet Number field.
pub open spec fn rfc_sample(pkt: Seq<u8>, pn_offset: nat) -> Seq<u8> {
    pkt.subrange(pn_offset + 4int, pn_offset + 20int)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.1
//# Before a TLS cipher suite can be used with QUIC, a header protection
//# algorithm MUST be specified for the AEAD used with that cipher suite.
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.1
//# The output of this algorithm is a 5-byte mask that is applied to the
//# protected header fields using exclusive OR.
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.3
//# header_protection(hp_key, sample):
//# mask = AES-ECB(hp_key, sample)
/// AES-128 header protection (§5.4.3), the one for AEAD_AES_128_GCM, our only AEAD.
pub open spec fn rfc_hp_mask(hp: Seq<u8>, sample: Seq<u8>) -> Seq<u8> {
    spec_aes128_encrypt(hp, sample).take(5)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.1
//# if (packet[0] & 0x80) == 0x80:
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.1
//# packet[0] ^= mask[0] & 0x0f
//# else:
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.1
//# packet[0] ^= mask[0] & 0x1f
/// Figure 6's first-byte step: the 4 low bits of a long header, the 5 low bits of a short one.
pub open spec fn hp_first_byte(b: u8, m: u8) -> u8 {
    if b & 0x80u8 == 0x80u8 {
        b ^ (m & 0x0fu8)
    } else {
        b ^ (m & 0x1fu8)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.1
//# packet[pn_offset:pn_offset+pn_length] ^= mask[1:1+pn_length]
/// `pkt` with byte 0 replaced by `b0` and the `n` bytes from `o` XORed with `mask[1..1 + n]`.
pub open spec fn hp_xor(pkt: Seq<u8>, o: nat, mask: Seq<u8>, b0: u8, n: nat) -> Seq<u8> {
    Seq::new(
        pkt.len(),
        |i: int|
            if i == 0 {
                b0
            } else if o <= i < o + n {
                pkt[i] ^ mask[i - o + 1]
            } else {
                pkt[i]
            },
    )
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.1
//# pn_length = (packet[0] & 0x03) + 1
/// Figure 6: the packet number length is read from byte 0 before it is masked.
/// `spec_pn_len(b)` is `(b & 0x03) + 1`.
pub open spec fn rfc_hp_apply(pkt: Seq<u8>, pn_offset: nat, mask: Seq<u8>) -> Seq<u8> {
    hp_xor(pkt, pn_offset, mask, hp_first_byte(pkt[0], mask[0]), spec_pn_len(pkt[0]) as nat)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.1
//# Removing header protection only differs in the order in which the
//# packet number length (pn_length) is determined
/// Figure 6 for removal: the packet number length is read from byte 0 after it is unmasked.
pub open spec fn rfc_hp_remove(pkt: Seq<u8>, pn_offset: nat, mask: Seq<u8>) -> Seq<u8> {
    let b0 = hp_first_byte(pkt[0], mask[0]);
    hp_xor(pkt, pn_offset, mask, b0, spec_pn_len(b0) as nat)
}

// =============================================================================
// Proofs
// =============================================================================

proof fn bv_first_byte(b: u8, m: u8)
    by (bit_vector)
    ensures
        (b ^ (m & 0x0fu8)) & 0x80u8 == b & 0x80u8,
        (b ^ (m & 0x1fu8)) & 0x80u8 == b & 0x80u8,
        (b ^ (m & 0x0fu8)) ^ (m & 0x0fu8) == b,
        (b ^ (m & 0x1fu8)) ^ (m & 0x1fu8) == b,
        (b ^ (m & 0x0fu8)) & 0xf0u8 == b & 0xf0u8,
        (b ^ (m & 0x1fu8)) & 0xe0u8 == b & 0xe0u8,
{
}

proof fn bv_xor_twice(x: u8, y: u8)
    by (bit_vector)
    ensures
        (x ^ y) ^ y == x,
{
}

proof fn bv_pn_len(b: u8)
    by (bit_vector)
    ensures
        (b & 3u8) < 4u8,
{
}

/// Removing protection with the same mask gives the packet back: the first-byte step keeps
/// 0x80 (so removal takes the same branch) and is an involution, so removal reads the same
/// packet number length, and XOR with the same mask bytes undoes itself.
pub proof fn lemma_hp_roundtrip(pkt: Seq<u8>, pn_offset: nat, mask: Seq<u8>)
    requires
        pn_offset >= 1,
        pn_offset + 4 <= pkt.len(),
        mask.len() == 5,
    ensures
        rfc_hp_remove(rfc_hp_apply(pkt, pn_offset, mask), pn_offset, mask) == pkt,
{
    let a = rfc_hp_apply(pkt, pn_offset, mask);
    bv_first_byte(pkt[0], mask[0]);
    bv_pn_len(pkt[0]);
    assert(hp_first_byte(a[0], mask[0]) == pkt[0]);
    let n = spec_pn_len(pkt[0]) as nat;
    assert forall|i: int| pn_offset <= i < pn_offset + n implies (#[trigger] a[i]) ^ mask[i
        - pn_offset + 1] == pkt[i] by {
        bv_xor_twice(pkt[i], mask[i - pn_offset + 1]);
    }
    assert(rfc_hp_remove(a, pn_offset, mask) =~= pkt);
}

/// What `rfc_hp_apply` keeps: the length, the bits of byte 0 that header protection does not
/// cover (0xf0 for a long header, 0xe0 for a short one), every byte outside byte 0 and the
/// 4 bytes from `pn_offset`, and hence the sample. `rfc_header` reads only those.
pub proof fn lemma_hp_frame(pkt: Seq<u8>, pn_offset: nat, mask: Seq<u8>)
    requires
        pn_offset >= 1,
        pn_offset + 4 <= pkt.len(),
        mask.len() == 5,
    ensures
        rfc_hp_apply(pkt, pn_offset, mask).len() == pkt.len(),
        pkt[0] & 0x80u8 == 0x80u8 ==> rfc_hp_apply(pkt, pn_offset, mask)[0] & 0xf0u8 == pkt[0]
            & 0xf0u8,
        pkt[0] & 0x80u8 != 0x80u8 ==> rfc_hp_apply(pkt, pn_offset, mask)[0] & 0xe0u8 == pkt[0]
            & 0xe0u8,
        forall|i: int|
            0 < i < pkt.len() && !(pn_offset <= i < pn_offset + 4) ==> #[trigger] rfc_hp_apply(
                pkt,
                pn_offset,
                mask,
            )[i] == pkt[i],
        rfc_hp_apply(pkt, pn_offset, mask).subrange(1, pn_offset as int) == pkt.subrange(
            1,
            pn_offset as int,
        ),
        pn_offset + 20 <= pkt.len() ==> rfc_sample(rfc_hp_apply(pkt, pn_offset, mask), pn_offset)
            == rfc_sample(pkt, pn_offset),
{
    let a = rfc_hp_apply(pkt, pn_offset, mask);
    bv_first_byte(pkt[0], mask[0]);
    bv_pn_len(pkt[0]);
    assert(a.subrange(1, pn_offset as int) =~= pkt.subrange(1, pn_offset as int));
    if pn_offset + 20 <= pkt.len() {
        assert(rfc_sample(a, pn_offset) =~= rfc_sample(pkt, pn_offset));
    }
}

// =============================================================================
// Exec
// =============================================================================

/// The §5.4.3 mask: the first 5 bytes of AES-128 over the sample.
#[ct::secret(hp, sample)]
pub fn hp_mask(hp: &[u8; 16], sample: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (m: ([u8; 5], Ghost<nat>))
    requires
        old(bud).n() >= 36289,
        sample@.len() == 16,
    ensures
        m.0@ == rfc_hp_mask(hp@, sample@),
        // one AES block (crypto's work units, AEAD-R2)
        m.1@ <= 36289,
        final(bud).n() == old(bud).n() - m.1@,
{
    hide(spec_aes128_encrypt);
    let (r, w) = aes128_encrypt_block_work(hp.as_slice(), sample, Tracked(bud));
    let m = [r[0], r[1], r[2], r[3], r[4]];
    assert(m@ =~= r@.take(5));
    (m, w)
}

proof fn bv_first_byte_ct(b: u8, m: u8)
    by (bit_vector)
    ensures
        b & 0x80u8 == 0x80u8 ==> b ^ (m & (0x1fu8 ^ ((b >> 7u8) << 4u8))) == b ^ (m & 0x0fu8),
        b & 0x80u8 != 0x80u8 ==> b ^ (m & (0x1fu8 ^ ((b >> 7u8) << 4u8))) == b ^ (m & 0x1fu8),
{
}

proof fn bv_select(x: u8, y: u8)
    by (bit_vector)
    ensures
        x ^ (y & 0xffu8) == x ^ y,
        x ^ (y & 0u8) == x,
{
}

/// `hp_first_byte` without a branch: the low-bit mask is 0x1f, less 0x10 when the header form
/// bit is set.
#[ct::secret(b, m)]
fn first_byte(b: u8, m: u8) -> (r: u8)
    ensures
        r == hp_first_byte(b, m),
{
    proof {
        bv_first_byte_ct(b, m);
    }
    b ^ (m & (0x1f ^ ((b >> 7) << 4)))
}

/// `hp_xor` in place over the packet that starts at `start`, with packet number length `p + 1`.
/// All 4 candidate bytes are rewritten, one after the other; byte `j` takes `m[1 + j]` under the select mask
/// `((p + 8 - j) >> 3) * 255`, which is 0xff for `j <= p` and 0 otherwise. The 4 bytes exist
/// because every caller has the 20-byte sample from `o + 4`.
#[ct::secret(buf, m, b0, p)] #[ct::public(start, o)]
fn xor_header(buf: &mut Vec<u8>, start: usize, o: usize, m: &[u8; 5], b0: u8, p: u8)
    requires
        o >= 1,
        p < 4,
        start + o + 4 <= old(buf)@.len(),
    ensures
        final(buf)@ == old(buf)@.take(start as int) + hp_xor(
            old(buf)@.skip(start as int),
            o as nat,
            m@,
            b0,
            p as nat + 1,
        ),
{
    let ghost b = buf@;
    let _len = buf.len();
    buf.set(start, b0);
    let k = start + o;
    // byte `j`'s select mask, from `p` alone
    let (t0, t1, t2, t3) = (p + 8, p + 7, p + 6, p + 5);
    proof {
        assert(t0 >> 3u8 == t0 / 8 && t1 >> 3u8 == t1 / 8 && t2 >> 3u8 == t2 / 8 && t3 >> 3u8 == t3 / 8) by (bit_vector);
    }
    let s0 = (t0 >> 3) * 255;
    let s1 = (t1 >> 3) * 255;
    let s2 = (t2 >> 3) * 255;
    let s3 = (t3 >> 3) * 255;
    let bs = buf.as_slice();
    let x = [bs[k], bs[k + 1], bs[k + 2], bs[k + 3]];
    proof {
        bv_select(x[0], m[1]);
        bv_select(x[1], m[2]);
        bv_select(x[2], m[3]);
        bv_select(x[3], m[4]);
    }
    buf.set(k, x[0] ^ (m[1] & s0));
    buf.set(k + 1, x[1] ^ (m[2] & s1));
    buf.set(k + 2, x[2] ^ (m[3] & s2));
    buf.set(k + 3, x[3] ^ (m[4] & s3));
    assert(buf@ =~= b.take(start as int) + hp_xor(b.skip(start as int), o as nat, m@, b0, p as nat + 1));
}

/// Figure 6 in place on the packet that starts at `buf[start]`, whose Packet Number field
/// starts `pn_offset` bytes in.
#[ct::secret(buf, hp)] #[ct::public(start, pn_offset)]
pub fn apply_hp(buf: &mut Vec<u8>, start: usize, pn_offset: usize, hp: &[u8; 16], Tracked(bud): Tracked<&mut Budget>) -> (w: Ghost<nat>)
    requires
        old(bud).n() >= 36289,
        pn_offset >= 1,
        start + pn_offset + 20 <= old(buf)@.len(),
    ensures
        final(buf)@ == old(buf)@.take(start as int) + rfc_hp_apply(
            old(buf)@.skip(start as int),
            pn_offset as nat,
            rfc_hp_mask(hp@, rfc_sample(old(buf)@.skip(start as int), pn_offset as nat)),
        ),
        // the mask; xor_header is straight-line (AEAD-R5)
        w@ <= 36289,
        final(bud).n() == old(bud).n() - w@,
{
    hide(spec_aes128_encrypt);
    let ghost w = buf@.skip(start as int);
    let _len = buf.len();
    let s = start + pn_offset + 4;
    let (m, wm) = hp_mask(hp, slice_subrange(buf.as_slice(), s, s + 16), Tracked(bud));
    assert(buf@.subrange(s as int, s + 16) =~= rfc_sample(w, pn_offset as nat));
    let b = buf.as_slice()[start];
    proof {
        bv_pn_len(b);
    }
    xor_header(buf, start, pn_offset, &m, first_byte(b, m[0]), b & 3);
    wm
}

/// Figure 6 for removal, on a copy of the packet.
#[ct::secret(hp)] #[ct::public(pkt, pn_offset)]
pub fn remove_hp(pkt: &[u8], pn_offset: usize, hp: &[u8; 16], Tracked(bud): Tracked<&mut Budget>) -> (u: (Vec<u8>, Ghost<nat>))
    requires
        old(bud).n() >= 36289 + pkt@.len() + 1,
        pn_offset >= 1,
        pn_offset + 20 <= pkt@.len(),
    ensures
        // the mask and the copy of the packet (n + 1, AEAD-R2)
        u.1@ <= 36289 + pkt@.len() + 1,
        final(bud).n() == old(bud).n() - u.1@,
        u.0@ == rfc_hp_remove(
            pkt@,
            pn_offset as nat,
            rfc_hp_mask(hp@, rfc_sample(pkt@, pn_offset as nat)),
        ),
{
    hide(spec_aes128_encrypt);
    let len = pkt.len();
    let s = pn_offset + 4;
    let (m, Ghost(wm)) = hp_mask(hp, slice_subrange(pkt, s, s + 16), Tracked(bud));
    let b0 = first_byte(pkt[0], m[0]);
    proof {
        bv_pn_len(b0);
    }
    let mut u = slice_to_vec(pkt);
    tick(Tracked(bud), len as u64);
    tick(Tracked(bud), 1);
    xor_header(&mut u, 0, pn_offset, &m, b0, b0 & 3);
    let ghost n = (b0 & 3u8) as nat + 1;
    assert(pkt@.skip(0) =~= pkt@);
    assert(pkt@.take(0) + hp_xor(pkt@, pn_offset as nat, m@, b0, n) =~= hp_xor(
        pkt@,
        pn_offset as nat,
        m@,
        b0,
        n,
    ));
    (u, Ghost(wm + pkt@.len() + 1))
}

} // verus!
