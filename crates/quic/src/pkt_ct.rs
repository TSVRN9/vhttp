//! The CT roots of packet protection (RFC 9001 §9.5; tools/ct-driver/manifest-parsers.txt). On receipt, `open_ct`
//! removes header protection, recovers the packet number and removes packet protection together; on send,
//! `seal_ct` builds the packet number field and the padded payload, seals and applies header protection. In both,
//! the packet number and its length are secret: every candidate length is worked at public bounds and the true one
//! selected under masks (`pn::pick4`, `crypto::gcm_sel`), so no branch, index, length or loop count depends on them.
//! `protect::protect` and `protect::open_one` are the thin wrappers the rest of quic calls.
#[allow(unused_imports)]
use crypto::aes::*;
#[allow(unused_imports)]
use crypto::bytes::*;
use crypto::gcm::*;
use crypto::gcm_sel::*;
use byteq::wipe::*;
use vstd::prelude::*;
use byteq::budget::Room;
use byteq::room::zeros_in;
use vstd::slice::slice_subrange;

use crate::aead::*;
use crate::codes::*;
use crate::header::*;
use crate::hp::*;
use crate::pn::*;

verus! {

/// `hdr` with the packet number length bits `n - 1` set in its first byte (whose low 2 bits were 0).
pub open spec fn hdr_pn_len(hdr: Seq<u8>, n: nat) -> Seq<u8> {
    hdr.update(0, hdr[0] | ((n - 1) as u8))
}

/// The packet `seal_ct` makes: header `hdr` (through the byte before the Packet Number field) with packet number
/// length `n`, then the packet number `pn` in `n` bytes, then `frames` padded with zero bytes to the total length
/// `t` after AEAD (§5.3, the header as associated data), then header protection (§5.4.1).
pub open spec fn rfc_seal_ct(k: SpecKeys, pn: u64, n: nat, hdr: Seq<u8>, frames: Seq<u8>, t: nat) -> Seq<u8> {
    let o = hdr.len();
    let h = hdr_pn_len(hdr, n) + pn_be(pn, n);
    let p = frames + zeros((t - 16 - o - n - frames.len()) as nat);
    let w = h + spec_gcm_seal(k.key, rfc_nonce(k.iv, pn), h, p);
    rfc_hp_apply(w, o, rfc_hp_mask(k.hp, rfc_sample(w, o)))
}

/// What `open_ct` computes on the packet `pkt` whose Packet Number field starts at `o`: HP removal (Figure 6),
/// packet number recovery (RFC 9000 Appendix A.3), AEAD with the unprotected header as associated data. `None`
/// when AEAD fails; otherwise the packet number, the unprotected first byte and the plaintext.
pub open spec fn rfc_open_ct(pkt: Seq<u8>, o: nat, k: SpecKeys, largest: Option<u64>) -> Option<(u64, u8, Seq<u8>)> {
    let u = rfc_hp_remove(pkt, o, rfc_hp_mask(k.hp, rfc_sample(pkt, o)));
    let n = spec_pn_len(u[0]) as nat;
    let e = (o + n) as int;
    let pn = rfc_decode_pn(largest, be_val(u.subrange(o as int, e)) as u64, 8 * n) as u64;
    match spec_gcm_open(k.key, rfc_nonce(k.iv, pn), u.take(e), u.subrange(e, pkt.len() as int)) {
        None => None,
        Some(pt) => Some((pn, u[0], pt)),
    }
}

proof fn bv_pn_bytes(v: u64)
    by (bit_vector)
    ensures
        ((v >> 24u64) & 0xffu64) as u8 == ((v / 0x100_0000u64) % 256u64) as u8,
        ((v >> 16u64) & 0xffu64) as u8 == ((v / 0x1_0000u64) % 256u64) as u8,
        ((v >> 8u64) & 0xffu64) as u8 == ((v / 0x100u64) % 256u64) as u8,
        (v & 0xffu64) as u8 == (v % 256u64) as u8,
{
}

/// The low 4 bytes of `v`, big-endian, end in its `n`-byte packet number encoding.
proof fn lemma_pn_be_tail(v: u64, q: Seq<u8>, n: nat)
    requires
        1 <= n <= 4,
        q == seq![
            ((v >> 24u64) & 0xffu64) as u8,
            ((v >> 16u64) & 0xffu64) as u8,
            ((v >> 8u64) & 0xffu64) as u8,
            (v & 0xffu64) as u8,
        ],
    ensures
        pn_be(v, n) == q.subrange(4 - n, 4),
{
    reveal_with_fuel(pn_be, 5);
    bv_pn_bytes(v);
    assert(v / 256 / 256 == v / 0x1_0000) by (nonlinear_arith);
    assert(v / 256 / 256 / 256 == v / 0x100_0000) by (nonlinear_arith);
    assert(pn_be(v, n) =~= q.subrange(4 - n, 4));
}

/// The byte at `j` of the packet number field and padded payload for packet number length `c`: packet number byte
/// `j` (of the low 4 bytes `q`), then the frames, then zeros.
pub open spec fn region_at(q: Seq<u8>, c: int, f: Seq<u8>, j: int) -> u8 {
    if j < c {
        q[4 - c + j]
    } else if j - c < f.len() {
        f[j - c]
    } else {
        0u8
    }
}

/// `seal_ct`'s work for a `t`-byte packet (AEAD-R2 units): one per byte written before the tag, the AEAD over those
/// bytes (`aes128_gcm_seal_sel`) and the header protection mask; the nonce's and the header XOR's fixed loops are
/// straight-line (AEAD-R5).
pub open spec fn c_seal_ct(t: nat) -> nat {
    1301 * t + 240000
}

/// `open_ct`'s work for an `n`-byte packet: the copy header protection removal makes, the mask and the AEAD.
pub open spec fn c_open_ct(n: nat) -> nat {
    1301 * n + 240000
}

/// RFC 9001 §5.3, §5.4.1, §9.5 on send (a CT root): the packet `rfc_seal_ct` describes, `t` bytes. The packet
/// number field, the split between associated data and plaintext and the padding count all depend on `pn_len`;
/// each is selected under masks among the four candidate lengths, so only `t`, the header and the frames' length
/// shape the work.
#[verifier::spinoff_prover]
#[ct::secret(k, pn, pn_len, frames)] #[ct::public(hdr, t)]
pub fn seal_ct(k: &PacketKeys, pn: u64, pn_len: u8, hdr: &[u8], frames: &[u8], t: usize, Tracked(rm): Tracked<&mut Room>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        old(rm).bytes() >= 4 * t,
        1 <= pn_len <= 4,
        pn <= PN_MAX,
        1 <= hdr@.len(),
        hdr@[0] & 3 == 0,
        hdr@.len() + 20 <= t <= MAX_UDP_PAYLOAD,
        hdr@.len() + pn_len + frames@.len() + 16 <= t,
    ensures
        final(rm).bytes() >= old(rm).bytes() - (4 * t),
        r.0@ == rfc_seal_ct(k@, pn, pn_len as nat, hdr@, frames@, t as nat),
        r.0@.len() == t,
        r.1@ <= c_seal_ct(t as nat),
{
    hide(spec_aes128_encrypt);
    hide(spec_gcm_seal);
    hide(rfc_hp_apply);
    hide(rfc_hp_mask);
    hide(rfc_nonce);
    let o = hdr.len();
    let l = t - 16 - o;
    let fl = frames.len();
    let d = pn_len - 1;
    let q = [
        ((pn >> 24u64) & 0xffu64) as u8,
        ((pn >> 16u64) & 0xffu64) as u8,
        ((pn >> 8u64) & 0xffu64) as u8,
        (pn & 0xffu64) as u8,
    ];
    let ghost n = pn_len as nat;
    let ghost hd = hdr_pn_len(hdr@, n);
    // the header, its first byte with the packet number length bits
    let mut w: Vec<u8> = zeros_in(t - 16, Tracked(rm));
    w.set(0, hdr[0] | d);
    let mut i: usize = 1;
    while i < o
        invariant
            1 <= o == hdr@.len(),
            1 <= pn_len <= 4,
            d == pn_len - 1,
            n == pn_len as nat,
            hd == hdr_pn_len(hdr@, n),
            1 <= i <= o,
            o + 20 <= t <= MAX_UDP_PAYLOAD,
            w@.len() == t - 16,
            w@.take(i as int) == hd.take(i as int),
        decreases o - i,
    {
        w.set(i, hdr[i]);
        i += 1;
        assert(w@.take(i as int) =~= hd.take(i as int));
    }
    // the packet number field, the frames and the padding, under masks among the four candidate lengths
    let mut j: usize = 0;
    while j < l
        invariant
            1 <= o == hdr@.len(),
            o + 20 <= t <= MAX_UDP_PAYLOAD,
            l == t - 16 - o,
            fl == frames@.len(),
            1 <= pn_len <= 4,
            j <= l,
            w@.len() == t - 16,
            w@.take(o as int) == hd,
            forall|x: int| 0 <= x < j ==> #[trigger] w@[o + x] == region_at(q@, pn_len as int, frames@, x),
        decreases l - j,
    {
        let a1 = if j < 1 { q[3] } else if j - 1 < fl { frames[j - 1] } else { 0u8 };
        let a2 = if j < 2 { q[2 + j] } else if j - 2 < fl { frames[j - 2] } else { 0u8 };
        let a3 = if j < 3 { q[1 + j] } else if j - 3 < fl { frames[j - 3] } else { 0u8 };
        let a4 = if j < 4 { q[j] } else if j - 4 < fl { frames[j - 4] } else { 0u8 };
        let b = pick4(pn_len, a1 as u64, a2 as u64, a3 as u64, a4 as u64) as u8;
        let ghost w0 = w@;
        w.set(o + j, b);
        proof {
            assert(w@.take(o as int) =~= w0.take(o as int));
            assert(w@[o + j] == region_at(q@, pn_len as int, frames@, j as int));
        }
        j += 1;
    }
    let ghost h = hd + pn_be(pn, n);
    let ghost p = frames@ + zeros((t - 16 - o - n - fl) as nat);
    proof {
        assert(q@ =~= seq![
            ((pn >> 24u64) & 0xffu64) as u8,
            ((pn >> 16u64) & 0xffu64) as u8,
            ((pn >> 8u64) & 0xffu64) as u8,
            (pn & 0xffu64) as u8,
        ]);
        lemma_pn_be_tail(pn, q@, n);
        assert(w@.take(o + n) =~= h) by {
            assert forall|x: int| 0 <= x < o + n implies #[trigger] w@.take(o + n)[x] == h[x] by {
                if x >= o {
                    assert(w@[o + (x - o)] == region_at(q@, pn_len as int, frames@, x - o));
                } else {
                    assert(w@.take(o as int)[x] == hd[x]);
                }
            }
        }
        assert(w@.skip(o + n) =~= p) by {
            assert forall|x: int| 0 <= x < p.len() implies #[trigger] w@.skip(o + n)[x] == p[x] by {
                assert(w@[o + (n + x)] == region_at(q@, pn_len as int, frames@, n + x));
            }
        }
    }
    let nn = nonce(&k.iv, pn);
    let (mut r, Ghost(ws)) = aes128_gcm_seal_sel(k.key.as_slice(), nn.as_slice(), w.as_slice(), o, d, Tracked(rm));
    let ghost wv = h + spec_gcm_seal(k.key@, rfc_nonce(k.iv@, pn), h, p);
    proof {
        assert(r@ == wv);
    }
    let Ghost(wh) = apply_hp(&mut r, 0, o, &k.hp);
    proof {
        reveal(rfc_hp_apply);
        assert(rfc_hp_apply(wv, o as nat, rfc_hp_mask(k.hp@, rfc_sample(wv, o as nat))).len() == wv.len());
        assert(r@.take(0) + rfc_hp_apply(wv.skip(0), o as nat, rfc_hp_mask(k.hp@, rfc_sample(wv.skip(0), o as nat)))
            =~= r@);
        assert(wv.skip(0) =~= wv);
    }
    // the allocation, then one iteration per byte of w (t - 16)
    (r, Ghost((t - 15) as nat + ws + wh))
}

/// The plaintext is no longer than its packet.
pub proof fn lemma_open_ct_len(pkt: Seq<u8>, o: nat, k: SpecKeys, largest: Option<u64>)
    requires
        1 <= o,
        o + 20 <= pkt.len(),
    ensures
        rfc_open_ct(pkt, o, k, largest) matches Some((_, _, pt)) ==> pt.len() <= pkt.len(),
{
    hide(rfc_decode_pn);
    hide(rfc_nonce);
    let u = rfc_hp_remove(pkt, o, rfc_hp_mask(k.hp, rfc_sample(pkt, o)));
    let b0 = u[0];
    assert(b0 & 3u8 <= 3) by (bit_vector);
    let n = spec_pn_len(b0) as nat;
    let e = (o + n) as int;
    let pn = rfc_decode_pn(largest, be_val(u.subrange(o as int, e)) as u64, 8 * n) as u64;
    let ct = u.subrange(e, pkt.len() as int);
    assert(u.len() == pkt.len() && n <= 4);
    lemma_gctr_len(k.key, inc32(gcm_j0(rfc_nonce(k.iv, pn))), ct.subrange(0, ct.len() - 16));
}

/// RFC 9001 §5.4.2, §5.3, §9.5 on receipt (a CT root): `rfc_open_ct`, with the plaintext followed by `pn_len - 1`
/// zero bytes so its length (the packet's minus `o + 17`) is public. HP removal touches all 4 candidate packet number
/// bytes, the packet number is read and decoded under masks, and the AEAD's split is selected
/// (`aes128_gcm_open_sel`), so nothing before the tag compare's accept/reject depends on the packet number or its
/// length.
#[verifier::spinoff_prover]
#[ct::secret(k)] #[ct::public(pkt, o, largest)]
pub fn open_ct(pkt: &[u8], o: usize, k: &PacketKeys, largest: Option<u64>, Tracked(rm): Tracked<&mut Room>) -> (r: (Option<(u64, u8, Vec<u8>)>, Ghost<nat>))
    requires
        old(rm).bytes() >= 4 * pkt@.len(),
        o >= 1,
        o + 20 <= pkt@.len() <= MAX_UDP_PAYLOAD,
        largest matches Some(l) ==> l < PN_MAX,
    ensures
        final(rm).bytes() >= old(rm).bytes() - (4 * pkt@.len()),
        match rfc_open_ct(pkt@, o as nat, k@, largest) {
            None => r.0 is None,
            Some((pn, b0, pt)) => r.0 matches Some((p, b, v)) && p == pn && b == b0 && v@ == pt + zeros(
                (spec_pn_len(b0) - 1) as nat,
            ),
        },
        r.1@ <= c_open_ct(pkt@.len()),
{
    hide(spec_aes128_encrypt);
    hide(spec_gcm_open);
    hide(rfc_decode_pn);
    hide(rfc_nonce);
    let (u, Ghost(wu)) = remove_hp(pkt, o, &k.hp, Tracked(rm));
    let us = u.as_slice();
    let ghost uv = u@;
    assert(uv.len() == pkt@.len());
    let b0 = us[0];
    let d = b0 & 3;
    proof {
        assert(b0 & 3u8 <= 3) by (bit_vector);
        assert(((b0 & 3u8) + 1) as u8 == spec_pn_len(b0));
    }
    let n = d + 1;
    let t = read_pn_masked(slice_subrange(us, o, o + 4), n);
    assert(us@.subrange(o as int, o + 4).take(n as int) =~= uv.subrange(o as int, o + n));
    let pn = decode_pn(largest, t, n);
    let nn = nonce(&k.iv, pn);
    let (res, Ghost(wa)) = aes128_gcm_open_sel(k.key.as_slice(), nn.as_slice(), us, o, d, Tracked(rm));
    let ghost work = wu + wa;
    proof {
        assert(uv.skip(o + 1 + d) =~= uv.subrange(o + n, pkt@.len() as int));
    }
    match res {
        None => (None, Ghost(work)),
        Some(v) => (Some((pn, b0, v)), Ghost(work)),
    }
}

/// `select_ct`'s work for an `n`-byte packet: header protection's mask and the copy its removal makes, and the 28 bytes
/// selected.
pub open spec fn c_select_ct(n: nat) -> nat {
    n + 36320
}

/// Which keys `select_ct` returns: 0 the current phase's, 1 the next phase's, 2 the previous ones.
pub open spec fn rfc_select_ct(bit: bool, pn: u64, phase: bool, prev: Option<SpecKeys>, first: Option<u64>) -> u8 {
    if bit == phase {
        0
    } else if prev is Some && (first matches Some(f) ==> pn < f) {
        2
    } else {
        1
    }
}

proof fn bv_lt_any(a: u64, b: u64)
    by (bit_vector)
    ensures
        ((!a & b) | ((!a | b) & a.wrapping_sub(b))) >> 63u64 == (if a < b { 1u64 } else { 0u64 }),
{
}

/// 1 when `a < b`, else 0, without a branch, for any `a` and `b`: the borrow out of `a - b`.
#[ct::secret(a, b)]
fn lt_any(a: u64, b: u64) -> (r: u64)
    ensures
        r == if a < b { 1u64 } else { 0u64 },
{
    let d = a.wrapping_sub(b);
    proof {
        bv_lt_any(a, b);
    }
    ((!a & b) | ((!a | b) & d)) >> 63
}

/// All ones for 1, zero for 0.
#[inline]
#[ct::secret(x)]
fn byte_mask(x: u8) -> (r: u8)
    requires
        x <= 1,
    ensures
        r == if x == 1 { 0xffu8 } else { 0u8 },
{
    assert(0u64.wrapping_sub(1) as u8 == 0xffu8 && 0u64.wrapping_sub(0) as u8 == 0u8) by (bit_vector);
    0u64.wrapping_sub(x as u64) as u8
}

proof fn bv_pick3(a: u8, b: u8, c: u8)
    by (bit_vector)
    ensures
        (a & 0xffu8) | (b & 0u8) | (c & 0u8) == a,
        (a & 0u8) | (b & 0xffu8) | (c & 0u8) == b,
        (a & 0u8) | (b & 0u8) | (c & 0xffu8) == c,
{
}

proof fn bv_phase(b0: u8, p: u8)
    by (bit_vector)
    requires
        p <= 1,
    ensures
        ((b0 >> 2u8) & 1u8) ^ p <= 1,
        (((b0 >> 2u8) & 1u8) ^ p == 0) == ((b0 & 4u8 != 0) == (p == 1)),
{
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.3
//# Endpoints responding to an apparent key update MUST NOT generate a
//# timing side-channel signal that might indicate that the Key Phase bit
//# was invalid (see Section 9.5).
/// The receive keys a 1-RTT packet is opened with (a CT root): the Key Phase bit and the packet number, both under header
/// protection, name the current (`cur`), the next (`next`) or the previous keys (`prev`, read only when `has_prev`; some
/// key otherwise). All three are read and one is kept under masks, so nothing before the packet's authentication depends on
/// the bit or on the number. The header protection key is the current one in every case. `first` is the first number opened
/// in this phase, when `has_first`.
#[verifier::spinoff_prover]
#[ct::secret(cur, next, prev, phase, first)] #[ct::public(pkt, o, largest, has_prev, has_first)]
pub fn select_ct(
    pkt: &[u8],
    o: usize,
    largest: Option<u64>,
    cur: &PacketKeys,
    next: &PacketKeys,
    prev: &PacketKeys,
    has_prev: bool,
    phase: bool,
    first: u64,
    has_first: bool,
    Tracked(rm): Tracked<&mut Room>,
) -> (r: (u8, PacketKeys, Ghost<nat>))
    requires
        old(rm).bytes() >= pkt@.len(),
        o >= 1,
        o + 20 <= pkt@.len() <= MAX_UDP_PAYLOAD,
        largest matches Some(l) ==> l < PN_MAX,
    ensures
        final(rm).bytes() == old(rm).bytes() - pkt@.len(),
        ({
            let u = rfc_hp_remove(pkt@, o as nat, rfc_hp_mask(cur@.hp, rfc_sample(pkt@, o as nat)));
            let n = spec_pn_len(u[0]) as nat;
            let pn = rfc_decode_pn(largest, be_val(u.subrange(o as int, (o + n) as int)) as u64, 8 * n) as u64;
            r.0 == rfc_select_ct(u[0] & 4u8 != 0, pn, phase, if has_prev { Some(prev@) } else { None }, if has_first {
                Some(first)
            } else {
                None
            })
        }),
        ({
            let k = if r.0 == 0 { cur@ } else if r.0 == 1 { next@ } else { prev@ };
            r.1@ == SpecKeys { key: k.key, iv: k.iv, hp: cur@.hp }
        }),
        r.2@ <= c_select_ct(pkt@.len()),
{
    hide(spec_aes128_encrypt);
    hide(rfc_decode_pn);
    let (u, Ghost(wu)) = remove_hp(pkt, o, &cur.hp, Tracked(rm));
    let us = u.as_slice();
    let ghost uv = u@;
    assert(uv.len() == pkt@.len());
    let b0 = us[0];
    let d = b0 & 3;
    proof {
        assert(b0 & 3u8 <= 3) by (bit_vector);
        assert(((b0 & 3u8) + 1) as u8 == spec_pn_len(b0));
    }
    let n = d + 1;
    let t = read_pn_masked(slice_subrange(us, o, o + 4), n);
    assert(us@.subrange(o as int, o + 4).take(n as int) =~= uv.subrange(o as int, o + n));
    let pn = decode_pn(largest, t, n);
    let other = ((b0 >> 2) & 1) ^ (phase as u8);
    proof {
        bv_phase(b0, phase as u8);
    }
    let older: u8 = if has_first {
        lt_any(pn, first) as u8
    } else {
        1
    };
    let old: u8 = if has_prev {
        older
    } else {
        0
    };
    let p = other & old;
    let x = other & (1 - old);
    proof {
        let (g, h) = (other, old);
        assert((g & h) == (if g == 1 && h == 1 { 1u8 } else { 0u8 }) && (g & sub(1u8, h)) == (if g == 1 && h == 0 { 1u8 } else { 0u8 }))
            by (bit_vector)
            requires
                g <= 1,
                h <= 1,
        ;
    }
    let mp = byte_mask(p);
    let mx = byte_mask(x);
    let mc = byte_mask((1 - p) - x);
    let mut k = PacketKeys { key: [0u8; 16], iv: [0u8; 12], hp: cur.hp };
    let code = x + 2 * p;
    let ghost sk = if code == 0 { cur@ } else if code == 1 { next@ } else { prev@ };
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            code == 0 && mc == 0xff && mx == 0 && mp == 0 || code == 1 && mc == 0 && mx == 0xff && mp == 0 || code == 2 && mc == 0
                && mx == 0 && mp == 0xff,
            sk == if code == 0 { cur@ } else if code == 1 { next@ } else { prev@ },
            k.hp == cur.hp,
            forall|j: int| 0 <= j < i ==> k.key@[j] == sk.key[j],
        decreases 16 - i,
    {
        proof {
            bv_pick3(cur.key[i as int], next.key[i as int], prev.key[i as int]);
        }
        k.key[i] = (cur.key[i] & mc) | (next.key[i] & mx) | (prev.key[i] & mp);
        i += 1;
    }
    let mut i: usize = 0;
    while i < 12
        invariant
            i <= 12,
            code == 0 && mc == 0xff && mx == 0 && mp == 0 || code == 1 && mc == 0 && mx == 0xff && mp == 0 || code == 2 && mc == 0
                && mx == 0 && mp == 0xff,
            sk == if code == 0 { cur@ } else if code == 1 { next@ } else { prev@ },
            k.hp == cur.hp,
            forall|j: int| 0 <= j < 16 ==> k.key@[j] == sk.key[j],
            forall|j: int| 0 <= j < i ==> k.iv@[j] == sk.iv[j],
        decreases 12 - i,
    {
        proof {
            bv_pick3(cur.iv[i as int], next.iv[i as int], prev.iv[i as int]);
        }
        k.iv[i] = (cur.iv[i] & mc) | (next.iv[i] & mx) | (prev.iv[i] & mp);
        i += 1;
    }
    assert(k.key@ =~= sk.key);
    assert(k.iv@ =~= sk.iv);
    (code, k, Ghost(wu + 28))
}

/// The keys `select_ct`'s code names, under `cur`'s header protection key.
pub open spec fn selected(code: u8, cur: SpecKeys, next: SpecKeys, prev: SpecKeys) -> SpecKeys {
    let k = if code == 0 { cur } else if code == 1 { next } else { prev };
    SpecKeys { key: k.key, iv: k.iv, hp: cur.hp }
}

/// `open_ct` with keys that are a copy: opened or not, the copy is zeroed (tr-43).
#[ct::secret(k)] #[ct::public(pkt, o, largest)]
fn open_wiped(pkt: &[u8], o: usize, k: &mut PacketKeys, largest: Option<u64>, Tracked(rm): Tracked<&mut Room>) -> (r: (Option<(u64, u8, Vec<u8>)>, Ghost<nat>))
    requires
        old(rm).bytes() >= 4 * pkt@.len(),
        o >= 1,
        o + 20 <= pkt@.len() <= MAX_UDP_PAYLOAD,
        largest matches Some(l) ==> l < PN_MAX,
    ensures
        final(rm).bytes() >= old(rm).bytes() - (4 * pkt@.len()),
        final(k)@ == (SpecKeys { key: zeroed(16), iv: zeroed(12), hp: zeroed(16) }),
        match rfc_open_ct(pkt@, o as nat, old(k)@, largest) {
            None => r.0 is None,
            Some((pn, b0, pt)) => r.0 matches Some((p, b, v)) && p == pn && b == b0 && v@ == pt + zeros(
                (spec_pn_len(b0) - 1) as nat,
            ),
        },
        r.1@ <= c_open_ct(pkt@.len()),
{
    let r = open_ct(pkt, o, k, largest, Tracked(rm));
    k.wipe();
    r
}

/// RFC 9001 §6.3, §6.5, §9.5 on receipt under a key phase (a CT root): `select_ct`, then `open_ct` with the keys it chose.
/// Which keys those are comes out with an authentic packet alone; of any other there is only that it failed.
#[verifier::spinoff_prover]
#[ct::secret(cur, next, prev, phase, first)] #[ct::public(pkt, o, largest, has_prev, has_first)]
pub fn open_sel_ct(
    pkt: &[u8],
    o: usize,
    largest: Option<u64>,
    cur: &PacketKeys,
    next: &PacketKeys,
    prev: &PacketKeys,
    has_prev: bool,
    phase: bool,
    first: u64,
    has_first: bool,
    Tracked(rm): Tracked<&mut Room>,
) -> (r: (Option<(u64, u8, Vec<u8>, u8)>, Ghost<nat>))
    requires
        old(rm).bytes() >= 5 * pkt@.len(),
        o >= 1,
        o + 20 <= pkt@.len() <= MAX_UDP_PAYLOAD,
        largest matches Some(l) ==> l < PN_MAX,
    ensures
        final(rm).bytes() >= old(rm).bytes() - (5 * pkt@.len()),
        ({
            let u = rfc_hp_remove(pkt@, o as nat, rfc_hp_mask(cur@.hp, rfc_sample(pkt@, o as nat)));
            let n = spec_pn_len(u[0]) as nat;
            let pn = rfc_decode_pn(largest, be_val(u.subrange(o as int, (o + n) as int)) as u64, 8 * n) as u64;
            let code = rfc_select_ct(u[0] & 4u8 != 0, pn, phase, if has_prev { Some(prev@) } else { None }, if has_first {
                Some(first)
            } else {
                None
            });
            match rfc_open_ct(pkt@, o as nat, selected(code, cur@, next@, prev@), largest) {
                None => r.0 is None,
                Some((pn, b0, pt)) => r.0 matches Some((p, b, v, c)) && p == pn && b == b0 && v@ == pt + zeros(
                    (spec_pn_len(b0) - 1) as nat,
                ) && c == code,
            }
        }),
        r.1@ <= c_select_ct(pkt@.len()) + c_open_ct(pkt@.len()),
{
    hide(rfc_open_ct);
    hide(rfc_decode_pn);
    let (code, mut k, Ghost(ws)) = select_ct(pkt, o, largest, cur, next, prev, has_prev, phase, first, has_first, Tracked(rm));
    let (r, Ghost(w)) = open_wiped(pkt, o, &mut k, largest, Tracked(rm));
    match r {
        None => (None, Ghost(ws + w)),
        Some((pn, b0, v)) => (Some((pn, b0, v, code)), Ghost(ws + w)),
    }
}

} // verus!
