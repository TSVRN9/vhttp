//! The CT roots of packet protection (RFC 9001 §9.5; tools/ct-driver/manifest-parsers.txt). On receipt, `open_ct`
//! removes header protection, recovers the packet number and removes packet protection together; on send,
//! `seal_ct` builds the packet number field and the padded payload, seals and applies header protection. In both,
//! the packet number and its length are secret: every candidate length is worked at public bounds and the true one
//! selected under masks (`pn::pick4`, `crypto::gcm_sel`), so no branch, index, length or loop count depends on them.
//! `open_ct_kp` is `open_ct` under key update (§6.3): the key and iv are also selected under masks, among the current,
//! next and previous ones, so the Key Phase bit and the selection shape nothing either.
//! `protect::protect`, `protect::open_one` and `KeyPhase::open_1rtt` are the wrappers the rest of quic calls.
#[allow(unused_imports)]
use crypto::aes::*;
#[allow(unused_imports)]
use crypto::bytes::*;
use crypto::gcm::*;
use crypto::gcm_sel::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

use crate::aead::*;
#[allow(unused_imports)]
use crate::api_spec::p4d::*;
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
pub fn seal_ct(k: &PacketKeys, pn: u64, pn_len: u8, hdr: &[u8], frames: &[u8], t: usize) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        1 <= pn_len <= 4,
        pn <= PN_MAX,
        1 <= hdr@.len(),
        hdr@[0] & 3 == 0,
        hdr@.len() + 20 <= t <= MAX_UDP_PAYLOAD,
        hdr@.len() + pn_len + frames@.len() + 16 <= t,
    ensures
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
    let mut w: Vec<u8> = Vec::with_capacity(t - 16);
    w.push(hdr[0] | d);
    let mut i: usize = 1;
    while i < o
        invariant
            1 <= o == hdr@.len(),
            1 <= pn_len <= 4,
            d == pn_len - 1,
            n == pn_len as nat,
            hd == hdr_pn_len(hdr@, n),
            1 <= i <= o,
            w@ == hd.take(i as int),
        decreases o - i,
    {
        w.push(hdr[i]);
        i += 1;
        assert(w@ =~= hd.take(i as int));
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
            w@.len() == o + j,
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
        w.push(b);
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
    let (mut r, Ghost(ws)) = aes128_gcm_seal_sel(k.key.as_slice(), nn.as_slice(), w.as_slice(), o, d);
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
pub fn open_ct(pkt: &[u8], o: usize, k: &PacketKeys, largest: Option<u64>) -> (r: (Option<(u64, u8, Vec<u8>)>, Ghost<nat>))
    requires
        o >= 1,
        o + 20 <= pkt@.len() <= MAX_UDP_PAYLOAD,
        largest matches Some(l) ==> l < PN_MAX,
    ensures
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
    let (u, Ghost(wu)) = remove_hp(pkt, o, &k.hp);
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
    let (res, Ghost(wa)) = aes128_gcm_open_sel(k.key.as_slice(), nn.as_slice(), us, o, d);
    let ghost work = wu + wa;
    proof {
        assert(uv.skip(o + 1 + d) =~= uv.subrange(o + n, pkt@.len() as int));
    }
    match res {
        None => (None, Ghost(work)),
        Some(v) => (Some((pn, b0, v)), Ghost(work)),
    }
}

/// `key_sel` as the CT root computes it: 0 the current receive keys, 1 the next, 2 the previous, which are for a packet
/// number below `lim` (0 when no previous keys are held).
pub open spec fn kp_choice(phase: bool, lim: u64, bit: bool, pn: u64) -> u8 {
    if bit == phase {
        0
    } else if pn < lim {
        2
    } else {
        1
    }
}

/// The keys `kp_choice` names; the header protection key is the current one in every case (§6.1).
pub open spec fn kp_pick(cur: SpecKeys, next: SpecKeys, prev: SpecKeys, s: u8) -> SpecKeys {
    let k = if s == 0 {
        cur
    } else if s == 1 {
        next
    } else {
        prev
    };
    SpecKeys { key: k.key, iv: k.iv, hp: cur.hp }
}

proof fn bv_below(a: u64, b: u64)
    by (bit_vector)
    requires
        a < 0x8000_0000_0000_0000u64,
    ensures
        (a.wrapping_sub(b) | b) >> 63u64 == if a < b { 1u64 } else { 0u64 },
{
}

/// 1 when the packet number `pn` is below `lim` (any `u64`), else 0, without a branch.
#[ct::secret(pn, lim)]
fn below(pn: u64, lim: u64) -> (r: u8)
    requires
        pn <= PN_MAX,
    ensures
        r == if pn < lim { 1u8 } else { 0u8 },
{
    proof {
        bv_below(pn, lim);
    }
    ((pn.wrapping_sub(lim) | lim) >> 63u64) as u8
}

proof fn bv_choice(b0: u8, p: u8, old: u8)
    by (bit_vector)
    requires
        p <= 1u8,
        old <= 1u8,
    ensures
        ((b0 >> 2u8) & 1u8) ^ p == if (b0 & 4u8 != 0u8) == (p == 1u8) { 0u8 } else { 1u8 },
        0u8 & old == 0u8,
        1u8 & old == old,
{
}

/// The selection for the unprotected first byte `b0` (`kp_choice`), and its masks: `m[c]` is 0xff when `c` is the
/// selection, else 0. No branch on the Key Phase bit or the packet number.
#[ct::secret(b0, phase, pn, lim)]
fn pick_masks(b0: u8, phase: bool, pn: u64, lim: u64) -> (r: (u8, [u8; 3]))
    requires
        pn <= PN_MAX,
    ensures
        r.0 == kp_choice(phase, lim, b0 & 4 != 0, pn),
        pick_masks_ok(r.1@, r.0),
{
    let p = phase as u8;
    let old = below(pn, lim);
    proof {
        bv_choice(b0, p, old);
    }
    let flip = ((b0 >> 2u8) & 1) ^ p;
    let prev = flip & old;
    (flip + prev, [(1 - flip) * 0xff, (flip - prev) * 0xff, prev * 0xff])
}

proof fn bv_sel3(a: u8, b: u8, c: u8)
    by (bit_vector)
    ensures
        (0xffu8 & a) | (0u8 & b) | (0u8 & c) == a,
        (0u8 & a) | (0xffu8 & b) | (0u8 & c) == b,
        (0u8 & a) | (0u8 & b) | (0xffu8 & c) == c,
{
}

/// The masks `pick_masks` gives for the selection `s`.
pub open spec fn pick_masks_ok(m: Seq<u8>, s: u8) -> bool {
    &&& m.len() == 3
    &&& s < 3
    &&& forall|c: int| 0 <= c < 3 ==> #[trigger] m[c] == if c == s { 0xffu8 } else { 0u8 }
}

/// `[a, b, c][s]` under the masks.
#[ct::secret(m, a, b, c)]
fn sel3(m: &[u8; 3], Ghost(s): Ghost<u8>, a: u8, b: u8, c: u8) -> (r: u8)
    requires
        pick_masks_ok(m@, s),
    ensures
        r == if s == 0 { a } else if s == 1 { b } else { c },
{
    proof {
        bv_sel3(a, b, c);
        assert(m@[0] == m[0] && m@[1] == m[1] && m@[2] == m[2]);
    }
    (m[0] & a) | (m[1] & b) | (m[2] & c)
}

/// The key and iv of `kp_pick`, each byte read from all three candidates and selected under the masks.
#[ct::secret(m, cur, next, prev)]
fn pick_key(m: &[u8; 3], Ghost(s): Ghost<u8>, cur: &PacketKeys, next: &PacketKeys, prev: &PacketKeys) -> (r: (
    [u8; 16],
    [u8; 12],
    Ghost<nat>,
))
    requires
        pick_masks_ok(m@, s),
    ensures
        r.0@ == kp_pick(cur@, next@, prev@, s).key,
        r.1@ == kp_pick(cur@, next@, prev@, s).iv,
        r.2@ == 28,
{
    let ghost mut work: nat = 0;
    let ghost k = kp_pick(cur@, next@, prev@, s);
    let mut key = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            work == i,
            pick_masks_ok(m@, s),
            k == kp_pick(cur@, next@, prev@, s),
            forall|j: int| 0 <= j < i ==> #[trigger] key@[j] == k.key[j],
        decreases 16 - i,
    {
        key[i] = sel3(m, Ghost(s), cur.key[i], next.key[i], prev.key[i]);
        i += 1;
        proof {
            work = work + 1;
        }
    }
    let mut iv = [0u8; 12];
    let mut i: usize = 0;
    while i < 12
        invariant
            i <= 12,
            work == 16 + i,
            pick_masks_ok(m@, s),
            k == kp_pick(cur@, next@, prev@, s),
            forall|j: int| 0 <= j < i ==> #[trigger] iv@[j] == k.iv[j],
        decreases 12 - i,
    {
        iv[i] = sel3(m, Ghost(s), cur.iv[i], next.iv[i], prev.iv[i]);
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(key@ =~= k.key);
    assert(iv@ =~= k.iv);
    (key, iv, Ghost(work))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.3
//# Endpoints responding to an apparent key update MUST NOT generate a
//# timing side-channel signal that might indicate that the Key Phase bit
//# was invalid (see Section 9.5).
/// `open_ct` under key update (a CT root): header protection removed with the current key, the key and iv then
/// selected under masks among `cur`, `next` and `prev` (`kp_choice`, on the unprotected Key Phase bit and the decoded
/// packet number), and the packet opened with them. All three candidates are read whatever the selection, one key
/// schedule and one AEAD open run, and the selection is returned only with a packet AEAD accepted, so nothing before
/// the accept/reject, nor a reject, depends on the bit, the packet number or the selection.
#[verifier::spinoff_prover]
#[ct::secret(cur, next, prev, phase, lim)] #[ct::public(pkt, o, largest)]
pub fn open_ct_kp(
    pkt: &[u8],
    o: usize,
    cur: &PacketKeys,
    next: &PacketKeys,
    prev: &PacketKeys,
    phase: bool,
    lim: u64,
    largest: Option<u64>,
) -> (r: (Option<(u64, u8, Vec<u8>, u8)>, Ghost<nat>))
    requires
        o >= 1,
        o + 20 <= pkt@.len() <= MAX_UDP_PAYLOAD,
        largest matches Some(l) ==> l < PN_MAX,
    ensures
        kp_pn(pkt@, o as nat, cur.hp@, largest) <= PN_MAX,
        ({
            let s = kp_choice(phase, lim, kp_bit(pkt@, o as nat, cur.hp@), kp_pn(pkt@, o as nat, cur.hp@, largest));
            match rfc_open_ct(pkt@, o as nat, kp_pick(cur@, next@, prev@, s), largest) {
                None => r.0 is None,
                Some((pn, b0, pt)) => r.0 matches Some((p, b, v, c)) && p == pn && b == b0 && c == s && v@ == pt
                    + zeros((spec_pn_len(b0) - 1) as nat),
            }
        }),
        r.1@ <= c_open_ct(pkt@.len()),
{
    hide(spec_aes128_encrypt);
    hide(spec_gcm_open);
    hide(rfc_decode_pn);
    hide(rfc_nonce);
    let (u, Ghost(wu)) = remove_hp(pkt, o, &cur.hp);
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
    let (s, m) = pick_masks(b0, phase, pn, lim);
    let (key, iv, Ghost(wk)) = pick_key(&m, Ghost(s), cur, next, prev);
    let nn = nonce(&iv, pn);
    let (res, Ghost(wa)) = aes128_gcm_open_sel(key.as_slice(), nn.as_slice(), us, o, d);
    let ghost work = wu + wk + wa;
    proof {
        assert(uv.skip(o + 1 + d) =~= uv.subrange(o + n, pkt@.len() as int));
    }
    match res {
        None => (None, Ghost(work)),
        Some(v) => (Some((pn, b0, v, s)), Ghost(work)),
    }
}

} // verus!
