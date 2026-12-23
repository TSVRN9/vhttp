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
use vstd::prelude::*;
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
/// Unlabelled: no root's code calls it, so ct-check would check no label here; the secret-reach check follows it as glue.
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
    // the packet, the plaintext's staging buffer and GCTR's, at their public lengths
    let mut out: Vec<u8> = vec![0u8; t];
    let mut u: Vec<u8> = vec![0u8; t - 16];
    let mut y: Vec<u8> = vec![0u8; t - 17 - hdr.len()];
    let w = seal_ct_into(k, pn, pn_len, hdr, frames, t, out.as_mut_slice(), u.as_mut_slice(), y.as_mut_slice());
    (out, w)
}

/// `seal_ct` into `out` (`t` bytes): a CT root that allocates nothing (CTASM-R17). The header, packet number field,
/// frames and padding are built in `u` (`t - 16` bytes) and GCTR writes into `y` (`t - 17 - hdr.len()` bytes).
#[verifier::spinoff_prover]
#[ct::secret(k, pn, pn_len, frames, out, u, y)] #[ct::public(hdr, t)]
#[inline(never)]
pub fn seal_ct_into(k: &PacketKeys, pn: u64, pn_len: u8, hdr: &[u8], frames: &[u8], t: usize, out: &mut [u8], u: &mut [u8], y: &mut [u8]) -> (r: Ghost<nat>)
    requires
        1 <= pn_len <= 4,
        pn <= PN_MAX,
        1 <= hdr@.len(),
        hdr@[0] & 3 == 0,
        hdr@.len() + 20 <= t <= MAX_UDP_PAYLOAD,
        hdr@.len() + pn_len + frames@.len() + 16 <= t,
        old(out)@.len() == t,
        old(u)@.len() == t - 16,
        old(y)@.len() == t - 17 - hdr@.len(),
    ensures
        final(out)@ == rfc_seal_ct(k@, pn, pn_len as nat, hdr@, frames@, t as nat),
        final(out)@.len() == t,
        r@ <= c_seal_ct(t as nat),
{
    hide(spec_aes128_encrypt);
    hide(spec_gcm_seal);
    hide(rfc_hp_apply);
    hide(rfc_hp_mask);
    hide(rfc_nonce);
    let o = hdr.len();
    let l = t - 16 - o;
    let ghost fl = frames@.len();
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
    let w = u;
    w[0] = hdr[0] | d;
    let mut i: usize = 1;
    proof {
        assert(w@.take(1) =~= hd.take(1));
    }
    while i < o
        invariant
            1 <= o == hdr@.len(),
            o + 20 <= t,
            1 <= pn_len <= 4,
            d == pn_len - 1,
            n == pn_len as nat,
            hd == hdr_pn_len(hdr@, n),
            1 <= i <= o,
            w@.len() == t - 16,
            w@.take(i as int) == hd.take(i as int),
        decreases o - i,
    {
        let ghost w0 = w@;
        w[i] = byte_at(hdr, i); // out of line: vectorised, its tail's bound is a relation the CT-ASM judge loses
        i += 1;
        assert(w@.take(i as int) =~= hd.take(i as int)) by {
            assert(w0.take(i - 1) == hd.take(i - 1));
            assert forall|x: int| 0 <= x < i - 1 implies w@[x] == w0.take(i - 1)[x] by {}
        }
    }
    // the packet number field, the frames and the padding, under masks among the four candidate lengths: octet `j` is
    // octet `4 - pn_len + j` of `q`, the frames and zeros in one run, one of the four from `j` on, which `v0..v3` hold
    let m = masks4(pn_len);
    let (mut v0, mut v1, mut v2, mut v3) = (q[0], q[1], q[2], q[3]);
    let mut j: usize = 0;
    while j < l
        invariant
            sel_masks(m@, pn_len),
            1 <= o == hdr@.len(),
            o + 20 <= t <= MAX_UDP_PAYLOAD,
            l == t - 16 - o,
            1 <= pn_len <= 4,
            j <= l,
            w@.len() == o + l,
            w@.take(o as int) == hd,
            q@.len() == 4,
            v0 == region_at(q@, 4, frames@, j as int),
            v1 == region_at(q@, 4, frames@, j + 1),
            v2 == region_at(q@, 4, frames@, j + 2),
            v3 == region_at(q@, 4, frames@, j + 3),
            forall|x: int| 0 <= x < j ==> #[trigger] w@[o + x] == region_at(q@, pn_len as int, frames@, x),
        decreases l - j,
    {
        let b = pick4m(&m, Ghost(pn_len), v3 as u64, v2 as u64, v1 as u64, v0 as u64) as u8;
        let ghost w0 = w@;
        byte_put(w, o + j, b);
        proof {
            assert(w@.take(o as int) =~= w0.take(o as int));
            assert(b == region_at(q@, 4, frames@, 4 - pn_len + j));
            assert(w@[o + j] == region_at(q@, pn_len as int, frames@, j as int));
        }
        v0 = v1;
        v1 = v2;
        v2 = v3;
        v3 = byte_or0(frames, j);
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
    let Ghost(ws) = aes128_gcm_seal_sel(k.key.as_slice(), nn.as_slice(), &*w, o, d, out, y);
    let ghost wv = h + spec_gcm_seal(k.key@, rfc_nonce(k.iv@, pn), h, p);
    proof {
        assert(out@ == wv);
    }
    let Ghost(wh) = apply_hp(out, 0, o, &k.hp);
    proof {
        reveal(rfc_hp_apply);
        assert(rfc_hp_apply(wv, o as nat, rfc_hp_mask(k.hp@, rfc_sample(wv, o as nat))).len() == wv.len());
        assert(out@.take(0) + rfc_hp_apply(wv.skip(0), o as nat, rfc_hp_mask(k.hp@, rfc_sample(wv.skip(0), o as nat)))
            =~= out@);
        assert(wv.skip(0) =~= wv);
    }
    // the buffer, then one iteration per byte of w (t - 16)
    Ghost((t - 15) as nat + ws + wh)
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
/// Unlabelled: no root's code calls it, so ct-check would check no label here; the secret-reach check follows it as glue.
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
    // the plaintext, the unmasked packet and GCTR's buffer, at their public lengths
    let n = pkt.len() - o - 17;
    let mut out: Vec<u8> = vec![0u8; n];
    let mut u: Vec<u8> = vec![0u8; pkt.len()];
    let mut y: Vec<u8> = vec![0u8; n];
    let (r, w) = open_ct_into(pkt, o, k, largest, out.as_mut_slice(), u.as_mut_slice(), y.as_mut_slice());
    match r {
        None => (None, w),
        Some((p, b)) => (Some((p, b, out)), w),
    }
}

/// `open_ct` into `out` (the packet's length minus `o + 17` bytes): a CT root that allocates nothing (CTASM-R17).
/// The packet is unmasked into `u` (its length) and GCTR writes into `y` (`out`'s length).
#[verifier::spinoff_prover]
#[ct::secret(k, out, u, y)] #[ct::public(pkt, o, largest)]
#[inline(never)]
pub fn open_ct_into(pkt: &[u8], o: usize, k: &PacketKeys, largest: Option<u64>, out: &mut [u8], u: &mut [u8], y: &mut [u8]) -> (r: (Option<(u64, u8)>, Ghost<nat>))
    requires
        o >= 1,
        o + 20 <= pkt@.len() <= MAX_UDP_PAYLOAD,
        largest matches Some(l) ==> l < PN_MAX,
        old(out)@.len() == pkt@.len() - o - 17,
        old(u)@.len() == pkt@.len(),
        old(y)@.len() == pkt@.len() - o - 17,
    ensures
        match rfc_open_ct(pkt@, o as nat, k@, largest) {
            None => r.0 is None,
            Some((pn, b0, pt)) => r.0 matches Some((p, b)) && p == pn && b == b0 && final(out)@ == pt + zeros(
                (spec_pn_len(b0) - 1) as nat,
            ),
        },
        r.1@ <= c_open_ct(pkt@.len()),
{
    hide(spec_aes128_encrypt);
    hide(spec_gcm_open);
    hide(rfc_decode_pn);
    hide(rfc_nonce);
    // A public bound on `o` before any arithmetic on it (dead under `requires`). CT-ASM's seed has no `requires`, so `o`
    // is any u64 to it: `o + 4` and `o + 20` may wrap, and their relation to `pkt.len()` is lost at the overflow check
    // (INF-3: encrypt_rk's read of the header-protection sample).
    if o > pkt.len() {
        return (None, Ghost(0));
    }
    let Ghost(wu) = remove_hp_into(pkt, o, &k.hp, u);
    let us = &*u;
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
    let (ok, Ghost(wa)) = aes128_gcm_open_sel(k.key.as_slice(), nn.as_slice(), us, o, d, out, y);
    let ghost work = wu + wa;
    proof {
        assert(uv.skip(o + 1 + d) =~= uv.subrange(o + n, pkt@.len() as int));
    }
    let r = if ok { Some((pn, b0)) } else { None };
    (r, Ghost(work))
}

} // verus!
