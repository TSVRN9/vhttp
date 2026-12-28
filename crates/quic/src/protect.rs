//! Packet and datagram protection (RFC 9001 §5.3, §5.4). Send side: the header and the padded
//! payload of an `OutPacket`, AEAD over the payload with the header as associated data, then
//! header protection, appended to a datagram buffer. Receive side: `unprotect` parses a header,
//! removes header protection, recovers the packet number, removes packet protection and parses
//! the payload; `open_datagram` does so for each coalesced packet. `theorem_unprotect_protect`
//! proves that the receive side undoes the send side.
//!
//! Timing (RFC 9001 §9.5): the packet number and its length are handled only inside the CT roots of `pkt_ct`
//! (`seal_ct`, `open_ct`), checked by scripts/ct-check.sh. On send, `protect` serializes the frames and the header up to
//! the Packet Number field (for a 1-byte packet number 0, with the Length the real length gives) and passes them with
//! the packet's total length to `seal_ct`; its own work depends on the packet number length only through that public
//! total. On receipt, `open_one` calls `open_ct` and, once AEAD has accepted the packet, cuts the plaintext's
//! `pn_len - 1` trailing zeros, judges the reserved bits and parses the payload.
#[allow(unused_imports)]
use crypto::aes::*;
#[allow(unused_imports)]
use crypto::gcm::*;
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;
use byteq::budget::Room;
use vstd::slice::slice_subrange;
#[allow(unused_imports)]
use wire::varint::*;

use crate::aead::*;
use crate::cid::LOCAL_CID_LEN;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
use crate::datagram::*;
#[allow(unused_imports)]
use crate::frame::*;
use crate::header::*;
use crate::hp::*;
use crate::payload::*;
use crate::pkt_ct::*;
use byteq::budget::{tick, Budget};
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_packet_slots, m_open, m_open_ct, m_open_pkt, m_payload, sized};
use byteq::capvec::CapVec;
#[allow(unused_imports)]
use crypto::gcm_sel::*;
#[allow(unused_imports)]
use crate::pn::*;
use crate::walk_own::*;

verus! {

// =============================================================================
// Specs
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.2
//# To ensure that sufficient data is available for sampling, packets are
//# padded so that the combined lengths of the encoded packet number and
//# protected payload is at least 4 bytes longer than the sample required
//# for header protection.
/// A packet `protect` accepts: `out_packet_wf` without the clauses that fix the packet number length,
/// plus a packet number within `PN_MAX` (the nonce's domain). With the 16-byte tag, the
/// `MIN_PN_AND_PAYLOAD` clause makes the packet number and protected payload 20 bytes: the
/// 4 bytes assumed for the packet number and the 16-byte sample.
pub open spec fn protect_ok(p: SpecOutPacket) -> bool {
    &&& out_packet_sized(p)
    &&& p.pn_len + plaintext_len(p) >= MIN_PN_AND_PAYLOAD
    &&& p.kind is OneRtt ==> p.scid.len() == 0
    &&& p.pn <= PN_MAX
}

/// A packet 3d2's `transmit_ok` hands over (P7) is protectable once its packet number is within
/// `PN_MAX`, which `Connection::poll_transmit` ensures for every packet it returns (`pn <
/// PN_MAX`; proved in conn.rs by `lemma_transmit_pn_max` from P4 and `wf_pn`).
pub proof fn lemma_wf_protect_ok(p: SpecOutPacket, la: Option<u64>)
    requires
        out_packet_wf(p, la),
        p.pn <= PN_MAX,
    ensures
        protect_ok(p),
{
}

/// The long header type of an Initial or Handshake packet.
pub open spec fn long_ty(k: PacketKind) -> LongType {
    if k is Initial {
        LongType::Initial
    } else {
        LongType::Handshake
    }
}

/// The unprotected header through the packet number. A short header has key phase 0 (until
/// Phase 4) and writes `p.spin`.
pub open spec fn spec_header_bytes(p: SpecOutPacket) -> Seq<u8> {
    if p.kind is OneRtt {
        spec_short_header_bytes(p.dcid, false, p.spin, p.pn, p.pn_len)
    } else {
        spec_long_header_bytes(
            long_ty(p.kind),
            p.dcid,
            p.scid,
            p.pn,
            p.pn_len,
            (plaintext_len(p) + AEAD_TAG_LEN) as nat,
        )
    }
}

/// The payload before protection: the frames, then `padding` zero bytes (PADDING frames).
pub open spec fn spec_plaintext(p: SpecOutPacket) -> Seq<u8> {
    spec_frames_bytes(p.frames) + Seq::new(p.padding, |i: int| 0u8)
}

/// AEAD first, then header protection (§5.3, §5.4.1).
pub open spec fn rfc_protect(p: SpecOutPacket, k: SpecKeys) -> Seq<u8> {
    let h = spec_header_bytes(p);
    let o = (h.len() - p.pn_len) as nat;
    let w = h + spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
    rfc_hp_apply(w, o, rfc_hp_mask(k.hp, rfc_sample(w, o)))
}

/// The unprotected header under Key Phase bit `kp` (RFC 9000 §17.3.1; a long header has none): Phase 4d's 1-RTT
/// header, `spec_header_bytes` at `kp == false`.
pub open spec fn spec_header_bytes_kp(p: SpecOutPacket, kp: bool) -> Seq<u8> {
    if p.kind is OneRtt {
        spec_short_header_bytes(p.dcid, kp, p.spin, p.pn, p.pn_len)
    } else {
        spec_header_bytes(p)
    }
}

/// `rfc_protect` under Key Phase bit `kp` (Phase 4d's key update; RFC 9001 §6).
pub open spec fn rfc_protect_g(p: SpecOutPacket, k: SpecKeys, kp: bool) -> Seq<u8> {
    let h = spec_header_bytes_kp(p, kp);
    let o = (h.len() - p.pn_len) as nat;
    let w = h + spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
    rfc_hp_apply(w, o, rfc_hp_mask(k.hp, rfc_sample(w, o)))
}

/// `rfc_protect_g` is `rfc_protect` at phase 0 and `p4d::rfc_protect_kp` on a 1-RTT packet; the bit leaves the
/// header's length alone.
pub proof fn lemma_protect_g(p: SpecOutPacket, k: SpecKeys, kp: bool)
    ensures
        rfc_protect_g(p, k, false) == rfc_protect(p, k),
        spec_header_bytes_kp(p, kp).len() == spec_header_bytes(p).len(),
        p.kind is OneRtt ==> rfc_protect_g(p, k, kp) == crate::api_spec::p4d::rfc_protect_kp(p, k, kp),
{
    assert(spec_header_bytes_kp(p, false) =~= spec_header_bytes(p));
}

/// `rfc_protect_g` writes exactly `out_packet_len` bytes.
pub proof fn lemma_rfc_protect_g_len(p: SpecOutPacket, k: SpecKeys, kp: bool)
    requires
        protect_ok(p),
    ensures
        rfc_protect_g(p, k, kp).len() == out_packet_len(p),
{
    hide(spec_aes128_encrypt);
    hide(spec_gcm_seal);
    lemma_header_len(p);
    lemma_protect_g(p, k, kp);
    lemma_gcm_open_seal(k.key, rfc_nonce(k.iv, p.pn), spec_header_bytes_kp(p, kp), spec_plaintext(p));
}

/// Every packet of `ps` has keys in its space.
pub open spec fn all_keyed(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> (#[trigger] keys[space_idx(ps[i].kind)]) is Some
}

/// The packets of `ps` that have keys, each protected with its space's `tx` keys, in order.
pub open spec fn protect_keyed(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>) -> Seq<u8>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        protect_keyed(ps.drop_last(), keys) + match keys[space_idx(ps.last().kind)] {
            Some(kp) => rfc_protect(ps.last(), kp.tx),
            None => Seq::empty(),
        }
    }
}

/// An ack-eliciting Initial among the packets that have keys: the Initial space is keyed and an
/// Initial of `ps` is ack-eliciting.
pub open spec fn kept_eliciting_initial(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>) -> bool {
    keys[space_idx(PacketKind::Initial)] is Some && has_eliciting_initial(ps)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
//# Similarly, a server MUST expand the payload of all UDP
//# datagrams carrying ack-eliciting Initial packets to at least the
//# smallest allowed maximum datagram size of 1200 bytes.
/// Decision 4. Every packet keyed: all of them, in order. Otherwise, if an ack-eliciting
/// Initial would go out (its space is keyed), nothing: dropping an unkeyed packet would leave
/// it under 1200 bytes. Otherwise the keyed packets, in order; an unkeyed Initial is not on
/// the wire, so §14.1 does not hold the rest back.
pub open spec fn rfc_protect_datagram(d: SpecOutDatagram, keys: Seq<Option<SpecKeyPair>>) -> Seq<
    u8,
> {
    if all_keyed(d.packets, keys) {
        protect_keyed(d.packets, keys)
    } else if kept_eliciting_initial(d.packets, keys) {
        Seq::empty()
    } else {
        protect_keyed(d.packets, keys)
    }
}

// =============================================================================
// Proofs
// =============================================================================

/// The header's length, and so the packet's, from 3b's header layout.
pub(crate) proof fn lemma_header_len(p: SpecOutPacket)
    requires
        out_packet_sized(p),
    ensures
        spec_header_bytes(p).len() + plaintext_len(p) + AEAD_TAG_LEN == out_packet_len(p),
        spec_header_bytes(p).len() >= p.pn_len + 1,
{
    lemma_pn_roundtrip(p.pn, p.pn_len as nat);
    if !(p.kind is OneRtt) {
        theorem_serialize_matches_rfc(length_field(p) as u64);
        assert((p.pn_len + (plaintext_len(p) + AEAD_TAG_LEN)) as u64 == length_field(p) as u64);
    }
}

/// `rfc_protect` writes exactly `out_packet_len` bytes.
pub proof fn lemma_rfc_protect_len(p: SpecOutPacket, k: SpecKeys)
    requires
        protect_ok(p),
    ensures
        rfc_protect(p, k).len() == out_packet_len(p),
{
    let h = spec_header_bytes(p);
    lemma_header_len(p);
    lemma_gcm_open_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
}

/// The keyed packets are at most the datagram, and all of it when every packet is keyed.
pub(crate) proof fn lemma_keyed_len(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>)
    requires
        forall|i: int| 0 <= i < ps.len() ==> protect_ok(#[trigger] ps[i]),
    ensures
        protect_keyed(ps, keys).len() <= packets_len(ps),
        all_keyed(ps, keys) ==> protect_keyed(ps, keys).len() == packets_len(ps),
    decreases ps.len(),
{
    hide(rfc_protect);
    hide(has_eliciting_initial);
    hide(protect_ok);
    hide(out_packet_len);
    if ps.len() > 0 {
        let q = ps.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies protect_ok(#[trigger] q[i]) by {
            assert(q[i] == ps[i]);
        }
        lemma_keyed_len(q, keys);
        if all_keyed(ps, keys) {
            assert forall|i: int| 0 <= i < q.len() implies (#[trigger] keys[space_idx(
                q[i].kind,
            )]) is Some by {
                assert(q[i] == ps[i]);
            }
        }
        assert(protect_ok(ps[ps.len() - 1]));
        match keys[space_idx(ps.last().kind)] {
            Some(kp) => lemma_rfc_protect_len(ps.last(), kp.tx),
            None => {
                assert(!all_keyed(ps, keys) || keys[space_idx(ps[ps.len() - 1].kind)] is Some);
            },
        }
    }
}

// =============================================================================
// Exec
// =============================================================================

pub(crate) fn sidx(k: PacketKind) -> (r: usize)
    ensures
        r == space_idx(k),
{
    match k {
        PacketKind::Initial => 0,
        PacketKind::Handshake => 1,
        PacketKind::OneRtt => 2,
    }
}

proof fn bv_first_bytes(t: u8, kp: bool, spin: bool, n: u8)
    by (bit_vector)
    requires
        t <= 3,
        1 <= n <= 4,
    ensures
        (0xc0u8 | (t << 4u8) | 0u8) & 3u8 == 0,
        (0xc0u8 | (t << 4u8) | ((n - 1) as u8)) == ((0xc0u8 | (t << 4u8) | 0u8) | ((n - 1) as u8)),
        (0x40u8 | (if spin { 0x20u8 } else { 0u8 }) | (if kp { 4u8 } else { 0u8 }) | 0u8) & 3u8 == 0,
        (0x40u8 | (if spin { 0x20u8 } else { 0u8 }) | (if kp { 4u8 } else { 0u8 }) | ((n - 1) as u8)) == ((0x40u8
            | (if spin { 0x20u8 } else { 0u8 }) | (if kp { 4u8 } else { 0u8 }) | 0u8) | ((n - 1) as u8)),
{
}

/// A long header serialized for a 1-byte packet number 0 and the Length an `n`-byte one gives, its last byte
/// dropped and its packet number length bits set, then the `n`-byte packet number: the header itself.
pub(crate) proof fn lemma_long_prefix(ty: LongType, dcid: Seq<u8>, scid: Seq<u8>, pn: u64, n: u8, pl: nat)
    requires
        ty != LongType::ZeroRtt,
        1 <= n <= 4,
    ensures
        spec_long_header_bytes(ty, dcid, scid, 0, 1, (pl + n - 1) as nat).drop_last() == spec_long_head(ty, dcid, scid, 1)
            + (spec_token_field(ty) + spec_varint((n + pl) as u64)),
        spec_long_header_bytes(ty, dcid, scid, 0, 1, (pl + n - 1) as nat).drop_last()[0] & 3 == 0,
        hdr_pn_len(spec_long_header_bytes(ty, dcid, scid, 0, 1, (pl + n - 1) as nat).drop_last(), n as nat) + pn_be(
            pn,
            n as nat,
        ) == spec_long_header_bytes(ty, dcid, scid, pn, n, pl),
{
    reveal_with_fuel(pn_be, 2);
    let h1 = spec_long_header_bytes(ty, dcid, scid, 0, 1, (pl + n - 1) as nat);
    let tail = spec_token_field(ty) + spec_varint((n + pl) as u64);
    assert((1 + (pl + n - 1)) as u64 == (n + pl) as u64);
    assert(h1.drop_last() =~= spec_long_head(ty, dcid, scid, 1) + tail);
    bv_first_bytes(long_type_code(ty), false, false, n);
    assert(hdr_pn_len(h1.drop_last(), n as nat) =~= spec_long_head(ty, dcid, scid, n) + tail);
}

/// `lemma_long_prefix` for a short header.
pub(crate) proof fn lemma_short_prefix(dcid: Seq<u8>, kp: bool, spin: bool, pn: u64, n: u8)
    requires
        1 <= n <= 4,
    ensures
        spec_short_header_bytes(dcid, kp, spin, 0, 1).drop_last() == seq![spec_short_first_byte(kp, spin, 1)] + dcid,
        spec_short_header_bytes(dcid, kp, spin, 0, 1).drop_last()[0] & 3 == 0,
        hdr_pn_len(spec_short_header_bytes(dcid, kp, spin, 0, 1).drop_last(), n as nat) + pn_be(pn, n as nat)
            == spec_short_header_bytes(dcid, kp, spin, pn, n),
{
    reveal_with_fuel(pn_be, 2);
    let h1 = spec_short_header_bytes(dcid, kp, spin, 0, 1);
    assert(h1.drop_last() =~= seq![spec_short_first_byte(kp, spin, 1)] + dcid);
    bv_first_bytes(0, kp, spin, n);
    assert(hdr_pn_len(h1.drop_last(), n as nat) =~= seq![spec_short_first_byte(kp, spin, n)] + dcid);
}

/// The unprotected header of `p` through the byte before its Packet Number field, with the packet number length
/// bits 0: serialized for a 1-byte packet number 0 (with the Length a `pn_len`-byte one gives), whose byte is then
/// dropped. With those bits set and the packet number appended it is the header (`pkt_ct::hdr_pn_len`).
#[verifier::spinoff_prover]
fn header_prefix(p: &OutPacket, pt_len: usize) -> (r: Vec<u8>)
    requires
        out_packet_sized(p@),
        pt_len == plaintext_len(p@),
    ensures
        hdr_pn_len(r@, p@.pn_len as nat) + pn_be(p@.pn, p@.pn_len as nat) == spec_header_bytes(p@),
        1 <= r@.len(),
        r@[0] & 3 == 0,
{
    let ghost pv = p@;
    proof {
        lemma_header_len(pv);
    }
    let mut h: Vec<u8> = Vec::new();
    match p.kind {
        PacketKind::OneRtt => {
            serialize_short_header(p.dcid.as_slice(), false, p.spin, 0, 1, &mut h);
            proof {
                assert(h@ =~= spec_short_header_bytes(pv.dcid, false, pv.spin, 0, 1));
                lemma_short_prefix(pv.dcid, false, pv.spin, pv.pn, p.pn_len);
            }
        },
        PacketKind::Initial => {
            serialize_long_header(
                LongType::Initial,
                p.dcid.as_slice(),
                p.scid.as_slice(),
                0,
                1,
                pt_len + AEAD_TAG_LEN + (p.pn_len as usize - 1),
                &mut h,
            );
            proof {
                let pl = (pt_len + AEAD_TAG_LEN) as nat;
                assert(h@ =~= spec_long_header_bytes(LongType::Initial, pv.dcid, pv.scid, 0, 1, (pl + p.pn_len - 1) as nat));
                lemma_long_prefix(LongType::Initial, pv.dcid, pv.scid, pv.pn, p.pn_len, pl);
            }
        },
        PacketKind::Handshake => {
            serialize_long_header(
                LongType::Handshake,
                p.dcid.as_slice(),
                p.scid.as_slice(),
                0,
                1,
                pt_len + AEAD_TAG_LEN + (p.pn_len as usize - 1),
                &mut h,
            );
            proof {
                let pl = (pt_len + AEAD_TAG_LEN) as nat;
                assert(h@ =~= spec_long_header_bytes(LongType::Handshake, pv.dcid, pv.scid, 0, 1, (pl + p.pn_len - 1) as nat));
                lemma_long_prefix(
                    LongType::Handshake,
                    pv.dcid,
                    pv.scid,
                    pv.pn,
                    p.pn_len,
                    (pt_len + AEAD_TAG_LEN) as nat,
                );
            }
        },
    }
    let ghost h1 = h@;
    let len = h.len();
    h.truncate(len - 1);
    assert(h@ =~= h1.drop_last());
    h
}

/// Appends `rfc_protect(p, k)`: the frames serialized, the header prefix (`header_prefix`), then the CT root
/// `pkt_ct::seal_ct` builds the packet number field and the padding, seals and applies header protection. Only the
/// packet's total length, its header and its frames' length shape the work outside the root.
pub fn protect(p: &OutPacket, k: &PacketKeys, out: &mut Vec<u8>, Tracked(rm): Tracked<&mut Room>)
    requires
        old(rm).bytes() >= 4 * out_packet_len(p@),
        protect_ok(p@),
    ensures
        final(rm).bytes() >= old(rm).bytes() - (4 * out_packet_len(p@)),
        final(out)@ == old(out)@ + rfc_protect(p@, k@),
        rfc_protect(p@, k@).len() == out_packet_len(p@),
{
    let (r, _) = protect_bytes(p, k, Tracked(rm));
    out.extend_from_slice(r.as_slice());
}

/// `rfc_protect(p, k)` as a fresh buffer, with the CT root's work. The frames' and the header prefix's serializers
/// are cat-C15-9b4's sites (AEAD-R3).
#[verifier::spinoff_prover]
pub(crate) fn protect_bytes(p: &OutPacket, k: &PacketKeys, Tracked(rm): Tracked<&mut Room>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        old(rm).bytes() >= 4 * out_packet_len(p@),
        protect_ok(p@),
    ensures
        final(rm).bytes() >= old(rm).bytes() - (4 * out_packet_len(p@)),
        r.0@ == rfc_protect(p@, k@),
        rfc_protect(p@, k@).len() == out_packet_len(p@),
        out_packet_len(p@) >= 1,
        r.1@ <= c_seal_ct(out_packet_len(p@)),
{
    hide(spec_aes128_encrypt);
    hide(gctr);
    hide(ghash);
    hide(spec_gcm_seal);
    hide(spec_header_bytes);
    hide(rfc_hp_apply);
    let ghost pv = p@;
    let mut f: Vec<u8> = Vec::new();
    serialize_payload(p.frames.as_slice(), p.kind, &mut f);
    assert(f@ =~= spec_frames_bytes(pv.frames));
    proof {
        lemma_header_len(pv);
        lemma_rfc_protect_len(pv, k@);
    }
    let pt_len = f.len() + p.padding;
    let hdr = header_prefix(p, pt_len);
    let t = hdr.len() + p.pn_len as usize + pt_len + AEAD_TAG_LEN;
    proof {
        reveal(spec_header_bytes);
        assert(spec_header_bytes(pv).len() == hdr@.len() + pv.pn_len) by {
            lemma_pn_roundtrip(pv.pn, pv.pn_len as nat);
        }
    }
    let (r, w) = seal_ct(k, p.pn, p.pn_len, hdr.as_slice(), f.as_slice(), t, Tracked(rm));
    proof {
        let n = pv.pn_len as nat;
        assert(f@ + zeros((t - 16 - hdr@.len() - n - f@.len()) as nat) =~= spec_plaintext(pv));
        assert(rfc_seal_ct(k@, pv.pn, n, hdr@, f@, t as nat) == rfc_protect(pv, k@));
    }
    (r, w)
}

/// Pass 1 of `protect_datagram`: whether every packet is keyed, and whether an ack-eliciting
/// Initial is among them.
pub(crate) fn scan(d: &OutDatagram, keys: &[Option<KeyPair>; 3]) -> (r: (bool, bool))
    ensures
        r.0 == all_keyed(d@.packets, keys.deep_view()),
        r.1 == has_eliciting_initial(d@.packets),
{
    let ghost kd = keys.deep_view();
    let ghost ps = d@.packets;
    let mut all = true;
    let mut elic = false;
    let mut i: usize = 0;
    while i < d.packets.len()
        invariant
            i <= d.packets.len() == ps.len(),
            ps == d@.packets,
            kd == keys.deep_view(),
            all ==> forall|j: int| 0 <= j < i ==> (#[trigger] kd[space_idx(ps[j].kind)]) is Some,
            !all ==> !all_keyed(ps, kd),
            elic ==> has_eliciting_initial(ps),
            !elic ==> forall|j: int, f: int|
                0 <= j < i && ps[j].kind is Initial && 0 <= f < ps[j].frames.len() ==> !ack_eliciting(
                    spec_frame_type(#[trigger] ps[j].frames[f]),
                ),
        decreases d.packets.len() - i,
    {
        let p = &d.packets[i];
        assert(ps[i as int] == p@);
        let si = sidx(p.kind);
        assert(kd[si as int] == keys@[si as int].deep_view());
        if keys[si].is_none() {
            all = false;
            assert(kd[space_idx(ps[i as int].kind)] is None);
        }
        let initial = match p.kind {
            PacketKind::Initial => true,
            _ => false,
        };
        if initial && is_ack_eliciting(p.frames.as_slice()) {
            proof {
                let f = choose|f: int|
                    0 <= f < p.frames@.len() && ack_eliciting(
                        spec_frame_type(#[trigger] p.frames@[f]@),
                    );
                assert(ps[i as int].frames[f] == p.frames@[f]@);
                assert(ack_eliciting(spec_frame_type(ps[i as int].frames[f])));
            }
            elic = true;
        } else {
            proof {
                assert forall|f: int|
                    ps[i as int].kind is Initial && 0 <= f < ps[i as int].frames.len() implies !ack_eliciting(
                    spec_frame_type(#[trigger] ps[i as int].frames[f]),
                ) by {
                    assert(ps[i as int].frames[f] == p.frames@[f]@);
                }
            }
        }
        i += 1;
    }
    proof {
        if !elic && has_eliciting_initial(ps) {
            let (a, b) = choose|a: int, b: int|
                0 <= a < ps.len() && ps[a].kind is Initial && 0 <= b < ps[a].frames.len()
                    && ack_eliciting(spec_frame_type(#[trigger] ps[a].frames[b]));
            assert(!ack_eliciting(spec_frame_type(ps[a].frames[b])));
        }
    }
    (all, elic)
}

/// Appends `rfc_protect_datagram(d, keys)`: the packets in order, each with its space's `tx`
/// keys, skipping unkeyed ones unless that would leave an ack-eliciting Initial short of 1200
/// bytes, in which case nothing is written.
pub fn protect_datagram(d: &OutDatagram, keys: &[Option<KeyPair>; 3], out: &mut Vec<u8>, Tracked(rm): Tracked<&mut Room>)
    requires
        old(rm).bytes() >= 4 * out_datagram_len(d@),
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
    ensures
        final(rm).bytes() >= old(rm).bytes() - (4 * out_datagram_len(d@)),
        final(out)@ == old(out)@ + rfc_protect_datagram(d@, keys.deep_view()),
        final(out)@.len() <= old(out)@.len() + out_datagram_len(d@),
        all_keyed(d@.packets, keys.deep_view()) ==> final(out)@.len() == old(out)@.len()
            + out_datagram_len(d@),
        // §14.1: a keyed ack-eliciting Initial goes out with the whole datagram or not at all.
        kept_eliciting_initial(d@.packets, keys.deep_view()) && final(out)@.len() > old(out)@.len()
            ==> final(out)@.len() == old(out)@.len() + out_datagram_len(d@),
{
    let ghost kd = keys.deep_view();
    let ghost ps = d@.packets;
    let ghost start = out@;
    proof {
        lemma_keyed_len(ps, kd);
    }
    let (all, elic) = scan(d, keys);
    assert(kd[0] == keys@[0].deep_view());
    if !all && elic && keys[0].is_some() {
        assert(rfc_protect_datagram(d@, kd) =~= Seq::<u8>::empty());
        assert(out@ =~= start + rfc_protect_datagram(d@, kd));
        return ;
    }
    protect_kept(d, keys, out, Tracked(rm));
}

/// A prefix of the packets is no longer than them all.
proof fn lemma_packets_len_take(ps: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i <= ps.len(),
    ensures
        packets_len(ps.take(i)) <= packets_len(ps),
    decreases ps.len(),
{
    hide(out_packet_len);
    if i < ps.len() {
        lemma_packets_len_take(ps.drop_last(), i);
        assert(ps.drop_last().take(i) =~= ps.take(i));
    } else {
        assert(ps.take(i) =~= ps);
    }
}

/// Pass 2 of `protect_datagram`: each keyed packet, protected with its space's `tx` keys, in
/// order.
#[verifier::spinoff_prover]
fn protect_kept(d: &OutDatagram, keys: &[Option<KeyPair>; 3], out: &mut Vec<u8>, Tracked(rm): Tracked<&mut Room>)
    requires
        old(rm).bytes() >= 4 * out_datagram_len(d@),
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
    ensures
        final(rm).bytes() >= old(rm).bytes() - (4 * out_datagram_len(d@)),
        final(out)@ == old(out)@ + protect_keyed(d@.packets, keys.deep_view()),
{
    hide(rfc_protect);
    hide(protect_ok);
    let ghost kd = keys.deep_view();
    let ghost ps = d@.packets;
    let ghost start = out@;
    assert(ps.take(0) =~= Seq::<SpecOutPacket>::empty());
    let mut i: usize = 0;
    while i < d.packets.len()
        invariant
            i <= d.packets.len() == ps.len(),
            ps == d@.packets,
            kd == keys.deep_view(),
            forall|j: int| 0 <= j < ps.len() ==> protect_ok(#[trigger] ps[j]),
            out@ == start + protect_keyed(ps.take(i as int), kd),
            rm.bytes() >= old(rm).bytes() - 4 * packets_len(ps.take(i as int)),
            old(rm).bytes() >= 4 * packets_len(ps),
        decreases d.packets.len() - i,
    {
        let p = &d.packets[i];
        assert(ps[i as int] == p@);
        let si = sidx(p.kind);
        assert(kd[si as int] == keys@[si as int].deep_view());
        assert(ps.take(i + 1).drop_last() =~= ps.take(i as int));
        assert(ps.take(i + 1).last() == ps[i as int]);
        proof {
            lemma_packets_len_take(ps, i as int + 1);
        }
        assert(packets_len(ps.take(i + 1)) == packets_len(ps.take(i as int)) + out_packet_len(ps[i as int]));
        match &keys[si] {
            Some(kp) => {
                assert(protect_ok(ps[i as int]));
                protect(p, &kp.tx, out, Tracked(rm));
            },
            None => {},
        }
        i += 1;
        assert(out@ =~= start + protect_keyed(ps.take(i as int), kd));
    }
    assert(ps.take(ps.len() as int) =~= ps);
}

// =============================================================================
// Receive side: specs
// =============================================================================

/// The packets of one received datagram, in order: those that decrypted and parsed, the first
/// connection error (which stops the datagram), and the last 16 bytes when the first packet
/// did not decrypt (a stateless reset candidate, RFC 9000 §10.3.1).
#[cfg_attr(feature = "test-support", derive(PartialEq, Eq))]
pub struct Rx {
    pub packets: Vec<PlainPacket>,
    pub error: Option<(u64, PlainPacket)>,
    pub reset_tail: Option<[u8; 16]>,
}

pub struct SpecRx {
    pub packets: Seq<SpecPlain>,
    pub error: Option<(u64, SpecPlain)>,
    pub reset_tail: Option<Seq<u8>>,
}

pub open spec fn plains_view(ps: Seq<PlainPacket>) -> Seq<SpecPlain> {
    ps.map_values(|p: PlainPacket| p@)
}

pub open spec fn error_view(e: Option<(u64, PlainPacket)>) -> Option<(u64, SpecPlain)> {
    match e {
        Some((c, h)) => Some((c, h@)),
        None => None,
    }
}

impl View for Rx {
    type V = SpecRx;

    open spec fn view(&self) -> SpecRx {
        SpecRx {
            packets: plains_view(self.packets@),
            error: error_view(self.error),
            reset_tail: match self.reset_tail {
                Some(t) => Some(t@),
                None => None,
            },
        }
    }
}

/// `unprotect`'s result as a spec value (vstd has no `DeepView` for `Result`).
pub open spec fn unprotect_view(
    r: Result<(Option<PlainPacket>, usize), (u64, PlainPacket)>,
) -> Result<(Option<SpecPlain>, nat), (u64, SpecPlain)> {
    match r {
        Ok((p, n)) => Ok(
            (
                match p {
                    Some(q) => Some(q@),
                    None => None,
                },
                n as nat,
            ),
        ),
        Err((c, h)) => Err((c, h@)),
    }
}

pub open spec fn open_view(r: Option<(u64, Result<Vec<Frame>, u64>)>) -> Option<
    (u64, Result<Seq<SpecFrame>, u64>),
> {
    match r {
        None => None,
        Some((pn, Ok(v))) => Some((pn, Ok(frames_view(v@)))),
        Some((pn, Err(c))) => Some((pn, Err(c))),
    }
}

/// The largest packet number processed is at `PN_MAX` or above: no next packet number exists
/// in the space, and `decode_pn` requires one.
pub open spec fn pn_exhausted(largest: Option<u64>) -> bool {
    largest matches Some(l) && l >= PN_MAX
}

/// Header protection removal (Figure 6, the packet number length read after unmasking), packet
/// number recovery (RFC 9000 Appendix A.3) and AEAD with the unprotected header as associated
/// data (§5.3), over the packet `pkt` whose Packet Number field starts at `o`. `None` when AEAD
/// fails; otherwise the packet number and the payload's frames, or the connection error: the
/// reserved bits are checked only after both protections are removed.
pub open spec fn rfc_open(
    pkt: Seq<u8>,
    kind: PacketKind,
    o: nat,
    k: SpecKeys,
    largest: Option<u64>,
) -> Option<(u64, Result<Seq<SpecFrame>, u64>)> {
    let u = rfc_hp_remove(pkt, o, rfc_hp_mask(k.hp, rfc_sample(pkt, o)));
    let n = spec_pn_len(u[0]) as nat;
    let e = (o + n) as int;
    let pn = rfc_decode_pn(largest, be_val(u.subrange(o as int, e)) as u64, 8 * n) as u64;
    match spec_gcm_open(k.key, rfc_nonce(k.iv, pn), u.take(e), u.subrange(e, pkt.len() as int)) {
        None => None,
        Some(pt) => Some(
            (
                pn,
                if !spec_reserved_bits_zero(u[0], !(kind is OneRtt)) {
                    Err(PROTOCOL_VIOLATION)
                } else {
                    rfc_payload(pt, kind)
                },
            ),
        ),
    }
}

/// `rfc_unprotect` once the header is parsed: the packet `pkt` (its whole length) of kind
/// `kind`, Packet Number field at `o`. Every drop consumes the packet.
pub open spec fn rfc_unprotect_at(
    pkt: Seq<u8>,
    kind: PacketKind,
    dcid: Seq<u8>,
    scid: Seq<u8>,
    token: Seq<u8>,
    o: nat,
    keys: Seq<Option<SpecKeyPair>>,
    largest: Seq<Option<u64>>,
) -> Result<(Option<SpecPlain>, nat), (u64, SpecPlain)> {
    let end = pkt.len();
    let si = space_idx(kind);
    match keys[si] {
        None => Ok((None, end)),
        Some(kp) => if end < o + 20 || pn_exhausted(largest[si]) {
            Ok((None, end))
        } else {
            match rfc_open(pkt, kind, o, kp.rx, largest[si]) {
                None => Ok((None, end)),
                Some((pn, Err(c))) => Err(
                    (c, SpecPlain { kind, dcid, scid, token, pn, frames: Seq::empty() }),
                ),
                Some((pn, Ok(fs))) => Ok(
                    (Some(SpecPlain { kind, dcid, scid, token, pn, frames: fs }), end),
                ),
            }
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.6.2
//# When rejecting 0-RTT, a server MUST NOT process any 0-RTT packets,
//# even if it could.
/// The packet at the front of `b`, as a server receives it with the keys and largest packet
/// numbers of each space: `Ok((Some(p), n))` a packet, `Ok((None, n))` a drop, each consuming
/// `n` bytes (the rest of `b` for a short header, or what the header does not parse); `Err` a
/// connection error with the packet's header.
pub open spec fn rfc_unprotect(
    b: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    largest: Seq<Option<u64>>,
) -> Result<(Option<SpecPlain>, nat), (u64, SpecPlain)> {
    if b.len() > MAX_UDP_PAYLOAD {
        Ok((None, b.len()))
    } else {
        match rfc_header(b, LOCAL_CID_LEN as nat) {
            Some(SpecHeader::Long { ty, dcid, scid, token, pn_offset, packet_end }) => if ty
                is ZeroRtt {
                Ok((None, packet_end))
            } else {
                rfc_unprotect_at(
                    b.take(packet_end as int),
                    if ty is Initial {
                        PacketKind::Initial
                    } else {
                        PacketKind::Handshake
                    },
                    dcid,
                    scid,
                    token,
                    pn_offset,
                    keys,
                    largest,
                )
            },
            Some(SpecHeader::Short { dcid, pn_offset }) => rfc_unprotect_at(
                b,
                PacketKind::OneRtt,
                dcid,
                Seq::empty(),
                Seq::empty(),
                pn_offset,
                keys,
                largest,
            ),
            _ => Ok((None, b.len())),
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2
//# An endpoint MUST
//# treat receipt of a packet that has a non-zero value for these bits
//# after removing both packet and header protection as a connection
//# error of type PROTOCOL_VIOLATION.
/// Rule 5: a packet that opens (RFC 9001 §5.3) is refused only for non-zero reserved bits (RFC 9000 §17.2, §17.3.1) or
/// its payload's error (§12.4), with that code.
pub open spec fn allowed_open_err(pkt: Seq<u8>, kind: PacketKind, o: nat, k: SpecKeys, largest: Option<u64>, c: u64) -> bool {
    rfc_open(pkt, kind, o, k, largest) matches Some((_, Err(e))) && e == c
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.3.1
//# An endpoint MUST treat receipt of a
//# packet that has a non-zero value for these bits, after removing
//# both packet and header protection, as a connection error of type
//# PROTOCOL_VIOLATION.
/// Rule 5: the packet at the front of `b` closes the connection only with the code `rfc_unprotect` gives it.
pub open spec fn allowed_unprotect_err(b: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>, c: u64) -> bool {
    rfc_unprotect(b, keys, largest) matches Err((e, _)) && e == c
}

/// `allowed_open_err` is not vacuous: a packet that fails AEAD is dropped, never an error (RFC 9001 §5.5).
pub proof fn lemma_allowed_open_err_rejects(pkt: Seq<u8>, kind: PacketKind, o: nat, k: SpecKeys, largest: Option<u64>, c: u64)
    requires
        rfc_open(pkt, kind, o, k, largest) is None,
    ensures
        !allowed_open_err(pkt, kind, o, k, largest, c),
{
}

/// `allowed_unprotect_err` is not vacuous: nothing over the largest UDP payload we take closes the connection.
pub proof fn lemma_allowed_unprotect_err_rejects(b: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>, c: u64)
    requires
        b.len() > MAX_UDP_PAYLOAD,
    ensures
        !allowed_unprotect_err(b, keys, largest, c),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# For example, if decryption fails (because the keys are not available
//# or for any other reason), the receiver MAY either discard or buffer
//# the packet for later processing and MUST attempt to process the
//# remaining packets.
/// How far the packet at the front of `b` goes: to the end its header names, else to the end of `b`.
pub open spec fn front_len(b: Seq<u8>) -> nat {
    match rfc_header(b, LOCAL_CID_LEN as nat) {
        Some(SpecHeader::Long { packet_end, .. }) => packet_end,
        _ => b.len(),
    }
}

/// `r`, the error of what lies behind, or `e` if nothing there is in error.
pub open spec fn last_error(e: Option<(u64, SpecPlain)>, r: Option<(u64, SpecPlain)>) -> Option<(u64, SpecPlain)> {
    if r is Some {
        r
    } else {
        e
    }
}

/// What removing the protection of the packet at the front of `b` came to (`r`): the packet, if it is to be processed, the bytes it took, and the
/// connection error it is, if it is one.
pub open spec fn walk_step(b: Seq<u8>, r: Result<(Option<SpecPlain>, nat), (u64, SpecPlain)>) -> (Option<SpecPlain>, nat, Option<(u64, SpecPlain)>) {
    match r {
        Ok((p, n)) => (p, n, None),
        Err(e) => (None, front_len(b), Some(e)),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# The receiver of coalesced QUIC packets MUST
//# individually process each QUIC packet and separately acknowledge
//# them, as if they were received as the payload of different UDP
//# datagrams.
/// The packets of `d` from offset `off`, each `rfc_unprotect`ed in turn, and the last error. One in error does not end the walk: it may yet prove a
/// duplicate or late, which is nobody's error, and those behind it were received all the same.
pub open spec fn open_from(
    d: Seq<u8>,
    off: nat,
    keys: Seq<Option<SpecKeyPair>>,
    largest: Seq<Option<u64>>,
) -> (Seq<SpecPlain>, Option<(u64, SpecPlain)>)
    decreases d.len() - off,
{
    if off >= d.len() {
        (Seq::empty(), None)
    } else {
        let b = d.skip(off as int);
        let (p, n, e) = walk_own(d, walk_step(b, rfc_unprotect(b, keys, largest)));
        if n == 0 || off + n > d.len() {
            (Seq::empty(), e)
        } else {
            let r = open_from(d, off + n, keys, largest);
            (
                match p {
                    Some(q) => seq![q] + r.0,
                    None => r.0,
                },
                last_error(e, r.1),
            )
        }
    }
}

/// A received datagram: its packets in order, and the last one in error. A datagram longer than
/// any UDP payload is not opened.
pub open spec fn rfc_open_datagram(
    d: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    largest: Seq<Option<u64>>,
) -> SpecRx {
    if d.len() > MAX_UDP_PAYLOAD {
        SpecRx { packets: Seq::empty(), error: None, reset_tail: None }
    } else {
        let r = open_from(d, 0, keys, largest);
        SpecRx {
            packets: r.0,
            error: r.1,
            reset_tail: if d.len() >= MIN_SHORT_PACKET && rfc_unprotect(d, keys, largest)
                matches Ok((None, _)) {
                Some(d.subrange(d.len() - RESET_TOKEN_LEN, d.len() as int))
            } else {
                None
            },
        }
    }
}

// =============================================================================
// Receive side: proofs
// =============================================================================

/// A datagram whose first packet opens as an Initial begins with that one's header, and it is the first packet opened.
pub proof fn lemma_unprotect_first(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>)
    requires
        rfc_unprotect(d, keys, largest) matches Ok((Some(p), _)) && p.kind is Initial,
    ensures
        ({
            let p = rfc_unprotect(d, keys, largest)->Ok_0.0->0;
            &&& rfc_long_header(d) matches Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. }) && dcid == p.dcid
            &&& rfc_header(d, LOCAL_CID_LEN as nat) == rfc_long_header(d)
            &&& d.len() <= MAX_UDP_PAYLOAD
            &&& p.dcid.len() <= MAX_CID_LEN && p.scid.len() <= MAX_CID_LEN
            &&& rfc_open_datagram(d, keys, largest).packets.len() > 0
            &&& rfc_open_datagram(d, keys, largest).packets[0] == p
        }),
{
    hide(rfc_open);
    lemma_header_bounds(d);
    assert(d.skip(0) =~= d);
    lemma_unprotect_id(d, keys, largest);
}

/// The bounds `rfc_header` guarantees: CIDs of at most 20 bytes, a long packet that ends
/// within `b` after its Packet Number field starts, a short one of at least 21 bytes.
pub proof fn lemma_header_bounds(b: Seq<u8>)
    ensures
        rfc_header(b, LOCAL_CID_LEN as nat) matches Some(
            SpecHeader::Long { dcid, scid, pn_offset, packet_end, .. },
        ) ==> dcid.len() <= MAX_CID_LEN && scid.len() <= MAX_CID_LEN && 7 <= pn_offset
            <= packet_end <= b.len(),
        rfc_header(b, LOCAL_CID_LEN as nat) matches Some(SpecHeader::Short { dcid, pn_offset })
            ==> dcid.len() == LOCAL_CID_LEN && pn_offset == 1 + LOCAL_CID_LEN && b.len()
            >= MIN_SHORT_PACKET,
{
    hide(rfc_varint_decode);
    if b.len() > 0 && b[0] & 0x80u8 != 0 && rfc_long_header(b) is Some {
        let d = b[5] as int;
        let s = b[6 + d] as int;
        let p = 7 + d + s;
        if let Some(SpecHeader::Long { ty, .. }) = rfc_long_header(b) {
            match rfc_token(b, ty, p) {
                Some((t, q)) => {
                    if ty == LongType::Initial {
                        lemma_decode_len_bounds(b.skip(p));
                    }
                    lemma_decode_len_bounds(b.skip(q));
                },
                None => {},
            }
        }
    }
}

/// What every `rfc_open` result satisfies: a packet number within `PN_MAX`, frames as
/// `parse_payload` returns them, and an error code of FRAME_ENCODING_ERROR or PROTOCOL_VIOLATION.
pub(crate) proof fn lemma_open_wf(pkt: Seq<u8>, kind: PacketKind, o: nat, k: SpecKeys, largest: Option<u64>)
    requires
        o + 20 <= pkt.len(),
        !pn_exhausted(largest),
    ensures
        rfc_open(pkt, kind, o, k, largest) matches Some((pn, res)) ==> pn <= PN_MAX
            && (res matches Ok(fs) ==> frames_received(fs, kind))
            && (res matches Err(c) ==> c == FRAME_ENCODING_ERROR || c == PROTOCOL_VIOLATION),
{
    hide(spec_aes128_encrypt);
    hide(spec_gcm_open);
    hide(rfc_payload);
    hide(rfc_decode_pn);
    let u = rfc_hp_remove(pkt, o, rfc_hp_mask(k.hp, rfc_sample(pkt, o)));
    assert(u.len() == pkt.len());
    let b0 = u[0];
    let n = spec_pn_len(b0);
    assert(1 <= n <= 4) by (bit_vector)
        requires
            n == ((b0 & 3u8) + 1) as u8,
    ;
    let s = u.subrange(o as int, o + n);
    lemma_be_val_bound(s);
    lemma2_to64();
    assert(pow2(8 * n as nat) <= pow2(32)) by {
        lemma_pow2_adds(8 * n as nat, 8 * (4 - n) as nat);
        lemma_pow2_pos(8 * (4 - n) as nat);
    }
    lemma_decode_pn_bound(largest, be_val(s) as u64, n);
    if let Some((pn, _)) = rfc_open(pkt, kind, o, k, largest) {
        let pn_i = rfc_decode_pn(largest, be_val(s) as u64, 8 * n as nat);
        assert(pn == pn_i as u64);
        let e = (o + n) as int;
        let ct = u.subrange(e, pkt.len() as int);
        if let Some(pt) = spec_gcm_open(k.key, rfc_nonce(k.iv, pn), u.take(e), ct) {
            theorem_payload_received_wf(pt, kind);
            theorem_payload_error_codes(pt, kind);
        }
    }
}

/// The facts `Connection` relies on (3d's `accept`, `on_datagram` and `close` require them):
/// a drop or packet consumes 1 to `b.len()` bytes, and a 1-RTT packet all of them; every packet
/// and error header is `plain_wf`; every error code fits a varint, and is FRAME_ENCODING_ERROR or PROTOCOL_VIOLATION.
pub proof fn lemma_unprotect_wf(
    b: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    largest: Seq<Option<u64>>,
)
    requires
        keys.len() == 3,
        largest.len() == 3,
    ensures
        rfc_unprotect(b, keys, largest) matches Ok((_, n)) ==> (b.len() > 0 ==> 0 < n <= b.len()),
        rfc_unprotect(b, keys, largest) matches Ok((Some(p), n)) ==> plain_wf(p)
            && (p.kind is OneRtt ==> n == b.len()),
        rfc_unprotect(b, keys, largest) matches Err((c, h)) ==> c <= VARINT_MAX && plain_wf(h) && (c == FRAME_ENCODING_ERROR || c == PROTOCOL_VIOLATION),
        // A long header within a UDP payload: any packet or drop consumes exactly `packet_end`
        // (RFC 9000 §12.2), and 0-RTT is dropped whatever the keys (RFC 9001 §4.6.2).
        b.len() <= MAX_UDP_PAYLOAD ==> (rfc_header(b, LOCAL_CID_LEN as nat) matches Some(
            SpecHeader::Long { ty, packet_end, .. },
        ) ==> (rfc_unprotect(b, keys, largest) matches Ok((_, n)) ==> n == packet_end) && (ty
            is ZeroRtt ==> rfc_unprotect(b, keys, largest) == Ok::<
            (Option<SpecPlain>, nat),
            (u64, SpecPlain),
        >((None, packet_end)))),
{
    hide(rfc_open);
    hide(rfc_header);
    lemma_header_bounds(b);
    if b.len() <= MAX_UDP_PAYLOAD {
        match rfc_header(b, LOCAL_CID_LEN as nat) {
            Some(SpecHeader::Long { ty, dcid, scid, token, pn_offset, packet_end }) => {
                if !(ty is ZeroRtt) {
                    let kind = if ty is Initial {
                        PacketKind::Initial
                    } else {
                        PacketKind::Handshake
                    };
                    let pkt = b.take(packet_end as int);
                    if let Some(kp) = keys[space_idx(kind)] {
                        if !(pkt.len() < pn_offset + 20 || pn_exhausted(largest[space_idx(kind)])) {
                            lemma_open_wf(pkt, kind, pn_offset, kp.rx, largest[space_idx(kind)]);
                        }
                    }
                }
            },
            Some(SpecHeader::Short { dcid, pn_offset }) => {
                if let Some(kp) = keys[2] {
                    if !(b.len() < pn_offset + 20 || pn_exhausted(largest[2])) {
                        lemma_open_wf(b, PacketKind::OneRtt, pn_offset, kp.rx, largest[2]);
                    }
                }
            },
            _ => {},
        }
    }
}

/// Decoding a varint reads only the bytes it occupies.
proof fn lemma_decode_same(x: Seq<u8>, y: Seq<u8>, n: nat)
    requires
        rfc_varint_decode(x) matches Some((m, _)) && m == n,
        n <= y.len(),
        y.take(n as int) == x.take(n as int),
    ensures
        rfc_varint_decode(y) == rfc_varint_decode(x),
{
    lemma_decode_len_bounds(x);
    assert(y[0] == y.take(n as int)[0]);
    assert(x[0] == x.take(n as int)[0]);
    assert(y.subrange(1, n as int) =~= y.take(n as int).subrange(1, n as int));
    assert(x.subrange(1, n as int) =~= x.take(n as int).subrange(1, n as int));
}

/// `rfc_header` reads only what header protection leaves alone: the length, byte 0's high
/// nibble (long) or 3 high bits (short), and the bytes before the Packet Number field at `o`.
pub(crate) proof fn lemma_header_frame(a: Seq<u8>, u: Seq<u8>, o: nat)
    requires
        (rfc_header(u, LOCAL_CID_LEN as nat) matches Some(SpecHeader::Long { pn_offset, .. })
            && pn_offset == o) || (rfc_header(u, LOCAL_CID_LEN as nat) matches Some(
            SpecHeader::Short { pn_offset, .. },
        ) && pn_offset == o),
        a.len() == u.len(),
        u.len() > 0 && u[0] & 0x80u8 != 0 ==> a[0] & 0xf0u8 == u[0] & 0xf0u8,
        u.len() > 0 && u[0] & 0x80u8 == 0 ==> a[0] & 0xe0u8 == u[0] & 0xe0u8,
        a.subrange(1, o as int) == u.subrange(1, o as int),
    ensures
        rfc_header(a, LOCAL_CID_LEN as nat) == rfc_header(u, LOCAL_CID_LEN as nat),
{
    hide(rfc_varint_decode);
    let (a0, u0) = (a[0], u[0]);
    assert forall|i: int| 1 <= i < o implies a[i] == u[i] by {
        assert(a.subrange(1, o as int)[i - 1] == a[i]);
        assert(u.subrange(1, o as int)[i - 1] == u[i]);
    }
    if u0 & 0x80u8 == 0 {
        assert(a0 & 0x80u8 == 0 && (a0 & 0x40u8 == 0) == (u0 & 0x40u8 == 0)) by (bit_vector)
            requires
                a0 & 0xe0u8 == u0 & 0xe0u8,
                u0 & 0x80u8 == 0,
        ;
        assert(a.subrange(1, 1 + LOCAL_CID_LEN as int) =~= u.subrange(1, 1 + LOCAL_CID_LEN as int));
    } else {
        assert(a0 & 0x80u8 != 0 && (a0 & 0x40u8 == 0) == (u0 & 0x40u8 == 0) && (a0 >> 4u8) & 3u8
            == (u0 >> 4u8) & 3u8) by (bit_vector)
            requires
                a0 & 0xf0u8 == u0 & 0xf0u8,
                u0 & 0x80u8 != 0,
        ;
        let d = u[5] as int;
        let s = u[6 + d] as int;
        let p = 7 + d + s;
        let ty = spec_long_type(u0).unwrap();
        let (token, q) = rfc_token(u, ty, p).unwrap();
        if ty == LongType::Initial {
            lemma_decode_len_bounds(u.skip(p));
            let n = rfc_varint_decode(u.skip(p)).unwrap().0;
            assert(a.skip(p).take(n as int) =~= u.skip(p).take(n as int));
            lemma_decode_same(u.skip(p), a.skip(p), n);
            assert(a.subrange(p + n, q) =~= u.subrange(p + n, q));
        }
        assert(rfc_token(a, ty, p) == rfc_token(u, ty, p));
        lemma_decode_len_bounds(u.skip(q));
        let m = rfc_varint_decode(u.skip(q)).unwrap().0;
        assert(a.skip(q).take(m as int) =~= u.skip(q).take(m as int));
        lemma_decode_same(u.skip(q), a.skip(q), m);
        assert(spec_version(a) == spec_version(u));
        assert(a.subrange(6, 6 + d) =~= u.subrange(6, 6 + d));
        assert(a.subrange(7 + d, p) =~= u.subrange(7 + d, p));
    }
}

/// The header protection mask is 5 bytes.
pub(crate) proof fn lemma_mask_len(hp: Seq<u8>, s: Seq<u8>)
    ensures
        rfc_hp_mask(hp, s).len() == 5,
{
    hide(aes128_rounds);
}

/// The protected packet: `w`, the header and AEAD output, under header protection whose
/// sample is the same before and after.
proof fn lemma_protected_shape(p: SpecOutPacket, k: SpecKeys, kp: bool)
    requires
        protect_ok(p),
    ensures
        ({
            let h = spec_header_bytes_kp(p, kp);
            let o = (h.len() - p.pn_len) as nat;
            let w = h + spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
            let mask = rfc_hp_mask(k.hp, rfc_sample(w, o));
            &&& w.len() == out_packet_len(p)
            &&& 1 <= o
            &&& o + 20 <= w.len()
            &&& mask.len() == 5
            &&& rfc_protect_g(p, k, kp) == rfc_hp_apply(w, o, mask)
            &&& rfc_sample(rfc_protect_g(p, k, kp), o) == rfc_sample(w, o)
            &&& rfc_protect_g(p, k, kp).len() == w.len()
            &&& rfc_protect_g(p, k, kp).subrange(1, o as int) == w.subrange(1, o as int)
            &&& (w[0] & 0x80u8 == 0x80u8 ==> rfc_protect_g(p, k, kp)[0] & 0xf0u8 == w[0] & 0xf0u8)
            &&& (w[0] & 0x80u8 != 0x80u8 ==> rfc_protect_g(p, k, kp)[0] & 0xe0u8 == w[0] & 0xe0u8)
        }),
{
    let h = spec_header_bytes_kp(p, kp);
    let o = (h.len() - p.pn_len) as nat;
    let pt = spec_plaintext(p);
    let w = h + spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, pt);
    let mask = rfc_hp_mask(k.hp, rfc_sample(w, o));
    lemma_header_len(p);
    lemma_protect_g(p, k, kp);
    lemma_gcm_open_seal(k.key, rfc_nonce(k.iv, p.pn), h, pt);
    assert(pt.len() == plaintext_len(p));
    lemma_mask_len(k.hp, rfc_sample(w, o));
    lemma_hp_frame(w, o, mask);
}

pub(crate) proof fn lemma_header_long(b: Seq<u8>)
    requires
        b.len() > 0,
        b[0] & 0x80u8 != 0,
    ensures
        rfc_header(b, LOCAL_CID_LEN as nat) == rfc_long_header(b),
{
    hide(rfc_long_header);
}

/// The facts both header lemmas start from: the unprotected `w + rest` and the protected
/// `prot + rest` agree on bytes 1 to `o`.
proof fn lemma_protected_prefix(p: SpecOutPacket, k: SpecKeys, kp: bool, rest: Seq<u8>)
    requires
        protect_ok(p),
    ensures
        ({
            let h = spec_header_bytes_kp(p, kp);
            let o = (h.len() - p.pn_len) as nat;
            let w = h + spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
            let prot = rfc_protect_g(p, k, kp);
            &&& (prot + rest).len() == (w + rest).len()
            &&& (prot + rest).subrange(1, o as int) == (w + rest).subrange(1, o as int)
            &&& (prot + rest)[0] == prot[0]
            &&& (w + rest)[0] == w[0] == h[0]
            &&& spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p)).len()
                == plaintext_len(p) + AEAD_TAG_LEN
        }),
{
    let h = spec_header_bytes_kp(p, kp);
    let o = (h.len() - p.pn_len) as nat;
    let pt = spec_plaintext(p);
    let w = h + spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, pt);
    let prot = rfc_protect_g(p, k, kp);
    lemma_protected_shape(p, k, kp);
    lemma_header_len(p);
    lemma_protect_g(p, k, kp);
    lemma_gcm_open_seal(k.key, rfc_nonce(k.iv, p.pn), h, pt);
    assert(pt.len() == plaintext_len(p));
    assert((prot + rest).subrange(1, o as int) =~= prot.subrange(1, o as int));
    assert((w + rest).subrange(1, o as int) =~= w.subrange(1, o as int));
}

/// A protected long header parses as the unprotected one does (3b's round trip).
proof fn lemma_protected_long(p: SpecOutPacket, k: SpecKeys, kp: bool, rest: Seq<u8>)
    requires
        protect_ok(p),
        !(p.kind is OneRtt),
    ensures
        rfc_header(rfc_protect_g(p, k, kp) + rest, LOCAL_CID_LEN as nat) == Some(
            SpecHeader::Long {
                ty: long_ty(p.kind),
                dcid: p.dcid,
                scid: p.scid,
                token: Seq::empty(),
                pn_offset: (spec_header_bytes_kp(p, kp).len() - p.pn_len) as nat,
                packet_end: out_packet_len(p),
            },
        ),
{
    let h = spec_header_bytes_kp(p, kp);
    let n = p.pn_len;
    let o = (h.len() - n) as nat;
    let c = spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
    let w = h + c;
    let prot = rfc_protect_g(p, k, kp);
    lemma_protected_shape(p, k, kp);
    lemma_protected_prefix(p, k, kp, rest);
    lemma_header_len(p);
    lemma_protect_g(p, k, kp);
    let ty = long_ty(p.kind);
    theorem_long_header_roundtrip(ty, p.dcid, p.scid, p.pn, n, c, rest);
    bv_long_first_byte(long_type_code(ty), (n - 1) as u8);
    let b0 = h[0];
    assert(b0 & 0x80u8 == 0x80u8) by (bit_vector)
        requires
            b0 & 0x80u8 != 0,
    ;
    lemma_header_long(w + rest);
    lemma_header_frame(prot + rest, w + rest, o);
}

/// A protected short header parses as the unprotected one does (3b's round trip).
proof fn lemma_protected_short(p: SpecOutPacket, k: SpecKeys, kp: bool)
    requires
        protect_ok(p),
        p.kind is OneRtt,
        p.dcid.len() == LOCAL_CID_LEN,
    ensures
        rfc_header(rfc_protect_g(p, k, kp), LOCAL_CID_LEN as nat) == Some(
            SpecHeader::Short {
                dcid: p.dcid,
                pn_offset: (spec_header_bytes_kp(p, kp).len() - p.pn_len) as nat,
            },
        ),
{
    let h = spec_header_bytes_kp(p, kp);
    let n = p.pn_len;
    let o = (h.len() - n) as nat;
    let c = spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
    let w = h + c;
    let e = Seq::<u8>::empty();
    let prot = rfc_protect_g(p, k, kp);
    lemma_protected_shape(p, k, kp);
    lemma_protected_prefix(p, k, kp, e);
    lemma_header_len(p);
    lemma_protect_g(p, k, kp);
    lemma_pn_roundtrip(p.pn, n as nat);
    theorem_short_header_roundtrip(p.dcid, kp, p.spin, p.pn, n, c);
    bv_short_first_byte(
        if p.spin {
            0x20u8
        } else {
            0u8
        },
        if kp {
            0x04u8
        } else {
            0u8
        },
        (n - 1) as u8,
    );
    assert(prot + e =~= prot);
    assert(w + e =~= w);
    lemma_header_frame(prot, w, o);
}

/// The end of `a + c` is `c`.
pub(crate) proof fn lemma_tail(a: Seq<u8>, c: Seq<u8>)
    ensures
        (a + c).subrange((a + c).len() - c.len(), (a + c).len() as int) == c,
{
    assert((a + c).subrange((a + c).len() - c.len(), (a + c).len() as int) =~= c);
}

/// `lemma_header_pn` for a short header.
proof fn lemma_header_pn_short(p: SpecOutPacket, kp: bool)
    requires
        protect_ok(p),
        p.kind is OneRtt,
    ensures
        ({
            let h = spec_header_bytes_kp(p, kp);
            &&& spec_pn_len(h[0]) == p.pn_len
            &&& spec_reserved_bits_zero(h[0], !(p.kind is OneRtt))
            &&& h.subrange(h.len() - p.pn_len, h.len() as int) == pn_be(p.pn, p.pn_len as nat)
        }),
{
    hide(pn_be);
    let h = spec_header_bytes_kp(p, kp);
    let n = p.pn_len;
    let b0 = h[0];
    let c = pn_be(p.pn, n as nat);
    lemma_pn_roundtrip(p.pn, n as nat);
    bv_short_first_byte(
        if p.spin {
            0x20u8
        } else {
            0u8
        },
        if kp {
            0x04u8
        } else {
            0u8
        },
        (n - 1) as u8,
    );
    let a = seq![b0] + p.dcid;
    assert(h =~= a + c);
    lemma_tail(a, c);
}

/// `lemma_header_pn` for a long header.
proof fn lemma_header_pn_long(p: SpecOutPacket, kp: bool)
    requires
        protect_ok(p),
        !(p.kind is OneRtt),
    ensures
        ({
            let h = spec_header_bytes_kp(p, kp);
            &&& spec_pn_len(h[0]) == p.pn_len
            &&& spec_reserved_bits_zero(h[0], !(p.kind is OneRtt))
            &&& h.subrange(h.len() - p.pn_len, h.len() as int) == pn_be(p.pn, p.pn_len as nat)
        }),
{
    hide(pn_be);
    hide(spec_varint);
    let h = spec_header_bytes_kp(p, kp);
    let n = p.pn_len;
    let c = pn_be(p.pn, n as nat);
    lemma_pn_roundtrip(p.pn, n as nat);
    let ty = long_ty(p.kind);
    bv_long_first_byte(long_type_code(ty), (n - 1) as u8);
    let a = spec_long_head(ty, p.dcid, p.scid, n) + spec_token_field(ty) + spec_varint(
        (n + (plaintext_len(p) + AEAD_TAG_LEN)) as u64,
    );
    assert(h =~= a + c);
    lemma_tail(a, c);
}

/// What `rfc_open` reads of the unprotected header: the packet number length and zero
/// reserved bits from byte 0, and the packet number at the end.
proof fn lemma_header_pn(p: SpecOutPacket, kp: bool)
    requires
        protect_ok(p),
    ensures
        ({
            let h = spec_header_bytes_kp(p, kp);
            &&& spec_pn_len(h[0]) == p.pn_len
            &&& spec_reserved_bits_zero(h[0], !(p.kind is OneRtt))
            &&& h.subrange(h.len() - p.pn_len, h.len() as int) == pn_be(p.pn, p.pn_len as nat)
        }),
{
    if p.kind is OneRtt {
        lemma_header_pn_short(p, kp);
    } else {
        lemma_header_pn_long(p, kp);
    }
}

/// Header protection removed with the same key: the header and the sealed payload, as they were (split from `lemma_protected_open` for the rlimit).
proof fn lemma_protected_bare(p: SpecOutPacket, k: SpecKeys, kp: bool)
    requires
        protect_ok(p),
    ensures
        ({
            let (h, pkt, n) = (spec_header_bytes_kp(p, kp), rfc_protect_g(p, k, kp), p.pn_len);
            let c = spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
            let o = (h.len() - n) as nat;
            let u = rfc_hp_remove(pkt, o, rfc_hp_mask(k.hp, rfc_sample(pkt, o)));
            &&& h.len() >= n + 1
            &&& spec_pn_len(u[0]) == n
            &&& spec_reserved_bits_zero(u[0], !(p.kind is OneRtt))
            &&& be_val(u.subrange(o as int, o + n)) == (p.pn as nat) % pow2(8 * n as nat)
            &&& u.take(o + n) == h
            &&& u.subrange(o + n, pkt.len() as int) == c
        }),
{
    hide(spec_aes128_encrypt);
    hide(spec_gcm_seal);
    hide(spec_gcm_open);
    hide(rfc_payload);
    hide(rfc_header);
    hide(rfc_protect_g);
    hide(rfc_hp_remove);
    hide(rfc_hp_apply);
    hide(rfc_decode_pn);
    hide(pn_be);
    hide(be_val);
    hide(spec_header_bytes_kp);
    let h = spec_header_bytes_kp(p, kp);
    let n = p.pn_len;
    let o = (h.len() - n) as nat;
    let c = spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
    let w = h + c;
    let mask = rfc_hp_mask(k.hp, rfc_sample(w, o));
    lemma_protected_shape(p, k, kp);
    lemma_header_len(p);
    lemma_protect_g(p, k, kp);
    lemma_hp_roundtrip(w, o, mask);
    lemma_header_pn(p, kp);
    lemma_pn_roundtrip(p.pn, n as nat);
    assert(w[0] == h[0]);
    assert(w.subrange(o as int, o + n) =~= h.subrange(o as int, h.len() as int));
    assert(w.take(o + n) =~= h);
    assert(w.subrange(o + n, w.len() as int) =~= c);
}

/// Removing protection with the same keys gives back the packet number and the frames.
proof fn lemma_protected_open(p: SpecOutPacket, k: SpecKeys, kp: bool, largest: Option<u64>)
    requires
        protect_ok(p),
        forall|i: int| 0 <= i < p.frames.len() ==> !(#[trigger] p.frames[i] is HandshakeDone),
        expected_pn(largest) - pow2((8 * p.pn_len - 1) as nat) < p.pn <= expected_pn(largest)
            + pow2((8 * p.pn_len - 1) as nat),
    ensures
        rfc_open(
            rfc_protect_g(p, k, kp),
            p.kind,
            (spec_header_bytes_kp(p, kp).len() - p.pn_len) as nat,
            k,
            largest,
        ) == Some((p.pn, Ok::<Seq<SpecFrame>, u64>(non_padding(p.frames)))),
{
    hide(spec_aes128_encrypt);
    hide(spec_gcm_seal);
    hide(spec_gcm_open);
    hide(rfc_payload);
    hide(rfc_header);
    hide(rfc_protect_g);
    hide(rfc_hp_remove);
    hide(rfc_hp_apply);
    hide(rfc_decode_pn);
    hide(pn_be);
    hide(be_val);
    hide(spec_header_bytes_kp);
    hide(rfc_hp_mask);
    let h = spec_header_bytes_kp(p, kp);
    let pt = spec_plaintext(p);
    lemma_protected_bare(p, k, kp);
    theorem_decode_pn_recovers(p.pn, largest, p.pn_len);
    lemma_gcm_open_seal(k.key, rfc_nonce(k.iv, p.pn), h, pt);
    theorem_payload_padded(p.frames, p.padding, p.kind);
}

/// `theorem_unprotect_protect` under either Key Phase bit (RFC 9001 §6): `rfc_unprotect` reads a packet of the second phase
/// as one of the first.
pub proof fn theorem_unprotect_protect_g(
    p: SpecOutPacket,
    k: SpecKeyPair,
    kp: bool,
    keys: Seq<Option<SpecKeyPair>>,
    largest: Seq<Option<u64>>,
    rest: Seq<u8>,
)
    requires
        protect_ok(p),
        keys[space_idx(p.kind)] == Some(k),
        forall|i: int| 0 <= i < p.frames.len() ==> !(#[trigger] p.frames[i] is HandshakeDone),
        p.kind is OneRtt ==> p.dcid.len() == LOCAL_CID_LEN && rest.len() == 0,
        largest[space_idx(p.kind)] matches Some(l) ==> l < PN_MAX,
        expected_pn(largest[space_idx(p.kind)]) - pow2((8 * p.pn_len - 1) as nat) < p.pn
            <= expected_pn(largest[space_idx(p.kind)]) + pow2((8 * p.pn_len - 1) as nat),
        out_packet_len(p) + rest.len() <= MAX_UDP_PAYLOAD,
    ensures
        rfc_unprotect(rfc_protect_g(p, k.rx, kp) + rest, keys, largest) == Ok::<
            (Option<SpecPlain>, nat),
            (u64, SpecPlain),
        >(
            (
                Some(
                    SpecPlain {
                        kind: p.kind,
                        dcid: p.dcid,
                        scid: p.scid,
                        token: Seq::empty(),
                        pn: p.pn,
                        frames: non_padding(p.frames),
                    },
                ),
                out_packet_len(p),
            ),
        ),
{
    hide(spec_aes128_encrypt);
    hide(spec_gcm_seal);
    hide(rfc_open);
    hide(rfc_protect_g);
    hide(rfc_header);
    let o = (spec_header_bytes_kp(p, kp).len() - p.pn_len) as nat;
    let prot = rfc_protect_g(p, k.rx, kp);
    let b = prot + rest;
    lemma_protected_shape(p, k.rx, kp);
    if p.kind is OneRtt {
        lemma_protected_short(p, k.rx, kp);
    } else {
        lemma_protected_long(p, k.rx, kp, rest);
    }
    lemma_protected_open(p, k.rx, kp, largest[space_idx(p.kind)]);
    assert(b.take(out_packet_len(p) as int) =~= prot);
    if p.kind is OneRtt {
        assert(b =~= prot);
        assert(p.scid =~= Seq::<u8>::empty());
    }
}

/// Unprotecting what `protect` wrote with the same keys gives back the packet: its header
/// fields, packet number and frames (PADDING dropped), consuming exactly the packet, whatever
/// follows it in the datagram. Needs: the packet number within half a window of the largest
/// one processed (`theorem_decode_pn_recovers`), no HANDSHAKE_DONE (a server rejects it), our
/// connection ID length on a short header, which ends the datagram, and a datagram within
/// `MAX_UDP_PAYLOAD`.
#[verifier::spinoff_prover]
pub proof fn theorem_unprotect_protect(
    p: SpecOutPacket,
    k: SpecKeyPair,
    keys: Seq<Option<SpecKeyPair>>,
    largest: Seq<Option<u64>>,
    rest: Seq<u8>,
)
    requires
        protect_ok(p),
        keys[space_idx(p.kind)] == Some(k),
        forall|i: int| 0 <= i < p.frames.len() ==> !(#[trigger] p.frames[i] is HandshakeDone),
        p.kind is OneRtt ==> p.dcid.len() == LOCAL_CID_LEN && rest.len() == 0,
        largest[space_idx(p.kind)] matches Some(l) ==> l < PN_MAX,
        expected_pn(largest[space_idx(p.kind)]) - pow2((8 * p.pn_len - 1) as nat) < p.pn
            <= expected_pn(largest[space_idx(p.kind)]) + pow2((8 * p.pn_len - 1) as nat),
        out_packet_len(p) + rest.len() <= MAX_UDP_PAYLOAD,
    ensures
        rfc_unprotect(rfc_protect(p, k.rx) + rest, keys, largest) == Ok::<
            (Option<SpecPlain>, nat),
            (u64, SpecPlain),
        >(
            (
                Some(
                    SpecPlain {
                        kind: p.kind,
                        dcid: p.dcid,
                        scid: p.scid,
                        token: Seq::empty(),
                        pn: p.pn,
                        frames: non_padding(p.frames),
                    },
                ),
                out_packet_len(p),
            ),
        ),
{
    hide(rfc_unprotect);
    lemma_protect_g(p, k.rx, false);
    theorem_unprotect_protect_g(p, k, false, keys, largest, rest);
}

// =============================================================================
// Receive side: exec
// =============================================================================

/// HP removal, packet number recovery and AEAD on the packet `pkt`: the CT root `pkt_ct::open_ct` (RFC 9001
/// §9.5), then, once AEAD has accepted the packet, `parse_opened`.
#[verifier::spinoff_prover]
pub(crate) fn open_one(pkt: &[u8], kind: PacketKind, o: usize, k: &PacketKeys, largest: Option<u64>, Tracked(bud): Tracked<&mut Budget>) -> (r:
    (Option<(u64, Result<Vec<Frame>, u64>)>, Ghost<nat>, Ghost<nat>))
    requires
        o >= 1,
        o + 20 <= pkt.len() <= MAX_UDP_PAYLOAD,
        !pn_exhausted(largest),
    ensures
        final(bud).n() == old(bud).n(),
        sized() ==> final(bud).asked() <= old(bud).asked() + m_open_ct(pkt@.len()) + m_payload(pkt@.len()),
        open_view(r.0) == rfc_open(pkt@, kind, o as nat, k@, largest),
        r.0 is Some ==> match (r.0->0).1 {
            Err(c) => allowed_open_err(pkt@, kind, o as nat, k@, largest, c),
            Ok(_) => true,
        },
        // the CT root's work, and the payload's parse (tr-51)
        r.1@ <= c_open_ct(pkt@.len()),
        r.2@ <= c_payload(pkt@.len()),
{
    hide(rfc_open);
    hide(rfc_open_ct);
    let tracked mut rm;
    proof {
        rm = bud.room(m_open_ct(pkt@.len()));
    }
    let (opened, w) = open_ct(pkt, o, k, largest, Tracked(&mut rm));
    match opened {
        // A packet that fails AEAD is discarded (RFC 9001 §5.5).
        None => {
            proof {
                lemma_open_none(pkt@, kind, o as nat, k@, largest);
            }
            (None, w, Ghost(0))
        },
        Some((pn, b0, v)) => {
            let (r, wp) = parse_opened(Ghost(pkt@), kind, Ghost(o as nat), Ghost(k@), Ghost(largest), pn, b0, &v, Tracked(bud));
            (Some((pn, r)), w, wp)
        },
    }
}

/// No packet where the AEAD refuses it.
pub(crate) proof fn lemma_open_none(pkt: Seq<u8>, kind: PacketKind, o: nat, k: SpecKeys, largest: Option<u64>)
    ensures
        rfc_open_ct(pkt, o, k, largest) is None ==> rfc_open(pkt, kind, o, k, largest) is None,
{
}

/// What an open packet holds (`rfc_open` past the AEAD): the plaintext `v`'s own length, the reserved bits of the first byte
/// `b0`, the payload.
#[verifier::spinoff_prover]
pub(crate) fn parse_opened(Ghost(pkt): Ghost<Seq<u8>>, kind: PacketKind, Ghost(o): Ghost<nat>, Ghost(k): Ghost<SpecKeys>,
    Ghost(largest): Ghost<Option<u64>>, pn: u64, b0: u8, v: &Vec<u8>, Tracked(bud): Tracked<&mut Budget>) -> (r: (Result<Vec<Frame>, u64>, Ghost<nat>))
    requires
        o >= 1,
        o + 20 <= pkt.len() <= MAX_UDP_PAYLOAD,
        !pn_exhausted(largest),
        rfc_open_ct(pkt, o, k, largest) matches Some((p, b, pt)) && p == pn && b == b0 && v@ == pt + zeros(
            (spec_pn_len(b0) - 1) as nat,
        ),
    ensures
        final(bud).n() == old(bud).n(),
        sized() ==> final(bud).asked() <= old(bud).asked() + m_payload(pkt.len()),
        open_view(Some((pn, r.0))) == rfc_open(pkt, kind, o, k, largest),
        r.0 matches Err(c) ==> allowed_open_err(pkt, kind, o, k, largest, c),
        r.1@ <= c_payload(pkt.len()),
{
    hide(spec_aes128_encrypt);
    hide(spec_gcm_open);
    hide(rfc_payload);
    hide(rfc_decode_pn);
    let n = first_byte_pn_len(b0);
    let ghost w = rfc_open_ct(pkt, o, k, largest)->Some_0.2;
    assert(v@.len() == w.len() + n - 1);
    let pt = slice_subrange(v.as_slice(), 0, v.len() - (n as usize - 1));
    proof {
        assert(pt@ =~= w);
        lemma_open_ct_len(pkt, o, k, largest);
    }
    let long = match kind {
        PacketKind::OneRtt => false,
        _ => true,
    };
    //= https://www.rfc-editor.org/rfc/rfc9000#section-17.2
    //# An endpoint MUST
    //# treat receipt of a packet that has a non-zero value for these bits
    //# after removing both packet and header protection as a connection
    //# error of type PROTOCOL_VIOLATION.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-17.3.1
    //# An endpoint MUST treat receipt of a
    //# packet that has a non-zero value for these bits, after removing
    //# both packet and header protection, as a connection error of type
    //# PROTOCOL_VIOLATION.
    if !reserved_bits_zero(b0, long) {
        (Err(PROTOCOL_VIOLATION), Ghost(0))
    } else {
        parse_payload(pt, kind, Tracked(bud))
    }
}

/// A `match`, since the cost model's dump has no body for `Option::as_ref`.
fn lend(k: &Option<KeyPair>) -> (r: Option<&KeyPair>)
    ensures
        r.deep_view() == k.deep_view(),
{
    match k {
        Some(k) => Some(k),
        None => None,
    }
}

/// The keys lent, not copied: whoever opens a datagram holds three pointers, and the octets stay in the one place whose
/// owner wipes them (docs/rca/2026-12-23-key-file-on-refusal.md).
pub fn lend_keys(keys: &[Option<KeyPair>; 3]) -> (r: [Option<&KeyPair>; 3])
    ensures
        r.deep_view() == keys.deep_view(),
{
    let r = [lend(&keys[0]), lend(&keys[1]), lend(&keys[2])];
    assert(r.deep_view() =~= keys.deep_view());
    r
}

/// `rfc_unprotect_at`: the drops before any decryption, then `open_one`.
fn unprotect_at(
    pkt: &[u8],
    kind: PacketKind,
    dcid: Vec<u8>,
    scid: Vec<u8>,
    token: Vec<u8>,
    o: usize,
    keys: &[Option<&KeyPair>; 3],
    largest: &[Option<u64>; 3],
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: (Result<(Option<PlainPacket>, usize), (u64, PlainPacket)>, Ghost<nat>, Ghost<nat>))
    requires
        1 <= o <= pkt.len() <= MAX_UDP_PAYLOAD,
    ensures
        final(bud).n() == old(bud).n(),
        pkt@.len() < 21 ==> final(bud).asked() == old(bud).asked(),
        sized() ==> final(bud).asked() <= old(bud).asked() + m_open_pkt(pkt@.len()),
        r.1@ <= c_open_ct(pkt@.len()),
        r.2@ <= c_payload(pkt@.len()),
        r.0 matches Ok((_, n)) ==> n == pkt.len(),
        r.0 matches Ok((Some(_), _)) ==> pkt.len() >= 21,
        unprotect_view(r.0) == rfc_unprotect_at(
            pkt@,
            kind,
            dcid@,
            scid@,
            token@,
            o as nat,
            keys.deep_view(),
            largest@,
        ),
        r.0 matches Err(e) ==> keys.deep_view()[space_idx(kind)] is Some && allowed_open_err(
            pkt@,
            kind,
            o as nat,
            keys.deep_view()[space_idx(kind)]->0.rx,
            largest@[space_idx(kind)],
            e.0,
        ),
{
    hide(rfc_open);
    let si = sidx(kind);
    assert(keys.deep_view()[si as int] == keys@[si as int].deep_view());
    let end = pkt.len();
    let k = match &keys[si] {
        None => return (Ok((None, end)), Ghost(0), Ghost(0)),
        Some(kp) => &kp.rx,
    };
    let exhausted = match largest[si] {
        Some(l) => l >= PN_MAX,
        None => false,
    };
    //= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.2
    //# An endpoint MUST discard packets that are not long enough to contain
    //# a complete sample.
    if end < o + 20 || exhausted {
        return (Ok((None, end)), Ghost(0), Ghost(0));
    }
    let (opened, w, wp) = open_one(pkt, kind, o, k, largest[si], Tracked(bud));
    match opened {
        None => (Ok((None, end)), w, wp),
        Some((pn, Err(c))) => {
            let frames = Vec::new();
            assert(frames_view(frames@) =~= Seq::<SpecFrame>::empty());
            (Err((c, PlainPacket { kind, dcid, scid, token, pn, frames })), w, wp)
        },
        Some((pn, Ok(frames))) => (Ok(
            (Some(PlainPacket { kind, dcid, scid, token, pn, frames }), end),
        ), w, wp),
    }
}

/// The decoders' cost on one packet of `n` bytes (tr-51): its header's and its payload's.
pub open spec fn c_decode(n: nat) -> nat {
    c_header(n) + c_payload(n)
}

/// Removes protection, with its work, from the packet at the front of `b` (RFC 9001 §5.3, §5.4): its header is
/// parsed with our connection ID length, and it is dropped, decrypted and parsed as
/// `rfc_unprotect` says. Packet numbers decode against `largest` in the packet's space.
#[verifier::spinoff_prover]
pub fn unprotect(b: &[u8], keys: &[Option<&KeyPair>; 3], largest: &[Option<u64>; 3], Tracked(bud): Tracked<&mut Budget>) -> (rw: (Result<
    (Option<PlainPacket>, usize),
    (u64, PlainPacket),
>, Ghost<nat>, Ghost<nat>, usize))
    ensures
        final(bud).n() == old(bud).n(),
        // How far the packet goes, one in error too.
        b.len() <= MAX_UDP_PAYLOAD ==> rw.3 == front_len(b@),
        rw.3 as nat == walk_step(b@, unprotect_view(rw.0)).1,
        sized() ==> final(bud).asked() <= old(bud).asked() + 240 * rw.3,
        b.len() > 0 ==> 0 < rw.3 <= b.len(),
        ({
            let r = rw.0;
            &&& unprotect_view(r) == rfc_unprotect(b@, keys.deep_view(), largest@)
            &&& (r matches Ok((_, n)) ==> (b.len() > 0 ==> 0 < n <= b.len()))
            &&& (r matches Ok((Some(p), n)) ==> plain_wf(p@) && (p.kind is OneRtt ==> n == b.len()) && n >= 21)
            &&& (r matches Err((c, h)) ==> c <= VARINT_MAX && plain_wf(h@))
            &&& (b.len() <= MAX_UDP_PAYLOAD ==> (rfc_header(b@, LOCAL_CID_LEN as nat) matches Some(
                SpecHeader::Long { ty, packet_end, .. },
            ) ==> (r matches Ok((_, n)) ==> n == packet_end) && (ty is ZeroRtt
                ==> unprotect_view(r) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>(
                (None, packet_end),
            ))))
            // the CT root's work, linear in the bytes the packet consumed (AEAD-R2), and the decoders' (tr-51)
            &&& rw.1@ <= c_open_ct(rw.3 as nat)
            &&& rw.2@ <= c_decode(rw.3 as nat)
        }),
        rw.0 matches Err(e) ==> allowed_unprotect_err(b@, keys.deep_view(), largest@, e.0),
{
    hide(rfc_unprotect_at);
    hide(rfc_header);
    proof {
        lemma_unprotect_wf(b@, keys.deep_view(), largest@);
        lemma_header_bounds(b@);
    }
    if b.len() > MAX_UDP_PAYLOAD {
        return (Ok((None, b.len())), Ghost(0), Ghost(0), b.len());
    }
    let (h, Ghost(wh)) = parse_header(b, LOCAL_CID_LEN);
    proof {
        bud.ask(header_used(b@, h));
    }
    match h {
        Some(Header::Long { ty, dcid, scid, token, pn_offset, packet_end }) => {
            let kind = match ty {
                // We always reject 0-RTT, so 0-RTT packets are dropped unprocessed (RFC 9001
                // §4.6.2), consuming the packet.
                LongType::ZeroRtt => return (Ok((None, packet_end)), Ghost(0), Ghost(wh), packet_end),
                LongType::Initial => PacketKind::Initial,
                LongType::Handshake => PacketKind::Handshake,
            };
            let pkt = slice_subrange(b, 0, packet_end);
            assert(pkt@ =~= b@.take(packet_end as int));
            let (r, w, Ghost(wp)) = unprotect_at(pkt, kind, dcid, scid, token, pn_offset, keys, largest, Tracked(bud));
            (r, w, Ghost(wh + wp), packet_end)
        },
        Some(Header::Short { dcid, pn_offset }) => {
            let (r, w, Ghost(wp)) = unprotect_at(
                b,
                PacketKind::OneRtt,
                dcid,
                Vec::new(),
                Vec::new(),
                pn_offset,
                keys,
                largest,
                Tracked(bud),
            );
            (r, w, Ghost(wh + wp), b.len())
        },
        _ => (Ok((None, b.len())), Ghost(0), Ghost(wh), b.len()),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# However, the comparison MUST be performed
//# when the first packet in an incoming datagram either cannot be
//# associated with a connection or cannot be decrypted.
/// The last 16 bytes of `d` when its first packet did not decrypt and `d` could be a stateless
/// reset (at least 21 bytes).
fn reset_candidate(d: &[u8], first_dropped: bool) -> (t: Option<[u8; 16]>)
    ensures
        t matches Some(x) ==> x@ == d@.subrange(d.len() - RESET_TOKEN_LEN, d.len() as int),
        t is Some <==> first_dropped && d.len() >= MIN_SHORT_PACKET,
{
    if !first_dropped || d.len() < MIN_SHORT_PACKET {
        return None;
    }
    let s = d.len() - 16;
    let t = [
        d[s],
        d[s + 1],
        d[s + 2],
        d[s + 3],
        d[s + 4],
        d[s + 5],
        d[s + 6],
        d[s + 7],
        d[s + 8],
        d[s + 9],
        d[s + 10],
        d[s + 11],
        d[s + 12],
        d[s + 13],
        d[s + 14],
        d[s + 15],
    ];
    assert(t@ =~= d@.subrange(s as int, d.len() as int));
    Some(t)
}

/// `open_datagram`, with its work. Opens a received datagram: `unprotect` from offset 0, advancing by the bytes each packet
/// consumes, keeping the packets in order and the last error, but none to another connection ID than the first.
// One largest per space for the whole datagram; coalesced same-space packets decode against it.
#[verifier::spinoff_prover]
pub fn open_datagram_w(d: &[u8], keys: &[Option<&KeyPair>; 3], largest: &[Option<u64>; 3], Tracked(bud): Tracked<&mut Budget>) -> (rw: (Rx, Ghost<nat>))
    ensures
        final(bud).n() == old(bud).n(),
        sized() ==> final(bud).asked() <= old(bud).asked() + m_open(d@.len()),
        ({
            let r = rw.0;
            &&& r@ == rfc_open_datagram(d@, keys.deep_view(), largest@)
            &&& (forall|i: int| 0 <= i < r.packets.len() ==> plain_wf(#[trigger] r.packets@[i]@))
            &&& (r.error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@))
            // 3d2 binding: a short header runs to the end of the datagram.
            &&& (forall|i: int|
                0 <= i < r.packets.len() && (#[trigger] r.packets@[i]).kind is OneRtt ==> i
                    == r.packets.len() - 1)
        }),
        // the CT roots' work and the decoders' (tr-51): at most c_open_byte() per byte of d (AEAD-R2)
        rw.1@ <= c_open_byte() * d@.len(),
        d@.len() > MAX_UDP_PAYLOAD ==> rw.1@ == 0,
{
    hide(rfc_unprotect);
    let ghost kd = keys.deep_view();
    let ghost lv = largest@;
    if d.len() > MAX_UDP_PAYLOAD {
        let r = Rx { packets: Vec::new(), error: None, reset_tail: None };
        assert(r@.packets =~= rfc_open_datagram(d@, kd, lv).packets);
        return (r, Ghost(0));
    }
    let ghost mut work: nat = 0;
    // An exact buffer (no growth): a packet kept took at least 21 bytes (`unprotect`).
    let mut packets: CapVec<PlainPacket> = CapVec::new(d.len() / 21 + 1);
    proof {
        bud.ask((d.len() / 21 + 1) as nat * byteq::capvec::slot_bytes::<PlainPacket>());
        lemma_packet_slots((d.len() / 21 + 1) as nat);
    }
    let mut first_dropped = false;
    let mut error: Option<(u64, PlainPacket)> = None;
    let mut off: usize = 0;
    assert(d@.skip(0) =~= d@);
    assert(plains_view(packets@) + open_from(d@, 0, kd, lv).0 =~= open_from(d@, 0, kd, lv).0);
    while off < d.len()
        invariant
            bud.n() == old(bud).n(),
            sized() ==> bud.asked() <= old(bud).asked() + 112 * (d.len() / 21 + 1) + 240 * off,
            off <= d.len() <= MAX_UDP_PAYLOAD,
            packets.wf(),
            packets.cap() == d.len() / 21 + 1,
            21 * packets@.len() <= off,
            kd == keys.deep_view(),
            lv == largest@,
            d@.skip(0) == d@,
            open_from(d@, 0, kd, lv) == (
                plains_view(packets@) + open_from(d@, off as nat, kd, lv).0,
                last_error(error_view(error), open_from(d@, off as nat, kd, lv).1),
            ),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            off == 0 ==> !first_dropped && packets@.len() == 0,
            0 < off < d.len() ==> goes_on(d@),
            off > 0 ==> first_dropped == (rfc_unprotect(d@, kd, lv) matches Ok((None, _))),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            forall|i: int|
                0 <= i < packets@.len() && (#[trigger] packets@[i]).kind is OneRtt ==> i
                    == packets@.len() - 1 && off == d.len(),
            work <= c_open_byte() * off,
        decreases d.len() - off,
    {
        let b = slice_subrange(d, off, d.len());
        assert(b@ =~= d@.skip(off as int));
        let ghost acc = plains_view(packets@);
        let ghost before = off;
        let ghost prev = packets@;
        let ghost err0 = error_view(error);
        let (res, Ghost(wp), Ghost(wd), len) = unprotect(b, keys, largest, Tracked(bud));
        let ghost view = unprotect_view(res);
        proof {
            lemma_unprotect_id(b@, kd, lv);
            lemma_goes_on(b@);
        }
        if off == 0 && matches!(res, Ok((None, _))) {
            first_dropped = true;
        }
        keep_own(d, off, Ghost(b@), res, &mut packets, &mut error);
        proof {
            lemma_open_ct_per_byte(len as nat);
            work = work + wp + wd;
            assert(work <= c_open_byte() * (off + len)) by (nonlinear_arith)
                requires
                    work <= c_open_byte() * off + c_open_byte() * len;
        }
        off = off + len;
        proof {
            let r = open_from(d@, off as nat, kd, lv);
            assert(error_view(error) == last_error(err0, walk_own(d@, walk_step(b@, view)).2));
            let r0 = open_from(d@, before as nat, kd, lv).0;
            assert(plains_view(packets@) + r.0 =~= acc + r0);
        }
    }
    let reset_tail = reset_candidate(d, first_dropped);
    let packets = packets.into_vec();
    let r = Rx { packets, error, reset_tail };
    assert(r@.packets =~= rfc_open_datagram(d@, kd, lv).packets);
    (r, Ghost(work))
}

/// Opens a received datagram (`open_datagram_w` without its work).
pub fn open_datagram(d: &[u8], keys: &[Option<&KeyPair>; 3], largest: &[Option<u64>; 3], Tracked(bud): Tracked<&mut Budget>) -> (r: Rx)
    ensures
        final(bud).n() == old(bud).n(),
        sized() ==> final(bud).asked() <= old(bud).asked() + m_open(d@.len()),
        r@ == rfc_open_datagram(d@, keys.deep_view(), largest@),
        forall|i: int| 0 <= i < r.packets.len() ==> plain_wf(#[trigger] r.packets@[i]@),
        r.error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        // 3d2 binding: a short header runs to the end of the datagram.
        forall|i: int|
            0 <= i < r.packets.len() && (#[trigger] r.packets@[i]).kind is OneRtt ==> i
                == r.packets.len() - 1,
{
    open_datagram_w(d, keys, largest, Tracked(bud)).0
}

/// The CT roots' and the decoders' work per byte of a received datagram: `c_open_ct(n) + c_decode(n) <=
/// c_open_byte() * n` for a packet of `n >= 1` bytes (the constants spread over at least one byte).
pub open spec fn c_open_byte() -> nat {
    0x3_C000
}

/// One packet's opening after its header: the CT roots' work, the choice among a key phase's keys included (`select_ct`,
/// 1-RTT alone), and the payload's parse. It leaves `c_open_byte() * n` room for the header (`lemma_open_ct_per_byte`).
pub open spec fn c_open_pkt(n: nat) -> nat {
    c_select_ct(n) + c_open_ct(n) + c_payload(n)
}

/// The cost of a `n`-byte datagram: `open_datagram_b`'s (`x_open_work`), and its caller's own parse of the first header.
pub open spec fn x_open_datagram(n: nat) -> nat {
    0x4_0000 * n + 1
}

/// `open_datagram_b`'s own cost for a `n`-byte datagram.
pub open spec fn x_open_work(n: nat) -> nat {
    c_open_byte() * n + 1
}

/// `x_open_datagram` holds the opening and one more header parse (an empty datagram's costs nothing).
pub proof fn lemma_open_header(n: nat)
    ensures
        x_open_work(n) <= x_open_datagram(n),
        n >= 1 ==> x_open_work(n) + c_header(n) <= x_open_datagram(n),
{
    assert(c_open_byte() * n == 0x3_C000 * n) by (nonlinear_arith)
        requires
            c_open_byte() == 0x3_C000,
    ;
}

proof fn lemma_open_ct_per_byte(n: nat)
    requires
        n >= 1,
    ensures
        c_open_ct(n) + c_decode(n) <= c_open_byte() * n,
{
}

/// `open_datagram` on the budget (AEAD-R1): the work its CT roots and decoders return, paid in one tick of `c_open_byte()` per
/// byte.
pub fn open_datagram_b(d: &[u8], keys: &[Option<&KeyPair>; 3], largest: &[Option<u64>; 3], Tracked(bud): Tracked<
    &mut Budget,
>) -> (r: Rx)
    requires
        old(bud).n() >= x_open_work(d@.len()),
    ensures
        sized() ==> final(bud).asked() <= old(bud).asked() + m_open(d@.len()),
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()),
        old(bud).n() - final(bud).n() <= x_open_work(d@.len()),
        d@.len() > MAX_UDP_PAYLOAD ==> final(bud).n() == old(bud).n(),
        r@ == rfc_open_datagram(d@, keys.deep_view(), largest@),
        forall|i: int| 0 <= i < r.packets.len() ==> plain_wf(#[trigger] r.packets@[i]@),
        r.error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        // 3d2 binding: a short header runs to the end of the datagram.
        forall|i: int|
            0 <= i < r.packets.len() && (#[trigger] r.packets@[i]).kind is OneRtt ==> i
                == r.packets.len() - 1,
{
    let (r, Ghost(w)) = open_datagram_w(d, keys, largest, Tracked(bud));
    if d.len() <= MAX_UDP_PAYLOAD {
        // at most 0x3_C000 * 65535 + 1 < 2^34
        tick(Tracked(bud), 0x3_C000 * (d.len() as u64) + 1);
        assert(w < 0x3_C000 * d@.len() + 1);
    }
    r
}

} // verus!

/// Test builds only; never prints the candidate reset token.
#[cfg(feature = "test-support")]
impl core::fmt::Debug for Rx {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Rx").field("packets", &self.packets).field("error", &self.error)
            .field("reset_tail", &self.reset_tail.is_some().then_some("redacted")).finish()
    }
}
