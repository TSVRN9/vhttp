//! Packet protection into a buffer reserved up front, on the budget (AEAD-COST; its codec cat-C15-9b4's, AEAD-R3):
//! `protect_c`, `protect_datagram_w` and `protect_datagram_b`. The functional parts are `protect`'s (`protect_bytes`, `scan`).
use vstd::prelude::*;

use crate::aead::*;
use crate::datagram::*;
use crate::pkt_ct::*;
use crate::protect::*;
use crate::codec_c::*;
use crate::codes::*;
use crate::header::*;
use crate::payload::*;
use wire::varint::*;
#[allow(unused_imports)]
use crate::pn::*;
#[allow(unused_imports)]
use crate::hp::*;
#[allow(unused_imports)]
use crypto::aes::*;
#[allow(unused_imports)]
use crypto::gcm::*;
#[allow(unused_imports)]
use crypto::gcm_sel::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;

verus! {

/// The send side's work per byte written (AEAD-COST): `c_seal_ct(t)`'s and the copy into the datagram.
pub open spec fn c_protect_byte() -> nat {
    0x600
}

/// `protect_datagram_b`'s cost.
pub open spec fn x_protect_datagram(d: SpecOutDatagram) -> nat {
    c_protect_byte() * out_datagram_len(d) + c_dgram_pkt() * d.packets.len() + 1
}

/// The codec's share of one packet's protection (cat-C15-9b4, AEAD-R3): the frame and header buffers made at a fixed
/// size (R8: one unit per slot) and filled at 8 units per byte (`codec_c`).
pub open spec fn c_pkt_codec() -> nat {
    0x3000
}

/// One packet's protection into `out` besides its bytes: the codec and the CT root's constant (`c_seal_ct(0)`), and
/// for a 1-RTT packet, charged by its plaintext, the bytes of its header and tag.
pub open spec fn c_protect_pkt() -> nat {
    0x4_C000
}

/// A packet's constant in a datagram's protection: `c_protect_pkt`, the key phase's `can_seal`, and the passes that
/// scan and count the packets.
pub open spec fn c_dgram_pkt() -> nat {
    0x6_0000
}

/// A loop over a datagram's packets at packet `i` (`spent` so far, `li` the bytes before it, `o` its own): a budget of
/// `c_protect_byte()` a byte and `c` a packet still holds its share, and adding the share keeps the form.
pub(crate) proof fn lemma_kept_budget(n0: int, spent: int, lp: int, li: int, o: int, np: int, i: int, c: int)
    requires
        n0 >= c_protect_byte() * lp + c * np,
        spent <= c_protect_byte() * li + c * i,
        li + o <= lp,
        i + 1 <= np,
        0 <= o,
        0 <= c,
    ensures
        n0 - spent >= c_protect_byte() * o + c,
        c_protect_byte() * li + c * i + c_protect_byte() * o + c == c_protect_byte() * (li + o) + c * (i + 1),
{
    let b = c_protect_byte();
    assert(b * lp >= b * li + b * o && c * np >= c * i + c && b * li + b * o == b * (li + o) && c * i + c == c * (i
        + 1)) by (nonlinear_arith)
        requires
            b == 0x600,
            0 <= c,
            li + o <= lp,
            i + 1 <= np,
    ;
}

/// The header through the byte before its Packet Number field into `h`, empty and of room `HDR_CAP` (twin of
/// `header_prefix`): the head serialized for a 1-byte packet number, so its length bits are 0.
#[verifier::spinoff_prover]
fn header_prefix_c(p: &OutPacket, pt_len: usize, kp: bool, h: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        out_packet_sized(p@),
        pt_len == plaintext_len(p@),
        old(h).wf(),
        old(h)@.len() == 0,
        old(h).cap() == HDR_CAP,
        old(bud).n() >= 8 * HDR_CAP,
    ensures
        final(h).wf(),
        final(h).cap() == HDR_CAP,
        hdr_pn_len(final(h)@, p@.pn_len as nat) + pn_be(p@.pn, p@.pn_len as nat) == spec_header_bytes_kp(p@, kp),
        1 <= final(h)@.len() <= HDR_CAP,
        final(h)@[0] & 3 == 0,
        old(bud).n() - final(bud).n() <= 8 * HDR_CAP,
{
    let ghost pv = p@;
    match p.kind {
        PacketKind::OneRtt => {
            let b0: u8 = if p.spin {
                if kp { 0x64 } else { 0x60 }
            } else {
                if kp { 0x44 } else { 0x40 }
            };
            proof {
                lemma_short_prefix(pv.dcid, kp, pv.spin, pv.pn, p.pn_len);
                assert(0x40u8 | 0x20u8 | 4u8 | 0u8 == 0x64u8) by (bit_vector);
                assert(0x40u8 | 0x20u8 | 0u8 | 0u8 == 0x60u8) by (bit_vector);
                assert(0x40u8 | 0u8 | 4u8 | 0u8 == 0x44u8) by (bit_vector);
                assert(0x40u8 | 0u8 | 0u8 | 0u8 == 0x40u8) by (bit_vector);
                assert(b0 == spec_short_first_byte(kp, pv.spin, 1));
            }
            put_u8(b0, h, Tracked(bud));
            put_s(p.dcid.as_slice(), h, Tracked(bud));
            assert(h@ =~= spec_short_header_bytes(pv.dcid, kp, pv.spin, 0, 1).drop_last());
        },
        _ => {
            let initial = match p.kind {
                PacketKind::Initial => true,
                _ => false,
            };
            let ty = if initial {
                LongType::Initial
            } else {
                LongType::Handshake
            };
            let pl = pt_len + AEAD_TAG_LEN;
            proof {
                lemma_long_prefix(ty, pv.dcid, pv.scid, pv.pn, p.pn_len, pl as nat);
                lemma_vlen((p.pn_len as usize + pl) as u64);
                assert(spec_token_field(LongType::Initial) =~= seq![0u8]);
            }
            put_long_head_c(ty, p.dcid.as_slice(), p.scid.as_slice(), 1, h, Tracked(bud));
            let ghost h1 = h@;
            if initial {
                put_u8(0, h, Tracked(bud));
            }
            assert(h@ =~= h1 + spec_token_field(ty));
            put_v((p.pn_len as usize + pl) as u64, h, Tracked(bud));
            assert(h@ =~= spec_long_head(ty, pv.dcid, pv.scid, 1) + (spec_token_field(ty) + spec_varint(
                (p.pn_len as usize + pl) as u64,
            )));
        },
    }
}

/// The header buffer's size: a long header's head (at most 47 bytes), Token Length and a 2-byte Length.
pub const HDR_CAP: usize = 64;

/// `protect_bytes` on the budget, its codec writing into buffers made once at a fixed size (twin of `protect_bytes`):
/// the frames, the header prefix, then the CT root `seal_ct`, whose work it pays.
#[verifier::spinoff_prover]
pub(crate) fn protect_bytes_b(p: &OutPacket, k: &PacketKeys, kp: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Vec<u8>)
    requires
        protect_ok(p@),
        out_packet_len(p@) <= MAX_DATAGRAM,
        old(bud).n() >= c_pkt_codec() + c_seal_ct(out_packet_len(p@)),
    ensures
        r@ == rfc_protect_g(p@, k@, kp),
        rfc_protect_g(p@, k@, kp).len() == out_packet_len(p@),
        r@.len() == out_packet_len(p@),
        out_packet_len(p@) >= 1,
        old(bud).n() - final(bud).n() <= c_pkt_codec() + c_seal_ct(out_packet_len(p@)),
{
    hide(spec_aes128_encrypt);
    hide(gctr);
    hide(ghash);
    hide(spec_gcm_seal);
    hide(spec_header_bytes);
    hide(rfc_hp_apply);
    let ghost pv = p@;
    proof {
        lemma_header_len(pv);
        lemma_rfc_protect_g_len(pv, k@, kp);
        lemma_protect_g(pv, k@, kp);
    }
    let mut f: CapVec<u8> = CapVec::with_slots_b(MAX_DATAGRAM, Tracked(bud));
    serialize_payload_c(p.frames.as_slice(), p.kind, &mut f, Tracked(bud));
    assert(f@ =~= spec_frames_bytes(pv.frames));
    let pt_len = f.len() + p.padding;
    let mut hdr: CapVec<u8> = CapVec::with_slots_b(HDR_CAP, Tracked(bud));
    header_prefix_c(p, pt_len, kp, &mut hdr, Tracked(bud));
    let t = hdr.len() + p.pn_len as usize + pt_len + AEAD_TAG_LEN;
    proof {
        reveal(spec_header_bytes);
        assert(spec_header_bytes_kp(pv, kp).len() == hdr@.len() + pv.pn_len) by {
            lemma_pn_roundtrip(pv.pn, pv.pn_len as nat);
        }
    }
    let (r, Ghost(w)) = seal_ct(k, p.pn, p.pn_len, hdr.as_slice(), f.as_slice(), t);
    // the CT root's work
    tick(Tracked(bud), 1301 * (t as u64) + 240000);
    assert(w <= 1301 * t + 240000);
    proof {
        let n = pv.pn_len as nat;
        assert(f@ + zeros((t - 16 - hdr@.len() - n - f@.len()) as nat) =~= spec_plaintext(pv));
        assert(rfc_seal_ct(k@, pv.pn, n, hdr@, f@, t as nat) == rfc_protect_g(pv, k@, kp));
    }
    r
}

/// `protect` into a buffer reserved up front (no growth), on the budget: `c_protect_pkt()` and `c_protect_byte()` per byte.
pub fn protect_c(p: &OutPacket, k: &PacketKeys, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        protect_ok(p@),
        out_packet_len(p@) <= MAX_DATAGRAM,
        old(out).wf(),
        old(out)@.len() + out_packet_len(p@) <= old(out).cap(),
        old(bud).n() >= c_protect_pkt() + c_protect_byte() * out_packet_len(p@),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + rfc_protect(p@, k@),
        rfc_protect(p@, k@).len() == out_packet_len(p@),
        old(bud).n() - final(bud).n() <= c_protect_pkt() + c_protect_byte() * out_packet_len(p@),
{
    let ghost t = out_packet_len(p@);
    let ghost n0 = bud.n();
    let r = protect_bytes_b(p, k, false, Tracked(bud));
    proof {
        lemma_protect_g(p@, k@, false);
    }
    let _ = out.push_slice_b(r.as_slice(), Tracked(bud));
}

/// Pass 1's share of a packet: its step and its frames' scan.
pub open spec fn c_scan_pkt() -> nat {
    1 + MAX_DATAGRAM as nat
}

/// Pass 1 of `protect_datagram_b` (twin of `scan`), a unit a packet and a frame.
pub(crate) fn scan_b(d: &OutDatagram, keys: &[Option<KeyPair>; 3], Tracked(bud): Tracked<&mut Budget>) -> (r: (bool, bool))
    requires
        out_datagram_len(d@) <= MAX_DATAGRAM,
        old(bud).n() >= c_scan_pkt() * d@.packets.len(),
    ensures
        r.0 == all_keyed(d@.packets, keys.deep_view()),
        r.1 == has_eliciting_initial(d@.packets),
        old(bud).n() - final(bud).n() <= c_scan_pkt() * d@.packets.len(),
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
            packets_len(ps) <= MAX_DATAGRAM,
            kd == keys.deep_view(),
            old(bud).n() >= c_scan_pkt() * ps.len(),
            old(bud).n() - bud.n() <= c_scan_pkt() * i,
            all ==> forall|j: int| 0 <= j < i ==> (#[trigger] kd[space_idx(ps[j].kind)]) is Some,
            !all ==> !all_keyed(ps, kd),
            elic ==> has_eliciting_initial(ps),
            !elic ==> forall|j: int, f: int|
                0 <= j < i && ps[j].kind is Initial && 0 <= f < ps[j].frames.len() ==> !ack_eliciting(
                    spec_frame_type(#[trigger] ps[j].frames[f]),
                ),
        decreases d.packets.len() - i,
    {
        proof {
            assert(c_scan_pkt() * i + c_scan_pkt() <= c_scan_pkt() * ps.len()) by (nonlinear_arith)
                requires
                    i + 1 <= ps.len(),
            ;
        }
        tick(Tracked(bud), 1);
        let p = &d.packets[i];
        assert(ps[i as int] == p@);
        let si = sidx(p.kind);
        assert(kd[si as int] == keys@[si as int].deep_view());
        if keys[si].is_none() {
            all = false;
            assert(kd[space_idx(ps[i as int].kind)] is None);
        }
        proof {
            lemma_packet_le(ps, i as int);
            crate::frame_len::lemma_frames_count(p@.frames);
        }
        if matches!(p.kind, PacketKind::Initial) && is_ack_eliciting_b(p.frames.as_slice(), Tracked(bud)) {
            proof {
                let f = choose|f: int|
                    0 <= f < p.frames@.len() && ack_eliciting(spec_frame_type(#[trigger] p.frames@[f]@));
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
        proof {
            assert(c_scan_pkt() * i == c_scan_pkt() * (i - 1) + c_scan_pkt()) by (nonlinear_arith);
        }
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

/// A packet is no longer than its datagram.
proof fn lemma_packet_le(s: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        out_packet_len(s[i]) <= packets_len(s),
    decreases s.len(),
{
    if i < s.len() - 1 {
        lemma_packet_le(s.drop_last(), i);
        assert(s.drop_last()[i] == s[i]);
    }
}

proof fn lemma_packets_len_prefix(s: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        packets_len(s.take(i)) <= packets_len(s),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.take(i) =~= s);
    } else {
        lemma_packets_len_prefix(s.drop_last(), i);
        assert(s.drop_last().take(i) =~= s.take(i));
    }
}

/// `protect_datagram` into a buffer reserved up front, on the budget: at most `x_protect_datagram`.
#[verifier::spinoff_prover]
pub fn protect_datagram_w(d: &OutDatagram, keys: &[Option<KeyPair>; 3], out: &mut CapVec<u8>, Tracked(bud): Tracked<
    &mut Budget,
>)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        out_datagram_len(d@) <= MAX_DATAGRAM,
        old(bud).n() >= x_protect_datagram(d@),
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + rfc_protect_datagram(d@, keys.deep_view()),
        final(out)@.len() <= old(out)@.len() + out_datagram_len(d@),
        all_keyed(d@.packets, keys.deep_view()) ==> final(out)@.len() == old(out)@.len()
            + out_datagram_len(d@),
        kept_eliciting_initial(d@.packets, keys.deep_view()) && final(out)@.len() > old(out)@.len()
            ==> final(out)@.len() == old(out)@.len() + out_datagram_len(d@),
        old(bud).n() - final(bud).n() <= x_protect_datagram(d@),
{
    hide(rfc_protect);
    hide(has_eliciting_initial);
    hide(all_keyed);
    let ghost kd = keys.deep_view();
    let ghost ps = d@.packets;
    let ghost start = out@;
    proof {
        lemma_keyed_len(ps, kd);
        assert((c_dgram_pkt() - c_scan_pkt()) * ps.len() + c_scan_pkt() * ps.len() == c_dgram_pkt() * ps.len()) by (nonlinear_arith);
        assert(0 <= (c_dgram_pkt() - c_scan_pkt()) * ps.len()) by (nonlinear_arith);
    }
    let (all, elic) = scan_b(d, keys, Tracked(bud));
    assert(kd[0] == keys@[0].deep_view());
    if !all && elic && keys[0].is_some() {
        assert(rfc_protect_datagram(d@, kd) =~= Seq::<u8>::empty());
        assert(out@ =~= start + rfc_protect_datagram(d@, kd));
        return;
    }
    protect_kept_c(d, keys, out, Tracked(bud));
}

/// One step of `protect_kept_c`'s loop: the prefix through packet `i` and its length.
pub(crate) proof fn lemma_kept_step(ps: Seq<SpecOutPacket>, kd: Seq<Option<SpecKeyPair>>, i: int)
    requires
        0 <= i < ps.len(),
        forall|j: int| 0 <= j < ps.len() ==> protect_ok(#[trigger] ps[j]),
    ensures
        ps.take(i + 1).drop_last() == ps.take(i),
        ps.take(i + 1).last() == ps[i],
        protect_keyed(ps.take(i), kd).len() <= packets_len(ps.take(i)),
        packets_len(ps.take(i + 1)) <= packets_len(ps),
        packets_len(ps.take(i + 1)) == packets_len(ps.take(i)) + out_packet_len(ps[i]),
{
    hide(rfc_protect);
    hide(protect_ok);
    assert(ps.take(i + 1).drop_last() =~= ps.take(i));
    let q = ps.take(i);
    assert forall|j: int| 0 <= j < q.len() implies protect_ok(#[trigger] q[j]) by {
        assert(q[j] == ps[j]);
    }
    lemma_keyed_len(q, kd);
    lemma_packets_len_prefix(ps, i + 1);
    reveal(packets_len);
}

/// Pass 2 of `protect_datagram_w`.
#[verifier::spinoff_prover]
fn protect_kept_c(d: &OutDatagram, keys: &[Option<KeyPair>; 3], out: &mut CapVec<u8>, Tracked(bud): Tracked<
    &mut Budget,
>)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        out_datagram_len(d@) <= MAX_DATAGRAM,
        old(bud).n() >= c_protect_byte() * out_datagram_len(d@) + (c_dgram_pkt() - c_scan_pkt()) * d@.packets.len(),
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + protect_keyed(d@.packets, keys.deep_view()),
        old(bud).n() - final(bud).n() <= c_protect_byte() * out_datagram_len(d@) + (c_dgram_pkt() - c_scan_pkt()) * d@.packets.len(),
{
    hide(rfc_protect);
    hide(protect_ok);
    hide(packets_len);
    let ghost kd = keys.deep_view();
    let ghost ps = d@.packets;
    let ghost start = out@;
    let ghost cap = out.cap();
    let ghost n0 = bud.n();
    assert(ps.take(0) =~= Seq::<SpecOutPacket>::empty());
    let mut i: usize = 0;
    while i < d.packets.len()
        invariant
            i <= d.packets.len() == ps.len(),
            ps == d@.packets,
            kd == keys.deep_view(),
            forall|j: int| 0 <= j < ps.len() ==> protect_ok(#[trigger] ps[j]),
            out.wf(),
            out.cap() == cap,
            start.len() + packets_len(ps) <= cap,
            out@ == start + protect_keyed(ps.take(i as int), kd),
            packets_len(ps) <= MAX_DATAGRAM,
            n0 >= c_protect_byte() * packets_len(ps) + (c_dgram_pkt() - c_scan_pkt()) * ps.len(),
            n0 - bud.n() <= c_protect_byte() * packets_len(ps.take(i as int)) + (c_dgram_pkt() - c_scan_pkt()) * i,
        decreases d.packets.len() - i,
    {
        let p = &d.packets[i];
        assert(ps[i as int] == p@);
        let si = sidx(p.kind);
        assert(kd[si as int] == keys@[si as int].deep_view());
        proof {
            lemma_kept_step(ps, kd, i as int);
            lemma_kept_budget(
                n0 as int,
                n0 - bud.n(),
                packets_len(ps) as int,
                packets_len(ps.take(i as int)) as int,
                out_packet_len(p@) as int,
                ps.len() as int,
                i as int,
                c_dgram_pkt() - c_scan_pkt(),
            );
        }
        match &keys[si] {
            Some(kp) => {
                assert(protect_ok(ps[i as int]));
                protect_c(p, &kp.tx, out, Tracked(bud));
            },
            None => {
                tick(Tracked(bud), 1);
            },
        }
        i += 1;
        assert(out@ =~= start + protect_keyed(ps.take(i as int), kd));
    }
    assert(ps.take(ps.len() as int) =~= ps);
}

/// `protect_datagram` on the budget (AEAD-COST): the datagram's protection into `out`, reserved up front, paid at
/// `c_protect_byte()` per byte written and `c_dgram_pkt()` a packet.
pub fn protect_datagram_b(d: &OutDatagram, keys: &[Option<KeyPair>; 3], out: &mut CapVec<u8>, Tracked(bud): Tracked<
    &mut Budget,
>)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        out_datagram_len(d@) <= MAX_DATAGRAM,
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
        old(bud).n() >= x_protect_datagram(d@),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + rfc_protect_datagram(d@, keys.deep_view()),
        final(out)@.len() <= old(out)@.len() + out_datagram_len(d@),
        all_keyed(d@.packets, keys.deep_view()) ==> final(out)@.len() == old(out)@.len()
            + out_datagram_len(d@),
        kept_eliciting_initial(d@.packets, keys.deep_view()) && final(out)@.len() > old(out)@.len()
            ==> final(out)@.len() == old(out)@.len() + out_datagram_len(d@),
        old(bud).n() - final(bud).n() <= x_protect_datagram(d@),
{
    hide(rfc_protect_datagram);
    hide(all_keyed);
    hide(kept_eliciting_initial);
    protect_datagram_w(d, keys, out, Tracked(bud));
}

} // verus!
