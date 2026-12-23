//! Findings against the connection's relations (docs/areas, mastercheck; the shell's are in `shell::critic`): each
//! lemma turns a step `ConnApi` may take into one RFC 9000 forbids that the same relation accepts. A child of the
//! vocabulary module for the reason `sat` is one: its proofs see the closed bodies. Proofs only.
use vstd::prelude::*;

use super::super::conn_view::*;
use super::*;
use crate::api_spec::conn_step::*;
use crate::datagram::*;
use crate::frame::*;
use crate::payload::{spec_frames_bytes, PacketKind};
use crate::lifecycle::Phase;

verus! {

/// MC-18 (fixed): `poll_transmit` closes a connection that could still number its packets, and tells nobody (RFC 9000 §10:
/// idle timeout, immediate close and stateless reset are the ways a connection ends).
pub proof fn lemma_poll_closes_silently_rejects(old: SpecConn, new: SpecConn, now: u64, r: Option<SpecOutDatagram>)
    requires
        !(old.v_phase_spec() is Closed),
        new.v_phase_spec() is Closed,
        forall|k: PacketKind| !#[trigger] crate::conn::conn_pn_spent(new, k),
    ensures
        !conn_step_poll_transmit(old, new, now, r),
{
}

/// MC-19 (fixed): a datagram sets a next packet number to another value, one already used among them (RFC 9000 §12.3: "A
/// QUIC endpoint MUST NOT reuse a packet number within the same packet number space in one connection"; under RFC 9001
/// §5.3 that reuses the AEAD nonce). In every phase, as a CONNECTION_CLOSE takes a number too.
pub proof fn lemma_datagram_renumbers_rejects(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    k: PacketKind,
)
    requires
        new.v_sent(k).next_pn_spec() != old.v_sent(k).next_pn_spec(),
    ensures
        !conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
{
    reveal(crate::conn::conn_rec_kept);
}

/// MC-20 (fixed): a datagram drains an open connection though no packet of it has a CONNECTION_CLOSE (RFC 9000 §10.2.2:
/// "The draining state is entered once an endpoint receives a CONNECTION_CLOSE frame"). A connection ID frame can end it
/// too, for want of one to use, but Closed (`conn_rx_ended`).
pub proof fn lemma_datagram_drains_rejects(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
)
    requires
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Draining,
        forall|i: int, j: int| 0 <= i < packets.len() && 0 <= j < packets[i].frames.len() ==> !((#[trigger] packets[i].frames[j]) is ConnectionClose)
            && !(packets[i].frames[j] is NewConnectionId),
    ensures
        !conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
{
    if conn_step_on_datagram(old, new, path, len, packets, error, now, rand) {
        reveal(crate::conn::conn_frames_judged);
        if packets.len() > 0 {
            let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| crate::conn::conn_counted(old, path, len, v0)
                && #[trigger] crate::conn::packets_from(v0, path, len, packets, n, v, new, error);
            reveal(crate::conn::packet_stops);
            reveal(crate::conn::frames_end);
            assert(n < packets.len());
            let p = packets[n];
            let (i, m) = choose|i: int, m: crate::conn::RxQ| #[trigger] crate::conn::frame_ends(crate::conn::rxq_of(v), p.kind, p.dcid, p.frames, i, m, None);
            assert(!(packets[n].frames[i] is ConnectionClose));
        }
    }
}

/// A datagram's packet processed after the one with the peer's CONNECTION_CLOSE, or that one with the connection left open:
/// refused (`conn_ends_last`).
pub proof fn lemma_datagram_after_close_rejects(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    i: int,
)
    requires
        old.rx_log.len() <= i < new.rx_log.len(),
        crate::rfc_conn::pkt_closes(new.rx_log[i]),
        i < new.rx_log.len() - 1 || new.v_phase_spec() is Open,
    ensures
        !conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
{
    reveal(crate::rfc_conn::conn_ends_last);
}

/// A packet processed by a connection that had ended: refused.
pub proof fn lemma_datagram_when_ended_rejects(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
)
    requires
        !(old.v_phase_spec() is Open),
        new.rx_log != old.rx_log,
    ensures
        !conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
{
    reveal(crate::rfc_conn::conn_ends_last);
}

/// MC-20's other half (fixed): a datagram closes an open connection with a code that neither a packet taken nor the
/// error handed over is the ground of (RFC 9000 §10.2, `v_closed_for`).
pub proof fn lemma_datagram_closes_ungrounded_rejects(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
)
    requires
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Closing,
        new.v_close_spec() matches Some((_, c, _)) && forall|took: Seq<bool>| !#[trigger] new.v_closed_for(old, packets, took, error, c),
    ensures
        !conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
{
    reveal(SpecConn::v_dgram_in);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# The data at a given offset MUST NOT change if it is sent
//# multiple times
/// MC-29 (fixed): a STREAM frame carries other bytes than the application wrote at its offset.
pub proof fn lemma_poll_sends_other_bytes_rejects(old: SpecConn, new: SpecConn, now: u64, d: SpecOutDatagram, m: int, n: int)
    requires
        0 <= m < d.packets.len(),
        0 <= n < d.packets[m].frames.len(),
        !frame_written(old.v_streams_view(), d.packets[m].frames[n]),
    ensures
        !conn_step_poll_transmit(old, new, now, Some(d)),
{
}

/// The CRYPTO frame of RFC 9001 Appendix A.2 takes 245 bytes, whatever its 241 bytes of data (for the shell's critic).
pub proof fn lemma_a_crypto_len(ch: Seq<u8>)
    requires
        ch.len() == 241,
    ensures
        crate::frame::spec_frame_bytes(SpecFrame::Crypto { offset: 0, data: ch }).len() == 245,
{
    wire::varint::theorem_serialize_matches_rfc(6);
    wire::varint::theorem_serialize_matches_rfc(0);
    wire::varint::theorem_serialize_matches_rfc(241);
}

/// The length of the frame the good run's close is (`critic::alert`).
pub proof fn lemma_a_close_len(c: u64)
    requires
        c <= wire::varint::VARINT_MAX,
    ensures
        4 <= crate::frame::spec_frame_bytes(
            SpecFrame::ConnectionClose { app: false, error_code: c, frame_type: 0, reason: Seq::empty() },
        ).len() <= 18,
{
    wire::varint::theorem_serialize_matches_rfc(crate::codes::FRAME_CONNECTION_CLOSE);
    wire::varint::theorem_serialize_matches_rfc(c);
    wire::varint::theorem_serialize_matches_rfc(0);
}

/// How many bytes a frame of the good run takes (`critic::get`).
pub open spec fn plain_len(f: SpecFrame) -> nat {
    match f {
        SpecFrame::Ack(_) => 5,
        SpecFrame::Crypto { data, .. } => 2 + wire::varint::rfc_varint_min_len(data.len() as u64) + data.len(),
        SpecFrame::Stream { data, .. } => 2 + wire::varint::rfc_varint_min_len(data.len() as u64) + data.len(),
        SpecFrame::Ping | SpecFrame::HandshakeDone => 1,
        SpecFrame::NewConnectionId { .. } => 28,
        _ => 4,
    }
}

/// The frames the good run is made of: one packet acknowledged at once, data from offset 0, PING, HANDSHAKE_DONE, a connection ID,
/// and a close with H3_NO_ERROR.
pub open spec fn is_plain(f: SpecFrame) -> bool {
    match f {
        SpecFrame::Ack(a) => a.largest < 64 && a.delay == 0 && a.first_range == 0 && a.ranges.len() == 0 && a.ecn is None,
        SpecFrame::Crypto { offset, data } => offset == 0 && data.len() < 16384,
        SpecFrame::Stream { stream_id, offset, data, .. } => stream_id < 64 && offset == 0 && data.len() < 16384,
        SpecFrame::Ping | SpecFrame::HandshakeDone => true,
        SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token } => seq < 64 && retire_prior_to == 0 && cid.len() == 8
            && reset_token.len() == 16,
        SpecFrame::ConnectionClose { app, error_code, frame_type, reason } => app && error_code == 0x100 && frame_type == 0 && reason.len() == 0,
        _ => false,
    }
}

pub proof fn lemma_plain_len(f: SpecFrame)
    requires
        is_plain(f),
    ensures
        spec_frame_bytes(f).len() == plain_len(f),
        frame_wf(f),
{
    lemma_frame_type_small(f);
    wire::varint::theorem_serialize_matches_rfc(spec_frame_type(f));
    wire::varint::theorem_serialize_matches_rfc(0);
    match f {
        SpecFrame::Ack(a) => {
            wire::varint::theorem_serialize_matches_rfc(a.largest);
            assert(wire::varint::spec_pairs_bytes(a.ranges).len() == 0);
        },
        SpecFrame::Crypto { data, .. } => {
            wire::varint::theorem_serialize_matches_rfc(data.len() as u64);
        },
        SpecFrame::Stream { stream_id, data, .. } => {
            wire::varint::theorem_serialize_matches_rfc(stream_id);
            wire::varint::theorem_serialize_matches_rfc(data.len() as u64);
        },
        SpecFrame::NewConnectionId { seq, .. } => {
            wire::varint::theorem_serialize_matches_rfc(seq);
        },
        _ => {
            wire::varint::theorem_serialize_matches_rfc(0x100);
        },
    }
}

proof fn lemma_pair_len(x: (u64, u64))
    requires
        x.0 <= wire::varint::VARINT_MAX && x.1 <= wire::varint::VARINT_MAX,
    ensures
        wire::varint::spec_pairs_bytes(seq![x]).len() <= 16,
{
    wire::varint::theorem_serialize_matches_rfc(x.0);
    wire::varint::theorem_serialize_matches_rfc(x.1);
    assert(seq![x].skip(1) =~= Seq::<(u64, u64)>::empty());
    assert(wire::varint::spec_pairs_bytes(seq![x].skip(1)).len() == 0);
}

/// The SETTINGS take at most 100 bytes.
pub proof fn lemma_preamble_len()
    ensures
        h3::conn::spec_control::ctrl_preamble().len() <= 100,
{
    let ps = h3::conn::spec_control::our_settings();
    let b = wire::varint::spec_pairs_bytes(ps);
    lemma_pair_len(ps[0]);
    lemma_pair_len(ps[1]);
    assert(ps.skip(1) =~= seq![ps[1]]);
    wire::varint::theorem_serialize_matches_rfc(ps[0].0);
    wire::varint::theorem_serialize_matches_rfc(ps[0].1);
    assert(b.len() <= 32);
    wire::varint::theorem_serialize_matches_rfc(h3::codes::FRAME_SETTINGS);
    wire::varint::theorem_serialize_matches_rfc(b.len() as u64);
}

proof fn lemma_phase_clear(b: u8, spin: u8, n: u8)
    by (bit_vector)
    requires
        b == 0x40u8 | spin | 0u8 | n,
        spin == 0u8 || spin == 0x20u8,
        n <= 3u8,
    ensures
        b & 4u8 == 0,
        b & 0x80u8 == 0,
{
}

proof fn lemma_mask_is(hp: Seq<u8>, s: Seq<u8>)
    ensures
        crate::hp::rfc_hp_mask(hp, s).len() == 5,
{
}

/// The Key Phase bit of a 1-RTT packet under its first keys is clear (RFC 9001 §6: "initially set to 0").
pub proof fn lemma_first_phase(p: SpecOutPacket, k: crate::aead::SpecKeys)
    requires
        crate::protect::protect_ok(p),
        p.kind is OneRtt,
        crate::protect::rfc_protect(p, k).len() == out_packet_len(p),
    ensures
        !crate::api_spec::p4d::kp_bit(crate::protect::rfc_protect(p, k), (1 + p.dcid.len()) as nat, k.hp),
{
    let h = crate::protect::spec_header_bytes(p);
    let o = (h.len() - p.pn_len) as nat;
    crate::protect::lemma_header_len(p);
    crate::pn::lemma_pn_roundtrip(p.pn, p.pn_len as nat);
    assert(o == 1 + p.dcid.len());
    let w = h + crypto::gcm::spec_gcm_seal(k.key, crate::aead::rfc_nonce(k.iv, p.pn), h, crate::protect::spec_plaintext(p));
    let mask = crate::hp::rfc_hp_mask(k.hp, crate::hp::rfc_sample(w, o));
    lemma_mask_is(k.hp, crate::hp::rfc_sample(w, o));
    crate::hp::lemma_hp_frame(w, o, mask);
    crate::hp::lemma_hp_roundtrip(w, o, mask);
    lemma_phase_clear(h[0], if p.spin { 0x20u8 } else { 0u8 }, (p.pn_len - 1) as u8);
    assert(w[0] == h[0]);
}

} // verus!
