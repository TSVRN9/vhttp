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
use crate::lifecycle::{Lifecycle, Phase};

verus! {

/// `c` with another lifecycle: its phase, its close and its deadline.
pub open spec fn relived(c: SpecConn, lc: Lifecycle) -> SpecConn {
    SpecConn { lc: SpecLifecycle { lc, ..c.lc }, ..c }
}

/// `c` with other 1-RTT packet numbers sent.
pub open spec fn renumbered(c: SpecConn, sent_1: SpecPns) -> SpecConn {
    SpecConn { spaces: SpecSpaces { sent_1, ..c.spaces }, ..c }
}

/// MC-18: `poll_transmit` with nothing to send may close the connection for no reason and tell nobody (RFC 9000 §10:
/// idle timeout, immediate close and stateless reset are the ways a connection ends): `lc` is in no frame.
/// Of an open connection: `conn_close_kept` holds what a closing one recorded.
pub proof fn lemma_poll_closes_silently(old: SpecConn, new: SpecConn, now: u64, lc: Lifecycle)
    requires
        conn_step_poll_transmit(old, new, now, None),
        lc.phase_spec() is Closed,
        old.v_phase_spec() is Open,
    ensures
        conn_step_poll_transmit(old, relived(new, lc), now, None),
        relived(new, lc).v_phase_spec() is Closed,
{
}

/// `n`, which differs from `m` in its lifecycle and its 1-RTT send numbers only, asks the recovery for the same events.
proof fn lemma_same_req(old: SpecConn, m: SpecConn, n: SpecConn, path: PathId)
    requires
        m.spaces.recv_i == n.spaces.recv_i,
        m.spaces.recv_h == n.spaces.recv_h,
        m.spaces.recv_1 == n.spaces.recv_1,
        m.paths == n.paths,
        m.live == n.live,
    ensures
        m.v_rx_rec_req(old, path) == n.v_rx_rec_req(old, path),
{
    let (a, b) = (m.v_rx_rec_req(old, path), n.v_rx_rec_req(old, path));
    assert forall|k: PacketKind| m.v_recv(k) == n.v_recv(k) by {}
    assert(a.recorded =~= b.recorded);
    assert(a.validated =~= b.validated);
}

/// Which packets a datagram's step processed does not read the send numbers.
proof fn lemma_same_took(old: SpecConn, m: SpecConn, n: SpecConn, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        m.v_dgram_took(old, path, ps, took),
        m.spaces.recv_i == n.spaces.recv_i,
        m.spaces.recv_h == n.spaces.recv_h,
        m.spaces.recv_1 == n.spaces.recv_1,
        m.paths == n.paths,
        m.streams == n.streams,
    ensures
        n.v_dgram_took(old, path, ps, took),
{
    reveal(SpecConn::v_dgram_took);
    assert forall|k: PacketKind| #[trigger] n.v_recv(k) == m.v_recv(k) by {}
    assert forall|k: PacketKind, pn: u64| #[trigger] n.v_recv(k).received_pns().contains(pn) <==> old.v_recv(k).received_pns().contains(pn)
        || took_pn(ps, took, k, pn) by {
        assert(m.v_recv(k).received_pns().contains(pn) == n.v_recv(k).received_pns().contains(pn));
    }
}

/// MC-19: any datagram may set the next 1-RTT packet number to any value, one already used among them (RFC 9000 §12.3:
/// "A QUIC endpoint MUST NOT reuse a packet number within the same packet number space in one connection"; under RFC
/// 9001 §5.3 that reuses the AEAD nonce): `spaces` is in no frame.
pub proof fn lemma_datagram_rewinds_numbers(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    sent_1: SpecPns,
)
    requires
        conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
    ensures
        conn_step_on_datagram(old, renumbered(new, sent_1), path, len, packets, error, now, rand),
        renumbered(new, sent_1).v_sent(PacketKind::OneRtt) == sent_1,
{
    let c2 = renumbered(new, sent_1);
    lemma_same_req(old, new, c2, path);
    reveal(crate::conn::conn_rec_kept);
    if new.v_phase_spec() is Open {
        let took = choose|took: Seq<bool>| took.len() == packets.len() && #[trigger] new.v_dgram_took(old, path, packets, took);
        lemma_same_took(old, new, c2, path, packets, took);
        assert(c2.v_dgram_took(old, path, packets, took));
    }
}

/// MC-20: any datagram with a packet that authenticated may close an open connection, with any code or none.
pub proof fn lemma_datagram_closes(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    lc: Lifecycle,
)
    requires
        conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
        packets.len() > 0,
        old.v_phase_spec() is Open,
        !(lc.phase_spec() is Open),
    ensures
        conn_step_on_datagram(old, relived(new, lc), path, len, packets, error, now, rand),
{
    lemma_same_req(old, new, relived(new, lc), path);
    reveal(crate::conn::conn_rec_kept);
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

} // verus!
