//! Findings against the connection's relations (docs/areas, mastercheck; the shell's are in `shell::critic`): each
//! lemma turns a step `ConnApi` may take into one RFC 9000 forbids that the same relation accepts. A child of the
//! vocabulary module for the reason `sat` is one: its proofs see the closed bodies. Proofs only.
use vstd::prelude::*;

use super::super::conn_view::*;
use super::*;
use crate::api_spec::conn_step::*;
use crate::datagram::{PathId, SpecPlain};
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
pub proof fn lemma_poll_closes_silently(old: SpecConn, new: SpecConn, now: u64, lc: Lifecycle)
    requires
        conn_step_poll_transmit(old, new, now, None),
        lc.phase_spec() is Closed,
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
    lemma_same_req(old, new, renumbered(new, sent_1), path);
    reveal(crate::conn::conn_rec_kept);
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

} // verus!
