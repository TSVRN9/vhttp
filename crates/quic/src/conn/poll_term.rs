//! Transmit termination: the wake loop (`on_timeout`, then `poll_transmit` until None) ends within `MAX_POLL_DGRAMS` datagrams. Each
//! datagram spends one of four things no poll gives back: `MIN_PACKET` bytes of the burst limit (RFC 9002 §7.7), an owed
//! probe (§6.2.4), an owed ACK (RFC 9000 §13.2.1) or the close (§10.2.1), owed or still to come while open. `poll_left` counts what is left, so
//! every datagram lowers it (`poll_transmit_ensures`), whatever state `on_timeout` left.
use super::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::recovery::{rec_step_sent, send_room_spec, sp, sub0, BURST};
#[allow(unused_imports)]
use crate::api_spec::conn_api::SpecRecovery;
#[allow(unused_imports)]
use crate::api_spec::conn_view::SpecConn;

verus! {

broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// The least a packet takes on the wire: a first byte, a 1-byte packet number and the AEAD tag.
pub const MIN_PACKET: u64 = 18;

/// The most datagrams one wake's polls return (`lemma_poll_bound`): `BURST / MIN_PACKET`, a probe and an ACK per
/// packet number space, and one close.
pub const MAX_POLL_DGRAMS: u64 = 673;

pub open spec fn one_if(b: bool) -> nat {
    if b {
        1
    } else {
        0
    }
}

/// The records the recovery still lets out before an acknowledgment or a timeout: the burst limit's room in least
/// packets, and the owed probes, one per space.
#[verifier::opaque]
pub open spec fn rec_left(r: SpecRecovery) -> nat {
    (sub0(BURST, r.burst_sent) / MIN_PACKET) as nat + one_if(r.probes_owed[0] > 0) + one_if(r.probes_owed[1] > 0) + one_if(
        r.probes_owed[2] > 0,
    )
}

/// The spaces an ACK-only packet may go out for.
#[verifier::opaque]
pub open spec fn acks_left(i: RecvPns, h: RecvPns, o: RecvPns) -> nat {
    one_if(i.ack_only_allowed_spec()) + one_if(h.ack_only_allowed_spec()) + one_if(o.ack_only_allowed_spec())
}

/// The bound, for every state (`ConnApi`'s view): so for the one `on_timeout` leaves.
pub proof fn lemma_poll_bound(v: SpecConn)
    ensures
        v.v_poll_left() <= MAX_POLL_DGRAMS,
{
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_poll_left(v);
    reveal(rec_left);
    reveal(acks_left);
}

/// A record of at least `MIN_PACKET` bytes takes its share of the burst limit, or its space's owed probe.
pub(super) proof fn lemma_rec_left_sent(
    v: SpecRecovery,
    w: SpecRecovery,
    k: PacketKind,
    pn: u64,
    t: u64,
    q: PathId,
    size: u64,
    probe: bool,
)
    requires
        rec_step_sent(v, w, k, pn, t, q, size, true, probe),
        v.probes_owed.len() == 3,
        size >= MIN_PACKET,
        if probe { v.probes_owed[sp(k)] > 0 } else { size <= send_room_spec(v, q) },
    ensures
        rec_left(w) < rec_left(v),
{
    reveal(rec_left);
    if !probe {
        assert(w.burst_sent == v.burst_sent + size);
        assert(w.probes_owed == v.probes_owed);
    }
}

/// The recovery's part reads the burst and the owed probes alone.
pub(super) proof fn lemma_rec_left_same(v: SpecRecovery, w: SpecRecovery)
    requires
        w.burst_sent == v.burst_sent,
        w.probes_owed == v.probes_owed,
    ensures
        rec_left(w) == rec_left(v),
{
    reveal(rec_left);
}

pub(super) proof fn lemma_min_packet(p: SpecOutPacket)
    requires
        out_packet_sized(p),
    ensures
        out_packet_len(p) >= MIN_PACKET,
{
}

impl Connection {
    /// The datagrams `poll_transmit` may still return before anything else happens to the connection.
    pub open(super) spec fn poll_left(&self) -> nat {
        rec_left(self.rs_view()->0) + acks_left(self.recv_i, self.recv_h, self.recv_1) + one_if(self.lc.close_left())
    }

    pub(super) open(super) spec fn acks_due(&self) -> nat {
        acks_left(self.recv_i, self.recv_h, self.recv_1)
    }

    /// No part of `poll_left` grew: every step of a poll (`tx_frame`).
    pub(super) open(super) spec fn left_kept(o: Connection, c: Connection) -> bool {
        &&& rec_left(c.rs.view()) <= rec_left(o.rs.view())
        &&& c.acks_due() <= o.acks_due()
        &&& c.lc.close_left() ==> o.lc.close_left()
    }

    /// `tx_frame`'s `left_kept`.
    pub(super) proof fn lemma_left_kept(o: Connection, c: Connection)
        requires
            Connection::tx_frame(o, c),
        ensures
            Connection::left_kept(o, c),
            c.poll_left() <= o.poll_left(),
    {
        reveal(Connection::tx_frame);
    }

    /// An ACK of space `k` went out: none is owed there.
    pub(super) proof fn lemma_acks_sent(o: Connection, c: Connection, k: PacketKind)
        requires
            !c.recv(k).ack_only_allowed_spec(),
            forall|j: PacketKind| j != k ==> #[trigger] c.recv(j) == o.recv(j),
        ensures
            c.acks_due() <= o.acks_due(),
            o.recv(k).ack_only_allowed_spec() ==> c.acks_due() < o.acks_due(),
    {
        reveal(acks_left);
        assert(k is Initial || c.recv(PacketKind::Initial) == o.recv(PacketKind::Initial));
        assert(k is Handshake || c.recv(PacketKind::Handshake) == o.recv(PacketKind::Handshake));
        assert(k is OneRtt || c.recv(PacketKind::OneRtt) == o.recv(PacketKind::OneRtt));
    }
}

} // verus!
